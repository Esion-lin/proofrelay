use crate::{crypto::*, Result};
use ark_bn254::{Bn254, Fr};
use ark_ec::{CurveGroup, Group};
use ark_ed_on_bn254::{
    constraints::EdwardsVar, EdwardsAffine as EA, EdwardsProjective as EP, Fr as SF,
};
use ark_ff::{UniformRand, Zero};
use ark_groth16::{prepare_verifying_key, Groth16, Proof, ProvingKey, VerifyingKey};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    groups::CurveVar,
    select::CondSelectGadget,
    ToBitsGadget,
};
use ark_relations::r1cs::{
    ConstraintSynthesizer, ConstraintSystem, ConstraintSystemRef, SynthesisError,
};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize, Compress, Validate};
use rand::{rngs::OsRng, Rng};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{fs, path::Path, time::Instant};
pub const WIDTH: usize = 26;
pub const STATE: u64 = 0x5354415445;
pub const RESPONSE: u64 = 0x52455350;
pub const RCPT: u64 = 0x52435054;
pub const CANCEL: u64 = 0x43414e43;
pub const EVENT: u64 = 0x45564e54;
pub const POLICY_VERSION: &str = if cfg!(feature = "envelope") {
    "ProofRelay/raw-envelope/v1/sum"
} else {
    "ProofRelay/receipt-closure/v3"
};
pub const POLICY_DOMAIN: u64 = if cfg!(feature = "envelope") {
    0x44594e36u64
} else {
    0x44594e33u64
};
#[cfg(feature = "envelope")]
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Envelope {
    pub digests: Vec<String>,
    pub signature: Signature,
}
#[cfg(feature = "envelope")]
pub fn envelope_message(p: &[Fr], digests: &[String]) -> Result<Fr> {
    if digests.len() != 4 {
        return Err("two SHA-256 digests required".into());
    }
    let ds = digests
        .iter()
        .map(|s| decode::<Fr>(s))
        .collect::<Result<Vec<_>>>()?;
    use ark_ff::{BigInteger, PrimeField};
    for d in &ds {
        if d.into_bigint().to_bytes_le()[16..].iter().any(|b| *b != 0) {
            return Err("canonical 128-bit digest limb".into());
        }
    }
    let base = message(p, if p[0] == Fr::from(2) { CANCEL } else { RCPT });
    Ok(hash(
        &[vec![Fr::from(0x52415736u64)], ds, vec![base]].concat(),
    ))
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub version: String,
    pub provider: String,
    pub authority: String,
}
impl Policy {
    pub fn validate(&self) -> Result<()> {
        if self.version != POLICY_VERSION {
            return Err("version".into());
        }
        for k in [&self.provider, &self.authority] {
            let p: EA = decode(k)?;
            if p.is_zero() {
                return Err("zero key".into());
            }
        }
        Ok(())
    }
    pub fn digest(&self, registry: Fr) -> Fr {
        let a: EA = decode(&self.provider).unwrap();
        let b: EA = decode(&self.authority).unwrap();
        hash(&[Fr::from(POLICY_DOMAIN), a.x, a.y, b.x, b.y, registry])
    }
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PrivateEvent {
    pub public: Vec<String>,
    pub values: [u64; 5],
    pub salts: [String; 5],
    pub provider_sig: Signature,
    pub agent_sig: Signature,
    pub agent_key: String,
    pub registry_path: Vec<String>,
    #[cfg(feature = "envelope")]
    pub envelope: Envelope,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Packet {
    pub public: Vec<String>,
    pub proof: String,
}
impl Packet {
    pub fn inputs(&self) -> Result<Vec<Fr>> {
        if self.public.len() != WIDTH {
            return Err("statement width".into());
        }
        self.public.iter().map(|s| decode(s)).collect()
    }
}
pub fn commit(v: u64, s: Fr, domain: u64) -> Fr {
    crate::json_adapter::native(v, s, domain)
}
pub fn message(p: &[Fr], domain: u64) -> Fr {
    let mut v = vec![Fr::from(domain)];
    for (i, x) in p.iter().enumerate() {
        if domain == EVENT || i != 11 {
            v.push(*x)
        }
    }
    hash(&v)
}
pub fn reg_leaf(role: usize, key: EA) -> Fr {
    hash(&[Fr::from(0x524547u64), Fr::from(role as u64), key.x, key.y])
}
pub fn reg_tree(keys: &[String]) -> Vec<Vec<Fr>> {
    let mut v = vec![(0..16)
        .map(|i| {
            if i < keys.len() {
                reg_leaf(i, decode(&keys[i]).unwrap())
            } else {
                Fr::zero()
            }
        })
        .collect::<Vec<_>>()];
    for h in 0..4 {
        let a = v[h]
            .chunks(2)
            .map(|c| hash(&[Fr::from(0x524e4fu64), c[0], c[1]]))
            .collect();
        v.push(a)
    }
    v
}
pub fn reg_path(keys: &[String], role: usize) -> Vec<String> {
    let t = reg_tree(keys);
    (0..4).map(|h| encode(&t[h][(role >> h) ^ 1])).collect()
}
fn range(x: &FpVar<Fr>, n: usize) -> std::result::Result<(), SynthesisError> {
    for b in &x.to_bits_le()?[n..] {
        b.enforce_equal(&Boolean::FALSE)?
    }
    Ok(())
}
#[derive(Clone)]
pub struct Local {
    pub policy: Policy,
    pub event: PrivateEvent,
}
impl ConstraintSynthesizer<Fr> for Local {
    fn generate_constraints(
        self,
        cs: ConstraintSystemRef<Fr>,
    ) -> std::result::Result<(), SynthesisError> {
        let e = self.event;
        if e.public.len() != WIDTH || e.registry_path.len() != 4 {
            return Err(SynthesisError::Unsatisfiable);
        }
        let p = e
            .public
            .iter()
            .map(|s| {
                FpVar::new_input(cs.clone(), || {
                    decode::<Fr>(s).map_err(|_| SynthesisError::AssignmentMissing)
                })
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let zero = FpVar::constant(Fr::zero());
        let one = FpVar::constant(Fr::from(1));
        let a: EA = decode(&self.policy.provider).unwrap();
        let b: EA = decode(&self.policy.authority).unwrap();
        hash_var(
            cs.clone(),
            &[
                vec![
                    FpVar::constant(Fr::from(POLICY_DOMAIN)),
                    FpVar::constant(a.x),
                    FpVar::constant(a.y),
                    FpVar::constant(b.x),
                    FpVar::constant(b.y),
                ],
                vec![p[19].clone()],
            ]
            .concat(),
        )?
        .enforce_equal(&p[5])?;
        range(&p[23], 64)?;
        p[23].is_eq(&zero)?.enforce_equal(&Boolean::FALSE)?;
        hash_var(
            cs.clone(),
            &[
                vec![
                    FpVar::constant(Fr::from(crate::journal::LINK)),
                    p[24].clone(),
                    p[23].clone(),
                ],
                p[..23]
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != 11)
                    .map(|(_, x)| x.clone())
                    .collect::<Vec<_>>(),
            ]
            .concat(),
        )?
        .enforce_equal(&p[25])?;
        let ops = (0..3)
            .map(|i| p[0].is_eq(&FpVar::constant(Fr::from(i as u64))))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let kinds = (0..3)
            .map(|i| p[7].is_eq(&FpVar::constant(Fr::from(i as u64))))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        for bs in [&ops, &kinds] {
            bs.iter()
                .cloned()
                .map(FpVar::from)
                .fold(zero.clone(), |x, y| x + y)
                .enforce_equal(&one)?
        }
        range(&p[1], 16)?;
        p[1].is_eq(&zero)?.enforce_equal(&Boolean::FALSE)?;
        range(&p[2], 2)?;
        range(&p[3], 4)?;
        range(&p[20], 2)?;
        let ak: EA = decode(&e.agent_key).map_err(|_| SynthesisError::Unsatisfiable)?;
        let av = EdwardsVar::new_witness(cs.clone(), || Ok(ak))?;
        av.is_zero()?.enforce_equal(&Boolean::FALSE)?;
        let mut root = hash_var(
            cs.clone(),
            &[
                FpVar::constant(Fr::from(0x524547u64)),
                p[3].clone(),
                av.x.clone(),
                av.y.clone(),
            ],
        )?;
        let bits = p[3].to_bits_le()?;
        for i in 0..4 {
            let sibling = FpVar::new_witness(cs.clone(), || {
                decode::<Fr>(&e.registry_path[i]).map_err(|_| SynthesisError::AssignmentMissing)
            })?;
            let left = FpVar::conditionally_select(&bits[i], &sibling, &root)?;
            let right = FpVar::conditionally_select(&bits[i], &root, &sibling)?;
            root = hash_var(
                cs.clone(),
                &[FpVar::constant(Fr::from(0x524e4fu64)), left, right],
            )?
        }
        root.enforce_equal(&p[19])?;
        let vals = e
            .values
            .iter()
            .map(|x| FpVar::new_witness(cs.clone(), || Ok(Fr::from(*x))))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        for x in &vals {
            range(x, 32)?
        }
        let salts = e
            .salts
            .iter()
            .map(|s| {
                FpVar::new_witness(cs.clone(), || {
                    decode::<Fr>(s).map_err(|_| SynthesisError::AssignmentMissing)
                })
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut cm = vec![];
        for (i, d) in [
            (0, STATE),
            (1, STATE),
            (2, RESPONSE),
            (3, STATE),
            (4, STATE),
        ] {
            cm.push(crate::json_adapter::gadget(
                cs.clone(),
                e.values[i],
                &vals[i],
                &salts[i],
                d,
            )?)
        }
        cm[0].enforce_equal(&p[8])?;
        cm[2].enforce_equal(&p[10])?;
        cm[4].enforce_equal(&p[18])?;
        FpVar::conditionally_select(&kinds[2], &cm[1], &zero)?.enforce_equal(&p[9])?;
        FpVar::conditionally_select(&ops[1], &zero, &cm[3])?.enforce_equal(&p[11])?;
        let k: Vec<_> = kinds.iter().cloned().map(FpVar::from).collect();
        let op: Vec<_> = ops.iter().cloned().map(FpVar::from).collect();
        // Quote = endorsed amount, fork = unchanged budget seed, join = sum of typed inputs.
        ((&one - &k[2]) * &vals[1]).enforce_equal(&zero)?;
        let target = &k[0] * &vals[2] + &k[1] * &vals[0] + &k[2] * (&vals[0] + &vals[1]);
        (&op[0] * (&vals[3] - target)).enforce_equal(&zero)?;
        ((&k[1] + &k[2]) * &op[0] * &vals[2]).enforce_equal(&zero)?;
        ((&op[1] + &op[2]) * &vals[3]).enforce_equal(&zero)?;
        (&op[1] * (&vals[2] - Fr::from(1))).enforce_equal(&zero)?;
        (&op[2] * &vals[2]).enforce_equal(&zero)?;
        let slack = FpVar::new_witness(cs.clone(), || {
            Ok(Fr::from(e.values[4].saturating_sub(e.values[3])))
        })?;
        range(&slack, 32)?;
        (&vals[3] + slack).enforce_equal(&vals[4])?;
        let pk = EdwardsVar::new_constant(cs.clone(), a)?;
        let authority = EdwardsVar::new_constant(cs.clone(), b)?;
        let signer = EdwardsVar::conditionally_select(&ops[2], &authority, &pk)?;
        let mut msg = vec![];
        for domain in [RCPT, CANCEL, EVENT] {
            let mut v = vec![FpVar::constant(Fr::from(domain))];
            for (i, x) in p.iter().enumerate() {
                if domain == EVENT || i != 11 {
                    v.push(x.clone())
                }
            }
            msg.push(hash_var(cs.clone(), &v)?)
        }
        check_sig(
            cs.clone(),
            signer.clone(),
            FpVar::conditionally_select(&ops[2], &msg[1], &msg[0])?,
            &e.provider_sig,
        )?;
        #[cfg(feature = "envelope")]
        {
            if e.envelope.digests.len() != 4 {
                return Err(SynthesisError::Unsatisfiable);
            }
            let mut ds = vec![];
            for s in &e.envelope.digests {
                let d = FpVar::new_witness(cs.clone(), || {
                    decode::<Fr>(s).map_err(|_| SynthesisError::Unsatisfiable)
                })?;
                crate::conservation::range(&d, 128)?;
                ds.push(d);
            }
            let base = FpVar::conditionally_select(&ops[2], &msg[1], &msg[0])?;
            let raw = hash_var(
                cs.clone(),
                &[
                    vec![FpVar::constant(Fr::from(0x52415736u64))],
                    ds,
                    vec![base],
                ]
                .concat(),
            )?;
            check_sig(cs.clone(), signer, raw, &e.envelope.signature)?;
        }
        check_sig(cs, av, msg[2].clone(), &e.agent_sig)?;
        Ok(())
    }
}
pub fn valid(vk: &VerifyingKey<Bn254>, p: &Packet) -> Result<bool> {
    let proof: Proof<Bn254> = decode(&p.proof)?;
    Ok(Groth16::<Bn254>::verify_proof(
        &prepare_verifying_key(vk),
        &proof,
        &p.inputs()?,
    )?)
}
pub fn prove(root: &Path, input: &Path, output: &Path) -> Result<()> {
    let policy: Policy = load(root.join("policy.json"))?;
    let event: PrivateEvent = load(input)?;
    policy.validate()?;
    let c = Local {
        policy,
        event: event.clone(),
    };
    let cs = ConstraintSystem::new_ref();
    c.clone().generate_constraints(cs.clone())?;
    if !cs.is_satisfied()? {
        return Err(format!("local rejected {:?}", cs.which_is_unsatisfied()?).into());
    }
    let t = Instant::now();
    let pk: ProvingKey<Bn254> = load_proving_key(root)?;
    let load_ms = t.elapsed().as_secs_f64() * 1000.;
    let t = Instant::now();
    let proof = Groth16::<Bn254>::create_random_proof_with_reduction(c, &pk, &mut OsRng)?;
    let elapsed = t.elapsed().as_secs_f64() * 1000.;
    save(
        output,
        &Packet {
            public: event.public,
            proof: encode(&proof),
        },
    )?;
    println!(
        "{}",
        json!({"status":"pass","constraints":cs.num_constraints(),"prove_ms":elapsed,"pk_load_ms":load_ms})
    );
    Ok(())
}
// Endpoint request carries actual input values; the endpoint builds commitments itself.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub op: u64,
    pub task: u64,
    pub attempt: u64,
    pub role: usize,
    pub session: String,
    pub order: String,
    pub registry_keys: Vec<String>,
    pub kind: u64,
    pub children: [u64; 8],
    pub sku: u64,
    pub inputs: [u64; 3],
    pub input_salts: [String; 3],
    pub output_salt: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub envelope_digests: Option<Vec<String>>,
}
pub fn issue(
    policy: &Policy,
    request: &Request,
    key: SF,
    catalog: &[u64; 4],
) -> Result<PrivateEvent> {
    policy.validate()?;
    let r = request;
    if r.role >= r.registry_keys.len()
        || r.registry_keys.len() > 16
        || r.kind > 2
        || r.op > 2
        || r.task == 0
        || r.task >= 65536
        || r.attempt > 3
        || r.inputs.iter().any(|x| *x > u32::MAX as u64)
    {
        return Err("request domain".into());
    }
    let registry = reg_tree(&r.registry_keys)[4][0];
    let mut p = vec![Fr::zero(); WIDTH];
    for (i, v) in [
        (0, r.op),
        (1, r.task),
        (2, r.attempt),
        (3, r.role as u64),
        (7, r.kind),
        (20, r.sku),
    ] {
        p[i] = Fr::from(v)
    }
    p[4] = decode(&r.session)?;
    p[5] = policy.digest(registry);
    p[6] = decode(&r.order)?;
    p[19] = registry;
    let response = if r.op == 1 {
        1
    } else if r.op == 2 || r.kind != 0 {
        0
    } else {
        *catalog.get(r.sku as usize).ok_or("SKU")?
    };
    let out = if r.op != 0 {
        0
    } else {
        match r.kind {
            0 => response,
            1 => r.inputs[0],
            _ => r.inputs[0] + r.inputs[1],
        }
    };
    let s = [
        decode::<Fr>(&r.input_salts[0])?,
        decode(&r.input_salts[1])?,
        crate::json_adapter::salt(),
        decode(&r.output_salt)?,
        decode(&r.input_salts[2])?,
    ];
    let v = [r.inputs[0], r.inputs[1], response, out, r.inputs[2]];
    p[8] = commit(v[0], s[0], STATE);
    p[9] = if r.kind == 2 {
        commit(v[1], s[1], STATE)
    } else {
        Fr::zero()
    };
    p[10] = commit(v[2], s[2], RESPONSE);
    p[11] = if r.op == 1 {
        Fr::zero()
    } else {
        commit(v[3], s[3], STATE)
    };
    p[18] = commit(v[4], s[4], STATE);
    for (i, n) in [12, 13, 14, 15, 16, 17, 21, 22].iter().enumerate() {
        p[*n] = Fr::from(r.children[i])
    }
    let expected = if r.op == 2 {
        &policy.authority
    } else {
        &policy.provider
    };
    if encode(&(EP::generator() * key).into_affine()) != *expected {
        return Err("wrong issuer key".into());
    }
    p[23] = Fr::from(1);
    p[24] = crate::journal::initial(&crate::journal::context(&p), u64::from(r.op == 2));
    p[25] = crate::journal::link(&p);
    let sig = sign(key, message(&p, if r.op == 2 { CANCEL } else { RCPT }));
    Ok(PrivateEvent {
        public: p.iter().map(encode).collect(),
        values: v,
        salts: std::array::from_fn(|i| encode(&s[i])),
        provider_sig: sig.clone(),
        agent_sig: sig,
        agent_key: r.registry_keys[r.role].clone(),
        registry_path: reg_path(&r.registry_keys, r.role),
        #[cfg(feature = "envelope")]
        envelope: {
            let ds = r
                .envelope_digests
                .clone()
                .ok_or("gateway envelope digest required")?;
            let signature = sign(key, envelope_message(&p, &ds)?);
            Envelope {
                digests: ds,
                signature,
            }
        },
    })
}
pub fn agent_sign(policy: &Policy, key: SF, mut e: PrivateEvent) -> Result<PrivateEvent> {
    policy.validate()?;
    let p: Vec<Fr> = e.public.iter().map(|x| decode(x)).collect::<Result<_>>()?;
    if encode(&(EP::generator() * key).into_affine()) != e.agent_key || p[5] != policy.digest(p[19])
    {
        return Err("agent/context".into());
    }
    e.agent_sig = sign(key, message(&p, EVENT));
    Ok(e)
}
pub fn setup(root: &Path) -> Result<()> {
    if root.exists() {
        return Err("setup directory exists".into());
    }
    for n in ["params", "issuer-only", "agents"] {
        fs::create_dir_all(root.join(n))?
    }
    let provider = SF::rand(&mut OsRng);
    let authority = SF::rand(&mut OsRng);
    let policy = Policy {
        version: POLICY_VERSION.into(),
        provider: encode(&(EP::generator() * provider).into_affine()),
        authority: encode(&(EP::generator() * authority).into_affine()),
    };
    save(root.join("policy.json"), &policy)?;
    save_bin(root.join("issuer-only/provider.secret"), &provider)?;
    save_bin(root.join("issuer-only/authority.secret"), &authority)?;
    let mut keys = vec![];
    for role in 0..16 {
        let s = SF::rand(&mut OsRng);
        keys.push(encode(&(EP::generator() * s).into_affine()));
        save_bin(root.join(format!("agents/agent-{role}.secret")), &s)?
    }
    save(root.join("registry.json"), &keys)?;
    let salt = encode(&crate::json_adapter::salt());
    let req = Request {
        op: 0,
        task: 1,
        attempt: 0,
        role: 0,
        session: encode(&Fr::from(1)),
        order: encode(&Fr::from(1)),
        registry_keys: keys,
        kind: 1,
        children: [0, 0, 1, 2, 0, 1, 0, 1],
        sku: 0,
        inputs: [500, 0, 500],
        input_salts: [salt.clone(), salt.clone(), salt.clone()],
        output_salt: salt,
        envelope_digests: Some(vec![encode(&Fr::from(0)); 4]),
    };
    let catalog: [u64; 4] = std::array::from_fn(|_| OsRng.gen_range(10..40));
    save(root.join("issuer-only/catalog.json"), &catalog)?;
    let e = issue(&policy, &req, provider, &catalog)?;
    let key: SF = load_bin(root.join("agents/agent-0.secret"))?;
    let e = agent_sign(&policy, key, e)?;
    let c = Local {
        policy,
        event: e.clone(),
    };
    let cs = ConstraintSystem::new_ref();
    c.clone().generate_constraints(cs.clone())?;
    if !cs.is_satisfied()? {
        return Err("genesis local circuit".into());
    }
    let t = Instant::now();
    let pk = Groth16::<Bn254>::generate_random_parameters_with_reduction(c.clone(), &mut OsRng)?;
    save_bin(root.join("params/local.pk"), &pk)?;
    write_proving_cache(root, &pk)?;
    save_bin(root.join("params/local.vk"), &pk.vk)?;
    let proof = Groth16::<Bn254>::create_random_proof_with_reduction(c, &pk, &mut OsRng)?;
    save(
        root.join("genesis.json"),
        &Packet {
            public: e.public.clone(),
            proof: encode(&proof),
        },
    )?;
    save(
        root.join("expected.json"),
        &json!({"session":e.public[4],"policy":e.public[5],"order":e.public[6],"budget":e.public[18],"registry":e.public[19],"root_role":0,"root_kind":1,"steps":4,"final":e.public[11]}),
    )?;
    save(
        root.join("local-setup.json"),
        &json!({"constraints":cs.num_constraints(),"setup_and_genesis_ms":t.elapsed().as_secs_f64()*1000.,"public_inputs":WIDTH,"agent_capacity":16,"byte_commitments":"canonical decimal JSON SHA256/248 with 128-bit salt"}),
    )?;
    Ok(())
}

pub fn write_proving_cache(root: &Path, pk: &ProvingKey<Bn254>) -> Result<()> {
    let mut bytes = vec![];
    pk.serialize_with_mode(&mut bytes, Compress::No)?;
    fs::write(
        root.join("params/local.pk.raw.sha256"),
        hex::encode(Sha256::digest(&bytes)),
    )?;
    fs::write(root.join("params/local.pk.raw"), bytes)?;
    Ok(())
}
pub fn load_proving_key(root: &Path) -> Result<ProvingKey<Bn254>> {
    let bytes = fs::read(root.join("params/local.pk.raw"))?;
    let expected = fs::read_to_string(root.join("params/local.pk.raw.sha256"))?;
    if hex::encode(Sha256::digest(&bytes)) != expected.trim() {
        return Err("proving cache digest mismatch".into());
    }
    let mut reader = bytes.as_slice();
    let pk = ProvingKey::<Bn254>::deserialize_with_mode(&mut reader, Compress::No, Validate::No)?;
    if !reader.is_empty() {
        return Err("proving cache suffix".into());
    }
    Ok(pk)
}

#[cfg(all(test, feature = "envelope"))]
mod envelope_tests {
    use super::*;
    use ark_ff::{Field, One};

    fn fixture(amount: u64) -> (Policy, PrivateEvent) {
        let provider = SF::from(3);
        let authority = SF::from(5);
        let agent = SF::from(7);
        let pk = |s| encode(&(EP::generator() * s).into_affine());
        let policy = Policy {
            version: POLICY_VERSION.into(),
            provider: pk(provider),
            authority: pk(authority),
        };
        let salt = encode(&Fr::from(23));
        let request = Request {
            op: 0,
            task: 2,
            attempt: 0,
            role: 1,
            session: encode(&Fr::from(11)),
            order: encode(&Fr::from(13)),
            registry_keys: vec![pk(SF::from(2)), pk(agent)],
            kind: 0,
            children: [0; 8],
            sku: 1,
            inputs: [500, 0, 500],
            input_salts: [salt.clone(), salt.clone(), salt.clone()],
            output_salt: salt,
            envelope_digests: Some((1..=4).map(|i| encode(&Fr::from(i))).collect()),
        };
        let event = issue(&policy, &request, provider, &[amount; 4]).unwrap();
        let event = agent_sign(&policy, agent, event).unwrap();
        (policy, event)
    }
    fn satisfied(policy: &Policy, event: PrivateEvent) -> bool {
        let cs = ConstraintSystem::new_ref();
        if (Local {
            policy: policy.clone(),
            event,
        })
        .generate_constraints(cs.clone())
        .is_err()
        {
            return false;
        }
        cs.is_satisfied().unwrap()
    }
    #[test]
    fn raw_envelope_rejects_digest_limb_range_and_endorsement_substitution() {
        let (policy, event) = fixture(20);
        assert!(satisfied(&policy, event.clone()));
        for i in 0..4 {
            let mut bad = event.clone();
            bad.envelope.digests[i] = encode(&Fr::from(100));
            assert!(!satisfied(&policy, bad));
        }
        let mut bad = event.clone();
        bad.envelope.digests.swap(0, 2);
        assert!(!satisfied(&policy, bad));
        let mut bad = event.clone();
        bad.envelope.digests[0] = encode(&Fr::from(2).pow([128]));
        assert!(!satisfied(&policy, bad));
        let (_, mut replacement) = fixture(21);
        replacement.envelope = event.envelope.clone();
        assert!(!satisfied(&policy, replacement));
        let mut bad = event.clone();
        bad.envelope.signature = event.provider_sig.clone();
        assert!(!satisfied(&policy, bad));
        let mut bad = event;
        bad.envelope.digests.push(encode(&Fr::one()));
        assert!(!satisfied(&policy, bad));
    }
}
