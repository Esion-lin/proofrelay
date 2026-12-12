//! v25: an attested original-message bridge between source and native aggregation.
//! The recorder computes deterministic views, never an execution verdict.
use crate::{
    batch,
    crypto::*,
    local::{Packet, Policy},
    Result,
};
use ark_bn254::{Bn254, Fr};
use ark_ec::{pairing::Pairing, CurveGroup, Group};
use ark_ff::{BigInteger, Field, One, PrimeField, Zero};
use ark_groth16::{prepare_verifying_key, Groth16, Proof, ProvingKey, VerifyingKey};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    select::CondSelectGadget,
};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256, Sha512};
use snarkpack::{proof::AggregateProof, srs::GenericSRS, Transcript};
use std::{fs, path::Path, time::Instant};
#[path = "packet_finality.rs"]
pub mod packet_finality;
const VERSION: &str = "ProofRelay/v25/attested-bridge";
const D_INIT: u64 = 0x5842523235;
const D_ROW: u64 = 0x5852573235;
type V = FpVar<Fr>;
type SR<T> = std::result::Result<T, SynthesisError>;
pub(crate) fn dec(x: Fr) -> String {
    x.into_bigint().to_string()
}
fn read_fr(s: &str) -> Result<Fr> {
    let x: Fr = s.parse().map_err(|_| "field parse")?;
    if dec(x) != s {
        return Err("noncanonical decimal field".into());
    }
    Ok(x)
}
fn digest(p: impl AsRef<Path>) -> Result<String> {
    Ok(hex::encode(Sha256::digest(fs::read(p)?)))
}
fn key_limbs(bundle: &Path) -> Result<Vec<Fr>> {
    let x = Sha256::digest(fs::read(bundle.join("params/local.vk"))?);
    Ok(x.chunks(16).map(Fr::from_le_bytes_mod_order).collect())
}
fn packets(bundle: &Path, n: usize) -> Result<Vec<Packet>> {
    (0..n)
        .map(|i| load(bundle.join(format!("packets/event-{i}.json"))))
        .collect()
}
fn padded_proofs(ps: &[Packet], b: usize) -> Result<Vec<Proof<Bn254>>> {
    if ps.is_empty() || ps.len() > b {
        return Err("padding dimensions".into());
    }
    let mut p = ps
        .iter()
        .map(|x| decode::<Proof<Bn254>>(&x.proof))
        .collect::<Result<Vec<_>>>()?;
    p.resize(b, p[0].clone());
    Ok(p)
}
fn statements(ps: &[Packet]) -> Result<Vec<Vec<Fr>>> {
    ps.iter().map(Packet::inputs).collect()
}
fn statement_root(u: &[Fr], key: &[Fr], xs: &[Vec<Fr>], b: usize) -> Fr {
    let mut init = vec![
        Fr::from(D_INIT),
        Fr::from(xs.len() as u64),
        Fr::from(b as u64),
        hash(u),
    ];
    init.extend_from_slice(key);
    let mut d = hash_wide(&init);
    for (i, x) in xs.iter().enumerate() {
        let mut v = vec![Fr::from(D_ROW), d, Fr::from(i as u64)];
        v.extend(x);
        d = hash_wide(&v);
    }
    d
}
fn sums(xs: &[Vec<Fr>], b: usize, r: Fr) -> Vec<Fr> {
    let mut s = vec![Fr::zero(); 26];
    let mut w = Fr::one();
    for i in 0..b {
        for j in 0..26 {
            s[j] += w * xs[if i < xs.len() { i } else { 0 }][j];
        }
        w *= r;
    }
    s
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Body {
    version: String,
    events: usize,
    capacity: usize,
    program: usize,
    context_digest: String,
    local_key: String,
    aggregate_srs: String,
    pub(crate) archive_root: String,
    archive_sha256: String,
    statement_root: String,
    com_ab: String,
    com_c: String,
    challenge: String,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    body: Body,
    signature: Signature,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Meta {
    version: String,
    pub(crate) bounds: batch::Bounds,
    local_key: String,
    source_shape: String,
    pk_sha256: String,
    vk_sha256: String,
    srs_sha256: String,
    aggregate_vk_sha256: String,
    constraints: usize,
    public_inputs: usize,
}
fn srs(keys: &Path) -> Result<GenericSRS<Bn254>> {
    Ok(GenericSRS::read(
        fs::read(keys.join("aggregate.srs"))?.as_slice(),
    )?)
}
fn recorded_views(bundle: &Path, n: usize, keys: &Path) -> Result<(Body, Vec<Packet>)> {
    let meta: Meta = load(keys.join("manifest.json"))?;
    let b = meta.bounds.events;
    if n == 0 || n > b || !b.is_power_of_two() {
        return Err("bridge dimensions".into());
    }
    let u = crate::archive_anchor::public(bundle, meta.bounds)?;
    if u[0] != Fr::from(n as u64) || digest(bundle.join("params/local.vk"))? != meta.local_key {
        return Err("bridge public context/key".into());
    }
    let ps = packets(bundle, n)?;
    let xs = statements(&ps)?;
    let proofs = padded_proofs(&ps, b)?;
    let srs_bytes = fs::read(keys.join("aggregate.srs"))?;
    if hex::encode(Sha256::digest(&srs_bytes)) != meta.srs_sha256 {
        return Err("recording SRS does not match approved digest".into());
    }
    let (psrs, _) = GenericSRS::<Bn254>::read(srs_bytes.as_slice())?.specialize(b);
    let (ab, c) = snarkpack::precommit_proofs(&psrs, &proofs)?;
    let mut full = b"ProofRelay/v25/canonical-full-message\0".to_vec();
    full.extend((n as u64).to_le_bytes());
    full.extend((b as u64).to_le_bytes());
    full.extend((meta.bounds.program as u64).to_le_bytes());
    full.extend(hex::decode(&meta.local_key)?);
    full.extend(hex::decode(&meta.srs_sha256)?);
    u.serialize_compressed(&mut full)?;
    for i in 0..n {
        xs[i].serialize_compressed(&mut full)?;
        proofs[i].serialize_compressed(&mut full)?;
    }
    ab.serialize_compressed(&mut full)?;
    c.serialize_compressed(&mut full)?;
    let archive_sha256 = hex::encode(Sha256::digest(&full));
    let mut counter = 0u64;
    let r = loop {
        let mut h = Sha512::new();
        h.update(b"ProofRelay/v25/nonzero-batch-challenge\0");
        h.update(&full);
        h.update(counter.to_le_bytes());
        let x = Fr::from_le_bytes_mod_order(&h.finalize());
        if !x.is_zero() {
            break x;
        }
        counter += 1;
    };
    Ok((Body {
        version: VERSION.into(),
        events: n,
        capacity: b,
        program: meta.bounds.program,
        context_digest: dec(hash(&u)),
        local_key: meta.local_key,
        aggregate_srs: meta.srs_sha256,
        archive_root: dec(crate::archive_anchor::packet_root(bundle, &ps, &u)?),
        archive_sha256,
        statement_root: dec(statement_root(&u, &key_limbs(bundle)?, &xs, b)),
        com_ab: encode(&ab),
        com_c: encode(&c),
        challenge: dec(r),
    }, ps))
}
fn signing_message(b: &Body) -> Result<Fr> {
    let d = Sha256::digest(serde_json::to_vec(b)?);
    Ok(hash(
        &[
            vec![Fr::from(0x4253473235u64)],
            d.chunks(16).map(Fr::from_le_bytes_mod_order).collect(),
        ]
        .concat(),
    ))
}
pub fn capture(bundle: &Path, n: usize, keys: &Path, issuer: &Path, out: &Path) -> Result<Value> {
    let t = Instant::now();
    if out.exists() {
        return Err("record exists".into());
    }
    let (b, original_packets) = recorded_views(bundle, n, keys)?;
    let sk = load_bin(issuer.join("issuer-only/authority.secret"))?;
    let policy: Policy = load(bundle.join("policy.json"))?;
    if encode(&(ark_ed_on_bn254::EdwardsProjective::generator() * sk).into_affine())
        != policy.authority
    {
        return Err("recorder key".into());
    }
    let log = out.with_extension("recorded.json");
    {
        use std::io::Write;
        let mut f = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&log)?;
        f.write_all(&serde_json::to_vec(
            &json!({"body":b,"packets":original_packets}),
        )?)?;
        f.sync_all()?;
        fs::File::open(log.parent().ok_or("log directory")?)?.sync_all()?;
    }
    let signature = sign(sk, signing_message(&b)?);
    save(out, &Record { body: b, signature })?;
    Ok(
        json!({"status":"pass","record_ms":t.elapsed().as_secs_f64()*1000.,"record_bytes":fs::metadata(out)?.len(),"local_equations_checked":false,"source_execution_checked":false,"trusted_randomness_or_chronology":false}),
    )
}
// Only the first scalar is supplied by the attested full-message hash. MT-IPP
// rounds remain Fiat--Shamir challenges over all prior commitments/messages.
struct BridgeTranscript {
    inner: merlin::Transcript,
    r: Fr,
    used: bool,
}
impl BridgeTranscript {
    fn new(b: &Body) -> Self {
        let mut inner = merlin::Transcript::new(b"ProofRelay/v25/MT-IPP");
        inner.append_message(b"attested-body", &serde_json::to_vec(b).unwrap());
        Self {
            inner,
            r: read_fr(&b.challenge).unwrap(),
            used: false,
        }
    }
}
impl Transcript for BridgeTranscript {
    fn domain_sep(&mut self) {
        self.inner.domain_sep()
    }
    fn append<S: CanonicalSerialize>(&mut self, label: &'static [u8], point: &S) {
        self.inner.append(label, point)
    }
    fn challenge_scalar<F: Field>(&mut self, label: &'static [u8]) -> F {
        if label == b"r-random-fiatshamir" {
            assert!(!self.used);
            self.used = true;
            let mut bytes = vec![];
            self.r.serialize_compressed(&mut bytes).unwrap();
            self.inner.append_message(b"attested-nonzero-r", &bytes);
            F::from_random_bytes(&bytes).expect("same scalar field")
        } else {
            self.inner.challenge_scalar(label)
        }
    }
}
#[derive(Clone)]
struct Circuit {
    data: batch::Native,
    bounds: batch::Bounds,
    u: Vec<Fr>,
    key: Vec<Fr>,
    b: usize,
    d: Fr,
    r: Fr,
    s: Vec<Fr>,
    view: Fr,
    view_routing: crate::routing::Routing,
    // A distinct approved verifier key selects this relation at setup.
    packet_leaves: Option<Vec<[Fr; 2]>>,
    role_counts: [u16; 16],
    role_directory: Option<Fr>,
}
fn prefix(cs: ConstraintSystemRef<Fr>, b: usize, count: Fr) -> SR<Vec<Boolean<Fr>>> {
    let n = count.into_bigint().as_ref()[0] as usize;
    let bits = (0..b)
        .map(|i| Boolean::new_witness(cs.clone(), || Ok(i < n)))
        .collect::<SR<Vec<_>>>()?;
    for i in 1..b {
        bits[i]
            .and(&bits[i - 1].not())?
            .enforce_equal(&Boolean::FALSE)?;
    }
    Ok(bits)
}
impl ConstraintSynthesizer<Fr> for Circuit {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> SR<()> {
        let (u, trace, a) =
            batch::synthesize_into(cs.clone(), &self.data, self.bounds, true, true)
                .map_err(|_| SynthesisError::Unsatisfiable)?;
        if u.len() != self.u.len() {
            return Err(SynthesisError::Unsatisfiable);
        }
        let d = V::new_input(cs.clone(), || Ok(self.d))?;
        let r = if self.packet_leaves.is_none() {
            V::new_input(cs.clone(), || Ok(self.r))?
        } else {
            V::one()
        };
        let s = self
            .s
            .iter()
            .map(|x| V::new_input(cs.clone(), || Ok(*x)))
            .collect::<SR<Vec<_>>>()?;
        let view = V::new_input(cs.clone(), || Ok(self.view))?;
        let counts = if self.packet_leaves.is_some() {
            Some(V::new_input(cs.clone(), || Ok(packet_finality::pack_counts(&self.role_counts, self.b)))?)
        } else { None };
        let directory = self.role_directory
            .map(|v| V::new_input(cs.clone(), || Ok(v)))
            .transpose()?;
        let row = |i: usize| -> Vec<V> { (0..26).map(|j| trace[j][i].clone()).collect() };
        if let Some(digests) = &self.packet_leaves {
            packet_finality::constrain_tree(cs.clone(), &a, digests, row, directory.as_ref())?
                .enforce_equal(&d)?;
            packet_finality::constrain_counts(&a, self.b, row)?.enforce_equal(counts.as_ref().unwrap())?;
        } else {
            let rinv = V::new_witness(cs.clone(), || {
                self.r.inverse().ok_or(SynthesisError::Unsatisfiable)
            })?;
            (&r * rinv).enforce_equal(&V::one())?;
            let x0 = row(0);
            let mut init = vec![
                V::constant(Fr::from(D_INIT)),
                u[0].clone(),
                V::constant(Fr::from(self.b as u64)),
                hash_var(cs.clone(), &u)?,
            ];
            init.extend(self.key.iter().map(|x| V::constant(*x)));
            let mut running = hash_var_wide(cs.clone(), &init)?;
            let mut weights = V::one();
            let mut weighted = vec![V::zero(); 26];
            for i in 0..self.b {
                let xi = row(i);
                let fields = [
                    vec![
                        V::constant(Fr::from(D_ROW)),
                        running.clone(),
                        V::constant(Fr::from(i as u64)),
                    ],
                    xi.clone(),
                ]
                .concat();
                let next = hash_var_wide(cs.clone(), &fields)?;
                running = V::conditionally_select(&a[i], &next, &running)?;
                for j in 0..26 {
                    weighted[j] += &weights * V::conditionally_select(&a[i], &xi[j], &x0[j])?;
                }
                weights *= &r;
            }
            running.enforce_equal(&d)?;
            for j in 0..26 {
                weighted[j].enforce_equal(&s[j])?;
            }
        }
        let lane0 = prefix(cs.clone(), self.b, self.u[18])?;
        lane0
            .iter()
            .fold(V::zero(), |z, x| z + V::from(x.clone()))
            .enforce_equal(&u[18])?;
        let inv2 = Fr::from(2).inverse().unwrap();
        let mut src_rows = Vec::with_capacity(self.b);
        for i in 0..self.b {
            let xi = row(i);
            let act = V::from(a[i].clone());
            let slane = &xi[0] * (&xi[0] - Fr::one()) * inv2;
            src_rows.push(vec![
                act.clone(),
                &act * &slane,
                &act * &xi[23],
                &act * &xi[0],
                &act * &xi[3],
                &act * &xi[7],
            ]);
        }
        let routed = crate::routing::constrain(cs.clone(), &src_rows, &self.view_routing)?;
        let mut leaves = Vec::with_capacity(self.b);
        for t in 0..self.b {
            let act = V::from(a[t].clone());
            let lane = V::one() - V::from(lane0[t].clone());
            let seq = V::constant(Fr::from((t + 1) as u64)) - &lane * &u[18];
            routed[t][0].enforce_equal(&act)?;
            routed[t][1].enforce_equal(&(&act * &lane))?;
            routed[t][2].enforce_equal(&(&act * &seq))?;
            leaves.push(hash_var(
                cs.clone(),
                &[
                    V::constant(Fr::from(0x564c463232u64)),
                    V::constant(Fr::from(t as u64)),
                    routed[t][3].clone(),
                    routed[t][4].clone(),
                    routed[t][5].clone(),
                ],
            )?);
        }
        let mut level = 0u64;
        while leaves.len() > 1 {
            leaves = leaves
                .chunks(2)
                .map(|p| {
                    hash_var(
                        cs.clone(),
                        &[
                            V::constant(Fr::from(0x564e443232u64)),
                            V::constant(Fr::from(level)),
                            p[0].clone(),
                            p[1].clone(),
                        ],
                    )
                })
                .collect::<SR<Vec<_>>>()?;
            level += 1;
        }
        leaves[0].enforce_equal(&view)?;
        Ok(())
    }
}
fn shape_id(bounds: batch::Bounds) -> String {
    let mut h = Sha256::new();
    h.update(b"ProofRelay/v25/direct-circuit/v1");
    h.update((bounds.events as u64).to_le_bytes());
    h.update((bounds.program as u64).to_le_bytes());
    hex::encode(h.finalize())
}
fn circuit(bundle: &Path, n: usize, bounds: batch::Bounds, r: Fr) -> Result<(Circuit, String)> {
    circuit_with_packets(bundle, n, bounds, r, None)
}
fn circuit_with_packets(
    bundle: &Path,
    n: usize,
    bounds: batch::Bounds,
    r: Fr,
    preloaded: Option<Vec<Packet>>,
) -> Result<(Circuit, String)> {
    let data = match preloaded {
        Some(ps) => batch::load_native_with_packets(bundle, n, bounds, ps)?,
        None => batch::load_native(bundle, n, bounds, false)?,
    };
    let u = batch::public_from_native(&data, bounds)?;
    if u.len() != 22 {
        return Err("source public width".into());
    }
    let id = shape_id(bounds);
    let xs = statements(&data.packets)?;
    let key = key_limbs(bundle)?;
    let n0 = u[18].into_bigint().as_ref()[0] as usize;
    let mut perm = Vec::with_capacity(bounds.events);
    for x in &xs {
        let lane = usize::from(x[0] == Fr::from(2));
        let seq = x[23].into_bigint().as_ref()[0] as usize;
        if seq == 0 {
            return Err("zero receipt sequence".into());
        }
        perm.push(if lane == 0 { seq - 1 } else { n0 + seq - 1 });
    }
    for i in xs.len()..bounds.events {
        perm.push(i);
    }
    let view_routing = crate::routing::route(&perm)?;
    let view = crate::archive_view::tree(&crate::archive_view::rows_packets(
        &data.packets,
        bounds.events,
    )?)
    .last()
    .ok_or("empty view")?[0];
    let c = Circuit {
        data,
        bounds,
        u: u.clone(),
        key: key.clone(),
        b: bounds.events,
        d: statement_root(&u, &key, &xs, bounds.events),
        r,
        s: sums(&xs, bounds.events, r),
        view,
        view_routing,
        packet_leaves: None,
        role_counts: [0; 16],
        role_directory: None,
    };
    Ok((c, id))
}
fn public(c: &Circuit) -> Vec<Fr> {
    [c.u.clone(), vec![c.d, c.r], c.s.clone(), vec![c.view]].concat()
}
pub fn setup(bundle: &Path, n: usize, b: usize, p: usize, keys: &Path) -> Result<Value> {
    if keys.exists() {
        return Err("bridge setup exists".into());
    }
    fs::create_dir_all(keys)?;
    let t = Instant::now();
    let bounds = batch::Bounds {
        events: b,
        program: p,
    };
    bounds.validate()?;
    if b < 2 || !b.is_power_of_two() {
        return Err("power of two capacity >=2".into());
    }
    let (c, id) = circuit(bundle, n, bounds, Fr::one())?;
    let cs = ark_relations::r1cs::ConstraintSystem::new_ref();
    c.clone().generate_constraints(cs.clone())?;
    if !cs.is_satisfied()? {
        return Err(format!("bridge relation {:?}", cs.which_is_unsatisfied()?).into());
    }
    cs.finalize();
    let constraints = cs.num_constraints();
    let publics = public(&c).len();
    let cm = cs.to_matrices().ok_or("bridge matrices")?;
    let nonzero = cm.a_num_non_zero + cm.b_num_non_zero + cm.c_num_non_zero;
    let synthesis_ms = t.elapsed().as_secs_f64() * 1000.;
    drop(cm);
    drop(cs);
    let pk = Groth16::<Bn254>::generate_random_parameters_with_reduction(c, &mut OsRng)?;
    save_bin(keys.join("source.vk"), &pk.vk)?;
    {
        use std::io::Write;
        let mut writer = std::io::BufWriter::with_capacity(
            8 * 1024 * 1024,
            fs::File::create(keys.join("source.pk"))?,
        );
        pk.serialize_uncompressed(&mut writer)?;
        writer.flush()?;
    }
    let sr = snarkpack::srs::setup_fake_srs::<Bn254, _>(&mut OsRng, b);
    let mut f = fs::File::create(keys.join("aggregate.srs"))?;
    sr.write(&mut f)?;
    let (_, vk) = sr.specialize(b);
    save_bin(keys.join("aggregate.vk"), &vk)?;
    let meta = Meta {
        version: VERSION.into(),
        bounds,
        local_key: digest(bundle.join("params/local.vk"))?,
        source_shape: id,
        pk_sha256: digest(keys.join("source.pk"))?,
        vk_sha256: digest(keys.join("source.vk"))?,
        srs_sha256: digest(keys.join("aggregate.srs"))?,
        aggregate_vk_sha256: digest(keys.join("aggregate.vk"))?,
        constraints,
        public_inputs: publics,
    };
    save(keys.join("manifest.json"), &meta)?;
    Ok(
        json!({"status":"pass","constraints":constraints,"nonzero":nonzero,"public_inputs":publics,"synthesis_ms":synthesis_ms,"setup_total_ms":t.elapsed().as_secs_f64()*1000.,"source_pk_bytes":fs::metadata(keys.join("source.pk"))?.len(),"source_vk_bytes":fs::metadata(keys.join("source.vk"))?.len(),"aggregate_srs_bytes":fs::metadata(keys.join("aggregate.srs"))?.len(),"capacity":b,"program_capacity":p,"pairings_in_source_circuit":false,"single_party_research_setup":true}),
    )
}
pub fn prove(bundle: &Path, n: usize, keys: &Path, out: &Path) -> Result<Value> {
    if out.exists() {
        return Err("certificate exists".into());
    }
    fs::create_dir_all(out)?;
    let t = Instant::now();
    let m: Meta = load(keys.join("manifest.json"))?;
    let (prep_res, pk_res) = std::thread::scope(|scope| {
        let pk_handle = scope.spawn(|| {
            let t1 = Instant::now();
            let pk = load_approved_pk(keys, &m)?;
            Ok::<_, Box<dyn std::error::Error + Send + Sync>>((pk, t1.elapsed().as_secs_f64() * 1000.))
        });
        let prep = (|| -> Result<_> {
            let t0 = Instant::now();
            let (b, ps) = recorded_views(bundle, n, keys)?;
            let r = read_fr(&b.challenge)?;
            let (c, id) = circuit_with_packets(bundle, n, m.bounds, r, Some(ps.clone()))?;
            if id != m.source_shape || dec(c.d) != b.statement_root {
                return Err("approved source shape/row digest".into());
            }
            Ok((b, ps, c, t0.elapsed().as_secs_f64() * 1000.))
        })();
        let pk = pk_handle
            .join()
            .map_err(|_| -> Box<dyn std::error::Error + Send + Sync> { "pk load thread panicked".into() })
            .and_then(|r| r);
        (prep, pk)
    });
    let (b, ps, c, synthesis_ms) = prep_res?;
    let (pk, load_ms) = pk_res.map_err(|e| -> Box<dyn std::error::Error> { e })?;
    let prep_wall_ms = t.elapsed().as_secs_f64() * 1000.;
    let pubvals = public(&c);
    let out_sums: Vec<String> = c.s.iter().map(|x| dec(*x)).collect();
    let out_view = dec(c.view);
    let t2 = Instant::now();
    let proof = Groth16::<Bn254>::create_random_proof_with_reduction(c, &pk, &mut OsRng)?;
    if !Groth16::<Bn254>::verify_proof(&prepare_verifying_key(&pk.vk), &proof, &pubvals)? {
        return Err("self verification".into());
    }
    let source_prove_ms = t2.elapsed().as_secs_f64() * 1000.;
    let proofs = padded_proofs(&ps, m.bounds.events)?;
    let (psrs, _) = srs(keys)?.specialize(m.bounds.events);
    let t3 = Instant::now();
    let aggregate = snarkpack::aggregate_proofs(&psrs, &mut BridgeTranscript::new(&b), &proofs)?;
    let aggregate_ms = t3.elapsed().as_secs_f64() * 1000.;
    if encode(&aggregate.com_ab) != b.com_ab || encode(&aggregate.com_c) != b.com_c {
        return Err("aggregate record commitment".into());
    }
    save_bin(out.join("source.bin"), &proof)?;
    save_bin(out.join("aggregate.bin"), &aggregate)?;
    save(
        out.join("outputs.json"),
        &json!({"sums":out_sums,"view_root":out_view}),
    )?;
    save(out.join("unsigned-record.json"), &b)?;
    Ok(
        json!({"status":"pass","events":n,"capacity":m.bounds.events,"synthesis_and_record_views_ms":synthesis_ms,"key_load_ms":load_ms,"prep_wall_ms":prep_wall_ms,"source_prove_ms":source_prove_ms,"aggregate_ms":aggregate_ms,"total_prove_ms":t.elapsed().as_secs_f64()*1000.,"source_proof_bytes":fs::metadata(out.join("source.bin"))?.len(),"aggregate_bytes":fs::metadata(out.join("aggregate.bin"))?.len(),"agent_private_witnesses_read":false,"local_proofs_reissued":false,"proof_before_record_signature":true}),
    )
}
pub(crate) fn approved(
    bundle: &Path,
    n: usize,
    keys: &Path,
    record: &Path,
) -> Result<(Meta, Body, Vec<Fr>)> {
    let rec: Record = load(record)?;
    let policy: Policy = load(bundle.join("policy.json"))?;
    if !crate::journal::signature_valid(
        decode(&policy.authority)?,
        signing_message(&rec.body)?,
        &rec.signature,
    )? {
        return Err("bridge record signature".into());
    }
    validate_body(bundle, n, keys, rec.body)
}
fn validate_body(bundle: &Path, n: usize, keys: &Path, b: Body) -> Result<(Meta, Body, Vec<Fr>)> {
    let m: Meta = load(keys.join("manifest.json"))?;
    let u = crate::archive_anchor::public(bundle, m.bounds)?;
    let expected: Value = load(bundle.join("expected.json"))?;
    if bundle.join(format!("expected-{n}.json")).exists()
        && expected != load::<Value>(bundle.join(format!("expected-{n}.json")))?
    {
        return Err("pinned context copies differ".into());
    }
    if m.version != VERSION
        || b.version != VERSION
        || b.events != n
        || b.capacity != m.bounds.events
        || b.program != m.bounds.program
        || b.local_key != m.local_key
        || digest(bundle.join("params/local.vk"))? != m.local_key
        || b.aggregate_srs != m.srs_sha256
        || digest(keys.join("source.vk"))? != m.vk_sha256
        || digest(keys.join("aggregate.vk"))? != m.aggregate_vk_sha256
        || b.context_digest != dec(hash(&u))
        || u[0] != Fr::from(n as u64)
    {
        return Err("approved bridge context/key".into());
    }
    if read_fr(&b.challenge)?.is_zero() {
        return Err("zero challenge".into());
    }
    read_fr(&b.statement_root)?;
    read_fr(&b.archive_root)?;
    Ok((m, b, u))
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Outputs {
    sums: Vec<String>,
    view_root: String,
}
pub fn verify(bundle: &Path, n: usize, keys: &Path, record: &Path, cert: &Path) -> Result<Value> {
    let t = Instant::now();
    let context = approved(bundle, n, keys, record)?;
    verify_join(bundle, n, keys, cert, context, t, fs::metadata(record)?.len())
}

/// Reconstruct every projection from a packet-root checkpoint. No signature on projections is used.
pub fn verify_from_packets(
    bundle: &Path, n: usize, keys: &Path, packet_keys: &Path, checkpoint: &Path, cert: &Path,
) -> Result<Value> {
    let start = Instant::now();
    let (body, snapshot) = recorded_views(bundle, n, keys)?;
    let context = validate_body(bundle, n, keys, body)?;
    packet_finality::check_snapshot(bundle, packet_keys, checkpoint, snapshot, &context.2, context.0.bounds)?;
    let mut result = verify_join(bundle, n, keys, cert, context, start, fs::metadata(checkpoint)?.len())?;
    result["source_or_packet_archive_read"] = json!(true);
    result["projection_signature_required"] = json!(false);
    // The caller must acquire the linear packet vector in addition to the proof package.
    let package = result.as_object_mut().unwrap().remove("certificate_bytes").unwrap();
    result["proof_and_checkpoint_bytes_excluding_packets"] = package;
    Ok(result)
}

fn verify_join(
    bundle: &Path, n: usize, keys: &Path, cert: &Path, (m,b,u): (Meta, Body, Vec<Fr>),
    t: Instant, origin_bytes: u64,
) -> Result<Value> {
    let o: Outputs = load(cert.join("outputs.json"))?;
    let sums = o
        .sums
        .iter()
        .map(|x| read_fr(x))
        .collect::<Result<Vec<_>>>()?;
    if sums.len() != 26 {
        return Err("sum dimension".into());
    }
    let view = read_fr(&o.view_root)?;
    let pubvals = [
        u,
        vec![read_fr(&b.statement_root)?, read_fr(&b.challenge)?],
        sums.clone(),
        vec![view],
    ]
    .concat();
    let record_ms = t.elapsed().as_secs_f64() * 1000.;
    let vk: VerifyingKey<Bn254> = load_bin(keys.join("source.vk"))?;
    let proof: Proof<Bn254> = load_bin(cert.join("source.bin"))?;
    let t1 = Instant::now();
    if !Groth16::<Bn254>::verify_proof(&prepare_verifying_key(&vk), &proof, &pubvals)? {
        return Err("source bridge proof".into());
    }
    let source_verify_ms = t1.elapsed().as_secs_f64() * 1000.;
    let ag: AggregateProof<Bn254> = load_bin(cert.join("aggregate.bin"))?;
    ag.parsing_check()?;
    if encode(&ag.com_ab) != b.com_ab
        || encode(&ag.com_c) != b.com_c
        || ag.tmipp.gipa.nproofs as usize != m.bounds.events
    {
        return Err("recorded aggregate commitments/count".into());
    }
    let vsrs: snarkpack::srs::VerifierSRS<Bn254> = load_bin(keys.join("aggregate.vk"))?;
    let local: VerifyingKey<Bn254> = load_bin(bundle.join("params/local.vk"))?;
    let t2 = Instant::now();
    snarkpack::verify_with_certified_input_sums(
        &vsrs,
        &prepare_verifying_key(&local),
        &sums,
        &ag,
        OsRng,
        &mut BridgeTranscript::new(&b),
    )?;
    let aggregate_verify_ms = t2.elapsed().as_secs_f64() * 1000.;
    Ok(
        json!({"status":"pass","events":n,"private_computation_authorized":true,"source_execution_certified":true,"certified_view_root":dec(view),"archive_root":b.archive_root,"record_ms":record_ms,"source_verify_ms":source_verify_ms,"aggregate_verify_ms":aggregate_verify_ms,"total_verify_ms":t.elapsed().as_secs_f64()*1000.,"certificate_bytes":origin_bytes+["source.bin","aggregate.bin","outputs.json"].iter().map(|s|fs::metadata(cert.join(s)).unwrap().len()).sum::<u64>(),"agent_private_witnesses_read":false,"source_or_packet_archive_read":false,"pairings_in_source_circuit":false}),
    )
}

pub(crate) fn verify_rows_and_aggregate(
    bundle: &Path,
    keys: &Path,
    m: &Meta,
    b: &Body,
    u: &[Fr],
    xs: &[Vec<Fr>],
    path: &Path,
) -> Result<()> {
    if xs.len() != b.events
        || dec(statement_root(u, &key_limbs(bundle)?, xs, m.bounds.events)) != b.statement_root
    {
        return Err("recorded statement rows".into());
    }
    let ag: AggregateProof<Bn254> = load_bin(path)?;
    ag.parsing_check()?;
    if encode(&ag.com_ab) != b.com_ab
        || encode(&ag.com_c) != b.com_c
        || ag.tmipp.gipa.nproofs as usize != m.bounds.events
    {
        return Err("recorded aggregate commitments/count".into());
    }
    let vsrs: snarkpack::srs::VerifierSRS<Bn254> = load_bin(keys.join("aggregate.vk"))?;
    let local: VerifyingKey<Bn254> = load_bin(bundle.join("params/local.vk"))?;
    let s = sums(xs, m.bounds.events, read_fr(&b.challenge)?);
    snarkpack::verify_with_certified_input_sums(
        &vsrs,
        &prepare_verifying_key(&local),
        &s,
        &ag,
        OsRng,
        &mut BridgeTranscript::new(b),
    )?;
    Ok(())
}

// Proving parameters are locally approved setup output, not received proofs.
// Hash pinning permits skipping repeated subgroup checks of this large key.
fn load_approved_pk(
    keys: &Path,
    m: &Meta,
) -> std::result::Result<ProvingKey<Bn254>, Box<dyn std::error::Error + Send + Sync>> {
    let bytes = fs::read(keys.join("source.pk"))?;
    let (hash_hex, pk_res) = std::thread::scope(|scope| {
        let hash_handle = scope.spawn(|| hex::encode(Sha256::digest(&bytes)));
        let mut reader = bytes.as_slice();
        let pk_res = ProvingKey::<Bn254>::deserialize_uncompressed_unchecked(&mut reader)
            .map_err(|e| -> Box<dyn std::error::Error + Send + Sync> { Box::new(e) })
            .and_then(|pk| {
                if !reader.is_empty() {
                    Err("proving parameter suffix".into())
                } else {
                    Ok(pk)
                }
            });
        let hash_hex = hash_handle.join().unwrap_or_default();
        (hash_hex, pk_res)
    });
    if hash_hex != m.pk_sha256 {
        return Err("approved proving parameter digest".into());
    }
    pk_res
}

// Necessity control: post-challenge public rerandomization cancels two invalid
// equations. Removing commitment pinning would accept this foreign proof vector.
pub fn cancellation_control(
    bundle: &Path,
    n: usize,
    keys: &Path,
    record: &Path,
    out: &Path,
) -> Result<Value> {
    let (m, b, u) = approved(bundle, n, keys, record)?;
    let r = read_fr(&b.challenge)?;
    crate::archive_anchor::forge_after_challenge(bundle, n, m.bounds.events, &b.challenge, out)?;
    let ps = packets(out, n)?;
    let xs = statements(&ps)?;
    let proofs = padded_proofs(&ps, m.bounds.events)?;
    let (psrs, vsrs) = srs(keys)?.specialize(m.bounds.events);
    let ag = snarkpack::aggregate_proofs(&psrs, &mut BridgeTranscript::new(&b), &proofs)?;
    let local: VerifyingKey<Bn254> = load_bin(bundle.join("params/local.vk"))?;
    snarkpack::verify_with_certified_input_sums(
        &vsrs,
        &prepare_verifying_key(&local),
        &sums(&xs, m.bounds.events, r),
        &ag,
        OsRng,
        &mut BridgeTranscript::new(&b),
    )?;
    save_bin(out.join("cancelling-aggregate.bin"), &ag)?;
    let changed = encode(&ag.com_ab) != b.com_ab || encode(&ag.com_c) != b.com_c;
    if !changed {
        return Err("control needs changed commitment".into());
    }
    if verify_rows_and_aggregate(
        bundle,
        keys,
        &m,
        &b,
        &u,
        &xs,
        &out.join("cancelling-aggregate.bin"),
    )
    .is_ok()
    {
        return Err("complete verifier accepted control".into());
    }
    Ok(
        json!({"status":"pass","invalid_original_equations":2,"source_rows_unchanged":true,"record_signature_unchanged":true,"unbound_aggregate_and_source_accept":true,"pinned_commitment_check_rejects":true,"private_witnesses_used":false}),
    )
}
#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> (Circuit, String) {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/envelope");
        circuit(
            &path,
            4,
            batch::Bounds {
                events: 4,
                program: 4,
            },
            Fr::from(7),
        )
        .unwrap()
    }
    fn satisfied(c: Circuit) -> bool {
        let cs = ark_relations::r1cs::ConstraintSystem::new_ref();
        if c.generate_constraints(cs.clone()).is_err() {
            return false;
        }
        cs.is_satisfied().unwrap()
    }
    #[test]
    fn bridge_certifies_rows_sums_and_view() {
        let (c, _) = fixture();
        assert_eq!(public(&c).len(), 51);
        assert!(satisfied(c.clone()));
        let mut x = c.clone();
        x.d += Fr::one();
        assert!(!satisfied(x));
        let mut x = c.clone();
        x.s[2] += Fr::one();
        assert!(!satisfied(x));
        let mut x = c.clone();
        x.view += Fr::one();
        assert!(!satisfied(x));
        let mut x = c;
        x.r = Fr::zero();
        assert!(!satisfied(x));
    }
    #[test]
    fn bridge_keeps_source_equations() {
        let (mut c, _) = fixture();
        let mut x1: Fr = decode(&c.data.packets[0].public[1]).unwrap();
        x1 += Fr::one();
        c.data.packets[0].public[1] = encode(&x1);
        assert!(!satisfied(c));
    }
    #[test]
    fn bridge_rejects_swapped_view_routing() {
        let (mut c, _) = fixture();
        c.view_routing.controls[0] = !c.view_routing.controls[0];
        assert!(!satisfied(c));
    }
    #[test]
    fn bridge_full_message_record_is_strict() {
        assert!(read_fr("01").is_err());
        assert!(read_fr("-1").is_err());
        assert!(read_fr("1").is_ok());
    }
}

// Stronger statement of the missing-pin control: the ACTUAL signed archive has
// false local equations. After its public r is known, construct a fresh vector
// whose weighted equation is true directly from the public verification key.
// This does not forge the signed record or recover a local witness.
pub fn fabricated_vector_control(
    bundle: &Path,
    n: usize,
    keys: &Path,
    record: &Path,
    out: &Path,
) -> Result<Value> {
    let (m, b, u) = approved(bundle, n, keys, record)?;
    if n != m.bounds.events || n < 2 || out.exists() {
        return Err("fabricated-vector control needs unpadded archive and exclusive output".into());
    }
    let ps = packets(bundle, n)?;
    let xs = statements(&ps)?;
    let r = read_fr(&b.challenge)?;
    let ss = sums(&xs, n, r);
    let vk: VerifyingKey<Bn254> = load_bin(bundle.join("params/local.vk"))?;
    let original_valid = ps
        .iter()
        .filter(|p| crate::local::valid(&vk, p).unwrap_or(false))
        .count();
    if original_valid == n {
        return Err("control requires false original equations".into());
    }
    let mut t = Fr::zero();
    let mut power = Fr::one();
    for _ in 0..n {
        t += power;
        power *= r;
    }
    let mut input = vk.gamma_abc_g1[0] * t;
    for (j, s) in ss.iter().enumerate() {
        input += vk.gamma_abc_g1[j + 1] * s;
    }
    let mut fake = vec![Proof::<Bn254>::default(); n];
    fake[0].a = (vk.alpha_g1 * t).into_affine();
    fake[0].b = vk.beta_g2;
    fake[1].a = (input * r.inverse().ok_or("nonzero challenge")?).into_affine();
    fake[1].b = vk.gamma_g2;
    let (psrs, vsrs) = srs(keys)?.specialize(n);
    let ag = snarkpack::aggregate_proofs(&psrs, &mut BridgeTranscript::new(&b), &fake)?;
    snarkpack::verify_with_certified_input_sums(
        &vsrs,
        &prepare_verifying_key(&vk),
        &ss,
        &ag,
        OsRng,
        &mut BridgeTranscript::new(&b),
    )?;
    save_bin(out, &ag)?;
    if verify_rows_and_aggregate(bundle, keys, &m, &b, &u, &xs, out).is_ok() {
        return Err("pinned verifier accepted fabricated vector".into());
    }
    Ok(
        json!({"status":"pass","false_original_equations":n-original_valid,"original_record_unchanged":true,"source_statement_sums_unchanged":true,"unbound_aggregate_accepts":true,"pinned_aggregate_rejects":true,"private_witnesses_used":false,"security_scope":"false original verifier equations; not a claim that the underlying source value statement has no existential witness"}),
    )
}

/// Public research reproduction: regenerate only source proving parameters while
/// retaining the approved native and aggregation keys. The old original-message
/// attestation is reusable because it does not assert a source-SNARK key.
/// The caller explicitly approves the NEW source verifier key for this run.
pub fn refresh_source_key(
    bundle: &Path,
    n: usize,
    approved_keys: &Path,
    new_keys: &Path,
) -> Result<Value> {
    let old: Meta = load(approved_keys.join("manifest.json"))?;
    if old.version != VERSION
        || digest(approved_keys.join("aggregate.srs"))? != old.srs_sha256
        || digest(approved_keys.join("aggregate.vk"))? != old.aggregate_vk_sha256
    {
        return Err("approved aggregate parameters".into());
    }
    let mut result = setup(bundle, n, old.bounds.events, old.bounds.program, new_keys)?;
    let mut new: Meta = load(new_keys.join("manifest.json"))?;
    if new.local_key != old.local_key || new.source_shape != old.source_shape {
        return Err("source/native relation changed".into());
    }
    fs::copy(
        approved_keys.join("aggregate.srs"),
        new_keys.join("aggregate.srs"),
    )?;
    fs::copy(
        approved_keys.join("aggregate.vk"),
        new_keys.join("aggregate.vk"),
    )?;
    new.srs_sha256 = old.srs_sha256;
    new.aggregate_vk_sha256 = old.aggregate_vk_sha256;
    save(new_keys.join("manifest.json"), &new)?;
    result["approved_aggregation_parameters_retained"] = json!(true);
    result["original_record_reusable"] = json!(true);
    result["new_source_verifier_key_requires_local_approval"] = json!(true);
    result["agent_private_witnesses_read"] = json!(false);
    Ok(result)
}

/// Recompute the derived views against an archive identity obtained independently of the record.
pub fn audit_record(bundle:&Path,n:usize,keys:&Path,record:&Path,expected_archive:&str)->Result<Value> {
    let start=Instant::now();
    let (_,signed,_)=approved(bundle,n,keys,record)?;
    let (actual,_)=recorded_views(bundle,n,keys)?;
    if signed.archive_root!=expected_archive || serde_json::to_vec(&actual)?!=serde_json::to_vec(&signed)? {
        return Err("record does not match pinned archive and recomputed views".into());
    }
    Ok(json!({"archive_root":actual.archive_root,"views_match":true,"execution_authorized":false,"audit_ms":start.elapsed().as_secs_f64()*1000.}))
}

/// Preparation cost of the matched aggregate-and-replay comparator on a pinned record.
pub fn aggregate_only(bundle:&Path,n:usize,keys:&Path,record:&Path,out:&Path)->Result<Value>{
    let (m,b,_)=approved(bundle,n,keys,record)?;
    let proof= padded_proofs(&packets(bundle,n)?,m.bounds.events)?;
    let raw=fs::read(keys.join("aggregate.srs"))?;
    if hex::encode(Sha256::digest(&raw))!=m.srs_sha256{return Err("aggregate SRS mismatch".into());}
    let (pk,_)=GenericSRS::<Bn254>::read(raw.as_slice())?.specialize(m.bounds.events);
    let ag=snarkpack::aggregate_proofs(&pk,&mut BridgeTranscript::new(&b),&proof)?;
    if encode(&ag.com_ab)!=b.com_ab || encode(&ag.com_c)!=b.com_c {return Err("aggregate commitment mismatch".into());}
    let f=fs::OpenOptions::new().create_new(true).write(true).open(out)?;
    ag.serialize_compressed(f)?;
    Ok(json!({"aggregate_bytes":fs::metadata(out)?.len()}))
}
