//! Per-issuer receipt chain and irreversible, verifier-pinned epoch closure.
//! A signature authenticates a head; an honest, non-rollback issuer service
//! supplies completeness by sealing the epoch and refusing further issuance.
use crate::{
    crypto::*,
    local::{self, Packet, Policy, PrivateEvent},
    Result,
};
use ark_bn254::Fr;
use ark_ec::{AffineRepr, CurveGroup, Group};
use ark_ed_on_bn254::{EdwardsAffine as EA, EdwardsProjective as EP, Fr as SF};
use ark_ff::{BigInteger, PrimeField};
use serde::{Deserialize, Serialize};
pub const START: u64 = 0x4a535433;
pub const LINK: u64 = 0x4a4c4e33;
pub const CLOSE: u64 = 0x4a434c33;
pub fn initial(context: &[Fr], lane: u64) -> Fr {
    hash(&[vec![Fr::from(START), Fr::from(lane)], context.to_vec()].concat())
}
pub fn context(p: &[Fr]) -> Vec<Fr> {
    [4, 5, 6, 18, 19].iter().map(|i| p[*i]).collect()
}
pub fn link(p: &[Fr]) -> Fr {
    hash(
        &[
            vec![Fr::from(LINK), p[24], p[23]],
            p[..23]
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != 11)
                .map(|(_, x)| *x)
                .collect::<Vec<_>>(),
        ]
        .concat(),
    )
}
pub fn initial_state(e: &serde_json::Value) -> Result<Vec<Fr>> {
    let c = ["session", "policy", "order", "budget", "registry"]
        .iter()
        .map(|k| decode(e[*k].as_str().ok_or("context")?))
        .collect::<Result<Vec<Fr>>>()?;
    Ok(vec![
        Fr::from(0),
        crate::relation::embed(initial(&c, 0)),
        Fr::from(0),
        crate::relation::embed(initial(&c, 1)),
    ])
}
pub fn reissue(
    policy: &Policy,
    mut e: PrivateEvent,
    sk: SF,
    seq: u64,
    prev: Fr,
) -> Result<PrivateEvent> {
    if seq == 0 {
        return Err("zero receipt index".into());
    }
    let mut p = e
        .public
        .iter()
        .map(|s| decode(s))
        .collect::<Result<Vec<Fr>>>()?;
    p[23] = Fr::from(seq);
    p[24] = prev;
    p[25] = link(&p);
    e.provider_sig = sign(
        sk,
        local::message(
            &p,
            if p[0] == Fr::from(2) {
                local::CANCEL
            } else {
                local::RCPT
            },
        ),
    );
    #[cfg(feature = "envelope")]
    {
        e.envelope.signature = sign(sk, local::envelope_message(&p, &e.envelope.digests)?);
    }
    e.public = p.iter().map(encode).collect();
    policy.validate()?;
    Ok(e)
}
pub fn advance(old: &[Fr], p: &Packet) -> Result<Vec<Fr>> {
    if old.len() != 4 {
        return Err("journal state width".into());
    }
    let x = p.inputs()?;
    let lane = usize::from(x[0] == Fr::from(2));
    let at = 2 * lane;
    let seq = crate::ledger::num(old[at])
        .checked_add(1)
        .ok_or("receipt count overflow")?;
    if crate::relation::embed(x[23]) != Fr::from(seq)
        || crate::relation::embed(x[24]) != old[at + 1]
    {
        return Err("receipt gap, reorder or issuer-lane mismatch".into());
    }
    let mut next = old.to_vec();
    next[at] = Fr::from(seq);
    next[at + 1] = crate::relation::embed(x[25]);
    Ok(next)
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Seal {
    pub context: Vec<String>,
    pub lane: u64,
    pub count: u64,
    pub head: String,
    pub nonce: String,
    pub signature: Signature,
}
fn seal_message(s: &Seal) -> Result<Fr> {
    if s.context.len() != 5 || s.lane > 1 {
        return Err("seal domain".into());
    }
    Ok(hash(
        &[
            vec![Fr::from(CLOSE), Fr::from(s.lane), Fr::from(s.count)],
            s.context
                .iter()
                .map(|x| decode(x))
                .collect::<Result<Vec<Fr>>>()?,
            vec![decode(&s.head)?, decode(&s.nonce)?],
        ]
        .concat(),
    ))
}
pub fn seal_sign(
    policy: &Policy,
    sk: SF,
    context: Vec<String>,
    lane: u64,
    count: u64,
    head: String,
    nonce: String,
) -> Result<Seal> {
    let expected = if lane == 0 {
        &policy.provider
    } else {
        &policy.authority
    };
    if encode(&(EP::generator() * sk).into_affine()) != *expected {
        return Err("seal signer".into());
    }
    let dummy = sign(sk, Fr::from(0));
    let mut s = Seal {
        context,
        lane,
        count,
        head,
        nonce,
        signature: dummy,
    };
    s.signature = sign(sk, seal_message(&s)?);
    Ok(s)
}
pub(crate) fn signature_valid(pk: EA, msg: Fr, s: &Signature) -> Result<bool> {
    if pk.is_zero() {
        return Ok(false);
    }
    let r: EA = decode(&s.r)?;
    let z: SF = decode(&s.s)?;
    if r.is_zero() {
        return Ok(false);
    }
    let h = hash(&[Fr::from(0x534947u64), r.x, r.y, pk.x, pk.y, msg]);
    let e = SF::from_le_bytes_mod_order(&h.into_bigint().to_bytes_le()[..16]);
    Ok(EP::generator() * z == r.into_group() + pk * e)
}
pub fn verify_seals(
    policy: &Policy,
    e: &serde_json::Value,
    j: &[Fr],
    seals: &[Seal],
) -> Result<()> {
    policy.validate()?;
    if j.len() != 4 || seals.len() != 2 {
        return Err("two issuer seals required".into());
    }
    let expected = ["session", "policy", "order", "budget", "registry"]
        .iter()
        .map(|k| e[*k].as_str().ok_or("context").map(str::to_string))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let registry: Fr = decode(&expected[4])?;
    if policy.digest(registry) != decode::<Fr>(&expected[1])? {
        return Err("seal issuer keys not bound to pinned policy".into());
    }
    let nonce = e["seal_nonce"]
        .as_str()
        .ok_or("verifier-pinned seal nonce")?;
    for lane in 0..2 {
        let s = &seals[lane];
        if s.context != expected
            || s.nonce != nonce
            || s.lane != lane as u64
            || Fr::from(s.count) != j[2 * lane]
            || crate::relation::embed(decode(&s.head)?) != j[2 * lane + 1]
        {
            return Err("sealed epoch does not match certified receipt frontier".into());
        }
        let pk = decode(if lane == 0 {
            &policy.provider
        } else {
            &policy.authority
        })?;
        if !signature_valid(pk, seal_message(s)?, &s.signature)? {
            return Err("invalid issuer close signature".into());
        }
    }
    Ok(())
}
pub fn constrain(
    z: &[ark_r1cs_std::fields::fp::FpVar<Fr>],
    out: &[ark_r1cs_std::fields::fp::FpVar<Fr>],
    inp: &[ark_r1cs_std::fields::fp::FpVar<Fr>],
) -> std::result::Result<(), ark_relations::r1cs::SynthesisError> {
    constrain_bounded(z, out, inp, 64)
}
/// Counter bound specialized to the declared batch capacity.
pub fn constrain_bounded(
    z: &[ark_r1cs_std::fields::fp::FpVar<Fr>],
    out: &[ark_r1cs_std::fields::fp::FpVar<Fr>],
    inp: &[ark_r1cs_std::fields::fp::FpVar<Fr>],
    bits: usize,
) -> std::result::Result<(), ark_relations::r1cs::SynthesisError> {
    use ark_ff::One;
    use ark_r1cs_std::{
        boolean::Boolean,
        eq::EqGadget,
        fields::{fp::FpVar, FieldVar},
        select::CondSelectGadget,
        ToBitsGadget,
    };
    let cancel = inp[0].is_eq(&FpVar::constant(Fr::from(2)))?;
    let count = FpVar::conditionally_select(&cancel, &z[2], &z[0])?;
    let head = FpVar::conditionally_select(&cancel, &z[3], &z[1])?;
    for j in [0, 2] {
        crate::conservation::range(&z[j], bits)?;
        crate::conservation::range(&out[j], bits)?;
    }
    inp[23].enforce_equal(&(count + Fr::one()))?;
    inp[24].enforce_equal(&head)?;
    out[0].enforce_equal(&FpVar::conditionally_select(&cancel, &z[0], &inp[23])?)?;
    out[1].enforce_equal(&FpVar::conditionally_select(&cancel, &z[1], &inp[25])?)?;
    out[2].enforce_equal(&FpVar::conditionally_select(&cancel, &inp[23], &z[2])?)?;
    out[3].enforce_equal(&FpVar::conditionally_select(&cancel, &inp[25], &z[3])?)?;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::UniformRand;
    use rand::rngs::OsRng;
    #[test]
    fn seals_bind_both_frontiers_context_nonce_and_signer() {
        let sk0 = SF::rand(&mut OsRng);
        let sk1 = SF::rand(&mut OsRng);
        let policy = Policy {
            version: local::POLICY_VERSION.into(),
            provider: encode(&(EP::generator() * sk0).into_affine()),
            authority: encode(&(EP::generator() * sk1).into_affine()),
        };
        let keys = ["session", "policy", "order", "budget", "registry"];
        let mut context = (1..=5)
            .map(|n| encode(&Fr::from(n as u64)))
            .collect::<Vec<_>>();
        context[1] = encode(&policy.digest(Fr::from(5)));
        let mut e = serde_json::json!({"seal_nonce":encode(&Fr::from(99))});
        for (k, v) in keys.iter().zip(&context) {
            e[*k] = v.clone().into();
        }
        let initial = initial_state(&e).unwrap();
        let mut state = initial.clone();
        for lane in [0, 1, 0, 0, 1] {
            let at = 2 * lane;
            let mut x = vec![Fr::from(0); 26];
            x[0] = Fr::from(if lane == 1 { 2 } else { 0 });
            for (i, v) in [4, 5, 6, 18, 19].iter().zip(&context) {
                x[*i] = decode(v).unwrap();
            }
            x[23] = Fr::from(crate::ledger::num(state[at]) + 1);
            x[24] = Fr::from_le_bytes_mod_order(&state[at + 1].into_bigint().to_bytes_le());
            x[25] = link(&x);
            let p = Packet {
                public: x.iter().map(encode).collect(),
                proof: String::new(),
            };
            let next = advance(&state, &p).unwrap();
            assert!(advance(&next, &p).is_err());
            state = next;
        }
        let seals = (0..2)
            .map(|lane| {
                seal_sign(
                    &policy,
                    if lane == 0 { sk0 } else { sk1 },
                    context.clone(),
                    lane as u64,
                    crate::ledger::num(state[2 * lane]),
                    encode(&Fr::from_le_bytes_mod_order(
                        &state[2 * lane + 1].into_bigint().to_bytes_le(),
                    )),
                    e["seal_nonce"].as_str().unwrap().into(),
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        verify_seals(&policy, &e, &state, &seals).unwrap();
        assert!(verify_seals(&policy, &e, &initial, &seals).is_err());
        let attack_sk = SF::rand(&mut OsRng);
        let mut attack_policy = policy.clone();
        attack_policy.provider = encode(&(EP::generator() * attack_sk).into_affine());
        let mut forged = seals.clone();
        forged[0] = seal_sign(
            &attack_policy,
            attack_sk,
            context.clone(),
            0,
            seals[0].count,
            seals[0].head.clone(),
            seals[0].nonce.clone(),
        )
        .unwrap();
        assert!(verify_seals(&attack_policy, &e, &state, &forged).is_err());
        for kind in 0..7 {
            let mut s = seals.clone();
            match kind {
                0 => s[0].count += 1,
                1 => s[0].head = encode(&Fr::from(17)),
                2 => s[0].nonce = encode(&Fr::from(18)),
                3 => s[0].context[2] = encode(&Fr::from(19)),
                4 => s.swap(0, 1),
                5 => s[0].signature = s[1].signature.clone(),
                _ => s.pop().map(|_| ()).unwrap(),
            };
            assert!(verify_seals(&policy, &e, &state, &s).is_err());
        }
    }
}
