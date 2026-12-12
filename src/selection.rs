//! Versioned source goals: legacy exact-once candidate universe or required subset.
//! The mode is authenticated by source metadata and the signed program context.
use crate::{crypto::*, local::Packet, Result};
use ark_bn254::Fr;
use ark_ff::PrimeField;
use ark_r1cs_std::{
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
};
use ark_relations::r1cs::SynthesisError;
pub const EXACT: &str = "exact_once";
pub const AT_LEAST: &str = "at_least";
pub fn mode(e: &serde_json::Value) -> Result<bool> {
    match e["coverage_mode"].as_str().unwrap_or(EXACT) {
        EXACT => Ok(false),
        AT_LEAST => Ok(true),
        _ => Err("unknown source coverage mode".into()),
    }
}
fn small(x: Fr, bits: usize) -> Result<u64> {
    let n = x.into_bigint().as_ref()[0];
    if n >= (1u64 << bits) || Fr::from(n) != x {
        return Err("coverage integer range".into());
    }
    Ok(n)
}
fn requirement(x: Fr) -> Result<(u16, bool)> {
    let n = small(x, 17)?;
    Ok((n as u16, n >> 16 != 0))
}
pub fn initial(e: &serde_json::Value) -> Result<Vec<Fr>> {
    let mask = e["required_roles"].as_u64().unwrap_or(0);
    if mask > 65535 {
        return Err("required role mask".into());
    }
    Ok(vec![
        Fr::from(0),
        Fr::from(mask + u64::from(mode(e)?) * 65536),
    ])
}
pub fn advance(old: &[Fr], p: &Packet) -> Result<Vec<Fr>> {
    if old.len() != 2 {
        return Err("selection state".into());
    }
    let mut seen = small(old[0], 16)? as u16;
    let (required, at_least) = requirement(old[1])?;
    let x = p.inputs()?;
    if !at_least && seen & !required != 0 {
        return Err("legacy coverage state".into());
    }
    if (at_least || required != 0) && x[0] == Fr::from(0) && x[7] == Fr::from(0) {
        let role = small(x[3], 4)?;
        let bit = 1u16 << role;
        if !at_least && (required & bit == 0 || seen & bit != 0) {
            return Err("legacy unexpected or duplicate role".into());
        }
        seen |= bit;
    }
    Ok(vec![Fr::from(seen as u64), old[1]])
}
pub fn check_goal(e: &serde_json::Value, state: &[Fr], complete: bool) -> Result<()> {
    let init = initial(e)?;
    if state.len() != 2 || state[1] != init[1] {
        return Err("source goal state".into());
    }
    let seen = small(state[0], 16)? as u16;
    let (required, at_least) = requirement(state[1])?;
    if (!at_least && seen & !required != 0) || (complete && seen & required != required) {
        return Err("required roles not covered".into());
    }
    Ok(())
}
pub fn constrain(
    z: &[FpVar<Fr>],
    out: &[FpVar<Fr>],
    x: &[FpVar<Fr>],
) -> std::result::Result<(), SynthesisError> {
    let encoded = crate::conservation::bounded_bits(&z[1], 17)?;
    let enabled = z[1].is_eq(&FpVar::zero())?.not();
    constrain_with_encoded(z, out, x, &encoded, &enabled)
}
pub fn constrain_with_encoded(
    z: &[FpVar<Fr>],
    out: &[FpVar<Fr>],
    x: &[FpVar<Fr>],
    encoded: &[Boolean<Fr>],
    enabled: &Boolean<Fr>,
) -> std::result::Result<(), SynthesisError> {
    let seen = crate::conservation::bounded_bits(&z[0], 16)?;
    let strict = encoded[16].not();
    out[1].enforce_equal(&z[1])?;
    let quote = x[0]
        .is_eq(&FpVar::zero())?
        .and(&x[7].is_eq(&FpVar::zero())?)?
        .and(enabled)?;
    let mut next = vec![];
    for k in 0..16 {
        strict
            .and(&seen[k])?
            .and(&encoded[k].not())?
            .enforce_equal(&Boolean::FALSE)?;
        let selected = quote.and(&x[3].is_eq(&FpVar::constant(Fr::from(k as u64)))?)?;
        strict
            .and(&selected)?
            .and(&seen[k])?
            .enforce_equal(&Boolean::FALSE)?;
        strict
            .and(&selected)?
            .and(&encoded[k].not())?
            .enforce_equal(&Boolean::FALSE)?;
        next.push(seen[k].or(&selected)?);
    }
    out[0].enforce_equal(&Boolean::le_bits_to_fp_var(&next)?)
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::alloc::AllocVar;
    use ark_relations::r1cs::ConstraintSystem;
    fn packet(role: u64) -> Packet {
        let mut x = vec![Fr::from(0); 26];
        x[3] = Fr::from(role);
        Packet {
            public: x.iter().map(encode).collect(),
            proof: String::new(),
        }
    }
    fn check(old: Vec<Fr>, role: u64, next: Vec<Fr>) -> bool {
        let cs = ConstraintSystem::new_ref();
        let z = old
            .iter()
            .map(|v| FpVar::new_witness(cs.clone(), || Ok(*v)).unwrap())
            .collect::<Vec<_>>();
        let out = next
            .iter()
            .map(|v| FpVar::new_witness(cs.clone(), || Ok(*v)).unwrap())
            .collect::<Vec<_>>();
        let x = packet(role)
            .inputs()
            .unwrap()
            .iter()
            .map(|v| FpVar::new_witness(cs.clone(), || Ok(*v)).unwrap())
            .collect::<Vec<_>>();
        constrain(&z, &out, &x).unwrap();
        cs.is_satisfied().unwrap()
    }
    #[test]
    fn versioned_goals_preserve_legacy_rules_and_allow_declared_optional_success() {
        let legacy = serde_json::json!({"required_roles":2});
        let modern = serde_json::json!({"required_roles":2,"coverage_mode":"at_least"});
        for (e, permissive) in [(&legacy, false), (&modern, true)] {
            let start = initial(e).unwrap();
            assert!(check_goal(e, &start, true).is_err());
            let left = advance(&start, &packet(1)).unwrap();
            assert!(check(start, 1, left.clone()));
            check_goal(e, &left, true).unwrap();
            let repeated = advance(&left, &packet(1));
            let optional = advance(&left, &packet(2));
            assert_eq!(repeated.is_ok(), permissive);
            assert_eq!(optional.is_ok(), permissive);
            if permissive {
                let both = optional.unwrap();
                assert!(check(left, 2, both.clone()));
                check_goal(e, &both, true).unwrap();
            } else {
                let bad = vec![Fr::from(6), left[1]];
                assert!(!check(left, 2, bad));
            }
        }
    }
}
