//! Exact read-only lookup. Permute the complete public table together with all
//! queries, enforce nondecreasing bounded addresses and equal adjacent values
//! at equal addresses. Every address has a table row, so no query is unanchored.
use crate::{conservation::range, routing};
use ark_bn254::Fr;
use ark_ff::Zero;
use ark_r1cs_std::{
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
type V = FpVar<Fr>;
pub fn constrain(
    cs: ConstraintSystemRef<Fr>,
    code: &[Vec<V>],
    queries: &[Vec<V>],
    native_pcs: &[usize],
) -> Result<(), SynthesisError> {
    let p = code.len();
    let width = code.first().map_or(0, |r| r.len() + 1);
    if p == 0
        || !p.is_power_of_two()
        || queries.len() != native_pcs.len()
        || queries.iter().any(|r| r.len() != width)
        || native_pcs.iter().any(|i| *i >= p)
    {
        return Err(SynthesisError::Unsatisfiable);
    }
    let bits = p.trailing_zeros() as usize;
    let mut rows = code
        .iter()
        .enumerate()
        .map(|(i, row)| [vec![V::constant(Fr::from(i as u64))], row.clone()].concat())
        .collect::<Vec<_>>();
    let mut addresses = (0..p).collect::<Vec<_>>();
    for (q, pc) in queries.iter().zip(native_pcs) {
        range(&q[0], bits)?;
        rows.push(q.clone());
        addresses.push(*pc);
    }
    let k = rows.len().next_power_of_two();
    rows.resize(k, rows[0].clone());
    addresses.resize(k, 0);
    let mut order = (0..k).collect::<Vec<_>>();
    order.sort_by_key(|i| addresses[*i]);
    let mut permutation = vec![0; k];
    for (output, input) in order.iter().enumerate() {
        permutation[*input] = output;
    }
    let routing = routing::route(&permutation).map_err(|_| SynthesisError::Unsatisfiable)?;
    let sorted = routing::constrain(cs, &rows, &routing)?;
    for pair in sorted.windows(2) {
        let a = &pair[0];
        let b = &pair[1];
        range(&(&b[0] - &a[0]), bits)?;
        let same = a[0].is_eq(&b[0])?;
        for j in 1..width {
            (V::from(same.clone()) * (&a[j] - &b[j])).enforce_equal(&V::zero())?;
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::alloc::AllocVar;
    use ark_relations::r1cs::ConstraintSystem;
    #[test]
    fn exact_lookup_rejects_changed_field_and_changed_address() {
        for attack in 0..3 {
            let cs = ConstraintSystem::new_ref();
            let code = (0..4)
                .map(|i| {
                    (0..7)
                        .map(|j| {
                            V::new_input(cs.clone(), || Ok(Fr::from((i * 10 + j + 1) as u64)))
                                .unwrap()
                        })
                        .collect()
                })
                .collect::<Vec<_>>();
            let mut q =
                vec![
                    V::new_witness(cs.clone(), || Ok(Fr::from(if attack == 2 { 3 } else { 2 })))
                        .unwrap(),
                ];
            for j in 0..7 {
                q.push(
                    V::new_witness(cs.clone(), || {
                        Ok(Fr::from(
                            (21 + j + usize::from(attack == 1 && j == 5)) as u64,
                        ))
                    })
                    .unwrap(),
                );
            }
            constrain(cs.clone(), &code, &[q], &[2]).unwrap();
            assert_eq!(cs.is_satisfied().unwrap(), attack == 0);
        }
    }
}
