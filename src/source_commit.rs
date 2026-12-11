//! Authenticate the complete source table to its approved root inside R1CS.
//! The table is public evidence to the converter; the final auditor needs only
//! its preapproved root. This is not a claim that the non-hiding proof hides it.
use crate::{
    crypto::{hash, hash_var},
    program,
};
use ark_bn254::Fr;
use ark_ff::Zero;
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    select::CondSelectGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
type V = FpVar<Fr>;
type B = Boolean<Fr>;
pub struct Source {
    pub descriptors: Vec<Vec<V>>,
    pub active: Vec<B>,
}
pub fn constrain(
    cs: ConstraintSystemRef<Fr>,
    code: &program::Compiled,
    capacity: usize,
    root: &V,
    profile: &V,
) -> Result<Source, SynthesisError> {
    if capacity == 0
        || !capacity.is_power_of_two()
        || capacity > 1 << program::DEPTH
        || code.instructions.is_empty()
        || code.instructions.len() > capacity
    {
        return Err(SynthesisError::Unsatisfiable);
    }
    let mut active: Vec<B> = vec![];
    let mut descriptors = vec![];
    let mut leaves = vec![];
    let empty = hash(&[Fr::from(program::EMPTY)]);
    for i in 0..capacity {
        let flag = B::new_witness(cs.clone(), || Ok(i < code.instructions.len()))?;
        if i == 0 {
            flag.enforce_equal(&B::TRUE)?;
        } else {
            flag.and(&active[i - 1].not())?.enforce_equal(&B::FALSE)?;
        }
        let values = if i < code.instructions.len() {
            if code.instructions[i].fields.len() != program::COLS {
                return Err(SynthesisError::Unsatisfiable);
            }
            code.instructions[i]
                .fields
                .iter()
                .map(|x| Fr::from(*x))
                .collect::<Vec<_>>()
        } else {
            vec![Fr::zero(); program::COLS]
        };
        let row = values
            .iter()
            .map(|x| V::new_witness(cs.clone(), || Ok(*x)))
            .collect::<Result<Vec<_>, _>>()?;
        (V::from(flag.clone()) * (&row[0] - Fr::from(i as u64))).enforce_equal(&V::zero())?;
        for cell in &row {
            (V::from(flag.not()) * cell).enforce_equal(&V::zero())?;
        }
        (V::from(flag.clone()) * (&row[16] - profile)).enforce_equal(&V::zero())?;
        let leaf = hash_var(
            cs.clone(),
            &[vec![V::constant(Fr::from(program::LEAF))], row.clone()].concat(),
        )?;
        leaves.push(V::conditionally_select(&flag, &leaf, &V::constant(empty))?);
        descriptors.push(row[1..8].to_vec());
        active.push(flag);
    }
    let mut level = leaves;
    let mut height = 0usize;
    while level.len() > 1 {
        level = level
            .chunks_exact(2)
            .map(|p| {
                hash_var(
                    cs.clone(),
                    &[
                        V::constant(Fr::from(program::NODE)),
                        p[0].clone(),
                        p[1].clone(),
                    ],
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        height += 1;
    }
    let mut empty_subtree = empty;
    for _ in 0..height {
        empty_subtree = hash(&[Fr::from(program::NODE), empty_subtree, empty_subtree]);
    }
    let mut computed = level[0].clone();
    while height < program::DEPTH {
        computed = hash_var(
            cs.clone(),
            &[
                V::constant(Fr::from(program::NODE)),
                computed,
                V::constant(empty_subtree),
            ],
        )?;
        empty_subtree = hash(&[Fr::from(program::NODE), empty_subtree, empty_subtree]);
        height += 1;
    }
    computed.enforce_equal(root)?;
    Ok(Source {
        descriptors,
        active,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_relations::r1cs::ConstraintSystem;
    #[test]
    fn authenticates_active_instructions_and_rejects_an_unused_field_substitution() {
        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("contracts/two-quotes.ir.json");
        let code: program::Compiled = crate::crypto::load(path).unwrap();
        for capacity in [4, 8] {
            for bad in [false, true] {
                let cs = ConstraintSystem::new_ref();
                cs.set_optimization_goal(ark_relations::r1cs::OptimizationGoal::Weight);
                let root = V::new_input(cs.clone(), || {
                    Ok(crate::crypto::decode::<Fr>(&code.root).unwrap())
                })
                .unwrap();
                let mut candidate = code.clone();
                if bad {
                    candidate.instructions[0].fields[16] ^= 1;
                }
                constrain(
                    cs.clone(),
                    &candidate,
                    capacity,
                    &root,
                    &V::constant(Fr::zero()),
                )
                .unwrap();
                assert_eq!(cs.is_satisfied().unwrap(), !bad);
            }
        }
    }
}
