//! One committed ordinary R1CS proof, without a secondary-curve IVC verifier.
//! Verifier reconstructs u=1 and comm_E=identity; it never accepts a relaxed
//! error commitment or u supplied by an adversary.
use crate::{
    nova::{fq, nf},
    Result,
};
use arecibo::{
    provider::Bn256EngineZM as E,
    r1cs::{
        R1CSInstance, R1CSShape, R1CSWitness, RelaxedR1CSInstance, RelaxedR1CSWitness, SparseMatrix,
    },
    traits::{commitment::CommitmentEngineTrait, snark::RelaxedR1CSSNARKTrait, Engine},
};
use ark_bn254::Fr;
use ark_relations::r1cs::ConstraintSystemRef;
use ff::Field;
use halo2curves::bn256::Fr as F;
use serde::{Deserialize, Serialize};
pub type CE = <E as Engine>::CE;
pub type CK = <CE as CommitmentEngineTrait<E>>::CommitmentKey;
pub type Comm = <CE as CommitmentEngineTrait<E>>::Commitment;
pub type Argument = arecibo::spartan::ppsnark::RelaxedR1CSSNARK<E, crate::projection::EE>;
pub type PK = <Argument as RelaxedR1CSSNARKTrait<E>>::ProverKey;
pub type VK = <Argument as RelaxedR1CSSNARKTrait<E>>::VerifierKey;
#[derive(Serialize, Deserialize)]
pub struct Compiled {
    pub shape: R1CSShape<E>,
    pub w: Vec<F>,
    pub public: Vec<F>,
    pub constraints: usize,
    pub variables: usize,
    pub original_constraints: usize,
    pub original_variables: usize,
    pub nonzero: usize,
}
pub fn compile(cs: ConstraintSystemRef<Fr>) -> Result<Compiled> {
    cs.finalize();
    if !cs.is_satisfied()? {
        return Err(format!("global R1CS unsatisfied {:?}", cs.which_is_unsatisfied()?).into());
    }
    let m = cs.to_matrices().ok_or("R1CS matrices")?;
    let assignments = cs.borrow().ok_or("R1CS assignments")?;
    let io = (m.num_instance_variables - 1).max(2).next_power_of_two();
    let size = m
        .num_constraints
        .max(m.num_witness_variables)
        .max(io + 1)
        .next_power_of_two();
    let convert = |matrix: &Vec<Vec<(Fr, usize)>>| {
        let mut entries = vec![];
        for (row, items) in matrix.iter().enumerate() {
            let mut sorted = items
                .iter()
                .map(|(v, j)| {
                    let col = if *j < m.num_instance_variables {
                        size + *j
                    } else {
                        *j - m.num_instance_variables
                    };
                    (col, nf(*v))
                })
                .collect::<Vec<_>>();
            sorted.sort_by_key(|x| x.0);
            entries.extend(sorted.into_iter().map(|(col, v)| (row, col, v)));
        }
        SparseMatrix::new(&entries, size, size + io + 1)
    };
    let a = convert(&m.a);
    let b = convert(&m.b);
    let c = convert(&m.c);
    let nz = a.data.len() + b.data.len() + c.data.len();
    let shape = R1CSShape::new(size, size, io, a, b, c)?;
    let mut w = assignments
        .witness_assignment
        .iter()
        .copied()
        .map(nf)
        .collect::<Vec<_>>();
    w.resize(size, F::ZERO);
    let mut public = assignments.instance_assignment[1..]
        .iter()
        .copied()
        .map(nf)
        .collect::<Vec<_>>();
    public.resize(io, F::ZERO);
    Ok(Compiled {
        shape,
        w,
        public,
        constraints: size,
        variables: size,
        original_constraints: m.num_constraints,
        original_variables: m.num_witness_variables,
        nonzero: nz,
    })
}
pub fn setup(compiled: &Compiled) -> Result<(CK, PK, VK)> {
    let size = compiled
        .nonzero
        .max(2 * compiled.variables)
        .max(compiled.constraints)
        .next_power_of_two();
    let ck = <CE as CommitmentEngineTrait<E>>::setup(b"ProofRelay/v7/global-state", size);
    let (pk, vk) = Argument::setup(&ck, &compiled.shape)?;
    Ok((ck, pk, vk))
}
pub fn prove(ck: &CK, pk: &PK, compiled: &Compiled) -> Result<(Comm, Argument)> {
    let w = R1CSWitness::new(&compiled.shape, compiled.w.clone())?;
    let comm = w.commit(ck);
    let ordinary = R1CSInstance::new(&compiled.shape, comm, compiled.public.clone())?;
    let instance = RelaxedR1CSInstance::from_r1cs_instance(ck, &compiled.shape, ordinary);
    let witness = RelaxedR1CSWitness::from_r1cs_witness(&compiled.shape, w);
    compiled.shape.is_sat_relaxed(ck, &instance, &witness)?;
    let proof = Argument::prove(ck, pk, &compiled.shape, &instance, &witness)?;
    Ok((comm, proof))
}
pub fn verify(vk: &VK, comm: &Comm, public: &[F], proof: &Argument) -> Result<()> {
    crate::wire::commitment(comm)?;
    let instance = RelaxedR1CSInstance::from_r1cs_instance_unchecked(comm, public);
    proof.verify(vk, &instance)?;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::{alloc::AllocVar, eq::EqGadget, fields::fp::FpVar};
    use ark_relations::r1cs::ConstraintSystem;
    #[test]
    fn one_witness_commitment_links_real_spartan_argument_and_projection() {
        let cs = ConstraintSystem::new_ref();
        let rows = 2;
        for _ in 0..32*rows {
            let zero=FpVar::new_witness(cs.clone(),||Ok(Fr::from(0))).unwrap();
            zero.enforce_equal(&FpVar::Constant(Fr::from(0))).unwrap();
        }
        let mut values = vec![];
        for j in 0..32 {
            for i in 0..rows {
                let value = if j < 26 {
                    Fr::from((j * rows + i + 1) as u64)
                } else {
                    Fr::from(0)
                };
                values.push(FpVar::new_witness(cs.clone(), || Ok(value)).unwrap());
            }
        }
        let product = FpVar::new_input(cs.clone(), || Ok(Fr::from(2))).unwrap();
        (&values[0] * &values[1]).enforce_equal(&product).unwrap();
        for v in &values[52..] {
            v.enforce_equal(&FpVar::new_witness(cs.clone(), || Ok(Fr::from(0))).unwrap())
                .unwrap();
        }
        let compiled = compile(cs).unwrap();
        let (ck, pk, vk) = setup(&compiled).unwrap();
        let (comm, argument) = prove(&ck, &pk, &compiled).unwrap();
        verify(&vk, &comm, &compiled.public, &argument).unwrap();
        let context = b"ordinary-R1CS-and-certified-input-projection";
        let r =
            crate::projection::weights_challenge(context, &comm, rows, compiled.variables).unwrap();
        let sums = crate::projection::column_sums(&compiled.w, rows, r).unwrap();
        let bridge = crate::projection::prove(
            &ck,
            pk.evaluation_key(),
            context,
            &comm,
            &compiled.w,
            rows,
            r,
            &sums,
        )
        .unwrap();
        crate::projection::verify(
            vk.evaluation_key(),
            context,
            &comm,
            rows,
            compiled.variables,
            r,
            &sums,
            &bridge,
        )
        .unwrap();
        // A real, otherwise valid opening must reject a substituted bound.
        use group::Curve;
        let mut wrong_degree = bridge.clone();
        wrong_degree.opening.degree_c = (halo2curves::bn256::G1::from(wrong_degree.opening.degree_c) + halo2curves::bn256::G1::generator()).to_affine();
        assert!(crate::projection::verify(vk.evaluation_key(),context,&comm,rows,compiled.variables,r,&sums,&wrong_degree).is_err());
        let mut bad = compiled.public.clone();
        bad[0] += F::ONE;
        assert!(verify(&vk, &comm, &bad, &argument).is_err());
        let mut altered = compiled.w.clone();
        altered[10] += F::ONE;
        let other = <CE as CommitmentEngineTrait<E>>::commit(&ck, &altered);
        assert!(verify(&vk, &other, &compiled.public, &argument).is_err());
        assert!(crate::projection::verify(
            vk.evaluation_key(),
            context,
            &other,
            rows,
            compiled.variables,
            r,
            &sums,
            &bridge
        )
        .is_err());
        // Field conversion is exact; no cross-field alias enters the bridge.
        assert_eq!(nf(fq(compiled.w[0])), compiled.w[0]);
    }
    #[test]
    fn wrapper_rejects_a_valid_relaxed_zero_instance_proof() {
        let cs = ConstraintSystem::new_ref();
        let x = FpVar::new_witness(cs.clone(), || Ok(Fr::from(1))).unwrap();
        let public = FpVar::new_input(cs.clone(), || Ok(Fr::from(0))).unwrap();
        (&x * &x).enforce_equal(&(&public + Fr::from(1))).unwrap();
        let compiled = compile(cs).unwrap();
        let (ck, pk, vk) = setup(&compiled).unwrap();
        let instance = RelaxedR1CSInstance::default(&ck, &compiled.shape);
        let witness = RelaxedR1CSWitness::default(&compiled.shape);
        compiled
            .shape
            .is_sat_relaxed(&ck, &instance, &witness)
            .unwrap();
        let proof = Argument::prove(&ck, &pk, &compiled.shape, &instance, &witness).unwrap();
        proof.verify(&vk, &instance).unwrap();
        let zero_commit =
            <CE as CommitmentEngineTrait<E>>::commit(&ck, &vec![F::ZERO; compiled.variables]);
        assert!(verify(
            &vk,
            &zero_commit,
            &vec![F::ZERO; compiled.public.len()],
            &proof
        )
        .is_err());
    }
}
