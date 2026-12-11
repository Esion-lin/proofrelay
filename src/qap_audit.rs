//! Audit the actual pinned arkworks QAP map's public-input separation rows.
//! This checks a structural hypothesis of Groth16 weak simulation extraction;
//! it is not a cryptographic audit or evidence that an arbitrary VK matches a circuit.
use crate::{
    crypto::*,
    local::{Local, Policy, PrivateEvent, WIDTH},
    Result,
};
use ark_bn254::{Bn254, Fr};
use ark_ff::{One, Zero};
use ark_groth16::{
    r1cs_to_qap::{LibsnarkReduction, R1CSToQAP},
    VerifyingKey,
};
use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem};
use std::path::Path;
fn check(cs: ark_relations::r1cs::ConstraintSystemRef<Fr>) -> Result<serde_json::Value> {
    cs.finalize();
    let c = cs.num_constraints();
    let public = cs.num_instance_variables();
    let private = cs.num_witness_variables();
    let domain = GeneralEvaluationDomain::<Fr>::new(c + public).ok_or("QAP domain")?;
    for row in 0..public {
        let t = domain.element(c + row);
        let (u, _, _, _, _, _) = LibsnarkReduction::instance_map_with_evaluation::<
            Fr,
            GeneralEvaluationDomain<Fr>,
        >(cs.clone(), &t)?;
        if u.len() != public + private {
            return Err("QAP variable layout".into());
        }
        for (j, v) in u.iter().enumerate() {
            if *v != if j == row { Fr::one() } else { Fr::zero() } {
                return Err("QAP tail is not [I_public | 0_witness]".into());
            }
        }
    }
    Ok(
        serde_json::json!({"status":"pass","reduction":"ark-groth16 0.4.0 LibsnarkReduction","public_columns_including_constant":public,"witness_columns":private,"constraints":c,"qap_domain":domain.size(),"tail_rows_checked":public,"public_tail_rank":public,"witness_tail_zero":true,"public_polynomial_independence":true,"public_witness_span_intersection":"zero","scope":"exact reserved-row condition; not a proof of unknown verification-key provenance"}),
    )
}
pub fn audit(policy_path: &Path, event_path: &Path, vk_path: &Path) -> Result<serde_json::Value> {
    let policy: Policy = load(policy_path)?;
    let event: PrivateEvent = load(event_path)?;
    let cs = ConstraintSystem::new_ref();
    Local { policy, event }.generate_constraints(cs.clone())?;
    if !cs.is_satisfied()? {
        return Err("local approval sample unsatisfied".into());
    }
    let vk: VerifyingKey<Bn254> = load_bin(vk_path)?;
    if cs.num_instance_variables() != WIDTH + 1 || vk.gamma_abc_g1.len() != WIDTH + 1 {
        return Err("local public interface".into());
    }
    let mut result = check(cs)?;
    use sha2::{Digest, Sha256};
    result["approved_local_vk_sha256"] =
        hex::encode(Sha256::digest(std::fs::read(vk_path)?)).into();
    Ok(result)
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::{alloc::AllocVar, eq::EqGadget, fields::fp::FpVar};
    #[test]
    fn actual_libsnark_reduction_adds_separating_rows_even_for_unused_inputs() {
        let cs = ConstraintSystem::new_ref();
        let a = FpVar::new_input(cs.clone(), || Ok(Fr::from(3))).unwrap();
        let _unused = FpVar::new_input(cs.clone(), || Ok(Fr::from(7))).unwrap();
        let w = FpVar::new_witness(cs.clone(), || Ok(Fr::from(3))).unwrap();
        a.enforce_equal(&w).unwrap();
        let result = check(cs).unwrap();
        assert_eq!(result["public_tail_rank"], 3);
        assert_eq!(result["witness_tail_zero"], true);
    }
}

/// Public-only approval path: construct the fixed circuit in setup mode, using
/// placeholders rather than any agent's private event or opening.
pub fn audit_public(policy_path: &Path, vk_path: &Path) -> Result<serde_json::Value> {
    use ark_ec::{CurveGroup, Group};
    use ark_ed_on_bn254::{EdwardsProjective, Fr as SF};
    use ark_relations::r1cs::SynthesisMode;
    let policy: Policy = load(policy_path)?;
    policy.validate()?;
    let point = encode(&EdwardsProjective::generator().into_affine());
    let sig = Signature {
        r: point.clone(),
        s: encode(&SF::from(0u64)),
    };
    let zero = encode(&Fr::zero());
    let event = PrivateEvent {
        public: vec![zero.clone(); WIDTH],
        values: [0; 5],
        salts: std::array::from_fn(|_| zero.clone()),
        provider_sig: sig.clone(),
        agent_sig: sig.clone(),
        agent_key: point,
        registry_path: vec![zero.clone(); 4],
        #[cfg(feature = "envelope")]
        envelope: crate::local::Envelope {
            digests: vec![zero; 4],
            signature: sig,
        },
    };
    let cs = ConstraintSystem::new_ref();
    cs.set_mode(SynthesisMode::Setup);
    Local { policy, event }.generate_constraints(cs.clone())?;
    let vk: VerifyingKey<Bn254> = load_bin(vk_path)?;
    if cs.num_instance_variables() != WIDTH + 1 || vk.gamma_abc_g1.len() != WIDTH + 1 {
        return Err("local public interface".into());
    }
    let mut result = check(cs)?;
    use sha2::{Digest, Sha256};
    result["approved_local_vk_sha256"] =
        hex::encode(Sha256::digest(std::fs::read(vk_path)?)).into();
    result["private_local_witnesses_read"] = false.into();
    result["setup_mode_public_skeleton"] = true.into();
    Ok(result)
}
