//! Executable algebraic model for the joint-CRS lemma. Representations and
//! auxiliary setup exponents are available to the reduction, not to auditors.
use crate::committed::{CE,Comm};
use arecibo::{provider::Bn256EngineZM as E,traits::commitment::CommitmentEngineTrait};
use ff::Field;
use group::{Curve,Group};
use halo2curves::bn256::{Fr as F,G1};

#[test]
fn canonical_srs_normalizes_independent_auxiliary_points_and_derived_commitments(){
    let ck=<CE as CommitmentEngineTrait<E>>::setup(b"normal-form-model",64);
    assert_eq!(ck.powers_of_g[0],G1::generator().to_affine());
    let mut coefficients=vec![F::ZERO;17];coefficients[2]=F::from(9);coefficients[16]=F::from(3);
    let mut point=<CE as CommitmentEngineTrait<E>>::commit(&ck,&coefficients).group();
    // The reduction generates independent auxiliary setups with known coins.
    // Their scalar exponents need not be disclosed in deployed parameters.
    for (log,weight)in [(F::from(123),F::from(7)),(F::from(91),F::from(11))] {
        point+=G1::generator()*(log*weight);coefficients[0]+=log*weight;
    }
    // Indexed shape commitments have publicly known polynomial expansions.
    let mut shape=vec![F::ZERO;17];shape[4]=F::from(5);shape[8]=F::from(4);
    point+=<CE as CommitmentEngineTrait<E>>::commit(&ck,&shape).group()*F::from(13);
    for (a,b)in coefficients.iter_mut().zip(shape){*a+=F::from(13)*b;}
    assert_eq!(Comm::from_group(point),<CE as CommitmentEngineTrait<E>>::commit(&ck,&coefficients));
}

#[test]
fn zero_and_constant_columns_have_valid_bounded_multilinear_openings(){
    use arecibo::traits::{evaluation::EvaluationEngineTrait,Engine,TranscriptEngineTrait};
    let ck=<CE as CommitmentEngineTrait<E>>::setup(b"zero-column-regression",64);
    let(pk,vk)=arecibo::provider::non_hiding_zeromorph::trim(&ck,8);
    for value in [F::ZERO,F::from(5)] {
        let data=vec![value;8];let comm=<CE as CommitmentEngineTrait<E>>::commit(&ck,&data);
        let point=vec![F::from(2),F::from(3),F::from(4)];
        let mut pt=<E as Engine>::TE::new(b"zero-column-test");
        let proof=<crate::projection::EE as EvaluationEngineTrait<E>>::prove(&ck,&pk,&mut pt,&comm,&data,&point,&value).unwrap();
        let mut vt=<E as Engine>::TE::new(b"zero-column-test");
        <crate::projection::EE as EvaluationEngineTrait<E>>::verify(&vk,&mut vt,&comm,&point,&value,&proof).unwrap();
    }
}

#[test]
fn aggregate_target_field_decoding_is_not_prime_order_membership(){
 use ark_bn254::{Bn254,Fq12,G1Affine,G2Affine};use ark_ec::{pairing::Pairing,AffineRepr};
 let good=Bn254::pairing(G1Affine::generator(),G2Affine::generator()).0;
 assert!(snarkpack::proof::valid_target::<Bn254>(&good));
 assert!(snarkpack::proof::valid_target::<Bn254>(&Fq12::from(1u64)));
 for bad in [Fq12::from(0u64),Fq12::from(2u64)]{
  use ark_serialize::{CanonicalDeserialize,CanonicalSerialize};let mut bytes=Vec::new();bad.serialize_compressed(&mut bytes).unwrap();
  assert!(Fq12::deserialize_compressed(&bytes[..]).is_ok());
  assert!(!snarkpack::proof::valid_target::<Bn254>(&bad));
 }
}
