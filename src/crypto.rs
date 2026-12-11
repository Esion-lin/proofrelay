use crate::Result;
use ark_bn254::Fr;
use ark_crypto_primitives::sponge::{
    constraints::CryptographicSpongeVar,
    poseidon::{
        constraints::PoseidonSpongeVar, traits::find_poseidon_ark_and_mds, PoseidonConfig,
        PoseidonSponge,
    },
    CryptographicSponge,
};
use ark_ec::{CurveGroup, Group};
use ark_ed_on_bn254::{
    constraints::EdwardsVar, EdwardsAffine as EA, EdwardsProjective as EP, Fr as SF,
};
use ark_ff::{BigInteger, PrimeField, UniformRand};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    groups::CurveVar,
    ToBitsGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use std::{fs, path::Path, sync::OnceLock};
pub fn config() -> &'static PoseidonConfig<Fr> {
    static C: OnceLock<PoseidonConfig<Fr>> = OnceLock::new();
    C.get_or_init(|| {
        let (ark, mds) = find_poseidon_ark_and_mds::<Fr>(Fr::MODULUS_BIT_SIZE as u64, 2, 8, 57, 0);
        PoseidonConfig::new(8, 57, 5, mds, ark, 2, 1)
    })
}
pub fn hash(v: &[Fr]) -> Fr {
    let mut s = PoseidonSponge::new(config());
    s.absorb(&v.to_vec());
    s.squeeze_field_elements::<Fr>(1)[0]
}
pub fn hash_var(
    cs: ConstraintSystemRef<Fr>,
    v: &[FpVar<Fr>],
) -> std::result::Result<FpVar<Fr>, SynthesisError> {
    let mut s = PoseidonSpongeVar::new(cs, config());
    s.absorb(&v.to_vec())?;
    Ok(s.squeeze_field_elements(1)?[0].clone())
}
pub fn encode<T: CanonicalSerialize>(x: &T) -> String {
    let mut b = vec![];
    x.serialize_compressed(&mut b).unwrap();
    hex::encode(b)
}
pub fn decode<T: CanonicalDeserialize>(s: &str) -> Result<T> {
    let b = hex::decode(s)?;
    let mut r = b.as_slice();
    let x = T::deserialize_compressed(&mut r)?;
    if !r.is_empty() {
        return Err("trailing canonical bytes".into());
    }
    Ok(x)
}
pub fn save<T: Serialize>(p: impl AsRef<Path>, x: &T) -> Result<()> {
    fs::write(p, serde_json::to_vec_pretty(x)?)?;
    Ok(())
}
pub fn load<T: for<'a> Deserialize<'a>>(p: impl AsRef<Path>) -> Result<T> {
    let bytes = crate::wire::read_bounded(p,16*1024*1024)?;
    if bytes.len() > 16 * 1024 * 1024 {
        return Err("JSON input limit".into());
    }
    // Value's default map parser overwrites duplicate keys. A recursive first
    // pass rejects ambiguity even for expected claims represented as Value.
    serde_json::from_slice::<UniqueJson>(&bytes)?;
    Ok(serde_json::from_slice(&bytes)?)
}
struct UniqueJson;
impl<'de> Deserialize<'de> for UniqueJson {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = UniqueJson;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("JSON with unique object keys")
            }
            fn visit_bool<E: serde::de::Error>(
                self,
                _: bool,
            ) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_i64<E: serde::de::Error>(self, _: i64) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_u64<E: serde::de::Error>(self, _: u64) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_f64<E: serde::de::Error>(self, _: f64) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_str<E: serde::de::Error>(self, _: &str) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_unit<E: serde::de::Error>(self) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut a: A,
            ) -> std::result::Result<UniqueJson, A::Error> {
                while a.next_element::<UniqueJson>()?.is_some() {}
                Ok(UniqueJson)
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut a: A,
            ) -> std::result::Result<UniqueJson, A::Error> {
                let mut keys = std::collections::BTreeSet::new();
                while let Some(key) = a.next_key::<String>()? {
                    if !keys.insert(key) {
                        return Err(serde::de::Error::custom("duplicate JSON key"));
                    }
                    a.next_value::<UniqueJson>()?;
                }
                Ok(UniqueJson)
            }
        }
        d.deserialize_any(Visitor)
    }
}
pub fn save_bin<T: CanonicalSerialize>(p: impl AsRef<Path>, x: &T) -> Result<()> {
    let mut b = vec![];
    x.serialize_compressed(&mut b)?;
    fs::write(p, b)?;
    Ok(())
}
pub fn load_bin<T: CanonicalDeserialize>(p: impl AsRef<Path>) -> Result<T> {
    let b = fs::read(p)?;
    let mut r = b.as_slice();
    let x = T::deserialize_compressed(&mut r)?;
    if !r.is_empty() {
        return Err("trailing binary data".into());
    }
    Ok(x)
}
fn sf_fr(x: SF) -> Fr {
    Fr::from_le_bytes_mod_order(&x.into_bigint().to_bytes_le())
}
pub fn canonical_bits<S: PrimeField, H: PrimeField>(
    bits: &[Boolean<H>],
) -> std::result::Result<(), SynthesisError> {
    let mut bound = S::MODULUS.as_ref().to_vec();
    bound[0] -= 1;
    Boolean::enforce_smaller_or_equal_than_le(bits, bound)?;
    Ok(())
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signature {
    pub r: String,
    pub s: String,
}
pub fn sign(sk: SF, msg: Fr) -> Signature {
    let pk = (EP::generator() * sk).into_affine();
    let k = SF::rand(&mut OsRng);
    let r = (EP::generator() * k).into_affine();
    let h = hash(&[Fr::from(0x534947), r.x, r.y, pk.x, pk.y, msg]);
    let b = h.into_bigint().to_bytes_le();
    let e = SF::from_le_bytes_mod_order(&b[..16]);
    Signature {
        r: encode(&r),
        s: encode(&(k + e * sk)),
    }
}
pub fn check_sig(
    cs: ConstraintSystemRef<Fr>,
    pv: EdwardsVar,
    msg: FpVar<Fr>,
    sig: &Signature,
) -> std::result::Result<(), SynthesisError> {
    let r: EA = decode(&sig.r).map_err(|_| SynthesisError::Unsatisfiable)?;
    let s: SF = decode(&sig.s).map_err(|_| SynthesisError::Unsatisfiable)?;
    let rv = EdwardsVar::new_witness(cs.clone(), || Ok(r))?;
    rv.is_zero()?.enforce_equal(&Boolean::FALSE)?;
    let h = hash_var(
        cs.clone(),
        &[
            FpVar::constant(Fr::from(0x534947)),
            rv.x.clone(),
            rv.y.clone(),
            pv.x.clone(),
            pv.y.clone(),
            msg,
        ],
    )?;
    let hb = h.to_bits_le()?;
    let sb = sf_fr(s).into_bigint().to_bits_le();
    let bits: Vec<_> = sb[..SF::MODULUS_BIT_SIZE as usize]
        .iter()
        .map(|b| Boolean::new_witness(cs.clone(), || Ok(*b)))
        .collect::<std::result::Result<_, _>>()?;
    canonical_bits::<SF, Fr>(&bits)?;
    let g = EdwardsVar::new_constant(cs, EP::generator())?;
    g.scalar_mul_le(bits.iter())?
        .enforce_equal(&(rv + pv.scalar_mul_le(hb[..128].iter())?))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn duplicate_json_keys_are_rejected_recursively() {
        for input in [
            r#"{"goal":1,"goal":2}"#,
            r#"{"nested":[{"count":1,"count":2}]}"#,
        ] {
            assert!(serde_json::from_str::<UniqueJson>(input).is_err());
        }
        assert!(serde_json::from_str::<UniqueJson>(
            r#"{"goal":1,"nested":[true,null,"value",{"count":2}]}"#
        )
        .is_ok());
    }

    use ark_r1cs_std::R1CSVar;
    use ark_relations::r1cs::ConstraintSystem;
    #[test]
    fn native_hash_matches_gadget() {
        let cs = ConstraintSystem::new_ref();
        let x = Fr::rand(&mut OsRng);
        let v = FpVar::new_witness(cs.clone(), || Ok(x)).unwrap();
        assert_eq!(
            hash(&[x]),
            hash_var(cs.clone(), &[v]).unwrap().value().unwrap()
        );
        assert!(cs.is_satisfied().unwrap())
    }
    #[test]
    fn signature_binds_message() {
        let sk = SF::rand(&mut OsRng);
        let pk = (EP::generator() * sk).into_affine();
        let sig = sign(sk, Fr::from(19));
        for (m, expected) in [(19, true), (20, false)] {
            let cs = ConstraintSystem::new_ref();
            let p = EdwardsVar::new_constant(cs.clone(), pk).unwrap();
            let v = FpVar::new_witness(cs.clone(), || Ok(Fr::from(m as u64))).unwrap();
            check_sig(cs.clone(), p, v, &sig).unwrap();
            assert_eq!(cs.is_satisfied().unwrap(), expected)
        }
    }
    #[test]
    fn canonical_decoder_rejects_suffix() {
        let mut s = encode(&Fr::from(1));
        s.push_str("00");
        assert!(decode::<Fr>(&s).is_err())
    }
    #[test]
    fn canonical_scalar_range_rejects_modulus() {
        let cs = ConstraintSystem::<ark_bn254::Fq>::new_ref();
        let b: Vec<_> = Fr::MODULUS
            .to_bits_le()
            .iter()
            .map(|b| Boolean::new_witness(cs.clone(), || Ok(*b)).unwrap())
            .collect();
        canonical_bits::<Fr, ark_bn254::Fq>(&b).unwrap();
        assert!(!cs.is_satisfied().unwrap())
    }
}
