//! Fixed canonical JSON, not a general JSON parser. Digest uses 248 bits.
use ark_bn254::Fr;
use ark_crypto_primitives::crh::sha256::constraints::Sha256Gadget;
use ark_ff::{BigInteger, PrimeField};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    uint8::UInt8,
    ToBitsGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
use rand::{rngs::OsRng, RngCore};
use sha2::{Digest, Sha256};
pub fn native(value: u64, salt: Fr, domain: u64) -> Fr {
    let (tag, payload) = if domain == crate::local::STATE {
        (
            b"PR:SJ1:".as_slice(),
            format!("{{\"balance\":\"{value:010}\"}}"),
        )
    } else {
        (
            b"PR:RJ1:".as_slice(),
            format!("{{\"delta\":\"{value:05}\"}}"),
        )
    };
    assert!(domain == crate::local::STATE || domain == crate::local::RESPONSE);
    assert!(domain != crate::local::RESPONSE || value < 100000);
    let sb = salt.into_bigint().to_bytes_le();
    assert!(sb[16..].iter().all(|x| *x == 0));
    let mut bytes = Vec::from(tag);
    bytes.extend(payload.as_bytes());
    bytes.extend(&sb[..16]);
    let d = Sha256::digest(&bytes);
    Fr::from_le_bytes_mod_order(&d[..31])
}
pub fn gadget(
    cs: ConstraintSystemRef<Fr>,
    value: u64,
    value_var: &FpVar<Fr>,
    salt: &FpVar<Fr>,
    domain: u64,
) -> Result<FpVar<Fr>, SynthesisError> {
    let (tag, prefix, width) = if domain == crate::local::STATE {
        (b"PR:SJ1:".as_slice(), b"{\"balance\":\"".as_slice(), 10)
    } else {
        (b"PR:RJ1:".as_slice(), b"{\"delta\":\"".as_slice(), 5)
    };
    if value >= 10u64.pow(width) {
        return Err(SynthesisError::Unsatisfiable);
    }
    let digits = format!("{value:0width$}", width = width as usize);
    let mut bytes: Vec<UInt8<Fr>> = tag
        .iter()
        .chain(prefix)
        .map(|b| UInt8::constant(*b))
        .collect();
    let mut number = FpVar::constant(Fr::from(0));
    for b in digits.bytes() {
        let onehot: Vec<_> = (0..10)
            .map(|i| Boolean::new_witness(cs.clone(), || Ok(i == (b - b'0') as usize)))
            .collect::<Result<_, _>>()?;
        let sum = onehot
            .iter()
            .cloned()
            .map(FpVar::from)
            .fold(FpVar::constant(Fr::from(0)), |a, b| a + b);
        sum.enforce_equal(&FpVar::constant(Fr::from(1)))?;
        let digit = onehot
            .iter()
            .enumerate()
            .map(|(i, b)| FpVar::from(b.clone()) * Fr::from(i as u64))
            .fold(FpVar::constant(Fr::from(0)), |a, b| a + b);
        let ascii = UInt8::new_witness(cs.clone(), || Ok(b))?;
        Boolean::le_bits_to_fp_var(&ascii.to_bits_le()?)?
            .enforce_equal(&(&digit + Fr::from(48)))?;
        number = number * Fr::from(10) + digit;
        bytes.push(ascii);
    }
    number.enforce_equal(value_var)?;
    bytes.extend([UInt8::constant(b'"'), UInt8::constant(b'}')]);
    let sb = salt.to_bits_le()?;
    for bit in &sb[128..] {
        bit.enforce_equal(&Boolean::FALSE)?
    }
    for chunk in sb[..128].chunks(8) {
        bytes.push(UInt8::from_bits_le(chunk))
    }
    assert!(bytes.len() < 56);
    let digest = Sha256Gadget::digest(&bytes)?;
    let mut bits = vec![];
    for b in &digest.0[..31] {
        bits.extend(b.to_bits_le()?)
    }
    Boolean::le_bits_to_fp_var(&bits)
}
pub fn salt() -> Fr {
    let mut bytes = [0u8; 16];
    OsRng.fill_bytes(&mut bytes);
    Fr::from_le_bytes_mod_order(&bytes)
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::R1CSVar;
    use ark_relations::r1cs::ConstraintSystem;
    #[test]
    fn json_hash_and_parser_binding() {
        for domain in [crate::local::STATE, crate::local::RESPONSE] {
            for wrong in [false, true] {
                let cs = ConstraintSystem::new_ref();
                let v =
                    FpVar::new_witness(cs.clone(), || Ok(Fr::from(if wrong { 124 } else { 123 })))
                        .unwrap();
                let s = FpVar::new_witness(cs.clone(), || Ok(Fr::from(77))).unwrap();
                let out = gadget(cs.clone(), 123, &v, &s, domain).unwrap();
                assert_eq!(out.value().unwrap(), native(123, Fr::from(77), domain));
                assert_eq!(cs.is_satisfied().unwrap(), !wrong)
            }
        }
    }
}
