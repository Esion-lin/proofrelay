//! The theorem requires actual group and field elements at the wire boundary.
//! halo2curves serde uses raw coordinates, so outer points need explicit checks.
use crate::{committed,Result};
use halo2curves::{bn256::{G1Affine,Fq},CurveAffine,CurveExt};
use ff::Field;
pub fn point(p:&G1Affine)->Result<()> {if !bool::from(p.is_on_curve()){return Err("off-curve received G1 point".into());}Ok(())}
pub fn commitment(c:&committed::Comm)->Result<()> {if !bool::from(c.group().is_on_curve()){return Err("off-curve received witness commitment".into());}Ok(())}
pub fn read_bounded(path:impl AsRef<std::path::Path>,max:usize)->Result<Vec<u8>> {
 use std::io::Read;
 let mut bytes=Vec::new();std::fs::File::open(path)?.take((max+1)as u64).read_to_end(&mut bytes)?;
 if bytes.len()>max{return Err("untrusted input length".into());}Ok(bytes)
}
#[cfg(test)]
mod tests {
 use super::*;
 #[test]fn raw_wire_rejects_noncanonical_fields_and_off_curve_points(){
  let modulus=[0x43e1f593f0000001u64,0x2833e84879b97091,0xb85045b68181585d,0x30644e72e131a029];
  assert!(bincode::deserialize::<halo2curves::bn256::Fr>(&bincode::serialize(&modulus).unwrap()).is_err());
  let base_modulus=[0x3c208c16d87cfd47u64,0x97816a916871ca8d,0xb85045b68181585d,0x30644e72e131a029];
  assert!(bincode::deserialize::<Fq>(&bincode::serialize(&base_modulus).unwrap()).is_err());
  let bad=G1Affine{x:Fq::ONE,y:Fq::ONE};assert!(point(&bad).is_err());
 }
}
