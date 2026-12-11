//! Guarded exact slices and delegated column evaluations share one pairing check.
use crate::{committed,crypto::*,nova,projection,Result};
use arecibo::{provider::{non_hiding_zeromorph::trim,Bn256EngineZM as E},traits::{commitment::CommitmentEngineTrait,Engine,TranscriptEngineTrait}};
use ff::{Field,PrimeField};
use group::{Curve,Group};
use halo2curves::bn256::{Bn256,Fr as F,G1,G1Affine,G2,G2Affine,G2Prepared,Gt};
use pairing::{MillerLoopResult,MultiMillerLoop};
use rand::rngs::OsRng;
use serde::{Serialize,Deserialize};
use bincode::Options;
use std::path::Path;
#[derive(Clone,Serialize,Deserialize)]
pub struct IndexCommitments{pub columns:Vec<G1Affine>,pub shifted_columns:Vec<G1Affine>}
#[derive(Clone,Serialize,Deserialize)]
pub struct ExactCommitments{pub index:IndexCommitments,pub tail:G1Affine,pub shifted_tail:G1Affine}
#[derive(Clone,Serialize,Deserialize)]
pub enum AuditProof{Exact{commitments:ExactCommitments,opening:G1Affine},Reuse{opening:G1Affine}}
#[derive(Clone,Serialize,Deserialize)]
pub struct CutVK{
 pub rows:usize,pub witness_len:usize,pub srs_degree:usize,
 pub g:G1Affine,pub h:G2Affine,pub tau_h:G2Affine,
 pub offsets:Vec<G2Affine>,pub column_degree_h:G2Affine,pub tail_degree_h:G2Affine,
 pub query_eval:projection::EvalVK,pub full_eval:projection::EvalVK,
}
#[derive(Serialize,Deserialize)]
pub struct QueryPK{pub bases:Vec<G1Affine>,pub eval:projection::EvalPK}
pub fn load(out:&Path)->Result<AuditProof>{
 let b=crate::wire::read_bounded(out.join("cut.bin"),16384)?;
 Ok(bincode::DefaultOptions::new().with_fixint_encoding().with_limit(16384).reject_trailing_bytes().deserialize(&b)?)
}
pub(crate) fn msm(v:&[F],b:&[G1Affine])->G1{use arecibo::provider::AlgebraicGroup;G1::vartime_multiscalar_mul(v,b)}
pub fn keygen(ck:&committed::CK,rows:usize,len:usize,keys:&Path)->Result<()>{
 let d=ck.powers_of_g.len()-1;
 if !rows.is_power_of_two()||rows<2||len<=64*rows||len>d||ck.powers_of_g[0]!=G1::generator().to_affine(){return Err("guarded index dimensions/canonical SRS".into());}
 let(pk,query_eval)=trim(ck,rows);let(full_pk,full_eval)=trim(ck,len);
 let vk=CutVK{rows,witness_len:len,srs_degree:d,g:ck.powers_of_g[0],h:ck.powers_of_h[0],tau_h:ck.powers_of_h[1],offsets:(32..58).map(|j|ck.powers_of_h[j*rows]).chain([ck.powers_of_h[64*rows]]).collect(),column_degree_h:ck.powers_of_h[d+1-rows],tail_degree_h:ck.powers_of_h[d+1-(len-64*rows)],query_eval,full_eval};
 nova::bin_save(keys.join("audit.vk.bin"),&vk)?;nova::bin_save(keys.join("audit-full.pk.bin"),&full_pk)?;
 nova::bin_save(keys.join("audit.pk.bin"),&QueryPK{bases:ck.powers_of_g[..rows].to_vec(),eval:pk})?;Ok(())
}
pub fn precommit(ck:&committed::CK,w:&[F],rows:usize)->Result<IndexCommitments>{
 let d=ck.powers_of_g.len()-1;if w.len()<=64*rows||d+1<w.len(){return Err("guarded index witness shape".into());}
 let mut columns=Vec::new();let mut shifted_columns=Vec::new();
 for j in 0..26{let col=&w[(32+j)*rows..(33+j)*rows];
  columns.push(msm(col,&ck.powers_of_g[..rows]).to_affine());
  shifted_columns.push(msm(col,&ck.powers_of_g[d+1-rows..d+1]).to_affine());}
 Ok(IndexCommitments{columns,shifted_columns})
}
pub fn exact_commit(ck:&committed::CK,w:&[F],rows:usize)->Result<ExactCommitments>{
 if w[..32*rows].iter().chain(&w[58*rows..64*rows]).any(|x|*x!=F::ZERO){return Err("guard/unused trace cells must be zero".into());}
 let index=precommit(ck,w,rows)?;let tail=&w[64*rows..];let d=ck.powers_of_g.len()-1;
 Ok(ExactCommitments{index,tail:msm(tail,&ck.powers_of_g[..tail.len()]).to_affine(),shifted_tail:msm(tail,&ck.powers_of_g[d+1-tail.len()..]).to_affine()})
}
pub fn beta(ctx:&[u8],comm:&committed::Comm,rows:usize,len:usize,r:F,sums:&[F],p:&ExactCommitments)->Result<F>{
 let bytes=bincode::serialize(&(ctx,comm,rows,len,r,sums,p))?;
 let mut tr=<E as Engine>::TE::new(b"ProofRelay/v11/exact-cut-inputs");tr.absorb(b"length",&F::from(bytes.len()as u64));
 let limbs=bytes.chunks(16).map(|b|{let mut x=<F as PrimeField>::Repr::default();x.as_mut()[..b.len()].copy_from_slice(b);Option::<F>::from(F::from_repr(x)).unwrap()}).collect::<Vec<_>>();
 tr.absorb(b"lossless-fixed-cut-and-sums",&limbs.as_slice());Ok(tr.squeeze(b"column-evaluation-batch")?)
}
pub fn opening(ck:&committed::CK,w:&[F],rows:usize,r:F,beta:F,sums:&[F])->Result<G1Affine>{
 if sums.len()!=26||w.len()<64*rows{return Err("short opening dimensions".into());}
 let mut p=vec![F::ZERO;rows];let mut b=F::ONE;let mut value=F::ZERO;
 for j in 0..26{for i in 0..rows{p[i]+=b*w[(32+j)*rows+i];}value+=b*sums[j];b*=beta;}
 let mut q=vec![F::ZERO;rows-1];q[rows-2]=p[rows-1];
 for i in(1..rows-1).rev(){q[i-1]=p[i]+r*q[i];}
 if p[0]+r*q[0]!=value{return Err("short opening false evaluation".into());}
 Ok(msm(&q,&ck.powers_of_g[..rows-1]).to_affine())
}
pub(crate) fn pair(gs:&[G1Affine],hs:&[G2Affine])->bool{
 let hp=hs.iter().copied().map(G2Prepared::from).collect::<Vec<_>>();
 let p=gs.iter().zip(&hp).collect::<Vec<_>>();Bn256::multi_miller_loop(&p).final_exponentiation()==Gt::identity()
}
fn check(index:&IndexCommitments)->Result<()>{
 if index.columns.len()!=26||index.shifted_columns.len()!=26{return Err("column count".into());}
 for p in index.columns.iter().chain(&index.shifted_columns){crate::wire::point(p)?;}Ok(())
}
fn batches(index:&IndexCommitments,sums:&[F],beta:F,z:F)->(G1,G1,G1,F){
 let(mut c,mut d,mut s)=(G1::identity(),G1::identity(),G1::identity());let(mut b,mut u,mut v)=(F::ONE,F::ONE,F::ZERO);
 for j in 0..26{c+=G1::from(index.columns[j])*b;v+=b*sums[j];b*=beta;d+=G1::from(index.columns[j])*u;s+=G1::from(index.shifted_columns[j])*u;u*=z;}(c,d,s,v)
}
pub fn verify_reuse(vk:&CutVK,index:&IndexCommitments,pi:&G1Affine,r:F,beta:F,sums:&[F])->Result<()>{
 check(index)?;crate::wire::point(pi)?;if sums.len()!=26{return Err("column sums".into());}
 let z=F::random(OsRng);let a=F::random(OsRng);let(c,d,s,v)=batches(index,sums,beta,z);
 let tau_minus_r=(G2::from(vk.tau_h)-G2::from(vk.h)*r).to_affine();
 if !pair(&[(c-G1::from(vk.g)*v-s*a).to_affine(),(-G1::from(*pi)).to_affine(),(d*a).to_affine()],&[vk.h,tau_minus_r,vk.column_degree_h]){return Err("reused projection index".into());}Ok(())
}
/// One multi-pairing checks exact decomposition, both strict length families,
/// and the evaluation that substitutes every local public input in SnarkPack.
pub fn verify_exact_at(vk:&CutVK,comm:&committed::Comm,p:&ExactCommitments,pi:&G1Affine,r:F,beta:F,sums:&[F])->Result<()>{
 check(&p.index)?;crate::wire::commitment(comm)?;
 for x in [&p.tail,&p.shifted_tail,pi]{crate::wire::point(x)?;}
 if sums.len()!=26||vk.offsets.len()!=27{return Err("exact cut shape".into());}
 let z=F::random(OsRng);let a=F::random(OsRng);let b=F::random(OsRng);let c=F::random(OsRng);
 let(cb,deg,shift,val)=batches(&p.index,sums,beta,z);
 let mut gs=vec![(comm.group()-shift*a-G1::from(p.shifted_tail)*b+(cb-G1::from(vk.g)*val)*c).to_affine(),(deg*a).to_affine(),(G1::from(p.tail)*b).to_affine(),(-G1::from(*pi)*c).to_affine()];
 let mut hs=vec![vk.h,vk.column_degree_h,vk.tail_degree_h,(G2::from(vk.tau_h)-G2::from(vk.h)*r).to_affine()];
 for j in 0..26{gs.push((-G1::from(p.index.columns[j])).to_affine());hs.push(vk.offsets[j]);}
 gs.push((-G1::from(p.tail)).to_affine());hs.push(vk.offsets[26]);
 if !pair(&gs,&hs){return Err("exact slices / degree / delegated evaluation".into());}Ok(())
}
/// Exact coefficient origin without delegated evaluations; used by the matched
/// small-view commit-and-prove comparator, which has no aggregation input sums.
pub(crate) fn verify_structure(vk:&CutVK,comm:&committed::Comm,p:&ExactCommitments)->Result<()>{
 check(&p.index)?;crate::wire::commitment(comm)?;for c in [&p.tail,&p.shifted_tail]{crate::wire::point(c)?;}
 if vk.offsets.len()!=27{return Err("structure cut dimensions".into());}
 let(z,a,b)=(F::random(OsRng),F::random(OsRng),F::random(OsRng));let(mut low,mut high,mut w)=(G1::identity(),G1::identity(),F::ONE);
 for(c,s)in p.index.columns.iter().zip(&p.index.shifted_columns){low+=G1::from(*c)*w;high+=G1::from(*s)*w;w*=z;}
 let mut gs=vec![(comm.group()-high*a-G1::from(p.shifted_tail)*b).to_affine(),(low*a).to_affine(),(G1::from(p.tail)*b).to_affine()];let mut hs=vec![vk.h,vk.column_degree_h,vk.tail_degree_h];
 for j in 0..26{gs.push((-G1::from(p.index.columns[j])).to_affine());hs.push(vk.offsets[j]);}gs.push((-G1::from(p.tail)).to_affine());hs.push(vk.offsets[26]);
 if !pair(&gs,&hs){return Err("exact small-view structure".into());}Ok(())
}
pub fn load_vk(keys:&Path)->Result<CutVK>{nova::bin_load(keys.join("audit.vk.bin"))}
pub fn query_commit(pk:&QueryPK,values:&[F])->Result<committed::Comm>{
 if values.len()!=pk.bases.len(){return Err("query column length".into());}
 Ok(committed::Comm::from_group(msm(values,&pk.bases)))
}
#[cfg(test)]
mod tests{
 use super::*;
 #[test]
 fn full_srs_spillover_passes_unbounded_decomposition_and_evaluation_but_not_degree_check(){
  let ck=<committed::CE as CommitmentEngineTrait<E>>::setup(b"guard-spillover-test",1024);let rows=4;
  let mut w=vec![F::ZERO;512];for j in 0..26{for i in 0..rows{w[(32+j)*rows+i]=F::from((j+i+1)as u64);}}
  let tmp=std::env::temp_dir().join(format!("guard-spill-{}",rand::random::<u64>()));std::fs::create_dir(&tmp).unwrap();
  keygen(&ck,rows,w.len(),&tmp).unwrap();let vk=load_vk(&tmp).unwrap();
  let comm:committed::Comm=<E as Engine>::CE::commit(&ck,&w);let r=F::from(7);let beta=F::from(11);
  let mut sums=projection::column_sums(&w,rows,r).unwrap();let mut p=exact_commit(&ck,&w,rows).unwrap();let mut pi=opening(&ck,&w,rows,r,beta,&sums).unwrap();
  p.index.columns[0]=(G1::from(p.index.columns[0])+G1::from(ck.powers_of_g[rows])).to_affine();
  p.index.columns[1]=(G1::from(p.index.columns[1])-G1::from(ck.powers_of_g[0])).to_affine();
  p.index.shifted_columns[1]=(G1::from(p.index.shifted_columns[1])-G1::from(ck.powers_of_g[ck.powers_of_g.len()-rows])).to_affine();
  sums[0]+=r.pow_vartime([rows as u64,0,0,0]);sums[1]-=F::ONE;
  let quotient=(0..rows).map(|i|r.pow_vartime([(rows-1-i)as u64,0,0,0])).collect::<Vec<_>>();
  pi=(G1::from(pi)+msm(&quotient,&ck.powers_of_g[..rows])).to_affine();
  let mut gs=vec![comm.group().to_affine()];let mut hs=vec![vk.h];
  for j in 0..26{gs.push((-G1::from(p.index.columns[j])).to_affine());hs.push(vk.offsets[j]);}
  gs.push((-G1::from(p.tail)).to_affine());hs.push(vk.offsets[26]);assert!(pair(&gs,&hs));
  let(cb,_,_,val)=batches(&p.index,&sums,beta,F::from(17));
  assert!(pair(&[(cb-G1::from(vk.g)*val).to_affine(),(-G1::from(pi)).to_affine()],&[vk.h,(G2::from(vk.tau_h)-G2::from(vk.h)*r).to_affine()]));
  assert!(verify_exact_at(&vk,&comm,&p,&pi,r,beta,&sums).is_err());
  std::fs::remove_dir_all(tmp).unwrap();
 }
 #[test]
 fn late_bounded_index_replacement_fails_exact_slice_even_when_evaluation_accepts(){
  let ck=<committed::CE as CommitmentEngineTrait<E>>::setup(b"guard-cut-test",1024);let rows=4;
  let mut w=vec![F::ZERO;512];for j in 0..26{for i in 0..rows{w[(32+j)*rows+i]=F::from((j+i+1)as u64);}}
  let tmp=std::env::temp_dir().join(format!("guard-cut-{}",rand::random::<u64>()));std::fs::create_dir(&tmp).unwrap();
  keygen(&ck,rows,w.len(),&tmp).unwrap();let vk=load_vk(&tmp).unwrap();
  let comm:committed::Comm=<E as Engine>::CE::commit(&ck,&w);let r=F::from(7);let beta=F::from(11);
  let sums=projection::column_sums(&w,rows,r).unwrap();let mut p=exact_commit(&ck,&w,rows).unwrap();let mut pi=opening(&ck,&w,rows,r,beta,&sums).unwrap();
  verify_exact_at(&vk,&comm,&p,&pi,r,beta,&sums).unwrap();
  let d=ck.powers_of_g.len()-1;let up=d+1-rows;let a=F::from(13);
  p.index.columns[0]=(G1::from(p.index.columns[0])+(G1::from(ck.powers_of_g[1])-G1::from(ck.powers_of_g[0])*r)*a).to_affine();
  p.index.shifted_columns[0]=(G1::from(p.index.shifted_columns[0])+(G1::from(ck.powers_of_g[up+1])-G1::from(ck.powers_of_g[up])*r)*a).to_affine();
  pi=(G1::from(pi)+G1::generator()*a).to_affine();
  verify_reuse(&vk,&p.index,&pi,r,beta,&sums).unwrap();
  assert!(verify_exact_at(&vk,&comm,&p,&pi,r,beta,&sums).is_err());
  std::fs::remove_dir_all(tmp).unwrap();
 }
}
