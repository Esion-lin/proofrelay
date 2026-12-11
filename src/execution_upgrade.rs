//! Explicit proof-vector authorization closes the cross-extractor gap. A compact
//! observation core alone NEVER authorizes the private source-execution claim.
//! The vector is fixed before its own challenge; no SnarkPack extractor is used.
use crate::{audit_cut::{self,QueryPK},audit_query::{self,Approved},crypto::*,local::Packet,nova,receipt_query,Result};
use arecibo::traits::TranscriptEngineTrait;
use ark_bn254::{Bn254,Fr,G1Projective};
use ark_ec::{pairing::Pairing,AffineRepr,CurveGroup,Group as ArkGroup};
use ark_ff::{One,Zero};
use ark_groth16::{Proof,VerifyingKey};
use ark_serialize::{CanonicalDeserialize,CanonicalSerialize};
use bincode::Options;
use ff::Field;
use group::{Curve,Group};
use halo2curves::bn256::{Fr as F,G1,G1Affine,G2};
use serde::{Serialize,Deserialize};
use std::{fs,path::Path,time::Instant};
const V:&str="ProofRelay/v13/explicit-execution-upgrade";
const MAX:u64=16*1024*1024;
#[derive(Clone,Serialize,Deserialize)]
struct Upgrade{version:String,base_id:String,proofs:Vec<Vec<u8>>,sums:Vec<F>,opening:G1Affine}
fn read(path:&Path)->Result<Upgrade>{let b=crate::wire::read_bounded(path,MAX as usize)?;Ok(bincode::DefaultOptions::new().with_fixint_encoding().with_limit(MAX).reject_trailing_bytes().deserialize(&b)?)}
fn decode_proofs(p:&Upgrade,n:usize)->Result<Vec<Proof<Bn254>>>{
 if p.version!=V||p.proofs.len()!=n||p.sums.len()!=26{return Err("explicit proof-vector shape".into());}
 p.proofs.iter().map(|b|{let mut r=b.as_slice();let x=Proof::<Bn254>::deserialize_compressed(&mut r)?;if !r.is_empty(){return Err("proof-vector element suffix".into());}Ok(x)}).collect()
}
fn challenge(h:&Approved,p:&Upgrade)->Result<F>{
 // Complete canonical proof-vector bytes, not a freely supplied vector digest.
 let mut t=receipt_query::tr(b"ProofRelay/v13/explicit-vector-challenge",&(V,h,&p.proofs))?;
 loop{let r=t.squeeze(b"nonzero-row-weights")?;if r!=F::ZERO{return Ok(r);}}
}
fn beta(h:&Approved,p:&Upgrade,r:F)->Result<F>{let mut t=receipt_query::tr(b"ProofRelay/v13/explicit-vector-opening",&(V,h,&p.proofs,r,&p.sums))?;Ok(t.squeeze(b"column-batch")?)}
fn verify(h:&Approved,keys:&Path,local_vk:&Path,p:&Upgrade)->Result<()>{
 let vk=audit_query::check_handle(h,keys)?;
 if h.columns.len()!=26||p.base_id!=h.base_id{return Err("execution upgrade requires approved exact-origin columns".into());}
 let proofs=decode_proofs(p,h.events)?;crate::wire::point(&p.opening)?;
 let r=challenge(h,p)?;let b=beta(h,p,r)?;let(mut c,mut v,mut w)=(G1::identity(),F::ZERO,F::ONE);
 for j in 0..26{c+=G1::from(h.columns[j])*w;v+=p.sums[j]*w;w*=b;}
 if !audit_cut::pair(&[(c-G1::from(vk.g)*v).to_affine(),(-G1::from(p.opening)).to_affine()],&[vk.h,(G2::from(vk.tau_h)-G2::from(vk.h)*r).to_affine()]){return Err("execution upgrade input opening".into());}
 let key:VerifyingKey<Bn254>=load_bin(local_vk)?;
 if key.gamma_abc_g1.len()!=27{return Err("execution upgrade local interface".into());}
 let r=nova::fq(r);let mut weights=vec![Fr::zero();h.events];let mut w=Fr::one();let mut total=Fr::zero();
 for i in 0..h.events.max(2).next_power_of_two(){weights[if i<h.events{i}else{0}]+=w;total+=w;w*=r;}
 let(mut a,mut b,mut csum)=(Vec::new(),Vec::new(),G1Projective::zero());
 for (p,w)in proofs.iter().zip(weights){a.push((p.a*w).into_affine());b.push(p.b);csum+=p.c*w;}
 let mut l=key.gamma_abc_g1[0]*total;for(j,s)in p.sums.iter().enumerate(){l+=key.gamma_abc_g1[j+1]*nova::fq(*s);}
 a.extend([(-l).into_affine(),(-csum).into_affine(),(-(key.alpha_g1*total)).into_affine()]);b.extend([key.gamma_g2,key.delta_g2,key.beta_g2]);
 if !Bn254::multi_pairing(a,b).0.is_one(){return Err("explicit local-proof vector pairing".into());}Ok(())
}
pub fn prove(archive:&Path,base_path:&Path,keys:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("upgrade output exists".into());}let start=Instant::now();let h:Approved=load(base_path)?;audit_query::check_handle(&h,keys)?;if h.columns.len()!=26{return Err("upgrade needs exact origin".into());}
 let pk:QueryPK=nova::bin_load(keys.join("audit.pk.bin"))?;let mut cols=vec![vec![F::ZERO;h.rows];26];let mut proofs=Vec::new();
 for i in 0..h.events{let p:Packet=load(archive.join(format!("packets/event-{i}.json")))?;let x=p.inputs()?;for j in 0..26{cols[j][i]=nova::nf(x[j]);}let proof:Proof<Bn254>=decode(&p.proof)?;let mut b=Vec::new();proof.serialize_compressed(&mut b)?;proofs.push(b);}
 for j in 0..26{for i in h.events..h.events.max(2).next_power_of_two(){cols[j][i]=cols[j][0];}if audit_cut::query_commit(&pk,&cols[j])?.group().to_affine()!=h.columns[j]{return Err("upgrade source columns differ from approved origin".into());}}
 let mut p=Upgrade{version:V.into(),base_id:h.base_id.clone(),proofs,sums:vec![F::ZERO;26],opening:G1Affine::default()};let r=challenge(&h,&p)?;
 let mut powers=vec![F::ONE;h.rows];for i in 1..h.rows{powers[i]=powers[i-1]*r;}
 for j in 0..26{p.sums[j]=cols[j].iter().zip(&powers).map(|(x,r)|*x*(*r)).sum();}let b=beta(&h,&p,r)?;
 let mut short=vec![F::ZERO;64*h.rows];for j in 0..26{short[(32+j)*h.rows..(33+j)*h.rows].copy_from_slice(&cols[j]);}
 let ck=crate::committed::CK{powers_of_g:pk.bases,powers_of_h:Vec::new()};p.opening=audit_cut::opening(&ck,&short,h.rows,r,b,&p.sums)?;
 let prover_ms=start.elapsed().as_secs_f64()*1000.;let check=Instant::now();verify(&h,keys,&archive.join("params/local.vk"),&p)?;let self_verify_ms=check.elapsed().as_secs_f64()*1000.;nova::bin_save(out,&p)?;
 Ok(serde_json::json!({"status":"pass","upgrade_prove_ms":prover_ms,"self_verify_ms":self_verify_ms,"upgrade_bytes":fs::metadata(out)?.len(),"explicit_local_proofs":h.events,"private_local_witnesses_read":false,"control_witness_read":false,"execution_reproved":false,"native_aggregate_extractor_used":false}))
}
pub fn verify_approved(context:&Path,base_path:&Path,keys:&Path,proof:&Path)->Result<serde_json::Value>{
 let start=Instant::now();let h:Approved=load(base_path)?;let p=read(proof)?;verify(&h,keys,&context.join("params/local.vk"),&p)?;
 // The local key must be the one approved by the base, not supplied by a server.
 // This entry point requires auditor-owned context/handle; root verification below
 // additionally checks its byte hash against the immutable certificate header.
 Ok(serde_json::json!({"status":"pass","upgrade_verify_ms":start.elapsed().as_secs_f64()*1000.,"upgrade_bytes":fs::metadata(proof)?.len(),"private_computation_authorized":true,"native_aggregate_extractor_used":false,"source_table_read":false,"public_archive_read":false,"requires_verifier_owned_context_and_handle":true}))
}
pub fn verify_root(context:&Path,n:usize,keys:&Path,core:&Path,proof:&Path)->Result<serde_json::Value>{
 let start=Instant::now();let(h,base)=audit_query::approved_base(context,n,keys,core,false)?;let p=read(proof)?;let check=Instant::now();verify(&h,keys,&context.join("params/local.vk"),&p)?;
 Ok(serde_json::json!({"status":"pass","base_verification":base,"upgrade_verify_ms":check.elapsed().as_secs_f64()*1000.,"total_verify_ms":start.elapsed().as_secs_f64()*1000.,"total_certificate_bytes":base["certificate_bytes"].as_u64().unwrap_or(0)+fs::metadata(proof)?.len(),"upgrade_bytes":fs::metadata(proof)?.len(),"private_computation_authorized":true,"native_aggregate_extractor_used":false,"source_table_read":false,"public_archive_read":false}))
}
// Construct an honest short-column opening for a deliberately invalid vector.
// This negative control reaches the pairing check rather than stopping at a
// stale hash/opening after the proof vector changes.
fn refresh_for_control(archive:&Path,h:&Approved,keys:&Path,p:&mut Upgrade)->Result<()>{
 let pk:QueryPK=nova::bin_load(keys.join("audit.pk.bin"))?;let mut w=vec![F::ZERO;64*h.rows];
 for i in 0..h.events.max(2).next_power_of_two(){let at=if i<h.events{i}else{0};let x=load::<Packet>(archive.join(format!("packets/event-{at}.json")))?.inputs()?;for j in 0..26{w[(32+j)*h.rows+i]=nova::nf(x[j]);}}
 let r=challenge(h,p)?;p.sums=vec![F::ZERO;26];for j in 0..26{let mut power=F::ONE;for i in 0..h.rows{p.sums[j]+=power*w[(32+j)*h.rows+i];power*=r;}}
 let b=beta(h,p,r)?;let ck=crate::committed::CK{powers_of_g:pk.bases,powers_of_h:Vec::new()};p.opening=audit_cut::opening(&ck,&w,h.rows,r,b,&p.sums)?;Ok(())
}
pub fn attacks(context:&Path,base_path:&Path,keys:&Path,path:&Path)->Result<serde_json::Value>{
 let h:Approved=load(base_path)?;let p=read(path)?;verify(&h,keys,&context.join("params/local.vk"),&p)?;let mut names=Vec::new();
 for case in 0..7{let mut b=p.clone();let name=match case{
  0=>{b.base_id="00".repeat(32);"wrong-core"},1=>{b.sums[11]+=F::ONE;"changed-input-sum"},
  2=>{b.opening=(G1::from(b.opening)+G1::generator()).to_affine();"changed-opening"},
  3=>{b.proofs.pop();"missing-local-proof"},4=>{b.proofs[0].push(0);"local-proof-suffix"},
  5=>{let mut v=decode_proofs(&b,h.events)?;v[0].c=(v[0].c.into_group()+ark_bn254::G1Projective::generator()).into_affine();b.proofs[0].clear();v[0].serialize_compressed(&mut b.proofs[0])?;"changed-local-proof-with-valid-opening"},
  _=>{b.proofs[0]=vec![255;128];"invalid-subgroup-encoding"}};
  if case==5{refresh_for_control(context,&h,keys,&mut b)?;let e=verify(&h,keys,&context.join("params/local.vk"),&b).unwrap_err().to_string();if !e.contains("explicit local-proof vector pairing"){return Err(format!("control stopped before local pairing: {e}").into());}}
  else if verify(&h,keys,&context.join("params/local.vk"),&b).is_ok(){return Err(format!("upgrade accepted {name}").into());}names.push(name);
 }Ok(serde_json::json!({"status":"pass","mutations_rejected":names,"native_aggregate_extractor_used":false}))
}
#[cfg(test)]mod tests{use super::*;#[test]fn explicit_vector_padding_weights_match_full_polynomial(){for n in 1usize..17{let r=Fr::from(7);let mut a=vec![Fr::zero();n];let mut p=Fr::one();for i in 0..n.max(2).next_power_of_two(){a[if i<n{i}else{0}]+=p;p*=r;}let compact:Fr=a.iter().enumerate().map(|(i,w)|*w*Fr::from((i+2)as u64)).sum();let mut full=Fr::zero();let mut p=Fr::one();for i in 0..n.max(2).next_power_of_two(){full+=p*Fr::from((if i<n{i}else{0}+2)as u64);p*=r;}assert_eq!(compact,full);}}}
