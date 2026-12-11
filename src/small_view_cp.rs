//! Matched generic commit-and-prove comparator. Its witness is the SHORT table,
//! not the original source execution/control witness. It enforces precisely the
//! same logarithmic-derivative shuffle, using an ordinary R1CS argument.
use crate::{audit_cut::{self},audit_query::{self,Approved},canonical_audit::{self as ca,View},committed,crypto::*,local::Packet,nova,Result};
use arecibo::traits::{snark::RelaxedR1CSSNARKTrait,commitment::CommitmentEngineTrait};
use ark_bn254::Fr;
use ark_ff::{Field as ArkField,PrimeField as ArkPrime};
use ark_r1cs_std::{alloc::AllocVar,boolean::Boolean,eq::EqGadget,fields::{fp::FpVar,FieldVar}};
use ark_relations::r1cs::{ConstraintSystem,ConstraintSystemRef,SynthesisError};
use ff::Field;
use group::{Curve,Group};
use halo2curves::bn256::{Fr as F,G1,G1Affine,G2Affine};
use serde::{Serialize,Deserialize};
use bincode::Options;
use std::{fs,path::Path,time::Instant};
#[derive(Serialize,Deserialize)]struct Meta{rows:usize,len:usize,commit_len:usize,source_srs_id:String,constraints:usize,variables:usize}
#[derive(Clone,Serialize,Deserialize)]struct Argument{version:String,base_id:String,view:View,nonce:u32,comm:committed::Comm,argument:committed::Argument,cut:Link}
#[derive(Clone,Serialize,Deserialize)]struct Link{columns:Vec<G1Affine>,shifted:Vec<G1Affine>,tail:G1Affine,tail_shift:G1Affine}
#[derive(Serialize,Deserialize)]struct LinkVK{h:G2Affine,offsets:Vec<G2Affine>,column_h:G2Affine,tail_h:G2Affine}
type V=FpVar<Fr>;
fn greater_than(bits:&[Boolean<Fr>],i:usize)->std::result::Result<Boolean<Fr>,SynthesisError>{let mut equal=Boolean::TRUE;let mut greater=Boolean::FALSE;for k in(0..bits.len()).rev(){if(i>>k)&1==0{greater=greater.or(&equal.and(&bits[k])?)?;equal=equal.and(&bits[k].not())?;}else{equal=equal.and(&bits[k])?;}}Ok(greater)}
fn prepare(archive:&Path,base:&Approved,view:&View,nonce:u32)->Result<(Vec<Vec<Fr>>,Fr,Fr)>{
 let(theta,gamma)=ca::initial(base,view,nonce)?;let mut cols=vec![vec![Fr::ZERO;base.rows];7];
 for i in 0..base.events.max(2).next_power_of_two(){let at=if i<base.events{i}else{0};let x=load::<Packet>(archive.join(format!("packets/event-{at}.json")))?.inputs()?;for(j,f)in[0,3,7,23].iter().enumerate(){cols[j][i]=x[*f];}if i<base.events{let lane=usize::from(x[0]==Fr::from(2));let seq=crate::ledger::num(x[23])as usize;if seq==0||seq>view.lanes[lane]{return Err("small-view address".into());}let k=if lane==0{seq-1}else{view.lanes[0]+seq-1};for j in 0..3{cols[4+j][k]=x[[0,3,7][j]];}}}
 Ok((cols,nova::fq(theta),nova::fq(gamma)))
}
fn circuit(cols:&[Vec<Fr>],n:usize,n0:usize,theta:Fr,gamma:Fr)->Result<committed::Compiled>{
 let cs=ConstraintSystem::<Fr>::new_ref();let b=cols[0].len();let n_v=V::new_input(cs.clone(),||Ok(Fr::from(n as u64)))?;let left=V::new_input(cs.clone(),||Ok(Fr::from(n0 as u64)))?;let theta_v=V::new_input(cs.clone(),||Ok(theta))?;let gamma_v=V::new_input(cs.clone(),||Ok(gamma))?;
 // Seven necessary input/output columns, without the execution layout's guard
 // or unused columns. This comparator does not need native-prefix recovery.
 let mut data=Vec::new();for j in 0..7{let mut c=Vec::new();for i in 0..b{c.push(V::new_witness(cs.clone(),||Ok(cols[j][i]))?);}data.push(c);}
 let nb=crate::conservation::bounded_bits(&n_v,b.trailing_zeros()as usize+1)?;let lb=crate::conservation::bounded_bits(&left,b.trailing_zeros()as usize+1)?;
 let mut p=vec![V::one()];for k in 1..6{p.push(&p[k-1]*&theta_v);}let raw=(0..6).map(|k|theta.pow([k as u64])).collect::<Vec<_>>();let two_inv=Fr::from(2).inverse().unwrap();let mut total=V::zero();
 for i in 0..b{let active=greater_than(&nb,i)?;let lane=active.and(&greater_than(&lb,i)?.not())?;let m=V::from(active);let l=V::from(lane);let seq=&m*Fr::from((i+1)as u64)-&left*&l;
  let lane_source=&data[0][i]*(&data[0][i]-Fr::ONE)*two_inv;
  let a=&m*(&data[0][i]+&p[1]*&data[1][i]+&p[2]*&data[2][i]+&p[3]*&data[3][i]+&p[4]*lane_source+&p[5]);
  let c=&data[4][i]+&p[1]*&data[5][i]+&p[2]*&data[6][i]+&p[3]*seq+&p[4]*l+&p[5]*&m;
  let active_raw=if i<n{Fr::ONE}else{Fr::ZERO};let lane_raw=if i>=n0&&i<n{Fr::ONE}else{Fr::ZERO};let seq_raw=if i>=n{0}else if i<n0{i+1}else{i-n0+1};
  let a_raw=active_raw*(cols[0][i]+raw[1]*cols[1][i]+raw[2]*cols[2][i]+raw[3]*cols[3][i]+raw[4]*cols[0][i]*(cols[0][i]-Fr::ONE)*two_inv+raw[5]);
  let c_raw=cols[4][i]+raw[1]*cols[5][i]+raw[2]*cols[6][i]+raw[3]*Fr::from(seq_raw as u64)+raw[4]*lane_raw+raw[5]*active_raw;
  let h=(gamma-a_raw).inverse().ok_or("small-view pole")?;let k=(gamma-c_raw).inverse().ok_or("small-view pole")?;let hv=V::new_witness(cs.clone(),||Ok(h))?;let kv=V::new_witness(cs.clone(),||Ok(k))?;
  ((&gamma_v-a)*&hv).enforce_equal(&V::one())?;((&gamma_v-c)*&kv).enforce_equal(&V::one())?;total+=hv-kv;
 }total.enforce_equal(&V::zero())?;committed::compile(cs)
}
pub fn keygen(archive:&Path,base_handle:&Path,view_path:&Path,source_keys:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("small-view keys exist".into());}let start=Instant::now();let h:Approved=load(base_handle)?;audit_query::check_handle(&h,source_keys)?;let view:View=load(view_path)?;ca::check_view(&view,source_keys)?;let(cols,theta,gamma)=prepare(archive,&h,&view,0)?;let compiled=circuit(&cols,h.events,view.lanes[0],theta,gamma)?;
 let load_start=Instant::now();let ck:committed::CK=nova::bin_load(source_keys.join("ck.bin"))?;let source_key_load_ms=load_start.elapsed().as_secs_f64()*1000.;let commit_len=compiled.nonzero.max(2*compiled.variables).max(compiled.constraints).next_power_of_two();if commit_len>ck.powers_of_g.len(){return Err("small-view setup capacity".into());}let(ee_pk,ee_vk)=arecibo::provider::non_hiding_zeromorph::trim(&ck,commit_len);let(pk,vk)=committed::Argument::setup_with_evaluation_keys(&ck,&compiled.shape,ee_pk,ee_vk)?;
 fs::create_dir(out)?;nova::bin_save(out.join("pk.bin"),&pk)?;nova::bin_save(out.join("vk.bin"),&vk)?;
 let d=ck.powers_of_g.len()-1;let len=compiled.w.len();if len<=7*h.rows{return Err("small-view link layout".into());}
 nova::bin_save(out.join("link.vk.bin"),&LinkVK{h:ck.powers_of_h[0],offsets:(0..=7).map(|j|ck.powers_of_h[j*h.rows]).collect(),column_h:ck.powers_of_h[d+1-h.rows],tail_h:ck.powers_of_h[d+1-(len-7*h.rows)]})?;
 // Commitments use the prefix, but ALL degree/opening keys retain the original
 // universal SRS end powers. Trimming does not create a false degree boundary.
 nova::bin_save(out.join("cut-end.bin"),&ck.powers_of_g[ck.powers_of_g.len()-compiled.w.len()..].to_vec())?;
 let prefix=committed::CK{powers_of_g:ck.powers_of_g[..commit_len].to_vec(),powers_of_h:ck.powers_of_h[..commit_len].to_vec()};nova::bin_save(out.join("ck-prefix.bin"),&prefix)?;
 let meta=Meta{rows:h.rows,len:compiled.w.len(),commit_len,source_srs_id:view.srs_id,constraints:compiled.original_constraints,variables:compiled.original_variables};save(out.join("meta.json"),&meta)?;
 Ok(serde_json::json!({"status":"pass","setup_ms":start.elapsed().as_secs_f64()*1000.,"source_key_load_ms":source_key_load_ms,"constraints":meta.constraints,"variables":meta.variables,"padded_variables":meta.len,"prefix_commitment_key_bytes":fs::metadata(out.join("ck-prefix.bin"))?.len(),"proving_key_bytes":fs::metadata(out.join("pk.bin"))?.len(),"control_witness_read":false}))
}
fn cut(ck:&committed::CK,end:&[G1Affine],w:&[F],b:usize)->Result<Link>{let columns=(0..7).map(|j|audit_cut::msm(&w[j*b..(j+1)*b],&ck.powers_of_g[..b]).to_affine()).collect();let shifted=(0..7).map(|j|audit_cut::msm(&w[j*b..(j+1)*b],&end[end.len()-b..]).to_affine()).collect();let t=&w[7*b..];Ok(Link{columns,shifted,tail:audit_cut::msm(t,&ck.powers_of_g[..t.len()]).to_affine(),tail_shift:audit_cut::msm(t,&end[end.len()-t.len()..]).to_affine()})}
fn link_verify(vk:&LinkVK,comm:&committed::Comm,p:&Link)->Result<()>{
 if p.columns.len()!=7||p.shifted.len()!=7||vk.offsets.len()!=8{return Err("small-view link dimensions".into());}crate::wire::commitment(comm)?;for c in p.columns.iter().chain(&p.shifted).chain([&p.tail,&p.tail_shift]){crate::wire::point(c)?;}
 let(z,a,b)=(F::random(rand::rngs::OsRng),F::random(rand::rngs::OsRng),F::random(rand::rngs::OsRng));let(mut low,mut high,mut w)=(G1::identity(),G1::identity(),F::ONE);for(c,s)in p.columns.iter().zip(&p.shifted){low+=G1::from(*c)*w;high+=G1::from(*s)*w;w*=z;}
 let mut gs=vec![(comm.group()-high*a-G1::from(p.tail_shift)*b).to_affine(),(low*a).to_affine(),(G1::from(p.tail)*b).to_affine()];let mut hs=vec![vk.h,vk.column_h,vk.tail_h];for j in 0..7{gs.push((-G1::from(p.columns[j])).to_affine());hs.push(vk.offsets[j]);}gs.push((-G1::from(p.tail)).to_affine());hs.push(vk.offsets[7]);if !audit_cut::pair(&gs,&hs){return Err("small-view coefficient origin".into());}Ok(())
}
fn read(p:&Path)->Result<Argument>{let b=crate::wire::read_bounded(p,16*1024*1024)?;Ok(bincode::DefaultOptions::new().with_fixint_encoding().with_limit(16*1024*1024).reject_trailing_bytes().deserialize(&b)?)}
fn verify(h:&Approved,source_keys:&Path,keys:&Path,a:&Argument)->Result<()>{
 ca::check_view(&a.view,source_keys)?;let meta:Meta=load(keys.join("meta.json"))?;if a.version!="ProofRelay/v13/small-view-CP"||a.base_id!=h.base_id||a.view.events!=h.events||a.view.rows!=h.rows||meta.rows!=h.rows||meta.source_srs_id!=a.view.srs_id{return Err("small-view approved context".into());}
 let(theta,gamma)=ca::initial(h,&a.view,a.nonce)?;let vk:committed::VK=nova::bin_load(keys.join("vk.bin"))?;committed::verify(&vk,&a.comm,&[F::from(h.events as u64),F::from(a.view.lanes[0]as u64),theta,gamma],&a.argument)?;
 if a.cut.columns.len()!=7{return Err("small-view cut count".into());}for(j,c)in ca::source_comms(h).into_iter().chain(a.view.columns.clone()).enumerate(){if a.cut.columns[j]!=c{return Err("small-view external input link".into());}}
 let cvk:LinkVK=nova::bin_load(keys.join("link.vk.bin"))?;link_verify(&cvk,&a.comm,&a.cut)
}
pub fn prove(archive:&Path,base_handle:&Path,view_path:&Path,source_keys:&Path,keys:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("small-view proof exists".into());}let start=Instant::now();let h:Approved=load(base_handle)?;audit_query::check_handle(&h,source_keys)?;let view:View=load(view_path)?;ca::check_view(&view,source_keys)?;let meta:Meta=load(keys.join("meta.json"))?;let(cols,theta,gamma)=prepare(archive,&h,&view,0)?;let compiled=circuit(&cols,h.events,view.lanes[0],theta,gamma)?;if compiled.w.len()!=meta.len{return Err("small-view shape".into());}
 let ck:committed::CK=nova::bin_load(keys.join("ck-prefix.bin"))?;let pk:committed::PK=nova::bin_load(keys.join("pk.bin"))?;let end:Vec<G1Affine>=nova::bin_load(keys.join("cut-end.bin"))?;let(comm,argument)=committed::prove(&ck,&pk,&compiled)?;let c=cut(&ck,&end,&compiled.w,h.rows)?;
 let a=Argument{version:"ProofRelay/v13/small-view-CP".into(),base_id:h.base_id.clone(),view,nonce:0,comm,argument,cut:c};let prover_ms=start.elapsed().as_secs_f64()*1000.;let check=Instant::now();verify(&h,source_keys,keys,&a)?;let self_verify_ms=check.elapsed().as_secs_f64()*1000.;nova::bin_save(out,&a)?;
 Ok(serde_json::json!({"status":"pass","conversion_prove_ms":prover_ms,"self_verify_ms":self_verify_ms,"proof_bytes":fs::metadata(out)?.len(),"small_view_padded_witness":meta.len,"original_control_witness_read":false,"original_execution_reproved":false,"same_logderivative_relation":true,"source_archive_rows":h.events}))
}
pub fn verify_file(base_handle:&Path,source_keys:&Path,keys:&Path,proof:&Path)->Result<serde_json::Value>{let start=Instant::now();let h:Approved=load(base_handle)?;audit_query::check_handle(&h,source_keys)?;let a=read(proof)?;verify(&h,source_keys,keys,&a)?;Ok(serde_json::json!({"status":"pass","conversion_verify_ms":start.elapsed().as_secs_f64()*1000.,"original_execution_reverified":false,"view_id":a.view.audit_id}))}

pub fn attacks(base_handle:&Path,source_keys:&Path,keys:&Path,path:&Path)->Result<serde_json::Value>{let h:Approved=load(base_handle)?;audit_query::check_handle(&h,source_keys)?;let p=read(path)?;verify(&h,source_keys,keys,&p)?;let mut names=Vec::new();for case in 0..6{let mut a=p.clone();let name=match case{0=>{a.base_id="00".repeat(32);"wrong-base"},1=>{a.nonce+=1;"changed-challenge"},2=>{a.cut.columns[0]=(G1::from(a.cut.columns[0])+G1::generator()).to_affine();"changed-source-link"},3=>{a.cut.columns[4]=(G1::from(a.cut.columns[4])+G1::generator()).to_affine();"changed-target-link"},4=>{a.cut.tail=(G1::from(a.cut.tail)+G1::generator()).to_affine();"changed-tail"},_=>{a.comm=committed::Comm::from_group(a.comm.group()+G1::generator());"changed-committed-witness"}};if verify(&h,source_keys,keys,&a).is_ok(){return Err(format!("accepted small-view mutation {name}").into());}names.push(name);}Ok(serde_json::json!({"status":"pass","mutations_rejected":names}))}
