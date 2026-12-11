//! Canonical receipt views separate observation identity from execution authority.
//! Conversion proofs remain base bound. Query proofs bind only an approved view.
//! The logarithmic-derivative shuffle and sum-check are established primitives.
use crate::{audit_cut::{self,QueryPK},audit_query::{self,Approved},crypto::*,local::Packet,nova,projection,receipt_query::{self as rq,Request},Result};
use arecibo::{provider::Bn256EngineZM as E,traits::{Engine,TranscriptEngineTrait}};
use bincode::Options;
use ff::{Field,PrimeField};
use group::{Curve,Group};
use halo2curves::bn256::{Fr as F,G1,G1Affine};
use serde::{Serialize,Deserialize};
use sha2::{Digest,Sha256};
use std::{collections::BTreeSet,fs,path::Path,time::Instant};
type Opening=<projection::EE as arecibo::traits::evaluation::EvaluationEngineTrait<E>>::EvaluationArgument;
const V:&str="ProofRelay/v13/canonical-receipt-audit";
#[derive(Clone,Serialize,Deserialize,PartialEq,Eq,Debug)]
#[serde(deny_unknown_fields)]
pub struct View {pub(crate) version:String,pub(crate) observation_id:String,pub(crate) audit_id:String,pub(crate) srs_id:String,pub(crate) rows:usize,pub(crate) events:usize,pub(crate) lanes:[usize;2],pub(crate) columns:Vec<G1Affine>}
#[derive(Clone,Serialize,Deserialize)]
#[serde(deny_unknown_fields)]
struct Authorization {version:String,authorized_core:String,view:View}
#[derive(Clone,Serialize,Deserialize)]
struct Conversion {version:String,base_id:String,view:View,nonce:u32,inverses:Vec<G1Affine>,rounds:Vec<Vec<F>>,values:Vec<F>,opening:Opening}
#[derive(Clone,Serialize,Deserialize)]
struct Index {view:View,columns:Vec<Vec<F>>}
#[derive(Clone,Serialize,Deserialize)]
struct QueryProof {version:String,audit_id:String,request_hash:String,count:u64,rounds:Vec<Vec<F>>,values:Vec<F>,opening:Opening}
fn sha(b:&[u8])->String{hex::encode(Sha256::digest(b))}
fn read<T:serde::de::DeserializeOwned>(p:&Path)->Result<T>{let b=crate::wire::read_bounded(p,16*1024*1024)?;Ok(bincode::DefaultOptions::new().with_fixint_encoding().with_limit(16*1024*1024).reject_trailing_bytes().deserialize(&b)?)}
fn srs_id(keys:&Path)->Result<String>{let k=audit_cut::load_vk(keys)?;Ok(sha(&bincode::serialize(&(V,k.rows,k.query_eval))?))}
fn view_id(v:&View)->Result<String>{Ok(sha(&bincode::serialize(&(V,&v.observation_id,&v.srs_id,v.rows,v.events,v.lanes,&v.columns))?))}
pub(crate) fn check_view(v:&View,keys:&Path)->Result<()>{
 if v.version!=V||v.rows<2||!v.rows.is_power_of_two()||v.events==0||v.events>v.rows||v.lanes[0].checked_add(v.lanes[1])!=Some(v.events)||v.columns.len()!=3||v.srs_id!=srs_id(keys)?||v.audit_id!=view_id(v)?{return Err("canonical view identity/dimensions".into());}
 for c in &v.columns{crate::wire::point(c)?;}Ok(())
}
fn observation(bundle:&Path)->Result<([usize;2],String)>{
 let seals:Vec<crate::journal::Seal>=load(bundle.join("seals.json"))?;if seals.len()!=2{return Err("canonical sealed lanes".into());}
 let lanes=[seals[0].count as usize,seals[1].count as usize];let frontiers=seals.iter().map(|s|(&s.context,s.lane,s.count,&s.head,&s.nonce)).collect::<Vec<_>>();
 let policy:crate::local::Policy=load(bundle.join("policy.json"))?;
 Ok((lanes,sha(&bincode::serialize(&(V,crate::evidence_scope::RECEIPTS,policy,sha(&fs::read(bundle.join("params/local.vk"))?),frontiers))?)))
}
// Multilinear extension of i*1[i<n], evaluated by a binary prefix walk.
// Multiplying index_MLE by prefix_MLE would be an incorrect shortcut.
fn weighted_prefix(n:usize,t:&[F])->F{
 let size=1usize<<t.len();if n>=size{return t.iter().enumerate().map(|(j,r)|*r*F::from((1usize<<(t.len()-1-j))as u64)).sum();}
 let(mut p,mut prefix,mut out)=(F::ONE,0usize,F::ZERO);
 for j in 0..t.len(){let bit=1usize<<(t.len()-1-j);if n&bit!=0{
  let suffix:F=t.iter().enumerate().skip(j+1).map(|(k,r)|*r*F::from((1usize<<(t.len()-1-k))as u64)).sum();
  out+=p*(F::ONE-t[j])*(F::from(prefix as u64)+suffix);p*=t[j];prefix+=bit;
 }else{p*=F::ONE-t[j];}}out
}
fn public_values(v:&View,t:&[F])->[F;3]{let m=audit_query::prefix_eval(v.events,t);let lane=m-audit_query::prefix_eval(v.lanes[0],t);[m,weighted_prefix(v.events,t)+m-F::from(v.lanes[0]as u64)*lane,lane]}
fn fold(a:&[F],t:&[F])->F{let mut v=a.to_vec();for x in t{let h=v.len()/2;for i in 0..h{v[i]=v[i]+*x*(v[i+h]-v[i]);}v.truncate(h);}v[0]}
fn powers(x:F,n:usize)->Vec<F>{let mut r=vec![F::ONE];for i in 1..n{r.push(r[i-1]*x);}r}
fn invert_all(values:&[F])->Option<Vec<F>>{let mut prefix=Vec::with_capacity(values.len());let mut acc=F::ONE;for x in values{if *x==F::ZERO{return None;}prefix.push(acc);acc*=x;}let mut inv=Option::<F>::from(acc.invert())?;let mut out=vec![F::ZERO;values.len()];for i in(0..values.len()).rev(){out[i]=inv*prefix[i];inv*=values[i];}Some(out)}
fn source_tuple(x:&[F],m:F,p:&[F])->F{let lane=x[0]*(x[0]-F::ONE)*Option::<F>::from(F::from(2).invert()).unwrap();m*(x[0]+p[1]*x[1]+p[2]*x[2]+p[3]*x[3]+p[4]*lane+p[5])}
fn target_tuple(x:&[F],public:[F;3],p:&[F])->F{x[0]+p[1]*x[1]+p[2]*x[2]+p[3]*public[1]+p[4]*public[2]+p[5]*public[0]}
fn residual(x:&[F],p:&[F],gamma:F,rho:F)->F{
 let a=source_tuple(&x[..4],x[9],p);let b=target_tuple(&x[4..7],[x[9],x[10],x[11]],p);
 x[7]-x[8]+rho*x[12]*((gamma-a)*x[7]-F::ONE)+rho*rho*x[13]*((gamma-b)*x[8]-F::ONE)
}
pub(crate) fn initial(base:&Approved,v:&View,nonce:u32)->Result<(F,F)>{let mut t=rq::tr(b"ProofRelay/v13/canonical-shuffle-input",&(V,base,v,nonce))?;Ok((t.squeeze(b"tuple-compression")?,t.squeeze(b"pole")?))}
fn row_coins(base:&Approved,p:&Conversion,theta:F,gamma:F)->Result<(F,Vec<F>,Vec<F>)>{
 let mut t=rq::tr(b"ProofRelay/v13/canonical-shuffle-rows",&(V,base,&p.view,p.nonce,theta,gamma,&p.inverses))?;
 let rho=t.squeeze(b"residual-batch")?;let d=p.view.rows.trailing_zeros();let z=(0..d).map(|_|t.squeeze(b"left-row")).collect::<std::result::Result<Vec<_>,_>>()?;let w=(0..d).map(|_|t.squeeze(b"right-row")).collect::<std::result::Result<Vec<_>,_>>()?;Ok((rho,z,w))
}
fn prefix<'a>(base:&'a Approved,p:&'a Conversion,theta:F,gamma:F,rho:F,z:&'a Vec<F>,w:&'a Vec<F>)->(&'static str,&'a Approved,&'a View,u32,F,F,&'a Vec<G1Affine>,F,&'a Vec<F>,&'a Vec<F>){(V,base,&p.view,p.nonce,theta,gamma,&p.inverses,rho,z,w)}
pub(crate) fn source_comms(h:&Approved)->Vec<G1Affine>{[0,3,7,23].into_iter().map(|i|h.columns[i]).collect()}
fn verify_conversion(base:&Approved,keys:&Path,p:&Conversion)->Result<()>{
 check_view(&p.view,keys)?;if base.columns.len()!=26||p.version!=V||p.base_id!=base.base_id||p.view.rows!=base.rows||p.view.events!=base.events||p.inverses.len()!=2||p.values.len()!=9{return Err("canonical conversion base binding".into());}
 for c in &p.inverses{crate::wire::point(c)?;}
 let(theta,gamma)=initial(base,&p.view,p.nonce)?;let(rho,z,w)=row_coins(base,p,theta,gamma)?;let pre=prefix(base,p,theta,gamma,rho,&z,&w);
 let(claim,point)=rq::sc_verify(base.rows,5,F::ZERO,&p.rounds,b"ProofRelay/v13/canonical-shuffle-round",&pre)?;
 let mut vals=p.values.clone();vals.extend(public_values(&p.view,&point));vals.extend([rq::eq(&z,&point),rq::eq(&w,&point)]);
 if residual(&vals,&powers(theta,6),gamma,rho)!=claim{return Err("canonical shuffle terminal identity".into());}
 let comms=source_comms(base).into_iter().chain(p.view.columns.clone()).chain(p.inverses.clone()).collect::<Vec<_>>();let vk=audit_cut::load_vk(keys)?;
 rq::batch_verify_key(&vk.query_eval,&comms,&point,&p.values,&p.opening,rq::tr(b"ProofRelay/v13/canonical-shuffle-opening",&(pre,&p.rounds,&point,&p.values))?)
}
pub fn derive(bundle:&Path,base_handle:&Path,keys:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("canonical output exists".into());}let start=Instant::now();let base:Approved=load(base_handle)?;audit_query::check_handle(&base,keys)?;if base.columns.len()!=26{return Err("canonical conversion needs exact-origin columns".into());}
 let(lanes,observation_id)=observation(bundle)?;if lanes.iter().sum::<usize>()!=base.events{return Err("canonical closed counts".into());}
 let pk:QueryPK=nova::bin_load(keys.join("audit.pk.bin"))?;let mut source=vec![vec![F::ZERO;base.rows];4];let mut canonical=vec![vec![F::ZERO;base.rows];3];let mut seen=vec![false;base.events];
 let packets=(0..base.events).map(|i|load::<Packet>(bundle.join(format!("packets/event-{i}.json"))).and_then(|p|p.inputs())).collect::<Result<Vec<_>>>()?;
 for i in 0..base.events.max(2).next_power_of_two(){let x=&packets[if i<base.events{i}else{0}];for(j,k)in[0,3,7,23].iter().enumerate(){source[j][i]=nova::nf(x[*k]);}
  if i<base.events{let lane=usize::from(x[0]==ark_bn254::Fr::from(2));let seq=crate::ledger::num(x[23])as usize;if x[23]!=ark_bn254::Fr::from(seq as u64)||seq==0||seq>lanes[lane]{return Err("canonical receipt address".into());}let at=if lane==0{seq-1}else{lanes[0]+seq-1};if seen[at]{return Err("duplicate canonical address".into());}seen[at]=true;for j in 0..3{canonical[j][at]=source[j][i];}}
 }
 if seen.iter().any(|x|!*x){return Err("missing canonical address".into());}
 for(j,c)in source.iter().enumerate(){if audit_cut::query_commit(&pk,c)?.group().to_affine()!=source_comms(&base)[j]{return Err("canonical archive differs from approved execution".into());}}
 let columns=canonical.iter().map(|a|Ok(audit_cut::query_commit(&pk,a)?.group().to_affine())).collect::<Result<Vec<_>>>()?;
 let mut view=View{version:V.into(),observation_id,audit_id:String::new(),srs_id:srs_id(keys)?,rows:base.rows,events:base.events,lanes,columns};view.audit_id=view_id(&view)?;
 let mut nonce=0u32;let(theta,gamma,inverse_cols)=loop{let(t,g)=initial(&base,&view,nonce)?;let p=powers(t,6);let mut denominators=vec![Vec::with_capacity(base.rows),Vec::with_capacity(base.rows)];
  for i in 0..base.rows{let m=if i<base.events{F::ONE}else{F::ZERO};let seq=if i>=base.events{0}else if i<lanes[0]{i+1}else{i-lanes[0]+1};let lane=if i>=lanes[0]&&i<base.events{F::ONE}else{F::ZERO};
   let a=source_tuple(&source.iter().map(|c|c[i]).collect::<Vec<_>>(),m,&p);let b=target_tuple(&canonical.iter().map(|c|c[i]).collect::<Vec<_>>(),[m,F::from(seq as u64),lane],&p);
   for(j,x)in[a,b].into_iter().enumerate(){denominators[j].push(g-x);}
  }if let Some(inv)=invert_all(&denominators.concat()){break(t,g,vec![inv[..base.rows].to_vec(),inv[base.rows..].to_vec()]);}nonce=nonce.checked_add(1).ok_or("canonical nonce exhausted")?;
 };
 let inverses=inverse_cols.iter().map(|a|Ok(audit_cut::query_commit(&pk,a)?.group().to_affine())).collect::<Result<Vec<_>>>()?;
 // The opening is filled after deriving all sum-check messages.
 let mut cols=source.clone();cols.extend(canonical.clone());cols.extend(inverse_cols);
 // Compute row coins without constructing a dummy PCS proof.
 let mut t=rq::tr(b"ProofRelay/v13/canonical-shuffle-rows",&(V,&base,&view,nonce,theta,gamma,&inverses))?;let rho=t.squeeze(b"residual-batch")?;let d=base.rows.trailing_zeros();let z=(0..d).map(|_|t.squeeze(b"left-row")).collect::<std::result::Result<Vec<_>,_>>()?;let w=(0..d).map(|_|t.squeeze(b"right-row")).collect::<std::result::Result<Vec<_>,_>>()?;
 let public=(0..base.rows).map(|i|{let m=if i<base.events{F::ONE}else{F::ZERO};let lane=if i>=lanes[0]&&i<base.events{F::ONE}else{F::ZERO};let seq=if i>=base.events{0}else if i<lanes[0]{i+1}else{i-lanes[0]+1};let pt=(0..d).map(|k|F::from(((i>>(d-1-k))&1)as u64)).collect::<Vec<_>>();[m,F::from(seq as u64),lane,rq::eq(&z,&pt),rq::eq(&w,&pt)]}).collect::<Vec<_>>();
 for j in 0..5{cols.push(public.iter().map(|r|r[j]).collect());}
 let pre=(V,&base,&view,nonce,theta,gamma,&inverses,rho,&z,&w);let p=powers(theta,6);
 let(rounds,point,all_values)=rq::sc_prove(&cols,&vec![F::ONE;base.rows],5,F::ZERO,b"ProofRelay/v13/canonical-shuffle-round",&pre,|x,_|Ok(residual(x,&p,gamma,rho)))?;let values=all_values[..9].to_vec();
 let comms=source_comms(&base).into_iter().chain(view.columns.clone()).chain(inverses.clone()).collect::<Vec<_>>();let opening=rq::batch_prove(&pk,&cols[..9],&comms,&point,&values,rq::tr(b"ProofRelay/v13/canonical-shuffle-opening",&(pre,&rounds,&point,&values))?)?;
 let proof=Conversion{version:V.into(),base_id:base.base_id.clone(),view:view.clone(),nonce,inverses,rounds,values,opening};let prover_ms=start.elapsed().as_secs_f64()*1000.;let check=Instant::now();verify_conversion(&base,keys,&proof)?;let self_verify_ms=check.elapsed().as_secs_f64()*1000.;
 fs::create_dir_all(out)?;nova::bin_save(out.join("conversion.bin"),&proof)?;nova::bin_save(out.join("index.bin"),&Index{view:view.clone(),columns:canonical})?;save(out.join("view.json"),&view)?;
 Ok(serde_json::json!({"status":"pass","conversion_prove_ms":prover_ms,"self_verify_ms":self_verify_ms,"proof_bytes":fs::metadata(out.join("conversion.bin"))?.len(),"index_bytes":fs::metadata(out.join("index.bin"))?.len(),"view_id":view.audit_id,"source_columns":4,"new_committed_columns":5,"sumcheck_degree":5,"full_witness_read":false,"execution_reproved":false}))
}
pub fn conversion_verify(base_handle:&Path,keys:&Path,proof:&Path)->Result<serde_json::Value>{let start=Instant::now();let h:Approved=load(base_handle)?;audit_query::check_handle(&h,keys)?;let p:Conversion=read(proof)?;verify_conversion(&h,keys,&p)?;Ok(serde_json::json!({"status":"pass","conversion_verify_ms":start.elapsed().as_secs_f64()*1000.,"view_id":p.view.audit_id,"base_reverified":false}))}
pub fn bootstrap(bundle:&Path,n:usize,keys:&Path,cert:&Path,conversion:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("canonical authorization exists".into());}let start=Instant::now();if !matches!(audit_cut::load(cert)?,audit_cut::AuditProof::Exact{..}){return Err("canonical approval requires exact-origin cut".into());}
 let(base,result)=audit_query::approved_base(bundle,n,keys,cert,false)?;let p:Conversion=read(conversion)?;let(lanes,obs)=observation(bundle)?;
 if lanes!=p.view.lanes||obs!=p.view.observation_id{return Err("canonical observation contract".into());}let cv=Instant::now();verify_conversion(&base,keys,&p)?;let conversion_verify_ms=cv.elapsed().as_secs_f64()*1000.;
 let auth=Authorization{version:V.into(),authorized_core:base.base_id,view:p.view};save(out,&auth)?;
 Ok(serde_json::json!({"status":"pass","bootstrap_ms":start.elapsed().as_secs_f64()*1000.,"conversion_verify_ms":conversion_verify_ms,"base_verification":result,"view_id":auth.view.audit_id,"authorized_core":auth.authorized_core,"root_only":true,"handle_bytes":fs::metadata(out)?.len()}))
}
fn request(q:&Request,v:&View)->Result<(usize,usize,usize)>{
 if q.version!=V||q.channel!="receipt_address"||q.lane>1||q.start<1||q.start>=q.end||q.end>v.lanes[q.lane]+1||q.predicates.len()>3{return Err("canonical request scope".into());}
 let mut seen=BTreeSet::new();let mut degree=1;for p in &q.predicates{let n=match p.field{0|7=>3,3=>16,_=>return Err("canonical query erased/unapproved field".into())};if p.equals as usize>=n||!seen.insert(p.field){return Err("canonical predicate domain".into());}degree+=n-1;}
 let off=if q.lane==0{0}else{v.lanes[0]};Ok((off+q.start-1,off+q.end-1,degree))
}
fn predicate(q:&Request,x:&[F],mask:F)->Result<F>{let mut v=mask;for p in &q.predicates{v*=audit_query::indicator(p,x[match p.field{0=>0,3=>1,7=>2,_=>return Err("canonical query field".into())}])?;}Ok(v)}
fn verify_query(v:&View,keys:&Path,q:&Request,p:&QueryProof)->Result<()>{
 check_view(v,keys)?;let(lo,hi,degree)=request(q,v)?;if p.version!=V||p.audit_id!=v.audit_id||p.request_hash!=sha(&serde_json::to_vec(q)?)||p.count>v.events as u64||p.values.len()!=3{return Err("canonical query contract".into());}
 let pre=(V,v,q,p.count);let(claim,point)=rq::sc_verify(v.rows,degree,F::from(p.count),&p.rounds,b"ProofRelay/v13/canonical-query-round",&pre)?;
 if predicate(q,&p.values,audit_query::prefix_eval(hi,&point)-audit_query::prefix_eval(lo,&point))?!=claim{return Err("canonical query terminal".into());}
 let vk=audit_cut::load_vk(keys)?;rq::batch_verify_key(&vk.query_eval,&v.columns,&point,&p.values,&p.opening,rq::tr(b"ProofRelay/v13/canonical-query-opening",&(pre,&p.rounds,&point,&p.values))?)
}
pub fn query_prove(index:&Path,view:&Path,keys:&Path,request_path:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("canonical query output exists".into());}let start=Instant::now();let v:View=load(view)?;check_view(&v,keys)?;let q:Request=load(request_path)?;let(lo,hi,degree)=request(&q,&v)?;let idx:Index=read(&index.join("index.bin"))?;
 if idx.view!=v||idx.columns.len()!=3||idx.columns.iter().any(|c|c.len()!=v.rows){return Err("canonical producer index".into());}let pk:QueryPK=nova::bin_load(keys.join("audit.pk.bin"))?;
 for(c,comm)in idx.columns.iter().zip(&v.columns){if audit_cut::query_commit(&pk,c)?.group().to_affine()!=*comm{return Err("canonical producer column commitment".into());}}
 let mut count=0u64;for i in lo..hi{let value=predicate(&q,&idx.columns.iter().map(|c|c[i]).collect::<Vec<_>>(),F::ONE)?;if value==F::ONE{count+=1;}else if value!=F::ZERO{return Err("canonical malformed row".into());}}
 let mask=(0..v.rows).map(|i|if i>=lo&&i<hi{F::ONE}else{F::ZERO}).collect::<Vec<_>>();let pre=(V,&v,&q,count);
 let(rounds,point,values)=rq::sc_prove(&idx.columns,&mask,degree,F::from(count),b"ProofRelay/v13/canonical-query-round",&pre,|x,m|predicate(&q,x,m))?;
 let opening=rq::batch_prove(&pk,&idx.columns,&v.columns,&point,&values,rq::tr(b"ProofRelay/v13/canonical-query-opening",&(pre,&rounds,&point,&values))?)?;
 let p=QueryProof{version:V.into(),audit_id:v.audit_id.clone(),request_hash:sha(&serde_json::to_vec(&q)?),count,rounds,values,opening};verify_query(&v,keys,&q,&p)?;nova::bin_save(out,&p)?;
 Ok(serde_json::json!({"status":"pass","count":count,"query_prove_ms":start.elapsed().as_secs_f64()*1000.,"proof_bytes":fs::metadata(out)?.len(),"degree":degree,"bound_to_execution_id":false,"view_id":v.audit_id}))
}
pub fn query_verify(auth:&Path,keys:&Path,request_path:&Path,proof:&Path)->Result<serde_json::Value>{let start=Instant::now();let a:Authorization=load(auth)?;if a.version!=V||a.authorized_core.len()!=64{return Err("owned canonical authorization required".into());}let q:Request=load(request_path)?;let p:QueryProof=read(proof)?;verify_query(&a.view,keys,&q,&p)?;Ok(serde_json::json!({"status":"pass","count":p.count,"query_verify_ms":start.elapsed().as_secs_f64()*1000.,"authorized_core":a.authorized_core,"view_id":a.view.audit_id,"base_reverified":false,"archive_read":false}))}
pub fn address_ablation(index:&Path)->Result<serde_json::Value>{let idx:Index=read(&index.join("index.bin"))?;let n=idx.view.events;let first=(1..n).find(|i|(0..3).any(|j|idx.columns[j][0]!=idx.columns[j][*i])).ok_or("address ablation needs two distinct records")?;let mut bad=idx.columns.clone();for c in &mut bad{c.swap(0,first);}let p=powers(F::from(7),6);let gamma=F::from(123456789);let sum=|cols:&Vec<Vec<F>>,address:bool|->Result<F>{let mut s=F::ZERO;for i in 0..idx.view.rows{let seq=if i>=n{0}else if i<idx.view.lanes[0]{i+1}else{i-idx.view.lanes[0]+1};let lane=usize::from(i>=idx.view.lanes[0]&&i<n);let mut t=cols[0][i]+p[1]*cols[1][i]+p[2]*cols[2][i];if address{t+=p[3]*F::from(seq as u64)+p[4]*F::from(lane as u64)+p[5]*if i<n{F::ONE}else{F::ZERO};}s+=Option::<F>::from((gamma-t).invert()).ok_or("ablation pole")?;}Ok(s)};
 if sum(&idx.columns,false)?!=sum(&bad,false)?||sum(&idx.columns,true)?==sum(&bad,true)?{return Err("address-free permutation ablation unexpected".into());}Ok(serde_json::json!({"status":"pass","actual_canonical_rows_swapped":true,"address_free_multiset_accepts":true,"address_bound_multiset_rejects":true,"complete_protocol_forgery_claimed":false}))}
pub fn rerandomize_archive(bundle:&Path,n:usize,out:&Path)->Result<serde_json::Value>{
 use ark_bn254::Bn254;use ark_groth16::{Groth16,VerifyingKey,Proof,prepare_verifying_key};use rand::rngs::OsRng;
 if out.exists(){return Err("rerandomized archive exists".into());}let vk:VerifyingKey<Bn254>=load_bin(bundle.join("params/local.vk"))?;let pvk=prepare_verifying_key(&vk);fs::create_dir_all(out.join("params"))?;fs::create_dir(out.join("packets"))?;
 for name in ["expected.json","policy.json","seals.json","source.json","approved-source.json","params/local.vk","params/program.json"]{if bundle.join(name).exists(){fs::copy(bundle.join(name),out.join(name))?;}}
 fs::copy(bundle.join(format!("expected-{n}.json")),out.join(format!("expected-{n}.json")))?;
 for i in 0..n{let mut packet:Packet=load(bundle.join(format!("packets/event-{i}.json")))?;let x=packet.inputs()?;let proof:Proof<Bn254>=decode(&packet.proof)?;if !Groth16::<Bn254>::verify_proof(&pvk,&proof,&x)?{return Err("rerandomization input proof".into());}let new=Groth16::<Bn254>::rerandomize_proof(&vk,&proof,&mut OsRng);if !Groth16::<Bn254>::verify_proof(&pvk,&new,&x)?{return Err("rerandomization output proof".into());}packet.proof=encode(&new);save(out.join(format!("packets/event-{i}.json")),&packet)?;}
 fs::copy(out.join("packets/event-0.json"),out.join("genesis.json"))?;
 Ok(serde_json::json!({"status":"pass","rerandomized_proof_bytes":n,"statements_and_signed_closures_unchanged":true,"private_local_witnesses_read":false,"new_model_calls":0,"new_private_proving_events":0}))
}
pub fn attacks(base_handle:&Path,keys:&Path,conversion:&Path,auth:&Path,request_path:&Path,query_proof:&Path)->Result<serde_json::Value>{
 let h:Approved=load(base_handle)?;let p:Conversion=read(conversion)?;verify_conversion(&h,keys,&p)?;let mut rejected=0;
 for k in 0..6{let mut b=p.clone();match k{0=>b.base_id="00".repeat(32),1=>{b.view.columns[0]=(G1::from(b.view.columns[0])+G1::generator()).to_affine();b.view.audit_id=view_id(&b.view)?;},2=>b.inverses[0]=(G1::from(b.inverses[0])+G1::generator()).to_affine(),3=>b.rounds[0][0]+=F::ONE,4=>b.values[7]+=F::ONE,_=>b.nonce+=1};if verify_conversion(&h,keys,&b).is_ok(){return Err("canonical conversion mutation accepted".into());}rejected+=1;}
 let a:Authorization=load(auth)?;let q:Request=load(request_path)?;let p:QueryProof=read(query_proof)?;verify_query(&a.view,keys,&q,&p)?;
 for k in 0..5{let mut b=p.clone();match k{0=>b.count+=1,1=>b.audit_id="00".repeat(32),2=>b.rounds[0][0]+=F::ONE,3=>b.values[0]+=F::ONE,_=>b.request_hash="00".repeat(32)};if verify_query(&a.view,keys,&q,&b).is_ok(){return Err("canonical query mutation accepted".into());}rejected+=1;}
 Ok(serde_json::json!({"status":"pass","rejected":rejected,"conversion_remains_base_bound":true,"query_binds_observation_view":true}))
}
#[cfg(test)]mod tests{
 use super::*;
 #[test]fn canonical_public_address_extensions_match_direct_folding(){for d in 1..=7{let b=1usize<<d;for n in 1..=b{for n0 in[0,n/2,n]{let v=View{version:V.into(),observation_id:String::new(),audit_id:String::new(),srs_id:String::new(),rows:b,events:n,lanes:[n0,n-n0],columns:Vec::new()};let point=(0..d).map(|j|F::from((j+2)as u64)*Option::<F>::from(F::from(11).invert()).unwrap()).collect::<Vec<_>>();let mut cols=vec![Vec::new();3];for i in 0..b{cols[0].push(if i<n{F::ONE}else{F::ZERO});cols[1].push(F::from(if i>=n{0}else if i<n0{i+1}else{i-n0+1}as u64));cols[2].push(if i>=n0&&i<n{F::ONE}else{F::ZERO});}assert_eq!(public_values(&v,&point),[fold(&cols[0],&point),fold(&cols[1],&point),fold(&cols[2],&point)]);}}}}
 #[test]fn inverse_sum_separates_multiplicities_and_not_only_distinct_elements(){let a=[F::from(1),F::from(1),F::from(2)];let b=[F::from(1),F::from(2),F::from(2)];let sum=|v:&[F]|v.iter().map(|x|Option::<F>::from((F::from(9)-x).invert()).unwrap()).sum::<F>();assert_ne!(sum(&a),sum(&b));}
}
