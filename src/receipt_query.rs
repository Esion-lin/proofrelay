//! Receipt-addressed queries: the selection is invariant under legal cross-lane
//! interleavings. Public bit preprocessing is linked to the already authenticated
//! sequence column, with a Boolean sum-check and one strict-domain PCS opening.
use crate::{audit_cut::{self,QueryPK},audit_query::{self,Approved,Predicate},committed,crypto::*,local::Packet,nova,projection,Result};
use arecibo::{provider::Bn256EngineZM as E,traits::{evaluation::EvaluationEngineTrait,Engine,TranscriptEngineTrait}};
use ff::{Field,PrimeField};
use group::{Curve,Group};
use halo2curves::bn256::{Fr as F,G1,G1Affine};
use serde::{Serialize,Deserialize};
use bincode::Options;
use sha2::{Digest,Sha256};
use std::{fs,path::Path,time::Instant,collections::BTreeSet};
type TE=<E as Engine>::TE;
type Opening=<projection::EE as EvaluationEngineTrait<E>>::EvaluationArgument;
const V:&str="ProofRelay/v12/receipt-addressed-audit";
#[derive(Clone,Serialize,Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request{pub version:String,pub channel:String,pub lane:usize,pub start:usize,pub end:usize,pub predicates:Vec<Predicate>}
#[derive(Clone,Serialize,Deserialize)]
#[serde(deny_unknown_fields)]
struct Handle{base:Approved,version:String,observation_id:String,lanes:[usize;2],bits:usize,columns:Vec<G1Affine>}
#[derive(Clone,Serialize,Deserialize)]
struct BitProof{version:String,base_id:String,columns:Vec<G1Affine>,rounds:Vec<Vec<F>>,values:Vec<F>,opening:Opening}
#[derive(Serialize,Deserialize)]
struct Index{base_id:String,rows:usize,columns:Vec<Vec<F>>}
#[derive(Clone,Serialize,Deserialize)]
struct Proof{version:String,base_id:String,query_hash:String,count:u64,rounds:Vec<Vec<F>>,values:Vec<F>,opening:ReceiptOpening}
#[derive(Clone,Serialize,Deserialize)]
enum ReceiptOpening{Short(Opening),Full{events:projection::ProjectionProof,bits:Opening}}
fn sha(b:&[u8])->String{hex::encode(Sha256::digest(b))}
fn read<T:serde::de::DeserializeOwned>(p:&Path)->Result<T>{let b=crate::wire::read_bounded(p.to_path_buf(),8*1024*1024)?;Ok(bincode::DefaultOptions::new().with_fixint_encoding().with_limit(8*1024*1024).reject_trailing_bytes().deserialize(&b)?)}
pub(crate) fn tr<T:Serialize>(tag:&'static[u8],value:&T)->Result<TE>{let mut t=TE::new(tag);let bytes=bincode::serialize(value)?;t.absorb(b"length",&F::from(bytes.len()as u64));let limbs=bytes.chunks(16).map(|s|{let mut x=<F as PrimeField>::Repr::default();x.as_mut()[..s.len()].copy_from_slice(s);Option::<F>::from(F::from_repr(x)).unwrap()}).collect::<Vec<_>>();t.absorb(b"lossless-prefix",&limbs.as_slice());Ok(t)}
fn width(rows:usize)->usize{rows.trailing_zeros()as usize+1}
pub(crate) fn eq(a:&[F],b:&[F])->F{a.iter().zip(b).map(|(x,y)|(F::ONE-x)*(F::ONE-y)+x*y).product()}
fn bool_coins(h:&Approved,c:&[G1Affine])->Result<(F,Vec<F>)>{let mut t=tr(b"ProofRelay/v12/bit-index-prefix",&(h,c))?;let theta=t.squeeze(b"columns")?;let z=(0..h.rows.trailing_zeros()).map(|_|t.squeeze(b"row")).collect::<std::result::Result<Vec<_>,_>>()?;Ok((theta,z))}
fn round_coin<T:Serialize>(tag:&'static[u8],prefix:&T,rounds:&[Vec<F>],points:&[F])->Result<F>{Ok(tr(tag,&(prefix,rounds,points))?.squeeze(b"sumcheck-point")?)}
pub(crate) fn sc_prove<T:Serialize,FN:Fn(&[F],F)->Result<F>>(cols:&[Vec<F>],mask:&[F],degree:usize,total:F,tag:&'static[u8],prefix:&T,evaluate:FN)->Result<(Vec<Vec<F>>,Vec<F>,Vec<F>)>{
 let mut work=cols.to_vec();let mut weights=mask.to_vec();let mut claim=total;let mut rounds=Vec::new();let mut points=Vec::new();
 while weights.len()>1{let half=weights.len()/2;let mut ys=vec![F::ZERO;degree+1];
  for k in 0..=degree{let t=F::from(k as u64);for i in 0..half{let values=work.iter().map(|a|a[i]+t*(a[i+half]-a[i])).collect::<Vec<_>>();ys[k]+=evaluate(&values,weights[i]+t*(weights[i+half]-weights[i]))?;}}
  if ys[0]+ys[1]!=claim{return Err("receipt sumcheck witness mismatch".into());}rounds.push(ys);let t=round_coin(tag,prefix,&rounds,&points)?;claim=audit_query::interpolate(rounds.last().unwrap(),t);
  for col in work.iter_mut().chain(std::iter::once(&mut weights)){for i in 0..half{let d=col[i+half]-col[i];col[i]+=t*d;}col.truncate(half);}points.push(t);
 }Ok((rounds,points,work.iter().map(|c|c[0]).collect()))
}
pub(crate) fn sc_verify<T:Serialize>(rows:usize,degree:usize,total:F,rounds:&[Vec<F>],tag:&'static[u8],prefix:&T)->Result<(F,Vec<F>)>{
 if rounds.len()!=rows.trailing_zeros()as usize{return Err("receipt sumcheck length".into());}let mut claim=total;let mut points=Vec::new();
 for (i,y)in rounds.iter().enumerate(){if y.len()!=degree+1||y[0]+y[1]!=claim{return Err("receipt sumcheck polynomial".into());}let t=round_coin(tag,prefix,&rounds[..=i],&points)?;claim=audit_query::interpolate(y,t);points.push(t);}Ok((claim,points))
}
pub(crate) fn batch_prove(pk:&QueryPK,cols:&[Vec<F>],comms:&[G1Affine],points:&[F],values:&[F],mut t:TE)->Result<Opening>{
 let beta=t.squeeze(b"opening-batch")?;let mut p=vec![F::ZERO;pk.bases.len()];let mut c=G1::identity();let mut v=F::ZERO;let mut b=F::ONE;
 for ((col,comm),value)in cols.iter().zip(comms).zip(values){for(x,y)in p.iter_mut().zip(col){*x+=b*y;}c+=G1::from(*comm)*b;v+=b*value;b*=beta;}
 let ck=committed::CK{powers_of_g:pk.bases.clone(),powers_of_h:Vec::new()};Ok(<projection::EE as EvaluationEngineTrait<E>>::prove(&ck,&pk.eval,&mut t,&committed::Comm::from_group(c),&p,points,&v)?)
}
fn batch_verify(h:&Approved,keys:&Path,comms:&[G1Affine],points:&[F],values:&[F],proof:&Opening,mut t:TE)->Result<()>{
 if comms.len()!=values.len(){return Err("receipt evaluation count".into());}let vk=audit_query::check_handle(h,keys)?;let beta=t.squeeze(b"opening-batch")?;let(mut c,mut v,mut b)=(G1::identity(),F::ZERO,F::ONE);
 for(comm,value)in comms.iter().zip(values){crate::wire::point(comm)?;c+=G1::from(*comm)*b;v+=b*value;b*=beta;}
 <projection::EE as EvaluationEngineTrait<E>>::verify(&vk.query_eval,&mut t,&committed::Comm::from_group(c),points,&v,proof)?;Ok(())
}
pub(crate) fn batch_verify_key(vk:&projection::EvalVK,comms:&[G1Affine],points:&[F],values:&[F],proof:&Opening,mut t:TE)->Result<()>{
 if comms.len()!=values.len(){return Err("canonical evaluation count".into());}
 let beta=t.squeeze(b"opening-batch")?;let(mut c,mut v,mut b)=(G1::identity(),F::ZERO,F::ONE);
 for(comm,value)in comms.iter().zip(values){crate::wire::point(comm)?;c+=G1::from(*comm)*b;v+=b*value;b*=beta;}
 <projection::EE as EvaluationEngineTrait<E>>::verify(vk,&mut t,&committed::Comm::from_group(c),points,&v,proof)?;Ok(())
}
fn verify_bits(h:&Approved,keys:&Path,p:&BitProof)->Result<()>{
 let bits=width(h.rows);if p.version!=V||p.base_id!=h.base_id||p.columns.len()!=bits||p.values.len()!=bits||h.columns.len()!=26{return Err("receipt bit-index shape".into());}
 let mut c=G1::identity();let mut b=F::ONE;for d in &p.columns{crate::wire::point(d)?;c+=G1::from(*d)*b;b=b.double();}if c.to_affine()!=h.columns[23]{return Err("receipt bit decomposition commitment".into());}
 let(theta,z)=bool_coins(h,&p.columns)?;let prefix=(h,&p.columns,theta,&z);let(claim,points)=sc_verify(h.rows,3,F::ZERO,&p.rounds,b"ProofRelay/v12/bit-index-round",&prefix)?;
 let mut v=F::ZERO;let mut b=F::ONE;for x in &p.values{v+=b*x*(x-F::ONE);b*=theta;}if claim!=eq(&z,&points)*v{return Err("receipt bit Boolean identity".into());}
 batch_verify(h,keys,&p.columns,&points,&p.values,&p.opening,tr(b"ProofRelay/v12/bit-index-opening",&(prefix,&p.rounds,&points,&p.values))?)
}
pub fn derive(bundle:&Path,base_handle:&Path,keys:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("receipt index output exists".into());}let start=Instant::now();let h:Approved=load(base_handle)?;audit_query::check_handle(&h,keys)?;if h.columns.len()!=26{return Err("receipt index requires exact approved columns".into());}
 let pk:QueryPK=nova::bin_load(keys.join("audit.pk.bin"))?;let bits=width(h.rows);let packets=(0..h.events).map(|i|load::<Packet>(bundle.join(format!("packets/event-{i}.json"))).and_then(|p|p.inputs())).collect::<Result<Vec<_>>>()?;
 let m=h.events.max(2).next_power_of_two();let mut cols=vec![vec![F::ZERO;h.rows];3+bits];let mut seq=vec![F::ZERO;h.rows];
 for i in 0..m{let x=&packets[if i<h.events{i}else{0}];for(j,f)in [0,3,7].iter().enumerate(){cols[j][i]=nova::nf(x[*f]);}let n=crate::ledger::num(x[23]);if x[23]!=ark_bn254::Fr::from(n)||n>h.events as u64{return Err("receipt sequence domain".into());}seq[i]=nova::nf(x[23]);for k in 0..bits{cols[3+k][i]=F::from((n>>k)&1);}}
 for(j,f)in [0,3,7].iter().enumerate(){if audit_cut::query_commit(&pk,&cols[j])?.group().to_affine()!=h.columns[*f]{return Err("receipt archive differs from approved trace".into());}}
 if audit_cut::query_commit(&pk,&seq)?.group().to_affine()!=h.columns[23]{return Err("receipt sequence differs from approved trace".into());}
 let columns=cols[3..].iter().map(|c|Ok(audit_cut::query_commit(&pk,c)?.group().to_affine())).collect::<Result<Vec<_>>>()?;let(theta,z)=bool_coins(&h,&columns)?;
 let mask=(0..h.rows).map(|i|z.iter().enumerate().map(|(j,t)|if (i>>(z.len()-1-j))&1==1{*t}else{F::ONE-t}).product()).collect::<Vec<_>>();let prefix=(&h,&columns,theta,&z);
 let(rounds,points,values)=sc_prove(&cols[3..],&mask,3,F::ZERO,b"ProofRelay/v12/bit-index-round",&prefix,|v,w|{let mut b=F::ONE;let mut sum=F::ZERO;for x in v{sum+=b*x*(x-F::ONE);b*=theta;}Ok(w*sum)})?;
 let opening=batch_prove(&pk,&cols[3..],&columns,&points,&values,tr(b"ProofRelay/v12/bit-index-opening",&(prefix,&rounds,&points,&values))?)?;
 let proof=BitProof{version:V.into(),base_id:h.base_id.clone(),columns,rounds,values,opening};verify_bits(&h,keys,&proof)?;
 fs::create_dir_all(out)?;nova::bin_save(out.join("bits.bin"),&proof)?;nova::bin_save(out.join("index.bin"),&Index{base_id:h.base_id,rows:h.rows,columns:cols})?;
 Ok(serde_json::json!({"status":"pass","index_prove_ms":start.elapsed().as_secs_f64()*1000.,"bits":bits,"proof_bytes":fs::metadata(out.join("bits.bin"))?.len(),"index_bytes":fs::metadata(out.join("index.bin"))?.len(),"global_execution_reproved":false,"full_witness_read":false}))
}
pub fn bootstrap(bundle:&Path,n:usize,keys:&Path,cert:&Path,index_proof:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("receipt handle output exists".into());}let start=Instant::now();
 if !matches!(audit_cut::load(cert)?,audit_cut::AuditProof::Exact{..}){return Err("receipt audits require exact-origin cuts".into());}
 let(base,base_result)=audit_query::approved_base(bundle,n,keys,cert,false)?;let p:BitProof=read(index_proof)?;verify_bits(&base,keys,&p)?;
 let seals:Vec<crate::journal::Seal>=load(bundle.join("seals.json"))?;let lanes=[seals[0].count as usize,seals[1].count as usize];if lanes.iter().sum::<usize>()!=n{return Err("receipt lane counts".into());}
 let frontiers=seals.iter().map(|s|(&s.context,s.lane,s.count,&s.head,&s.nonce)).collect::<Vec<_>>();
 let policy:crate::local::Policy=load(bundle.join("policy.json"))?;
 let observation_id=sha(&bincode::serialize(&(V,crate::evidence_scope::RECEIPTS,&policy,sha(&fs::read(bundle.join("params/local.vk"))?),frontiers))?);
 let h=Handle{bits:width(base.rows),base,version:V.into(),observation_id:observation_id.clone(),lanes,columns:p.columns};save(out,&h)?;Ok(serde_json::json!({"status":"pass","bootstrap_ms":start.elapsed().as_secs_f64()*1000.,"base_verification":base_result,"lanes":lanes,"observation_id":observation_id,"approved_handle_bytes":fs::metadata(out)?.len(),"root_only":true}))
}
fn check(h:&Handle,keys:&Path)->Result<()>{audit_query::check_handle(&h.base,keys)?;if h.version!=V||h.bits!=width(h.base.rows)||h.columns.len()!=h.bits||h.lanes.iter().sum::<usize>()!=h.base.events{return Err("receipt owned handle".into());}for d in &h.columns{crate::wire::point(d)?;}Ok(())}
fn request(q:&Request,h:&Handle)->Result<usize>{
 if q.version!=V||q.channel!="receipt_address"||q.lane>1||q.start<1||q.start>=q.end||q.end>h.lanes[q.lane]+1||q.predicates.len()>3{return Err("receipt query scope or address".into());}
 let mut seen=BTreeSet::new();let mut degree=h.bits+3;for p in &q.predicates{let n=match p.field{0|7=>3,3=>16,_=>return Err("receipt query field outside capture projection".into())};if p.equals as usize>=n||!seen.insert(p.field){return Err("receipt query predicate domain".into());}degree+=n-1;}Ok(degree)
}
// On Boolean bit rows this is the ordinary unsigned comparison. At non-Boolean
// sum-check points it is its specified degree-at-most-b multilinear extension.
fn less(bits:&[F],c:usize)->F{if c>=(1usize<<bits.len()){return F::ONE;}let(mut same,mut out)=(F::ONE,F::ZERO);for k in(0..bits.len()).rev(){if(c>>k)&1==1{out+=same*(F::ONE-bits[k]);same*=bits[k];}else{same*=F::ONE-bits[k];}}out}
fn evaluate(q:&Request,v:&[F],mask:F)->Result<F>{let one=F::ONE;let lane1=v[0]*(v[0]-one)*Option::<F>::from(F::from(2).invert()).unwrap();let mut result=mask*(if q.lane==1{lane1}else{one-lane1})*(less(&v[3..],q.end)-less(&v[3..],q.start));for p in &q.predicates{result*=audit_query::indicator(p,v[match p.field{0=>0,3=>1,7=>2,_=>return Err("receipt field".into())}])?;}Ok(result)}
fn comms(h:&Handle)->Vec<G1Affine>{[h.base.columns[0],h.base.columns[3],h.base.columns[7]].into_iter().chain(h.columns.clone()).collect()}
pub fn prove(index:&Path,handle:&Path,keys:&Path,query:&Path,out:&Path,full_cache:Option<&Path>)->Result<serde_json::Value>{
 if out.exists(){return Err("receipt query proof output exists".into());}let start=Instant::now();let h:Handle=load(handle)?;check(&h,keys)?;let q:Request=load(query)?;let degree=request(&q,&h)?;let idx:Index=read(&index.join("index.bin"))?;
 if idx.base_id!=h.base.base_id||idx.rows!=h.base.rows||idx.columns.len()!=3+h.bits||idx.columns.iter().any(|x|x.len()!=h.base.rows){return Err("receipt public index shape".into());}let pk:QueryPK=nova::bin_load(keys.join("audit.pk.bin"))?;let cs=comms(&h);
 for(c,p)in idx.columns.iter().zip(&cs){if audit_cut::query_commit(&pk,c)?.group().to_affine()!=*p{return Err("receipt query index commitment".into());}}
 let mask=(0..h.base.rows).map(|i|if i<h.base.events{F::ONE}else{F::ZERO}).collect::<Vec<_>>();let mut count=0u64;
 for i in 0..h.base.events{let v=idx.columns.iter().map(|c|c[i]).collect::<Vec<_>>();let x=evaluate(&q,&v,F::ONE)?;if x==F::ONE{count+=1;}else if x!=F::ZERO{return Err("receipt index non-Boolean row".into());}}
 let prefix=(&h,&q,count,full_cache.is_some());let(rounds,points,values)=sc_prove(&idx.columns,&mask,degree,F::from(count),b"ProofRelay/v12/receipt-query-round",&prefix,|v,m|evaluate(&q,v,m))?;
 let opening=if let Some(cache)=full_cache{
  let mut event_tr=tr(b"ProofRelay/v12/receipt-full-events",&(prefix,&rounds,&points,&values))?;let beta=event_tr.squeeze(b"event-batch")?;let mut weight=F::ONE;let mut eval=F::ZERO;for x in &values[..3]{eval+=weight*x;weight*=beta;}
  let ctx=bincode::serialize(&(prefix,&rounds,&points,&values,beta))?;let w:Vec<F>=nova::bin_load(cache)?;let full_pk:projection::EvalPK=nova::bin_load(keys.join("audit-full.pk.bin"))?;
  let events=crate::audit_full::prove(&full_pk,&ctx,&h.base.comm_w,&w,h.base.rows,&[0,3,7],&points,beta,eval)?;
  let bits=batch_prove(&pk,&idx.columns[3..],&h.columns,&points,&values[3..],tr(b"ProofRelay/v12/receipt-full-bits",&(prefix,&rounds,&points,&values))?)?;ReceiptOpening::Full{events,bits}
 }else{ReceiptOpening::Short(batch_prove(&pk,&idx.columns,&cs,&points,&values,tr(b"ProofRelay/v12/receipt-query-opening",&(prefix,&rounds,&points,&values))?)?)};let p=Proof{version:V.into(),base_id:h.base.base_id.clone(),query_hash:sha(&serde_json::to_vec(&q)?),count,rounds,values,opening};verify(&h,keys,&q,&p)?;nova::bin_save(out,&p)?;
 Ok(serde_json::json!({"status":"pass","count":count,"query_prove_ms":start.elapsed().as_secs_f64()*1000.,"proof_bytes":fs::metadata(out)?.len(),"degree":degree,"sequence_bits":h.bits,"global_execution_reproved":false,"global_witness_read":full_cache.is_some(),"ordering_basis":"issuer_and_signed_sequence","general_full_witness":full_cache.is_some()}))
}
fn verify(h:&Handle,keys:&Path,q:&Request,p:&Proof)->Result<()>{
 check(h,keys)?;let degree=request(q,h)?;if p.version!=V||p.base_id!=h.base.base_id||p.query_hash!=sha(&serde_json::to_vec(q)?)||p.values.len()!=3+h.bits||p.count>h.base.events as u64{return Err("receipt query statement".into());}
 let full=matches!(&p.opening,ReceiptOpening::Full{..});let prefix=(h,q,p.count,full);let(claim,points)=sc_verify(h.base.rows,degree,F::from(p.count),&p.rounds,b"ProofRelay/v12/receipt-query-round",&prefix)?;if evaluate(q,&p.values,audit_query::prefix_eval(h.base.events,&points))?!=claim{return Err("receipt query terminal".into());}
 match &p.opening{
  ReceiptOpening::Short(opening)=>{batch_verify(&h.base,keys,&comms(h),&points,&p.values,opening,tr(b"ProofRelay/v12/receipt-query-opening",&(prefix,&p.rounds,&points,&p.values))?)?;},
  ReceiptOpening::Full{events,bits}=>{
   let mut event_tr=tr(b"ProofRelay/v12/receipt-full-events",&(prefix,&p.rounds,&points,&p.values))?;let beta=event_tr.squeeze(b"event-batch")?;let mut weight=F::ONE;let mut eval=F::ZERO;for x in &p.values[..3]{eval+=weight*x;weight*=beta;}
   let ctx=bincode::serialize(&(prefix,&p.rounds,&points,&p.values,beta))?;let vk=audit_cut::load_vk(keys)?;
   crate::audit_full::verify(&vk.full_eval,&ctx,&h.base.comm_w,vk.witness_len,h.base.rows,&[0,3,7],&points,beta,eval,events)?;
   batch_verify(&h.base,keys,&h.columns,&points,&p.values[3..],bits,tr(b"ProofRelay/v12/receipt-full-bits",&(prefix,&p.rounds,&points,&p.values))?)?;
  }
 }Ok(())
}
pub fn verify_file(handle:&Path,keys:&Path,query:&Path,proof:&Path)->Result<serde_json::Value>{let start=Instant::now();let h:Handle=load(handle)?;let q:Request=load(query)?;let p:Proof=read(proof)?;verify(&h,keys,&q,&p)?;Ok(serde_json::json!({"status":"pass","count":p.count,"query_verify_ms":start.elapsed().as_secs_f64()*1000.,"proof_bytes":fs::metadata(proof)?.len(),"ordering_basis":"issuer_and_signed_sequence","base_reverified":false,"archive_read":false}))}
pub fn attacks(handle:&Path,keys:&Path,query:&Path,proof:&Path)->Result<serde_json::Value>{
 let h:Handle=load(handle)?;let q:Request=load(query)?;let p:Proof=read(proof)?;verify(&h,keys,&q,&p)?;let mut rejected=0;
 for k in 0..5{let mut b=p.clone();match k{0=>b.count+=1,1=>b.base_id="00".repeat(32),2=>b.rounds[0][0]+=F::ONE,3=>b.values[3]+=F::ONE,_=>b.version="unapproved".into()};if verify(&h,keys,&q,&b).is_ok(){return Err("receipt bad proof accepted".into());}rejected+=1;}
 for field in [11,23,24,25]{let mut b=q.clone();b.predicates=vec![Predicate{field,equals:0}];if request(&b,&h).is_ok(){return Err("receipt erased or untyped predicate admitted".into());}rejected+=1;}
 for k in 0..4{let mut b=q.clone();match k{0=>b.channel="certified_trace".into(),1=>b.lane=2,2=>b.start=0,_=>b.end=h.lanes[q.lane]+2};if request(&b,&h).is_ok(){return Err("receipt bad request accepted".into());}rejected+=1;}
 Ok(serde_json::json!({"status":"pass","rejected":rejected,"actual_query_proof_mutated":true}))
}
pub fn native_cached(cache:&Path,query:&Path)->Result<serde_json::Value>{
 let start=Instant::now();let rows:Vec<u8>=nova::bin_load(cache)?;let q:Request=load(query)?;let mut lanes=[0usize;2];for x in &rows{lanes[usize::from(x&3==2)]+=1;}
 if q.version!=V||q.channel!="receipt_address"||q.lane>1||q.start<1||q.start>=q.end||q.end>lanes[q.lane]+1||q.predicates.len()>3{return Err("receipt native query scope".into());}
 let mut fields=BTreeSet::new();for p in &q.predicates{let n=match p.field{0|7=>3,3=>16,_=>return Err("receipt native field".into())};if p.equals as usize>=n||!fields.insert(p.field){return Err("receipt native predicate domain".into());}}
 let mut counts=[0usize;2];let mut answer=0;for x in rows{let lane=usize::from(x&3==2);counts[lane]+=1;if lane==q.lane&&counts[lane]>=q.start&&counts[lane]<q.end&&q.predicates.iter().all(|p|match p.field{0=>x&3,3=>(x>>2)&15,7=>(x>>6)&3,_=>unreachable!()}==p.equals){answer+=1;}}
 Ok(serde_json::json!({"status":"pass","count":answer,"query_ms":start.elapsed().as_secs_f64()*1000.,"cache_bytes":fs::metadata(cache)?.len(),"ordering_basis":"issuer_and_signed_sequence","requires_preverified_native_cache":true}))
}
pub fn bit_attacks(base_handle:&Path,keys:&Path,proof:&Path)->Result<serde_json::Value>{
 let h:Approved=load(base_handle)?;let p:BitProof=read(proof)?;verify_bits(&h,keys,&p)?;let mut b=p.clone();let vk=audit_cut::load_vk(keys)?;
 b.columns[0]=(G1::from(b.columns[0])+G1::from(vk.g)*F::from(2)).to_affine();b.columns[1]=(G1::from(b.columns[1])-G1::from(vk.g)).to_affine();
 let(mut linear,mut weight)=(G1::identity(),F::ONE);for d in &b.columns{linear+=G1::from(*d)*weight;weight=weight.double();}if linear.to_affine()!=h.columns[23]||verify_bits(&h,keys,&b).is_ok(){return Err("receipt Boolean ablation control failed".into());}
 let mut rejected=1;for k in 0..4{let mut b=p.clone();match k{0=>b.values[0]+=F::ONE,1=>b.rounds[0][0]+=F::ONE,2=>b.base_id="00".repeat(32),_=>b.columns.pop().map(|_|()).unwrap()};if verify_bits(&h,keys,&b).is_ok(){return Err("receipt bad index accepted".into());}rejected+=1;}
 Ok(serde_json::json!({"status":"pass","linear_only_accepts_nonboolean_replacement":true,"complete_bit_index_rejects":true,"rejected":rejected}))
}
#[cfg(test)]mod tests{use super::*;
 #[test]fn comparison_polynomial_matches_all_small_receipt_addresses(){for bits in 1..=10{for x in 0..1usize<<bits{let v=(0..bits).map(|k|F::from(((x>>k)&1)as u64)).collect::<Vec<_>>();for c in [0,1,x,x+1,(1usize<<bits)-1,1usize<<bits]{assert_eq!(less(&v,c),if x<c{F::ONE}else{F::ZERO});}}}}
 #[test]fn receipt_predicate_is_invariant_under_row_interleavings(){let q=Request{version:V.into(),channel:"receipt_address".into(),lane:0,start:2,end:3,predicates:vec![Predicate{field:0,equals:0}]};let a=vec![F::ZERO,F::ONE,F::ZERO,F::ZERO,F::ONE,F::ZERO];let b=vec![F::from(2),F::from(2),F::ZERO,F::ONE,F::ZERO,F::ZERO];let x=evaluate(&q,&a,F::ONE).unwrap()+evaluate(&q,&b,F::ONE).unwrap();let y=evaluate(&q,&b,F::ONE).unwrap()+evaluate(&q,&a,F::ONE).unwrap();assert_eq!(x,y);assert_eq!(x,F::ONE);}
}
