//! Adaptive queries over a bootstrapped, closed receipt projection. The trusted
//! handle is created by full verification, never accepted from a prover as approval.
use crate::{audit_cut::{self,CutVK,QueryPK}, certificate, committed, crypto::*, local::Packet, nova, projection, Result};
use arecibo::{provider::Bn256EngineZM as E, traits::{evaluation::EvaluationEngineTrait, Engine, TranscriptEngineTrait}};
use bincode::Options;
use ff::{Field,PrimeField};
use group::{Curve,Group};
use halo2curves::bn256::{Fr as F,G1,G1Affine};
use serde::{Serialize,Deserialize};
use sha2::{Sha256,Digest};
use std::{collections::BTreeSet,fs,path::Path,time::Instant};
type TE=<E as Engine>::TE;
const V:&str="ProofRelay/v11/certified-window-query";
#[derive(Clone,Serialize,Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Predicate {pub field:usize,pub equals:u8}
#[derive(Clone,Serialize,Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Query {pub version:String,pub channel:String,pub predicates:Vec<Predicate>,
    #[serde(default)] pub start:usize, #[serde(default)] pub end:Option<usize>}
#[derive(Clone,Serialize,Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Approved {
    pub version:String,pub base_id:String,pub key_id:String,pub audit_vk_hash:String,
    pub rows:usize,pub events:usize,pub scope:String,pub columns:Vec<G1Affine>,pub comm_w:committed::Comm,
}
#[derive(Clone,Serialize,Deserialize)]
pub struct QueryProof {
    pub version:String,pub base_id:String,pub query_hash:String,pub count:u64,
    pub rounds:Vec<Vec<F>>,pub values:Vec<F>,
    pub opening:QueryOpening,
}
#[derive(Clone,Serialize,Deserialize)]
pub enum QueryOpening {
    Cut(<projection::EE as EvaluationEngineTrait<E>>::EvaluationArgument),
    Full(projection::ProjectionProof),
}
fn digest(b:&[u8])->String {hex::encode(Sha256::digest(b))}
fn range(field:usize)->Result<usize> {match field {0|7=>Ok(3),3=>Ok(16),_=>Err("query field is unsupported or outside the receipt projection".into())}}
impl Query {
    pub fn window(&self,n:usize)->Result<(usize,usize)> {
        let end=self.end.unwrap_or(n);
        if self.start>=end || end>n {return Err("query window outside the certified trace".into());}
        Ok((self.start,end))
    }
    pub fn degree(&self)->Result<usize> {
        if self.version!=V || self.channel!="certified_trace" || self.predicates.is_empty() || self.predicates.len()>3 {
            return Err("query version/channel/arity".into());
        }
        let mut fields=BTreeSet::new();let mut degree=1;
        for p in &self.predicates {
            let r=range(p.field)?;
            if p.equals as usize>=r || !fields.insert(p.field) {return Err("query range or duplicate field".into());}
            degree+=r-1;
        }
        Ok(degree)
    }
}
pub(crate) fn check_handle(h:&Approved,keys:&Path)->Result<CutVK> {
    let (meta,id)=certificate::read_meta(keys)?;let vk=audit_cut::load_vk(keys)?;
    if h.version!=V || h.key_id!=id || h.audit_vk_hash!=digest(&fs::read(keys.join("audit.vk.bin"))?)
        || h.scope!=crate::evidence_scope::RECEIPTS || (h.columns.len()!=26 && !h.columns.is_empty())
        || h.rows!=meta.bounds.rows() || vk.rows!=h.rows || h.events==0 || h.events>meta.bounds.events {
        return Err("verifier-owned audit handle or approved key mismatch".into());
    }
    for c in &h.columns{crate::wire::point(c)?;}crate::wire::commitment(&h.comm_w)?;
    Ok(vk)
}
pub fn bootstrap(bundle:&Path,n:usize,keys:&Path,cert:&Path,out:&Path,generic:bool)->Result<serde_json::Value> {
    if out.exists(){return Err("approved handle already exists".into());}
    let start=Instant::now();let(h,base)=approved_base(bundle,n,keys,cert,generic)?;save(out,&h)?;
    Ok(serde_json::json!({"status":"pass","bootstrap_ms":start.elapsed().as_secs_f64()*1000.,"base_verification":base,"base_id":h.base_id,"approved_handle_bytes":fs::metadata(out)?.len(),"trusted_storage_required":true}))
}
pub(crate) fn approved_base(bundle:&Path,n:usize,keys:&Path,cert:&Path,generic:bool)->Result<(Approved,serde_json::Value)> {
    let start=Instant::now();let base=if generic{certificate::verify_core(bundle,n,keys,cert)?}else{certificate::verify(bundle,n,keys,cert)?};
    let state=certificate::load_certificate(cert)?;
    let index=if generic{Vec::new()}else{match audit_cut::load(cert)?{
      audit_cut::AuditProof::Exact{commitments,..}=>commitments.index.columns,
      audit_cut::AuditProof::Reuse{..}=>state.header.early_index.clone().ok_or("early index missing")?.columns,
    }};
    let vk=audit_cut::load_vk(keys)?;let (meta,id)=certificate::read_meta(keys)?;
    if vk.rows!=meta.bounds.rows() || vk.witness_len!=meta.witness_variables {return Err("cut key metadata".into());}
    let bytes=bincode::serialize(&(V,&id,fs::read(cert.join("state.bin"))?,fs::read(cert.join("aggregate.bin"))?,fs::read(bundle.join("seals.json"))?))?;
    let h=Approved{version:V.into(),base_id:digest(&bytes),key_id:id,
        audit_vk_hash:digest(&fs::read(keys.join("audit.vk.bin"))?),rows:vk.rows,events:n,
        scope:crate::evidence_scope::RECEIPTS.into(),columns:index,comm_w:state.header.comm_w};
    Ok((h,base))
}
fn absorb_bytes(tr:&mut TE,bytes:&[u8]) {
    tr.absorb(b"byte-length",&F::from(bytes.len() as u64));
    let limbs=bytes.chunks(16).map(|b|{let mut r=<F as PrimeField>::Repr::default();r.as_mut()[..b.len()].copy_from_slice(b);Option::<F>::from(F::from_repr(r)).unwrap()}).collect::<Vec<_>>();
    tr.absorb(b"lossless-bytes",&limbs.as_slice());
}
fn transcript(h:&Approved,q:&Query,count:u64,rounds:&[Vec<F>],points:&[F],values:&[F])->Result<TE> {
    let mut tr=TE::new(b"ProofRelay/v11/adaptive-count-query");
    absorb_bytes(&mut tr,&bincode::serialize(&(h,q,count,rounds,points,values))?);
    Ok(tr)
}
pub(crate) fn indicator(p:&Predicate,x:F)->Result<F> {
    // Denominators depend only on the public small alphabet, never on x.
    static INV:std::sync::OnceLock<Vec<Vec<F>>>=std::sync::OnceLock::new();
    let inverses=INV.get_or_init(||(0..=16).map(|r|(0..r).map(|a|{
        let mut d=F::ONE;for i in 0..r{if i!=a{d*=F::from(a as u64)-F::from(i as u64);}}
        Option::<F>::from(d.invert()).unwrap()
    }).collect()).collect());
    let r=range(p.field)?;if p.equals as usize>=r{return Err("indicator range".into());}
    let mut n=F::ONE;for i in 0..r{if i!=p.equals as usize{n*=x-F::from(i as u64);}}
    Ok(n*inverses[r][p.equals as usize])
}
pub(crate) fn interpolate(y:&[F],x:F)->F {
    for i in 0..y.len(){if x==F::from(i as u64){return y[i];}}
    let mut result=F::ZERO;
    for i in 0..y.len() {
        let xi=F::from(i as u64);let mut n=F::ONE;let mut d=F::ONE;
        for j in 0..y.len(){if j!=i{let xj=F::from(j as u64);n*=x-xj;d*=xi-xj;}}
        result+=y[i]*n*Option::<F>::from(d.invert()).unwrap();
    }
    result
}
pub(crate) fn prefix_eval(n:usize,t:&[F])->F {
    if t.is_empty(){return if n>0 {F::ONE}else{F::ZERO};}
    let half=1usize<<(t.len()-1);
    if n<=half {(F::ONE-t[0])*prefix_eval(n,&t[1..])}
    else {(F::ONE-t[0])+t[0]*prefix_eval(n-half,&t[1..])}
}
#[derive(Serialize,Deserialize)]
struct ColumnIndex { rows:usize,events:usize,base_id:String,columns:Vec<Vec<F>> }
pub fn index(bundle:&Path,handle:&Path,keys:&Path,out:&Path)->Result<serde_json::Value> {
    if out.exists(){return Err("query index directory exists".into());}
    let start=Instant::now();let h:Approved=load(handle)?;check_handle(&h,keys)?;
    let q=Query{version:V.into(),channel:"certified_trace".into(),start:0,end:None,predicates:[0,3,7].iter().map(|f|Predicate{field:*f,equals:0}).collect()};
    let cols=columns(bundle,&h,&q)?;let pk:QueryPK=nova::bin_load(keys.join("audit.pk.bin"))?;
    for (col,field)in cols.iter().zip([0usize,3,7]) {if !h.columns.is_empty() && audit_cut::query_commit(&pk,col)?.group().to_affine()!=h.columns[field]{return Err("index differs from certified trace".into());}}
    fs::create_dir_all(out)?;nova::bin_save(out.join("audit-columns.bin"),&ColumnIndex{rows:h.rows,events:h.events,base_id:h.base_id,columns:cols})?;
    Ok(serde_json::json!({"status":"pass","index_ms":start.elapsed().as_secs_f64()*1000.,"index_bytes":fs::metadata(out.join("audit-columns.bin"))?.len(),"full_execution_witness_read":false}))
}
fn columns(bundle:&Path,h:&Approved,q:&Query)->Result<Vec<Vec<F>>> {
    if bundle.join("audit-columns.bin").exists(){
        let index:ColumnIndex=nova::bin_load(bundle.join("audit-columns.bin"))?;
        if index.rows!=h.rows || index.events!=h.events || index.base_id!=h.base_id || index.columns.len()!=3 || index.columns.iter().any(|c|c.len()!=h.rows){return Err("query index metadata".into());}
        return Ok(q.predicates.iter().map(|p|index.columns[match p.field {0=>0,3=>1,7=>2,_=>unreachable!()}].clone()).collect());
    }

    let packets=(0..h.events).map(|i|load::<Packet>(bundle.join(format!("packets/event-{i}.json"))).and_then(|p|p.inputs())).collect::<Result<Vec<_>>>()?;
    let m=h.events.max(2).next_power_of_two();
    Ok(q.predicates.iter().map(|p|(0..h.rows).map(|i|if i<h.events {nova::nf(packets[i][p.field])}else if i<m {nova::nf(packets[0][p.field])}else{F::ZERO}).collect()).collect())
}
pub fn native_cached(cache:&Path,request:&Path)->Result<serde_json::Value> {
    let start=Instant::now();let rows:Vec<u8>=nova::bin_load(cache)?;let q:Query=load(request)?;
    q.degree()?;let(lo,hi)=q.window(rows.len())?;
    let count=rows[lo..hi].iter().filter(|row|q.predicates.iter().all(|p|match p.field {0=>*row&3,3=>(*row>>2)&15,7=>(*row>>6)&3,_=>unreachable!()}==p.equals)).count();
    Ok(serde_json::json!({"status":"pass","count":count,"native_cached_query_ms":start.elapsed().as_secs_f64()*1000.,"cached_bytes":fs::metadata(cache)?.len(),"requires_verifier_owned_verified_cache":true}))
}
pub fn native_count(bundle:&Path,n:usize,request:&Path)->Result<serde_json::Value> {
    let start=Instant::now();let q:Query=load(request)?;q.degree()?;let(lo,hi)=q.window(n)?;let mut count=0;
    for i in lo..hi {let p:Packet=load(bundle.join(format!("packets/event-{i}.json")))?;let x=p.inputs()?;
        if q.predicates.iter().all(|p|x[p.field]==ark_bn254::Fr::from(p.equals as u64)){count+=1;}}
    Ok(serde_json::json!({"status":"pass","count":count,"query_replay_ms":start.elapsed().as_secs_f64()*1000.,"authentication":"requires separately approved full trace"}))
}
pub fn prove(bundle:&Path,handle:&Path,keys:&Path,request:&Path,out:&Path,full_cache:Option<&Path>)->Result<serde_json::Value> {
    if out.exists(){return Err("query proof output exists".into());}
    let start=Instant::now();let h:Approved=load(handle)?;check_handle(&h,keys)?;
    let q:Query=load(request)?;let degree=q.degree()?;let (lo,hi)=q.window(h.events)?;let pk:Option<QueryPK>=if full_cache.is_none(){Some(nova::bin_load(keys.join("audit.pk.bin"))?)}else{None};
    if full_cache.is_none() && h.columns.len()!=26{return Err("bounded queries need verified column export".into());}
    let original=columns(bundle,&h,&q)?;
    for (col,p) in original.iter().zip(&q.predicates) {
        if full_cache.is_none() && audit_cut::query_commit(pk.as_ref().unwrap(),col)?.group().to_affine()!=h.columns[p.field] {return Err("query archive differs from certified column".into());}
    }
    let count=(lo..hi).filter(|i|q.predicates.iter().zip(&original).all(|(p,col)|col[*i]==F::from(p.equals as u64))).count()as u64;
    let mut work=original.clone();let mut mask=(0..h.rows).map(|i|if i>=lo && i<hi{F::ONE}else{F::ZERO}).collect::<Vec<_>>();
    let mut claim=F::from(count);let mut rounds=Vec::new();let mut points=Vec::new();
    while mask.len()>1 {
        let half=mask.len()/2;let mut ys=vec![F::ZERO;degree+1];
        for k in 0..=degree {let t=F::from(k as u64);
            for i in 0..half {let mut term=mask[i]+t*(mask[half+i]-mask[i]);
                for (p,col) in q.predicates.iter().zip(&work){term*=indicator(p,col[i]+t*(col[half+i]-col[i]))?;}
                ys[k]+=term;
            }
        }
        if ys[0]+ys[1]!=claim{return Err("query round witness mismatch".into());}
        rounds.push(ys);
        let t=transcript(&h,&q,count,&rounds,&points,&[])?.squeeze(b"query-round")?;
        claim=interpolate(rounds.last().unwrap(),t);
        for col in work.iter_mut().chain(std::iter::once(&mut mask)) {
            for i in 0..half {let delta=col[half+i]-col[i];col[i]+=t*delta;}col.truncate(half);
        }
        points.push(t);
    }
    let values=work.iter().map(|x|x[0]).collect::<Vec<_>>();let mut tr=transcript(&h,&q,count,&rounds,&points,&values)?;
    let beta=tr.squeeze(b"query-columns")?;let mut weights=F::ONE;let mut poly=vec![F::ZERO;h.rows];let mut eval=F::ZERO;let mut comm=G1::identity();
    for ((p,col),value) in q.predicates.iter().zip(&original).zip(&values) {
        for (a,b)in poly.iter_mut().zip(col){*a+=weights*(*b);}eval+=weights*value;if !h.columns.is_empty(){comm+=G1::from(h.columns[p.field])*weights;}weights*=beta;
    }
    let opening=if let Some(cache)=full_cache {
        let w:Vec<F>=nova::bin_load(cache)?;let full_pk:projection::EvalPK=nova::bin_load(keys.join("audit-full.pk.bin"))?;
        let ctx=bincode::serialize(&(&h,&q,count,&rounds,&points,&values,beta))?;
        QueryOpening::Full(crate::audit_full::prove(&full_pk,&ctx,&h.comm_w,&w,h.rows,&q.predicates.iter().map(|p|p.field).collect::<Vec<_>>(),&points,beta,eval)?)
    }else {let pk=pk.as_ref().unwrap();let ck=committed::CK{powers_of_g:pk.bases.clone(),powers_of_h:Vec::new()};QueryOpening::Cut(<projection::EE as EvaluationEngineTrait<E>>::prove(&ck,&pk.eval,&mut tr,&committed::Comm::from_group(comm),&poly,&points,&eval)?)};
    let proof=QueryProof{version:V.into(),base_id:h.base_id.clone(),query_hash:digest(&serde_json::to_vec(&q)?),count,rounds,values,opening};
    nova::bin_save(out,&proof)?;verify(&h,keys,&q,&proof)?;
    Ok(serde_json::json!({"status":"pass","count":count,"query_prove_ms":start.elapsed().as_secs_f64()*1000.,"query_proof_bytes":fs::metadata(out)?.len(),"trace_rows":h.rows,"full_execution_reproved":false,"global_proving_key_read":false,"full_witness_query_key_read":full_cache.is_some(),"global_control_witness_read":full_cache.is_some(),"opening_backend":if full_cache.is_some(){"general_full_witness"}else{"bounded_columns"},"private_local_witnesses_read":false}))
}
pub(crate) fn verify(h:&Approved,keys:&Path,q:&Query,p:&QueryProof)->Result<()> {
    let vk=check_handle(h,keys)?;let degree=q.degree()?;let(lo,hi)=q.window(h.events)?;let ell=h.rows.trailing_zeros()as usize;
    if p.version!=V || p.base_id!=h.base_id || p.query_hash!=digest(&serde_json::to_vec(q)?) || p.count>h.events as u64 || p.rounds.len()!=ell || p.values.len()!=q.predicates.len(){return Err("query statement/shape".into());}
    let mut claim=F::from(p.count);let mut points=Vec::new();
    for (i,row)in p.rounds.iter().enumerate(){
        if row.len()!=degree+1 || row[0]+row[1]!=claim {return Err("query sumcheck".into());}
        let t=transcript(h,q,p.count,&p.rounds[..=i],&points,&[])?.squeeze(b"query-round")?;
        claim=interpolate(row,t);points.push(t);
    }
    let mut expected=(prefix_eval(hi,&points)-prefix_eval(lo,&points));
    for (pred,value)in q.predicates.iter().zip(&p.values){expected*=indicator(pred,*value)?;}
    if expected!=claim{return Err("query terminal value".into());}
    let mut tr=transcript(h,q,p.count,&p.rounds,&points,&p.values)?;let beta=tr.squeeze(b"query-columns")?;
    let mut weight=F::ONE;let mut comm=G1::identity();let mut eval=F::ZERO;
    for (pred,value)in q.predicates.iter().zip(&p.values){if !h.columns.is_empty(){comm+=G1::from(h.columns[pred.field])*weight;}eval+=weight*value;weight*=beta;}
    match &p.opening {
        QueryOpening::Cut(opening)=>{if h.columns.len()!=26{return Err("unapproved column export".into());}<projection::EE as EvaluationEngineTrait<E>>::verify(&vk.query_eval,&mut tr,&committed::Comm::from_group(comm),&points,&eval,opening)?;},
        QueryOpening::Full(opening)=>{
            let(meta,_)=certificate::read_meta(keys)?;
            let ctx=bincode::serialize(&(h,q,p.count,&p.rounds,&points,&p.values,beta))?;
            crate::audit_full::verify(&vk.full_eval,&ctx,&h.comm_w,meta.witness_variables,h.rows,&q.predicates.iter().map(|p|p.field).collect::<Vec<_>>(),&points,beta,eval,opening)?;
        }
    }
    Ok(())
}
pub fn full_cache(bundle:&Path,n:usize,keys:&Path,out:&Path)->Result<serde_json::Value> {
    if out.exists(){return Err("public witness cache already exists".into());}
    let (meta,_)=certificate::read_meta(keys)?;let native=crate::batch::load_native(bundle,n,meta.bounds,false)?;
    let c=committed::compile(crate::batch::synthesize(&native,meta.bounds,true)?)?;
    nova::bin_save(out,&c.w)?;Ok(serde_json::json!({"status":"pass","public_control_witness_cells":c.w.len(),"private_local_witnesses_read":false}))
}
pub fn attacks(handle:&Path,keys:&Path,request:&Path,response:&Path)->Result<serde_json::Value>{
    let h:Approved=load(handle)?;let q:Query=load(request)?;let p:QueryProof=nova::bin_load(response)?;verify(&h,keys,&q,&p)?;
    let mut checks=Vec::new();
    for case in 0..9 {let mut bad=p.clone();
        match case {
            0=>bad.count=if p.count<h.events as u64{p.count+1}else{p.count-1},
            1=>bad.base_id="00".repeat(32),2=>bad.query_hash="00".repeat(32),
            3=>bad.rounds[0][0]+=F::ONE,4=>bad.values[0]+=F::ONE,
            5=>{bad.rounds.pop();},
            8=>match &mut bad.opening {
                QueryOpening::Cut(open)=>open.pi=G1Affine{x:halo2curves::bn256::Fq::from(1),y:halo2curves::bn256::Fq::from(1)},
                QueryOpening::Full(open)=>open.opening.pi=G1Affine{x:halo2curves::bn256::Fq::from(1),y:halo2curves::bn256::Fq::from(1)},
            },
            _=>match &mut bad.opening {
                QueryOpening::Cut(open)=>if case==6 {open.degree_c=(G1::from(open.degree_c)+G1::generator()).to_affine();}else{open.pi=(G1::from(open.pi)+G1::generator()).to_affine();},
                QueryOpening::Full(open)=>if case==6{open.eval_w+=F::ONE;}else{open.rounds[0][0]+=F::ONE;},
            }
        }
        if verify(&h,keys,&q,&bad).is_ok(){return Err("accepted query mutation".into());}checks.push(case);
    }
    let mut wrong=q.clone();wrong.predicates[0].field=11;
    if verify(&h,keys,&wrong,&p).is_ok(){return Err("accepted erased output query".into());}
    let mut wrong=q.clone();wrong.end=Some(h.events+1);
    if verify(&h,keys,&wrong,&p).is_ok(){return Err("accepted window outside epoch".into());}
    let mut wrong=q.clone();wrong.start=q.end.unwrap_or(h.events);
    if verify(&h,keys,&wrong,&p).is_ok(){return Err("accepted empty/reversed window".into());}
    Ok(serde_json::json!({"status":"pass","mutated_real_query_proofs_rejected":checks,"erased_coordinate_rejected":true,"out_of_epoch_window_rejected":true,"empty_window_rejected":true}))
}
pub fn verify_file(handle:&Path,keys:&Path,request:&Path,response:&Path)->Result<serde_json::Value> {
    let start=Instant::now();let h:Approved=load(handle)?;let q:Query=load(request)?;let bytes=crate::wire::read_bounded(response,1024*1024)?;
    let p:QueryProof=bincode::DefaultOptions::new().with_fixint_encoding().with_limit(1024*1024).reject_trailing_bytes().deserialize(&bytes)?;
    verify(&h,keys,&q,&p)?;
    Ok(serde_json::json!({"status":"pass","count":p.count,"query_verify_ms":start.elapsed().as_secs_f64()*1000.,"query_proof_bytes":bytes.len(),"archive_read":false,"source_table_read":false,"base_proof_reverified":false,"ordering_basis":"certificate_trace_not_cross_endpoint_wall_clock","requires_verifier_owned_approved_handle":true}))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]fn query_scope_and_degree_are_checked(){
        let mut q=Query{version:V.into(),channel:"certified_trace".into(),start:0,end:None,predicates:vec![Predicate{field:3,equals:1},Predicate{field:0,equals:0},Predicate{field:7,equals:0}]};
        assert_eq!(q.degree().unwrap(),20);q.predicates[0].field=11;assert!(q.degree().is_err());q.predicates[0].field=3;q.predicates[0].equals=16;assert!(q.degree().is_err());
    }
    #[test]fn interpolation_and_prefix_mask_include_actual_rows_only(){
        let ys=(0..6).map(|i|{let x=F::from(i);x*x*x+F::from(7)*x}).collect::<Vec<_>>();let x=F::from(99);assert_eq!(interpolate(&ys,x),x*x*x+F::from(7)*x);
        for n in 0..=8 {for i in 0..8 {let p=(0..3).map(|j|F::from(((i>>(2-j))&1)as u64)).collect::<Vec<_>>();assert_eq!(prefix_eval(n,&p),if i<n{F::ONE}else{F::ZERO});}}
    }
}
