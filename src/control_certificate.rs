//! Typed control-only certificate. It NEVER grants capture or execution.
//! Final authorization must additionally verify original local-proof validity.
//! Legacy ordinary proof bytes can be exported unchanged; no SnarkPack proof
//! or aggregation key participates in this control verification path.
use crate::{audit_cut::{self,ExactCommitments}, audit_query::Approved, batch,
    certificate, committed, crypto::*, nova, Result as AppResult};
use arecibo::traits::commitment::CommitmentEngineTrait;
use ark_serialize::CanonicalSerialize;
use bincode::Options;
use serde::{Serialize,Deserialize};
use sha2::{Digest,Sha256};
use std::{fs,path::Path,time::Instant};
const V:&str="ProofRelay/v21/source-control-only";
#[derive(Clone,Serialize,Deserialize)]
struct Control {
    version:String, events:usize, global_key_id:String, local_vk_hash:String,
    public_hash:String, claim_hash:String, comm_w:committed::Comm,
    execution:committed::Argument, origin:ExactCommitments,
}
// Not serialized as an approval record and not accepted by capture bootstrap.
pub(crate) struct CheckedControl {pub handle:Approved,pub metrics:serde_json::Value}
fn hash(b:&[u8])->String {hex::encode(Sha256::digest(b))}
fn write(path:&Path,p:&Control)->AppResult<()> {
    if path.exists(){return Err("control output exists".into());}
    nova::bin_save(path,p)
}
fn read(path:&Path)->AppResult<Control>{
    let bytes=crate::wire::read_bounded(path,4*1024*1024)?;
    Ok(bincode::DefaultOptions::new().with_fixint_encoding().with_limit(4*1024*1024)
       .reject_trailing_bytes().deserialize(&bytes)?)
}
pub fn export(legacy:&Path,out:&Path)->AppResult<serde_json::Value>{
    let s=certificate::load_certificate(legacy)?;
    let origin=match audit_cut::load(legacy)?{
        audit_cut::AuditProof::Exact{commitments,..}=>commitments,
        _=>return Err("export requires exact coefficient origin".into()),
    };
    let before=hash(&bincode::serialize(&s.execution)?);
    let p=Control{version:V.into(),events:s.header.events,global_key_id:s.header.global_key_id,
       local_vk_hash:s.header.local_vk_hash,public_hash:s.header.public_input_hash,
       claim_hash:s.header.approved_claim_hash,comm_w:s.header.comm_w,execution:s.execution,origin};
    write(out,&p)?;
    let after=hash(&bincode::serialize(&read(out)?.execution)?);
    if before!=after{return Err("ordinary proof bytes changed during export".into());}
    Ok(serde_json::json!({"status":"pass","ordinary_argument_sha256":before,"ordinary_argument_bytes_unchanged":true,
       "control_bytes":fs::metadata(out)?.len(),"capture_authorized":false,"private_computation_authorized":false,
       "legacy_aggregate_read":false,"local_proofs_reissued":false}))
}
pub fn prove(bundle:&Path,n:usize,keys:&Path,out:&Path)->AppResult<serde_json::Value>{
    let all=Instant::now();let(meta,key_id)=certificate::read_meta(keys)?;
    let native=batch::load_native(bundle,n,meta.bounds,false)?;
    let compiled=committed::compile(batch::synthesize(&native,meta.bounds,true)?)?;
    if encode(&nova::fq(compiled.shape.digest()))!=meta.shape_digest||compiled.variables!=meta.witness_variables||compiled.public.len()!=meta.public_inputs{return Err("control shape".into());}
    let synthesis_ms=all.elapsed().as_secs_f64()*1000.;
    let ck:committed::CK=nova::bin_load(keys.join("ck.bin"))?;
    let pk:committed::PK=nova::bin_load(keys.join("pk.bin"))?;
    let t=Instant::now();let(comm_w,execution)=committed::prove(&ck,&pk,&compiled)?;
    let ordinary_prove_ms=t.elapsed().as_secs_f64()*1000.;
    let t=Instant::now();let origin=audit_cut::exact_commit(&ck,&compiled.w,meta.bounds.rows())?;
    let origin_prove_ms=t.elapsed().as_secs_f64()*1000.;
    let p=Control{version:V.into(),events:n,global_key_id:key_id,
       local_vk_hash:hash(&fs::read(bundle.join("params/local.vk"))?),public_hash:hash(&bincode::serialize(&compiled.public)?),
       claim_hash:hash(&serde_json::to_vec(&native.expected)?),comm_w,execution,origin};
    write(out,&p)?;let checked=checked(bundle,n,keys,out)?;
    Ok(serde_json::json!({"status":"pass","events":n,"synthesis_ms":synthesis_ms,"ordinary_prove_ms":ordinary_prove_ms,
       "origin_prove_ms":origin_prove_ms,"public_control_prove_ms":all.elapsed().as_secs_f64()*1000.,
       "capture_authorized":false,"private_computation_authorized":false,"snarkpack_generated":false,
       "private_witnesses_read":false,"verification":checked.metrics}))
}
pub(crate) fn checked(context:&Path,n:usize,keys:&Path,path:&Path)->AppResult<CheckedControl>{
    let total=Instant::now();let p=read(path)?;let(meta,key_id)=certificate::read_meta(keys)?;
    if p.version!=V||n==0||n>meta.bounds.events||p.events!=n||p.global_key_id!=key_id||p.local_vk_hash!=hash(&fs::read(context.join("params/local.vk"))?){return Err("control context/count/key".into());}
    let expected:serde_json::Value=load(context.join(format!("expected-{n}.json")))?;
    let policy=load(context.join("policy.json"))?;let seals:Vec<crate::journal::Seal>=load(context.join("seals.json"))?;
    if expected["steps"].as_u64()!=Some(n as u64){return Err("control expected event count".into());}
    let public=batch::public_inputs(&expected,&policy,&seals,meta.bounds)?;
    if public.len()!=meta.public_inputs||p.public_hash!=hash(&bincode::serialize(&public)?)||p.claim_hash!=hash(&serde_json::to_vec(&expected)?){return Err("control approved public instance".into());}
    let vk:committed::VK=nova::bin_load(keys.join("vk.bin"))?;
    if !vk.evaluation_key().canonical_bases(){return Err("control global parameters".into());}
    committed::verify(&vk,&p.comm_w,&public,&p.execution)?;
    let cvk=audit_cut::load_vk(keys)?;
    if cvk.rows!=meta.bounds.rows()||cvk.witness_len!=meta.witness_variables{return Err("control origin parameters".into());}
    audit_cut::verify_structure(&cvk,&p.comm_w,&p.origin)?;
    let base_id=hash(&bincode::serialize(&(V,&key_id,fs::read(path)?,fs::read(context.join("seals.json"))?))?);
    // This private value is consumed only by the mandatory local-proof layer.
    // No producer JSON or control-only command can create a capture approval.
    let handle=Approved{version:"ProofRelay/v11/certified-window-query".into(),base_id,key_id,
       audit_vk_hash:hash(&fs::read(keys.join("audit.vk.bin"))?),rows:meta.bounds.rows(),events:n,
       scope:crate::evidence_scope::RECEIPTS.into(),columns:p.origin.index.columns,comm_w:p.comm_w};
    let metrics=serde_json::json!({"status":"pass","control_verify_ms":total.elapsed().as_secs_f64()*1000.,
       "certificate_bytes":fs::metadata(path)?.len()+fs::metadata(context.join("seals.json"))?.len(),
       "capture_authorized":false,"private_computation_authorized":false,"snarkpack_verified":false});
    Ok(CheckedControl{handle,metrics})
}
pub fn verify(context:&Path,n:usize,keys:&Path,path:&Path)->AppResult<serde_json::Value>{Ok(checked(context,n,keys,path)?.metrics)}
