//! Noninteractive public-witness conversion: one ordinary committed execution
//! argument, a shared-commitment projection, and full local-proof aggregation.
use crate::{
    batch::{self, Bounds},
    committed,
    crypto::*,
    local::{Packet, WIDTH},
    nova, projection, Result,
};
use arecibo::traits::commitment::CommitmentEngineTrait;
use ark_bn254::{Bn254, Fr};
use ark_ec::pairing::Pairing;
use ark_ff::{BigInteger, Field, PrimeField};
use ark_groth16::{prepare_verifying_key, Proof, VerifyingKey};
use ark_serialize::CanonicalSerialize;
use bincode::Options;
use halo2curves::bn256::Fr as F;
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use snarkpack::{
    proof::AggregateProof,
    srs::{GenericSRS, VerifierSRS},
    Transcript,
};
use std::{fs, path::Path, time::Instant};
const KEY_VERSION: &str = "ProofRelay/v11/canonical-unshifted-srs";
const VERSION: &str = "ProofRelay/v11/root-authenticated/normalized-receipts-v1";
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KeyMeta {
    pub version: String,
    pub bounds: Bounds,
    pub witness_variables: usize,
    pub public_inputs: usize,
    pub shape_digest: String,
    pub vk_sha256: String,
    pub audit_vk_sha256: String,
    pub constraints: usize,
    pub nonzero: usize,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Header {
    pub version: String,
    pub events: usize,
    pub padded_events: usize,
    pub global_key_id: String,
    pub local_vk_hash: String,
    pub aggregate_vk_hash: String,
    pub public_input_hash: String,
    pub approved_claim_hash: String,
    pub comm_w: committed::Comm,
    pub profile:String,
    pub early_index:Option<crate::audit_cut::IndexCommitments>,
    pub com_ab: String,
    pub com_c: String,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct StateCertificate {
    pub header: Header,
    pub execution: committed::Argument,
    pub projection: Option<projection::ProjectionProof>,
    pub sums: Vec<F>,
}
fn hash(x: &[u8]) -> String {
    hex::encode(Sha256::digest(x))
}
fn hash_file(p: impl AsRef<Path>) -> Result<String> {
    Ok(hash(&fs::read(p)?))
}
pub(crate) fn read_meta(keys: &Path) -> Result<(KeyMeta, String)> {
    let bytes = fs::read(keys.join("key-meta.json"))?;
    let meta: KeyMeta = serde_json::from_slice(&bytes)?;
    meta.bounds.validate()?;
    if meta.version != KEY_VERSION
        || meta.vk_sha256 != hash_file(keys.join("vk.bin"))?
        || meta.audit_vk_sha256 != hash_file(keys.join("audit.vk.bin"))?
        || !meta.witness_variables.is_power_of_two()
        || meta.witness_variables < 64 * meta.bounds.rows()
    {
        return Err("approved key metadata".into());
    }
    let id = hash(&[bytes, fs::read(keys.join("vk.bin"))?].concat());
    Ok((meta, id))
}
fn claim_hash(e: &serde_json::Value) -> Result<String> {
    Ok(hash(&serde_json::to_vec(e)?))
}
fn public_hash(x: &[F]) -> Result<String> {
    Ok(hash(&bincode::serialize(x)?))
}
fn context(header: &Header, execution: &committed::Argument) -> Result<Vec<u8>> {
    // Fix the complete execution knowledge argument before deriving the outer
    // random projection. The prefix includes proof bytes, not only their hash.
    Ok(bincode::serialize(&(
        b"ProofRelay/v11/execution-first/normalized-receipts".as_slice(),
        header,
        execution,
    ))?)
}
/// Preserve the standard SnarkPack transcript and its normal initial challenge.
fn aggregate_transcript(ctx: &[u8]) -> merlin::Transcript {
    let mut tr = merlin::Transcript::new(b"ProofRelay/v11/standard-SnarkPack");
    tr.append(b"complete-execution-prefix", &ctx.to_vec());
    tr
}
fn aggregate_weight(
    ctx: &[u8],
    ab: &snarkpack::commitment::Output<<Bn254 as Pairing>::TargetField>,
    c: &snarkpack::commitment::Output<<Bn254 as Pairing>::TargetField>,
) -> F {
    nova::nf(snarkpack::initial_challenge::<Bn254, _>(
        &mut aggregate_transcript(ctx),
        ab,
        c,
    ))
}
pub fn keygen(bundle: &Path, n: usize, keys: &Path, bounds: Bounds) -> Result<serde_json::Value> {
    keygen_inner(bundle,n,keys,bounds,true)
}
pub fn control_keygen(bundle: &Path,n:usize,keys:&Path,bounds:Bounds)->Result<serde_json::Value>{
    keygen_inner(bundle,n,keys,bounds,false)
}
fn keygen_inner(bundle:&Path,n:usize,keys:&Path,bounds:Bounds,aggregate_keys:bool)->Result<serde_json::Value>{
    if keys.exists() {
        return Err("key directory exists".into());
    }
    let start = Instant::now();
    let native = batch::load_native(bundle, n, bounds, false)?;
    let cs = batch::synthesize(&native, bounds, true)?;
    let compiled = committed::compile(cs)?;
    let synthesis_ms = start.elapsed().as_secs_f64() * 1000.;
    let begin = Instant::now();
    let (ck, pk, vk) = committed::setup(&compiled)?;
    let setup_ms = begin.elapsed().as_secs_f64() * 1000.;
    fs::create_dir_all(keys)?;
    nova::bin_save(keys.join("ck.bin"), &ck)?;
    nova::bin_save(keys.join("pk.bin"), &pk)?;
    nova::bin_save(keys.join("vk.bin"), &vk)?;
    crate::audit_cut::keygen(&ck,bounds.rows(),compiled.variables,keys)?;
    if aggregate_keys {
    let srs = snarkpack::srs::setup_fake_srs::<Bn254, _>(&mut OsRng, bounds.rows());
    let mut bytes = vec![];
    srs.write(&mut bytes)?;
    fs::write(keys.join("aggregate.srs"), bytes)?;
    let mut m = 2;
    while m <= bounds.rows() {
        let (_, vk) = srs.specialize(m);
        save_bin(keys.join(format!("aggregate-{m}.vk")), &vk)?;
        m *= 2;
    }
    }
    let meta = KeyMeta {
        version: KEY_VERSION.into(),
        bounds,
        witness_variables: compiled.variables,
        public_inputs: compiled.public.len(),
        shape_digest: encode(&nova::fq(compiled.shape.digest())),
        vk_sha256: hash_file(keys.join("vk.bin"))?,
        audit_vk_sha256: hash_file(keys.join("audit.vk.bin"))?,
        constraints: compiled.original_constraints,
        nonzero: compiled.nonzero,
    };
    save(keys.join("key-meta.json"), &meta)?;
    let result = serde_json::json!({"status":"pass","event_capacity":bounds.events,"program_capacity":bounds.program,"constraints":compiled.original_constraints,"witness_variables":compiled.original_variables,"padded_variables":compiled.variables,"nonzero":compiled.nonzero,"synthesis_ms":synthesis_ms,"setup_ms":setup_ms,"vk_bytes":fs::metadata(keys.join("vk.bin"))?.len(),"pk_bytes":fs::metadata(keys.join("pk.bin"))?.len(),"ck_bytes":fs::metadata(keys.join("ck.bin"))?.len(),"single_party_os_entropy_research_setup":true,"source_program_independent_shape_requires_cross_program_check":true});
    save(keys.join("setup.json"), &result)?;
    Ok(result)
}
/// Reindex a public circuit under an existing canonical SRS after strengthening
/// the evaluation argument; never treats a former verifier key as a new one.
pub fn reindex(bundle:&Path,n:usize,keys:&Path)->Result<serde_json::Value> {
    use arecibo::traits::snark::RelaxedR1CSSNARKTrait;
    let start=Instant::now();let mut meta:KeyMeta=load(keys.join("key-meta.json"))?;
    let native=batch::load_native(bundle,n,meta.bounds,false)?;
    let c=committed::compile(batch::synthesize(&native,meta.bounds,true)?)?;
    let ck:committed::CK=nova::bin_load(keys.join("ck.bin"))?;
    let(pk,vk)=committed::Argument::setup(&ck,&c.shape)?;
    nova::bin_save(keys.join("pk.bin"),&pk)?;nova::bin_save(keys.join("vk.bin"),&vk)?;
    crate::audit_cut::keygen(&ck,meta.bounds.rows(),c.variables,keys)?;
    meta.version=KEY_VERSION.into();meta.shape_digest=encode(&nova::fq(c.shape.digest()));
    meta.witness_variables=c.variables;meta.public_inputs=c.public.len();meta.constraints=c.original_constraints;meta.nonzero=c.nonzero;
    meta.vk_sha256=hash_file(keys.join("vk.bin"))?;meta.audit_vk_sha256=hash_file(keys.join("audit.vk.bin"))?;
    save(keys.join("key-meta.json"),&meta)?;
    let mut record:serde_json::Value=load(keys.join("setup.json"))?;
    record["vk_bytes"]=serde_json::json!(fs::metadata(keys.join("vk.bin"))?.len());
    record["audit_vk_bytes"]=serde_json::json!(fs::metadata(keys.join("audit.vk.bin"))?.len());
    record["constraints"]=serde_json::json!(c.original_constraints);
    record["nonzero"]=serde_json::json!(c.nonzero);
    record["padded_variables"]=serde_json::json!(c.variables);
    record["guarded_trace_offset"]=serde_json::json!(32*meta.bounds.rows());
    record["reindexed_existing_canonical_srs"]=serde_json::json!(true);
    record["strict_all_opened_polynomial_degree_bounds"]=serde_json::json!(true);
    save(keys.join("setup.json"),&record)?;
    Ok(serde_json::json!({"status":"pass","same_canonical_srs":true,"reindex_ms":start.elapsed().as_secs_f64()*1000.,"vk_bytes":fs::metadata(keys.join("vk.bin"))?.len(),"audit_vk_bytes":fs::metadata(keys.join("audit.vk.bin"))?.len()}))
}
pub fn prove(bundle:&Path,n:usize,keys:&Path,out:&Path)->Result<serde_json::Value>{prove_profile(bundle,n,keys,out,None,"cut")}
pub fn prove_with_anchor(bundle:&Path,n:usize,keys:&Path,out:&Path,anchor:Option<&Path>)->Result<serde_json::Value>{prove_profile(bundle,n,keys,out,anchor,"cut")}
pub fn prove_profile(bundle:&Path,n:usize,keys:&Path,out:&Path,anchor:Option<&Path>,profile:&str)->Result<serde_json::Value>{
 if out.exists(){return Err("certificate directory exists".into());}
 if !["cut","reuse","full"].contains(&profile){return Err("binding profile".into());}
 let total=Instant::now();let(meta,keyid)=read_meta(keys)?;
 let native=batch::load_native(bundle,n,meta.bounds,false)?;
 let compiled=committed::compile(batch::synthesize(&native,meta.bounds,true)?)?;
 if encode(&nova::fq(compiled.shape.digest()))!=meta.shape_digest||compiled.variables!=meta.witness_variables||compiled.public.len()!=meta.public_inputs{return Err("approved guarded relation shape".into());}
 let policy=load(bundle.join("policy.json"))?;let seals:Vec<crate::journal::Seal>=load(bundle.join("seals.json"))?;
 let pinned=batch::public_inputs(&native.expected,&policy,&seals,meta.bounds)?;
 if pinned!=compiled.public{return Err("public reconstruction".into());}
 let synthesis_ms=total.elapsed().as_secs_f64()*1000.;
 let ck:committed::CK=nova::bin_load(keys.join("ck.bin"))?;
 let pk:Option<committed::PK>=if anchor.is_none(){Some(nova::bin_load(keys.join("pk.bin"))?)}else{None};
 let start=Instant::now();
 let(comm,execution)=if let Some(path)=anchor{
  let a:OrdinaryAnchor=nova::bin_load(path)?;let vk:committed::VK=nova::bin_load(keys.join("vk.bin"))?;
  committed::verify(&vk,&a.comm,&pinned,&a.execution)?;
  if <committed::CE as CommitmentEngineTrait<arecibo::provider::Bn256EngineZM>>::commit(&ck,&compiled.w)!=a.comm{return Err("anchor differs from guarded public witness".into());}
  (a.comm,a.execution)
 }else{committed::prove(&ck,pk.as_ref().unwrap(),&compiled)?};
 let execution_ms=start.elapsed().as_secs_f64()*1000.;
 let m=n.max(2).next_power_of_two();let srs=GenericSRS::<Bn254>::read(fs::read(keys.join("aggregate.srs"))?.as_slice())?;let(psrs,_)=srs.specialize(m);
 let mut proofs=native.packets.iter().map(|p|decode::<Proof<Bn254>>(&p.proof)).collect::<Result<Vec<_>>>()?;
 while proofs.len()<m{proofs.push(proofs[0].clone());}
 let(ab,c)=snarkpack::precommit_proofs(&psrs,&proofs)?;
 let start=Instant::now();
 let early_index=if profile=="reuse"{Some(crate::audit_cut::precommit(&ck,&compiled.w,meta.bounds.rows())?)}else{None};
 let early_ms=start.elapsed().as_secs_f64()*1000.;
 let header=Header{version:VERSION.into(),events:n,padded_events:m,global_key_id:keyid,
  local_vk_hash:hash_file(bundle.join("params/local.vk"))?,aggregate_vk_hash:hash_file(keys.join(format!("aggregate-{m}.vk")))?,
  public_input_hash:public_hash(&pinned)?,approved_claim_hash:claim_hash(&native.expected)?,
  comm_w:comm,profile:profile.into(),early_index,com_ab:encode(&ab),com_c:encode(&c)};
 let ctx=context(&header,&execution)?;let r=aggregate_weight(&ctx,&ab,&c);
 let start=Instant::now();let sums=projection::column_sums(&compiled.w,meta.bounds.rows(),r)?;
 let mut projection=None;let mut audit=None;
 if profile=="cut"{
  let commitments=crate::audit_cut::exact_commit(&ck,&compiled.w,meta.bounds.rows())?;
  let beta=crate::audit_cut::beta(&ctx,&comm,meta.bounds.rows(),compiled.w.len(),r,&sums,&commitments)?;
  let opening=crate::audit_cut::opening(&ck,&compiled.w,meta.bounds.rows(),r,beta,&sums)?;
  audit=Some(crate::audit_cut::AuditProof::Exact{commitments,opening});
 }else{
  let full_pk:projection::EvalPK=nova::bin_load(keys.join("audit-full.pk.bin"))?;
  let eval=&full_pk;
  projection=Some(projection::prove(&ck,eval,&ctx,&comm,&compiled.w,meta.bounds.rows(),r,&sums)?);
  if profile=="reuse"{
   let beta=projection::batching_challenge(&ctx,&comm,meta.bounds.rows(),compiled.w.len(),r,&sums)?;
   audit=Some(crate::audit_cut::AuditProof::Reuse{opening:crate::audit_cut::opening(&ck,&compiled.w,meta.bounds.rows(),r,beta,&sums)?});
  }
 }
 let binding_ms=early_ms+start.elapsed().as_secs_f64()*1000.;
 let start=Instant::now();let aggregate=snarkpack::aggregate_proofs(&psrs,&mut aggregate_transcript(&ctx),&proofs)?;
 let aggregate_ms=start.elapsed().as_secs_f64()*1000.;
 fs::create_dir_all(out)?;let cert=StateCertificate{header,execution,projection,sums};
 nova::bin_save(out.join("state.bin"),&cert)?;save_bin(out.join("aggregate.bin"),&aggregate)?;
 if let Some(a)=audit{nova::bin_save(out.join("cut.bin"),&a)?;}
 let verification=verify(bundle,n,keys,out)?;
 let result=serde_json::json!({"status":"pass","profile":profile,"events":n,"padded_events":m,"synthesis_ms":synthesis_ms,
 "execution_prove_ms":if anchor.is_none(){Some(execution_ms)}else{None},"anchor_verify_and_recommit_ms":if anchor.is_some(){Some(execution_ms)}else{None},
 "ordinary_execution_argument_reused":anchor.is_some(),"binding_prove_ms":binding_ms,"aggregate_prove_ms":aggregate_ms,
 "total_prover_process_ms":total.elapsed().as_secs_f64()*1000.,"guarded_trace_offset":32*meta.bounds.rows(),
 "global_projection_generated":profile!="cut","private_local_witnesses_read":false,"verification":verification});
 save(out.join("proving.json"),&result)?;Ok(result)
}
pub(crate) fn load_certificate(out: &Path) -> Result<StateCertificate> {
    let bytes = crate::wire::read_bounded(out.join("state.bin"),4*1024*1024)?;
    if bytes.len() > 4 * 1024 * 1024 {
        return Err("certificate length".into());
    }
    Ok(bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(4 * 1024 * 1024)
        .reject_trailing_bytes()
        .deserialize(&bytes)?)
}
fn verify_inner(bundle:&Path,n:usize,keys:&Path,cert:&StateCertificate,aggregate:&AggregateProof<Bn254>,audit:Option<&crate::audit_cut::AuditProof>)->Result<serde_json::Value>{
 let total=Instant::now();let(meta,keyid)=read_meta(keys)?;let h=&cert.header;let m=n.max(2).next_power_of_two();
 if h.version!=VERSION||h.events!=n||h.padded_events!=m||h.global_key_id!=keyid||h.local_vk_hash!=hash_file(bundle.join("params/local.vk"))?||h.aggregate_vk_hash!=hash_file(keys.join(format!("aggregate-{m}.vk")))?||!["cut","reuse","full"].contains(&h.profile.as_str()){return Err("pinned header/profile".into());}
 if (h.profile=="reuse")!=h.early_index.is_some()||(h.profile=="cut")!=cert.projection.is_none(){return Err("proof profile shape".into());}
 if let Some(index)=&h.early_index{if index.columns.len()!=26||index.shifted_columns.len()!=26{return Err("early index shape".into());}for p in index.columns.iter().chain(&index.shifted_columns){crate::wire::point(p)?;}}
 let expected:serde_json::Value=load(bundle.join(format!("expected-{n}.json")))?;
 if expected["steps"].as_u64()!=Some(n as u64){return Err("event count".into());}
 let policy=load(bundle.join("policy.json"))?;let seals:Vec<crate::journal::Seal>=load(bundle.join("seals.json"))?;
 let public=batch::public_inputs(&expected,&policy,&seals,meta.bounds)?;
 if public.len()!=meta.public_inputs||public_hash(&public)?!=h.public_input_hash||claim_hash(&expected)?!=h.approved_claim_hash||aggregate.tmipp.gipa.nproofs as usize!=m||encode(&aggregate.com_ab)!=h.com_ab||encode(&aggregate.com_c)!=h.com_c{return Err("statement/commitment substitution".into());}
 let preprocessing_ms=total.elapsed().as_secs_f64()*1000.;let start=Instant::now();
 let vk:committed::VK=nova::bin_load(keys.join("vk.bin"))?;
 if !vk.evaluation_key().canonical_bases(){return Err("canonical global parameters".into());}
 committed::verify(&vk,&h.comm_w,&public,&cert.execution)?;let execution_ms=start.elapsed().as_secs_f64()*1000.;
 let ctx=context(h,&cert.execution)?;let r=aggregate_weight(&ctx,&aggregate.com_ab,&aggregate.com_c);
 let start=Instant::now();
 let cvk=crate::audit_cut::load_vk(keys)?;
 if let Some(p)=&cert.projection{projection::verify(&cvk.full_eval,&ctx,&h.comm_w,meta.bounds.rows(),meta.witness_variables,r,&cert.sums,p)?;}
 if cvk.rows!=meta.bounds.rows()||cvk.witness_len!=meta.witness_variables{return Err("approved slice dimensions".into());}
 match(h.profile.as_str(),audit){
  ("cut",Some(crate::audit_cut::AuditProof::Exact{commitments,opening}))|("full",Some(crate::audit_cut::AuditProof::Exact{commitments,opening}))=>{
   let beta=crate::audit_cut::beta(&ctx,&h.comm_w,cvk.rows,cvk.witness_len,r,&cert.sums,commitments)?;
   crate::audit_cut::verify_exact_at(&cvk,&h.comm_w,commitments,opening,r,beta,&cert.sums)?;
  },
  ("reuse",Some(crate::audit_cut::AuditProof::Reuse{opening}))=>{
   let beta=projection::batching_challenge(&ctx,&h.comm_w,cvk.rows,cvk.witness_len,r,&cert.sums)?;
   crate::audit_cut::verify_reuse(&cvk,h.early_index.as_ref().unwrap(),opening,r,beta,&cert.sums)?;
  },
  ("full",None)=>{},
  _=>return Err("missing/wrong binding certificate".into())
 }
 let binding_ms=start.elapsed().as_secs_f64()*1000.;
 let local:VerifyingKey<Bn254>=load_bin(bundle.join("params/local.vk"))?;if local.gamma_abc_g1.len()!=WIDTH+1{return Err("local interface".into());}
 let vsrs:VerifierSRS<Bn254>=load_bin(keys.join(format!("aggregate-{m}.vk")))?;
 let sums=cert.sums.iter().copied().map(nova::fq).collect::<Vec<_>>();
 let start=Instant::now();snarkpack::verify_with_certified_input_sums(&vsrs,&prepare_verifying_key(&local),&sums,aggregate,OsRng,&mut aggregate_transcript(&ctx))?;
 let aggregate_ms=start.elapsed().as_secs_f64()*1000.;
 Ok(serde_json::json!({"status":"pass","profile":h.profile,"events":n,"noninteractive":true,"private_computation_authorized":false,"execution_upgrade_required":true,"native_statement_guess_required":false,"public_archive_read":false,"source_table_read":false,"capture_scope":crate::evidence_scope::RECEIPTS,"full_statement_capture_certified":false,"raw_transcript_capture_certified":false,"private_local_witnesses_read":false,"preprocessing_and_seal_ms":preprocessing_ms,"execution_and_key_load_ms":execution_ms,"binding_ms":binding_ms,"aggregate_ms":aggregate_ms,"core_complete_verify_ms":total.elapsed().as_secs_f64()*1000.}))
}
pub fn verify_core(bundle:&Path,n:usize,keys:&Path,out:&Path)->Result<serde_json::Value>{verify(bundle,n,keys,out)}
pub fn verify(bundle:&Path,n:usize,keys:&Path,out:&Path)->Result<serde_json::Value>{
 let start=Instant::now();let cert=load_certificate(out)?;let aggregate=load_aggregate(out)?;
 let audit=if out.join("cut.bin").exists(){Some(crate::audit_cut::load(out)?)}else{None};
 let mut v=verify_inner(bundle,n,keys,&cert,&aggregate,audit.as_ref())?;
 v["total_verify_ms"]=serde_json::json!(start.elapsed().as_secs_f64()*1000.);
 v["certificate_bytes"]=serde_json::json!(fs::metadata(out.join("state.bin"))?.len()+fs::metadata(out.join("aggregate.bin"))?.len()+fs::metadata(bundle.join("seals.json"))?.len()+if out.join("cut.bin").exists(){fs::metadata(out.join("cut.bin"))?.len()}else{0});Ok(v)
}
pub fn attacks(bundle: &Path, n: usize, keys: &Path, out: &Path) -> Result<serde_json::Value> {
    let cert = load_certificate(out)?;
    let aggregate: AggregateProof<Bn254> = load_aggregate(out)?;
    verify(bundle,n,keys,out)?;
    let audit=if out.join("cut.bin").exists(){Some(crate::audit_cut::load(out)?)}else{None};
    let mut checks = vec![];
    for kind in 0..13 {
        let mut bad = cert.clone();let mut bad_audit=audit.clone();
        match kind {
         0=>bad.header.events+=1,1=>bad.header.public_input_hash="00".repeat(32),2=>bad.sums[10]+=nova::nf(Fr::from(1)),
         3=>if let Some(p)=bad.projection.as_mut(){p.rounds[0][1]+=nova::nf(Fr::from(1));}else if let Some(crate::audit_cut::AuditProof::Exact{opening,..})=&mut bad_audit{use group::Curve;*opening=(halo2curves::bn256::G1::from(*opening)+halo2curves::bn256::G1::generator()).to_affine();},
         4=>if let Some(p)=bad.projection.as_mut(){p.eval_w+=nova::nf(Fr::from(1));}else if let Some(crate::audit_cut::AuditProof::Exact{commitments,..})=&mut bad_audit{use group::Curve;commitments.index.columns[0]=(halo2curves::bn256::G1::from(commitments.index.columns[0])+halo2curves::bn256::G1::generator()).to_affine();},
         5=>bad.header.global_key_id="00".repeat(32),6=>bad.header.local_vk_hash="00".repeat(32),7=>bad.header.padded_events*=2,8=>bad.header.approved_claim_hash="00".repeat(32),
         9=>if let Some(p)=bad.projection.as_mut(){p.rounds.pop();}else if let Some(crate::audit_cut::AuditProof::Exact{commitments,..})=&mut bad_audit{commitments.index.columns.pop();},
         10=>bad.header.profile="unknown".into(),
         11=>{let point=halo2curves::bn256::G1Affine{x:halo2curves::bn256::Fq::from(1),y:halo2curves::bn256::Fq::from(1)};if let Some(p)=bad.projection.as_mut(){p.opening.pi=point;}else if let Some(crate::audit_cut::AuditProof::Exact{opening,..})=&mut bad_audit{*opening=point;}},
         _=>bad.header.comm_w=committed::Comm::from_group(halo2curves::bn256::G1{x:halo2curves::bn256::Fq::from(1),y:halo2curves::bn256::Fq::from(1),z:halo2curves::bn256::Fq::from(1)}),
        };
        if verify_inner(bundle, n, keys, &bad, &aggregate,bad_audit.as_ref()).is_ok() {
            return Err("accepted conversion mutation".into());
        }
        checks.push(serde_json::json!({"case":kind,"rejected":true}));
    }
    use ark_ec::{AffineRepr, CurveGroup, Group};
    let q = ark_bn254::G1Projective::generator();
    for kind in 0..7 {
        let mut bad = aggregate.clone();
        match kind {
            0 => bad.tmipp.gipa.z_c[0].0 = (bad.tmipp.gipa.z_c[0].0 + q).into_affine(),
            1 => bad.tmipp.gipa.final_a = (bad.tmipp.gipa.final_a + q).into_affine(),
            2 => {
                bad.tmipp.gipa.final_b =
                    (bad.tmipp.gipa.final_b + ark_bn254::G2Projective::generator()).into_affine()
            }
            3 => bad.tmipp.gipa.final_c = (bad.tmipp.gipa.final_c + q).into_affine(),
            4 => bad.agg_c = (bad.agg_c + q).into_affine(),
            5 => bad.tmipp.gipa.nproofs /= 2,
            _ => {
                let mut a = bad.com_ab.clone();
                a.0 *= <Bn254 as Pairing>::TargetField::from(2u64);
                bad.com_ab = a;
            }
        };
        if verify_inner(bundle, n, keys, &cert, &bad,audit.as_ref()).is_ok() {
            return Err("accepted aggregate mutation".into());
        }
        checks.push(serde_json::json!({"aggregate_case":kind,"rejected":true}));
    }
    Ok(
        serde_json::json!({"status":"pass","cases":checks,"full_certificate_positive_control":true,"proof_replaced_by_tests":false}),
    )
}

#[derive(Serialize,Deserialize)]
pub struct OrdinaryAnchor {pub comm:committed::Comm,pub execution:committed::Argument}
pub fn export_anchor(cert:&Path,out:&Path)->Result<serde_json::Value>{
    if out.exists(){return Err("anchor output exists".into());}
    let s=load_certificate(cert)?;nova::bin_save(out,&OrdinaryAnchor{comm:s.header.comm_w,execution:s.execution})?;
    Ok(serde_json::json!({"status":"exported_untrusted_public_argument","receiver_must_verify":true}))
}

/// Keep the approved global relation and canonical SRS; regenerate only the
/// exporter verification/proving keys. Never overwrite the shared global keys.
pub(crate) fn certified_projection(cert:&Path)->Result<(StateCertificate,Vec<u8>,F)>{
 let c=load_certificate(cert)?;let ctx=context(&c.header,&c.execution)?;let ab=decode(&c.header.com_ab)?;let cc=decode(&c.header.com_c)?;
 let r=aggregate_weight(&ctx,&ab,&cc);Ok((c,ctx,r))
}
pub fn attach_exact(bundle:&Path,n:usize,keys:&Path,out:&Path)->Result<serde_json::Value>{
 if out.join("cut.bin").exists(){return Err("index already attached".into());}
 verify(bundle,n,keys,out)?;let(meta,_)=read_meta(keys)?;
 let native=batch::load_native(bundle,n,meta.bounds,false)?;let c=committed::compile(batch::synthesize(&native,meta.bounds,true)?)?;
 let ck:committed::CK=nova::bin_load(keys.join("ck.bin"))?;let(state,ctx,r)=certified_projection(out)?;
 if state.header.profile!="full"||<committed::CE as CommitmentEngineTrait<arecibo::provider::Bn256EngineZM>>::commit(&ck,&c.w)!=state.header.comm_w{return Err("sealed core/public witness mismatch".into());}
 let before=[hash_file(out.join("state.bin"))?,hash_file(out.join("aggregate.bin"))?];let start=Instant::now();
 let commitments=crate::audit_cut::exact_commit(&ck,&c.w,meta.bounds.rows())?;
 let beta=crate::audit_cut::beta(&ctx,&state.header.comm_w,meta.bounds.rows(),c.w.len(),r,&state.sums,&commitments)?;
 let opening=crate::audit_cut::opening(&ck,&c.w,meta.bounds.rows(),r,beta,&state.sums)?;
 nova::bin_save(out.join("cut.bin"),&crate::audit_cut::AuditProof::Exact{commitments,opening})?;
 let elapsed=start.elapsed().as_secs_f64()*1000.;verify(bundle,n,keys,out)?;
 let after=[hash_file(out.join("state.bin"))?,hash_file(out.join("aggregate.bin"))?];
 if before!=after{return Err("late export changed sealed proof".into());}
 Ok(serde_json::json!({"status":"pass","sealed_state_and_aggregate_unchanged":true,"challenge_already_fixed":true,"new_execution_proof":false,"new_local_proof":false,"index_attach_ms":elapsed,"before_sha256":before,"after_sha256":after}))
}
pub fn late_index_control(bundle:&Path,n:usize,keys:&Path,out:&Path)->Result<serde_json::Value>{
 use group::Curve;use halo2curves::bn256::G1;
 verify(bundle,n,keys,out)?;let ck:committed::CK=nova::bin_load(keys.join("ck.bin"))?;let vk=crate::audit_cut::load_vk(keys)?;
 let(state,ctx,r)=certified_projection(out)?;let(mut p,mut pi)=match crate::audit_cut::load(out)?{crate::audit_cut::AuditProof::Exact{commitments,opening}=>(commitments,opening),_=>return Err("exact profile needed".into())};
 let beta=crate::audit_cut::beta(&ctx,&state.header.comm_w,vk.rows,vk.witness_len,r,&state.sums,&p)?;
 let a=F::from(13);let shift=ck.powers_of_g.len()-vk.rows;
 p.index.columns[0]=(G1::from(p.index.columns[0])+(G1::from(ck.powers_of_g[1])-G1::from(ck.powers_of_g[0])*r)*a).to_affine();
 p.index.shifted_columns[0]=(G1::from(p.index.shifted_columns[0])+(G1::from(ck.powers_of_g[shift+1])-G1::from(ck.powers_of_g[shift])*r)*a).to_affine();
 pi=(G1::from(pi)+G1::generator()*a).to_affine();
 crate::audit_cut::verify_reuse(&vk,&p.index,&pi,r,beta,&state.sums)?;
 if crate::audit_cut::verify_exact_at(&vk,&state.header.comm_w,&p,&pi,r,beta,&state.sums).is_ok(){return Err("late replacement defeated exact origin".into());}
 Ok(serde_json::json!({"status":"pass","actual_certificate_modified":true,"bounded_evaluation_only_ablation_accepts":true,"same_fixed_r_and_beta":true,"exact_origin_rejects_without_challenge_change":true}))
}
fn load_aggregate(out:&Path)->Result<AggregateProof<Bn254>>{
 use ark_serialize::CanonicalDeserialize;
 let bytes=crate::wire::read_bounded(out.join("aggregate.bin"),1024*1024)?;let mut rest=bytes.as_slice();
 let proof=AggregateProof::<Bn254>::deserialize_compressed(&mut rest)?;
 if !rest.is_empty(){return Err("trailing aggregate data".into());}Ok(proof)
}

pub fn target_wire_audit(out:&Path)->Result<serde_json::Value>{
 let proof=load_aggregate(out)?;proof.parsing_check()?;let n=5+10*proof.tmipp.gipa.comms_ab.len();let mut rejected=0;
 for v in [<Bn254 as Pairing>::TargetField::from(0u64),<Bn254 as Pairing>::TargetField::from(2u64)]{
  for i in 0..n{let mut b=proof.clone();let mut slots=vec![&mut b.com_ab.0,&mut b.com_ab.1,&mut b.com_c.0,&mut b.com_c.1,&mut b.ip_ab];
   for(l,r)in &mut b.tmipp.gipa.comms_ab{slots.extend([&mut l.0,&mut l.1,&mut r.0,&mut r.1]);}
   for(l,r)in &mut b.tmipp.gipa.comms_c{slots.extend([&mut l.0,&mut l.1,&mut r.0,&mut r.1]);}
   for(l,r)in &mut b.tmipp.gipa.z_ab{slots.extend([l,r]);}
   *slots[i]=v;drop(slots);if b.parsing_check().is_ok(){return Err("non-GT aggregate field accepted".into());}rejected+=1;
  }
 }Ok(serde_json::json!({"status":"pass","target_fields":n,"nonmember_or_zero_mutations_rejected":rejected,"real_aggregate_mutated":true}))
}
