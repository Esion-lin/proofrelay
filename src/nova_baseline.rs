//! Same source/goal and unchanged local proofs: compressed Nova control plus
//! explicit original statements and native randomized Groth16 verification.
//! Pairings are outside the recursive circuit; this is not full recursive
//! verification of local proofs, and its local-proof traffic remains linear.
use crate::{crypto::*, local::{Packet, WIDTH}, nova, relation, Result as AppResult};
use ark_bn254::{Bn254, Fr};
use ark_groth16::{Proof, VerifyingKey};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_ff::Zero;
use std::{fs, path::Path, time::Instant};
use sha2::{Digest, Sha256};

#[derive(CanonicalSerialize, CanonicalDeserialize)]
struct PublicRow { x: Vec<Fr>, proof: Proof<Bn254> }

fn enabled() -> AppResult<()> {
    if !cfg!(feature="nova-public-baseline") {
        return Err("build with nova-public-baseline; independent control keys required".into());
    }
    Ok(())
}

pub fn setup(root: &Path) -> AppResult<serde_json::Value> {
    enabled()?;
    let t=Instant::now();
    nova::setup(root)?;
    let record=serde_json::json!({"version":"ProofRelay/NovaPublic/v21", "key_sha256":hex::encode(Sha256::digest(fs::read(root.join("params/nova-vk.bin"))?)), "setup_ms":t.elapsed().as_secs_f64()*1000.});
    save(root.join("params/nova-baseline.json"),&record)?;
    Ok(record)
}

fn key(root: &Path) -> AppResult<()> {
    let record:serde_json::Value=load(root.join("params/nova-baseline.json"))?;
    if record["version"]!="ProofRelay/NovaPublic/v21" || record["key_sha256"]!=hex::encode(Sha256::digest(fs::read(root.join("params/nova-vk.bin"))?)) {
        return Err("approved Nova baseline key mismatch".into());
    }
    Ok(())
}

pub fn prove(root: &Path,n:usize) -> AppResult<serde_json::Value> {
    enabled()?; key(root)?;
    let start=Instant::now();
    nova::prove_pass(root,n,"prepare",relation::Challenges::default())?;
    let mut rows=Vec::new();
    for i in 0..n {
        let p:Packet=load(root.join(format!("packets/event-{i}.json")))?;
        rows.push(PublicRow{x:p.inputs()?,proof:decode(&p.proof)?});
    }
    let mut bytes=Vec::new(); rows.serialize_compressed(&mut bytes)?;
    fs::write(root.join(format!("nova-public-{n}.bin")),&bytes)?;
    let result=serde_json::json!({"status":"pass","events":n,"public_prove_ms":start.elapsed().as_secs_f64()*1000.,"private_witnesses_read":false,"pairings_in_circuit":false,"explicit_local_rows":n,"packet_bytes":bytes.len(),"control_proof_bytes":fs::metadata(root.join(format!("prepare-{n}.bin")))?.len()});
    save(root.join("nova-baseline-prove.json"),&result)?;
    Ok(result)
}

pub fn verify(root: &Path,n:usize) -> AppResult<serde_json::Value> {
    let started=Instant::now();
    enabled()?;key(root)?;
    if n==0 || n>4096{return Err("Nova baseline event bound".into());}
    let (out,control_ms)=nova::verify_pass(root,n,"prepare",relation::Challenges::default())?;
    nova::check_terminal(root,n,&out)?;
    let start=Instant::now();
    let bytes=crate::wire::read_bounded(root.join(format!("nova-public-{n}.bin")),n*1024+32)?;
    if bytes.len()!=8+n*(8+WIDTH*32+128){return Err("Nova baseline exact row framing".into());}
    let mut input=bytes.as_slice();
    let rows=Vec::<PublicRow>::deserialize_compressed(&mut input)?;
    if !input.is_empty() || rows.len()!=n || rows.iter().any(|r|r.x.len()!=WIDTH){return Err("Nova baseline row shape".into());}
    let mut digest=Fr::zero();
    for (i,row) in rows.iter().enumerate(){
        digest=hash(&[vec![Fr::from(0x4e424c3231u64),digest,Fr::from(i as u64)],row.x.clone()].concat());
    }
    if digest!=out[relation::DIGEST]{return Err("Nova control/local statement digest mismatch".into());}
    let key:VerifyingKey<Bn254>=load_bin(root.join("params/local.vk"))?;
    let values=rows.into_iter().map(|r|(r.proof,r.x)).collect::<Vec<_>>();
    if !crate::client::batch_verify(&key,&values)? {return Err("Nova baseline invalid local proof".into());}
    Ok(serde_json::json!({"status":"pass","events":n,"source_execution_certified":true,"private_computation_authorized":true,"same_source_and_goal":true,"pairings_in_circuit":false,"control_verify_ms":control_ms,"local_rows_digest_and_batch_ms":start.elapsed().as_secs_f64()*1000.,"total_verify_ms":started.elapsed().as_secs_f64()*1000.,"total_certificate_bytes":bytes.len() as u64+fs::metadata(root.join(format!("prepare-{n}.bin")))?.len()+fs::metadata(root.join("seals.json"))?.len(),"local_rows_transmitted":n}))
}
