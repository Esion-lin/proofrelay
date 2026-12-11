//! Strong native replay baseline: the same approved aggregation SRS and source
//! claim, standard V2 Fiat--Shamir binding of every reconstructed public input.
//! The verifier reads statement-only wire, never the individual proof archive.
use crate::{crypto::*, local::Packet, Result};
use ark_bn254::{Bn254, Fr};
use ark_groth16::{prepare_verifying_key, Proof, VerifyingKey};
use rand::rngs::OsRng;
use snarkpack::{
    proof::AggregateProof,
    srs::{GenericSRS, VerifierSRS},
    Transcript,
};
use std::{fs, path::Path, time::Instant};
fn transcript(root: &Path, n: usize, inputs: &[Vec<Fr>]) -> Result<merlin::Transcript> {
    let claim: serde_json::Value = load(root.join(format!("expected-{n}.json")))?;
    let mut tr = merlin::Transcript::new(b"ProofRelay/v7/standard-SnarkPack-native-replay");
    tr.append(b"approved-claim", &serde_json::to_vec(&claim)?);
    tr.append(b"all-public-inputs", &inputs.to_vec());
    Ok(tr)
}
pub fn prove(root: &Path, n: usize, keys: &Path, out: &Path) -> Result<serde_json::Value> {
    if out.exists() {
        return Err("native certificate directory exists".into());
    }
    let started = Instant::now();
    let m = n.max(2).next_power_of_two();
    let packets = (0..n)
        .map(|i| load(root.join(format!("packets/event-{i}.json"))))
        .collect::<Result<Vec<Packet>>>()?;
    let mut proofs = packets
        .iter()
        .map(|p| decode(&p.proof))
        .collect::<Result<Vec<Proof<Bn254>>>>()?;
    let mut inputs = packets
        .iter()
        .map(Packet::inputs)
        .collect::<Result<Vec<_>>>()?;
    while proofs.len() < m {
        proofs.push(proofs[0].clone());
        inputs.push(inputs[0].clone());
    }
    let srs = GenericSRS::<Bn254>::read(fs::read(keys.join("aggregate.srs"))?.as_slice())?;
    let (psrs, _) = srs.specialize(m);
    let argument = snarkpack::aggregate_proofs(&psrs, &mut transcript(root, n, &inputs)?, &proofs)?;
    fs::create_dir_all(out)?;
    save_bin(out.join("aggregate.bin"), &argument)?;
    // Generation uses the public archive once; verification uses only the wire.
    let no_op = |_: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> { Ok(()) };
    crate::client::replay_with(root, n, true, None, Some(&no_op))?;
    fs::copy(
        root.join(format!("statements-{n}.bin")),
        out.join("statements.bin"),
    )?;
    let verification = verify(root, n, keys, out)?;
    Ok(
        serde_json::json!({"status":"pass","events":n,"preparation_ms":started.elapsed().as_secs_f64()*1000.,"same_approved_srs":true,"standard_full_input_fiat_shamir":true,"verification":verification}),
    )
}
pub fn verify(root: &Path,n:usize,keys:&Path,out:&Path)->Result<serde_json::Value>{verify_internal(root,n,keys,out,None)}
pub fn verified_query_cache(root:&Path,n:usize,keys:&Path,out:&Path,cache:&Path)->Result<serde_json::Value>{
    if cache.exists(){return Err("trusted native cache exists".into());}
    let data=std::cell::RefCell::new(Vec::new());let result=verify_internal(root,n,keys,out,Some(&data))?;
    crate::nova::bin_save(cache,&data.into_inner())?;Ok(result)
}
fn verify_internal(root: &Path, n: usize, keys: &Path, out: &Path,capture:Option<&std::cell::RefCell<Vec<u8>>>) -> Result<serde_json::Value> {
    let started = Instant::now();
    let m = n.max(2).next_power_of_two();
    let argument: AggregateProof<Bn254> = load_bin(out.join("aggregate.bin"))?;
    if argument.tmipp.gipa.nproofs as usize != m {
        return Err("native aggregate count".into());
    }
    let vk: VerifyingKey<Bn254> = load_bin(root.join("params/local.vk"))?;
    let srs: VerifierSRS<Bn254> = load_bin(keys.join(format!("aggregate-{m}.vk")))?;
    let callback = |items: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> {
        let mut inputs = items.iter().map(|(_, x)| x.clone()).collect::<Vec<_>>();
        while inputs.len() < m {
            inputs.push(inputs[0].clone());
        }
        snarkpack::verify_aggregate_proof(
            &srs,
            &prepare_verifying_key(&vk),
            &inputs,
            &argument,
            OsRng,
            &mut transcript(root, n, &inputs)?,
        )?;
        if let Some(capture)=capture {
            use ark_ff::PrimeField;
            let mut saved=capture.borrow_mut();
            for (_,x) in items {
                let mut row=[0u8;3];
                for (slot,field)in [0usize,3,7].into_iter().enumerate(){
                    let k=x[field].into_bigint().as_ref()[0];
                    if k>255 || Fr::from(k)!=x[field]{return Err("native query projection range".into());}row[slot]=k as u8;
                }
                saved.push(row[0] | (row[1]<<2) | (row[2]<<6));
            }
        }
        Ok(())
    };
    let mut result = crate::client::replay_with(
        root,
        n,
        true,
        Some(&out.join("statements.bin")),
        Some(&callback),
    )?;
    result["total_verify_ms"] = serde_json::json!(started.elapsed().as_secs_f64() * 1000.);
    result["certificate_bytes"] = serde_json::json!(
        fs::metadata(out.join("aggregate.bin"))?.len()
            + fs::metadata(out.join("statements.bin"))?.len()
            + fs::metadata(root.join("seals.json"))?.len()
    );
    result["individual_proofs_read"] = false.into();
    result["global_state_key_required"] = false.into();
    Ok(result)
}
