//! Interactive commit-before-challenge composition; NOT a transferable NIZK.
use crate::{
    crypto::*,
    local::{Packet, WIDTH},
    nova, relation, Result,
};
use ark_bn254::{Bn254, Fr};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup, Group};
use ark_ff::{Field, One, Zero};
use ark_groth16::{prepare_verifying_key, Groth16, Proof, VerifyingKey};
use ark_serialize::CanonicalSerialize;
use rand::{rngs::OsRng, RngCore};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest, Sha256};
use snarkpack::{
    proof::AggregateProof,
    srs::{GenericSRS, VerifierSRS},
    Transcript,
};
use std::{fs, io::Write, path::Path, time::Instant};
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Header {
    version: String,
    n: usize,
    m: usize,
    digest: String,
    context_hash: String,
    local_vk_hash: String,
    ivc_vk_hash: String,
    aggregate_vk_hash: String,
    padding_hash: String,
    com_ab: String,
    com_c: String,
}
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Ticket {
    header: Header,
    nonce: String,
    r: String,
    alpha: String,
    gamma: String,
    prepared_state: Vec<String>,
}
fn hash_bytes(b: &[u8]) -> String {
    hex::encode(Sha256::digest(b))
}
fn hash_file(p: impl AsRef<Path>) -> Result<String> {
    Ok(hash_bytes(&fs::read(p)?))
}
fn context_hash(root: &Path, n: usize) -> Result<String> {
    let e: serde_json::Value = load(root.join(format!("expected-{n}.json")))?;
    Ok(hash_bytes(&serde_json::to_vec(&e)?))
}
fn create_json<T: Serialize>(p: impl AsRef<Path>, v: &T) -> Result<()> {
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(p)?;
    f.write_all(&serde_json::to_vec_pretty(v)?)?;
    f.sync_all()?;
    Ok(())
}
fn transcript(t: &Ticket) -> merlin::Transcript {
    let mut tr = merlin::Transcript::new(b"ProofRelay/v6/interactive/SnarkPack-v2-transcript");
    tr.append(b"header", &serde_json::to_vec(&t.header).unwrap());
    tr.append(b"verifier-nonce", &hex::decode(&t.nonce).unwrap());
    tr
}
fn derive_r(t: &Ticket) -> Result<Fr> {
    let mut tr = transcript(t);
    let ab: snarkpack::commitment::Output<<Bn254 as Pairing>::TargetField> =
        decode(&t.header.com_ab)?;
    let c: snarkpack::commitment::Output<<Bn254 as Pairing>::TargetField> =
        decode(&t.header.com_c)?;
    tr.append(b"AB-commitment", &ab);
    tr.append(b"C-commitment", &c);
    Ok(tr.challenge_scalar(b"r-random-fiatshamir"))
}
fn packets(root: &Path, n: usize) -> Result<Vec<Packet>> {
    (0..n)
        .map(|i| load(root.join(format!("packets/event-{i}.json"))))
        .collect()
}
fn padded_count(n: usize) -> usize {
    n.max(2).next_power_of_two()
}
fn padded_proofs(root: &Path, n: usize) -> Result<Vec<Proof<Bn254>>> {
    let mut p = packets(root, n)?
        .iter()
        .map(|p| decode(&p.proof))
        .collect::<Result<Vec<_>>>()?;
    let pad: Packet = load(root.join("genesis.json"))?;
    while p.len() < padded_count(n) {
        p.push(decode(&pad.proof)?);
    }
    Ok(p)
}
fn check_header(root: &Path, n: usize, h: &Header) -> Result<()> {
    if n == 0
        || h.version != "ProofRelay/v6/interactive"
        || h.n != n
        || h.m != padded_count(n)
        || h.context_hash != context_hash(root, n)?
        || h.local_vk_hash != hash_file(root.join("params/local.vk"))?
        || h.ivc_vk_hash != hash_file(root.join("params/nova-vk.bin"))?
        || h.aggregate_vk_hash != hash_file(root.join(format!("params/aggregate-{n}.vk")))?
        || h.padding_hash != hash_file(root.join("params/padding.json"))?
    {
        return Err("pinned header mismatch".into());
    }
    Ok(())
}
pub fn prepare(root: &Path, n: usize) -> Result<()> {
    if n == 0 {
        return Err("at least one event".into());
    }
    let out = nova::prove_pass(root, n, "prepare", relation::Challenges::default())?;
    let t = Instant::now();
    let srs = snarkpack::srs::setup_fake_srs::<Bn254, _>(&mut OsRng, padded_count(n));
    let (psrs, vsrs) = srs.specialize(padded_count(n));
    let proofs = padded_proofs(root, n)?;
    let (ab, c) = snarkpack::precommit_proofs(&psrs, &proofs)?;
    let mut b = vec![];
    srs.write(&mut b)?;
    fs::write(root.join(format!("params/aggregate-{n}.srs")), b)?;
    save_bin(root.join(format!("params/aggregate-{n}.vk")), &vsrs)?;
    let genesis: Packet = load(root.join("genesis.json"))?;
    create_json(root.join("params/padding.json"), &genesis.public)?;
    let h = Header {
        version: "ProofRelay/v6/interactive".into(),
        n,
        m: padded_count(n),
        digest: encode(&out[relation::DIGEST]),
        context_hash: context_hash(root, n)?,
        local_vk_hash: hash_file(root.join("params/local.vk"))?,
        ivc_vk_hash: hash_file(root.join("params/nova-vk.bin"))?,
        aggregate_vk_hash: hash_file(root.join(format!("params/aggregate-{n}.vk")))?,
        padding_hash: hash_file(root.join("params/padding.json"))?,
        com_ab: encode(&ab),
        com_c: encode(&c),
    };
    create_json(root.join(format!("prepare-header-{n}.json")), &h)?;
    save(
        root.join(format!("precommit-{n}.json")),
        &json!({"aggregate_setup_and_precommit_ms":t.elapsed().as_secs_f64()*1000.,"setup":"OS entropy single-party research SRS; no production ceremony"}),
    )
}
pub fn challenge(root: &Path, n: usize) -> Result<()> {
    // This directory is verifier-owned state. A received ticket is never trusted.
    let folder = root.join("verifier-only");
    fs::create_dir_all(&folder)?;
    let dest = folder.join(format!("challenge-{n}.json"));
    if dest.exists() {
        return Err("nonce already issued; no replacement".into());
    }
    let total = Instant::now();
    let h: Header = load(root.join(format!("prepare-header-{n}.json")))?;
    check_header(root, n, &h)?;
    let (out, ms) = nova::verify_pass(root, n, "prepare", relation::Challenges::default())?;
    nova::check_terminal(root, n, &out)?;
    if h.digest != encode(&out[relation::DIGEST]) {
        return Err("prepared sequence commitment".into());
    }
    let mut nonce = [0; 32];
    OsRng.fill_bytes(&mut nonce);
    let mut ticket = Ticket {
        header: h,
        nonce: hex::encode(nonce),
        r: String::new(),
        alpha: String::new(),
        gamma: String::new(),
        prepared_state: out[..=relation::DIGEST].iter().map(encode).collect(),
    };
    ticket.r = encode(&derive_r(&ticket)?);
    let (a, g) = derive_memory(&ticket);
    ticket.alpha = encode(&a);
    ticket.gamma = encode(&g);
    create_json(&dest, &ticket)?;
    create_json(root.join(format!("challenge-{n}.json")), &ticket)?;
    save(
        folder.join(format!("challenge-{n}-metrics.json")),
        &json!({"prepare_ivc_verify_and_key_load_ms":ms,"prepare_phase_total_ms":total.elapsed().as_secs_f64()*1000.,"nonce_bytes":32,"interaction_required":true,"state_relation_only":true}),
    )
}
fn check_ticket(root: &Path, n: usize, t: &Ticket) -> Result<()> {
    if hex::decode(&t.nonce).map_or(true, |v| v.len() != 32) {
        return Err("nonce encoding".into());
    }
    check_header(root, n, &t.header)?;
    if t.nonce.len() != 64
        || t.prepared_state.len() != relation::DIGEST + 1
        || encode(&derive_r(t)?) != t.r
        || encode(&derive_memory(t).0) != t.alpha
        || encode(&derive_memory(t).1) != t.gamma
        || t.prepared_state[relation::DIGEST] != t.header.digest
    {
        return Err("ticket binding".into());
    }
    Ok(())
}
pub fn finish(root: &Path, n: usize) -> Result<()> {
    let ticket: Ticket = load(root.join(format!("challenge-{n}.json")))?;
    check_ticket(root, n, &ticket)?;
    let out = nova::prove_pass(root, n, "binding", challenges(&ticket)?)?;
    if out[..=relation::DIGEST]
        .iter()
        .map(encode)
        .collect::<Vec<_>>()
        != ticket.prepared_state
    {
        return Err("prepared/binding sequence mismatch".into());
    }
    let srs = GenericSRS::<Bn254>::read(
        fs::read(root.join(format!("params/aggregate-{n}.srs")))?.as_slice(),
    )?;
    let (psrs, _) = srs.specialize(ticket.header.m);
    let proofs = padded_proofs(root, n)?;
    let (ab, c) = snarkpack::precommit_proofs(&psrs, &proofs)?;
    if encode(&ab) != ticket.header.com_ab || encode(&c) != ticket.header.com_c {
        return Err("proof vector changed after challenge".into());
    }
    let mut tr = transcript(&ticket);
    let t = Instant::now();
    let proof = snarkpack::aggregate_proofs(&psrs, &mut tr, &proofs)?;
    save_bin(root.join(format!("aggregate-{n}.bin")), &proof)?;
    save(
        root.join(format!("aggregation-{n}.json")),
        &json!({"events":n,"padded_events":ticket.header.m,"aggregate_ms":t.elapsed().as_secs_f64()*1000.,"proof_bytes":proof.serialized_size(ark_serialize::Compress::Yes)}),
    )
}
fn weighted_sums(root: &Path, t: &Ticket, out: &[Fr]) -> Result<Vec<Fr>> {
    let mut sums = out[relation::SUMS..relation::SUMS + WIDTH].to_vec();
    let pad: Vec<String> = load(root.join("params/padding.json"))?;
    if pad.len() != WIDTH {
        return Err("padding width".into());
    }
    let r: Fr = decode(&t.r)?;
    let k = (t.header.m - t.header.n) as u64;
    let tail = if r == Fr::one() {
        Fr::from(k)
    } else {
        (r.pow([k]) - Fr::one()) * (r - Fr::one()).inverse().unwrap()
    };
    let coeff = out[relation::POWER] * tail;
    for (j, s) in sums.iter_mut().enumerate() {
        *s += coeff * decode::<Fr>(&pad[j])?;
    }
    Ok(sums)
}
fn verify_inner(root: &Path, n: usize, t: &Ticket) -> Result<serde_json::Value> {
    check_ticket(root, n, t)?;
    let r: Fr = decode(&t.r)?;
    let (out, state_ms) = nova::verify_pass(root, n, "binding", challenges(t)?)?;
    nova::check_terminal(root, n, &out)?;
    if out[..=relation::DIGEST]
        .iter()
        .map(encode)
        .collect::<Vec<_>>()
        != t.prepared_state
        || out[relation::CHALLENGE] != r
    {
        return Err("prepared/binding statement mismatch".into());
    }
    let proof: AggregateProof<Bn254> = load_bin(root.join(format!("aggregate-{n}.bin")))?;
    if proof.tmipp.gipa.nproofs as usize != t.header.m
        || encode(&proof.com_ab) != t.header.com_ab
        || encode(&proof.com_c) != t.header.com_c
    {
        return Err("aggregate commitment mismatch".into());
    }
    let vk: VerifyingKey<Bn254> = load_bin(root.join("params/local.vk"))?;
    let vsrs: VerifierSRS<Bn254> = load_bin(root.join(format!("params/aggregate-{n}.vk")))?;
    let sums = weighted_sums(root, t, &out)?;
    let start = Instant::now();
    snarkpack::verify_with_certified_input_sums(
        &vsrs,
        &prepare_verifying_key(&vk),
        &sums,
        &proof,
        OsRng,
        &mut transcript(t),
    )?;
    Ok(
        json!({"status":"pass","events":n,"ivc_verify_and_key_load_ms":state_ms,"aggregate_verify_ms":start.elapsed().as_secs_f64()*1000.,"workflow_packets_read":false,"private_witnesses_read":false,"interactive_verifier_state_required":true,"all_local_proofs_verified":true}),
    )
}
pub fn verify(root: &Path, n: usize) -> Result<serde_json::Value> {
    let start = Instant::now();
    let t: Ticket = load(root.join(format!("verifier-only/challenge-{n}.json")))?;
    let mut result = verify_inner(root, n, &t)?;
    result["final_phase_total_ms"] = json!(start.elapsed().as_secs_f64() * 1000.);
    let prior: serde_json::Value =
        load(root.join(format!("verifier-only/challenge-{n}-metrics.json")))?;
    result["prepare_phase_total_ms"] = prior["prepare_phase_total_ms"].clone();
    result["both_phases_total_ms"] = json!(
        result["final_phase_total_ms"].as_f64().unwrap()
            + prior["prepare_phase_total_ms"].as_f64().unwrap()
    );
    result["certificate_bytes"] = json!(
        fs::metadata(root.join(format!("binding-{n}.bin")))?.len()
            + fs::metadata(root.join(format!("aggregate-{n}.bin")))?.len()
            + fs::metadata(root.join(format!("prepare-{n}.bin")))?.len()
            + fs::metadata(root.join(format!("prepare-header-{n}.json")))?.len()
            + fs::metadata(root.join(format!("challenge-{n}.json")))?.len()
            + fs::metadata(root.join("seals.json"))?.len()
    );
    Ok(result)
}
fn native_transcript(root: &Path, n: usize, inputs: &[Vec<Fr>]) -> Result<merlin::Transcript> {
    let e: serde_json::Value = load(root.join(format!("expected-{n}.json")))?;
    let mut tr = merlin::Transcript::new(b"ProofRelay/v6/native-replay/SnarkPack-v2-transcript");
    tr.append(b"context", &serde_json::to_vec(&e)?);
    tr.append(b"all-public-inputs", &inputs.to_vec());
    Ok(tr)
}
pub fn native_aggregate(root: &Path, n: usize) -> Result<()> {
    let srs = GenericSRS::<Bn254>::read(
        fs::read(root.join(format!("params/aggregate-{n}.srs")))?.as_slice(),
    )?;
    let (psrs, _) = srs.specialize(padded_count(n));
    let proofs = padded_proofs(root, n)?;
    let p = packets(root, n)?;
    let mut inputs = p.iter().map(|p| p.inputs()).collect::<Result<Vec<_>>>()?;
    let pad: Vec<String> = load(root.join("params/padding.json"))?;
    let pad = pad
        .iter()
        .map(|s| decode::<Fr>(s))
        .collect::<Result<Vec<_>>>()?;
    while inputs.len() < padded_count(n) {
        inputs.push(pad.clone());
    }
    let mut tr = native_transcript(root, n, &inputs)?;
    let proof = snarkpack::aggregate_proofs(&psrs, &mut tr, &proofs)?;
    save_bin(root.join(format!("aggregate-native-{n}.bin")), &proof)?;
    let noop = |_: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> { Ok(()) };
    crate::client::replay_with(root, n, true, None, Some(&noop))?;
    Ok(())
}
pub fn baseline(root: &Path, n: usize) -> Result<serde_json::Value> {
    let start = Instant::now();
    let proof: AggregateProof<Bn254> = load_bin(root.join(format!("aggregate-native-{n}.bin")))?;
    let vk: VerifyingKey<Bn254> = load_bin(root.join("params/local.vk"))?;
    let vsrs: VerifierSRS<Bn254> = load_bin(root.join(format!("params/aggregate-{n}.vk")))?;
    let pad: Vec<String> = load(root.join("params/padding.json"))?;
    let pad = pad
        .iter()
        .map(|s| decode::<Fr>(s))
        .collect::<Result<Vec<_>>>()?;
    let callback = |items: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> {
        let mut inputs = items.iter().map(|(_, x)| x.clone()).collect::<Vec<_>>();
        while inputs.len() < padded_count(n) {
            inputs.push(pad.clone());
        }
        snarkpack::verify_aggregate_proof(
            &vsrs,
            &prepare_verifying_key(&vk),
            &inputs,
            &proof,
            OsRng,
            &mut native_transcript(root, n, &inputs)?,
        )?;
        Ok(())
    };
    let mut data = crate::client::replay_with(
        root,
        n,
        true,
        Some(&root.join(format!("statements-{n}.bin"))),
        Some(&callback),
    )?;
    data["baseline_total_ms"] = json!(start.elapsed().as_secs_f64() * 1000.);
    data["format"] = json!(
        "SnarkPack with full-input Fiat-Shamir binding and statement-only compact native replay"
    );
    data["certificate_bytes"] = json!(
        fs::metadata(root.join(format!("aggregate-native-{n}.bin")))?.len()
            + fs::metadata(root.join(format!("statements-{n}.bin")))?.len()
            + fs::metadata(root.join("seals.json"))?.len()
    );
    data["individual_proofs_read"] = json!(false);
    data["ivc_prepare_or_ticket_required"] = json!(false);
    Ok(data)
}
pub fn attacks(root: &Path, n: usize) -> Result<serde_json::Value> {
    let t: Ticket = load(root.join(format!("verifier-only/challenge-{n}.json")))?;
    verify_inner(root, n, &t)?;
    let mut cases = vec![];
    for kind in 0..7 {
        let mut bad = t.clone();
        match kind {
            0 => bad.nonce = "00".repeat(32),
            1 => bad.r = encode(&Fr::from(19)),
            2 => bad.alpha = encode(&Fr::from(23)),
            3 => bad.gamma = encode(&Fr::from(29)),
            4 => bad.header.n += 1,
            5 => bad.header.digest = encode(&Fr::from(31)),
            _ => bad.prepared_state[9] = encode(&Fr::from(37)),
        }
        if verify_inner(root, n, &bad).is_ok() {
            return Err(format!("accepted mutated ticket {kind}").into());
        }
        cases.push(json!({"attack":format!("ticket-field-{kind}"),"rejected":true}));
    }
    let (out, _) = nova::verify_pass(root, n, "binding", challenges(&t)?)?;
    let sums = weighted_sums(root, &t, &out)?;
    let proof: AggregateProof<Bn254> = load_bin(root.join(format!("aggregate-{n}.bin")))?;
    let vk: VerifyingKey<Bn254> = load_bin(root.join("params/local.vk"))?;
    let pvk = prepare_verifying_key(&vk);
    let srs: VerifierSRS<Bn254> = load_bin(root.join(format!("params/aggregate-{n}.vk")))?;
    // The only altered input to the shared verifier core is the public-column
    // summation. Compare it with explicit inputs under the identical transcript.
    let mut explicit = packets(root, n)?
        .iter()
        .map(|p| p.inputs())
        .collect::<Result<Vec<_>>>()?;
    let pad: Vec<String> = load(root.join("params/padding.json"))?;
    let pad = pad.iter().map(|s| decode(s)).collect::<Result<Vec<Fr>>>()?;
    while explicit.len() < t.header.m {
        explicit.push(pad.clone());
    }
    let r: Fr = decode(&t.r)?;
    let mut calculated = vec![Fr::zero(); WIDTH];
    let mut weight = Fr::one();
    for row in &explicit {
        for (j, x) in row.iter().enumerate() {
            calculated[j] += weight * x;
        }
        weight *= r;
    }
    if calculated != sums {
        return Err("certified/explicit public inputs differ".into());
    }
    snarkpack::verify_aggregate_proof(&srs, &pvk, &explicit, &proof, OsRng, &mut transcript(&t))?;
    let q = ark_bn254::G1Projective::generator();
    for kind in 0..7 {
        let mut bad = proof.clone();
        let mut ws = sums.clone();
        match kind {
            0 => bad.tmipp.gipa.z_c[0].0 = (bad.tmipp.gipa.z_c[0].0 + q).into_affine(),
            1 => bad.tmipp.gipa.final_a = (bad.tmipp.gipa.final_a + q).into_affine(),
            2 => {
                bad.tmipp.gipa.final_b =
                    (bad.tmipp.gipa.final_b + ark_bn254::G2Projective::generator()).into_affine()
            }
            3 => bad.tmipp.gipa.final_c = (bad.tmipp.gipa.final_c + q).into_affine(),
            4 => bad.agg_c = (bad.agg_c + q).into_affine(),
            5 => ws[10] += Fr::one(),
            _ => bad.tmipp.gipa.nproofs /= 2,
        }
        if snarkpack::verify_with_certified_input_sums(
            &srs,
            &pvk,
            &ws,
            &bad,
            OsRng,
            &mut transcript(&t),
        )
        .is_ok()
        {
            return Err(format!("accepted aggregate mutation {kind}").into());
        }
        cases.push(json!({"attack":format!("aggregate-field-{kind}"),"rejected":true}));
    }
    // Executable negative control: a fixed, known batching coefficient allows
    // two invalid Groth16 proofs to cancel. This is NOT an attack on SnarkPack V2.
    let mut ps = padded_proofs(root, n)?;
    let all = packets(root, n)?;
    let mut xs = all.iter().map(|p| p.inputs()).collect::<Result<Vec<_>>>()?;
    let pad: Vec<String> = load(root.join("params/padding.json"))?;
    let pad = pad.iter().map(|s| decode(s)).collect::<Result<Vec<Fr>>>()?;
    while xs.len() < t.header.m {
        xs.push(pad.clone());
    }
    let r: Fr = decode(&t.r)?;
    ps[0].c = (ps[0].c + q).into_affine();
    ps[1].c = (ps[1].c.into_group() - q * r.inverse().ok_or("nonzero r")?).into_affine();
    if Groth16::<Bn254>::verify_proof(&pvk, &ps[0], &xs[0])?
        || Groth16::<Bn254>::verify_proof(&pvk, &ps[1], &xs[1])?
    {
        return Err("invalid cancellation control".into());
    }
    let mut aa = vec![];
    let mut bb = vec![];
    let mut ll = ark_bn254::G1Projective::zero();
    let mut cc = ll;
    let mut rr = Fr::one();
    let mut sum = Fr::zero();
    for (p, x) in ps.iter().zip(&xs) {
        aa.push((p.a * rr).into_affine());
        bb.push(p.b);
        let mut l = vk.gamma_abc_g1[0].into_group();
        for (g, v) in vk.gamma_abc_g1[1..].iter().zip(x) {
            l += *g * *v;
        }
        ll += l * rr;
        cc += p.c * rr;
        sum += rr;
        rr *= r;
    }
    aa.extend([
        (-ll).into_affine(),
        (-cc).into_affine(),
        (-(vk.alpha_g1 * sum)).into_affine(),
    ]);
    bb.extend([vk.gamma_g2, vk.delta_g2, vk.beta_g2]);
    if !Bn254::multi_pairing(aa, bb).0.is_one() {
        return Err("cancellation negative control did not cancel".into());
    }
    cases.push(json!({"attack":"known-weight native pairing batch cancellation","two_invalid_proofs_individually_rejected":true,"unsafe_fixed_weight_batch_accepts":true,"scope":"negative control; not an attack on SnarkPack V2"}));
    if all.len() < 2 {
        let result = json!({"status":"pass","cases":cases,"full_certificate_positive_control":true,"statement_splice_control":"requires two real events; skipped for one-event workflow","security_proof_replaced_by_tests":false});
        save(root.join(format!("attacks-{n}.json")), &result)?;
        return Ok(result);
    }
    // Change an unconstrained receipt payload column with compensating weights.
    // The aggregate input sum remains equal, whereas the fixed sequence digest changes.
    let mut fake = all.clone();
    let mut x0 = fake[0].inputs()?;
    let mut x1 = fake[1].inputs()?;
    x0[10] += Fr::one();
    x1[10] -= r.inverse().unwrap();
    fake[0].public = x0.iter().map(encode).collect();
    fake[1].public = x1.iter().map(encode).collect();
    let e: serde_json::Value = load(root.join("expected.json"))?;
    let mut states = vec![];
    for seq in [&all, &fake] {
        let c = challenges(&t)?;
        let (mut machine, _, _) = crate::conservation::initial(&e, c)?;
        machine.program = Some(load(root.join("params/program.json"))?);
        let mut z = relation::initial(&e, c)?;
        for p in seq {
            let (next, advice) = relation::advance(&z, p, &mut machine)?;
            let circuit = relation::RelayCircuit {
                advice,
                next: next.clone(),
            };
            let cs = ark_relations::r1cs::ConstraintSystem::new_ref();
            use ark_relations::r1cs::ConstraintSynthesizer;
            circuit.generate_constraints(cs.clone())?;
            if !cs.is_satisfied()? {
                return Err("splice control relation".into());
            }
            z = next;
        }
        states.push(z);
    }
    if states[0][relation::SUMS..relation::SUMS + WIDTH]
        != states[1][relation::SUMS..relation::SUMS + WIDTH]
        || states[0][relation::DIGEST] == states[1][relation::DIGEST]
    {
        return Err("splice control mismatch".into());
    }
    let invalid0: Proof<Bn254> = decode(&all[0].proof)?;
    if Groth16::<Bn254>::verify_proof(&pvk, &invalid0, &fake[0].inputs()?)? {
        return Err("splice should invalidate local proof".into());
    }
    cases.push(json!({"attack":"statement-splice with compensating public inputs","unsafe_weight_only_link_accepts":true,"changed_statements_pass_task_relation":true,"local_proof_for_changed_statement_rejected":true,"prepared_digest_binding_rejects":true}));
    let result = json!({"status":"pass","cases":cases,"full_certificate_positive_control":true,"security_proof_replaced_by_tests":false});
    save(root.join(format!("attacks-{n}.json")), &result)?;
    Ok(result)
}

fn derive_memory(t: &Ticket) -> (Fr, Fr) {
    let mut tr = merlin::Transcript::new(b"ProofRelay/v6/memory-check");
    tr.append(b"header", &serde_json::to_vec(&t.header).unwrap());
    tr.append(b"nonce", &hex::decode(&t.nonce).unwrap());
    (
        tr.challenge_scalar(b"memory-alpha"),
        tr.challenge_scalar(b"memory-gamma"),
    )
}
fn challenges(t: &Ticket) -> Result<relation::Challenges> {
    Ok(relation::Challenges {
        r: decode(&t.r)?,
        alpha: decode(&t.alpha)?,
        gamma: decode(&t.gamma)?,
    })
}
