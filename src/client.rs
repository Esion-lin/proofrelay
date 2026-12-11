use crate::{
    crypto::*,
    ledger::{self, Tree},
    local::{self, Packet},
    Result,
};
use ark_bn254::{Bn254, Fr};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup, Group};
use ark_ed_on_bn254::{EdwardsProjective as EP, Fr as SF};
use ark_ff::{BigInteger, One, PrimeField, UniformRand, Zero};
use ark_groth16::{prepare_verifying_key, Groth16, Proof, VerifyingKey};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use rand::rngs::OsRng;
use serde_json::json;
use std::{fs, path::Path, time::Instant};
pub fn registry(root: &Path) -> Result<()> {
    fs::create_dir_all(root)?;
    let mut keys = vec![];
    for i in 0..16 {
        let sk = SF::rand(&mut OsRng);
        save_bin(root.join(format!("agent-{i}.secret")), &sk)?;
        keys.push(encode(&(EP::generator() * sk).into_affine()))
    }
    save(root.join("registry.json"), &keys)
}
pub fn state(root: &Path, n: usize) -> Result<serde_json::Value> {
    let expected: serde_json::Value = load(root.join("expected.json"))?;
    let mut tree = Tree::initial(&expected)?;
    let mut z = ledger::initial_meta(&expected, &tree)?;
    let mut journal = crate::journal::initial_state(&expected)?;
    let mut selected = crate::selection::initial(&expected)?;
    for i in 0..n {
        let p: Packet = load(root.join(format!("packets/event-{i}.json")))?;
        journal = crate::journal::advance(&journal, &p)?;
        selected = crate::selection::advance(&selected, &p)?;
        ledger::check_native(&z, &p, &tree)?;
        let (n, _) = ledger::advance_fast(&z, &p, &mut tree)?;
        z = n
    }
    Ok(
        json!({"state":([z.clone(),journal].concat().iter().map(encode).collect::<Vec<_>>()),"tree":tree,"events":n,"local_certificates_verified":false,"pending":ledger::num(z[3]),"next_task":ledger::num(z[2])}),
    )
}
pub fn replay(
    root: &Path,
    n: usize,
    batch: bool,
    wire_file: Option<&Path>,
) -> Result<serde_json::Value> {
    replay_with(root, n, batch, wire_file, None)
}
/// PCM+Replay comparison: consume exactly the packets authenticated by the
/// external receipt verifier. Reconstruct source control from approved inputs,
/// compare ALL 26 received coordinates, then batch the actual received proofs.
/// No packet archive, private opening, or producer approval handle is read.
pub fn replay_received_packets(root: &Path, n: usize, packets: &Path, temporary: &Path) -> Result<serde_json::Value> {
    let started = Instant::now();
    let received: Vec<Packet> = load(packets)?;
    if n == 0 || received.len() != n || temporary.exists() {
        return Err("received packet count or temporary output".into());
    }
    let mut items = Vec::with_capacity(n);
    let mut wire = Vec::new();
    for p in &received {
        let x = p.inputs()?;
        let proof: Proof<Bn254> = decode(&p.proof)?;
        let small = |j: usize, limit: u64| -> Result<u64> {
            let v = x[j].into_bigint().as_ref()[0];
            if v > limit || Fr::from(v) != x[j] { return Err("compact packet integer range".into()); }
            Ok(v)
        };
        let op = small(0, 2)? as u8;
        let fork = op == 0 && x[7] == Fr::from(1);
        wire.push(if fork { op | 128 } else { op });
        wire.extend((small(1, u16::MAX as u64)? as u16).to_le_bytes());
        if fork {
            for j in [12, 13, 14, 15, 16, 17, 21, 22] { wire.push(small(j, 255)? as u8); }
        }
        for j in [10, 11, 23, 24, 25] { x[j].serialize_compressed(&mut wire)?; }
        items.push((proof, x));
    }
    let vk: VerifyingKey<Bn254> = load_bin(root.join("params/local.vk"))?;
    let callback = |reconstructed: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> {
        if reconstructed.len() != items.len() || reconstructed.iter().zip(&items).any(|(a,b)| a.1 != b.1) {
            return Err("received packet differs from approved source reconstruction".into());
        }
        if !batch_verify(&vk, &items)? { return Err("randomized batch rejected local certificate".into()); }
        Ok(())
    };
    use std::io::Write;
    fs::OpenOptions::new().create_new(true).write(true).open(temporary)?.write_all(&wire)?;
    let result = replay_with(root, n, true, Some(temporary), Some(&callback));
    fs::remove_file(temporary)?;
    let mut result = result?;
    result["total_verify_ms"] = json!(started.elapsed().as_secs_f64()*1000.);
    result["all_received_public_coordinates_compared"] = json!(true);
    result["source_execution_certified"] = json!(true);
    result["packet_archive_read"] = json!(false);
    result["received_packets"] = json!(n);
    Ok(result)
}
pub fn replay_with(
    root: &Path,
    n: usize,
    batch: bool,
    wire_file: Option<&Path>,
    callback: Option<&dyn Fn(&[(Proof<Bn254>, Vec<Fr>)]) -> Result<()>>,
) -> Result<serde_json::Value> {
    replay_with_capture(root,n,batch,wire_file,callback,None)
}
pub fn replay_with_capture(root:&Path,n:usize,batch:bool,wire_file:Option<&Path>,callback:Option<&dyn Fn(&[(Proof<Bn254>, Vec<Fr>)])->Result<()>>,capture:Option<&std::cell::RefCell<Vec<Packet>>>)->Result<serde_json::Value>{
    let total_started = Instant::now();
    let expected: serde_json::Value = load(root.join(format!("expected-{n}.json")))?;
    if expected["steps"].as_u64() != Some(n as u64) {
        return Err("count".into());
    }
    let vk: VerifyingKey<Bn254> = load_bin(root.join("params/local.vk"))?;
    let pvk = prepare_verifying_key(&vk);
    let mut wire = if let Some(f) = wire_file {
        fs::read(f)?
    } else {
        vec![]
    };
    if wire_file.is_none() {
        for i in 0..n {
            let p: Packet = load(root.join(format!("packets/event-{i}.json")))?;
            let x = p.inputs()?;
            let proof: Proof<Bn254> = decode(&p.proof)?;
            let op = x[0].into_bigint().as_ref()[0] as u8;
            let id = x[1].into_bigint().as_ref()[0] as u16;
            wire.push(if op == 0 && x[7] == Fr::from(1) {
                op | 128
            } else {
                op
            });
            wire.extend(id.to_le_bytes());
            if op == 0 && x[7] == Fr::from(1) {
                for j in [12, 13, 14, 15, 16, 17, 21, 22] {
                    wire.push(x[j].into_bigint().as_ref()[0] as u8)
                }
            }
            x[10].serialize_compressed(&mut wire)?;
            x[11].serialize_compressed(&mut wire)?;
            for v in &x[23..26] {
                v.serialize_compressed(&mut wire)?;
            }
            if callback.is_none() {
                proof.serialize_compressed(&mut wire)?;
            }
        }
        fs::write(
            root.join(format!(
                "{}-{n}.bin",
                if callback.is_some() {
                    "statements"
                } else {
                    "compact"
                }
            )),
            &wire,
        )?;
    }
    let mut reader = wire.as_slice();
    let mut events = vec![];
    for _ in 0..n {
        if reader.len() < 3 {
            return Err("wire EOF".into());
        }
        let op = reader[0];
        let id = u16::from_le_bytes([reader[1], reader[2]]);
        reader = &reader[3..];
        let mut children = [0u8; 8]; // Whether a descriptor is a fork is derived from the authenticated task table during verification.
                                     // Prefix flag is encoded by op's high bit, not inferred from untrusted omitted metadata.
        let fork = op & 128 != 0;
        let op = op & 127;
        if fork {
            if reader.len() < 8 {
                return Err("fork EOF".into());
            }
            children.copy_from_slice(&reader[..8]);
            reader = &reader[8..]
        }
        let cy = Fr::deserialize_compressed(&mut reader)?;
        let co = Fr::deserialize_compressed(&mut reader)?;
        let receipt = [
            Fr::deserialize_compressed(&mut reader)?,
            Fr::deserialize_compressed(&mut reader)?,
            Fr::deserialize_compressed(&mut reader)?,
        ];
        let proof = if callback.is_none() {
            Proof::<Bn254>::deserialize_compressed(&mut reader)?
        } else {
            Proof::<Bn254>::default()
        };
        events.push((op, id, fork, children, cy, co, receipt, proof))
    }
    if !reader.is_empty() {
        return Err("wire suffix".into());
    }
    let mut journal = crate::journal::initial_state(&expected)?;
    let (mut program_machine, _, _) =
        crate::conservation::initial(&expected, crate::relation::Challenges::default())?;
    program_machine.program = Some(load(root.join("params/program.json"))?);
    crate::batch::validate_claim_metadata(&expected, program_machine.program.as_ref().unwrap())?;
    let mut z = crate::relation::initial(&expected, crate::relation::Challenges::default())?;
    program_machine.cache_program_with_approval(
        z[crate::relation::PROGRAM_ROOT],
        Some(&root.join("approved-source.json")),
    )?;
    let mut selected = crate::selection::initial(&expected)?;
    let t = Instant::now();
    let mut batch_inputs = vec![];
    for (op, id, fork, children, cy, co, receipt, proof) in events {
        let task = program_machine
            .live
            .get(&(id as u64))
            .ok_or("missing compact obligation")?
            .record
            .iter()
            .map(|v| decode::<Fr>(v))
            .collect::<Result<Vec<_>>>()?;
        if fork != (op == 0 && ledger::num(task[3]) == 1) {
            return Err("compact fork flag".into());
        }
        let mut x = vec![Fr::zero(); local::WIDTH];
        let tofr = |x: ark_bn254::Fr| Fr::from_le_bytes_mod_order(&x.into_bigint().to_bytes_le());
        x[0] = Fr::from(op as u64);
        x[1] = Fr::from(id as u64);
        x[2] = tofr(task[1]);
        x[3] = tofr(task[2]);
        x[7] = tofr(task[3]);
        x[20] = tofr(task[10]);
        for (i, j) in [(4, 4), (5, 5), (6, 6), (18, 7), (19, 8)] {
            x[i] = tofr(z[j])
        }
        if ledger::num(task[3]) == 2 {
            x[8] = tofr(
                program_machine
                    .live
                    .get(&ledger::num(task[5]))
                    .ok_or("left child")?
                    .record
                    .iter()
                    .map(|v| decode::<Fr>(v))
                    .collect::<Result<Vec<_>>>()?[9],
            );
            x[9] = tofr(
                program_machine
                    .live
                    .get(&ledger::num(task[6]))
                    .ok_or("right child")?
                    .record
                    .iter()
                    .map(|v| decode::<Fr>(v))
                    .collect::<Result<Vec<_>>>()?[9],
            )
        } else {
            x[8] = task[8];
        }
        for (i, j) in [12, 13, 14, 15, 16, 17, 21, 22].iter().enumerate() {
            x[*j] = Fr::from(children[i] as u64)
        }
        x[10] = cy;
        x[11] = co;
        x[23..26].copy_from_slice(&receipt);
        if callback.is_none() && !batch && !Groth16::<Bn254>::verify_proof(&pvk, &proof, &x)? {
            return Err("compact local certificate".into());
        }
        batch_inputs.push((proof.clone(), x.clone()));
        let p = Packet {
            public: x.iter().map(encode).collect(),
            proof: encode(&proof),
        };
        let (next_meta, _, products) = program_machine.step(&z, &p)?;
        z[..10].copy_from_slice(&next_meta);
        z[crate::relation::READ_PRODUCT] = products[0];
        z[crate::relation::WRITE_PRODUCT] = products[1];
        journal = crate::journal::advance(&journal, &p)?;
        selected = crate::selection::advance(&selected, &p)?;
    }
    if let Some(check) = callback {
        check(&batch_inputs)?;
    } else if batch && !batch_verify(&vk, &batch_inputs)? {
        return Err("randomized batch rejected local certificate".into());
    }
    if !program_machine.live.is_empty()
        || !z[1].is_zero()
        || !z[3].is_zero()
        || encode(&tofr_public(z[9])) != expected["final"].as_str().ok_or("final")?
    {
        return Err("unfinished obligations or final output".into());
    }
    crate::selection::check_goal(&expected, &selected, true)?;
    let policy = load(root.join("policy.json"))?;
    let seals = load::<Vec<crate::journal::Seal>>(root.join("seals.json"))?;
    crate::journal::verify_seals(&policy, &expected, &journal, &seals)?;
    if let Some(capture)=capture { *capture.borrow_mut()=batch_inputs.iter().map(|(p,x)|Packet{public:x.iter().map(encode).collect(),proof:encode(p)}).collect(); }

    Ok(
        json!({"status":"pass","events":n,"compact_bytes":wire.len(),"core_verify_ms":t.elapsed().as_secs_f64()*1000.,"total_verify_ms":total_started.elapsed().as_secs_f64()*1000.,"same_predicate":true,"randomized_batch":batch,"private_values_read":false}),
    )
}
fn tofr_public(x: ark_bn254::Fr) -> Fr {
    Fr::from_le_bytes_mod_order(&x.into_bigint().to_bytes_le())
}

pub(crate) fn batch_verify(vk: &VerifyingKey<Bn254>, statements: &[(Proof<Bn254>, Vec<Fr>)]) -> Result<bool> {
    let mut a = vec![];
    let mut b = vec![];
    let mut lsum = ark_bn254::G1Projective::zero();
    let mut input_sums = vec![Fr::zero(); vk.gamma_abc_g1.len()-1];
    let mut csum = ark_bn254::G1Projective::zero();
    let mut weights = Fr::zero();
    for (proof, x) in statements {
        if x.len() + 1 != vk.gamma_abc_g1.len() {
            return Err("public width".into());
        }
        let w = Fr::rand(&mut OsRng);
        for (s,v) in input_sums.iter_mut().zip(x) { *s += *v*w; }
        csum += proof.c * w;
        weights += w;
        a.push((proof.a * w).into_affine());
        b.push(proof.b);
    }
    lsum += vk.gamma_abc_g1[0]*weights;
    for (c,s) in vk.gamma_abc_g1[1..].iter().zip(input_sums) { lsum += *c*s; }
    a.extend([
        (-lsum).into_affine(),
        (-csum).into_affine(),
        (-(vk.alpha_g1 * weights)).into_affine(),
    ]);
    b.extend([vk.gamma_g2, vk.delta_g2, vk.beta_g2]);
    Ok(Bn254::multi_pairing(a, b).0.is_one())
}
