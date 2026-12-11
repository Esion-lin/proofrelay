use crate::{
    crypto::*,
    ledger::{self, Tree},
    local::{self, Local, Packet, Policy, PrivateEvent},
    relation::{self, Advice, RelayCircuit},
    Result,
};
use ark_bn254::{Bn254, Fq, Fr};
use ark_ff::{One, Zero};
use ark_groth16::VerifyingKey;
use ark_r1cs_std::{alloc::AllocVar, fields::fp::FpVar};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
fn ledger_ok(
    old: &[String],
    next: &[String],
    p: &Packet,
    a: &ledger::LedgerAdvice,
) -> Result<bool> {
    let cs = ConstraintSystem::new_ref();
    let alloc = |s: &String| FpVar::new_input(cs.clone(), || Ok(decode::<Fq>(s).unwrap()));
    let z = old[..10]
        .iter()
        .map(alloc)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let out = next[..10]
        .iter()
        .map(alloc)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let inputs = p
        .inputs()?
        .into_iter()
        .map(|f| FpVar::new_witness(cs.clone(), || Ok(relation::embed(f))))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    match ledger::constrain(cs.clone(), &z, &out, &inputs, a) {
        Ok(()) => Ok(cs.is_satisfied()?),
        Err(_) => Ok(false),
    }
}
fn local_ok(policy: &Policy, e: &PrivateEvent) -> Result<bool> {
    let cs = ConstraintSystem::new_ref();
    match (Local {
        policy: policy.clone(),
        event: e.clone(),
    })
    .generate_constraints(cs.clone())
    {
        Ok(()) => Ok(cs.is_satisfied()?),
        Err(_) => Ok(false),
    }
}
fn shape(c: RelayCircuit) -> Result<(usize, String)> {
    let cs = ConstraintSystem::new_ref();
    c.generate_constraints(cs.clone())?;
    if !cs.is_satisfied()? {
        return Err("valid full relation".into());
    }
    cs.finalize();
    let m = cs.to_matrices().ok_or("matrices")?;
    let mut h = Sha256::new();
    for matrix in [&m.a, &m.b, &m.c] {
        for (i, row) in matrix.iter().enumerate() {
            h.update((i as u64).to_le_bytes());
            h.update((row.len() as u64).to_le_bytes());
            for (co, j) in row {
                h.update((*j as u64).to_le_bytes());
                h.update(hex::decode(encode(co))?)
            }
        }
    }
    Ok((m.num_constraints, hex::encode(h.finalize())))
}
pub fn run(case: &Path, setup: &Path) -> Result<()> {
    let root = case.join("coordinator");
    let dest = case.join("controls");
    fs::create_dir_all(&dest)?;
    let events: Vec<serde_json::Value> = load(case.join("events.json"))?;
    let policy: Policy = load(setup.join("policy.json"))?;
    let vk: VerifyingKey<Bn254> = load_bin(setup.join("params/local.vk"))?;
    let expected: serde_json::Value = load(root.join("expected.json"))?;
    let mut tree = Tree::initial(&expected)?;
    let mut meta = ledger::initial_meta(&expected, &tree)?;
    let mut results = vec![];
    let mut shapes = std::collections::BTreeMap::new();
    for (i, ev) in events.iter().enumerate() {
        let advice: Advice = load(root.join(format!("advice-{i}.json")))?;
        let next = if i + 1 < events.len() {
            let a: Advice = load(root.join(format!("advice-{}.json", i + 1)))?;
            a.old
        } else {
            load::<serde_json::Value>(root.join("running-state.json"))?["state"]
                .as_array()
                .ok_or("final state")?
                .iter()
                .map(|v| v.as_str().unwrap().to_string())
                .collect()
        };
        if !ledger_ok(&advice.old, &next, &advice.packet, &advice.ledger)? {
            return Err("valid ledger".into());
        }
        let mut corrupted = advice.ledger.clone();
        let sibling: Fq = decode(&corrupted.reads[0].siblings[0])?;
        corrupted.reads[0].siblings[0] = encode(&(sibling + Fq::one()));
        if ledger_ok(&advice.old, &next, &advice.packet, &corrupted)? {
            return Err("tampered membership accepted".into());
        }
        let kind = ev["kind"].as_u64().unwrap();
        let op = ev["op"].as_u64().unwrap();
        let key = format!("op{op}-kind{kind}");
        if !shapes.contains_key(&key) {
            let c = RelayCircuit {
                vk: vk.clone(),
                advice: advice.clone(),
                next: next.iter().map(|s| decode(s).unwrap()).collect(),
            };
            shapes.insert(key, shape(c)?);
        }
        let mut wrong_order = advice.packet.clone();
        let mut p = wrong_order.inputs()?;
        p[6] += Fr::one();
        wrong_order.public = p.iter().map(encode).collect();
        if ledger_ok(&advice.old, &next, &wrong_order, &advice.ledger)? {
            return Err("order rebinding accepted".into());
        }
        if i == 0 {
            let mut dropped = advice.ledger.clone();
            dropped.updates[2].after = vec![encode(&Fq::zero()); ledger::FIELDS];
            if ledger_ok(&advice.old, &next, &advice.packet, &dropped)? {
                return Err("missing child accepted".into());
            }
            let mut premature = next.clone();
            premature[3] = encode(&Fq::zero());
            if ledger_ok(&advice.old, &premature, &advice.packet, &advice.ledger)? {
                return Err("premature completion accepted".into());
            }
            results.push(json!({"case":"omitted-child-and-premature-completion","rejected":true,"layer":"ledger R1CS"}));
        }
        let efile = case
            .parent()
            .unwrap()
            .join(ev["private_event"].as_str().unwrap());
        let original: PrivateEvent = load(&efile)?;
        if !local_ok(&policy, &original)? {
            return Err("honest local".into());
        }
        if op == 0 && kind == 0 && !results.iter().any(|r| r["case"] == "signed-wrong-update") {
            let mut e = original.clone();
            e.values[3] += 1;
            let mut p: Vec<Fr> = e.public.iter().map(|s| decode(s)).collect::<Result<_>>()?;
            p[11] = local::commit(e.values[3], decode(&e.salts[3])?, local::STATE);
            p[25] = crate::journal::link(&p);
            e.public = p.iter().map(encode).collect();
            let sk = load_bin(efile.parent().unwrap().join("agent.secret"))?;
            e = local::agent_sign(&policy, sk, e)?;
            if local_ok(&policy, &e)? {
                return Err("endorsed response, wrong update accepted".into());
            }
            results.push(json!({"case":"signed-wrong-update","rejected":true,"layer":"local R1CS","agent_signature_refreshed":true}));
            let mut badpath = original.clone();
            let s: Fr = decode(&badpath.registry_path[0])?;
            badpath.registry_path[0] = encode(&(s + Fr::one()));
            if local_ok(&policy, &badpath)? {
                return Err("bad registry accepted".into());
            }
            results.push(
                json!({"case":"wrong-agent-registry-path","rejected":true,"layer":"local R1CS"}),
            );
            // Real, internally valid local proof for a different pinned order.
            let mut e = original.clone();
            let mut p: Vec<Fr> = e.public.iter().map(|s| decode(s)).collect::<Result<_>>()?;
            p[6] += Fr::one();
            p[25] = crate::journal::link(&p);
            e.public = p.iter().map(encode).collect();
            let provider = load_bin(setup.join("issuer-only/provider.secret"))?;
            e.provider_sig = sign(provider, local::message(&p, local::RCPT));
            let sk = load_bin(efile.parent().unwrap().join("agent.secret"))?;
            e = local::agent_sign(&policy, sk, e)?;
            let input = dest.join("wrong-order.private.json");
            let packet = dest.join("wrong-order.packet.json");
            save(&input, &e)?;
            local::prove(efile.parent().unwrap(), &input, &packet)?;
            let pkt: Packet = load(&packet)?;
            if !local::valid(&vk, &pkt)?
                || ledger::check_native(&meta, &pkt, &tree).is_ok()
                || ledger_ok(&advice.old, &next, &pkt, &advice.ledger)?
            {
                return Err("valid wrong-order certificate boundary".into());
            }
            results.push(json!({"case":"valid-local-wrong-order","rejected":true,"local_proof_valid":true,"event":i,"packet":"wrong-order.packet.json","layer":"native ledger and ledger R1CS"}));
        }
        if op == 0
            && kind == 2
            && !results
                .iter()
                .any(|r| r["case"] == "valid-local-swapped-slots")
        {
            let mut e = original.clone();
            e.values.swap(0, 1);
            e.salts.swap(0, 1);
            let mut p: Vec<Fr> = e.public.iter().map(|s| decode(s)).collect::<Result<_>>()?;
            p.swap(8, 9);
            p[25] = crate::journal::link(&p);
            e.public = p.iter().map(encode).collect();
            let provider = load_bin(setup.join("issuer-only/provider.secret"))?;
            e.provider_sig = sign(provider, local::message(&p, local::RCPT));
            let sk = load_bin(efile.parent().unwrap().join("agent.secret"))?;
            e = local::agent_sign(&policy, sk, e)?;
            let input = dest.join("swapped-slots.private.json");
            let packet = dest.join("swapped-slots.packet.json");
            save(&input, &e)?;
            local::prove(efile.parent().unwrap(), &input, &packet)?;
            let pkt: Packet = load(&packet)?;
            if !local::valid(&vk, &pkt)?
                || ledger::check_native(&meta, &pkt, &tree).is_ok()
                || ledger_ok(&advice.old, &next, &pkt, &advice.ledger)?
            {
                return Err("valid swapped join boundary".into());
            }
            results.push(json!({"case":"valid-local-swapped-slots","rejected":true,"local_proof_valid":true,"event":i,"packet":"swapped-slots.packet.json","layer":"native ledger and ledger R1CS"}));
        }
        let before = meta.clone();
        let mut fasttree = tree.clone();
        let (fast, _) = ledger::advance_fast(&meta, &advice.packet, &mut fasttree)?;
        ledger::check_native(&meta, &advice.packet, &tree)?;
        let (new, _) = ledger::advance(&meta, &advice.packet, &mut tree)?;
        if fasttree.leaves != tree.leaves
            || fast.iter().enumerate().any(|(i, x)| i != 1 && *x != new[i])
        {
            return Err("native fast versus authenticated transition mismatch".into());
        }
        if ledger::check_native(&new, &advice.packet, &tree).is_ok() {
            return Err("duplicate event accepted".into());
        }
        let _ = before;
        meta = new;
    }
    let hashes: std::collections::BTreeSet<_> = shapes.values().map(|x| x.1.clone()).collect();
    if hashes.len() != 1 {
        return Err("R1CS shape changed across operations".into());
    }
    results.push(json!({"case":"membership-tampering-order-rebinding-and-duplicate-events","rejected":true,"checked_events":events.len(),"layer":"constraint/native checks"}));
    save(
        dest.join("checks.json"),
        &json!({"status":"pass","cases":results,"shape_by_operation":shapes,"one_matrix_shape":true,"native_and_authenticated_state_match":true,"scope":"constraint controls plus two real local SNARK counterexamples; not an independent security audit"}),
    )?;
    Ok(())
}
