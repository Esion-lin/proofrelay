//! A fully trusted policy evaluator. Its signature grants execution authority.
use crate::{
    archive_anchor, archive_view, batch, client, crypto::*, journal, local::Policy, Result,
};
use ark_bn254::Fr;
use ark_ec::{CurveGroup, Group};
use ark_ff::PrimeField;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{cell::RefCell, fs, path::Path, time::Instant};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Verdict {
    archive: String,
    view: String,
    signature: Signature,
}

fn statement(root: &Path, n: usize, bounds: batch::Bounds, a: Fr, v: Fr) -> Result<Fr> {
    bounds.validate()?;
    let u = archive_anchor::public(root, bounds)?;
    if n == 0 || n > bounds.events || !bounds.events.is_power_of_two() || u[0] != Fr::from(n as u64)
    {
        return Err("verdict dimensions".into());
    }
    let local = Sha256::digest(fs::read(root.join("params/local.vk"))?);
    let mut msg = vec![
        Fr::from(0x455845433031u64),
        hash(&u),
        Fr::from(n as u64),
        Fr::from(bounds.events as u64),
        Fr::from(bounds.program as u64),
        a,
        v,
    ];
    msg.extend(local.chunks(16).map(Fr::from_le_bytes_mod_order));
    Ok(hash(&msg))
}
fn issue(
    root: &Path,
    n: usize,
    bounds: batch::Bounds,
    wire: &Path,
    issuer: &Path,
    out: &Path,
) -> Result<Value> {
    if load::<Value>(root.join("expected.json"))?
        != load::<Value>(root.join(format!("expected-{n}.json")))?
    {
        return Err("replay and signature contexts differ".into());
    }
    let captured = RefCell::new(Vec::new());
    client::replay_with_capture(root, n, true, Some(wire), None, Some(&captured))?;
    let packets = captured.into_inner();
    let u = archive_anchor::public(root, bounds)?;
    let archive = archive_anchor::packet_root(root, &packets, &u)?;
    let view = *archive_view::tree(&archive_view::rows_packets(&packets, bounds.events)?)
        .last()
        .ok_or("view tree")?
        .first()
        .ok_or("view root")?;
    let msg = statement(root, n, bounds, archive, view)?;
    let sk = load_bin(issuer.join("issuer-only/authority.secret"))?;
    let policy: Policy = load(root.join("policy.json"))?;
    if encode(&(ark_ed_on_bn254::EdwardsProjective::generator() * sk).into_affine())
        != policy.authority
    {
        return Err("delegated authority".into());
    }
    let cert = Verdict {
        archive: encode(&archive),
        view: encode(&view),
        signature: sign(sk, msg),
    };
    let f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(out)?;
    serde_json::to_writer(f, &cert)?;
    Ok(
        json!({"archive_root":crate::bridge::dec(archive),"view":crate::bridge::dec(view),
        "certificate_bytes":fs::metadata(out)?.len()}),
    )
}
fn verify(root: &Path, n: usize, bounds: batch::Bounds, path: &Path) -> Result<Value> {
    let v: Verdict = load(path)?;
    let (a, view) = (decode(&v.archive)?, decode(&v.view)?);
    let policy: Policy = load(root.join("policy.json"))?;
    if !journal::signature_valid(
        decode(&policy.authority)?,
        statement(root, n, bounds, a, view)?,
        &v.signature,
    )? {
        return Err("invalid execution endorsement".into());
    }
    Ok(
        json!({"execution_authorized":true,"archive_root":crate::bridge::dec(a),"view":crate::bridge::dec(view)}),
    )
}
pub fn command(args: &[String]) -> Result<Value> {
    let start = Instant::now();
    let result = match args {
        [op, root, n, b, p, wire, issuer, out] if op == "issue" => issue(
            root.as_ref(),
            n.parse()?,
            batch::Bounds {
                events: b.parse()?,
                program: p.parse()?,
            },
            wire.as_ref(),
            issuer.as_ref(),
            out.as_ref(),
        ),
        [op, root, n, b, p, cert] if op == "verify" => verify(
            root.as_ref(),
            n.parse()?,
            batch::Bounds {
                events: b.parse()?,
                program: p.parse()?,
            },
            cert.as_ref(),
        ),
        _ => Err("delegated-verdict issue|verify with pinned context, count and capacities".into()),
    };
    let mut result = result?;
    result["elapsed_ms"] = json!(start.elapsed().as_secs_f64() * 1000.);
    Ok(result)
}
