//! Same context, archive identity and canonical view as the bridge protocol.
//! Both replay baselines reconstruct source cells from the compact wire codec.
use crate::{crypto::*, local::Packet, Result};
use ark_bn254::{Bn254, Fr};
use ark_groth16::Proof;
use serde_json::{json, Value};
use std::{cell::RefCell, fs, path::Path, time::Instant};
pub fn export(bundle: &Path, n: usize, out: &Path) -> Result<Value> {
    if out.exists() {
        return Err("baseline output exists".into());
    }
    fs::create_dir_all(out)?;
    crate::client::replay(bundle, n, true, None)?;
    let noop = |_: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> { Ok(()) };
    crate::client::replay_with(bundle, n, true, None, Some(&noop))?;
    fs::copy(
        bundle.join(format!("compact-{n}.bin")),
        out.join("compact.bin"),
    )?;
    fs::copy(
        bundle.join(format!("statements-{n}.bin")),
        out.join("statements.bin"),
    )?;
    Ok(
        json!({"status":"pass","compact_bytes":fs::metadata(out.join("compact.bin"))?.len(),"statement_bytes":fs::metadata(out.join("statements.bin"))?.len()}),
    )
}
pub fn verify(
    bundle: &Path,
    n: usize,
    keys: &Path,
    record: &Path,
    wire: &Path,
    aggregate: Option<&Path>,
) -> Result<Value> {
    let started = Instant::now();
    let (m, b, u) = crate::bridge::approved(bundle, n, keys, record)?;
    let received = RefCell::new(Vec::<Packet>::new());
    let check = |xs: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> {
        let rows = xs.iter().map(|x| x.1.clone()).collect::<Vec<_>>();
        crate::bridge::verify_rows_and_aggregate(
            bundle,
            keys,
            &m,
            &b,
            &u,
            &rows,
            aggregate.ok_or("aggregate path")?,
        )?;
        Ok(())
    };
    crate::client::replay_with_capture(
        bundle,
        n,
        true,
        Some(wire),
        if aggregate.is_some() {
            Some(&check)
        } else {
            None
        },
        Some(&received),
    )?;
    let ps = received.into_inner();
    if aggregate.is_none() {
        let a = crate::archive_anchor::packet_root(bundle, &ps, &u)?;
        if crate::bridge::dec(a) != b.archive_root {
            return Err("compact archive identity".into());
        }
    }
    let view = crate::archive_view::tree(&crate::archive_view::rows_packets(&ps, m.bounds.events)?)
        .last()
        .unwrap()[0];
    Ok(
        json!({"status":"pass","method":if aggregate.is_some(){"SnarkPack+SourceReplay"}else{"CompactBatch+SourceReplay"},"events":n,"archive_root":b.archive_root,"certified_view_root":crate::bridge::dec(view),"total_verify_ms":started.elapsed().as_secs_f64()*1000.,"certificate_bytes":fs::metadata(record)?.len()+fs::metadata(wire)?.len()+aggregate.map(|p|fs::metadata(p).unwrap().len()).unwrap_or(0),"all_source_coordinates_reconstructed":true,"same_approved_context_and_output":true,"private_witnesses_read":false,"packet_archive_read":false}),
    )
}
