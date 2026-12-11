mod bridge_baselines;
mod delegated_verdict;
mod bridge;
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
mod aggregate;
mod wire;
mod audit_cut;
mod audit_query;
mod audit_full;
mod receipt_query;
mod canonical_audit;
mod merkle_audit;
mod small_view_cp;
mod execution_upgrade;
mod dory;
mod extraction_model;
mod succinct_upgrade;
mod nova_baseline;
mod control_certificate;
mod archive_anchor;
mod archive_view;
mod batch;
mod batch_core;
mod certificate;
mod client;
mod committed;
mod evidence_scope;
mod qap_audit;
mod conservation;
mod crypto;
mod journal;
mod json_adapter;
mod ledger;
#[cfg(feature = "cost-ablation")]
mod legacy_cost;
#[cfg(not(feature = "minimum"))]
mod local;
#[cfg(feature = "minimum")]
#[path = "local_min.rs"]
mod local;
mod native_certificate;
mod nova;
mod program;
mod projection;
mod rom;
mod routing;
mod selection;
mod source_commit;
#[cfg(test)] mod normal_form;

mod relation;
use crypto::*;
use std::path::Path;
// Check a disclosed u32 and its canonical scalar opening against the receiver's approved final state.
fn check_disclosed_output(bundle: &Path, path: &Path) -> Result<()> {
    let wire = crate::wire::read_bounded(path, 36)?;
    let (value, salt) = wire.split_at_checked(4).ok_or("short output opening")?;
    if salt.len() != 32 { return Err("output opening width".into()); }
    let value = u32::from_le_bytes(value.try_into()?) as u64;
    let salt: ark_bn254::Fr = decode(&hex::encode(salt))?;
    let expected: serde_json::Value = load(bundle.join("expected.json"))?;
    if expected["final"].as_str() != Some(encode(&local::commit(value, salt, local::STATE)).as_str()) {
        return Err("output opening rejected".into());
    }
    Ok(())
}
fn main() -> Result<()> {
    let mut a: Vec<_> = std::env::args().collect();
    if a.get(1).map(String::as_str) == Some("verify-disclosed") {
        let tail = a.get(3..).ok_or("missing verification command")?;
        let bundle = match tail {
            [method, bundle, ..] if method == "bridge-verify" || method == "bridge-baseline-compact" => bundle,
            [method, op, bundle, ..] if (method == "packet-finality" && op == "verify-native")
                || (method == "delegated-verdict" && op == "verify") => bundle,
            _ => return Err("unsupported disclosed-output verifier".into()),
        };
        check_disclosed_output(Path::new(bundle), Path::new(&a[2]))?;
        a.drain(1..3);
    }
    match a.get(1).map(String::as_str) {
        Some("anchor-forge-after-challenge") => println!("{}",archive_anchor::forge_after_challenge(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,&a[5],Path::new(&a[6]))?),
        Some("anchor-view-prove") => println!("{}",archive_view::prove(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,a[5].parse()?,a[6].parse()?,Path::new(&a[7]))?),
        Some("anchor-view-verify") => println!("{}",archive_view::verify(&a[2],a[3].parse()?,a[4].parse()?,a[5].parse()?,a[6].parse()?,Path::new(&a[7]),a[8].parse()?,a[9].parse()?)?),
        Some("anchor-execution-verify") => println!("{}",archive_anchor::verify(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]),Path::new(&a[8]))?),
        Some("bridge-baseline-export") => println!("{}",bridge_baselines::export(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]))?),
        Some("bridge-baseline-compact") => println!("{}",bridge_baselines::verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),None)?),
        Some("bridge-baseline-aggregate") => println!("{}",bridge_baselines::verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Some(Path::new(&a[7])))?),
        Some("bridge-cancel-control") => println!("{}",bridge::cancellation_control(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("bridge-forged-vector-control") => println!("{}",bridge::fabricated_vector_control(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("bridge-source-keygen") => println!("{}",bridge::refresh_source_key(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?),
        Some("packet-finality") => println!("{}", bridge::packet_finality::command(&a[2..])?),
        Some("delegated-verdict") => println!("{}", delegated_verdict::command(&a[2..])?),
        Some("bridge-aggregate-only") if a.len()==7 => println!("{}", bridge::aggregate_only(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("bridge-verify-from-packets") if a.len()==8 => println!("{}", bridge::verify_from_packets(Path::new(&a[2]), a[3].parse()?, Path::new(&a[4]), Path::new(&a[5]), Path::new(&a[6]), Path::new(&a[7]))?),
        Some("bridge-audit-record") if a.len()==7 => println!("{}", bridge::audit_record(Path::new(&a[2]), a[3].parse()?, Path::new(&a[4]), Path::new(&a[5]), &a[6])?),
        Some("bridge-setup") => println!("{}",bridge::setup(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,a[5].parse()?,Path::new(&a[6]))?),
        Some("bridge-capture") => println!("{}",bridge::capture(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("bridge-prove") => println!("{}",bridge::prove(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?),
        Some("bridge-verify") => println!("{}",bridge::verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("anchor-exact-execution-verify") => println!("{}",archive_anchor::verify_exact(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]),Path::new(&a[8]))?),
        Some("trusted-replay-issue") => println!("{}",archive_anchor::trusted_replay_issue(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]),Path::new(&a[6]))?),
        Some("trusted-replay-verify") => println!("{}",archive_anchor::trusted_replay_verify(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]))?),
        Some("anchor-native-complete") => println!("{}",archive_anchor::native_complete(Path::new(&a[2]),a[3].parse()?,a[4].parse()?)?),
        Some("anchor-exact-export") => println!("{}",archive_anchor::export_exact(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,a[5].parse()?,Path::new(&a[6]))?),
        Some("anchor-exact-capture") => println!("{}",archive_anchor::capture_exact(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]),Path::new(&a[6]))?),
        Some("anchor-export") => println!("{}",archive_anchor::export(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,a[5].parse()?,Path::new(&a[6]))?),
        Some("anchor-capture") => println!("{}",archive_anchor::capture(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]),Path::new(&a[6]))?),
        Some("anchor-verify-capture") => println!("{}",archive_anchor::verify_capture(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]),Path::new(&a[6]))?),
        Some("control-execution-attacks") => println!("{}",succinct_upgrade::control_attacks(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]))?),
        Some("control-keygen") => println!("{}",certificate::control_keygen(Path::new(&a[2]),a[3].parse()?,Path::new(&a[6]),batch::Bounds{events:a[4].parse()?,program:a[5].parse()?})?),
        Some("control-export") => println!("{}",control_certificate::export(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("control-prove") => println!("{}",control_certificate::prove(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?),
        Some("control-verify") => println!("{}",control_certificate::verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?),
        Some("control-execution-prove") => println!("{}",succinct_upgrade::control_prove(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]),false)?),
        Some("control-vector-prove") => println!("{}",succinct_upgrade::control_prove(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]),true)?),
        Some("control-execution-verify") => println!("{}",succinct_upgrade::control_verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]),false)?),
        Some("control-vector-verify") => println!("{}",succinct_upgrade::control_verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]),true)?),

        #[cfg(not(feature="minimum"))]
        Some("unique-private-fixture") => println!("{}",succinct_upgrade::unique_fixture(Path::new(&a[2]),Path::new(&a[3]),a[4].parse()?,Path::new(&a[5]))?),
        Some("canonical-vector-prove") => println!("{}",succinct_upgrade::canonical_source_prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("canonical-vector-verify") => println!("{}",succinct_upgrade::canonical_source_verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("canonical-vector-attacks") => println!("{}",succinct_upgrade::canonical_source_attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]))?),
        Some("linear-kernel-prove") => println!("{}",succinct_upgrade::linear_kernel_prove(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("linear-kernel-verify") => println!("{}",succinct_upgrade::linear_kernel_verify(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("audit-coefficient-maps") => println!("{}",extraction_model::audit(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]))?),
        Some("succinct-kernel-prepare") => println!("{}",succinct_upgrade::kernel_prepare(Path::new(&a[2]),a[3].parse()?,a[4].parse()?,Path::new(&a[5]),Path::new(&a[6]))?),
        Some("succinct-kernel-prove") => println!("{}",succinct_upgrade::kernel_prove(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("succinct-kernel-verify") => println!("{}",succinct_upgrade::kernel_verify(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("succinct-copy-ablation") => println!("{}",succinct_upgrade::copy_ablation(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("succinct-key-audit") => println!("{}",succinct_upgrade::audit_key(Path::new(&a[2]))?),
        Some("succinct-keygen") => println!("{}",succinct_upgrade::keygen(a[2].parse()?,Path::new(&a[3]))?),
        Some("succinct-execution-prove") => println!("{}",succinct_upgrade::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("succinct-execution-verify") => println!("{}",succinct_upgrade::verify_root(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]))?),
        Some("succinct-execution-attacks") => println!("{}",succinct_upgrade::attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("execution-upgrade-prove") => println!("{}",execution_upgrade::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("execution-upgrade-verify") => println!("{}",execution_upgrade::verify_root(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("execution-upgrade-verify-approved") => println!("{}",execution_upgrade::verify_approved(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("execution-upgrade-attacks") => println!("{}",execution_upgrade::attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("merkle-audit-build") => println!("{}",merkle_audit::build(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("merkle-audit-prove") => println!("{}",merkle_audit::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]))?),
        Some("merkle-audit-verify") => println!("{}",merkle_audit::verify_file(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]))?),
        Some("merkle-audit-attacks") => println!("{}",merkle_audit::attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]))?),

        Some("canonical-address-ablation") => println!("{}",canonical_audit::address_ablation(Path::new(&a[2]))?),
        Some("rerandomize-public-archive") => println!("{}",canonical_audit::rerandomize_archive(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]))?),

        Some("small-view-keygen") => println!("{}",small_view_cp::keygen(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("small-view-prove") => println!("{}",small_view_cp::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]))?),
        Some("small-view-attacks") => println!("{}",small_view_cp::attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("small-view-verify") => println!("{}",small_view_cp::verify_file(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("canonical-conversion-verify") => println!("{}",canonical_audit::conversion_verify(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]))?),
        Some("canonical-index-prove") => println!("{}",canonical_audit::derive(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("canonical-bootstrap") => println!("{}",canonical_audit::bootstrap(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]))?),
        Some("canonical-query-prove") => println!("{}",canonical_audit::query_prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("canonical-query-verify") => println!("{}",canonical_audit::query_verify(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("canonical-attacks") => println!("{}",canonical_audit::attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]))?),
        Some("aggregate-wire-audit") => println!("{}",certificate::target_wire_audit(Path::new(&a[2]))?),
        Some("receipt-index-prove") => println!("{}",receipt_query::derive(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("receipt-bootstrap") => println!("{}",receipt_query::bootstrap(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Path::new(&a[7]))?),
        Some("receipt-query-prove") => println!("{}",receipt_query::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),None)?),
        Some("receipt-query-prove-full") => println!("{}",receipt_query::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Some(Path::new(&a[7])))?),
        Some("receipt-query-verify") => println!("{}",receipt_query::verify_file(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("receipt-native-cached") => println!("{}",receipt_query::native_cached(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("receipt-bit-attacks") => println!("{}",receipt_query::bit_attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]))?),
        Some("receipt-query-attacks") => println!("{}",receipt_query::attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("audit-late-index-control") => println!("{}",certificate::late_index_control(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?),
        Some("export-ordinary-anchor") => println!("{}",certificate::export_anchor(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("batch-reindex") => println!("{}",certificate::reindex(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]))?),
        Some("audit-attach-cut") => println!("{}",certificate::attach_exact(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?),
        Some("batch-prove-profile") => println!("{}",certificate::prove_profile(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),a.get(7).map(|s|Path::new(s)),&a[6])?),
        Some("batch-convert-anchor") => println!("{}",certificate::prove_with_anchor(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Some(Path::new(&a[6])))?),
        Some("audit-bootstrap") => println!("{}",audit_query::bootstrap(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),false)?),
        Some("audit-bootstrap-generic") => println!("{}",audit_query::bootstrap(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),true)?),
        Some("audit-index") => println!("{}",audit_query::index(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("audit-query-attacks") => println!("{}",audit_query::attacks(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("audit-query-prove") => println!("{}",audit_query::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),None)?),
        Some("audit-query-prove-full") => println!("{}",audit_query::prove(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]),Some(Path::new(&a[7])))?),
        Some("audit-full-cache") => println!("{}",audit_query::full_cache(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?),
        Some("audit-query-verify-approved") => println!("{}",audit_query::verify_file(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]),Path::new(&a[5]))?),
        Some("audit-native-bootstrap") => println!("{}",native_certificate::verified_query_cache(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[6]))?),
        Some("audit-native-cached") => println!("{}",audit_query::native_cached(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("audit-native-count") => println!("{}",audit_query::native_count(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]))?),
        Some("local-key-audit-public") => println!("{}",qap_audit::audit_public(Path::new(&a[2]),Path::new(&a[3]))?),
        Some("local-key-audit") => println!("{}", qap_audit::audit(Path::new(&a[2]), Path::new(&a[3]), Path::new(&a[4]))?),
        Some("receipt-reblind-control") => println!("{}", evidence_scope::reblind_control(Path::new(&a[2]),Path::new(&a[3]),Path::new(&a[4]))?),
        Some("batch-verify-claim") => {let request:evidence_scope::AuditClaim=load(&a[6])?;let admitted=evidence_scope::admit_claim_with_upgrade(&request,a.get(7).is_some())?;let mut result=if matches!(request,evidence_scope::AuditClaim::SourceExecution{}){if let Some(dk)=a.get(8){succinct_upgrade::verify_root(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(dk),Path::new(&a[7]))?}else{execution_upgrade::verify_root(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]),Path::new(&a[7]))?}}else{certificate::verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?};result["admitted_audit_claim"]=admitted;println!("{}",result);},
        Some("batch-verify-scope") => {evidence_scope::require_scope(&a[6])?;println!("{}",certificate::verify(Path::new(&a[2]),a[3].parse()?,Path::new(&a[4]),Path::new(&a[5]))?);},
        Some("local-verify") => {
            let vk = load_bin(&a[2])?;
            let p = load(&a[3])?;
            if !local::valid(&vk, &p)? {
                return Err("invalid local proof".into());
            }
            println!(
                "{}",
                serde_json::json!({"status":"pass","scope":"one local predicate only"})
            );
        }
        Some("cache-source") => program::cache_source(Path::new(&a[2]))?,
        Some("native-prove") => println!(
            "{}",
            native_certificate::prove(
                Path::new(&a[2]),
                a[3].parse()?,
                Path::new(&a[4]),
                Path::new(&a[5])
            )?
        ),
        Some("native-verify") => println!(
            "{}",
            native_certificate::verify(
                Path::new(&a[2]),
                a[3].parse()?,
                Path::new(&a[4]),
                Path::new(&a[5])
            )?
        ),
        Some("batch-keygen") => println!(
            "{}",
            certificate::keygen(
                Path::new(&a[2]),
                a[3].parse()?,
                Path::new(&a[6]),
                batch::Bounds {
                    events: a[4].parse()?,
                    program: a[5].parse()?
                }
            )?
        ),
        Some("batch-prove") => println!(
            "{}",
            certificate::prove(
                Path::new(&a[2]),
                a[3].parse()?,
                Path::new(&a[4]),
                Path::new(&a[5])
            )?
        ),
        Some("batch-verify") => println!(
            "{}",
            certificate::verify(
                Path::new(&a[2]),
                a[3].parse()?,
                Path::new(&a[4]),
                Path::new(&a[5])
            )?
        ),
        Some("batch-attacks") => println!(
            "{}",
            certificate::attacks(
                Path::new(&a[2]),
                a[3].parse()?,
                Path::new(&a[4]),
                Path::new(&a[5])
            )?
        ),
        Some("batch-profile") => println!(
            "{}",
            batch::profile(
                Path::new(&a[2]),
                a[3].parse()?,
                batch::Bounds {
                    events: a[4].parse()?,
                    program: a[5].parse()?
                }
            )?
        ),
        #[cfg(feature = "cost-ablation")]
        Some("cost-ablation") => println!("{}", legacy_cost::measure(Path::new(&a[2]))?),
        Some("convert") => program::convert(Path::new(&a[2]), Path::new(&a[3]))?,
        Some("program-root") => {
            let p: program::Compiled = load(&a[2])?;
            p.validate_paths()?;
            println!("{}", encode(&p.root_value()?));
        }
        Some("bind-program") => {
            let e: serde_json::Value = load(&a[2])?;
            println!("{}", encode(&program::order_commit(&e)?));
        }
        Some("prepare-proving-cache") => {
            let root = Path::new(&a[2]);
            let pk = load_bin(root.join("params/local.pk"))?;
            local::write_proving_cache(root, &pk)?
        }
        Some("nova-baseline-setup") => println!("{}",nova_baseline::setup(Path::new(&a[2]))?),
        Some("nova-baseline-prove") => println!("{}",nova_baseline::prove(Path::new(&a[2]),a[3].parse()?)?),
        Some("nova-baseline-verify") => println!("{}",nova_baseline::verify(Path::new(&a[2]),a[3].parse()?)?),
        Some("setup") => local::setup(Path::new(&a[2]))?,
        Some("ivc-setup") => nova::setup(Path::new(&a[2]))?,
        Some("prepare") => aggregate::prepare(Path::new(&a[2]), a[3].parse()?)?,
        Some("checkpoint") => {
            nova::prove_pass(
                Path::new(&a[2]),
                a[3].parse()?,
                "prepare",
                relation::Challenges::default(),
            )?;
        }
        Some("challenge") => aggregate::challenge(Path::new(&a[2]), a[3].parse()?)?,
        Some("finish") => aggregate::finish(Path::new(&a[2]), a[3].parse()?)?,
        Some("native-aggregate") => aggregate::native_aggregate(Path::new(&a[2]), a[3].parse()?)?,
        Some("baseline") => println!("{}", aggregate::baseline(Path::new(&a[2]), a[3].parse()?)?),
        Some("attacks") => println!("{}", aggregate::attacks(Path::new(&a[2]), a[3].parse()?)?),
        Some("verify") => println!("{}", aggregate::verify(Path::new(&a[2]), a[3].parse()?)?),
        Some("prove") => local::prove(Path::new(&a[2]), Path::new(&a[3]), Path::new(&a[4]))?,
        Some("claim") => {
            let policy: local::Policy = load(&a[2])?;
            let r: local::Request = load(&a[3])?;
            let reg = local::reg_tree(&r.registry_keys)[4][0];
            println!(
                "{}",
                serde_json::json!({"session":r.session,"policy":encode(&policy.digest(reg)),"order":r.order,"budget":encode(&local::commit(r.inputs[2],decode(&r.input_salts[2])?,local::STATE)),"registry":encode(&reg),"root_role":r.role,"root_kind":r.kind,"root_sku":r.sku,"steps":0,"final":encode(&ark_bn254::Fr::from(0)),"complete":true})
            )
        }
        Some("issue") => {
            let policy: local::Policy = load(Path::new(&a[2]).join("policy.json"))?;
            let req: local::Request = load(&a[3])?;
            let key = load_bin(Path::new(&a[2]).join(if req.op == 2 {
                "issuer-only/authority.secret"
            } else {
                "issuer-only/provider.secret"
            }))?;
            let catalog: [u64; 4] = load(Path::new(&a[2]).join("issuer-only/catalog.json"))?;
            save(&a[4], &local::issue(&policy, &req, key, &catalog)?)?
        }
        Some("issue-at") => {
            let root = Path::new(&a[2]);
            let policy: local::Policy = load(root.join("policy.json"))?;
            let req: local::Request = load(&a[3])?;
            let key = load_bin(root.join(if req.op == 2 {
                "issuer-only/authority.secret"
            } else {
                "issuer-only/provider.secret"
            }))?;
            let catalog: [u64; 4] = load(root.join("issuer-only/catalog.json"))?;
            let e = local::issue(&policy, &req, key, &catalog)?;
            save(
                &a[4],
                &journal::reissue(&policy, e, key, a[5].parse()?, decode(&a[6])?)?,
            )?;
        }
        Some("journal-initial") => {
            let e: serde_json::Value = load(&a[2])?;
            println!(
                "{}",
                serde_json::to_string(
                    &journal::initial_state(&e)?
                        .iter()
                        .map(encode)
                        .collect::<Vec<_>>()
                )?
            );
        }
        Some("close-sign") => {
            let root = Path::new(&a[2]);
            let policy: local::Policy = load(root.join("policy.json"))?;
            let v: serde_json::Value = load(&a[3])?;
            let lane = v["lane"].as_u64().ok_or("lane")?;
            let sk = load_bin(root.join(if lane == 0 {
                "issuer-only/provider.secret"
            } else {
                "issuer-only/authority.secret"
            }))?;
            let context = v["context"]
                .as_array()
                .ok_or("context")?
                .iter()
                .map(|x| x.as_str().unwrap().to_string())
                .collect();
            let seal = journal::seal_sign(
                &policy,
                sk,
                context,
                lane,
                v["count"].as_u64().ok_or("count")?,
                v["head"].as_str().ok_or("head")?.into(),
                v["nonce"].as_str().ok_or("nonce")?.into(),
            )?;
            save(&a[4], &seal)?;
        }
        Some("journal-check") => {
            let policy = load(&a[2])?;
            let e = load(&a[3])?;
            let words: Vec<String> = load(&a[4])?;
            let words = words
                .iter()
                .map(|s| decode(s))
                .collect::<Result<Vec<ark_bn254::Fr>>>()?;
            let seals = load::<Vec<journal::Seal>>(&a[5])?;
            journal::verify_seals(&policy, &e, &words, &seals)?;
            println!(
                "{}",
                serde_json::json!({"status":"pass","scope":"sealed issuer frontier; task closure is checked separately"})
            );
        }
        Some("task-only-audit") => {
            let root = Path::new(&a[2]);
            let n: usize = a[3].parse()?;
            let vk = load_bin(root.join("params/local.vk"))?;
            for i in 0..n {
                let p = load(root.join(format!("packets/event-{i}.json")))?;
                if !local::valid(&vk, &p)? {
                    return Err("bad local proof".into());
                }
            }
            let v = client::state(root, n)?;
            println!(
                "{}",
                serde_json::json!({"scope":"task-only ablation; not a complete v3 certificate","local_proofs_valid":true,"task_only_closed":v["pending"]==0,"state":v["state"]})
            );
        }
        Some("agent-sign") => {
            let policy: local::Policy = load(&a[2])?;
            let key = load_bin(&a[3])?;
            save(&a[5], &local::agent_sign(&policy, key, load(&a[4])?)?)?
        }
        Some("fresh-salt") => println!("{}", encode(&json_adapter::salt())),
        Some("new-registry") => client::registry(Path::new(&a[2]))?,
        Some("replay") => println!(
            "{}",
            client::replay(Path::new(&a[2]), a[3].parse()?, false, None)?
        ),
        Some("replay-batch") => {
            println!(
                "{}",
                client::replay(Path::new(&a[2]), a[3].parse()?, true, None)?
            )
        }
        Some("verify-wire") => println!(
            "{}",
            client::replay(
                Path::new(&a[2]),
                a[3].parse()?,
                true,
                Some(Path::new(&a[4]))
            )?
        ),
        Some("native-packet-replay") => println!("{}", client::replay_received_packets(
            Path::new(&a[2]), a[3].parse()?, Path::new(&a[4]), Path::new(&a[5]))?),
        Some("open-check") => {
            let value: u64 = a[3].parse()?;
            if value > u32::MAX as u64 {
                return Err("output range".into());
            }
            let salt: ark_bn254::Fr = decode(&a[4])?;
            if encode(&local::commit(value, salt, local::STATE)) != a[2] {
                return Err("output opening rejected".into());
            }
            println!("{}", serde_json::json!({"status":"pass","value":value}));
        }
        Some("state") => println!("{}", client::state(Path::new(&a[2]), a[3].parse()?)?),

        Some("corrupt") => {
            let mut p: local::Packet = load(&a[2])?;
            let mut proof: ark_groth16::Proof<ark_bn254::Bn254> = decode(&p.proof)?;
            use ark_ec::{AffineRepr, CurveGroup, Group};
            proof.a = (proof.a.into_group() + ark_bn254::G1Projective::generator()).into_affine();
            p.proof = encode(&proof);
            save(&a[3], &p)?
        }
        _ => {
            return Err(
                "setup|ivc-setup|issue|agent-sign|prove|state|replay|compose|verify|checks".into(),
            )
        }
    }
    Ok(())
}
