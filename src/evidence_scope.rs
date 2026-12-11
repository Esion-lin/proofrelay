//! An endpoint seal authenticates its receipt projection, not every field in a
//! locally proved event. In particular field 11 is chosen by the output owner.
use crate::{
    crypto::*,
    local::{self, Packet, Policy, PrivateEvent},
    Result,
};
use ark_bn254::{Bn254, Fr};
use ark_groth16::VerifyingKey;
use std::{fs, path::Path};
pub const RECEIPTS: &str = "ProofRelay/normalized-receipts/v1";
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum AuditClaim {
    #[serde(rename = "capture_fields")]
    CaptureFields { fields: Vec<usize> },
    #[serde(rename = "source_execution")]
    SourceExecution {},
    #[serde(rename = "full_statements")]
    FullStatements {},
    #[serde(rename = "raw_transcripts")]
    RawTranscripts {},
}
/// A verifier-owned request may weaken the certificate's capture scope, but may
/// not promote a computation-proved coordinate into an endpoint observation.
pub fn admit_claim(claim: &AuditClaim) -> Result<serde_json::Value> {
    admit_claim_with_upgrade(claim,false)
}
pub fn admit_claim_with_upgrade(claim:&AuditClaim,has_upgrade:bool)->Result<serde_json::Value>{
    match claim {
        AuditClaim::CaptureFields { fields } => {
            let mut seen = std::collections::BTreeSet::new();
            if fields.is_empty()
                || fields
                    .iter()
                    .any(|i| *i >= 26 || *i == 11 || !seen.insert(*i))
            {
                return Err(
                    "capture support is outside the authenticated receipt projection".into(),
                );
            }
            Ok(
                serde_json::json!({"evidence_channel":"issuer_receipt_projection","fields":fields,"scope":RECEIPTS}),
            )
        }
        AuditClaim::SourceExecution {} if has_upgrade => Ok(
            serde_json::json!({"evidence_channel":"proof_certified_source_execution","endpoint_full_capture_claimed":false}),
        ),
        AuditClaim::SourceExecution {} => Err("private source execution requires the explicit execution upgrade; a compact observation core is insufficient".into()),
        _ => Err("requested observation requires evidence absent from this certificate".into()),
    }
}
pub fn require_scope(requested: &str) -> Result<()> {
    if requested != RECEIPTS {
        return Err("unsupported capture claim: issuer closure certifies normalized receipts, not full statements or raw transcripts".into());
    }
    Ok(())
}
pub fn projection(x: &[Fr]) -> Result<Vec<Fr>> {
    if x.len() != local::WIDTH {
        return Err("receipt projection width".into());
    }
    Ok(x.iter()
        .enumerate()
        .filter(|(i, _)| *i != 11)
        .map(|(_, v)| *v)
        .collect())
}
/// Real counterexample to whole-statement capture: an owner reblinds its final
/// output and resigns its own event. The provider signature and journal survive.
/// Only the two public packets/report leave the private owner directory.
pub fn reblind_control(owner: &Path, event_path: &Path, out: &Path) -> Result<serde_json::Value> {
    if out.exists() {
        return Err("counterexample output exists".into());
    }
    let policy: Policy = load(owner.join("policy.json"))?;
    let original: PrivateEvent = load(event_path)?;
    let x = original
        .public
        .iter()
        .map(|s| decode(s))
        .collect::<Result<Vec<Fr>>>()?;
    if x[0] != Fr::from(0) || x[7] != Fr::from(2) {
        return Err("use final successful reducer event".into());
    }
    let mut changed = original.clone();
    let salt = crate::json_adapter::salt();
    changed.salts[3] = encode(&salt);
    changed.public[11] = encode(&local::commit(changed.values[3], salt, local::STATE));
    let changed = local::agent_sign(&policy, load_bin(owner.join("agent.secret"))?, changed)?;
    let y = changed
        .public
        .iter()
        .map(|s| decode(s))
        .collect::<Result<Vec<Fr>>>()?;
    if x == y
        || projection(&x)? != projection(&y)?
        || crate::journal::link(&x) != crate::journal::link(&y)
        || serde_json::to_vec(&original.provider_sig)? != serde_json::to_vec(&changed.provider_sig)?
    {
        return Err("reblinding control premise".into());
    }
    fs::create_dir_all(out)?;
    let private_path = owner.join("scope-reblind-private.json");
    save(&private_path, &changed)?;
    // The private event is retained only at the authorized owner.
    local::prove(owner, event_path, &out.join("original.json"))?;
    local::prove(owner, &private_path, &out.join("reblinded.json"))?;
    let vk_path = owner.join("params/local.vk");
    let vk: VerifyingKey<Bn254> = if vk_path.exists() {
        load_bin(vk_path)?
    } else {
        // The raw proving key is already available only at this owner; exporting
        // its verification key discloses no issuing secret or private witness.
        let pk = local::load_proving_key(owner)?;
        pk.vk
    };
    save_bin(out.join("local.vk"), &vk)?;
    for p in ["original.json", "reblinded.json"] {
        let packet: Packet = load(out.join(p))?;
        if !local::valid(&vk, &packet)? {
            return Err("invalid scope control proof".into());
        }
    }
    let result = serde_json::json!({"status":"pass","real_valid_local_proofs":2,"fresh_model_calls":0,"same_provider_signature":true,"same_receipt_projection":true,"same_journal_link":true,"same_numeric_output":true,"different_full_statement":true,"only_changed_public_coordinate":11,"supported_scope":RECEIPTS,"full_statement_capture_request_rejected":require_scope("full-statements").is_err(),"private_event_exported":false});
    save(out.join("result.json"), &result)?;
    Ok(result)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn claim_admission_keeps_observation_and_computation_separate() {
        assert!(admit_claim(&AuditClaim::CaptureFields {
            fields: vec![0, 10, 23, 24, 25]
        })
        .is_ok());
        for fields in [vec![11], vec![0, 11], vec![26], vec![0, 0], vec![]] {
            assert!(admit_claim(&AuditClaim::CaptureFields { fields }).is_err());
        }
        assert!(admit_claim(&AuditClaim::SourceExecution {}).is_err());
        assert!(admit_claim_with_upgrade(&AuditClaim::SourceExecution {},true).is_ok());
        assert!(admit_claim(&AuditClaim::FullStatements {}).is_err());
        assert!(admit_claim(&AuditClaim::RawTranscripts {}).is_err());
        for request in [
            r#"{"kind":"source_execution","fields":[11]}"#,
            r#"{"kind":"capture_fields","fields":[0],"unknown":true}"#,
        ] {
            assert!(serde_json::from_str::<AuditClaim>(request).is_err());
        }
    }
    #[test]
    fn projection_is_explicit_and_full_capture_is_refused() {
        let x = (0..26).map(|i| Fr::from(i)).collect::<Vec<_>>();
        let mut y = x.clone();
        y[11] += Fr::from(1);
        assert_ne!(x, y);
        assert_eq!(projection(&x).unwrap(), projection(&y).unwrap());
        assert_eq!(crate::journal::link(&x), crate::journal::link(&y));
        y[10] += Fr::from(1);
        assert_ne!(projection(&x).unwrap(), projection(&y).unwrap());
        assert!(require_scope(RECEIPTS).is_ok());
        for s in ["full-statements", "raw-transcripts", ""] {
            assert!(require_scope(s).is_err());
        }
    }
}
