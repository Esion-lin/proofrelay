//! Typed source-contract conversion. This is a bounded fork/join source language,
//! not a compiler for arbitrary Python or arbitrary agent framework code.
use crate::{crypto::*, Result};
use ark_bn254::Fr;
use ark_ff::{One, PrimeField, Zero};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    select::CondSelectGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::Path;
pub const DEPTH: usize = 8;
pub const COLS: usize = 17;
pub const PC: usize = 0;
pub const KIND: usize = 1;
pub const ROLE: usize = 2;
pub const SKU: usize = 3;
pub const OPTIONAL: usize = 4;
pub const MAX_RETRY: usize = 5;
pub const LEFT: usize = 6;
pub const RIGHT: usize = 7;
pub(crate) const LEAF: u64 = 0x50524c36;
pub(crate) const NODE: u64 = 0x50524e36;
pub(crate) const EMPTY: u64 = 0x50524536;
const ORDER: u64 = 0x50524f36;
#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Expr {
    Call {
        agent: u8,
        sku: u8,
        optional: bool,
        max_retries: u8,
    },
    Fork {
        agent: u8,
        left: Box<Expr>,
        right: Box<Expr>,
    },
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Contract {
    pub version: String,
    pub adapter: String,
    pub required_roles: u16,
    pub body: Expr,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instruction {
    pub source_path: String,
    pub fields: Vec<u64>,
}
fn legacy_context() -> u8 {
    6
}
fn legacy_coverage() -> String {
    crate::selection::EXACT.into()
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Compiled {
    pub version: String,
    #[serde(default = "legacy_context")]
    pub context_version: u8,
    #[serde(default = "legacy_coverage")]
    pub coverage_mode: String,
    pub source_sha256: String,
    pub adapter: String,
    pub required_roles: u16,
    pub root: String,
    pub instructions: Vec<Instruction>,
    pub paths: Vec<Vec<String>>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Advice {
    pub fields: Vec<u64>,
    pub siblings: Vec<String>,
}
fn descriptor(e: &Expr) -> (u64, u64, u64, u64, u64) {
    match e {
        Expr::Call {
            agent,
            sku,
            optional,
            max_retries,
        } => (
            0,
            *agent as u64,
            *sku as u64,
            *optional as u64,
            *max_retries as u64,
        ),
        Expr::Fork { agent, .. } => (1, *agent as u64, 0, 0, 0),
    }
}
fn lower(
    e: &Expr,
    path: &str,
    is_right: bool,
    adapter: u64,
    out: &mut Vec<Instruction>,
) -> Result<usize> {
    let (kind, role, sku, opt, retries) = descriptor(e);
    if role > 15 || sku > 3 || retries > 3 || opt == 1 && !is_right {
        return Err("unsupported role, item, retry bound, or optional left/root branch".into());
    }
    let pc = out.len();
    if pc >= 1 << DEPTH {
        return Err("source instruction capacity".into());
    }
    let mut row = vec![0; COLS];
    row[..6].copy_from_slice(&[pc as u64, kind, role, sku, opt, retries]);
    row[16] = adapter;
    out.push(Instruction {
        source_path: path.into(),
        fields: row,
    });
    if let Expr::Fork { left, right, .. } = e {
        let l = lower(left, &format!("{path}/left"), false, adapter, out)?;
        let r = lower(right, &format!("{path}/right"), true, adapter, out)?;
        let (ld, lr, ls, lo, _) = descriptor(left);
        let (rd, rr, rs, ro, _) = descriptor(right);
        let row = &mut out[pc].fields;
        row[LEFT] = l as u64;
        row[RIGHT] = r as u64;
        row[8..16].copy_from_slice(&[ld, rd, lr, rr, lo, ro, ls, rs]);
    }
    Ok(pc)
}
fn leaf(row: &[u64]) -> Fr {
    hash(
        &[
            vec![Fr::from(LEAF)],
            row.iter().map(|n| Fr::from(*n)).collect(),
        ]
        .concat(),
    )
}
fn node(a: Fr, b: Fr) -> Fr {
    hash(&[Fr::from(NODE), a, b])
}
impl Compiled {
    pub fn authenticate_table(&self, root: Fr, approval: Option<&Path>) -> Result<()> {
        if let Some(path) = approval.filter(|p| p.exists()) {
            let cached: ApprovedTable = load(path)?;
            let digest = hex::encode(Sha256::digest(serde_json::to_vec(self)?));
            if cached.version != "ProofRelay/v7/verifier-owned-source-cache"
                || cached.compiled_sha256 != digest
                || cached.root != encode(&root)
            {
                return Err("approved source cache mismatch".into());
            }
        } else if self.root_value()? != root {
            return Err("source table root".into());
        }
        Ok(())
    }
    fn levels(&self) -> Result<Vec<Vec<Fr>>> {
        if self.instructions.is_empty() || self.instructions.len() > 1 << DEPTH {
            return Err("instruction count".into());
        }
        let mut bottom = vec![hash(&[Fr::from(EMPTY)]); 1 << DEPTH];
        for (i, row) in self.instructions.iter().enumerate() {
            if row.fields.len() != COLS || row.fields[PC] != i as u64 {
                return Err("instruction indexing".into());
            }
            bottom[i] = leaf(&row.fields);
        }
        let mut levels = vec![bottom];
        for j in 0..DEPTH {
            levels.push(
                levels[j]
                    .chunks_exact(2)
                    .map(|p| node(p[0], p[1]))
                    .collect(),
            );
        }
        Ok(levels)
    }
    pub fn root_value(&self) -> Result<Fr> {
        Ok(self.levels()?[DEPTH][0])
    }
    pub fn validate_paths(&self) -> Result<()> {
        let root = self.root_value()?;
        if encode(&root) != self.root || self.paths.len() != self.instructions.len() {
            return Err("compiled root/path count".into());
        }
        for (i, row) in self.instructions.iter().enumerate() {
            let a = self.advice(i)?;
            if a.siblings.len() != DEPTH {
                return Err("path depth".into());
            }
            let mut h = leaf(&row.fields);
            for (j, v) in a.siblings.iter().enumerate() {
                let v = decode(v)?;
                h = if i >> j & 1 == 0 {
                    node(h, v)
                } else {
                    node(v, h)
                };
            }
            if h != root {
                return Err("compiled path".into());
            }
        }
        Ok(())
    }
    pub fn advice(&self, pc: usize) -> Result<Advice> {
        Ok(Advice {
            fields: self
                .instructions
                .get(pc)
                .ok_or("program counter")?
                .fields
                .clone(),
            siblings: self.paths.get(pc).ok_or("program path")?.clone(),
        })
    }
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ApprovedTable {
    version: String,
    compiled_sha256: String,
    root: String,
}
/// Call only in verifier-owned storage after independent translation validation.
/// This caches an approval; receiving this file from a prover is not approval.
pub fn cache_source(root: &Path) -> Result<()> {
    let code: Compiled = load(root.join("params/program.json"))?;
    code.validate_paths()?;
    let record = ApprovedTable {
        version: "ProofRelay/v7/verifier-owned-source-cache".into(),
        compiled_sha256: hex::encode(Sha256::digest(serde_json::to_vec(&code)?)),
        root: encode(&code.root_value()?),
    };
    use std::io::Write;
    let mut file = std::fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(root.join("approved-source.json"))?;
    file.write_all(&serde_json::to_vec(&record)?)?;
    file.sync_all()?;
    Ok(())
}
pub fn convert(source: &Path, dest: &Path) -> Result<()> {
    let c: Contract = load(source)?;
    if !["ProofRelay/Flow/v1", "ProofRelay/Flow/v2"].contains(&c.version.as_str()) {
        return Err("source version".into());
    }
    let adapter = match c.adapter.as_str() {
        "sum" => 0,
        "minimum" => 1,
        _ => return Err("unsupported private adapter".into()),
    };
    let mut instructions = vec![];
    lower(&c.body, "body", false, adapter, &mut instructions)?;
    let mut quoted = 0u16;
    for row in &instructions {
        if row.fields[KIND] == 0 {
            let bit = 1u16 << row.fields[ROLE];
            if adapter == 1 && (quoted & bit != 0 || row.fields[OPTIONAL] != 0) {
                return Err("minimum candidates must be distinct required roles".into());
            }
            quoted |= bit;
        }
    }
    if c.required_roles & !quoted != 0 || adapter == 1 && c.required_roles != quoted {
        return Err("source required-role coverage".into());
    }
    let digest = hex::encode(Sha256::digest(serde_json::to_vec(&c)?));
    let mut compiled = Compiled {
        version: "ProofRelay/IR/v2".into(),
        context_version: 7,
        coverage_mode: if c.version == "ProofRelay/Flow/v2" {
            crate::selection::AT_LEAST.into()
        } else {
            crate::selection::EXACT.into()
        },
        source_sha256: digest,
        adapter: c.adapter,
        required_roles: c.required_roles,
        root: String::new(),
        instructions,
        paths: vec![],
    };
    let levels = compiled.levels()?;
    compiled.root = encode(&levels[DEPTH][0]);
    compiled.paths = (0..compiled.instructions.len())
        .map(|pc| {
            (0..DEPTH)
                .map(|j| encode(&levels[j][(pc >> j) ^ 1]))
                .collect()
        })
        .collect();
    save(dest, &compiled)
}
pub fn order_commit(e: &serde_json::Value) -> Result<Fr> {
    let root: Fr = decode(e["program_root"].as_str().ok_or("program root")?)?;
    let nonce: Fr = decode(e["program_nonce"].as_str().ok_or("program nonce")?)?;
    let sha = hex::decode(e["source_sha256"].as_str().ok_or("source digest")?)?;
    if sha.len() != 32 {
        return Err("source digest encoding".into());
    }
    let profile = match e["adapter"].as_str() {
        Some("sum") => 0,
        Some("minimum") => 1,
        _ => return Err("adapter identity".into()),
    };
    let mut context = vec![
        Fr::from(ORDER),
        root,
        nonce,
        Fr::from_le_bytes_mod_order(&sha[..16]),
        Fr::from_le_bytes_mod_order(&sha[16..]),
        Fr::from(profile),
    ];
    let mode = crate::selection::mode(e)?;
    match e["program_context_version"].as_u64().unwrap_or(6) {
        6 => {
            if mode {
                return Err("new source goal requires v7 context".into());
            }
        }
        7 => {
            let required = e["required_roles"]
                .as_u64()
                .ok_or("explicit source goal mask")?;
            if required > 65535 {
                return Err("source goal mask range".into());
            }
            context[0] = Fr::from(0x50524f37u64);
            context.extend([Fr::from(u64::from(mode)), Fr::from(required)]);
        }
        _ => return Err("program context version".into()),
    }
    Ok(hash(&context))
}
pub fn validate_profile(e: &serde_json::Value) -> Result<()> {
    let approved = if cfg!(feature = "minimum") {
        "minimum"
    } else {
        "sum"
    };
    if e["adapter"].as_str() != Some(approved) {
        return Err("source adapter differs from approved local proof profile".into());
    }
    Ok(())
}
pub fn check_native(root: Fr, pc: Fr, p: &[Fr], opt: Fr, a: &Advice) -> Result<()> {
    if a.fields.len() != COLS || a.siblings.len() != DEPTH || Fr::from(a.fields[PC]) != pc {
        return Err("source instruction/path".into());
    }
    let i = a.fields[PC];
    if i >= 1 << DEPTH {
        return Err("program counter range".into());
    }
    let mut h = leaf(&a.fields);
    for (j, s) in a.siblings.iter().enumerate() {
        let s = decode(s)?;
        h = if i >> j & 1 == 0 {
            node(h, s)
        } else {
            node(s, h)
        };
    }
    if h != root {
        return Err("source program commitment".into());
    }
    check_descriptor(pc, p, opt, a)
}
pub fn check_descriptor(pc: Fr, p: &[Fr], opt: Fr, a: &Advice) -> Result<()> {
    if a.fields.len() != COLS || Fr::from(a.fields[PC]) != pc {
        return Err("source instruction indexing".into());
    }
    let f = &a.fields;
    let join = p[7] == Fr::from(2);
    if p[3] != Fr::from(f[ROLE])
        || opt != Fr::from(f[OPTIONAL])
        || (!join && p[7] != Fr::from(f[KIND]))
        || join && f[KIND] != 1
        || p[20] != Fr::from(f[SKU])
    {
        return Err("source node type or role".into());
    }
    if p[7] == Fr::zero() {
        let attempt = crate::ledger::num(p[2]);
        if attempt + u64::from(p[0] == Fr::one()) > f[MAX_RETRY] {
            return Err("source retry bound".into());
        }
    }
    if p[0].is_zero() && p[7] == Fr::one() {
        for (k, j) in [12, 13, 14, 15, 16, 17, 21, 22].iter().enumerate() {
            if p[*j] != Fr::from(f[8 + k]) {
                return Err("source branch substitution".into());
            }
        }
    }
    Ok(())
}
pub fn constrain(
    cs: ConstraintSystemRef<Fr>,
    root: &FpVar<Fr>,
    pc: &FpVar<Fr>,
    p: &[FpVar<Fr>],
    opt: &FpVar<Fr>,
    a: &Advice,
) -> std::result::Result<Vec<FpVar<Fr>>, SynthesisError> {
    type V = FpVar<Fr>;
    if a.fields.len() != COLS || a.siblings.len() != DEPTH {
        return Err(SynthesisError::Unsatisfiable);
    }
    let f = a
        .fields
        .iter()
        .map(|n| V::new_witness(cs.clone(), || Ok(Fr::from(*n))))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    f[PC].enforce_equal(pc)?;
    let bits = crate::conservation::bounded_bits(pc, DEPTH)?;
    let mut h = hash_var(
        cs.clone(),
        &[vec![V::constant(Fr::from(LEAF))], f.clone()].concat(),
    )?;
    for j in 0..DEPTH {
        let s = V::new_witness(cs.clone(), || {
            decode::<Fr>(&a.siblings[j]).map_err(|_| SynthesisError::Unsatisfiable)
        })?;
        let l = V::conditionally_select(&bits[j], &s, &h)?;
        let r = V::conditionally_select(&bits[j], &h, &s)?;
        h = hash_var(cs.clone(), &[V::constant(Fr::from(NODE)), l, r])?;
    }
    h.enforce_equal(root)?;
    constrain_fields(&f, pc, p, opt)?;
    Ok(f)
}
/// Checks an already authenticated instruction row. Online callers authenticate
/// a Merkle path; batch conversion obtains the row from its pinned public ROM.
pub fn constrain_fields(
    f: &[FpVar<Fr>],
    pc: &FpVar<Fr>,
    p: &[FpVar<Fr>],
    opt: &FpVar<Fr>,
) -> std::result::Result<(), SynthesisError> {
    type V = FpVar<Fr>;
    if f.len() != COLS {
        return Err(SynthesisError::Unsatisfiable);
    }
    f[PC].enforce_equal(pc)?;
    p[3].enforce_equal(&f[ROLE])?;
    opt.enforce_equal(&f[OPTIONAL])?;
    p[20].enforce_equal(&f[SKU])?;
    let join = p[7].is_eq(&V::constant(Fr::from(2)))?;
    (V::from(join.not()) * (&p[7] - &f[KIND])).enforce_equal(&V::zero())?;
    (V::from(join.clone()) * (&f[KIND] - Fr::one())).enforce_equal(&V::zero())?;
    let worker = p[7].is_eq(&V::zero())?;
    let retry = p[0].is_eq(&V::one())?;
    let gap = &f[MAX_RETRY] - &p[2] - V::from(retry);
    let bounded = V::conditionally_select(&worker, &gap, &V::zero())?;
    crate::conservation::range(&bounded, 2)?;
    let fork = p[0].is_eq(&V::zero())?.and(&p[7].is_eq(&V::one())?)?;
    for (k, j) in [12, 13, 14, 15, 16, 17, 21, 22].iter().enumerate() {
        (V::from(fork.clone()) * (&p[*j] - &f[8 + k])).enforce_equal(&V::zero())?;
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_relations::r1cs::ConstraintSystem;
    fn fixture() -> Compiled {
        load(Path::new(env!("CARGO_MANIFEST_DIR")).join("contracts/two-quotes.ir.json")).unwrap()
    }
    fn inputs(f: &[u64]) -> Vec<Fr> {
        let mut p = vec![Fr::zero(); 26];
        p[3] = Fr::from(f[ROLE]);
        p[7] = Fr::from(f[KIND]);
        p[20] = Fr::from(f[SKU]);
        if f[KIND] == 1 {
            for (k, j) in [12, 13, 14, 15, 16, 17, 21, 22].iter().enumerate() {
                p[*j] = Fr::from(f[8 + k]);
            }
        }
        p
    }
    fn satisfied(root: Fr, pc: Fr, p: Vec<Fr>, opt: Fr, a: &Advice) -> bool {
        let cs = ConstraintSystem::new_ref();
        let r = FpVar::new_witness(cs.clone(), || Ok(root)).unwrap();
        let q = FpVar::new_witness(cs.clone(), || Ok(pc)).unwrap();
        let p = p
            .iter()
            .map(|x| FpVar::new_witness(cs.clone(), || Ok(*x)).unwrap())
            .collect::<Vec<_>>();
        let o = FpVar::new_witness(cs.clone(), || Ok(opt)).unwrap();
        constrain(cs.clone(), &r, &q, &p, &o, a).unwrap();
        cs.is_satisfied().unwrap()
    }
    #[test]
    fn source_lookup_rejects_role_branch_program_counter_and_root_substitution() {
        let c = fixture();
        c.validate_paths().unwrap();
        let a = c.advice(0).unwrap();
        let root = decode(&c.root).unwrap();
        let p = inputs(&a.fields);
        assert!(satisfied(root, Fr::zero(), p.clone(), Fr::zero(), &a));
        for kind in 0..5 {
            let mut x = p.clone();
            let mut rr = root;
            let mut pc = Fr::zero();
            let mut opt = Fr::zero();
            match kind {
                0 => x[14] = Fr::from(3),
                1 => x[17] = Fr::one(),
                2 => pc = Fr::one(),
                3 => rr += Fr::one(),
                _ => opt = Fr::one(),
            };
            assert!(!satisfied(rr, pc, x, opt, &a));
        }
    }
    #[test]
    fn compiled_retry_bound_is_stricter_than_the_local_adapter_bound() {
        let c = fixture();
        let a = c.advice(1).unwrap();
        let root = decode(&c.root).unwrap();
        let mut p = inputs(&a.fields);
        p[2] = Fr::from(2);
        assert!(satisfied(root, Fr::one(), p.clone(), Fr::zero(), &a));
        p[0] = Fr::one();
        assert!(!satisfied(root, Fr::one(), p.clone(), Fr::zero(), &a));
        p[0] = Fr::zero();
        p[2] = Fr::from(3);
        assert!(!satisfied(root, Fr::one(), p, Fr::zero(), &a));
    }
    #[test]
    fn source_adapter_must_match_approved_local_profile() {
        let yes = if cfg!(feature = "minimum") {
            "minimum"
        } else {
            "sum"
        };
        let no = if cfg!(feature = "minimum") {
            "sum"
        } else {
            "minimum"
        };
        assert!(validate_profile(&serde_json::json!({"adapter":yes})).is_ok());
        assert!(validate_profile(&serde_json::json!({"adapter":no})).is_err());
    }
    #[test]
    fn goal_mode_and_required_mask_are_authenticated_in_new_context() {
        let c = fixture();
        let e = serde_json::json!({"program_root":c.root,"program_nonce":encode(&Fr::from(7)),"source_sha256":c.source_sha256,"adapter":"sum","program_context_version":7,"coverage_mode":"at_least","required_roles":2});
        let base = order_commit(&e).unwrap();
        let mut other = e.clone();
        other["required_roles"] = 6.into();
        assert_ne!(base, order_commit(&other).unwrap());
        other = e.clone();
        other["coverage_mode"] = "exact_once".into();
        assert_ne!(base, order_commit(&other).unwrap());
        other = e;
        other["program_context_version"] = 6.into();
        assert!(order_commit(&other).is_err());
    }
    #[test]
    fn source_context_retargeting_changes_signed_order() {
        let c = fixture();
        let mut e = serde_json::json!({"program_root":c.root,"program_nonce":encode(&Fr::from(7)),"source_sha256":c.source_sha256,"adapter":"sum"});
        let order = order_commit(&e).unwrap();
        e["program_root"] = encode(&Fr::from(1)).into();
        assert_ne!(order_commit(&e).unwrap(), order);
    }
}
