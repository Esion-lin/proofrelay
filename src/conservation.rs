//! Linear obligations: authenticated by a late-challenge multiset check.
//! Each token has a unique creation time. Reads must precede the current write
//! epoch. Completeness is checked only at the terminal drain, after challenge.
use crate::{
    crypto::*,
    local::Packet,
    relation::{Challenges, ALPHA, GAMMA, READ_PRODUCT, WRITE_PRODUCT},
    Result,
};
use ark_bn254::Fr;
use ark_ff::{BigInteger, Field, One, PrimeField, Zero};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    select::CondSelectGadget,
    R1CSVar, ToBitsGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
const ST: usize = 0;
const ATT: usize = 1;
const ROLE: usize = 2;
const KIND: usize = 3;
const PARENT: usize = 4;
const S0: usize = 5;
const S1: usize = 6;
const OPT: usize = 7;
const SEED: usize = 8;
const OUT: usize = 9;
const SKU: usize = 10;
const CHILD: usize = 11;
pub const PROGRAM_PC: usize = 12;
pub const FIELDS: usize = 13;
pub const ROW: usize = 15;
#[derive(Clone, Serialize, Deserialize, Debug)]
#[serde(deny_unknown_fields)]
pub struct Token {
    pub id: u64,
    pub created: u64,
    pub record: Vec<String>,
}
impl Token {
    fn zero() -> Self {
        Self {
            id: 0,
            created: 0,
            record: vec![encode(&Fr::zero()); FIELDS],
        }
    }
    pub(crate) fn fields(&self) -> Result<Vec<Fr>> {
        if self.record.len() != FIELDS {
            return Err("token width".into());
        }
        Ok([
            vec![Fr::from(self.id), Fr::from(self.created)],
            self.record
                .iter()
                .map(|s| decode(s))
                .collect::<Result<Vec<Fr>>>()?,
        ]
        .concat())
    }
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Advice {
    pub inputs: Vec<Token>,
    pub program: crate::program::Advice,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct Machine {
    pub live: BTreeMap<u64, Token>,
    pub program: Option<crate::program::Compiled>,
    #[serde(skip)]
    validated_root: Option<Fr>,
    #[serde(skip)]
    pub omit_native_source_checks: bool,
}
fn initial_token(e: &serde_json::Value) -> Result<Token> {
    let mut r = vec![Fr::zero(); FIELDS];
    r[ST] = Fr::one();
    r[ROLE] = Fr::from(e["root_role"].as_u64().unwrap_or(0));
    r[KIND] = Fr::from(e["root_kind"].as_u64().unwrap_or(1));
    r[SKU] = Fr::from(e["root_sku"].as_u64().unwrap_or(0));
    r[SEED] = decode(e["budget"].as_str().ok_or("budget")?)?;
    Ok(Token {
        id: 1,
        created: 0,
        record: r.iter().map(encode).collect(),
    })
}
pub fn fingerprint(row: &[Fr], a: Fr, g: Fr) -> Fr {
    let mut p = Fr::one();
    let mut h = g;
    for x in row {
        h += p * x;
        p *= a;
    }
    h
}
pub fn initial(e: &serde_json::Value, c: Challenges) -> Result<(Machine, Vec<Fr>, Fr)> {
    let token = initial_token(e)?;
    let write = fingerprint(&token.fields()?, c.alpha, c.gamma);
    let mut live = BTreeMap::new();
    live.insert(1, token);
    let mut z = vec![Fr::zero(); 10];
    z[1] = Fr::one();
    z[2] = Fr::from(2);
    z[3] = Fr::one();
    for (i, k) in [
        (4, "session"),
        (5, "policy"),
        (6, "order"),
        (7, "budget"),
        (8, "registry"),
    ] {
        z[i] = decode(e[k].as_str().ok_or("context")?)?;
    }
    Ok((
        Machine {
            live,
            program: None,
            validated_root: None,
            omit_native_source_checks: false,
        },
        z,
        write,
    ))
}
impl Machine {
    /// Native clients can authenticate the full immutable instruction table once.
    /// This optimization does not change the R1CS relation or trust advice files.
    pub fn cache_program(&mut self, root: Fr) -> Result<()> {
        self.cache_program_with_approval(root, None)
    }
    pub fn cache_program_with_approval(
        &mut self,
        root: Fr,
        approval: Option<&std::path::Path>,
    ) -> Result<()> {
        self.program
            .as_ref()
            .ok_or("compiled program")?
            .authenticate_table(root, approval)?;
        self.validated_root = Some(root);
        Ok(())
    }
    pub fn step(&mut self, z: &[Fr], p: &Packet) -> Result<(Vec<Fr>, Advice, Vec<Fr>)> {
        let x = p.inputs()?;
        let n = |i: usize| crate::ledger::num(x[i]);
        let id = n(1);
        let op = n(0);
        let kind = n(7);
        let t = self
            .live
            .get(&id)
            .ok_or("consumed or nonexistent task")?
            .clone();
        let tr = t
            .record
            .iter()
            .map(|s| decode::<Fr>(s))
            .collect::<Result<Vec<_>>>()?;
        if tr[ST] != Fr::one()
            || tr[ATT] != x[2]
            || tr[ROLE] != x[3]
            || tr[KIND] != x[7]
            || tr[SKU] != x[20]
        {
            return Err("task state or identity mismatch".into());
        }
        for (i, bits) in [(0, 2), (1, 16), (2, 2), (3, 4), (7, 2), (20, 2)] {
            let v = n(i);
            if Fr::from(v) != x[i] || v >= (1u64 << bits) {
                return Err("integer domain".into());
            }
        }
        if op > 2 || kind > 2 || id == 0 {
            return Err("operation domain".into());
        }
        check_native_transition(z, &x, &tr, &self.live)?;
        let prog = self
            .program
            .as_ref()
            .ok_or("compiled source program required")?;
        let program = prog.advice(crate::ledger::num(tr[PROGRAM_PC]) as usize)?;
        if self.omit_native_source_checks {
        } else if self.validated_root == Some(z[crate::relation::PROGRAM_ROOT]) {
            crate::program::check_descriptor(tr[PROGRAM_PC], &x, tr[OPT], &program)?;
        } else {
            crate::program::check_native(
                z[crate::relation::PROGRAM_ROOT],
                tr[PROGRAM_PC],
                &x,
                tr[OPT],
                &program,
            )?;
        }
        let mut inputs = vec![t.clone()];
        let join = op == 0 && kind == 2;
        let fork = op == 0 && kind == 1;
        if join {
            for key in [S0, S1, PARENT] {
                inputs.push(
                    self.live
                        .get(&crate::ledger::num(tr[key]))
                        .ok_or("missing join input")?
                        .clone(),
                );
            }
        }
        while inputs.len() < 4 {
            inputs.push(Token::zero());
        }
        let time = crate::ledger::num(z[0])
            .checked_add(1)
            .and_then(|n| n.checked_mul(4))
            .ok_or("clock overflow")?;
        let mut outputs = vec![];
        let mut task = tr.clone();
        if fork {
            task[ST] = Fr::from(2);
            task[SEED] = x[11];
            task[OUT] = Fr::zero();
            task[CHILD] = z[2];
        } else if op == 1 {
            task[ATT] += Fr::one();
        } else {
            task[ST] = Fr::from(if op == 2 { 4 } else { 3 });
            task[OUT] = x[11];
        }
        let mut outid = id;
        if join {
            outid = inputs[3].id;
            task = inputs[3]
                .record
                .iter()
                .map(|s| decode(s))
                .collect::<Result<Vec<_>>>()?;
            task[ST] = Fr::from(3);
            task[OUT] = x[11];
        }
        let settle = (op == 0 && kind == 0 && id == 1) || (join && outid == 1);
        if !settle {
            outputs.push(Token {
                id: outid,
                created: time,
                record: task.iter().map(encode).collect(),
            });
        }
        if fork {
            for k in 0..3 {
                let mut row = vec![Fr::zero(); FIELDS];
                row[ST] = Fr::one();
                row[PARENT] = x[1];
                if k < 2 {
                    row[ROLE] = x[14 + k];
                    row[KIND] = x[12 + k];
                    row[OPT] = x[16 + k];
                    row[S0] = x[1];
                    row[SKU] = x[21 + k];
                    row[SEED] = x[11];
                    row[PROGRAM_PC] = Fr::from(program.fields[crate::program::LEFT + k]);
                } else {
                    row[ROLE] = tr[ROLE];
                    row[KIND] = Fr::from(2);
                    row[S0] = z[2];
                    row[S1] = z[2] + Fr::one();
                    row[PROGRAM_PC] = tr[PROGRAM_PC];
                }
                outputs.push(Token {
                    id: crate::ledger::num(z[2]) + k as u64,
                    created: time + 1 + k as u64,
                    record: row.iter().map(encode).collect(),
                });
            }
        }
        let mut next = z[..10].to_vec();
        next[0] += Fr::one();
        let consumed = if join { 4 } else { 1 };
        next[1] += Fr::from(outputs.len() as u64);
        next[1] -= Fr::from(consumed);
        if fork {
            next[2] += Fr::from(3);
            next[3] += Fr::from(3);
        } else if join {
            next[3] -= Fr::from(2);
        } else if op == 0 || op == 2 {
            next[3] -= Fr::one();
        }
        if settle {
            next[9] = x[11];
        }
        for token in inputs.iter().take(consumed as usize) {
            self.live.remove(&token.id).ok_or("double input")?;
        }
        for token in &outputs {
            if self.live.insert(token.id, token.clone()).is_some() {
                return Err("duplicate live output".into());
            }
        }
        let mut products = vec![z[READ_PRODUCT], z[WRITE_PRODUCT]];
        for token in inputs.iter().take(consumed as usize) {
            products[0] *= fingerprint(&token.fields()?, z[ALPHA], z[GAMMA]);
        }
        for token in &outputs {
            products[1] *= fingerprint(&token.fields()?, z[ALPHA], z[GAMMA]);
        }
        Ok((next, Advice { inputs, program }, products))
    }
}
/// Direct-map validation of the same typed transition. No Merkle task table or
/// second copy of the obligation state is needed by a native replay client.
fn check_native_transition(
    z: &[Fr],
    p: &[Fr],
    t: &[Fr],
    live: &BTreeMap<u64, Token>,
) -> Result<()> {
    let n = |i: usize| crate::ledger::num(p[i]);
    let op = n(0);
    let id = n(1);
    let kind = n(7);
    for (i, j) in [(4, 4), (5, 5), (6, 6), (18, 7), (19, 8)] {
        if p[i] != z[j] {
            return Err("pinned context".into());
        }
    }
    if op == 1 && (kind != 0 || n(2) == 3) || op == 2 && (kind != 0 || t[OPT] != Fr::one()) {
        return Err("retry/cancel authorization".into());
    }
    let record = |id: Fr| -> Result<Vec<Fr>> {
        live.get(&crate::ledger::num(id))
            .ok_or("missing live reference")?
            .record
            .iter()
            .map(|s| decode(s))
            .collect()
    };
    if kind != 2 {
        if p[8] != t[SEED] || p[9] != Fr::zero() || t[S1] != Fr::zero() {
            return Err("unary input lineage".into());
        }
        if id == 1 && (t[PARENT] != Fr::zero() || t[S0] != Fr::zero()) {
            return Err("root lineage".into());
        }
    } else {
        let parent = record(t[PARENT])?;
        if op != 0
            || parent[ST] != Fr::from(2)
            || parent[KIND] != Fr::one()
            || p[1] != parent[CHILD] + Fr::from(2)
            || t[S0] != parent[CHILD]
            || t[S1] != parent[CHILD] + Fr::one()
            || t[ROLE] != parent[ROLE]
            || t[PROGRAM_PC] != parent[PROGRAM_PC]
        {
            return Err("join provenance".into());
        }
        for (si, ci) in [(S0, 8), (S1, 9)] {
            let child = record(t[si])?;
            if !(child[ST] == Fr::from(3) || child[ST] == Fr::from(4) && child[OPT] == Fr::one())
                || child[OUT] != p[ci]
                || child[PARENT] != t[PARENT]
            {
                return Err("join completion".into());
            }
        }
    }
    let spawn = op == 0 && kind == 1;
    for (i, bits) in [
        (12, 1),
        (13, 1),
        (14, 4),
        (15, 4),
        (16, 1),
        (17, 1),
        (21, 2),
        (22, 2),
    ] {
        if Fr::from(n(i)) != p[i] || n(i) >= (1 << bits) || !spawn && p[i] != Fr::zero() {
            return Err("child manifest".into());
        }
    }
    if spawn
        && (p[16] != Fr::zero()
            || n(12) == 1 && n(21) != 0
            || n(13) == 1 && n(22) != 0
            || crate::ledger::num(z[2]) + 2 >= 65536)
    {
        return Err("fork capacity or type".into());
    }
    Ok(())
}
type V = FpVar<Fr>;
type B = Boolean<Fr>;
type SR<T> = std::result::Result<T, SynthesisError>;
pub fn bounded_bits(x: &V, n: usize) -> SR<Vec<B>> {
    let bits = (0..n)
        .map(|i| B::new_witness(x.cs(), || Ok(x.value()?.into_bigint().get_bit(i))))
        .collect::<SR<Vec<_>>>()?;
    B::le_bits_to_fp_var(&bits)?.enforce_equal(x)?;
    Ok(bits)
}
#[cfg(not(feature = "legacy-range"))]
pub fn range(x: &V, n: usize) -> SR<()> {
    bounded_bits(x, n).map(|_| ())
}
#[cfg(feature = "legacy-range")]
pub fn range(x: &V, n: usize) -> SR<()> {
    for b in &x.to_bits_le()?[n..] {
        b.enforce_equal(&B::FALSE)?;
    }
    Ok(())
}
fn eq(x: &V, n: u64) -> SR<B> {
    x.is_eq(&V::constant(Fr::from(n)))
}
fn gate(b: &B, x: &V, y: &V) -> SR<()> {
    (V::from(b.clone()) * (x - y)).enforce_equal(&V::zero())
}
fn assert_when(b: &B, p: &B) -> SR<()> {
    b.and(&p.not())?.enforce_equal(&B::FALSE)
}
fn choose(b: &B, x: &[V], y: &[V]) -> SR<Vec<V>> {
    x.iter()
        .zip(y)
        .map(|(a, c)| V::conditionally_select(b, a, c))
        .collect()
}
fn fp(row: &[V], a: &V, g: &V) -> SR<V> {
    let mut p = V::one();
    let mut h = g.clone();
    for x in row {
        h += &p * x;
        p *= a;
    }
    Ok(h)
}
// Return exactly the token rows that are committed into the sequence digest.
pub fn constrain(
    cs: ConstraintSystemRef<Fr>,
    z: &[V],
    out: &[V],
    p: &[V],
    advice: &Advice,
) -> SR<Vec<V>> {
    if advice.inputs.len() != 4 {
        return Err(SynthesisError::Unsatisfiable);
    }
    let zero = V::zero();
    let one = V::one();
    let empty = vec![zero.clone(); FIELDS];
    let emptyrow = vec![zero.clone(); ROW];
    for j in [0, 1, 2, 3] {
        range(&z[j], 64)?;
        range(&out[j], 64)?;
    }
    range(&z[2], 16)?;
    range(&out[2], 16)?;
    let call = eq(&p[0], 0)?;
    let retry = eq(&p[0], 1)?;
    let cancel = eq(&p[0], 2)?;
    (V::from(call.clone()) + V::from(retry.clone()) + V::from(cancel.clone()))
        .enforce_equal(&one)?;
    let worker = eq(&p[7], 0)?;
    let fork = eq(&p[7], 1)?;
    let join = eq(&p[7], 2)?;
    (V::from(worker.clone()) + V::from(fork.clone()) + V::from(join.clone()))
        .enforce_equal(&one)?;
    assert_when(&retry, &worker)?;
    assert_when(&cancel, &worker)?;
    let spawning = call.and(&fork)?;
    let joining = call.and(&join)?;
    let completing = call.and(&worker)?;
    for (i, j) in [(4, 4), (5, 5), (6, 6), (18, 7), (19, 8)] {
        p[i].enforce_equal(&z[j])?;
    }
    range(&p[1], 16)?;
    eq(&p[1], 0)?.enforce_equal(&B::FALSE)?;
    range(&p[2], 2)?;
    range(&p[3], 4)?;
    range(&p[20], 2)?;
    let clock = (&z[0] + Fr::one()) * Fr::from(4);
    range(&clock, 64)?;
    let mut rows = vec![];
    for (i, token) in advice.inputs.iter().enumerate() {
        let vals = token.fields().map_err(|_| SynthesisError::Unsatisfiable)?;
        let row = vals
            .iter()
            .map(|v| V::new_witness(cs.clone(), || Ok(*v)))
            .collect::<SR<Vec<_>>>()?;
        let active = if i == 0 { B::TRUE } else { joining.clone() };
        for v in &row {
            gate(&active.not(), v, &zero)?;
        }
        range(&row[1], 64)?;
        range(&(&clock - &row[1] - Fr::one()), 64)?;
        rows.push(row);
    }
    rows[0][0].enforce_equal(&p[1])?;
    let t = &rows[0][2..];
    let a = &rows[1][2..];
    let b = &rows[2][2..];
    let parent = &rows[3][2..];
    let instruction = crate::program::constrain(
        cs.clone(),
        &z[crate::relation::PROGRAM_ROOT],
        &t[PROGRAM_PC],
        p,
        &t[OPT],
        &advice.program,
    )?;
    t[ST].enforce_equal(&one)?;
    for (i, j) in [(ATT, 2), (ROLE, 3), (KIND, 7), (SKU, 20)] {
        t[i].enforce_equal(&p[j])?;
    }
    gate(&cancel, &t[OPT], &one)?;
    let root = eq(&p[1], 1)?;
    let regular = join.not();
    gate(&regular, &p[8], &t[SEED])?;
    gate(&regular, &p[9], &zero)?;
    gate(&regular, &t[S1], &zero)?;
    gate(&root.and(&regular)?, &t[PARENT], &zero)?;
    gate(&root.and(&regular)?, &t[S0], &zero)?;
    for (r, c) in [(a, &p[8]), (b, &p[9])] {
        assert_when(&joining, &eq(&r[ST], 3)?.or(&eq(&r[ST], 4)?)?)?;
        gate(&joining, &r[OUT], c)?;
        gate(&joining, &r[PARENT], &t[PARENT])?;
        gate(&joining.and(&eq(&r[ST], 4)?)?, &r[OPT], &one)?;
    }
    gate(&joining, &rows[1][0], &t[S0])?;
    gate(&joining, &rows[2][0], &t[S1])?;
    gate(&joining, &rows[3][0], &t[PARENT])?;
    gate(&joining, &parent[ST], &V::constant(Fr::from(2)))?;
    gate(&joining, &parent[KIND], &one)?;
    gate(&joining, &p[1], &(&parent[CHILD] + Fr::from(2)))?;
    gate(&joining, &t[S0], &parent[CHILD])?;
    gate(&joining, &t[S1], &(&parent[CHILD] + Fr::one()))?;
    gate(&joining, &t[ROLE], &parent[ROLE])?;
    gate(&joining, &t[PROGRAM_PC], &parent[PROGRAM_PC])?;
    for (i, n) in [
        (12, 1),
        (13, 1),
        (14, 4),
        (15, 4),
        (16, 1),
        (17, 1),
        (21, 2),
        (22, 2),
    ] {
        range(&p[i], n)?;
        gate(&spawning.not(), &p[i], &zero)?;
    }
    gate(&spawning, &p[16], &zero)?;
    for (i, j) in [(12, 21), (13, 22)] {
        gate(&spawning.and(&eq(&p[i], 1)?)?, &p[j], &zero)?;
    }
    let mut task = t.to_vec();
    task[ST] = V::from(call.clone()) * (V::constant(Fr::from(3)) - V::from(fork.clone()))
        + V::from(retry.clone())
        + V::from(cancel.clone()) * Fr::from(4);
    task[ATT] = &t[ATT] + V::from(retry);
    range(&task[ATT], 2)?;
    task[SEED] = V::conditionally_select(&spawning, &p[11], &t[SEED])?;
    task[OUT] = V::conditionally_select(
        &spawning,
        &zero,
        &V::conditionally_select(&eq(&p[0], 1)?, &t[OUT], &p[11])?,
    )?;
    task[CHILD] = V::conditionally_select(&spawning, &z[2], &t[CHILD])?;
    let mut np = parent.to_vec();
    np[ST] = V::constant(Fr::from(3));
    np[OUT] = p[11].clone();
    let settle = completing
        .and(&root)?
        .or(&joining.and(&eq(&t[PARENT], 1)?)?)?;
    let first = choose(&joining, &np, &task)?;
    let firstid = V::conditionally_select(&joining, &t[PARENT], &p[1])?;
    let mut produced = vec![(settle.not(), [vec![firstid, clock.clone()], first].concat())];
    for k in 0..3 {
        let mut child = empty.clone();
        child[ST] = one.clone();
        child[PARENT] = p[1].clone();
        if k < 2 {
            child[ROLE] = p[14 + k].clone();
            child[KIND] = p[12 + k].clone();
            child[OPT] = p[16 + k].clone();
            child[S0] = p[1].clone();
            child[SKU] = p[21 + k].clone();
            child[SEED] = p[11].clone();
            child[PROGRAM_PC] = instruction[crate::program::LEFT + k].clone();
        } else {
            child[ROLE] = t[ROLE].clone();
            child[KIND] = V::constant(Fr::from(2));
            child[S0] = z[2].clone();
            child[S1] = &z[2] + Fr::one();
            child[PROGRAM_PC] = t[PROGRAM_PC].clone();
        }
        produced.push((
            spawning.clone(),
            [
                vec![&z[2] + Fr::from(k as u64), &clock + Fr::from(k as u64 + 1)],
                child,
            ]
            .concat(),
        ));
    }
    let mut reads = z[READ_PRODUCT].clone();
    let mut writes = z[WRITE_PRODUCT].clone();
    for (i, row) in rows.iter().enumerate() {
        let active = if i == 0 { B::TRUE } else { joining.clone() };
        reads *= V::conditionally_select(&active, &fp(row, &z[ALPHA], &z[GAMMA])?, &one)?;
    }
    for (active, row) in &produced {
        writes *= V::conditionally_select(active, &fp(row, &z[ALPHA], &z[GAMMA])?, &one)?;
    }
    out[READ_PRODUCT].enforce_equal(&reads)?;
    out[WRITE_PRODUCT].enforce_equal(&writes)?;
    let mut next = z[..10].to_vec();
    next[0] = &z[0] + Fr::one();
    next[1] = &z[1] + V::from(spawning.clone()) * Fr::from(3)
        - V::from(joining.clone()) * Fr::from(3)
        - V::from(settle.clone());
    next[2] = &z[2] + V::from(spawning.clone()) * Fr::from(3);
    next[3] = &z[3] + V::from(spawning) * Fr::from(3)
        - V::from(completing)
        - V::from(joining) * Fr::from(2)
        - V::from(cancel);
    next[9] = V::conditionally_select(&settle, &p[11], &z[9])?;
    for (a, b) in next.iter().zip(&out[..10]) {
        a.enforce_equal(b)?;
    }
    let _ = emptyrow;
    Ok(rows.into_iter().flatten().collect())
}

#[cfg(all(test, not(feature = "minimum")))]
include!("conservation_tests.rs");
