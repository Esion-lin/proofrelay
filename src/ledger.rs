//! Authenticated dynamic obligations. All branch/update choices are constrained.
use crate::{crypto::*, local::Packet, relation::hash_fold, Result};
use ark_bn254::Fr;
use ark_ff::{One, PrimeField, Zero};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    select::CondSelectGadget,
    ToBitsGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;
pub const DEPTH: usize = 16;
pub const FIELDS: usize = 12;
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
fn zeros() -> Vec<Fr> {
    vec![Fr::zero(); FIELDS]
}
pub fn num(v: Fr) -> u64 {
    v.into_bigint().as_ref()[0]
}
fn leaf(index: u64, r: &[Fr]) -> Fr {
    if r[ST].is_zero() {
        return defaults()[0];
    }
    hash_fold(&[vec![Fr::from(0x544c4541u64), Fr::from(index)], r.to_vec()].concat())
}
fn node(a: Fr, b: Fr) -> Fr {
    hash_fold(&[Fr::from(0x544e4f44u64), a, b])
}
#[derive(Clone, Serialize, Deserialize)]
pub struct Tree {
    pub leaves: BTreeMap<u64, Vec<String>>,
    #[serde(skip)]
    cache: RefCell<Option<BTreeMap<(usize, u64), Fr>>>,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct PathProof {
    pub index: u64,
    pub record: Vec<String>,
    pub siblings: Vec<String>,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct Update {
    pub before: PathProof,
    pub after: Vec<String>,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct LedgerAdvice {
    pub reads: Vec<PathProof>,
    pub updates: Vec<Update>,
}
fn defaults() -> &'static Vec<Fr> {
    static D: OnceLock<Vec<Fr>> = OnceLock::new();
    D.get_or_init(|| {
        let mut d = vec![hash_fold(&[Fr::from(0x454d5054u64)])];
        for h in 0..DEPTH {
            d.push(node(d[h], d[h]))
        }
        d
    })
}
impl Tree {
    pub fn initial(e: &serde_json::Value) -> Result<Self> {
        let mut t = Self {
            leaves: BTreeMap::new(),
            cache: RefCell::new(None),
        };
        let mut r = zeros();
        r[ST] = Fr::one();
        r[ROLE] = Fr::from(e["root_role"].as_u64().unwrap_or(0));
        r[KIND] = Fr::from(e["root_kind"].as_u64().unwrap_or(1));
        r[SKU] = Fr::from(e["root_sku"].as_u64().unwrap_or(0));
        r[SEED] = crate::relation::embed(decode::<Fr>(e["budget"].as_str().ok_or("budget")?)?);
        t.set(1, &r);
        Ok(t)
    }
    pub fn record(&self, i: u64) -> Result<Vec<Fr>> {
        if i >= 1u64 << DEPTH {
            return Err("task capacity".into());
        }
        if let Some(r) = self.leaves.get(&i) {
            r.iter().map(|s| decode(s)).collect()
        } else {
            Ok(zeros())
        }
    }
    pub fn set(&mut self, i: u64, r: &[Fr]) {
        if r[ST].is_zero() {
            self.leaves.remove(&i);
        } else {
            self.leaves.insert(i, r.iter().map(encode).collect());
        }
        if let Some(c) = self.cache.borrow_mut().as_mut() {
            let mut j = i;
            let mut h = leaf(i, r);
            c.insert((0, j), h);
            for level in 0..DEPTH {
                let sibling = *c.get(&(level, j ^ 1)).unwrap_or(&defaults()[level]);
                h = if j & 1 == 0 {
                    node(h, sibling)
                } else {
                    node(sibling, h)
                };
                j >>= 1;
                c.insert((level + 1, j), h);
            }
        }
    }
    fn ensure(&self) -> Result<()> {
        if self.cache.borrow().is_some() {
            return Ok(());
        }
        let mut c = BTreeMap::new();
        for (i, r) in &self.leaves {
            let v = r.iter().map(|s| decode(s)).collect::<Result<Vec<Fr>>>()?;
            c.insert((0, *i), leaf(*i, &v));
        }
        for h in 0..DEPTH {
            let parents: BTreeSet<u64> = c
                .keys()
                .filter(|(l, _)| *l == h)
                .map(|(_, j)| j >> 1)
                .collect();
            for j in parents {
                let a = *c.get(&(h, 2 * j)).unwrap_or(&defaults()[h]);
                let b = *c.get(&(h, 2 * j + 1)).unwrap_or(&defaults()[h]);
                c.insert((h + 1, j), node(a, b));
            }
        }
        *self.cache.borrow_mut() = Some(c);
        Ok(())
    }
    pub fn root(&self) -> Result<Fr> {
        self.ensure()?;
        Ok(*self
            .cache
            .borrow()
            .as_ref()
            .unwrap()
            .get(&(DEPTH, 0))
            .unwrap_or(&defaults()[DEPTH]))
    }
    pub fn path(&self, i: u64) -> Result<PathProof> {
        self.ensure()?;
        Ok(PathProof {
            index: i,
            record: self.record(i)?.iter().map(encode).collect(),
            siblings: (0..DEPTH)
                .map(|h| {
                    encode(
                        self.cache
                            .borrow()
                            .as_ref()
                            .unwrap()
                            .get(&(h, (i >> h) ^ 1))
                            .unwrap_or(&defaults()[h]),
                    )
                })
                .collect(),
        })
    }
    fn write(&mut self, i: u64, r: Vec<Fr>, proofs: bool) -> Result<Update> {
        let before = if proofs {
            self.path(i)?
        } else {
            PathProof {
                index: i,
                record: vec![],
                siblings: vec![],
            }
        };
        self.set(i, &r);
        Ok(Update {
            before,
            after: r.iter().map(encode).collect(),
        })
    }
}
pub fn initial_meta(e: &serde_json::Value, t: &Tree) -> Result<Vec<Fr>> {
    let mut z = vec![Fr::zero(); 10];
    z[1] = t.root()?;
    z[2] = Fr::from(2);
    z[3] = Fr::one();
    for (i, k) in [
        (4, "session"),
        (5, "policy"),
        (6, "order"),
        (7, "budget"),
        (8, "registry"),
    ] {
        z[i] = crate::relation::embed(decode::<Fr>(e[k].as_str().ok_or("context")?)?)
    }
    Ok(z)
}
pub fn advance(z: &[Fr], packet: &Packet, tree: &mut Tree) -> Result<(Vec<Fr>, LedgerAdvice)> {
    advance_impl(z, packet, tree, true)
}
pub fn advance_fast(z: &[Fr], packet: &Packet, tree: &mut Tree) -> Result<(Vec<Fr>, LedgerAdvice)> {
    *tree.cache.borrow_mut() = None;
    advance_impl(z, packet, tree, false)
}
fn advance_impl(
    z: &[Fr],
    packet: &Packet,
    tree: &mut Tree,
    proofs: bool,
) -> Result<(Vec<Fr>, LedgerAdvice)> {
    let p: Vec<Fr> = packet
        .inputs()?
        .into_iter()
        .map(crate::relation::embed)
        .collect();
    let id = num(p[1]);
    let old = tree.record(id)?;
    let op = num(p[0]);
    let kind = num(p[7]);
    let mut next = old.clone();
    let mut meta = z.to_vec();
    let mut reads = if proofs {
        vec![
            tree.path(id)?,
            tree.path(num(old[S0]))?,
            tree.path(num(old[S1]))?,
            tree.path(num(old[PARENT]))?,
        ]
    } else {
        vec![]
    };
    let fork = op == 0 && kind == 1;
    let join = op == 0 && kind == 2;
    let worker = op == 0 && kind == 0;
    next[ST] = Fr::from(if op == 1 {
        1
    } else if op == 2 {
        4
    } else if fork {
        2
    } else {
        3
    });
    if op == 1 {
        next[ATT] += Fr::one()
    } else if fork {
        next[SEED] = p[11];
        next[OUT] = Fr::zero();
        next[CHILD] = z[2]
    } else {
        next[OUT] = p[11]
    }
    let mut updates = vec![tree.write(id, next, proofs)?];
    let first = num(z[2]);
    for j in 0..3 {
        let (i, r) = if fork {
            if first + 2 >= 1 << DEPTH {
                return Err("task capacity exhausted".into());
            }
            let mut r = zeros();
            r[ST] = Fr::one();
            r[PARENT] = p[1];
            if j < 2 {
                r[ROLE] = p[14 + j];
                r[KIND] = p[12 + j];
                r[OPT] = p[16 + j];
                r[S0] = p[1];
                r[SKU] = p[21 + j]
            } else {
                r[ROLE] = old[ROLE];
                r[KIND] = Fr::from(2);
                r[S0] = z[2];
                r[S1] = z[2] + Fr::one()
            }
            (first + j as u64, r)
        } else if join && j == 0 {
            let pid = num(old[PARENT]);
            let mut r = tree.record(pid)?;
            r[ST] = Fr::from(3);
            r[OUT] = p[11];
            (pid, r)
        } else {
            (0, tree.record(0)?)
        };
        updates.push(tree.write(i, r, proofs)?);
    }
    meta[0] += Fr::one();
    meta[1] = if proofs { tree.root()? } else { Fr::zero() };
    if fork {
        meta[2] += Fr::from(3);
        meta[3] += Fr::from(3)
    } else if worker || op == 2 {
        meta[3] -= Fr::one()
    } else if join {
        meta[3] -= Fr::from(2)
    }
    if worker && id == 1 || join && num(old[PARENT]) == 1 {
        meta[9] = p[11]
    }
    Ok((
        meta,
        LedgerAdvice {
            reads: std::mem::take(&mut reads),
            updates,
        },
    ))
}
type V = FpVar<Fr>;
type B = Boolean<Fr>;
type SR<T> = std::result::Result<T, SynthesisError>;
fn val(cs: ConstraintSystemRef<Fr>, s: &str) -> SR<V> {
    V::new_witness(cs, || {
        decode::<Fr>(s).map_err(|_| SynthesisError::AssignmentMissing)
    })
}
fn range(x: &V, n: usize) -> SR<()> {
    for b in &x.to_bits_le()?[n..] {
        b.enforce_equal(&B::FALSE)?
    }
    Ok(())
}
fn gate(b: &B, a: &V, c: &V) -> SR<()> {
    (V::from(b.clone()) * (a - c)).enforce_equal(&V::constant(Fr::zero()))
}
fn eq(x: &V, n: u64) -> SR<B> {
    x.is_eq(&V::constant(Fr::from(n)))
}
fn assert_when(b: &B, v: &B) -> SR<()> {
    b.and(&v.not())?.enforce_equal(&B::FALSE)
}
fn hashleaf(cs: ConstraintSystemRef<Fr>, idx: &V, record: &[V]) -> SR<V> {
    let empty = eq(&record[ST], 0)?;
    for v in record {
        gate(&empty, v, &V::constant(Fr::zero()))?
    }
    let actual = crate::relation::hash_fold_var(
        cs,
        &[
            vec![V::constant(Fr::from(0x544c4541u64)), idx.clone()],
            record.to_vec(),
        ]
        .concat(),
    )?;
    V::conditionally_select(&empty, &V::constant(defaults()[0]), &actual)
}
fn pathroot(cs: ConstraintSystemRef<Fr>, index: &V, r: &[V], siblings: &[V]) -> SR<V> {
    let bits = index.to_bits_le()?;
    for b in &bits[DEPTH..] {
        b.enforce_equal(&B::FALSE)?
    }
    let mut h = hashleaf(cs.clone(), index, r)?;
    for j in 0..DEPTH {
        let a = V::conditionally_select(&bits[j], &siblings[j], &h)?;
        let b = V::conditionally_select(&bits[j], &h, &siblings[j])?;
        h = crate::relation::hash_fold_var(
            cs.clone(),
            &[V::constant(Fr::from(0x544e4f44u64)), a, b],
        )?
    }
    Ok(h)
}
fn alloc_path(cs: ConstraintSystemRef<Fr>, p: &PathProof) -> SR<(V, Vec<V>, Vec<V>)> {
    if p.record.len() != FIELDS || p.siblings.len() != DEPTH {
        return Err(SynthesisError::Unsatisfiable);
    }
    Ok((
        V::new_witness(cs.clone(), || Ok(Fr::from(p.index)))?,
        p.record
            .iter()
            .map(|s| val(cs.clone(), s))
            .collect::<SR<_>>()?,
        p.siblings
            .iter()
            .map(|s| val(cs.clone(), s))
            .collect::<SR<_>>()?,
    ))
}
fn choose(b: &B, a: &[V], c: &[V]) -> SR<Vec<V>> {
    a.iter()
        .zip(c)
        .map(|(x, y)| V::conditionally_select(b, x, y))
        .collect()
}
pub fn constrain(
    cs: ConstraintSystemRef<Fr>,
    z: &[V],
    output: &[V],
    p: &[V],
    advice: &LedgerAdvice,
) -> SR<()> {
    if advice.reads.len() != 4 || advice.updates.len() != 4 {
        return Err(SynthesisError::Unsatisfiable);
    }
    let zero = V::constant(Fr::zero());
    let one = V::constant(Fr::one());
    let empty = vec![zero.clone(); FIELDS];
    for i in [0, 2, 3] {
        range(&z[i], 64)?;
        range(&output[i], 64)?
    }
    range(&output[2], DEPTH + 1)?;
    range(&z[2], DEPTH + 1)?;
    let call = eq(&p[0], 0)?;
    let retry = eq(&p[0], 1)?;
    let cancel = eq(&p[0], 2)?;
    (&V::from(call.clone()) + V::from(retry.clone()) + V::from(cancel.clone()))
        .enforce_equal(&one)?;
    let worker = eq(&p[7], 0)?;
    let fork = eq(&p[7], 1)?;
    let join = eq(&p[7], 2)?;
    (&V::from(worker.clone()) + V::from(fork.clone()) + V::from(join.clone()))
        .enforce_equal(&one)?;
    let spawning = call.and(&fork)?;
    let joining = call.and(&join)?;
    let completing = call.and(&worker)?;
    assert_when(&retry, &worker)?;
    assert_when(&cancel, &worker)?;
    for (i, j) in [(4, 4), (5, 5), (6, 6), (18, 7), (19, 8)] {
        p[i].enforce_equal(&z[j])?
    }
    range(&p[1], DEPTH)?;
    eq(&p[1], 0)?.enforce_equal(&B::FALSE)?;
    range(&p[2], 2)?;
    range(&p[3], 4)?;
    range(&p[20], 2)?;
    let mut records = vec![];
    for path in &advice.reads {
        let (idx, r, sib) = alloc_path(cs.clone(), path)?;
        pathroot(cs.clone(), &idx, &r, &sib)?.enforce_equal(&z[1])?;
        records.push((idx, r))
    }
    let t = &records[0].1;
    let a = &records[1].1;
    let b = &records[2].1;
    let parent = &records[3].1;
    records[0].0.enforce_equal(&p[1])?;
    records[1].0.enforce_equal(&t[S0])?;
    records[2].0.enforce_equal(&t[S1])?;
    records[3].0.enforce_equal(&t[PARENT])?;
    t[ST].enforce_equal(&one)?;
    t[ATT].enforce_equal(&p[2])?;
    t[ROLE].enforce_equal(&p[3])?;
    t[KIND].enforce_equal(&p[7])?;
    t[SKU].enforce_equal(&p[20])?;
    gate(&cancel, &t[OPT], &one)?;
    let root = eq(&p[1], 1)?;
    let regular = join.not();
    let root_regular = root.and(&regular)?;
    let child_regular = root.not().and(&regular)?;
    gate(&root_regular, &t[PARENT], &zero)?;
    gate(&root_regular, &t[S0], &zero)?;
    gate(&root_regular, &p[8], &z[7])?;
    gate(&regular, &t[S1], &zero)?;
    gate(&regular, &p[9], &zero)?;
    gate(&child_regular, &t[S0], &t[PARENT])?;
    gate(&child_regular, &a[KIND], &one)?;
    gate(&child_regular, &a[SEED], &p[8])?;
    assert_when(&child_regular, &eq(&a[ST], 2)?.or(&eq(&a[ST], 3)?)?)?;
    for (r, c) in [(a, &p[8]), (b, &p[9])] {
        assert_when(&join, &eq(&r[ST], 3)?.or(&eq(&r[ST], 4)?)?)?;
        gate(&join, &r[OUT], c)?;
        gate(&join, &r[PARENT], &t[PARENT])?;
        let cancelled = join.and(&eq(&r[ST], 4)?)?;
        gate(&cancelled, &r[OPT], &one)?
    }
    gate(&join, &parent[ST], &V::constant(Fr::from(2)))?;
    gate(&join, &parent[KIND], &one)?;
    gate(&join, &p[1], &(&parent[CHILD] + Fr::from(2)))?;
    gate(&join, &t[S0], &parent[CHILD])?;
    gate(&join, &t[S1], &(&parent[CHILD] + Fr::one()))?;
    gate(&join, &t[ROLE], &parent[ROLE])?;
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
        gate(&spawning.not(), &p[i], &zero)?
    }
    gate(&spawning, &p[16], &zero)?;
    for (i, j) in [(12, 21), (13, 22)] {
        let childfork = spawning.and(&eq(&p[i], 1)?)?;
        gate(&childfork, &p[j], &zero)?
    }
    let mut tasknew = t.clone();
    tasknew[ST] = V::from(call.clone()) * (V::constant(Fr::from(3)) - V::from(fork.clone()))
        + V::from(retry.clone())
        + V::from(cancel.clone()) * Fr::from(4);
    tasknew[ATT] = &t[ATT] + V::from(retry.clone());
    range(&tasknew[ATT], 2)?;
    tasknew[SEED] = V::conditionally_select(&spawning, &p[11], &t[SEED])?;
    tasknew[OUT] = V::conditionally_select(
        &spawning,
        &zero,
        &V::conditionally_select(&retry, &t[OUT], &p[11])?,
    )?;
    tasknew[CHILD] = V::conditionally_select(&spawning, &z[2], &t[CHILD])?;
    let mut newparent = parent.clone();
    newparent[ST] = V::constant(Fr::from(3));
    newparent[OUT] = p[11].clone();
    let mut root_hash = z[1].clone();
    for j in 0..4 {
        let (idx, old, siblings) = alloc_path(cs.clone(), &advice.updates[j].before)?;
        let after = advice.updates[j]
            .after
            .iter()
            .map(|s| val(cs.clone(), s))
            .collect::<SR<Vec<_>>>()?;
        if after.len() != FIELDS {
            return Err(SynthesisError::Unsatisfiable);
        }
        pathroot(cs.clone(), &idx, &old, &siblings)?.enforce_equal(&root_hash)?;
        let (expected_idx, expected_record) = if j == 0 {
            (p[1].clone(), tasknew.clone())
        } else {
            let k = j - 1;
            let mut child = empty.clone();
            child[ST] = one.clone();
            child[PARENT] = p[1].clone();
            if k < 2 {
                child[ROLE] = p[14 + k].clone();
                child[KIND] = p[12 + k].clone();
                child[OPT] = p[16 + k].clone();
                child[S0] = p[1].clone();
                child[SKU] = p[21 + k].clone()
            } else {
                child[ROLE] = t[ROLE].clone();
                child[KIND] = V::constant(Fr::from(2));
                child[S0] = z[2].clone();
                child[S1] = &z[2] + Fr::one()
            }
            let fallback_idx = if j == 1 {
                V::conditionally_select(&joining, &t[PARENT], &zero)?
            } else {
                zero.clone()
            };
            let fallback = if j == 1 {
                choose(&joining, &newparent, &empty)?
            } else {
                empty.clone()
            };
            let actual =
                V::conditionally_select(&spawning, &(&z[2] + Fr::from(k as u64)), &fallback_idx)?;
            let chosen = choose(&spawning, &child, &fallback)?;
            for v in &old {
                gate(&spawning, v, &zero)?
            }
            (actual, chosen)
        };
        idx.enforce_equal(&expected_idx)?;
        for (v, e) in after.iter().zip(expected_record) {
            v.enforce_equal(&e)?
        }
        root_hash = pathroot(cs.clone(), &idx, &after, &siblings)?;
    }
    let mut next = z.to_vec();
    next[0] = &z[0] + Fr::one();
    next[1] = root_hash;
    next[2] = &z[2] + V::from(spawning.clone()) * Fr::from(3);
    next[3] = &z[3] + V::from(spawning) * Fr::from(3)
        - V::from(completing.clone())
        - V::from(joining.clone()) * Fr::from(2)
        - V::from(cancel);
    let rootsettle = completing
        .and(&root)?
        .or(&joining.and(&eq(&t[PARENT], 1)?)?)?;
    next[9] = V::conditionally_select(&rootsettle, &p[11], &z[9])?;
    for (a, b) in next.iter().zip(output) {
        a.enforce_equal(b)?
    }
    Ok(())
}

pub fn check_native(z: &[Fr], packet: &Packet, tree: &Tree) -> Result<()> {
    let p: Vec<Fr> = packet
        .inputs()?
        .into_iter()
        .map(crate::relation::embed)
        .collect();
    let n = |i: usize| -> Result<u64> {
        let x = num(p[i]);
        if Fr::from(x) != p[i] {
            return Err("integer encoding".into());
        }
        Ok(x)
    };
    let op = n(0)?;
    let id = n(1)?;
    let kind = n(7)?;
    if op > 2 || id == 0 || id >= 1 << DEPTH || kind > 2 || n(2)? > 3 || n(3)? > 15 || n(20)? > 3 {
        return Err("event domain".into());
    }
    let t = tree.record(id)?;
    if t[ST] != Fr::one() || t[ATT] != p[2] || t[ROLE] != p[3] || t[KIND] != p[7] || t[SKU] != p[20]
    {
        return Err("task identity/state".into());
    }
    for (i, j) in [(4, 4), (5, 5), (6, 6), (18, 7), (19, 8)] {
        if p[i] != z[j] {
            return Err("pinned context".into());
        }
    }
    if op == 1 && (kind != 0 || n(2)? == 3) || op == 2 && (kind != 0 || t[OPT] != Fr::one()) {
        return Err("retry/cancel authorization".into());
    }
    if kind != 2 {
        if !p[9].is_zero() || !t[S1].is_zero() {
            return Err("unary slot".into());
        }
        if id == 1 {
            if !t[PARENT].is_zero() || !t[S0].is_zero() || p[8] != z[7] {
                return Err("root input".into());
            }
        } else {
            let a = tree.record(num(t[S0]))?;
            if t[S0] != t[PARENT]
                || a[KIND] != Fr::one()
                || !(a[ST] == Fr::from(2) || a[ST] == Fr::from(3))
                || a[SEED] != p[8]
            {
                return Err("seed lineage".into());
            }
        }
    } else {
        let parent = tree.record(num(t[PARENT]))?;
        if parent[ST] != Fr::from(2)
            || parent[KIND] != Fr::one()
            || p[1] != parent[CHILD] + Fr::from(2)
            || t[S0] != parent[CHILD]
            || t[S1] != parent[CHILD] + Fr::one()
            || t[ROLE] != parent[ROLE]
        {
            return Err("join provenance".into());
        }
        for (si, ci) in [(S0, 8), (S1, 9)] {
            let a = tree.record(num(t[si]))?;
            if !(a[ST] == Fr::from(3) || a[ST] == Fr::from(4) && a[OPT] == Fr::one())
                || a[OUT] != p[ci]
                || a[PARENT] != t[PARENT]
            {
                return Err("join slot/completion".into());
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
        if n(i)? >= (1 << bits) || !spawn && !p[i].is_zero() {
            return Err("child manifest".into());
        }
    }
    if spawn
        && (!p[16].is_zero()
            || n(12)? == 1 && n(21)? != 0
            || n(13)? == 1 && n(22)? != 0
            || num(z[2]) + 2 >= 1 << DEPTH)
    {
        return Err("fork obligations/capacity".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_relations::r1cs::ConstraintSystem;
    #[test]
    fn sparse_map_highest_slot_and_tampered_path() {
        let e = serde_json::json!({"budget":encode(&Fr::from(500)),"root_role":0,"root_kind":1});
        let mut t = Tree::initial(&e).unwrap();
        let mut r = zeros();
        r[ST] = Fr::one();
        r[ROLE] = Fr::from(3);
        t.set(65535, &r);
        assert_eq!(t.leaves.len(), 2);
        let p = t.path(65535).unwrap();
        for wrong in [false, true] {
            let cs = ConstraintSystem::new_ref();
            let (idx, record, mut sib) = alloc_path(cs.clone(), &p).unwrap();
            if wrong {
                sib[0] = &sib[0] + Fr::one()
            }
            pathroot(cs.clone(), &idx, &record, &sib)
                .unwrap()
                .enforce_equal(&V::constant(t.root().unwrap()))
                .unwrap();
            assert_eq!(cs.is_satisfied().unwrap(), !wrong)
        }
    }
}
