//! Batch relation with public source ROM and exact routing conservation.
//! No transcript hash, per-event instruction path, or random memory fingerprint.
use crate::{
    conservation::{range, Advice, FIELDS, PROGRAM_PC, ROW},
    crypto::*,
};
use ark_bn254::Fr;
use ark_ff::{One, Zero};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    select::CondSelectGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
type V = FpVar<Fr>;
type B = Boolean<Fr>;
type SR<T> = std::result::Result<T, SynthesisError>;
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
fn rom(
    cs: ConstraintSystemRef<Fr>,
    code: &[Vec<V>],
    pc: &V,
    p: &[V],
    opt: &V,
    advice: &crate::program::Advice,
) -> SR<Vec<V>> {
    let mut fields = vec![V::zero(); 17];
    fields[0] = pc.clone();
    for j in 1..8 {
        fields[j] = V::new_witness(cs.clone(), || Ok(Fr::from(advice.fields[j])))?;
    }
    // Child descriptors are checked at their eventual source-PC consumption. Every
    // created obligation is consumed at closure by the exact routing relation.
    for (k, j) in [12, 13, 14, 15, 16, 17, 21, 22].iter().enumerate() {
        fields[8 + k] = p[*j].clone();
    }
    crate::program::constrain_fields(&fields, pc, p, opt)?;
    Ok(fields)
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
    code: &[Vec<V>],
    counter_bits: usize,
) -> SR<(Vec<Vec<V>>, Vec<Vec<V>>, Vec<V>)> {
    if advice.inputs.len() != 4 {
        return Err(SynthesisError::Unsatisfiable);
    }
    let zero = V::zero();
    let one = V::one();
    let empty = vec![zero.clone(); FIELDS];
    let emptyrow = vec![zero.clone(); ROW];
    for j in [0, 1, 2, 3] {
        range(&z[j], counter_bits)?;
        range(&out[j], counter_bits)?;
    }
    range(&z[2], counter_bits)?;
    range(&out[2], counter_bits)?;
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
    range(&clock, counter_bits)?;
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
        range(&row[1], counter_bits)?;
        range(&(&clock - &row[1] - Fr::one()), counter_bits)?;
        rows.push(row);
    }
    rows[0][0].enforce_equal(&p[1])?;
    let t = &rows[0][2..];
    let a = &rows[1][2..];
    let b = &rows[2][2..];
    let parent = &rows[3][2..];
    let instruction = rom(
        cs.clone(),
        code,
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
    let writes = produced
        .into_iter()
        .map(|(active, row)| choose(&active, &row, &emptyrow))
        .collect::<SR<Vec<_>>>()?;
    Ok((rows, writes, instruction[..8].to_vec()))
}
