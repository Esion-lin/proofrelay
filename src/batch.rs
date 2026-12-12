//! Source-aware ordinary R1CS for public-witness conversion. Public statement
//! cells follow a fixed zero block, avoiding unknown-constant native CRS terms.
use crate::{
    conservation::{self, Advice, ROW},
    crypto::*,
    local::{Packet, WIDTH},
    program,
    relation::{self, Challenges},
    routing, Result,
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
use ark_relations::r1cs::{ConstraintSystem, ConstraintSystemRef, SynthesisError};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, VecDeque},
    path::Path,
};
type V = FpVar<Fr>;
type B = Boolean<Fr>;
type SR<T> = std::result::Result<T, SynthesisError>;
#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Bounds {
    pub events: usize,
    pub program: usize,
}
impl Bounds {
    pub fn counter_bits(self) -> usize {
        (4 * self.events + 8).next_power_of_two().trailing_zeros() as usize
    }
    pub fn rows(self) -> usize {
        self.events.max(2).next_power_of_two()
    }
    pub fn routing(self) -> usize {
        (4 * self.events).next_power_of_two()
    }
    pub fn validate(self) -> Result<()> {
        if self.events == 0
            || self.events > 4096
            || self.program == 0
            || self.program > 256
            || !self.program.is_power_of_two()
        {
            return Err("batch bounds".into());
        }
        Ok(())
    }
}
#[derive(Clone)]
pub struct Native {
    pub expected: serde_json::Value,
    pub code: program::Compiled,
    pub packets: Vec<Packet>,
    pub initial: Vec<Fr>,
    pub states: Vec<Vec<Fr>>,
    pub advices: Vec<Advice>,
    pub root: Vec<Fr>,
    pub writes: Vec<Vec<Fr>>,
    pub reads: Vec<Vec<Fr>>,
    pub routing: routing::Routing,
    pub final_journal: Vec<Fr>,
}
fn token_row(t: &conservation::Token) -> Result<Vec<Fr>> {
    Ok([
        vec![Fr::from(t.id), Fr::from(t.created)],
        t.record
            .iter()
            .map(|s| decode::<Fr>(s))
            .collect::<Result<Vec<_>>>()?,
    ]
    .concat())
}
pub fn validate_expected(expected: &serde_json::Value) -> Result<()> {
    let allowed = [
        "adapter",
        "budget",
        "complete",
        "coverage_mode",
        "final",
        "order",
        "policy",
        "program_context_version",
        "program_nonce",
        "program_root",
        "registry",
        "required_roles",
        "root_kind",
        "root_role",
        "root_sku",
        "seal_nonce",
        "session",
        "source_sha256",
        "steps",
    ];
    let object = expected.as_object().ok_or("claim object")?;
    if object.keys().any(|k| !allowed.contains(&k.as_str()))
        || expected["complete"].as_bool() != Some(true)
    {
        return Err("unknown claim field or nonterminal claim".into());
    }
    for key in ["program_context_version", "root_sku"] {
        if object.contains_key(key) && expected[key].as_u64().is_none() {
            return Err("claim integer type".into());
        }
    }
    if object.contains_key("coverage_mode") && expected["coverage_mode"].as_str().is_none() {
        return Err("claim goal mode type".into());
    }
    for (key, max) in [
        ("root_role", 15),
        ("root_kind", 1),
        ("required_roles", 65535),
    ] {
        if expected[key].as_u64().map_or(true, |v| v > max) {
            return Err("source descriptor domain".into());
        }
    }
    if expected["root_sku"].as_u64().unwrap_or(0) > 3 {
        return Err("root item domain".into());
    }
    program::validate_profile(expected)?;
    if program::order_commit(expected)? != decode::<Fr>(expected["order"].as_str().ok_or("order")?)?
    {
        return Err("source order binding".into());
    }
    Ok(())
}
pub fn validate_claim_metadata(
    expected: &serde_json::Value,
    code: &program::Compiled,
) -> Result<()> {
    validate_expected(expected)?;
    let first = code.instructions.first().ok_or("empty source")?;
    let f = &first.fields;
    if f.len() != program::COLS {
        return Err("source row width".into());
    }
    if expected["program_context_version"].as_u64().unwrap_or(6) != code.context_version as u64
        || expected["coverage_mode"]
            .as_str()
            .unwrap_or(crate::selection::EXACT)
            != code.coverage_mode
        || expected["program_root"].as_str() != Some(&code.root)
        || expected["source_sha256"].as_str() != Some(&code.source_sha256)
        || expected["adapter"].as_str() != Some(&code.adapter)
        || expected["required_roles"].as_u64() != Some(code.required_roles as u64)
        || expected["root_role"].as_u64() != Some(f[program::ROLE])
        || expected["root_kind"].as_u64() != Some(f[program::KIND])
        || expected["root_sku"].as_u64().unwrap_or(0) != f[program::SKU]
    {
        return Err("source/claim coherence".into());
    }

    Ok(())
}
pub fn validate_claim(expected: &serde_json::Value, code: &program::Compiled) -> Result<()> {
    validate_claim_metadata(expected, code)?;
    if encode(&code.root_value()?) != code.root {
        return Err("source program root".into());
    }
    Ok(())
}
/// Reconstructs only the trusted public instance; no packet/archive is read.
pub fn public_inputs(
    expected: &serde_json::Value,
    policy: &crate::local::Policy,
    seals: &[crate::journal::Seal],
    bounds: Bounds,
) -> Result<Vec<halo2curves::bn256::Fr>> {
    bounds.validate()?;
    validate_expected(expected)?;
    let n = expected["steps"].as_u64().ok_or("expected steps")? as usize;
    if n == 0 || n > bounds.events {
        return Err("statement capacity".into());
    }
    let m = n.max(2).next_power_of_two();
    let z = relation::initial(expected, Challenges::default())?;
    if seals.len() != 2 || seals[0].lane != 0 || seals[1].lane != 1 {
        return Err("closed issuer lanes".into());
    }
    let closed = vec![
        Fr::from(seals[0].count),
        decode(&seals[0].head)?,
        Fr::from(seals[1].count),
        decode(&seals[1].head)?,
    ];
    crate::journal::verify_seals(policy, expected, &closed, seals)?;
    let mut input = vec![Fr::from(n as u64), Fr::from(m as u64)];
    input.push(decode(
        expected["program_root"].as_str().ok_or("program root")?,
    )?);
    input.extend([
        Fr::from(expected["root_role"].as_u64().ok_or("root role")?),
        Fr::from(expected["root_kind"].as_u64().ok_or("root kind")?),
        Fr::from(expected["root_sku"].as_u64().unwrap_or(0)),
    ]);
    input.push(Fr::from(
        if expected["adapter"].as_str() == Some("minimum") {
            1u64
        } else {
            0
        },
    ));
    input.extend_from_slice(&z[4..9]);
    input.extend_from_slice(&z[10..14]);
    input.push(z[48]);
    input.push(decode(expected["final"].as_str().ok_or("final result")?)?);
    input.extend(closed);
    let size = input.len().max(2).next_power_of_two();
    input.resize(size, Fr::zero());
    Ok(input.into_iter().map(crate::nova::nf).collect())
}
pub fn load_native(
    root: &Path,
    n: usize,
    bounds: Bounds,
    adversarial_advice: bool,
) -> Result<Native> {
    load_native_internal(root, n, bounds, adversarial_advice, true, None)
}
pub fn load_native_with_packets(
    root: &Path,
    n: usize,
    bounds: Bounds,
    packets: Vec<Packet>,
) -> Result<Native> {
    load_native_internal(root, n, bounds, false, true, Some(packets))
}
fn load_native_internal(
    root: &Path,
    n: usize,
    bounds: Bounds,
    adversarial_advice: bool,
    verify_closure: bool,
    preloaded_packets: Option<Vec<Packet>>,
) -> Result<Native> {
    bounds.validate()?;
    if n == 0 || n > bounds.events {
        return Err("event capacity".into());
    }
    let expected: serde_json::Value = load(root.join(format!("expected-{n}.json")))?;
    if expected["steps"].as_u64() != Some(n as u64) {
        return Err("pinned event count".into());
    }
    let code: program::Compiled = load(root.join("params/program.json"))?;
    validate_claim(&expected, &code)?;
    if code.instructions.len() > bounds.program {
        return Err("instruction capacity".into());
    }
    let packets = match preloaded_packets {
        Some(ps) if ps.len() == n => ps,
        Some(_) => return Err("preloaded packet count".into()),
        None => (0..n)
            .map(|i| load(root.join(format!("packets/event-{i}.json"))))
            .collect::<Result<Vec<Packet>>>()?,
    };
    let initial = relation::initial(&expected, Challenges::default())?;
    let (mut machine, _, _) = conservation::initial(&expected, Challenges::default())?;
    machine.program = Some(code.clone());
    machine.omit_native_source_checks = adversarial_advice;
    let root_token = token_row(machine.live.get(&1).unwrap())?;
    let mut states = vec![];
    let mut advices = vec![];
    let mut writes = vec![];
    let mut reads = vec![];
    let mut z = initial.clone();
    for (i, p) in packets.iter().enumerate() {
        let (meta, advice, products) = machine.step(&z, p)?;
        let mut next = z.clone();
        next[..10].copy_from_slice(&meta);
        next[10..14].copy_from_slice(&crate::journal::advance(&z[10..14], p)?);
        next[45..47].copy_from_slice(&products);
        next[47..49].copy_from_slice(&crate::selection::advance(&z[47..49], p)?);
        for t in &advice.inputs {
            reads.push(token_row(t)?);
        }
        let clock = 4 * (i as u64 + 1);
        let mut produced = vec![vec![Fr::zero(); ROW]; 4];
        for t in machine.live.values() {
            if (clock..clock + 4).contains(&t.created) {
                produced[(t.created - clock) as usize] = token_row(t)?;
            }
        }
        writes.extend(produced);
        states.push(next.clone());
        advices.push(advice);
        z = next;
    }
    if !machine.live.is_empty()
        || z[1] != Fr::zero()
        || z[3] != Fr::zero()
        || encode(&z[9]) != expected["final"].as_str().ok_or("output")?
    {
        return Err("batch terminal state".into());
    }
    crate::selection::check_goal(&expected, &z[47..49], true)?;
    let policy = load(root.join("policy.json"))?;
    let seals: Vec<crate::journal::Seal> = load(root.join("seals.json"))?;
    if verify_closure {
        crate::journal::verify_seals(&policy, &expected, &z[10..14], &seals)?;
    }
    // Event 0 strictly consumes the unique created=0 root token (all produced
    // tokens have created >= 4), so root is bound directly outside the Beneš network.
    if reads.first() != Some(&root_token) {
        return Err("root token first read".into());
    }
    reads.remove(0);
    let k = bounds.routing();
    writes.resize(k, vec![Fr::zero(); ROW]);
    reads.resize(k, vec![Fr::zero(); ROW]);
    let mut destinations: BTreeMap<Vec<String>, VecDeque<usize>> = BTreeMap::new();
    for (i, row) in reads.iter().enumerate() {
        destinations
            .entry(row.iter().map(encode).collect())
            .or_default()
            .push_back(i);
    }
    let permutation = writes
        .iter()
        .map(|row| {
            destinations
                .get_mut(&row.iter().map(encode).collect::<Vec<_>>())
                .and_then(VecDeque::pop_front)
                .ok_or("exact resource conservation")
        })
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let routing = routing::route(&permutation)?;
    Ok(Native {
        expected,
        code,
        packets,
        initial,
        states,
        advices,
        root: root_token,
        writes,
        reads,
        routing,
        final_journal: z[10..14].to_vec(),
    })
}
fn public(cs: ConstraintSystemRef<Fr>, x: Fr) -> SR<V> {
    V::new_input(cs, || Ok(x))
}
fn witness(cs: ConstraintSystemRef<Fr>, x: Fr) -> SR<V> {
    V::new_witness(cs, || Ok(x))
}
fn choose(b: &B, x: &[V], y: &[V]) -> SR<Vec<V>> {
    x.iter()
        .zip(y)
        .map(|(a, c)| V::conditionally_select(b, a, c))
        .collect()
}
fn choose_state(b: &B, x: &[V], y: &[V]) -> SR<Vec<V>> {
    let mut out = vec![V::zero(); 50];
    for i in (0..14).chain(47..49) {
        out[i] = V::conditionally_select(b, &x[i], &y[i])?;
    }
    Ok(out)
}
fn prefix(cs: ConstraintSystemRef<Fr>, cap: usize, n: usize, pinned: &V) -> SR<Vec<B>> {
    let flags = (0..cap)
        .map(|i| B::new_witness(cs.clone(), || Ok(i < n)))
        .collect::<SR<Vec<_>>>()?;
    let mut sum = V::zero();
    for (i, flag) in flags.iter().enumerate() {
        sum += V::from(flag.clone());
        if i > 0 {
            flag.and(&flags[i - 1].not())?.enforce_equal(&B::FALSE)?;
        }
    }
    sum.enforce_equal(pinned)?;
    Ok(flags)
}
fn state_variables(cs: ConstraintSystemRef<Fr>, values: &[Fr]) -> SR<Vec<V>> {
    let mut z = vec![V::zero(); 50];
    for i in (0..14).chain(47..49) {
        z[i] = witness(cs.clone(), values[i])?;
    }
    Ok(z)
}
pub fn public_from_native(data: &Native, bounds: Bounds) -> Result<Vec<Fr>> {
    bounds.validate()?;
    let n = data.packets.len();
    if n == 0 || n > bounds.events {
        return Err("statement capacity".into());
    }
    let m = n.max(2).next_power_of_two();
    let mut input = vec![Fr::from(n as u64), Fr::from(m as u64)];
    input.push(decode(
        data.expected["program_root"]
            .as_str()
            .ok_or("program root")?,
    )?);
    input.extend([
        Fr::from(data.expected["root_role"].as_u64().ok_or("root role")?),
        Fr::from(data.expected["root_kind"].as_u64().ok_or("root kind")?),
        Fr::from(data.expected["root_sku"].as_u64().unwrap_or(0)),
    ]);
    input.push(Fr::from(
        if data.expected["adapter"].as_str() == Some("minimum") {
            1u64
        } else {
            0
        },
    ));
    input.extend_from_slice(&data.initial[4..9]);
    input.extend_from_slice(&data.initial[10..14]);
    input.push(data.initial[48]);
    input.push(decode(
        data.expected["final"].as_str().ok_or("final result")?,
    )?);
    input.extend_from_slice(&data.final_journal);
    Ok(input)
}
/// Fixed-shape batch relation; native advice and routing controls are untrusted.
pub fn synthesize(
    data: &Native,
    bounds: Bounds,
    conserve: bool,
) -> Result<ConstraintSystemRef<Fr>> {
    let cs = ConstraintSystem::new_ref();
    cs.set_optimization_goal(ark_relations::r1cs::OptimizationGoal::Constraints);
    synthesize_into(cs.clone(), data, bounds, conserve, false)?;
    Ok(cs)
}
/// Synthesize the fixed-shape batch relation directly into an existing `cs`,
/// returning `(public_inputs, trace_columns, active_flags)` so callers avoid
/// double-synthesis and matrix replay.
pub fn synthesize_into(
    cs: ConstraintSystemRef<Fr>,
    data: &Native,
    bounds: Bounds,
    conserve: bool,
    skip_zero_guard: bool,
) -> Result<(Vec<V>, Vec<Vec<V>>, Vec<B>)> {
    bounds.validate()?;
    let n = data.packets.len();
    if n == 0 || n > bounds.events {
        return Err("batch event bound".into());
    }
    let m = n.max(2).next_power_of_two();
    let rows = bounds.rows();
    if !skip_zero_guard {
        // A power-of-two zero block separates the trace from the constant coefficient.
        // This makes native-target trace recovery independent of unknown auxiliary logs.
        for _ in 0..32 * rows {
            witness(cs.clone(), Fr::zero())?.enforce_equal(&V::zero())?;
        }
    }
    // The next 32*rows cells are the aligned trace, including six zero columns.
    let all = data
        .packets
        .iter()
        .map(Packet::inputs)
        .collect::<Result<Vec<_>>>()?;
    let mut trace = vec![vec![]; 32];
    for j in 0..32 {
        for i in 0..rows {
            let value = if j >= WIDTH || i >= m {
                Fr::zero()
            } else {
                all[if i < n { i } else { 0 }][j]
            };
            trace[j].push(witness(cs.clone(), value)?);
        }
    }
    let n_public = public(cs.clone(), Fr::from(n as u64))?;
    let m_public = public(cs.clone(), Fr::from(m as u64))?;
    let active = prefix(cs.clone(), bounds.events, n, &n_public)?;
    let padded = prefix(cs.clone(), rows, m, &m_public)?;
    active[0].enforce_equal(&B::TRUE)?;
    for i in 0..rows {
        let a = active.get(i).cloned().unwrap_or(B::FALSE);
        a.and(&padded[i].not())?.enforce_equal(&B::FALSE)?;
        for j in 0..WIDTH {
            let padding = V::conditionally_select(&padded[i], &trace[j][0], &V::zero())?;
            let expected = V::conditionally_select(&a, &trace[j][i], &padding)?;
            trace[j][i].enforce_equal(&expected)?;
        }
        for j in WIDTH..32 {
            trace[j][i].enforce_equal(&V::zero())?;
        }
    }
    let source_root = public(
        cs.clone(),
        decode(
            data.expected["program_root"]
                .as_str()
                .ok_or("program root")?,
        )?,
    )?;
    let root_role = public(
        cs.clone(),
        Fr::from(data.expected["root_role"].as_u64().ok_or("root role")?),
    )?;
    let root_kind = public(
        cs.clone(),
        Fr::from(data.expected["root_kind"].as_u64().ok_or("root kind")?),
    )?;
    let root_sku = public(
        cs.clone(),
        Fr::from(data.expected["root_sku"].as_u64().unwrap_or(0)),
    )?;
    let profile = public(
        cs.clone(),
        Fr::from(if data.expected["adapter"].as_str() == Some("minimum") {
            1u64
        } else {
            0
        }),
    )?;
    let source = crate::source_commit::constrain(
        cs.clone(),
        &data.code,
        bounds.program,
        &source_root,
        &profile,
    )?;
    let code = &source.descriptors;
    code[0][program::ROLE - 1].enforce_equal(&root_role)?;
    code[0][program::KIND - 1].enforce_equal(&root_kind)?;
    code[0][program::SKU - 1].enforce_equal(&root_sku)?;
    let mut init = vec![V::zero(); 50];
    init[1] = V::one();
    init[2] = V::constant(Fr::from(2));
    init[3] = V::one();
    for i in 4..9 {
        init[i] = public(cs.clone(), data.initial[i])?;
    }
    for i in 10..14 {
        init[i] = public(cs.clone(), data.initial[i])?;
    }
    init[48] = public(cs.clone(), data.initial[48])?;
    let final_output = public(
        cs.clone(),
        decode(data.expected["final"].as_str().ok_or("goal")?)?,
    )?;
    let closed = data
        .final_journal
        .iter()
        .map(|v| public(cs.clone(), *v))
        .collect::<SR<Vec<_>>>()?;
    let mut u_vars = Vec::with_capacity(22);
    u_vars.extend([
        n_public.clone(),
        m_public.clone(),
        source_root,
        root_role,
        root_kind,
        root_sku,
        profile,
    ]);
    u_vars.extend(init[4..9].iter().cloned());
    u_vars.extend(init[10..14].iter().cloned());
    u_vars.push(init[48].clone());
    u_vars.push(final_output.clone());
    u_vars.extend(closed.iter().cloned());
    let mut root = vec![V::zero(); ROW];
    root[0] = V::one();
    root[2] = V::one();
    root[4] = code[0][program::ROLE - 1].clone();
    root[5] = code[0][program::KIND - 1].clone();
    root[10] = init[7].clone();
    root[12] = code[0][program::SKU - 1].clone();
    let mut actual = init.clone();
    let required_bits = conservation::bounded_bits(&init[48], 17)?;
    let selection_enabled = init[48].is_eq(&V::zero())?.not();
    let mut writes = vec![];
    let mut reads = vec![];
    let mut queries = vec![];
    let mut query_pcs = vec![];
    for i in 0..bounds.events {
        let a = &active[i];
        let use_i = if i < n { i } else { 0 };
        let eff = choose_state(a, &actual, &init)?;
        let input = (0..WIDTH)
            .map(|j| V::conditionally_select(a, &trace[j][i], &trace[j][0]))
            .collect::<SR<Vec<_>>>()?;
        let candidate = state_variables(cs.clone(), &data.states[use_i])?;
        let (rr, ww, query) = crate::batch_core::constrain(
            cs.clone(),
            &eff,
            &candidate,
            &input,
            &data.advices[use_i],
            &code,
            bounds.counter_bits(),
        )?;
        queries.push([vec![query[0].clone(), V::one()], query[1..].to_vec()].concat());
        query_pcs.push(data.advices[use_i].program.fields[0] as usize);
        crate::journal::constrain_bounded(
            &eff[10..14],
            &candidate[10..14],
            &input,
            bounds.counter_bits(),
        )?;
        crate::selection::constrain_with_encoded(
            &eff[47..49],
            &candidate[47..49],
            &input,
            &required_bits,
            &selection_enabled,
        )?;
        for row in rr {
            reads.push(choose(a, &row, &vec![V::zero(); ROW])?);
        }
        for row in ww {
            writes.push(choose(a, &row, &vec![V::zero(); ROW])?);
        }
        actual = choose_state(a, &candidate, &actual)?;
    }
    let table = code
        .iter()
        .zip(&source.active)
        .map(|(r, a)| [vec![V::from(a.clone())], r.clone()].concat())
        .collect::<Vec<_>>();
    crate::rom::constrain(cs.clone(), &table, &queries, &query_pcs)?;
    actual[0].enforce_equal(&n_public)?;
    actual[1].enforce_equal(&V::zero())?;
    actual[3].enforce_equal(&V::zero())?;
    actual[9].enforce_equal(&final_output)?;
    let seen = conservation::bounded_bits(&actual[47], 16)?;
    for i in 0..16 {
        required_bits[i].and(&seen[i].not())?.enforce_equal(&B::FALSE)?;
    }
    for i in 0..4 {
        actual[10 + i].enforce_equal(&closed[i])?;
    }
    if conserve {
        for (x, y) in reads[0].iter().zip(&root) {
            x.enforce_equal(y)?;
        }
        let mut routed_reads = reads[1..].to_vec();
        let k = bounds.routing();
        writes.resize(k, vec![V::zero(); ROW]);
        routed_reads.resize(k, vec![V::zero(); ROW]);
        let routed = routing::constrain(cs.clone(), &writes, &data.routing)?;
        for (a, b) in routed.iter().zip(&routed_reads) {
            for (x, y) in a.iter().zip(b) {
                x.enforce_equal(y)?;
            }
        }
    }
    Ok((u_vars, trace, active))
}
pub fn profile(root: &Path, n: usize, bounds: Bounds) -> Result<serde_json::Value> {
    let native = load_native(root, n, bounds, false)?;
    let cs = synthesize(&native, bounds, true)?;
    let ok = cs.is_satisfied()?;
    cs.finalize();
    let matrices = cs.to_matrices().ok_or("matrices")?;
    Ok(
        serde_json::json!({"status":if ok{"pass"}else{"fail"},"events":n,"event_capacity":bounds.events,"trace_capacity":bounds.rows(),"program_capacity":bounds.program,"constraints":cs.num_constraints(),"witness_variables":cs.num_witness_variables(),"public_inputs":cs.num_instance_variables()-1,"nonzero":matrices.a_num_non_zero+matrices.b_num_non_zero+matrices.c_num_non_zero,"routing_switches":native.routing.controls.len(),"unsatisfied":cs.which_is_unsatisfied()?}),
    )
}
#[cfg(all(test,not(any(feature="minimum",feature="envelope"))))]
mod tests {
    use super::*;
    fn fixture() -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/converted4")
    }
    #[test]
    fn full_public_four_event_batch_has_exact_routing_and_fixed_trace_prefix() {
        let b = Bounds {
            events: 4,
            program: 4,
        };
        let native = load_native(&fixture(), 4, b, false).unwrap();
        let cs = synthesize(&native, b, true).unwrap();
        assert!(cs.is_satisfied().unwrap());
        let c = crate::committed::compile(cs).unwrap();
        assert!(c.w[..128].iter().all(|x| *x==crate::nova::nf(Fr::zero())));
        let all = native
            .packets
            .iter()
            .map(Packet::inputs)
            .collect::<Result<Vec<_>>>()
            .unwrap();
        for j in 0..26 {
            for i in 0..4 {
                assert_eq!(c.w[(32+j) * 4 + i], crate::nova::nf(all[i][j]));
            }
        }
    }
    #[test]
    fn global_zero_guard_rejects_a_changed_constant_coefficient() {
        let b=Bounds{events:4,program:4};
        let native=load_native(&fixture(),4,b,false).unwrap();
        let cs=synthesize(&native,b,true).unwrap();
        cs.borrow_mut().unwrap().witness_assignment[0]=Fr::from(1u64);
        assert!(!cs.is_satisfied().unwrap());
    }
    #[test]
    fn first_trace_operation_is_bounded_by_global_relation_without_local_aggregation() {
        let bounds=Bounds{events:4,program:4};
        let mut native=load_native(&fixture(),4,bounds,false).unwrap();
        assert!(synthesize(&native,bounds,true).unwrap().is_satisfied().unwrap());
        // Deliberately bypass loader/local proof checks: this premise must be
        // established by the global relation itself, before aggregate extraction.
        native.packets[0].public[0]=encode(&Fr::from(3u64));
        assert!(!synthesize(&native,bounds,true).unwrap().is_satisfied().unwrap());
    }
    #[test]
    fn exact_conservation_rejects_a_fabricated_earlier_origin_that_transition_checks_alone_allow() {
        let b = Bounds {
            events: 4,
            program: 4,
        };
        let mut native = load_native(&fixture(), 4, b, false).unwrap();
        native.advices[1].inputs[0].created = 0;
        let plain = synthesize(&native, b, false).unwrap();
        assert!(plain.is_satisfied().unwrap());
        let exact = synthesize(&native, b, true).unwrap();
        assert!(!exact.is_satisfied().unwrap());
    }
    #[test]
    fn real_signed_source_role_and_retry_counterexamples_are_rejected_by_global_r1cs() {
        for (name, n) in [("fault-badrole", 4), ("fault-retry3", 7)] {
            let root = fixture().parent().unwrap().join(name);
            let b = Bounds {
                events: 8,
                program: 4,
            };
            let native = load_native(&root, n, b, true).unwrap();
            let cs = synthesize(&native, b, true).unwrap();
            assert!(!cs.is_satisfied().unwrap());
        }
    }
    #[test]
    fn authentic_hidden_tail_rejects_both_loader_and_global_terminal_frontier() {
        let root = fixture().parent().unwrap().join("fault-hidden-tail");
        let b = Bounds {
            events: 4,
            program: 4,
        };
        assert!(load_native(&root, 4, b, false).is_err());
        let mut data = load_native_internal(&root, 4, b, false, false, None).unwrap();
        assert!(synthesize(&data, b, true).unwrap().is_satisfied().unwrap());
        let seals: Vec<crate::journal::Seal> = load(root.join("seals.json")).unwrap();
        assert_eq!(seals[0].count, 5);
        data.final_journal = vec![
            Fr::from(seals[0].count),
            decode(&seals[0].head).unwrap(),
            Fr::from(seals[1].count),
            decode(&seals[1].head).unwrap(),
        ];
        assert!(!synthesize(&data, b, true).unwrap().is_satisfied().unwrap());
    }

    #[test]
    fn claim_rejects_ambiguous_types_and_unknown_security_fields() {
        let e: serde_json::Value = load(fixture().join("expected-4.json")).unwrap();
        let code = load(fixture().join("params/program.json")).unwrap();
        validate_claim_metadata(&e, &code).unwrap();
        for (key, value) in [
            ("program_context_version", serde_json::json!(true)),
            ("coverage_mode", serde_json::json!(false)),
            ("root_sku", serde_json::json!(false)),
            ("unimplemented_goal", serde_json::json!(true)),
            ("complete", serde_json::json!(false)),
        ] {
            let mut bad = e.clone();
            bad[key] = value;
            assert!(validate_claim_metadata(&bad, &code).is_err());
        }
    }
    #[test]
    fn root_authentication_rejects_an_unqueried_manifest_field_or_an_extra_row() {
        let bounds = Bounds {
            events: 4,
            program: 4,
        };
        let data = load_native(&fixture(), 4, bounds, false).unwrap();
        let mut changed = data.clone();
        // Only the duplicated manifest field changes. The queried seven-field
        // descriptors and all execution/aggregation statements remain intact.
        changed.code.instructions[0].fields[8] ^= 1;
        assert!(!synthesize(&changed, bounds, true)
            .unwrap()
            .is_satisfied()
            .unwrap());
        let mut changed = data.clone();
        let mut fields = vec![0u64; program::COLS];
        fields[0] = 3;
        changed.code.instructions.push(program::Instruction {
            source_path: "unreachable".into(),
            fields,
        });
        assert!(!synthesize(&changed, bounds, true)
            .unwrap()
            .is_satisfied()
            .unwrap());
        for key in ["root_role", "root_kind", "root_sku"] {
            let mut changed = data.clone();
            changed.expected[key] = serde_json::json!(if key == "root_kind" { 0 } else { 1 });
            assert!(!synthesize(&changed, bounds, true)
                .unwrap()
                .is_satisfied()
                .unwrap());
        }
    }
}

// Profile fixtures have different approved source adapters/context versions.
// Reusing the default sum fixture would test an intentional admission rejection.
#[cfg(all(test,any(feature="minimum",feature="envelope")))]
mod profile_tests {
 use super::*;
 fn data()->(Native,Bounds){let name=if cfg!(feature="minimum"){"minimum"}else{"envelope"};let path=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures").join(name);let b=Bounds{events:4,program:4};(load_native(&path,4,b,false).unwrap(),b)}
 #[test]fn own_profile_source_and_global_relation_pass(){let(d,b)=data();assert!(synthesize(&d,b,true).unwrap().is_satisfied().unwrap());}
 #[test]fn own_profile_global_guard_is_constrained(){let(d,b)=data();let cs=synthesize(&d,b,true).unwrap();cs.borrow_mut().unwrap().witness_assignment[0]=Fr::from(1u64);assert!(!cs.is_satisfied().unwrap());}
 #[test]fn own_profile_root_manifest_mutation_rejects(){let(mut d,b)=data();d.code.instructions[0].fields[8]^=1;assert!(!synthesize(&d,b,true).unwrap().is_satisfied().unwrap());}
}
