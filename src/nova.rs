use crate::{
    crypto::*,
    local::Packet,
    relation::{self, RelayCircuit, ARITY, META},
    Result,
};
use arecibo::{
    provider::{Bn256EngineZM as E1, GrumpkinEngine as E2},
    traits::{
        circuit::{StepCircuit, TrivialCircuit},
        snark::RelaxedR1CSSNARKTrait,
        Engine,
    },
    CompressedSNARK, PublicParams, RecursiveSNARK,
};
use ark_bn254::Fr;
use ark_ff::{BigInteger, PrimeField, Zero};

use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem as ArkCS};
use bellpepper_core::{num::AllocatedNum, ConstraintSystem, SynthesisError};
use ff::{Field as FFField, PrimeField as FF};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{fs, path::Path, time::Instant};
type NF = <E1 as Engine>::Scalar;
type SF = <E2 as Engine>::Scalar;
type S1 = arecibo::spartan::ppsnark::RelaxedR1CSSNARK<
    E1,
    arecibo::provider::non_hiding_zeromorph::ZMPCS<halo2curves::bn256::Bn256, E1>,
>;
type S2 =
    arecibo::spartan::snark::RelaxedR1CSSNARK<E2, arecibo::provider::ipa_pc::EvaluationEngine<E2>>;
type Secondary = TrivialCircuit<SF>;
pub type PP = PublicParams<E1, E2, Step, Secondary>;
type RS = RecursiveSNARK<E1, E2, Step, Secondary>;
pub type CSN = CompressedSNARK<E1, E2, Step, Secondary, S1, S2>;
type PK = arecibo::ProverKey<E1, E2, Step, Secondary, S1, S2>;
pub type VK = arecibo::VerifierKey<E1, E2, Step, Secondary, S1, S2>;
pub fn nf(x: Fr) -> NF {
    let mut r = <NF as FF>::Repr::default();
    r.as_mut().copy_from_slice(&x.into_bigint().to_bytes_le());
    Option::<NF>::from(NF::from_repr(r)).expect("exact BN254 base field")
}
pub fn fq(x: NF) -> Fr {
    Fr::from_le_bytes_mod_order(x.to_repr().as_ref())
}
#[derive(Clone)]
pub struct Step {
    circuit: RelayCircuit,
}
impl StepCircuit<NF> for Step {
    fn arity(&self) -> usize {
        ARITY
    }
    fn synthesize<C: ConstraintSystem<NF>>(
        &self,
        cs: &mut C,
        z: &[AllocatedNum<NF>],
    ) -> std::result::Result<Vec<AllocatedNum<NF>>, SynthesisError> {
        let ark = ArkCS::<Fr>::new_ref();
        self.circuit
            .clone()
            .generate_constraints(ark.clone())
            .map_err(|_| SynthesisError::Unsatisfiable)?;
        ark.finalize();
        let m = ark.to_matrices().ok_or(SynthesisError::Unsatisfiable)?;
        if m.num_instance_variables != 1 + 2 * ARITY {
            return Err(SynthesisError::Unsatisfiable);
        }
        let assignments = ark
            .borrow()
            .ok_or(SynthesisError::Unsatisfiable)?
            .witness_assignment
            .clone();
        let mut vars = vec![C::one()];
        vars.extend(z.iter().map(|n| n.get_variable()));
        let mut out = vec![];
        for (i, x) in self.circuit.next.iter().enumerate() {
            let n =
                AllocatedNum::alloc(cs.namespace(|| format!("state output {i}")), || Ok(nf(*x)))?;
            vars.push(n.get_variable());
            out.push(n)
        }
        for (i, x) in assignments.iter().enumerate() {
            vars.push(cs.alloc(|| format!("ark witness {i}"), || Ok(nf(*x)))?)
        }
        for i in 0..m.num_constraints {
            cs.enforce(
                || format!("ark constraint {i}"),
                |mut lc| {
                    for (c, j) in &m.a[i] {
                        lc = lc + (nf(*c), vars[*j])
                    }
                    lc
                },
                |mut lc| {
                    for (c, j) in &m.b[i] {
                        lc = lc + (nf(*c), vars[*j])
                    }
                    lc
                },
                |mut lc| {
                    for (c, j) in &m.c[i] {
                        lc = lc + (nf(*c), vars[*j])
                    }
                    lc
                },
            );
        }
        Ok(out)
    }
}
pub fn bin_save<T: Serialize>(p: impl AsRef<Path>, x: &T) -> Result<()> {
    fs::write(p, bincode::serialize(x)?)?;
    Ok(())
}
pub fn bin_load<T: for<'a> Deserialize<'a>>(p: impl AsRef<Path>) -> Result<T> {
    Ok(bincode::deserialize(&fs::read(p)?)?)
}
pub fn setup(root: &Path) -> Result<()> {
    if root.join("params/nova-vk.bin").exists() {
        return Err("setup already exists".into());
    }
    let e: serde_json::Value = load(root.join("expected.json"))?;
    let p: Packet = load(root.join("genesis.json"))?;
    let (mut tree, _, _) = crate::conservation::initial(&e, relation::Challenges::default())?;
    tree.program = Some(load(root.join("params/program.json"))?);
    let z = relation::initial(&e, relation::Challenges::default())?;
    let (next, advice) = relation::advance(&z, &p, &mut tree)?;
    let circuit = RelayCircuit { advice, next };
    let check = ArkCS::new_ref();
    circuit.clone().generate_constraints(check.clone())?;
    if !check.is_satisfied()? {
        return Err(format!("state relation: {:?}", check.which_is_unsatisfied()?).into());
    }
    let step = Step { circuit };
    let t = Instant::now();
    let pp = PP::setup(
        &step,
        &Secondary::default(),
        &*S1::ck_floor(),
        &*S2::ck_floor(),
    );
    let setup_ms = t.elapsed().as_secs_f64() * 1000.;
    let t = Instant::now();
    let (pk, vk) = CSN::setup(&pp)?;
    let key_ms = t.elapsed().as_secs_f64() * 1000.;
    bin_save(root.join("params/nova-pp.bin"), &pp)?;
    bin_save(root.join("params/nova-pk.bin"), &pk)?;
    bin_save(root.join("params/nova-vk.bin"), &vk)?;
    save(
        root.join("ivc-setup.json"),
        &json!({"constraints":check.num_constraints(),"state_fields":ARITY,"setup_ms":setup_ms,"key_ms":key_ms,"vk_bytes":bincode::serialized_size(&vk)?,"pairing_in_step":false,"setup":"OS entropy single-party SRS; production ceremony required"}),
    )
}
pub fn prove_pass(root: &Path, n: usize, phase: &str, r: relation::Challenges) -> Result<Vec<Fr>> {
    if n == 0 || !matches!(phase, "prepare" | "binding") {
        return Err("phase/count".into());
    }
    let file = root.join(format!("{phase}-{n}.bin"));
    if file.exists() {
        return Err("certificate exists".into());
    }
    let e: serde_json::Value = load(root.join("expected.json"))?;
    let z0 = relation::initial(&e, r)?;
    let z0n = z0.iter().copied().map(nf).collect::<Vec<_>>();
    let zs = vec![SF::ZERO];
    let pp: PP = bin_load(root.join("params/nova-pp.bin"))?;
    let pk: PK = bin_load(root.join("params/nova-pk.bin"))?;
    let mut old = z0.clone();
    let (mut tree, _, _) = crate::conservation::initial(&e, relation::Challenges::default())?;
    tree.program = Some(load(root.join("params/program.json"))?);
    let mut recursive: Option<RS> = None;
    let mut start = 0;
    let running = root.join(format!("{phase}-running.bin"));
    if phase == "prepare" && running.exists() {
        let prev: serde_json::Value = load(root.join("prepare-running.json"))?;
        start = prev["steps"].as_u64().ok_or("checkpoint count")? as usize;
        if start >= n {
            return Err("must extend checkpoint".into());
        }
        let rs: RS = bin_load(&running)?;
        let (out, _) = rs.verify(&pp, start, &z0n, &zs)?;
        old = out.into_iter().map(fq).collect();
        tree = load(root.join("prepare-tree.json"))?;
        if Fr::from(tree.live.len() as u64) != old[1] {
            return Err("checkpoint live count".into());
        }
        recursive = Some(rs);
    }
    let mut timings = vec![];
    for i in start..n {
        let p: Packet = load(root.join(format!("packets/event-{i}.json")))?;
        let t = Instant::now();
        let (next, advice) = relation::advance(&old, &p, &mut tree)?;
        let c = RelayCircuit {
            advice,
            next: next.clone(),
        };
        let check = ArkCS::new_ref();
        c.clone().generate_constraints(check.clone())?;
        if !check.is_satisfied()? {
            return Err(
                format!("unsatisfied step {i}: {:?}", check.which_is_unsatisfied()?).into(),
            );
        }
        let advice_ms = t.elapsed().as_secs_f64() * 1000.;
        let step = Step { circuit: c };
        let t = Instant::now();
        if recursive.is_none() {
            recursive = Some(RS::new(&pp, &step, &Secondary::default(), &z0n, &zs)?);
        }
        recursive
            .as_mut()
            .unwrap()
            .prove_step(&pp, &step, &Secondary::default())?;
        timings.push(
            json!({"event":i,"advice_ms":advice_ms,"fold_ms":t.elapsed().as_secs_f64()*1000.}),
        );
        old = next;
        if i % 16 == 0 {
            println!("{phase}: event {i}/{n}");
        }
    }
    let rs = recursive.ok_or("empty")?;
    let (out, _) = rs.verify(&pp, n, &z0n, &zs)?;
    if out.into_iter().map(fq).collect::<Vec<_>>() != old {
        return Err("native/IVC mismatch".into());
    }
    let t = Instant::now();
    let cert = CSN::prove(&pp, &pk, &rs)?;
    let compression_ms = t.elapsed().as_secs_f64() * 1000.;
    bin_save(&file, &cert)?;
    if phase == "prepare" {
        bin_save(&running, &rs)?;
        save(root.join("prepare-tree.json"), &tree)?;
        save(root.join("prepare-running.json"), &json!({"steps":n}))?;
    }
    save(
        root.join(format!("{phase}-{n}.json")),
        &json!({"steps":n,"resumed_from":start,"state":old.iter().map(encode).collect::<Vec<_>>(),"step_timings":timings,"compression_ms":compression_ms,"proof_bytes":fs::metadata(&file)?.len(),"private_witnesses_read":false,"local_proof_validity_in_step":false}),
    )?;
    Ok(old)
}
pub fn verify_pass(
    root: &Path,
    n: usize,
    phase: &str,
    r: relation::Challenges,
) -> Result<(Vec<Fr>, f64)> {
    let e: serde_json::Value = load(root.join(format!("expected-{n}.json")))?;
    if e["steps"].as_u64() != Some(n as u64) {
        return Err("trusted count".into());
    }
    let z0 = relation::initial(&e, r)?;
    let t = Instant::now();
    let vk: VK = bin_load(root.join("params/nova-vk.bin"))?;
    let cert: CSN = {
        use bincode::Options;
        let bytes=crate::wire::read_bounded(root.join(format!("{phase}-{n}.bin")),1024*1024)?;
        bincode::DefaultOptions::new().with_fixint_encoding().with_limit(1024*1024)
            .reject_trailing_bytes().deserialize(&bytes)?
    };
    let (out, _) = cert.verify(
        &vk,
        n,
        &z0.into_iter().map(nf).collect::<Vec<_>>(),
        &[SF::ZERO],
    )?;
    Ok((
        out.into_iter().map(fq).collect(),
        t.elapsed().as_secs_f64() * 1000.,
    ))
}
pub fn check_terminal(root: &Path, n: usize, out: &[Fr]) -> Result<()> {
    let e: serde_json::Value = load(root.join(format!("expected-{n}.json")))?;
    if out.len() != ARITY
        || out[0] != Fr::from(n as u64)
        || !out[3].is_zero()
        || !out[1].is_zero()
        || out[relation::READ_PRODUCT] != out[relation::WRITE_PRODUCT]
        || encode(&out[9]) != e["final"].as_str().ok_or("final")?
    {
        return Err("terminal task/output mismatch".into());
    }
    crate::selection::check_goal(&e, &out[relation::SELECTION..relation::PROGRAM_ROOT], true)?;
    let policy = load(root.join("policy.json"))?;
    let seals: Vec<crate::journal::Seal> = load(root.join("seals.json"))?;
    crate::journal::verify_seals(&policy, &e, &out[META..relation::BASE], &seals)
}
