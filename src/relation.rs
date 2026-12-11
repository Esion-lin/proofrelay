//! Public-statement state relation. Local proof validity is checked separately.
//! No private local witnesses are present in a relay's running IVC witness.
use crate::{
    crypto::*,
    local::{Packet, WIDTH},
    Result,
};
use ark_bn254::Fr;
use ark_ff::{One, Zero};
use ark_r1cs_std::{
    alloc::AllocVar,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use serde::{Deserialize, Serialize};
pub const META: usize = 10;
pub const BASE: usize = 14;
pub const DIGEST: usize = 14;
pub const CHALLENGE: usize = 15;
pub const POWER: usize = 16;
pub const SUMS: usize = 17;
pub const ALPHA: usize = SUMS + WIDTH;
pub const GAMMA: usize = ALPHA + 1;
pub const READ_PRODUCT: usize = ALPHA + 2;
pub const WRITE_PRODUCT: usize = ALPHA + 3;
pub const SELECTION: usize = ALPHA + 4;
pub const PROGRAM_ROOT: usize = SELECTION + 2;
pub const ARITY: usize = PROGRAM_ROOT + 1;
#[derive(Clone, Copy, Default)]
pub struct Challenges {
    pub r: Fr,
    pub alpha: Fr,
    pub gamma: Fr,
}
pub fn embed(x: Fr) -> Fr {
    x
}
pub(crate) fn hash_fold(x: &[Fr]) -> Fr {
    hash(x)
}
pub(crate) fn hash_fold_var(
    cs: ConstraintSystemRef<Fr>,
    x: &[FpVar<Fr>],
) -> std::result::Result<FpVar<Fr>, SynthesisError> {
    hash_var(cs, x)
}
pub fn initial(e: &serde_json::Value, c: Challenges) -> Result<Vec<Fr>> {
    crate::program::validate_profile(e)?;
    if crate::program::order_commit(e)? != decode::<Fr>(e["order"].as_str().ok_or("order")?)? {
        return Err("source program not bound into signed order context".into());
    }
    let (_, meta, write) = crate::conservation::initial(e, c)?;
    let mut z = [meta, crate::journal::initial_state(e)?].concat();
    z.extend([Fr::zero(), c.r, Fr::one()]);
    z.extend(vec![Fr::zero(); WIDTH]);
    z.extend([c.alpha, c.gamma, Fr::one(), write]);
    z.extend(crate::selection::initial(e)?);
    z.push(decode(e["program_root"].as_str().ok_or("program root")?)?);
    Ok(z)
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Advice {
    pub old: Vec<String>,
    pub packet: Packet,
    pub ledger: crate::conservation::Advice,
}
#[derive(Clone)]
pub struct RelayCircuit {
    pub advice: Advice,
    pub next: Vec<Fr>,
}
pub fn advance(
    old: &[Fr],
    p: &Packet,
    tree: &mut crate::conservation::Machine,
) -> Result<(Vec<Fr>, Advice)> {
    if old.len() != ARITY {
        return Err("state width".into());
    }

    let journal = crate::journal::advance(&old[META..BASE], p)?;
    let (meta, ledger, products) = tree.step(old, p)?;
    let x = p.inputs()?;
    let rows = if cfg!(feature = "nova-public-baseline") { Vec::new() } else {
        ledger.inputs.iter().map(|t| t_fields(t)).collect::<Result<Vec<_>>>()?.concat()
    };
    let tag = if cfg!(feature = "nova-public-baseline") { 0x4e424c3231u64 } else { 0x524c4334u64 };
    let digest = hash(
        &[
            vec![Fr::from(tag), old[DIGEST], old[0]],
            x.clone(),
            rows,
        ]
        .concat(),
    );
    let mut next = [
        meta,
        journal,
        vec![digest, old[CHALLENGE], old[POWER] * old[CHALLENGE]],
    ]
    .concat();
    for j in 0..WIDTH {
        next.push(old[SUMS + j] + old[POWER] * x[j]);
    }
    next.extend([old[ALPHA], old[GAMMA], products[0], products[1]]);
    next.extend(crate::selection::advance(&old[SELECTION..PROGRAM_ROOT], p)?);
    next.push(old[PROGRAM_ROOT]);
    Ok((
        next,
        Advice {
            old: old.iter().map(encode).collect(),
            packet: p.clone(),
            ledger,
        },
    ))
}
impl ConstraintSynthesizer<Fr> for RelayCircuit {
    fn generate_constraints(
        self,
        cs: ConstraintSystemRef<Fr>,
    ) -> std::result::Result<(), SynthesisError> {
        if self.advice.old.len() != ARITY || self.next.len() != ARITY {
            return Err(SynthesisError::Unsatisfiable);
        }
        let z = self
            .advice
            .old
            .iter()
            .map(|s| {
                FpVar::new_input(cs.clone(), || {
                    decode::<Fr>(s).map_err(|_| SynthesisError::Unsatisfiable)
                })
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let out = self
            .next
            .iter()
            .map(|v| FpVar::new_input(cs.clone(), || Ok(*v)))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let x = self
            .advice
            .packet
            .inputs()
            .map_err(|_| SynthesisError::Unsatisfiable)?;
        let inp = x
            .iter()
            .map(|v| FpVar::new_witness(cs.clone(), || Ok(*v)))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let rows = crate::conservation::constrain(cs.clone(), &z, &out, &inp, &self.advice.ledger)?;
        crate::journal::constrain(&z[META..BASE], &out[META..BASE], &inp)?;
        crate::selection::constrain(
            &z[SELECTION..PROGRAM_ROOT],
            &out[SELECTION..PROGRAM_ROOT],
            &inp,
        )?;
        let rows = if cfg!(feature = "nova-public-baseline") { Vec::new() } else { rows };
        let tag = if cfg!(feature = "nova-public-baseline") { 0x4e424c3231u64 } else { 0x524c4334u64 };
        let digest = hash_var(
            cs,
            &[
                vec![
                    FpVar::constant(Fr::from(tag)),
                    z[DIGEST].clone(),
                    z[0].clone(),
                ],
                inp.clone(),
                rows,
            ]
            .concat(),
        )?;
        out[DIGEST].enforce_equal(&digest)?;
        out[CHALLENGE].enforce_equal(&z[CHALLENGE])?;
        out[PROGRAM_ROOT].enforce_equal(&z[PROGRAM_ROOT])?;
        out[ALPHA].enforce_equal(&z[ALPHA])?;
        out[GAMMA].enforce_equal(&z[GAMMA])?;
        out[POWER].enforce_equal(&(&z[POWER] * &z[CHALLENGE]))?;
        for j in 0..WIDTH {
            out[SUMS + j].enforce_equal(&(&z[SUMS + j] + &z[POWER] * &inp[j]))?;
        }
        Ok(())
    }
}

fn t_fields(t: &crate::conservation::Token) -> Result<Vec<Fr>> {
    Ok([
        vec![Fr::from(t.id), Fr::from(t.created)],
        t.record
            .iter()
            .map(|s| decode(s))
            .collect::<Result<Vec<Fr>>>()?,
    ]
    .concat())
}
