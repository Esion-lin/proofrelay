//! COST-ONLY HISTORICAL ABLATION. Not registered by the production verifier.
//! Normalized quadratic folding of a fixed-key Groth16 verification relation.
//! Every coefficient is frozen before a 128-bit Fiat--Shamir challenge. A mandatory
//! final pairing checks the accumulated relation. This research composition is unaudited.
use crate::{
    crypto::*,
    local::{Packet, WIDTH},
    Result,
};
use ark_bn254::{g1, g2, Bn254, Fq, Fq12, Fq12Config, Fq2, Fq2Config, Fq6, Fr, G1Affine, G2Affine};
use ark_crypto_primitives::sponge::{
    constraints::CryptographicSpongeVar,
    poseidon::{
        constraints::PoseidonSpongeVar, traits::find_poseidon_ark_and_mds, PoseidonConfig,
        PoseidonSponge,
    },
    CryptographicSponge,
};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup};
use ark_ff::{BigInteger, Field, One, PrimeField, Zero};
use ark_groth16::{Proof, VerifyingKey};
use ark_r1cs_std::select::CondSelectGadget;
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, fp12::Fp12Var, fp2::Fp2Var, FieldVar},
    groups::{curves::short_weierstrass::ProjectiveVar, CurveVar},
    ToBitsGadget,
};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::sync::OnceLock;

pub const META: usize = 14;
pub const ARITY: usize = 40;
type G1V = ProjectiveVar<g1::Config, FpVar<Fq>>;
type G2V = ProjectiveVar<g2::Config, Fp2Var<Fq2Config>>;
type GTV = Fp12Var<Fq12Config>;
pub fn embed(x: Fr) -> Fq {
    Fq::from_le_bytes_mod_order(&x.into_bigint().to_bytes_le())
}
fn config_fold() -> &'static PoseidonConfig<Fq> {
    static C: OnceLock<PoseidonConfig<Fq>> = OnceLock::new();
    C.get_or_init(|| {
        let (a, m) = find_poseidon_ark_and_mds::<Fq>(Fq::MODULUS_BIT_SIZE as u64, 2, 8, 57, 0);
        PoseidonConfig::new(8, 57, 5, m, a, 2, 1)
    })
}
pub(crate) fn hash_fold(v: &[Fq]) -> Fq {
    let mut s = PoseidonSponge::new(config_fold());
    s.absorb(&v.to_vec());
    s.squeeze_field_elements::<Fq>(1)[0]
}
fn vk_tag(vk: &VerifyingKey<Bn254>) -> Fq {
    Fq::from_le_bytes_mod_order(&Sha256::digest(hex::decode(encode(vk)).unwrap()))
}
pub(crate) fn hash_fold_var(
    cs: ConstraintSystemRef<Fq>,
    v: &[FpVar<Fq>],
) -> std::result::Result<FpVar<Fq>, SynthesisError> {
    let mut s = PoseidonSpongeVar::new(cs, config_fold());
    s.absorb(&v.to_vec())?;
    Ok(s.squeeze_field_elements(1)?[0].clone())
}
pub fn gt_words(e: Fq12) -> Vec<Fq> {
    vec![
        e.c0.c0.c0, e.c0.c0.c1, e.c0.c1.c0, e.c0.c1.c1, e.c0.c2.c0, e.c0.c2.c1, e.c1.c0.c0,
        e.c1.c0.c1, e.c1.c1.c0, e.c1.c1.c1, e.c1.c2.c0, e.c1.c2.c1,
    ]
}
fn gt_from(v: &[Fq]) -> Fq12 {
    Fq12::new(
        Fq6::new(
            Fq2::new(v[0], v[1]),
            Fq2::new(v[2], v[3]),
            Fq2::new(v[4], v[5]),
        ),
        Fq6::new(
            Fq2::new(v[6], v[7]),
            Fq2::new(v[8], v[9]),
            Fq2::new(v[10], v[11]),
        ),
    )
}
fn g1_words(p: G1Affine) -> Vec<Fq> {
    if p.infinity {
        vec![Fq::zero(), Fq::one(), Fq::one()]
    } else {
        vec![p.x, p.y, Fq::zero()]
    }
}
fn g2_words(p: G2Affine) -> Vec<Fq> {
    if p.infinity {
        vec![Fq::zero(), Fq::zero(), Fq::one(), Fq::zero(), Fq::one()]
    } else {
        vec![p.x.c0, p.x.c1, p.y.c0, p.y.c1, Fq::zero()]
    }
}
fn g1_from(v: &[Fq]) -> Result<G1Affine> {
    if v[2] == Fq::one() {
        if v[0] != Fq::zero() || v[1] != Fq::one() {
            return Err("noncanonical infinity".into());
        }
        return Ok(G1Affine::zero());
    }
    if !v[2].is_zero() {
        return Err("invalid infinity bit".into());
    }
    let p = G1Affine::new_unchecked(v[0], v[1]);
    if !p.is_on_curve() || !p.is_in_correct_subgroup_assuming_on_curve() {
        return Err("bad G1 state".into());
    }
    Ok(p)
}
fn g2_from(v: &[Fq]) -> Result<G2Affine> {
    if v[4] == Fq::one() {
        if v[..4] != [Fq::zero(), Fq::zero(), Fq::one(), Fq::zero()] {
            return Err("noncanonical G2 infinity".into());
        }
        return Ok(G2Affine::zero());
    }
    if !v[4].is_zero() {
        return Err("invalid infinity bit".into());
    }
    let p = G2Affine::new_unchecked(Fq2::new(v[0], v[1]), Fq2::new(v[2], v[3]));
    if !p.is_on_curve() || !p.is_in_correct_subgroup_assuming_on_curve() {
        return Err("bad G2 state".into());
    }
    Ok(p)
}
pub fn instance(vk: &VerifyingKey<Bn254>, p: &Packet) -> Result<G1Affine> {
    let inputs = p.inputs()?;
    if vk.gamma_abc_g1.len() != inputs.len() + 1 {
        return Err("VK input size".into());
    }
    let mut l = vk.gamma_abc_g1[0].into_group();
    for (i, x) in inputs.iter().enumerate() {
        l += vk.gamma_abc_g1[i + 1] * *x
    }
    Ok(l.into_affine())
}
#[derive(Clone)]
pub struct Acc {
    pub a: G1Affine,
    pub b: G2Affine,
    pub c: G1Affine,
    pub l: G1Affine,
    pub e: Fq12,
}
impl Acc {
    pub fn new(vk: &VerifyingKey<Bn254>, p: &Packet) -> Result<Self> {
        let proof: Proof<Bn254> = decode(&p.proof)?;
        Ok(Self {
            a: proof.a,
            b: proof.b,
            c: proof.c,
            l: instance(vk, p)?,
            e: Fq12::one(),
        })
    }
    pub fn words(&self) -> Vec<Fq> {
        [
            g1_words(self.a),
            g2_words(self.b),
            g1_words(self.c),
            g1_words(self.l),
            gt_words(self.e),
        ]
        .concat()
    }
    pub fn from_words(w: &[Fq]) -> Result<Self> {
        if w.len() != 26 {
            return Err("accumulator width".into());
        }
        let e = gt_from(&w[14..]);
        if e.is_zero() || e.pow(Fr::MODULUS) != Fq12::one() {
            return Err("GT subgroup".into());
        }
        Ok(Self {
            a: g1_from(&w[0..3])?,
            b: g2_from(&w[3..8])?,
            c: g1_from(&w[8..11])?,
            l: g1_from(&w[11..14])?,
            e,
        })
    }
    pub fn decide(&self, vk: &VerifyingKey<Bn254>) -> bool {
        Bn254::pairing(self.a, self.b).0
            == self.e
                * Bn254::pairing(vk.alpha_g1, vk.beta_g2).0
                * Bn254::pairing(self.l, vk.gamma_g2).0
                * Bn254::pairing(self.c, vk.delta_g2).0
    }
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Advice {
    pub old: Vec<String>,
    pub packet: Packet,
    pub cross: String,
    pub ledger: crate::ledger::LedgerAdvice,
}
fn challenge_input(vk: &VerifyingKey<Bn254>, old: &[Fq], p: &Packet, t: Fq12) -> Result<Vec<Fq>> {
    let proof: Proof<Bn254> = decode(&p.proof)?;
    Ok([
        vec![Fq::from(0x5052464f4c44u64), vk_tag(vk)],
        old.to_vec(),
        p.inputs()?.into_iter().map(embed).collect(),
        g1_words(proof.a),
        g2_words(proof.b),
        g1_words(proof.c),
        gt_words(t),
    ]
    .concat())
}
fn challenge(vk: &VerifyingKey<Bn254>, old: &[Fq], p: &Packet, t: Fq12) -> Result<Fr> {
    let h = hash_fold(&challenge_input(vk, old, p, t)?);
    Ok(Fr::from_le_bytes_mod_order(
        &h.into_bigint().to_bytes_le()[..16],
    ))
}
pub fn advance(
    vk: &VerifyingKey<Bn254>,
    old: &[Fq],
    p: &Packet,
    tree: &mut crate::ledger::Tree,
) -> Result<(Vec<Fq>, Advice)> {
    if old.len() != ARITY {
        return Err("state size".into());
    }
    crate::ledger::check_native(&old[..META], p, tree)?;
    let acc = Acc::from_words(&old[META..])?;
    let incoming: Proof<Bn254> = decode(&p.proof)?;
    let l = instance(vk, p)?;
    let da = incoming.a - acc.a;
    let db = incoming.b - acc.b;
    let dl = l - acc.l;
    let dc = incoming.c - acc.c;
    let t = Bn254::pairing(da, acc.b).0
        * Bn254::pairing(acc.a, db).0
        * (Bn254::pairing(dl, vk.gamma_g2).0 * Bn254::pairing(dc, vk.delta_g2).0)
            .inverse()
            .ok_or("zero pairing")?;
    let r = challenge(vk, old, p, t)?;
    if r.is_zero() || r == Fr::one() {
        return Err("degenerate challenge; re-randomize local proof".into());
    }
    let next = Acc {
        a: (acc.a + da * r).into_affine(),
        b: (acc.b + db * r).into_affine(),
        c: (acc.c + dc * r).into_affine(),
        l: (acc.l + dl * r).into_affine(),
        e: acc.e
            * (t * (acc.e * t)
                .pow(r.into_bigint())
                .inverse()
                .ok_or("zero GT")?)
            .pow(r.into_bigint()),
    };
    let (mut meta, ledger) = crate::ledger::advance(&old[..META], p, tree)?;
    meta[10..14].copy_from_slice(&crate::journal::advance(&old[10..14], p)?);
    let out = [meta, next.words()].concat();
    let advice = Advice {
        old: old.iter().map(encode).collect(),
        packet: p.clone(),
        cross: encode(&t),
        ledger,
    };
    Ok((out, advice))
}
fn words_g1(v: &G1V) -> std::result::Result<Vec<FpVar<Fq>>, SynthesisError> {
    let a = v.to_affine()?;
    Ok(vec![a.x, a.y, FpVar::from(a.infinity)])
}
fn words_g2(v: &G2V) -> std::result::Result<Vec<FpVar<Fq>>, SynthesisError> {
    let a = v.to_affine()?;
    Ok(vec![
        a.x.c0,
        a.x.c1,
        a.y.c0,
        a.y.c1,
        FpVar::from(a.infinity),
    ])
}
fn words_gt(v: &GTV) -> Vec<FpVar<Fq>> {
    vec![
        v.c0.c0.c0.clone(),
        v.c0.c0.c1.clone(),
        v.c0.c1.c0.clone(),
        v.c0.c1.c1.clone(),
        v.c0.c2.c0.clone(),
        v.c0.c2.c1.clone(),
        v.c1.c0.c0.clone(),
        v.c1.c0.c1.clone(),
        v.c1.c1.c0.clone(),
        v.c1.c1.c1.clone(),
        v.c1.c2.c0.clone(),
        v.c1.c2.c1.clone(),
    ]
}
fn bind(a: &[FpVar<Fq>], b: &[FpVar<Fq>]) -> std::result::Result<(), SynthesisError> {
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(b) {
        x.enforce_equal(y)?
    }
    Ok(())
}

fn full_mul_g1(x: &G1V, bits: &[Boolean<Fq>]) -> std::result::Result<G1V, SynthesisError> {
    let mut base = x.clone();
    let mut result = G1V::zero();
    for bit in bits {
        let sum = &result + &base;
        result = G1V::conditionally_select(bit, &sum, &result)?;
        base.double_in_place()?
    }
    Ok(result)
}
fn full_mul_g2(x: &G2V, bits: &[Boolean<Fq>]) -> std::result::Result<G2V, SynthesisError> {
    let mut base = x.clone();
    let mut result = G2V::zero();
    for bit in bits {
        let sum = &result + &base;
        result = G2V::conditionally_select(bit, &sum, &result)?;
        base.double_in_place()?
    }
    Ok(result)
}
#[derive(Clone)]
pub struct FoldCircuit {
    pub vk: VerifyingKey<Bn254>,
    pub advice: Advice,
    pub next: Vec<Fq>,
}
impl ConstraintSynthesizer<Fq> for FoldCircuit {
    fn generate_constraints(
        self,
        cs: ConstraintSystemRef<Fq>,
    ) -> std::result::Result<(), SynthesisError> {
        let old: Vec<Fq> = self.advice.old.iter().map(|s| decode(s).unwrap()).collect();
        let native = Acc::from_words(&old[META..]).map_err(|_| SynthesisError::Unsatisfiable)?;
        // The first 2*ARITY R1CS instances are mapped exactly to Nova's input/output state.
        let z: Vec<_> = old
            .iter()
            .map(|v| FpVar::new_input(cs.clone(), || Ok(*v)))
            .collect::<std::result::Result<_, _>>()?;
        let output: Vec<_> = self
            .next
            .iter()
            .map(|v| FpVar::new_input(cs.clone(), || Ok(*v)))
            .collect::<std::result::Result<_, _>>()?;
        let values = self
            .advice
            .packet
            .inputs()
            .map_err(|_| SynthesisError::Unsatisfiable)?;
        let mut inp = vec![];
        let mut bits = vec![];
        for x in values {
            let b = x.into_bigint().to_bits_le();
            let bv: Vec<_> = b[..Fr::MODULUS_BIT_SIZE as usize]
                .iter()
                .map(|b| Boolean::new_witness(cs.clone(), || Ok(*b)))
                .collect::<std::result::Result<_, _>>()?;
            canonical_bits::<Fr, Fq>(&bv)?;
            inp.push(Boolean::le_bits_to_fp_var(&bv)?);
            bits.push(bv);
        }
        crate::ledger::constrain(
            cs.clone(),
            &z[..10],
            &output[..10],
            &inp,
            &self.advice.ledger,
        )?;
        crate::journal::constrain(&z[10..14], &output[10..14], &inp)?;
        let a = G1V::new_witness(cs.clone(), || Ok(native.a))?;
        let b = G2V::new_witness(cs.clone(), || Ok(native.b))?;
        let c = G1V::new_witness(cs.clone(), || Ok(native.c))?;
        let l = G1V::new_witness(cs.clone(), || Ok(native.l))?;
        let e = GTV::new_witness(cs.clone(), || Ok(native.e))?;
        bind(
            &[
                words_g1(&a)?,
                words_g2(&b)?,
                words_g1(&c)?,
                words_g1(&l)?,
                words_gt(&e),
            ]
            .concat(),
            &z[META..],
        )?;
        let proof: Proof<Bn254> =
            decode(&self.advice.packet.proof).map_err(|_| SynthesisError::Unsatisfiable)?;
        let na = G1V::new_witness(cs.clone(), || Ok(proof.a))?;
        let nb = G2V::new_witness(cs.clone(), || Ok(proof.b))?;
        let nc = G1V::new_witness(cs.clone(), || Ok(proof.c))?;
        // Explicit order check: do not depend solely on the allocator's cofactor strategy.
        let subgroup_bits: Vec<_> = Fr::MODULUS
            .to_bits_le()
            .into_iter()
            .map(Boolean::constant)
            .collect();
        full_mul_g2(&nb, &subgroup_bits)?.enforce_equal(&G2V::zero())?;
        full_mul_g2(&b, &subgroup_bits)?.enforce_equal(&G2V::zero())?;
        let mut nl = G1V::new_constant(cs.clone(), self.vk.gamma_abc_g1[0])?;
        for i in 0..WIDTH {
            let q = G1V::new_constant(cs.clone(), self.vk.gamma_abc_g1[i + 1])?;
            nl += q.scalar_mul_le(bits[i].iter())?
        }
        let t = GTV::new_witness(cs.clone(), || {
            decode::<Fq12>(&self.advice.cross).map_err(|_| SynthesisError::Unsatisfiable)
        })?;
        // A prime-order GT is essential to the quadratic challenge argument.
        let order_bits: Vec<_> = Fr::MODULUS
            .to_bits_le()
            .into_iter()
            .map(Boolean::constant)
            .collect();
        t.pow_le(&order_bits)?
            .enforce_equal(&GTV::constant(Fq12::one()))?;
        let transcript = [
            vec![
                FpVar::constant(Fq::from(0x5052464f4c44u64)),
                FpVar::constant(vk_tag(&self.vk)),
            ],
            z.clone(),
            inp,
            words_g1(&na)?,
            words_g2(&nb)?,
            words_g1(&nc)?,
            words_gt(&t),
        ]
        .concat();
        let h = hash_fold_var(cs.clone(), &transcript)?;
        let allbits = h.to_bits_le()?;
        let rb = &allbits[..128];
        let r = Boolean::le_bits_to_fp_var(rb)?;
        r.is_eq(&FpVar::constant(Fq::zero()))?
            .enforce_equal(&Boolean::FALSE)?;
        r.is_eq(&FpVar::constant(Fq::one()))?
            .enforce_equal(&Boolean::FALSE)?;
        let aa = &a + full_mul_g1(&(&na - &a), rb)?;
        let bb = &b + full_mul_g2(&(&nb - &b), rb)?;
        let cc = &c + full_mul_g1(&(&nc - &c), rb)?;
        let ll = &l + full_mul_g1(&(&nl - &l), rb)?;
        let et = &e * &t;
        let inner = &t * et.pow_le(rb)?.inverse()?;
        let ee = &e * inner.pow_le(rb)?;
        let actual = [
            words_g1(&aa)?,
            words_g2(&bb)?,
            words_g1(&cc)?,
            words_g1(&ll)?,
            words_gt(&ee),
        ]
        .concat();
        bind(&actual, &output[META..])?;
        Ok(())
    }
}

pub fn measure(root: &std::path::Path) -> Result<serde_json::Value> {
    use ark_relations::r1cs::ConstraintSystem;
    let vk = load_bin(root.join("params/local.vk"))?;
    let p: Packet = load(root.join("genesis.json"))?;
    let e = load(root.join("expected.json"))?;
    let mut tree = crate::ledger::Tree::initial(&e)?;
    let first = [
        crate::ledger::initial_meta(&e, &tree)?,
        crate::journal::initial_state(&e)?,
    ]
    .concat();
    let old = [first.clone(), Acc::new(&vk, &p)?.words()].concat();
    let (next, advice) = advance(&vk, &old, &p, &mut tree)?;
    let cs = ConstraintSystem::new_ref();
    FoldCircuit {
        vk: vk.clone(),
        advice,
        next: next.clone(),
    }
    .generate_constraints(cs.clone())?;
    if !cs.is_satisfied()? {
        return Err("legacy ablation unsatisfied".into());
    }
    let mut tree = crate::ledger::Tree::initial(&e)?;
    let (exact, a) = crate::relation::advance(&vk, &first, &p, &mut tree)?;
    if exact != next[..14] {
        return Err("different task/journal result".into());
    }
    let ex = ConstraintSystem::new_ref();
    crate::relation::RelayCircuit {
        vk,
        advice: a,
        next: exact,
    }
    .generate_constraints(ex.clone())?;
    if !ex.is_satisfied()? {
        return Err("exact ablation unsatisfied".into());
    }
    Ok(
        serde_json::json!({"status":"pass","scope":"matched satisfied R1CS cost; not a benchmark or security claim for the historical fold","same_local_certificate":true,"same_task_and_journal_outputs":true,"public_input_width":crate::local::WIDTH,"exact_constraints":ex.num_constraints(),"deferred_constraints":cs.num_constraints(),"exact_state_fields":14,"deferred_state_fields":40}),
    )
}
