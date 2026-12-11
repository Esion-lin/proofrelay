//! Exact BN254 Groth16 verifier over Fq. Pairing formulas are adapted from
//! ark-ec 0.4.2 models/bn/{mod,g2}.rs (MIT OR Apache-2.0); see THIRD_PARTY.txt.
//! No Miller-loop coefficients or cross terms are accepted as unchecked advice.
use ark_bn254::{g1, g2, Bn254, Config, Fq, Fq12, Fq12Config, Fq2, Fq2Config, Fr};
use ark_ec::{bn::BnConfig, short_weierstrass::SWCurveConfig, AffineRepr};
use ark_ff::{BigInteger, Field, One, PrimeField};
use ark_groth16::VerifyingKey;
use ark_r1cs_std::{
    eq::EqGadget,
    fields::{fp::FpVar, fp12::Fp12Var, fp2::Fp2Var, FieldVar},
    groups::{curves::short_weierstrass::ProjectiveVar, CurveVar},
    select::CondSelectGadget,
};
use ark_relations::r1cs::SynthesisError;
pub type V1 = ProjectiveVar<g1::Config, FpVar<Fq>>;
pub type V2 = ProjectiveVar<g2::Config, Fp2Var<Fq2Config>>;
type V = Fp2Var<Fq2Config>;
type T = Fp12Var<Fq12Config>;
type Line = (V, V, V);
type R<T> = Result<T, SynthesisError>;
#[derive(Clone)]
struct Hom {
    x: V,
    y: V,
    z: V,
}
impl Hom {
    fn double(&mut self) -> R<Line> {
        let a = (&self.x * &self.y) * Fq2::new(Fq::from(2).inverse().unwrap(), Fq::from(0));
        let b = self.y.square()?;
        let c = self.z.square()?;
        let e = (&c.double()? + &c) * g2::Config::COEFF_B;
        let f = e.double()? + &e;
        let g = (&b + &f) * Fq2::new(Fq::from(2).inverse().unwrap(), Fq::from(0));
        let h = (&self.y + &self.z).square()? - (&b + &c);
        let i = &e - &b;
        let j = self.x.square()?;
        self.x = &a * (&b - &f);
        let es = e.square()?;
        self.y = g.square()? - (&es.double()? + &es);
        self.z = &b * &h;
        Ok((h.negate()?, j.double()? + j, i))
    }
    fn add(&mut self, q: &(V, V)) -> R<Line> {
        let theta = &self.y - (&q.1 * &self.z);
        let lambda = &self.x - (&q.0 * &self.z);
        let c = theta.square()?;
        let d = lambda.square()?;
        let e = &lambda * &d;
        let f = &self.z * &c;
        let g = &self.x * &d;
        let h = &e + &f - g.double()?;
        self.x = &lambda * &h;
        self.y = &theta * (&g - &h) - (&e * &self.y);
        self.z *= &e;
        let j = &theta * &q.0 - (&lambda * &q.1);
        Ok((lambda, theta.negate()?, j))
    }
}
fn characteristic(q: &(V, V)) -> R<(V, V)> {
    Ok((
        q.0.frobenius_map(1)? * Config::TWIST_MUL_BY_Q_X,
        q.1.frobenius_map(1)? * Config::TWIST_MUL_BY_Q_Y,
    ))
}
fn prepare(q: &(V, V)) -> R<Vec<Line>> {
    let mut r = Hom {
        x: q.0.clone(),
        y: q.1.clone(),
        z: V::one(),
    };
    let neg = (q.0.clone(), q.1.negate()?);
    let mut lines = vec![];
    for bit in Config::ATE_LOOP_COUNT.iter().rev().skip(1) {
        lines.push(r.double()?);
        match bit {
            1 => lines.push(r.add(q)?),
            -1 => lines.push(r.add(&neg)?),
            _ => {}
        }
    }
    let q1 = characteristic(q)?;
    let mut q2 = characteristic(&q1)?;
    q2.1 = q2.1.negate()?;
    lines.push(r.add(&q1)?);
    lines.push(r.add(&q2)?);
    Ok(lines)
}
fn ell(f: &T, c: &Line, p: &(FpVar<Fq>, FpVar<Fq>)) -> R<T> {
    let c0 = V::new(&c.0.c0 * &p.1, &c.0.c1 * &p.1);
    let c1 = V::new(&c.1.c0 * &p.0, &c.1.c1 * &p.0);
    f.mul_by_034(&c0, &c1, &c.2)
}
fn exp_neg_x(f: &T) -> R<T> {
    f.optimized_cyclotomic_exp(Config::X)?.unitary_inverse()
}
fn final_exp(f: &T) -> R<T> {
    // Exact arkworks BN final exponentiation. The easy part establishes the
    // cyclotomic precondition before using optimized cyclotomic squaring.
    let a = f.unitary_inverse()? * f.inverse()?;
    let r = a.frobenius_map(2)? * &a;
    let y0 = exp_neg_x(&r)?;
    let y1 = y0.cyclotomic_square()?;
    let y2 = y1.cyclotomic_square()?;
    let y3 = &y2 * &y1;
    let y4 = exp_neg_x(&y3)?;
    let y5 = y4.cyclotomic_square()?;
    let y6 = exp_neg_x(&y5)?.unitary_inverse()?;
    let y3 = y3.unitary_inverse()?;
    let y7 = y6 * &y4;
    let y8 = y7 * y3;
    let y9 = &y8 * &y1;
    let y10 = &y8 * &y4;
    let y11 = y10 * &r;
    let y13 = y9.frobenius_map(1)? * y11;
    let y14 = y8.frobenius_map(2)? * y13;
    Ok((r.unitary_inverse()? * &y9).frobenius_map(3)? * y14)
}
pub fn product(pairs: &[(V1, V2)]) -> R<T> {
    let mut prepared = vec![];
    for (p, q) in pairs {
        let a = p.to_affine()?;
        let b = q.to_affine()?;
        // An infinity pair contributes 1. Substitute a fixed generator into the
        // Miller formulas, then select 1 on each line to keep one fixed shape.
        let skip = a.infinity.or(&b.infinity)?;
        let ga = ark_bn254::G1Affine::generator();
        let gb = ark_bn254::G2Affine::generator();
        let px = FpVar::conditionally_select(&a.infinity, &FpVar::constant(ga.x), &a.x)?;
        let py = FpVar::conditionally_select(&a.infinity, &FpVar::constant(ga.y), &a.y)?;
        let qx = V::conditionally_select(&b.infinity, &V::constant(gb.x), &b.x)?;
        let qy = V::conditionally_select(&b.infinity, &V::constant(gb.y), &b.y)?;
        prepared.push(((px, py), prepare(&(qx, qy))?, skip));
    }
    let mut f = T::one();
    let mut at = 0;
    let consume = |f: T, at: usize| -> R<T> {
        let mut out = f;
        for (p, c, skip) in &prepared {
            let line = ell(&T::one(), &c[at], p)?;
            let line = T::conditionally_select(skip, &T::one(), &line)?;
            out *= line;
        }
        Ok(out)
    };
    for i in (1..Config::ATE_LOOP_COUNT.len()).rev() {
        if i != Config::ATE_LOOP_COUNT.len() - 1 {
            f = f.square()?;
        }
        f = consume(f, at)?;
        at += 1;
        if Config::ATE_LOOP_COUNT[i - 1] != 0 {
            f = consume(f, at)?;
            at += 1;
        }
    }
    f = consume(f, at)?;
    at += 1;
    f = consume(f, at)?;
    final_exp(&f)
}
pub fn enforce_g2_order(q: &V2) -> R<()> {
    let mut base = q.clone();
    let mut result = V2::zero();
    for bit in Fr::MODULUS.to_bits_le() {
        if bit {
            result += &base;
        }
        base.double_in_place()?;
    }
    result.enforce_equal(&V2::zero())
}
pub fn verify(vk: &VerifyingKey<Bn254>, a: &V1, b: &V2, c: &V1, l: &V1) -> R<()> {
    use ark_r1cs_std::alloc::AllocVar;
    use ark_r1cs_std::R1CSVar;
    let cs = a.cs().or(b.cs()).or(c.cs());
    enforce_g2_order(b)?;
    let gamma = V2::new_constant(cs.clone(), vk.gamma_g2)?;
    let delta = V2::new_constant(cs.clone(), vk.delta_g2)?;
    let beta = V2::new_constant(cs.clone(), vk.beta_g2)?;
    let alpha = V1::new_constant(cs, vk.alpha_g1)?;
    product(&[
        (a.clone(), b.clone()),
        (l.negate()?, gamma),
        (c.negate()?, delta),
        (alpha.negate()?, beta),
    ])?
    .enforce_equal(&T::constant(Fq12::one()))
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_bn254::{G1Projective, G2Projective};
    use ark_ec::{pairing::Pairing, CurveGroup, Group};
    use ark_ff::UniformRand;
    use ark_r1cs_std::{alloc::AllocVar, R1CSVar};
    use ark_relations::r1cs::ConstraintSystem;
    use rand::rngs::OsRng;
    #[test]
    fn exact_pairing_matches_native_and_handles_identity() {
        for seed in 0..4 {
            let p = (G1Projective::generator() * Fr::rand(&mut OsRng)).into_affine();
            let q = (G2Projective::generator() * Fr::rand(&mut OsRng)).into_affine();
            let mut inputs = vec![(p, q), (-p, q)];
            if seed == 1 {
                inputs.pop();
            }
            if seed == 2 {
                inputs.push((ark_bn254::G1Affine::zero(), q));
            }
            if seed == 3 {
                inputs.push((p, ark_bn254::G2Affine::zero()));
            }
            let cs = ConstraintSystem::new_ref();
            let vars = inputs
                .iter()
                .map(|(a, b)| {
                    (
                        V1::new_witness(cs.clone(), || Ok(*a)).unwrap(),
                        V2::new_witness(cs.clone(), || Ok(*b)).unwrap(),
                    )
                })
                .collect::<Vec<_>>();
            let v = product(&vars).unwrap();
            let expected =
                Bn254::multi_pairing(inputs.iter().map(|x| x.0), inputs.iter().map(|x| x.1)).0;
            assert_eq!(v.value().unwrap(), expected);
            assert!(cs.is_satisfied().unwrap());
            println!("pairing case {seed}: {} constraints", cs.num_constraints());
        }
    }
}
#[cfg(test)]
mod certificate_tests {
    use super::*;
    use ark_bn254::{G1Projective, G2Affine};
    use ark_ec::{CurveGroup, Group};
    use ark_ff::UniformRand;
    use ark_groth16::{prepare_verifying_key, Groth16};
    use ark_r1cs_std::alloc::AllocVar;
    use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem, ConstraintSystemRef};
    use rand::rngs::OsRng;
    #[derive(Clone)]
    struct Square(Fr);
    impl ConstraintSynthesizer<Fr> for Square {
        fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> R<()> {
            let y = cs.new_input_variable(|| Ok(self.0 * self.0))?;
            let x = cs.new_witness_variable(|| Ok(self.0))?;
            cs.enforce_constraint(
                ark_relations::lc!() + x,
                ark_relations::lc!() + x,
                ark_relations::lc!() + y,
            )
        }
    }
    #[test]
    fn groth16_native_and_exact_circuit_agree_on_valid_and_adversarial_inputs() {
        let mut rng = OsRng;
        let pk = Groth16::<Bn254>::generate_random_parameters_with_reduction(
            Square(Fr::from(7)),
            &mut rng,
        )
        .unwrap();
        for _ in 0..4 {
            let x = Fr::rand(&mut rng);
            let proof =
                Groth16::<Bn254>::create_random_proof_with_reduction(Square(x), &pk, &mut rng)
                    .unwrap();
            for kind in 0..4 {
                let mut p = proof.clone();
                let y = if kind == 1 {
                    x * x + Fr::from(1)
                } else {
                    x * x
                };
                if kind == 2 {
                    p.c = (p.c + G1Projective::generator()).into_affine();
                }
                if kind == 3 {
                    p.b = G2Affine::zero();
                }
                let expected =
                    Groth16::<Bn254>::verify_proof(&prepare_verifying_key(&pk.vk), &p, &[y])
                        .unwrap();
                assert_eq!(expected, kind == 0);
                let cs = ConstraintSystem::new_ref();
                let a = V1::new_witness(cs.clone(), || Ok(p.a)).unwrap();
                let b = V2::new_witness(cs.clone(), || Ok(p.b)).unwrap();
                let c = V1::new_witness(cs.clone(), || Ok(p.c)).unwrap();
                let l = (pk.vk.gamma_abc_g1[0] + pk.vk.gamma_abc_g1[1] * y).into_affine();
                let lv = V1::new_witness(cs.clone(), || Ok(l)).unwrap();
                verify(&pk.vk, &a, &b, &c, &lv).unwrap();
                assert_eq!(cs.is_satisfied().unwrap(), expected);
            }
        }
    }
}
