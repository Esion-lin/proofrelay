//! Transparent Dory reduction, independently implemented from Lee (TCC2021),
//! Sections3.2--4.3. No hiding blinds: the witnesses here are PUBLIC local proofs.
//! Scalar-vector extensions are derived from the stated inner products (the
//! preprint's E1-minus display has a type typo; this code uses the G1 cross term).
use crate::{crypto::*, Result as AppResult};
use ark_bn254::{Bn254, Fr, G1Affine, G1Projective as G1, G2Affine, G2Projective as G2};
use ark_ec::{
    pairing::{Pairing, PairingOutput},
    AffineRepr, CurveGroup, Group,
};
use ark_ff::{Field, One, PrimeField, UniformRand, Zero};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use rand::{rngs::OsRng, RngCore};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
pub type GT = PairingOutput<Bn254>;
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct ProverKey {
    pub p: Vec<G1Affine>,
    pub q: Vec<G2Affine>,
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct Step {
    pub chi: GT,
    pub left: GT,
    pub right1: GT,
    pub right2: GT,
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct VerifierKey {
    pub n: u64,
    pub p: G1Affine,
    pub q: G2Affine,
    pub steps: Vec<Step>,
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct Round {
    pub d: [GT; 4],
    pub key1: G1Affine,
    pub key2: G2Affine,
    pub cross: [GT; 2],
    pub e1: [G1Affine; 2],
    pub e2: [G2Affine; 2],
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct Proof {
    pub rounds: Vec<Round>,
    pub a: G1Affine,
    pub b: G2Affine,
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct Geometric {
    pub ratio: Fr,
    pub scale: Fr,
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct Statement {
    pub c: GT,
    pub d1: GT,
    pub d2: GT,
    pub e1: G1Affine,
    pub e2: G2Affine,
    pub s1: Geometric,
    pub s2: Geometric,
}
impl Geometric {
    pub fn zero() -> Self {
        Self {
            ratio: Fr::zero(),
            scale: Fr::zero(),
        }
    }
    pub fn new(r: Fr) -> Self {
        Self {
            ratio: r,
            scale: Fr::one(),
        }
    }
    fn values(&self, n: usize) -> Vec<Fr> {
        let mut w = self.scale;
        (0..n)
            .map(|_| {
                let x = w;
                w *= self.ratio;
                x
            })
            .collect()
    }
    fn final_value(&self, alphas: &[Fr], inverse: bool) -> Fr {
        let mut out = self.scale;
        for (j, a) in alphas.iter().enumerate() {
            let n = 1u64 << (alphas.len() - 1 - j);
            out *= if inverse { a.inverse().unwrap() } else { *a } + self.ratio.pow([n]);
        }
        out
    }
}
pub fn bytes<T: CanonicalSerialize>(v: &T) -> Vec<u8> {
    let mut b = Vec::new();
    v.serialize_compressed(&mut b).unwrap();
    b
}
pub fn read<T: CanonicalDeserialize>(p: &Path) -> AppResult<T> {
    let b = crate::wire::read_bounded(p, 16 * 1024 * 1024)?;
    let mut r = b.as_slice();
    let v = T::deserialize_compressed(&mut r)?;
    if !r.is_empty() {
        return Err("Dory canonical suffix".into());
    }
    Ok(v)
}
pub fn write<T: CanonicalSerialize>(p: &Path, v: &T) -> AppResult<()> {
    fs::write(p, bytes(v))?;
    Ok(())
}
pub fn hash(v: &[u8]) -> [u8; 32] {
    Sha256::digest(v).into()
}
#[derive(Clone)]
pub struct Transcript {
    state: Sha256,
}
impl Transcript {
    pub fn new(domain: &[u8], context: &[u8]) -> Self {
        let mut s = Self {
            state: Sha256::new(),
        };
        s.absorb(domain, context);
        s
    }
    pub fn absorb(&mut self, tag: &[u8], b: &[u8]) {
        self.state.update((tag.len() as u64).to_le_bytes());
        self.state.update(tag);
        self.state.update((b.len() as u64).to_le_bytes());
        self.state.update(b);
    }
    pub fn object<T: CanonicalSerialize>(&mut self, tag: &[u8], v: &T) {
        self.absorb(tag, &bytes(v));
    }
    pub fn coin(&mut self, tag: &[u8]) -> Fr {
        let mut counter = 0u64;
        loop {
            let mut b = Vec::new();
            for i in 0..2u8 {
                let mut s = self.state.clone();
                s.update(b"\xffProofRelay/coin");
                s.update((tag.len() as u64).to_le_bytes());
                s.update(tag);
                s.update(counter.to_le_bytes());
                s.update([i]);
                b.extend(s.finalize());
            }
            let v = Fr::from_le_bytes_mod_order(&b);
            if !v.is_zero() {
                self.object(tag, &v);
                return v;
            }
            counter += 1;
        }
    }
}
pub fn ip(a: &[G1Affine], b: &[G2Affine]) -> GT {
    assert_eq!(a.len(), b.len());
    Bn254::multi_pairing(a.iter().copied(), b.iter().copied())
}
fn msm1(a: &[G1Affine], w: &[Fr]) -> G1Affine {
    use ark_ec::VariableBaseMSM;
    G1::msm_unchecked(a, w).into_affine()
}
fn msm2(a: &[G2Affine], w: &[Fr]) -> G2Affine {
    use ark_ec::VariableBaseMSM;
    G2::msm_unchecked(a, w).into_affine()
}
fn add1(a: G1Affine, b: G1Affine, w: Fr) -> G1Affine {
    (a + b * w).into_affine()
}
fn add2(a: G2Affine, b: G2Affine, w: Fr) -> G2Affine {
    (a + b * w).into_affine()
}
fn fold1(a: &mut Vec<G1Affine>, x: Fr) {
    let h = a.len() / 2;
    for i in 0..h {
        a[i] = (a[i] * x + a[i + h]).into_affine();
    }
    a.truncate(h);
}
fn fold2(a: &mut Vec<G2Affine>, x: Fr) {
    let h = a.len() / 2;
    for i in 0..h {
        a[i] = (a[i] * x + a[i + h]).into_affine();
    }
    a.truncate(h);
}
fn foldf(a: &mut Vec<Fr>, x: Fr) {
    let h = a.len() / 2;
    for i in 0..h {
        a[i] = a[i] * x + a[i + h];
    }
    a.truncate(h);
}
fn field_bytes(seed: &[u8; 32], group: u8, index: usize, trial: u64, part: u8) -> Vec<u8> {
    let mut out = Vec::new();
    for block in 0..2u8 {
        let mut h = Sha256::new();
        h.update(b"ProofRelay/v15/public-point-bases");
        h.update(seed);
        h.update([group]);
        h.update((index as u64).to_le_bytes());
        h.update(trial.to_le_bytes());
        h.update([part, block]);
        out.extend(h.finalize());
    }
    out
}
fn point1(seed: &[u8; 32], i: usize) -> G1Affine {
    for trial in 0..u64::MAX {
        let b = field_bytes(seed, 1, i, trial, 0);
        let x = ark_bn254::Fq::from_le_bytes_mod_order(&b);
        if let Some(p) =
            G1Affine::get_point_from_x_unchecked(x, field_bytes(seed, 1, i, trial, 2)[0] & 1 != 0)
        {
            if !p.is_zero() {
                return p;
            }
        }
    }
    unreachable!()
}
fn point2(seed: &[u8; 32], i: usize) -> G2Affine {
    for trial in 0..u64::MAX {
        let b = field_bytes(seed, 2, i, trial, 0);
        let c = field_bytes(seed, 2, i, trial, 1);
        let x = ark_bn254::Fq2::new(
            ark_bn254::Fq::from_le_bytes_mod_order(&b),
            ark_bn254::Fq::from_le_bytes_mod_order(&c),
        );
        if let Some(p) =
            G2Affine::get_point_from_x_unchecked(x, field_bytes(seed, 2, i, trial, 2)[0] & 1 != 0)
        {
            let q = p.mul_by_cofactor_to_group().into_affine();
            if !q.is_zero() {
                return q;
            }
        }
    }
    unreachable!()
}
/// Public rejection sampling to the two source groups, then G2 cofactor clearing.
/// This is a domain-separated research hash-to-group sampler, not an RFC9380 suite.
pub fn setup_with_seed(n: usize, seed: &[u8; 32]) -> AppResult<(ProverKey, VerifierKey)> {
    if n < 2 || !n.is_power_of_two() {
        return Err("Dory power-of-two capacity".into());
    }
    let p = (0..n).map(|i| point1(seed, i)).collect::<Vec<_>>();
    let q = (0..n).map(|i| point2(seed, i)).collect::<Vec<_>>();
    let mut steps = Vec::new();
    let mut k = n;
    while k > 1 {
        let h = k / 2;
        steps.push(Step {
            chi: ip(&p[..k], &q[..k]),
            left: ip(&p[..h], &q[..h]),
            right1: ip(&p[h..k], &q[..h]),
            right2: ip(&p[..h], &q[h..k]),
        });
        k = h;
    }
    let vk = VerifierKey {
        n: n as u64,
        p: p[0],
        q: q[0],
        steps,
    };
    Ok((ProverKey { p, q }, vk))
}
pub fn setup(n: usize) -> AppResult<(ProverKey, VerifierKey)> {
    let mut seed = [0u8; 32];
    OsRng.fill_bytes(&mut seed);
    setup_with_seed(n, &seed)
}
fn first(tr: &mut Transcript, s: &Statement, vk: &VerifierKey) {
    tr.object(b"approved-Dory-key", vk);
    tr.object(b"complete-Dory-statement", s);
}
fn before_beta(tr: &mut Transcript, r: &Round) {
    tr.object(b"half-commitments", &r.d);
    tr.object(b"public-key-eval1", &r.key1);
    tr.object(b"public-key-eval2", &r.key2);
}
fn before_alpha(tr: &mut Transcript, r: &Round) {
    tr.object(b"pairing-cross-terms", &r.cross);
    tr.object(b"scalar-cross1", &r.e1);
    tr.object(b"scalar-cross2", &r.e2);
}
fn advance(s: &mut Statement, r: &Round, key: &Step, beta: Fr, alpha: Fr) {
    let bi = beta.inverse().unwrap();
    let ai = alpha.inverse().unwrap();
    s.c += key.chi + s.d2 * beta + s.d1 * bi + r.cross[0] * alpha + r.cross[1] * ai;
    s.d1 = r.d[0] * alpha + r.d[1] + key.left * (alpha * beta) + key.right1 * beta;
    s.d2 = r.d[2] * ai + r.d[3] + key.left * (ai * bi) + key.right2 * bi;
    s.e1 = add1(add1(add1(s.e1, r.key1, beta), r.e1[0], alpha), r.e1[1], ai);
    s.e2 = add2(add2(add2(s.e2, r.key2, bi), r.e2[0], alpha), r.e2[1], ai);
}
pub fn prove(
    pk: &ProverKey,
    vk: &VerifierKey,
    statement: &Statement,
    a: &[G1Affine],
    b: &[G2Affine],
    context: &[u8],
) -> AppResult<Proof> {
    let n = vk.n as usize;
    if pk.p.len() != n || pk.q.len() != n || a.len() != n || b.len() != n {
        return Err("Dory proving dimensions".into());
    }
    let mut tr = Transcript::new(b"ProofRelay/v15/Dory-public-proof", context);
    first(&mut tr, statement, vk);
    let (mut a, mut b, mut s1, mut s2) = (
        a.to_vec(),
        b.to_vec(),
        statement.s1.values(n),
        statement.s2.values(n),
    );
    let mut s = statement.clone();
    let mut rounds = Vec::new();
    while a.len() > 1 {
        let k = a.len();
        let h = k / 2;
        let d = [
            ip(&a[..h], &pk.q[..h]),
            ip(&a[h..], &pk.q[..h]),
            ip(&pk.p[..h], &b[..h]),
            ip(&pk.p[..h], &b[h..]),
        ];
        let mut r = Round {
            d,
            key1: msm1(&pk.p[..k], &s2),
            key2: msm2(&pk.q[..k], &s1),
            cross: [GT::zero(); 2],
            e1: [G1Affine::zero(); 2],
            e2: [G2Affine::zero(); 2],
        };
        before_beta(&mut tr, &r);
        let beta = tr.coin(b"shift-beta");
        let bi = beta.inverse().unwrap();
        for i in 0..k {
            a[i] = add1(a[i], pk.p[i], beta);
            b[i] = add2(b[i], pk.q[i], bi);
        }
        r.cross = [ip(&a[..h], &b[h..]), ip(&a[h..], &b[..h])];
        r.e1 = [msm1(&a[..h], &s2[h..]), msm1(&a[h..], &s2[..h])];
        r.e2 = [msm2(&b[h..], &s1[..h]), msm2(&b[..h], &s1[h..])];
        before_alpha(&mut tr, &r);
        let alpha = tr.coin(b"fold-alpha");
        let ai = alpha.inverse().unwrap();
        advance(&mut s, &r, &vk.steps[rounds.len()], beta, alpha);
        fold1(&mut a, alpha);
        fold2(&mut b, ai);
        foldf(&mut s1, alpha);
        foldf(&mut s2, ai);
        rounds.push(r);
    }
    let p = Proof {
        rounds,
        a: a[0],
        b: b[0],
    };
    Ok(p)
}
pub fn verify(
    vk: &VerifierKey,
    statement: &Statement,
    proof: &Proof,
    context: &[u8],
) -> AppResult<()> {
    let n = vk.n as usize;
    if n < 2
        || !n.is_power_of_two()
        || vk.steps.len() != n.trailing_zeros() as usize
        || proof.rounds.len() != vk.steps.len()
    {
        return Err("Dory received dimensions".into());
    }
    let mut tr = Transcript::new(b"ProofRelay/v15/Dory-public-proof", context);
    first(&mut tr, statement, vk);
    let mut s = statement.clone();
    let mut alphas = Vec::new();
    for (r, key) in proof.rounds.iter().zip(&vk.steps) {
        before_beta(&mut tr, r);
        let beta = tr.coin(b"shift-beta");
        before_alpha(&mut tr, r);
        let alpha = tr.coin(b"fold-alpha");
        advance(&mut s, r, key, beta, alpha);
        alphas.push(alpha);
    }
    // Fresh private verifier randomness batches three fixed terminal equations.
    // This is not a prover-selected Fiat--Shamir challenge.
    let lambda = Fr::rand(&mut OsRng);
    let mu = Fr::rand(&mut OsRng);
    let left = Bn254::multi_pairing(
        [
            (proof.a + vk.p * mu).into_affine(),
            (proof.a * lambda).into_affine(),
        ],
        [proof.b, vk.q],
    );
    if left != s.c + s.d1 * lambda + s.d2 * mu {
        return Err("Dory terminal pairing identities".into());
    }
    if s.e1 != (proof.a * statement.s2.final_value(&alphas, true)).into_affine()
        || s.e2 != (proof.b * statement.s1.final_value(&alphas, false)).into_affine()
    {
        return Err("Dory terminal geometric evaluations".into());
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn complete_dory_group_and_geometric_claims_reject_real_mutations() {
        for n in [2, 4, 8] {
            let (pk, vk) = setup(n).unwrap();
            let a = (0..n)
                .map(|_| G1::rand(&mut OsRng).into_affine())
                .collect::<Vec<_>>();
            let b = (0..n)
                .map(|_| G2::rand(&mut OsRng).into_affine())
                .collect::<Vec<_>>();
            let s1 = Geometric::new(Fr::from(7));
            let s2 = Geometric::new(Fr::from(13));
            let s = Statement {
                c: ip(&a, &b),
                d1: ip(&a, &pk.q),
                d2: ip(&pk.p, &b),
                e1: msm1(&a, &s2.values(n)),
                e2: msm2(&b, &s1.values(n)),
                s1,
                s2,
            };
            let p = prove(&pk, &vk, &s, &a, &b, b"test-context").unwrap();
            assert!(verify(&vk, &s, &p, b"test-context").is_ok());
            for k in 0..6 {
                let mut bad = p.clone();
                match k {
                    0 => {
                        bad.rounds[0].d[0] +=
                            Bn254::pairing(G1Affine::generator(), G2Affine::generator())
                    }
                    1 => {
                        bad.rounds[0].cross[0] +=
                            Bn254::pairing(G1Affine::generator(), G2Affine::generator())
                    }
                    2 => {
                        bad.rounds[0].key1 =
                            add1(bad.rounds[0].key1, G1Affine::generator(), Fr::one())
                    }
                    3 => {
                        bad.rounds[0].e2[1] =
                            add2(bad.rounds[0].e2[1], G2Affine::generator(), Fr::one())
                    }
                    4 => bad.a = add1(bad.a, G1Affine::generator(), Fr::one()),
                    _ => {
                        bad.rounds.pop();
                    }
                }
                assert!(verify(&vk, &s, &bad, b"test-context").is_err());
            }
            assert!(verify(&vk, &s, &p, b"other-context").is_err());
        }
    }
    #[test]
    fn geometric_log_verifier_matches_explicit_folding() {
        for d in 1..=9 {
            let g = Geometric::new(Fr::from(3));
            let alphas = (0..d).map(|i| Fr::from((i + 7) as u64)).collect::<Vec<_>>();
            for inv in [false, true] {
                let mut v = g.values(1 << d);
                for a in &alphas {
                    foldf(&mut v, if inv { a.inverse().unwrap() } else { *a });
                }
                assert_eq!(v[0], g.final_value(&alphas, inv));
            }
        }
    }
}

#[cfg(test)]
mod necessity_tests {
    use super::*;
    #[test]
    fn truthful_round_messages_do_not_remove_a_native_gt_residual() {
        let (pk, vk) = setup(4).unwrap();
        let a = (0..4)
            .map(|_| G1::rand(&mut OsRng).into_affine())
            .collect::<Vec<_>>();
        let b = (0..4)
            .map(|_| G2::rand(&mut OsRng).into_affine())
            .collect::<Vec<_>>();
        let native = Bn254::pairing(G1Affine::generator(), G2Affine::generator());
        let s = Statement {
            c: ip(&a, &b) + native,
            d1: ip(&a, &pk.q),
            d2: ip(&pk.p, &b),
            e1: G1Affine::zero(),
            e2: G2Affine::zero(),
            s1: Geometric::zero(),
            s2: Geometric::zero(),
        };
        let p = prove(&pk, &vk, &s, &a, &b, b"native-residual-control").unwrap();
        assert!(verify(&vk, &s, &p, b"native-residual-control").is_err());
    }
    #[test]
    fn copied_exponents_break_coefficient_uniqueness_even_with_valid_dory() {
        // Deliberately violate the separated-basis assumption. Constructing this
        // kernel uses only the public points, not their logarithms.
        // The trusted test setup retains no exponent in the public attack phase.
        let (p, q) = {
            let mut scalars = Vec::new();
            while scalars.len() < 2 {
                let x = Fr::rand(&mut OsRng);
                if !x.is_zero() {
                    scalars.push(x);
                }
            }
            (
                scalars
                    .iter()
                    .map(|x| (G1Affine::generator() * x).into_affine())
                    .collect::<Vec<_>>(),
                scalars
                    .iter()
                    .map(|x| (G2Affine::generator() * x).into_affine())
                    .collect::<Vec<_>>(),
            )
        };
        let pk = ProverKey {
            p: p.clone(),
            q: q.clone(),
        };
        let vk = VerifierKey {
            n: 2,
            p: p[0],
            q: q[0],
            steps: vec![Step {
                chi: ip(&p, &q),
                left: ip(&p[..1], &q[..1]),
                right1: ip(&p[1..], &q[..1]),
                right2: ip(&p[..1], &q[1..]),
            }],
        };
        let a = vec![p[1], -p[0]];
        let b = vec![G2Affine::zero(); 2];
        assert!(ip(&a, &q).is_zero());
        // Choose a nonzero evaluation from public points, without setup scalars.
        let mut ratio = Fr::from(7u64);
        while msm1(&a, &[Fr::one(), ratio]).is_zero() {
            ratio += Fr::one();
        }
        let s2 = Geometric::new(ratio);
        let e1 = msm1(&a, &s2.values(2));
        assert!(!e1.is_zero());
        let s = Statement {
            c: GT::zero(),
            d1: GT::zero(),
            d2: GT::zero(),
            e1,
            e2: G2Affine::zero(),
            s1: Geometric::zero(),
            s2,
        };
        let proof = prove(&pk, &vk, &s, &a, &b, b"copied-exponent-control").unwrap();
        assert!(verify(&vk, &s, &proof, b"copied-exponent-control").is_ok());
        // The zero GT annotation maps to zero, while the equally valid pairing
        // expression maps to nonzero a. Native Dory knowledge is not contradicted.
        assert!(a.iter().any(|x| !x.is_zero()));
    }
}
