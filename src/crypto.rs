use crate::Result;
use ark_bn254::Fr;
use ark_crypto_primitives::sponge::{
    constraints::CryptographicSpongeVar,
    poseidon::{
        constraints::PoseidonSpongeVar, traits::find_poseidon_ark_and_mds, PoseidonConfig,
        PoseidonSponge,
    },
    CryptographicSponge,
};
use ark_ec::{CurveGroup, Group};
use ark_ed_on_bn254::{
    constraints::EdwardsVar, EdwardsAffine as EA, EdwardsProjective as EP, Fr as SF,
};
use ark_ff::{BigInteger, Field, One, PrimeField, UniformRand, Zero};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{
        fp::{AllocatedFp, FpVar},
        FieldVar,
    },
    groups::CurveVar,
    R1CSVar, ToBitsGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, LinearCombination, SynthesisError, Variable};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use std::{fs, path::Path, sync::OnceLock};
pub fn config() -> &'static PoseidonConfig<Fr> {
    static C: OnceLock<PoseidonConfig<Fr>> = OnceLock::new();
    C.get_or_init(|| {
        let (ark, mds) = find_poseidon_ark_and_mds::<Fr>(Fr::MODULUS_BIT_SIZE as u64, 2, 8, 57, 0);
        PoseidonConfig::new(8, 57, 5, mds, ark, 2, 1)
    })
}
/// Wide-rate Poseidon sponge (rate=15, capacity=1, t=16, R_F=8, R_P=64, alpha=5)
/// exceeding the 128-bit security margin for BN254 scalar hashing of wide statement rows.
pub fn config_wide() -> &'static PoseidonConfig<Fr> {
    static CW: OnceLock<PoseidonConfig<Fr>> = OnceLock::new();
    CW.get_or_init(|| {
        let (ark, mds) = find_poseidon_ark_and_mds::<Fr>(Fr::MODULUS_BIT_SIZE as u64, 15, 8, 64, 0);
        PoseidonConfig::new(8, 64, 5, mds, ark, 15, 1)
    })
}
pub fn hash(v: &[Fr]) -> Fr {
    let mut s = PoseidonSponge::new(config());
    s.absorb(&v.to_vec());
    s.squeeze_field_elements::<Fr>(1)[0]
}
struct SparsePartial {
    m00: Fr,
    w_hat: Vec<Fr>, // length t - 1: row 0 of M'' (cols 1..t)
    v: Vec<Fr>,     // length t - 1: col 0 of M'' (rows 1..t)
    ark: Vec<Fr>,   // length t: equivalent round constants before partial S-box
}
struct FastPoseidon {
    rate: usize,
    capacity: usize,
    full_rounds: usize,
    partial_rounds: usize,
    ark: Vec<Vec<Fr>>,
    mds: Vec<Vec<Fr>>,
    pre_partial_mds: Vec<Vec<Fr>>,
    partials: Vec<SparsePartial>,
}
fn invert_matrix(mat: &[Vec<Fr>]) -> Vec<Vec<Fr>> {
    let n = mat.len();
    let mut a: Vec<Vec<Fr>> = mat.to_vec();
    let mut inv = vec![vec![Fr::zero(); n]; n];
    for i in 0..n {
        inv[i][i] = Fr::one();
    }
    for col in 0..n {
        let pivot = (col..n).find(|&r| !a[r][col].is_zero()).expect("invertible MDS submatrix");
        a.swap(col, pivot);
        inv.swap(col, pivot);
        let inv_p = a[col][col].inverse().unwrap();
        for j in 0..n {
            a[col][j] *= inv_p;
            inv[col][j] *= inv_p;
        }
        for r in 0..n {
            if r != col && !a[r][col].is_zero() {
                let factor = a[r][col];
                for j in 0..n {
                    let av = a[col][j];
                    let iv = inv[col][j];
                    a[r][j] -= factor * av;
                    inv[r][j] -= factor * iv;
                }
            }
        }
    }
    inv
}
fn mat_mul(a: &[Vec<Fr>], b: &[Vec<Fr>]) -> Vec<Vec<Fr>> {
    let n = a.len();
    let mut out = vec![vec![Fr::zero(); n]; n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i][k];
            for j in 0..n {
                out[i][j] += aik * b[k][j];
            }
        }
    }
    out
}
fn fast_wide() -> &'static FastPoseidon {
    static FW: OnceLock<FastPoseidon> = OnceLock::new();
    FW.get_or_init(|| {
        let cfg = config_wide();
        let t = cfg.rate + cfg.capacity;
        let half = cfg.full_rounds / 2;
        let mut partials = Vec::with_capacity(cfg.partial_rounds);
        let mut m_cur = cfg.mds.clone();
        for k in (0..cfg.partial_rounds).rev() {
            let m00 = m_cur[0][0];
            let w: Vec<Fr> = m_cur[0][1..].to_vec();
            let v: Vec<Fr> = (1..t).map(|r| m_cur[r][0]).collect();
            let m_hat: Vec<Vec<Fr>> = (1..t).map(|r| m_cur[r][1..].to_vec()).collect();
            let m_hat_inv = invert_matrix(&m_hat);
            let mut w_hat = vec![Fr::zero(); t - 1];
            for j in 0..(t - 1) {
                let mut acc = Fr::zero();
                for i in 0..(t - 1) {
                    acc += w[i] * m_hat_inv[i][j];
                }
                w_hat[j] = acc;
            }
            // M' = diag(1, m_hat) pushes across S_0 and ark[half + k] into round k - 1.
            let mut m_prime = vec![vec![Fr::zero(); t]; t];
            m_prime[0][0] = Fr::one();
            for r in 0..(t - 1) {
                for c in 0..(t - 1) {
                    m_prime[r + 1][c + 1] = m_hat[r][c];
                }
            }
            let raw_ark = &cfg.ark[half + k];
            let mut eq_ark = vec![Fr::zero(); t];
            for i in 0..t {
                let mut acc = Fr::zero();
                for j in 0..t {
                    acc += m_prime[i][j] * raw_ark[j];
                }
                eq_ark[i] = acc;
            }
            partials.push(SparsePartial {
                m00,
                w_hat,
                v,
                ark: eq_ark,
            });
            m_cur = mat_mul(&m_prime, &cfg.mds);
        }
        partials.reverse();
        FastPoseidon {
            rate: cfg.rate,
            capacity: cfg.capacity,
            full_rounds: cfg.full_rounds,
            partial_rounds: cfg.partial_rounds,
            ark: cfg.ark.clone(),
            mds: cfg.mds.clone(),
            pre_partial_mds: m_cur,
            partials,
        }
    })
}
impl FastPoseidon {
    #[inline]
    fn sbox(x: Fr) -> Fr {
        let x2 = x.square();
        let x4 = x2.square();
        x4 * x
    }
    fn apply_dense(&self, mat: &[Vec<Fr>], state: &mut [Fr], tmp: &mut [Fr]) {
        let t = state.len();
        for i in 0..t {
            let row = &mat[i];
            let mut acc = Fr::zero();
            for j in 0..t {
                acc += row[j] * state[j];
            }
            tmp[i] = acc;
        }
        state.copy_from_slice(tmp);
    }
    fn permute(&self, state: &mut [Fr], tmp: &mut [Fr]) {
        let t = state.len();
        let half = self.full_rounds / 2;
        for r in 0..half {
            let ark = &self.ark[r];
            for i in 0..t {
                state[i] = Self::sbox(state[i] + ark[i]);
            }
            let m = if r + 1 == half {
                &self.pre_partial_mds
            } else {
                &self.mds
            };
            self.apply_dense(m, state, tmp);
        }
        for p in &self.partials {
            for i in 0..t {
                state[i] += p.ark[i];
            }
            let s0 = Self::sbox(state[0]);
            let mut next0 = p.m00 * s0;
            for j in 0..(t - 1) {
                next0 += p.w_hat[j] * state[j + 1];
                state[j + 1] += p.v[j] * s0;
            }
            state[0] = next0;
        }
        for r in (half + self.partial_rounds)..(self.full_rounds + self.partial_rounds) {
            let ark = &self.ark[r];
            for i in 0..t {
                state[i] = Self::sbox(state[i] + ark[i]);
            }
            self.apply_dense(&self.mds, state, tmp);
        }
    }
    fn hash(&self, v: &[Fr]) -> Fr {
        let t = self.rate + self.capacity;
        let mut state = vec![Fr::zero(); t];
        let mut tmp = vec![Fr::zero(); t];
        let mut remaining = v;
        while remaining.len() > self.rate {
            for i in 0..self.rate {
                state[self.capacity + i] += remaining[i];
            }
            self.permute(&mut state, &mut tmp);
            remaining = &remaining[self.rate..];
        }
        for (i, &x) in remaining.iter().enumerate() {
            state[self.capacity + i] += x;
        }
        self.permute(&mut state, &mut tmp);
        state[self.capacity]
    }
}
pub fn hash_wide(v: &[Fr]) -> Fr {
    fast_wide().hash(v)
}
/// Direct R1CS Poseidon sponge gadget avoiding symbolic-LC blowup during MDS rounds.
/// Produces the exact same scalar digest as `PoseidonSponge` for any `alpha = 5` config.
fn poseidon_hash_var(
    cs: ConstraintSystemRef<Fr>,
    cfg: &PoseidonConfig<Fr>,
    v: &[FpVar<Fr>],
) -> std::result::Result<FpVar<Fr>, SynthesisError> {
    debug_assert_eq!(cfg.alpha, 5);
    let t = cfg.rate + cfg.capacity;
    let setup = cs.is_in_setup_mode();
    let mut basis: Vec<Variable> = Vec::with_capacity(t + cfg.partial_rounds);
    let mut coeffs: Vec<Vec<Fr>> = vec![Vec::new(); t];
    let mut consts: Vec<Fr> = vec![Fr::zero(); t];
    let mut vals: Vec<Option<Fr>> = vec![if setup { None } else { Some(Fr::zero()) }; t];

    let build_lc = |c0: Fr, row: &[Fr], basis: &[Variable]| -> LinearCombination<Fr> {
        let mut lc = LinearCombination::zero();
        if !c0.is_zero() {
            lc += (c0, Variable::One);
        }
        for (coeff, &var) in row.iter().zip(basis.iter()) {
            if !coeff.is_zero() {
                lc += (*coeff, var);
            }
        }
        lc
    };

    let sbox_lane = |cs: &ConstraintSystemRef<Fr>,
                     c0: Fr,
                     row: &[Fr],
                     basis: &[Variable],
                     val: Option<Fr>|
     -> std::result::Result<(Variable, Option<Fr>), SynthesisError> {
        let lc_x = build_lc(c0, row, basis);
        let (x_a, x_b) = if lc_x.len() > 8 {
            let vx = cs.new_witness_variable(|| val.ok_or(SynthesisError::AssignmentMissing))?;
            cs.enforce_constraint(
                lc_x,
                LinearCombination::from(Variable::One),
                LinearCombination::from(vx),
            )?;
            (LinearCombination::from(vx), LinearCombination::from(vx))
        } else {
            (lc_x.clone(), lc_x)
        };
        let vx2 = val.map(|x| x.square());
        let vx4 = vx2.map(|x| x.square());
        let vx5 = vx4.and_then(|x4| val.map(|x| x4 * x));
        let var_x2 = cs.new_witness_variable(|| vx2.ok_or(SynthesisError::AssignmentMissing))?;
        let var_x4 = cs.new_witness_variable(|| vx4.ok_or(SynthesisError::AssignmentMissing))?;
        let var_x5 = cs.new_witness_variable(|| vx5.ok_or(SynthesisError::AssignmentMissing))?;
        cs.enforce_constraint(x_a.clone(), x_b, LinearCombination::from(var_x2))?;
        cs.enforce_constraint(
            LinearCombination::from(var_x2),
            LinearCombination::from(var_x2),
            LinearCombination::from(var_x4),
        )?;
        cs.enforce_constraint(
            LinearCombination::from(var_x4),
            x_a,
            LinearCombination::from(var_x5),
        )?;
        Ok((var_x5, vx5))
    };

    let permute = |cs: &ConstraintSystemRef<Fr>,
                   basis: &mut Vec<Variable>,
                   coeffs: &mut Vec<Vec<Fr>>,
                   consts: &mut Vec<Fr>,
                   vals: &mut Vec<Option<Fr>>|
     -> std::result::Result<(), SynthesisError> {
        let half = cfg.full_rounds / 2;
        let total_rounds = cfg.full_rounds + cfg.partial_rounds;
        for round in 0..total_rounds {
            for i in 0..t {
                let k = cfg.ark[round][i];
                consts[i] += k;
                if let Some(ref mut x) = vals[i] {
                    *x += k;
                }
            }
            let is_full = round < half || round >= half + cfg.partial_rounds;
            if is_full {
                let mut new_basis = Vec::with_capacity(t);
                let mut new_vals = Vec::with_capacity(t);
                for i in 0..t {
                    let (var, vx5) = sbox_lane(cs, consts[i], &coeffs[i], basis, vals[i])?;
                    new_basis.push(var);
                    new_vals.push(vx5);
                }
                *basis = new_basis;
                for i in 0..t {
                    consts[i] = Fr::zero();
                    coeffs[i].clear();
                    coeffs[i].extend_from_slice(&cfg.mds[i]);
                    vals[i] = if setup {
                        None
                    } else {
                        let mut acc = Fr::zero();
                        for j in 0..t {
                            acc += cfg.mds[i][j] * new_vals[j].unwrap();
                        }
                        Some(acc)
                    };
                }
            } else {
                let (var0, vx5) = sbox_lane(cs, consts[0], &coeffs[0], basis, vals[0])?;
                let new_col = basis.len();
                basis.push(var0);
                for row in coeffs.iter_mut() {
                    row.push(Fr::zero());
                }
                for c in coeffs[0].iter_mut() {
                    *c = Fr::zero();
                }
                coeffs[0][new_col] = Fr::one();
                consts[0] = Fr::zero();
                vals[0] = vx5;
                let cols = basis.len();
                let mut next_coeffs = vec![vec![Fr::zero(); cols]; t];
                let mut next_consts = vec![Fr::zero(); t];
                let mut next_vals = vec![if setup { None } else { Some(Fr::zero()) }; t];
                for i in 0..t {
                    let mrow = &cfg.mds[i];
                    let mut c_acc = Fr::zero();
                    let mut v_acc = Fr::zero();
                    let dst = &mut next_coeffs[i];
                    for j in 0..t {
                        let mij = mrow[j];
                        c_acc += mij * consts[j];
                        if !setup {
                            v_acc += mij * vals[j].unwrap();
                        }
                        let src = &coeffs[j];
                        for c in 0..cols {
                            dst[c] += mij * src[c];
                        }
                    }
                    next_consts[i] = c_acc;
                    if !setup {
                        next_vals[i] = Some(v_acc);
                    }
                }
                *coeffs = next_coeffs;
                *consts = next_consts;
                *vals = next_vals;
            }
        }
        Ok(())
    };

    let mut remaining = v;
    while remaining.len() > cfg.rate {
        for (i, elem) in remaining[..cfg.rate].iter().enumerate() {
            let lane = cfg.capacity + i;
            match elem {
                FpVar::Constant(c) => {
                    consts[lane] += *c;
                    if let Some(ref mut x) = vals[lane] {
                        *x += *c;
                    }
                }
                FpVar::Var(a) => {
                    let col = if let Some(pos) = basis.iter().position(|&b| b == a.variable) {
                        pos
                    } else {
                        let pos = basis.len();
                        basis.push(a.variable);
                        for row in coeffs.iter_mut() {
                            row.push(Fr::zero());
                        }
                        pos
                    };
                    coeffs[lane][col] += Fr::one();
                    if let (Some(ref mut x), Ok(av)) = (&mut vals[lane], a.value()) {
                        *x += av;
                    }
                }
            }
        }
        permute(&cs, &mut basis, &mut coeffs, &mut consts, &mut vals)?;
        remaining = &remaining[cfg.rate..];
    }
    for (i, elem) in remaining.iter().enumerate() {
        let lane = cfg.capacity + i;
        match elem {
            FpVar::Constant(c) => {
                consts[lane] += *c;
                if let Some(ref mut x) = vals[lane] {
                    *x += *c;
                }
            }
            FpVar::Var(a) => {
                let col = if let Some(pos) = basis.iter().position(|&b| b == a.variable) {
                    pos
                } else {
                    let pos = basis.len();
                    basis.push(a.variable);
                    for row in coeffs.iter_mut() {
                        row.push(Fr::zero());
                    }
                    pos
                };
                coeffs[lane][col] += Fr::one();
                if let (Some(ref mut x), Ok(av)) = (&mut vals[lane], a.value()) {
                    *x += av;
                }
            }
        }
    }
    permute(&cs, &mut basis, &mut coeffs, &mut consts, &mut vals)?;
    let out_lane = cfg.capacity;
    let lc_out = build_lc(consts[out_lane], &coeffs[out_lane], &basis);
    let out_val = vals[out_lane];
    let out_var = cs.new_witness_variable(|| out_val.ok_or(SynthesisError::AssignmentMissing))?;
    cs.enforce_constraint(
        lc_out,
        LinearCombination::from(Variable::One),
        LinearCombination::from(out_var),
    )?;
    Ok(FpVar::Var(AllocatedFp::new(out_val, out_var, cs)))
}
pub fn hash_var(
    cs: ConstraintSystemRef<Fr>,
    v: &[FpVar<Fr>],
) -> std::result::Result<FpVar<Fr>, SynthesisError> {
    poseidon_hash_var(cs, config(), v)
}
pub fn hash_var_wide(
    cs: ConstraintSystemRef<Fr>,
    v: &[FpVar<Fr>],
) -> std::result::Result<FpVar<Fr>, SynthesisError> {
    poseidon_hash_var(cs, config_wide(), v)
}
pub fn encode<T: CanonicalSerialize>(x: &T) -> String {
    let mut b = vec![];
    x.serialize_compressed(&mut b).unwrap();
    hex::encode(b)
}
pub fn decode<T: CanonicalDeserialize>(s: &str) -> Result<T> {
    let b = hex::decode(s)?;
    let mut r = b.as_slice();
    let x = T::deserialize_compressed(&mut r)?;
    if !r.is_empty() {
        return Err("trailing canonical bytes".into());
    }
    Ok(x)
}
pub fn save<T: Serialize>(p: impl AsRef<Path>, x: &T) -> Result<()> {
    fs::write(p, serde_json::to_vec_pretty(x)?)?;
    Ok(())
}
pub fn load<T: for<'a> Deserialize<'a>>(p: impl AsRef<Path>) -> Result<T> {
    let bytes = crate::wire::read_bounded(p,16*1024*1024)?;
    if bytes.len() > 16 * 1024 * 1024 {
        return Err("JSON input limit".into());
    }
    // Value's default map parser overwrites duplicate keys. A recursive first
    // pass rejects ambiguity even for expected claims represented as Value.
    serde_json::from_slice::<UniqueJson>(&bytes)?;
    Ok(serde_json::from_slice(&bytes)?)
}
struct UniqueJson;
impl<'de> Deserialize<'de> for UniqueJson {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = UniqueJson;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("JSON with unique object keys")
            }
            fn visit_bool<E: serde::de::Error>(
                self,
                _: bool,
            ) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_i64<E: serde::de::Error>(self, _: i64) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_u64<E: serde::de::Error>(self, _: u64) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_f64<E: serde::de::Error>(self, _: f64) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_str<E: serde::de::Error>(self, _: &str) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_unit<E: serde::de::Error>(self) -> std::result::Result<UniqueJson, E> {
                Ok(UniqueJson)
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut a: A,
            ) -> std::result::Result<UniqueJson, A::Error> {
                while a.next_element::<UniqueJson>()?.is_some() {}
                Ok(UniqueJson)
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut a: A,
            ) -> std::result::Result<UniqueJson, A::Error> {
                let mut keys = std::collections::BTreeSet::new();
                while let Some(key) = a.next_key::<String>()? {
                    if !keys.insert(key) {
                        return Err(serde::de::Error::custom("duplicate JSON key"));
                    }
                    a.next_value::<UniqueJson>()?;
                }
                Ok(UniqueJson)
            }
        }
        d.deserialize_any(Visitor)
    }
}
pub fn save_bin<T: CanonicalSerialize>(p: impl AsRef<Path>, x: &T) -> Result<()> {
    let mut b = vec![];
    x.serialize_compressed(&mut b)?;
    fs::write(p, b)?;
    Ok(())
}
pub fn load_bin<T: CanonicalDeserialize>(p: impl AsRef<Path>) -> Result<T> {
    let b = fs::read(p)?;
    let mut r = b.as_slice();
    let x = T::deserialize_compressed(&mut r)?;
    if !r.is_empty() {
        return Err("trailing binary data".into());
    }
    Ok(x)
}
fn sf_fr(x: SF) -> Fr {
    Fr::from_le_bytes_mod_order(&x.into_bigint().to_bytes_le())
}
pub fn canonical_bits<S: PrimeField, H: PrimeField>(
    bits: &[Boolean<H>],
) -> std::result::Result<(), SynthesisError> {
    let mut bound = S::MODULUS.as_ref().to_vec();
    bound[0] -= 1;
    Boolean::enforce_smaller_or_equal_than_le(bits, bound)?;
    Ok(())
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signature {
    pub r: String,
    pub s: String,
}
pub fn sign(sk: SF, msg: Fr) -> Signature {
    let pk = (EP::generator() * sk).into_affine();
    let k = SF::rand(&mut OsRng);
    let r = (EP::generator() * k).into_affine();
    let h = hash(&[Fr::from(0x534947), r.x, r.y, pk.x, pk.y, msg]);
    let b = h.into_bigint().to_bytes_le();
    let e = SF::from_le_bytes_mod_order(&b[..16]);
    Signature {
        r: encode(&r),
        s: encode(&(k + e * sk)),
    }
}
pub fn check_sig(
    cs: ConstraintSystemRef<Fr>,
    pv: EdwardsVar,
    msg: FpVar<Fr>,
    sig: &Signature,
) -> std::result::Result<(), SynthesisError> {
    let r: EA = decode(&sig.r).map_err(|_| SynthesisError::Unsatisfiable)?;
    let s: SF = decode(&sig.s).map_err(|_| SynthesisError::Unsatisfiable)?;
    let rv = EdwardsVar::new_witness(cs.clone(), || Ok(r))?;
    rv.is_zero()?.enforce_equal(&Boolean::FALSE)?;
    let h = hash_var(
        cs.clone(),
        &[
            FpVar::constant(Fr::from(0x534947)),
            rv.x.clone(),
            rv.y.clone(),
            pv.x.clone(),
            pv.y.clone(),
            msg,
        ],
    )?;
    let hb = h.to_bits_le()?;
    let sb = sf_fr(s).into_bigint().to_bits_le();
    let bits: Vec<_> = sb[..SF::MODULUS_BIT_SIZE as usize]
        .iter()
        .map(|b| Boolean::new_witness(cs.clone(), || Ok(*b)))
        .collect::<std::result::Result<_, _>>()?;
    canonical_bits::<SF, Fr>(&bits)?;
    let g = EdwardsVar::new_constant(cs, EP::generator())?;
    g.scalar_mul_le(bits.iter())?
        .enforce_equal(&(rv + pv.scalar_mul_le(hb[..128].iter())?))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn duplicate_json_keys_are_rejected_recursively() {
        for input in [
            r#"{"goal":1,"goal":2}"#,
            r#"{"nested":[{"count":1,"count":2}]}"#,
        ] {
            assert!(serde_json::from_str::<UniqueJson>(input).is_err());
        }
        assert!(serde_json::from_str::<UniqueJson>(
            r#"{"goal":1,"nested":[true,null,"value",{"count":2}]}"#
        )
        .is_ok());
    }

    use ark_r1cs_std::R1CSVar;
    use ark_relations::r1cs::ConstraintSystem;
    #[test]
    fn native_hash_matches_gadget() {
        let cs = ConstraintSystem::new_ref();
        let x = Fr::rand(&mut OsRng);
        let v = FpVar::new_witness(cs.clone(), || Ok(x)).unwrap();
        assert_eq!(
            hash(&[x]),
            hash_var(cs.clone(), &[v]).unwrap().value().unwrap()
        );
        assert!(cs.is_satisfied().unwrap())
    }
    #[test]
    fn native_wide_hash_matches_gadget() {
        for len in [1, 6, 15, 16, 29, 45] {
            let cs = ConstraintSystem::new_ref();
            let xs: Vec<Fr> = (0..len).map(|_| Fr::rand(&mut OsRng)).collect();
            let mut ref_sponge = PoseidonSponge::new(config_wide());
            ref_sponge.absorb(&xs);
            let expected = ref_sponge.squeeze_field_elements::<Fr>(1)[0];
            assert_eq!(hash_wide(&xs), expected);
            let vs: Vec<_> = xs
                .iter()
                .map(|x| FpVar::new_witness(cs.clone(), || Ok(*x)).unwrap())
                .collect();
            assert_eq!(
                expected,
                hash_var_wide(cs.clone(), &vs).unwrap().value().unwrap()
            );
            assert!(cs.is_satisfied().unwrap());
        }
    }
    #[test]
    fn signature_binds_message() {
        let sk = SF::rand(&mut OsRng);
        let pk = (EP::generator() * sk).into_affine();
        let sig = sign(sk, Fr::from(19));
        for (m, expected) in [(19, true), (20, false)] {
            let cs = ConstraintSystem::new_ref();
            let p = EdwardsVar::new_constant(cs.clone(), pk).unwrap();
            let v = FpVar::new_witness(cs.clone(), || Ok(Fr::from(m as u64))).unwrap();
            check_sig(cs.clone(), p, v, &sig).unwrap();
            assert_eq!(cs.is_satisfied().unwrap(), expected)
        }
    }
    #[test]
    fn canonical_decoder_rejects_suffix() {
        let mut s = encode(&Fr::from(1));
        s.push_str("00");
        assert!(decode::<Fr>(&s).is_err())
    }
    #[test]
    fn canonical_scalar_range_rejects_modulus() {
        let cs = ConstraintSystem::<ark_bn254::Fq>::new_ref();
        let b: Vec<_> = Fr::MODULUS
            .to_bits_le()
            .iter()
            .map(|b| Boolean::new_witness(cs.clone(), || Ok(*b)).unwrap())
            .collect();
        canonical_bits::<Fr, ark_bn254::Fq>(&b).unwrap();
        assert!(!cs.is_satisfied().unwrap())
    }
}
