//! Public-input projection from the SAME polynomial commitment used by the
//! execution argument. Standard degree-two sum-check + one multilinear opening.
//! Not a full certificate verifier by itself.
use crate::Result;
use arecibo::{
    provider::{non_hiding_zeromorph::ZMPCS, Bn256EngineZM as E},
    traits::{
        commitment::CommitmentEngineTrait, evaluation::EvaluationEngineTrait, Engine,
        TranscriptEngineTrait,
    },
};
use ff::{Field, PrimeField};
use halo2curves::bn256::{Bn256, Fr as F};
use serde::{Deserialize, Serialize};
type Commitment<T> = <<T as Engine>::CE as CommitmentEngineTrait<T>>::Commitment;
type CommitmentKey<T> = <<T as Engine>::CE as CommitmentEngineTrait<T>>::CommitmentKey;
pub type EE = ZMPCS<Bn256, E>;
pub type EvalPK = <EE as EvaluationEngineTrait<E>>::ProverKey;
pub type EvalVK = <EE as EvaluationEngineTrait<E>>::VerifierKey;
type TE = <E as Engine>::TE;
#[derive(Clone, Serialize, Deserialize)]
pub struct ProjectionProof {
    pub rounds: Vec<[F; 3]>,
    pub eval_w: F,
    pub opening: <EE as EvaluationEngineTrait<E>>::EvaluationArgument,
}
fn valid_shape(rows: usize, len: usize) -> Result<usize> {
    if !rows.is_power_of_two()
        || rows < 2
        || !len.is_power_of_two()
        || rows.checked_mul(64).map_or(true, |x| x > len)
    {
        return Err("projection shape".into());
    }
    Ok(len.trailing_zeros() as usize)
}
fn prefix(context: &[u8], comm: &Commitment<E>, rows: usize, len: usize) -> Result<TE> {
    valid_shape(rows, len)?;
    let mut tr = TE::new(b"ProofRelay/v11/lossless-execution-prefix");
    // Absorb the complete execution argument losslessly, not a freely chosen
    // digest. This exposes a fixed valid CP prefix before every bridge query.
    if context.len() > 4 * 1024 * 1024 {
        return Err("projection context length".into());
    }
    let limbs = context
        .chunks(16)
        .map(|b| {
            let mut repr = <F as PrimeField>::Repr::default();
            repr.as_mut()[..b.len()].copy_from_slice(b);
            Option::<F>::from(F::from_repr(repr)).unwrap()
        })
        .collect::<Vec<_>>();
    tr.absorb(
        b"complete-context-byte-length",
        &F::from(context.len() as u64),
    );
    tr.absorb(b"complete-context-lossless-limbs", &limbs.as_slice());
    tr.absorb(b"committed-execution-witness", comm);
    tr.absorb(b"trace-capacity", &F::from(rows as u64));
    tr.absorb(b"witness-length", &F::from(len as u64));
    Ok(tr)
}
fn nonzero(tr: &mut TE, label: &'static [u8]) -> Result<F> {
    loop {
        let r = tr.squeeze(label)?;
        if r != F::ZERO {
            return Ok(r);
        }
    }
}
pub fn weights_challenge(
    context: &[u8],
    comm: &Commitment<E>,
    rows: usize,
    len: usize,
) -> Result<F> {
    nonzero(&mut prefix(context, comm, rows, len)?, b"statement-weights")
}
fn start(
    context: &[u8],
    comm: &Commitment<E>,
    rows: usize,
    len: usize,
    r: F,
    sums: &[F],
) -> Result<(TE, F, F)> {
    if sums.len() != 26 {
        return Err("projection columns".into());
    }
    let mut tr = prefix(context, comm, rows, len)?;
    if r == F::ZERO {
        return Err("zero aggregate challenge".into());
    }
    tr.absorb(b"standard-SnarkPack-weight", &r);
    tr.absorb(b"all-certified-column-sums", &sums);
    // Zero is allowed: the degree-25 cancellation bound is over all of F.
    let beta = tr.squeeze(b"column-batching")?;
    Ok((tr, r, beta))
}
pub fn batching_challenge(context:&[u8],comm:&Commitment<E>,rows:usize,len:usize,r:F,sums:&[F])->Result<F>{Ok(start(context,comm,rows,len,r,sums)?.2)}
/// Each round uses a fresh complete-transcript query. Its execution argument,
/// r/S/beta, all polynomial messages and all previous points are explicit, so
/// the adaptive soundness reduction can recover its fixed residual polynomial.
fn round_challenge(
    context: &[u8],
    comm: &Commitment<E>,
    rows: usize,
    len: usize,
    r: F,
    sums: &[F],
    beta: F,
    rounds: &[[F; 3]],
    point: &[F],
) -> Result<F> {
    if rounds.len() != point.len() + 1 {
        return Err("sumcheck transcript history".into());
    }
    let mut tr = prefix(context, comm, rows, len)?;
    tr.absorb(b"standard-SnarkPack-weight", &r);
    tr.absorb(b"all-certified-column-sums", &sums);
    tr.absorb(b"column-batching-value", &beta);
    tr.absorb(b"sumcheck-round-count", &F::from(rounds.len() as u64));
    let messages = rounds.iter().flatten().copied().collect::<Vec<_>>();
    tr.absorb(b"complete-sumcheck-messages", &messages.as_slice());
    tr.absorb(b"previous-sumcheck-points", &point);
    tr.squeeze(b"explicit-sumcheck-point").map_err(Into::into)
}
pub fn column_sums(w: &[F], rows: usize, r: F) -> Result<Vec<F>> {
    valid_shape(rows, w.len())?;
    let mut sums = vec![F::ZERO; 26];
    for j in 0..26 {
        let mut power = F::ONE;
        for i in 0..rows {
            sums[j] += power * w[(32+j) * rows + i];
            power *= r;
        }
    }
    Ok(sums)
}
fn batched_sum(sums: &[F], beta: F) -> F {
    let mut weight = F::ONE;
    let mut out = F::ZERO;
    for s in sums {
        out += weight * s;
        weight *= beta;
    }
    out
}
fn kernel(rows: usize, len: usize, r: F, beta: F) -> Vec<F> {
    let mut values = vec![F::ZERO; len];
    let mut b = F::ONE;
    for j in 0..32 {
        let mut a = F::ONE;
        for i in 0..rows {
            values[(32+j) * rows + i] = b * a;
            a *= r;
        }
        b *= beta;
    }
    values
}
fn affine_factor(t: F, weight: F) -> F {
    F::ONE - t + t * weight
}
pub fn kernel_eval(point: &[F], rows: usize, len: usize, r: F, beta: F) -> Result<F> {
    let ell = valid_shape(rows, len)?;
    if point.len() != ell {
        return Err("projection evaluation point".into());
    }
    let rb = rows.trailing_zeros() as usize;
    let high = ell - rb - 5;
    let mut out = F::ONE;
    for (i,t) in point[..high].iter().enumerate() {
        out *= if i+1==high {*t}else{F::ONE-*t};
    }
    for (k, t) in point[high..high + 5].iter().enumerate() {
        out *= affine_factor(*t, beta.pow_vartime([1u64 << (4 - k), 0, 0, 0]));
    }
    for (k, t) in point[high + 5..].iter().enumerate() {
        out *= affine_factor(*t, r.pow_vartime([1u64 << (rb - 1 - k), 0, 0, 0]));
    }
    Ok(out)
}
pub fn prove(
    ck: &CommitmentKey<E>,
    pk: &EvalPK,
    context: &[u8],
    comm: &Commitment<E>,
    w: &[F],
    rows: usize,
    r: F,
    sums: &[F],
) -> Result<ProjectionProof> {
    prove_with_opening_commitment(ck,pk,context,comm,w,rows,r,sums,comm)
}
// A dishonest prover may build an opening for another polynomial while keeping
// the original transcript prefix. Keeping these inputs distinct also lets the
// adversarial test construct its actual wire in debug builds, without violating
// the upstream honest-prover commitment assertion.
fn prove_with_opening_commitment(
    ck:&CommitmentKey<E>,pk:&EvalPK,context:&[u8],comm:&Commitment<E>,
    w:&[F],rows:usize,r:F,sums:&[F],opening_comm:&Commitment<E>,
) -> Result<ProjectionProof> {
    let ell = valid_shape(rows, w.len())?;
    let (mut tr, r, beta) = start(context, comm, rows, w.len(), r, sums)?;
    let mut values = w.to_vec();
    let mut weights = kernel(rows, w.len(), r, beta);
    let mut claim = batched_sum(sums, beta);
    let mut rounds = vec![];
    let mut point = vec![];
    for _ in 0..ell {
        let n = values.len() / 2;
        let mut coeff = [F::ZERO; 3];
        for i in 0..n {
            let dw = values[n + i] - values[i];
            let dl = weights[n + i] - weights[i];
            coeff[0] += values[i] * weights[i];
            coeff[1] += dw * weights[i] + values[i] * dl;
            coeff[2] += dw * dl;
        }
        if coeff[0].double() + coeff[1] + coeff[2] != claim {
            return Err("projection false initial/round claim".into());
        }
        rounds.push(coeff);
        let t = round_challenge(context, comm, rows, w.len(), r, sums, beta, &rounds, &point)?;
        tr.absorb(b"quadratic-sumcheck-message", &coeff.as_slice());
        tr.absorb(b"explicit-sumcheck-challenge", &t);
        claim = coeff[0] + t * (coeff[1] + t * coeff[2]);
        for i in 0..n {
            let dw = values[n + i] - values[i];
            let dl = weights[n + i] - weights[i];
            values[i] += t * dw;
            weights[i] += t * dl;
        }
        values.truncate(n);
        weights.truncate(n);
        point.push(t);
    }
    if values[0] * weights[0] != claim {
        return Err("projection terminal claim".into());
    }
    tr.absorb(b"final-witness-evaluation", &values[0]);
    let opening =
        <EE as EvaluationEngineTrait<E>>::prove(ck, pk, &mut tr, opening_comm, w, &point, &values[0])?;
    Ok(ProjectionProof {
        rounds,
        eval_w: values[0],
        opening,
    })
}
pub fn verify(
    vk: &EvalVK,
    context: &[u8],
    comm: &Commitment<E>,
    rows: usize,
    len: usize,
    r: F,
    sums: &[F],
    proof: &ProjectionProof,
) -> Result<()> {
    let ell = valid_shape(rows, len)?;
    if proof.rounds.len() != ell {
        return Err("projection round count".into());
    }
    let (mut tr, r, beta) = start(context, comm, rows, len, r, sums)?;
    let mut claim = batched_sum(sums, beta);
    let mut point = vec![];
    for (i, coeff) in proof.rounds.iter().enumerate() {
        if coeff[0].double() + coeff[1] + coeff[2] != claim {
            return Err("projection sumcheck identity".into());
        }
        let t = round_challenge(
            context,
            comm,
            rows,
            len,
            r,
            sums,
            beta,
            &proof.rounds[..=i],
            &point,
        )?;
        tr.absorb(b"quadratic-sumcheck-message", &coeff.as_slice());
        tr.absorb(b"explicit-sumcheck-challenge", &t);
        claim = coeff[0] + t * (coeff[1] + t * coeff[2]);
        point.push(t);
    }
    if claim != proof.eval_w * kernel_eval(&point, rows, len, r, beta)? {
        return Err("projection final product".into());
    }
    tr.absorb(b"final-witness-evaluation", &proof.eval_w);
    <EE as EvaluationEngineTrait<E>>::verify(
        vk,
        &mut tr,
        comm,
        &point,
        &proof.eval_w,
        &proof.opening,
    )?;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::OsRng;
    #[test]
    fn factorized_projection_kernel_matches_multilinear_extension() {
        for rows in [2usize, 4, 8] {
            let len = rows * 128;
            let r = F::from(7);
            let beta = F::from(11);
            let point = (0..len.trailing_zeros())
                .map(|_| F::random(&mut OsRng))
                .collect::<Vec<_>>();
            let actual = kernel(rows, len, r, beta)
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    let mut term = *v;
                    for (k, t) in point.iter().enumerate() {
                        term *= if (i >> (point.len() - 1 - k)) & 1 == 1 {
                            *t
                        } else {
                            F::ONE - *t
                        };
                    }
                    term
                })
                .sum::<F>();
            assert_eq!(actual, kernel_eval(&point, rows, len, r, beta).unwrap());
        }
    }
    #[test]
    fn committed_projection_rejects_splicing_even_with_identical_weighted_sums() {
        let rows = 4;
        let len = 512;
        let ck =
            <<E as Engine>::CE as CommitmentEngineTrait<E>>::setup(b"v7-projection-test", len * 2);
        let (pk, vk) = <EE as EvaluationEngineTrait<E>>::setup(&ck);
        let mut w = (0..len).map(|i| F::from(i as u64 + 1)).collect::<Vec<_>>();
        w[..32*rows].fill(F::ZERO);
        for j in 26..32 {
            w[(32+j) * rows..(33+j) * rows].fill(F::ZERO);
        }
        let comm = <<E as Engine>::CE as CommitmentEngineTrait<E>>::commit(&ck, &w);
        let context = b"approved-source-and-proof-vector-context";
        let r = weights_challenge(context, &comm, rows, len).unwrap();
        let sums = column_sums(&w, rows, r).unwrap();
        let proof = prove(&ck, &pk, context, &comm, &w, rows, r, &sums).unwrap();
        verify(&vk, context, &comm, rows, len, r, &sums, &proof).unwrap();
        assert!(verify(&vk, context, &comm, rows, len, r + F::ONE, &sums, &proof).is_err());
        let mut bad = sums.clone();
        bad[10] += F::ONE;
        assert!(verify(&vk, context, &comm, rows, len, r, &bad, &proof).is_err());
        let mut bad = proof.clone();
        bad.rounds[0][1] += F::ONE;
        assert!(verify(&vk, context, &comm, rows, len, r, &sums, &bad).is_err());
        let mut bad = proof.clone();
        bad.rounds.last_mut().unwrap()[2] += F::ONE;
        assert!(verify(&vk, context, &comm, rows, len, r, &sums, &bad).is_err());
        let mut bad = proof.clone();
        bad.eval_w += F::ONE;
        assert!(verify(&vk, context, &comm, rows, len, r, &sums, &bad).is_err());
        assert!(verify(&vk, b"other-source", &comm, rows, len, r, &sums, &proof).is_err());
        let mut alternate = w.clone();
        alternate[32*rows] += F::ONE;
        alternate[32*rows+1] -= Option::<F>::from(r.invert()).unwrap();
        assert_eq!(column_sums(&alternate, rows, r).unwrap(), sums);
        let alternate_comm=<<E as Engine>::CE as CommitmentEngineTrait<E>>::commit(&ck,&alternate);
        let forged = prove_with_opening_commitment(&ck, &pk, context, &comm, &alternate, rows, r, &sums,&alternate_comm).unwrap();
        assert!(verify(&vk, context, &comm, rows, len, r, &sums, &forged).is_err());
    }
}
