//! Exact multiset conservation via a Beneš permutation network.
//! Routing is untrusted witness generation; the R1CS uses a fixed topology and
//! one Boolean selector shared by every coordinate of each switched row.
use crate::Result;
use ark_bn254::Fr;
use ark_r1cs_std::{
    alloc::AllocVar, boolean::Boolean, fields::fp::FpVar, select::CondSelectGadget,
};
use ark_relations::r1cs::{ConstraintSystemRef, SynthesisError};
use serde::{Deserialize, Serialize};
#[derive(Clone, Serialize, Deserialize)]
pub struct Routing {
    pub size: usize,
    pub controls: Vec<bool>,
}
pub fn switches(n: usize) -> usize {
    if n < 2 {
        0
    } else {
        n / 2 * (2 * n.trailing_zeros() as usize - 1)
    }
}
fn build(perm: &[usize], out: &mut Vec<bool>) {
    let n = perm.len();
    if n == 1 {
        return;
    }
    if n == 2 {
        out.push(perm[0] == 1);
        return;
    }
    let mut inv = vec![0; n];
    for (i, j) in perm.iter().enumerate() {
        inv[*j] = i;
    }
    let mut colors = vec![None; n];
    for seed in 0..n {
        if colors[seed].is_some() {
            continue;
        }
        colors[seed] = Some(false);
        let mut stack = vec![seed];
        while let Some(i) = stack.pop() {
            let other = !colors[i].unwrap();
            for next in [i ^ 1, inv[perm[i] ^ 1]] {
                if let Some(c) = colors[next] {
                    assert_eq!(c, other);
                } else {
                    colors[next] = Some(other);
                    stack.push(next);
                }
            }
        }
    }
    let first = (0..n / 2)
        .map(|i| colors[2 * i].unwrap())
        .collect::<Vec<_>>();
    let last = (0..n / 2)
        .map(|i| colors[inv[2 * i]].unwrap())
        .collect::<Vec<_>>();
    let mut upper = vec![0; n / 2];
    let mut lower = upper.clone();
    for i in 0..n / 2 {
        let a = 2 * i + usize::from(first[i]);
        upper[i] = perm[a] / 2;
        lower[i] = perm[a ^ 1] / 2;
    }
    out.extend(first);
    build(&upper, out);
    build(&lower, out);
    out.extend(last);
}
pub fn route(permutation: &[usize]) -> Result<Routing> {
    let n = permutation.len();
    if n == 0 || !n.is_power_of_two() {
        return Err("routing capacity".into());
    }
    let mut seen = vec![false; n];
    for j in permutation {
        if *j >= n || seen[*j] {
            return Err("not a permutation".into());
        }
        seen[*j] = true;
    }
    let mut controls = vec![];
    build(permutation, &mut controls);
    if controls.len() != switches(n) {
        return Err("routing control count".into());
    }
    Ok(Routing { size: n, controls })
}
fn apply_inner<T: Clone>(rows: &[T], bits: &[bool], cursor: &mut usize) -> Vec<T> {
    let n = rows.len();
    if n == 1 {
        return rows.to_vec();
    }
    if n == 2 {
        let b = bits[*cursor];
        *cursor += 1;
        return if b {
            vec![rows[1].clone(), rows[0].clone()]
        } else {
            rows.to_vec()
        };
    }
    let mut top = vec![];
    let mut bottom = vec![];
    for pair in rows.chunks_exact(2) {
        let b = usize::from(bits[*cursor]);
        *cursor += 1;
        top.push(pair[b].clone());
        bottom.push(pair[b ^ 1].clone());
    }
    let top = apply_inner(&top, bits, cursor);
    let bottom = apply_inner(&bottom, bits, cursor);
    let mut result = Vec::with_capacity(n);
    for (a, b) in top.into_iter().zip(bottom) {
        let flip = bits[*cursor];
        *cursor += 1;
        if flip {
            result.extend([b, a]);
        } else {
            result.extend([a, b]);
        }
    }
    result
}
pub fn apply<T: Clone>(rows: &[T], routing: &Routing) -> Result<Vec<T>> {
    if rows.len() != routing.size
        || routing.controls.len() != switches(rows.len())
        || !rows.len().is_power_of_two()
    {
        return Err("routing shape".into());
    }
    let mut c = 0;
    let out = apply_inner(rows, &routing.controls, &mut c);
    if c != routing.controls.len() {
        return Err("routing leftovers".into());
    }
    Ok(out)
}
fn swap(
    cs: ConstraintSystemRef<Fr>,
    a: &[FpVar<Fr>],
    b: &[FpVar<Fr>],
    value: bool,
) -> std::result::Result<(Vec<FpVar<Fr>>, Vec<FpVar<Fr>>), SynthesisError> {
    let selector = Boolean::new_witness(cs, || Ok(value))?;
    let mut left = vec![];
    let mut right = vec![];
    for (x, y) in a.iter().zip(b) {
        let l = FpVar::conditionally_select(&selector, y, x)?;
        right.push(x + y - &l);
        left.push(l);
    }
    Ok((left, right))
}
fn constrain_inner(
    cs: ConstraintSystemRef<Fr>,
    rows: &[Vec<FpVar<Fr>>],
    bits: &[bool],
    cursor: &mut usize,
) -> std::result::Result<Vec<Vec<FpVar<Fr>>>, SynthesisError> {
    let n = rows.len();
    if n == 1 {
        return Ok(rows.to_vec());
    }
    if n == 2 {
        let b = bits[*cursor];
        *cursor += 1;
        let (a, b) = swap(cs, &rows[0], &rows[1], b)?;
        return Ok(vec![a, b]);
    }
    let mut top = vec![];
    let mut bottom = vec![];
    for pair in rows.chunks_exact(2) {
        let flip = bits[*cursor];
        *cursor += 1;
        let (a, b) = swap(cs.clone(), &pair[0], &pair[1], flip)?;
        top.push(a);
        bottom.push(b);
    }
    let top = constrain_inner(cs.clone(), &top, bits, cursor)?;
    let bottom = constrain_inner(cs.clone(), &bottom, bits, cursor)?;
    let mut out = vec![];
    for (a, b) in top.iter().zip(&bottom) {
        let flip = bits[*cursor];
        *cursor += 1;
        let (a, b) = swap(cs.clone(), a, b, flip)?;
        out.extend([a, b]);
    }
    Ok(out)
}
pub fn constrain(
    cs: ConstraintSystemRef<Fr>,
    rows: &[Vec<FpVar<Fr>>],
    routing: &Routing,
) -> std::result::Result<Vec<Vec<FpVar<Fr>>>, SynthesisError> {
    let n = rows.len();
    if n != routing.size
        || !n.is_power_of_two()
        || routing.controls.len() != switches(n)
        || rows.iter().any(|r| r.len() != rows[0].len())
    {
        return Err(SynthesisError::Unsatisfiable);
    }
    let mut c = 0;
    let result = constrain_inner(cs, rows, &routing.controls, &mut c)?;
    if c != routing.controls.len() {
        return Err(SynthesisError::Unsatisfiable);
    }
    Ok(result)
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::eq::EqGadget;
    use ark_relations::r1cs::ConstraintSystem;
    use rand::{rngs::OsRng, seq::SliceRandom};
    fn expected(perm: &[usize]) -> Vec<usize> {
        let mut out = vec![0; perm.len()];
        for (i, j) in perm.iter().enumerate() {
            out[*j] = i;
        }
        out
    }
    fn permute(a: &mut [usize], at: usize, count: &mut usize) {
        if at == a.len() {
            let r = route(a).unwrap();
            assert_eq!(
                apply(&(0..a.len()).collect::<Vec<_>>(), &r).unwrap(),
                expected(a)
            );
            *count += 1;
            return;
        }
        for j in at..a.len() {
            a.swap(at, j);
            permute(a, at + 1, count);
            a.swap(at, j);
        }
    }
    #[test]
    fn exhaustively_routes_all_eight_wire_permutations() {
        let mut count = 0;
        permute(&mut (0..8).collect::<Vec<_>>(), 0, &mut count);
        assert_eq!(count, 40320);
    }
    #[test]
    fn exact_routing_circuit_rejects_coordinate_and_duplicate_consumption() {
        for n in [2, 4, 8, 16, 32] {
            let mut perm = (0..n).collect::<Vec<_>>();
            perm.shuffle(&mut OsRng);
            let controls = route(&perm).unwrap();
            let input = (0..n)
                .map(|i| {
                    (0..15)
                        .map(|j| Fr::from((100 * i + j + 1) as u64))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let output = apply(&input, &controls).unwrap();
            for attack in 0..3 {
                let cs = ConstraintSystem::new_ref();
                let variables = input
                    .iter()
                    .map(|row| {
                        row.iter()
                            .map(|v| FpVar::new_witness(cs.clone(), || Ok(*v)).unwrap())
                            .collect()
                    })
                    .collect::<Vec<_>>();
                let result = constrain(cs.clone(), &variables, &controls).unwrap();
                let mut expected = output.clone();
                if attack == 1 {
                    expected[0][7] += Fr::from(1);
                }
                if attack == 2 {
                    expected[0] = expected[1].clone();
                }
                for (a, b) in result.iter().zip(expected) {
                    for (x, v) in a.iter().zip(b) {
                        x.enforce_equal(&FpVar::new_witness(cs.clone(), || Ok(v)).unwrap())
                            .unwrap();
                    }
                }
                assert_eq!(cs.is_satisfied().unwrap(), attack == 0);
            }
        }
    }
    #[test]
    fn large_network_routes_without_dropping_rows() {
        let mut perm = (0..2048).collect::<Vec<_>>();
        perm.shuffle(&mut OsRng);
        let r = route(&perm).unwrap();
        assert_eq!(r.controls.len(), 21504);
        assert_eq!(
            apply(&(0..2048).collect::<Vec<_>>(), &r).unwrap(),
            expected(&perm)
        );
        assert!(route(&[0, 0]).is_err());
    }
}
