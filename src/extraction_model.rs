//! Executable reference for the proof's chronological annotated-expression API.
//! This is NOT extraction from arbitrary proof bytes. Native leaves are registered
//! by a recorded native oracle/constructor, never by an adversarial GT message.
use crate::{crypto::*, dory, local::Packet, Result};
use ark_bn254::{Fr, G1Affine, G1Projective as G1, G2Affine, G2Projective as G2};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup};
use ark_ff::{One, Zero};
use std::{collections::BTreeMap, path::Path};
type Form = BTreeMap<(u8, usize), Fr>; // 0=recorded native leaf, 1=authorization base
#[derive(Clone)]
struct Source {
    form: Form,
}
#[derive(Clone)]
struct Target {
    point: dory::GT,
    q: BTreeMap<usize, Form>,
    p: BTreeMap<usize, Form>,
}
struct Model {
    native1: Vec<G1Affine>,
    native2: Vec<G2Affine>,
    pk: dory::ProverKey,
    g1: Vec<Source>,
    g2: Vec<Source>,
    gt: Vec<Target>,
}
fn accumulate(dst: &mut Form, src: &Form, c: Fr) {
    for (k, v) in src {
        let x = dst.entry(*k).or_insert(Fr::zero());
        *x += c * v;
    }
    dst.retain(|_, x| !x.is_zero());
}
impl Model {
    fn source1(&mut self, kind: u8, index: usize) -> Result<usize> {
        if kind > 1
            || index
                >= if kind == 0 {
                    self.native1.len()
                } else {
                    self.pk.p.len()
                }
        {
            return Err("unregistered source1 leaf".into());
        }
        self.g1.push(Source {
            form: [((kind, index), Fr::one())].into_iter().collect(),
        });
        Ok(self.g1.len() - 1)
    }
    fn source2(&mut self, kind: u8, index: usize) -> Result<usize> {
        if kind > 1
            || index
                >= if kind == 0 {
                    self.native2.len()
                } else {
                    self.pk.q.len()
                }
        {
            return Err("unregistered source2 leaf".into());
        }
        self.g2.push(Source {
            form: [((kind, index), Fr::one())].into_iter().collect(),
        });
        Ok(self.g2.len() - 1)
    }
    fn value1(&self, f: &Form) -> G1Affine {
        f.iter()
            .fold(G1::zero(), |x, ((k, i), c)| {
                x + if *k == 0 {
                    self.native1[*i]
                } else {
                    self.pk.p[*i]
                } * c
            })
            .into_affine()
    }
    fn value2(&self, f: &Form) -> G2Affine {
        f.iter()
            .fold(G2::zero(), |x, ((k, i), c)| {
                x + if *k == 0 {
                    self.native2[*i]
                } else {
                    self.pk.q[*i]
                } * c
            })
            .into_affine()
    }
    fn pair(&mut self, a: usize, b: usize) -> Result<usize> {
        let a = self.g1.get(a).ok_or("forward G1 reference")?;
        let b = self.g2.get(b).ok_or("forward G2 reference")?;
        let mut q = BTreeMap::new();
        let mut p = BTreeMap::new();
        for ((kind, i), c) in &b.form {
            if *kind == 1 {
                let mut f = Form::new();
                accumulate(&mut f, &a.form, *c);
                q.insert(*i, f);
            }
        }
        for ((kind, i), c) in &a.form {
            if *kind == 1 {
                let mut f = Form::new();
                accumulate(&mut f, &b.form, *c);
                p.insert(*i, f);
            }
        }
        let point = ark_bn254::Bn254::pairing(self.value1(&a.form), self.value2(&b.form));
        self.gt.push(Target { point, q, p });
        Ok(self.gt.len() - 1)
    }
    fn zero(&mut self) -> usize {
        self.gt.push(Target {
            point: dory::GT::zero(),
            q: BTreeMap::new(),
            p: BTreeMap::new(),
        });
        self.gt.len() - 1
    }
    fn combine(&mut self, a: usize, b: usize, c: Fr) -> Result<usize> {
        let mut t = self.gt.get(a).ok_or("forward GT reference")?.clone();
        let u = self.gt.get(b).ok_or("forward GT reference")?;
        t.point += u.point * c;
        for (i, f) in &u.q {
            accumulate(t.q.entry(*i).or_default(), f, c);
        }
        for (i, f) in &u.p {
            accumulate(t.p.entry(*i).or_default(), f, c);
        }
        self.gt.push(t);
        Ok(self.gt.len() - 1)
    }
    fn maps(&self, t: usize) -> (Vec<G1Affine>, Vec<G2Affine>) {
        let t = &self.gt[t];
        (
            (0..self.pk.q.len())
                .map(|i| {
                    t.q.get(&i)
                        .map(|f| self.value1(f))
                        .unwrap_or(G1Affine::zero())
                })
                .collect(),
            (0..self.pk.p.len())
                .map(|i| {
                    t.p.get(&i)
                        .map(|f| self.value2(f))
                        .unwrap_or(G2Affine::zero())
                })
                .collect(),
        )
    }
}
pub fn audit(archive: &Path, n: usize, keys: &Path) -> Result<serde_json::Value> {
    let pk: dory::ProverKey = dory::read(&keys.join("dory.pk"))?;
    let m = n.max(2).next_power_of_two();
    if n == 0 || pk.p.len() != m || pk.q.len() != m {
        return Err("annotation audit dimensions".into());
    }
    let mut a = Vec::new();
    let mut b = Vec::new();
    let mut c = Vec::new();
    for i in 0..n {
        let packet: Packet = load(archive.join(format!("packets/event-{i}.json")))?;
        let proof: ark_groth16::Proof<ark_bn254::Bn254> = decode(&packet.proof)?;
        a.push(proof.a);
        b.push(proof.b);
        c.push(proof.c);
    }
    while a.len() < m {
        a.push(a[0]);
        b.push(b[0]);
        c.push(c[0]);
    }
    let mut native1 = a.clone();
    native1.extend(&c);
    native1.push(G1Affine::generator());
    let mut native2 = b.clone();
    native2.push(G2Affine::generator());
    let mut model = Model {
        native1,
        native2,
        pk,
        g1: Vec::new(),
        g2: Vec::new(),
        gt: Vec::new(),
    };
    let mut aa = Vec::new();
    let mut bb = Vec::new();
    let mut cc = Vec::new();
    let mut pp = Vec::new();
    let mut qq = Vec::new();
    for i in 0..m {
        aa.push(model.source1(0, i)?);
        cc.push(model.source1(0, m + i)?);
        bb.push(model.source2(0, i)?);
        pp.push(model.source1(1, i)?);
        qq.push(model.source2(1, i)?);
    }
    let (mut da, mut db, mut dc) = (model.zero(), model.zero(), model.zero());
    for i in 0..m {
        let t = model.pair(aa[i], qq[i])?;
        da = model.combine(da, t, Fr::one())?;
        let t = model.pair(pp[i], bb[i])?;
        db = model.combine(db, t, Fr::one())?;
        let t = model.pair(cc[i], qq[i])?;
        dc = model.combine(dc, t, Fr::one())?;
    }
    if model.maps(da).0 != a || model.maps(db).1 != b || model.maps(dc).0 != c {
        return Err("original native proof expression recovery".into());
    }
    let mut products = 0;
    let mut k = m;
    while k > 1 {
        let h = k / 2;
        for (start1, start2, len) in [(0, 0, k), (0, 0, h), (h, 0, h), (0, h, h)] {
            let mut t = model.zero();
            let mut v1 = vec![G1Affine::zero(); m];
            let mut v2 = vec![G2Affine::zero(); m];
            for j in 0..len {
                let q = model.pair(pp[start1 + j], qq[start2 + j])?;
                t = model.combine(t, q, Fr::one())?;
                v1[start2 + j] = model.pk.p[start1 + j];
                v2[start1 + j] = model.pk.q[start2 + j];
            }
            if model.maps(t) != (v1, v2) {
                return Err("unexpanded preprocessing map".into());
            }
            products += 1;
        }
        k = h;
    }
    let ng = model.source1(0, 2 * m)?;
    let nh = model.source2(0, m)?;
    let t = model.pair(ng, nh)?;
    let (q, p) = model.maps(t);
    if model.gt[t].point.is_zero()
        || q.iter().any(|x| !x.is_zero())
        || p.iter().any(|x| !x.is_zero())
    {
        return Err("native residual control".into());
    }
    if model.pair(model.g1.len() + 1, 0).is_ok()
        || model.combine(0, model.gt.len() + 1, Fr::one()).is_ok()
    {
        return Err("forward annotation reference accepted".into());
    }
    Ok(
        serde_json::json!({"status":"pass","scope":"recorded-constructor annotation audit, not extraction from arbitrary wire bytes","native_proofs":n,"padded_components":m,"original_A_B_C_recovered":true,"preprocessing_products_expanded_and_checked":products,"nonzero_native_GT_residual_has_zero_maps":true,"forward_references_rejected":true,"local_setup_trapdoor_read":false,"native_extractor_invoked":false}),
    )
}
