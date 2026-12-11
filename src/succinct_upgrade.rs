//! Post-issuance authorization using separated, independently random point-vector
//! commitments and two joint transparent Dory relations. Original Groth16 proofs are
//! public prover input, never verifier input. This replaces the linear upgrade.
use crate::{
    audit_cut::{self, QueryPK},
    audit_query::{self, Approved},
    crypto::*,
    dory::{self, Geometric, Statement, Transcript, GT},
    local::Packet,
    nova, Result as AppResult,
};
use ark_bn254::{Bn254, Fr, G1Affine, G2Affine};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup, Group as ArkGroup};
use ark_ff::{Field as ArkField, One, Zero};
use ark_groth16::{Proof, VerifyingKey};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use bincode::Options;
use ff::Field;
use group::{Curve, Group};
use halo2curves::bn256::{Fr as F, G1, G2};
use rand::RngCore;
use std::{fs, path::Path, time::Instant};
const V: u64 = if cfg!(feature="four-dory-baseline") {21} else {15};
const ARGUMENTS: usize = if cfg!(feature="four-dory-baseline") {4} else {2};
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
struct Header {
    version: u64,
    base: [u8; 32],
    key: [u8; 32],
    commitments: [GT; 3],
    weighted_b: GT,
    pairing: GT,
    #[cfg(not(feature="four-dory-baseline"))]
    auxiliary_cb: GT,
    sum_c: G1Affine,
    sums: Vec<Fr>,
    eval_b: G2Affine,
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
struct Upgrade {
    header: Header,
    opening: Vec<u8>,
    arguments: Vec<dory::Proof>,
}
// Check fixed protocol dimensions before arkworks' fixed-array decoding. This
// also rejects truncated arrays without entering its unwrap-based generic path.
fn count_at(b: &[u8], offset: usize, want: u64) -> AppResult<()> {
    let a = b.get(offset..offset + 8).ok_or("short vector framing")?;
    if u64::from_le_bytes(a.try_into().unwrap()) != want {
        return Err("noncanonical vector dimension".into());
    }
    Ok(())
}
fn read_upgrade(path: &Path, m: usize) -> AppResult<Upgrade> {
    let d = m.trailing_zeros() as usize;
    let expected = (2592usize * ARGUMENTS)
        .checked_mul(d)
        .and_then(|x| x.checked_add(if cfg!(feature="four-dory-baseline") {3424} else {3600}))
        .ok_or("wire dimensions")?;
    let b = crate::wire::read_bounded(path, expected)?;
    if b.len() != expected {
        return Err("succinct wire size".into());
    }
    let shift=if cfg!(feature="four-dory-baseline") {384} else {0};
    count_at(&b, 2408-shift, 26)?;
    count_at(&b, 3312-shift, 64)?;
    count_at(&b, 3384-shift, ARGUMENTS as u64)?;
    let mut offset = 3392-shift;
    for _ in 0..ARGUMENTS {
        count_at(&b, offset, d as u64)?;
        offset += 8 + 2592 * d + 96;
    }
    if offset != b.len() {
        return Err("succinct wire layout".into());
    }
    let mut r = b.as_slice();
    let v = Upgrade::deserialize_compressed(&mut r)?;
    if !r.is_empty() {
        return Err("succinct suffix".into());
    }
    Ok(v)
}
fn pk(keys: &Path) -> AppResult<dory::ProverKey> {
    dory::read(&keys.join("dory.pk"))
}
fn vk(keys: &Path) -> AppResult<dory::VerifierKey> {
    dory::read(&keys.join("dory.vk"))
}
fn id(keys: &Path) -> AppResult<[u8; 32]> {
    Ok(dory::hash(&fs::read(keys.join("dory.vk"))?))
}
fn bid(h: &Approved) -> AppResult<[u8; 32]> {
    Ok(hex::decode(&h.base_id)?
        .try_into()
        .map_err(|_| "invalid base identity")?)
}
fn initial(h: &Approved, p: &Header) -> AppResult<Transcript> {
    let mut t = Transcript::new(
        if cfg!(feature="four-dory-baseline") {b"ProofRelay/v21/four-Dory"} else {b"ProofRelay/v15/separated-execution"},
        &bincode::serialize(h)?,
    );
    t.object(b"version", &p.version);
    t.object(b"approved-vector-key", &p.key);
    t.object(b"original-vector-commitments", &p.commitments);
    Ok(t)
}
fn after_r(t: &mut Transcript, h: &Header) {
    t.object(b"weighted-B-commitment", &h.weighted_b);
    t.object(b"weighted-pairing", &h.pairing);
    #[cfg(not(feature="four-dory-baseline"))]
    t.object(b"auxiliary-C-B-pairing", &h.auxiliary_cb);
    t.object(b"weighted-C", &h.sum_c);
    t.object(b"authenticated-input-sums", &h.sums);
}
fn context(h: &Approved, p: &Upgrade) -> AppResult<Vec<u8>> {
    let mut b = bincode::serialize(h)?;
    b.extend(dory::bytes(&p.header));
    b.extend(dory::bytes(&p.opening));
    Ok(b)
}
fn statements(p: &Header, r: Fr, eta: Fr) -> Vec<Statement> {
    #[cfg(feature="four-dory-baseline")]
    return vec![
        Statement{c:p.pairing,d1:p.commitments[0],d2:p.weighted_b,e1:G1Affine::zero(),e2:G2Affine::zero(),s1:Geometric::zero(),s2:Geometric::zero()},
        Statement{c:GT::zero(),d1:p.commitments[2],d2:GT::zero(),e1:p.sum_c,e2:G2Affine::zero(),s1:Geometric::zero(),s2:Geometric::new(r)},
        Statement{c:GT::zero(),d1:GT::zero(),d2:p.weighted_b,e1:G1Affine::zero(),e2:p.eval_b,s1:Geometric::new(eta),s2:Geometric::zero()},
        Statement{c:GT::zero(),d1:GT::zero(),d2:p.commitments[1],e1:G1Affine::zero(),e2:p.eval_b,s1:Geometric::new(r*eta),s2:Geometric::zero()},
    ];
    #[cfg(not(feature="four-dory-baseline"))]
    {    vec![
        Statement {
            c: p.pairing,
            d1: p.commitments[0],
            d2: p.weighted_b,
            e1: G1Affine::zero(),
            e2: p.eval_b,
            s1: Geometric::new(eta),
            s2: Geometric::zero(),
        },
        Statement {
            c: p.auxiliary_cb,
            d1: p.commitments[2],
            d2: p.commitments[1],
            e1: p.sum_c,
            e2: p.eval_b,
            s1: Geometric::new(r * eta),
            s2: Geometric::new(r),
        },
    ]
    }
}
// Research ablation only: retain the C/B product and C evaluation, but erase
// exactly the original-B scalar evaluation from the second joint relation.
fn erase_original_b_evaluation(s: &mut [Statement]) {
    let i=ARGUMENTS-1;
    s[i].e2 = G2Affine::zero();
    s[i].s1 = Geometric::zero();
}

fn weights(r: Fr, n: usize) -> Vec<Fr> {
    let mut w = Fr::one();
    (0..n)
        .map(|_| {
            let x = w;
            w *= r;
            x
        })
        .collect()
}
fn msm1(a: &[G1Affine], w: &[Fr]) -> G1Affine {
    use ark_ec::VariableBaseMSM;
    ark_bn254::G1Projective::msm_unchecked(a, w).into_affine()
}
fn msm2(a: &[G2Affine], w: &[Fr]) -> G2Affine {
    use ark_ec::VariableBaseMSM;
    ark_bn254::G2Projective::msm_unchecked(a, w).into_affine()
}
pub fn keygen(n: usize, out: &Path) -> AppResult<serde_json::Value> {
    if out.exists() {
        return Err("separated vector keys exist".into());
    }
    let n = n.max(2).next_power_of_two();
    let t = Instant::now();
    let mut seed = [0u8; 32];
    rand::rngs::OsRng.fill_bytes(&mut seed);
    let (pk, vk) = dory::setup_with_seed(n, &seed)?;
    fs::create_dir_all(out)?;
    fs::write(out.join("public-seed.hex"), hex::encode(seed))?;
    dory::write(&out.join("dory.pk"), &pk)?;
    dory::write(&out.join("dory.vk"), &vk)?;
    Ok(
        serde_json::json!({"status":"pass","padded_proofs":n,"setup_ms":t.elapsed().as_secs_f64()*1000.,"public_prover_key_bytes":fs::metadata(out.join("dory.pk"))?.len(),"verifier_key_bytes":fs::metadata(out.join("dory.vk"))?.len(),"setup_trapdoor":false,"key_id":hex::encode(id(out)?)}),
    )
}
fn inputs(archive: &Path, h: &Approved) -> AppResult<(Vec<Vec<F>>, Vec<Proof<Bn254>>)> {
    let m = h.events.max(2).next_power_of_two();
    let mut cols = vec![vec![F::ZERO; h.rows]; 26];
    let mut proofs: Vec<Proof<Bn254>> = Vec::new();
    for i in 0..h.events {
        let p: Packet = load(archive.join(format!("packets/event-{i}.json")))?;
        let x = p.inputs()?;
        for j in 0..26 {
            cols[j][i] = nova::nf(x[j]);
        }
        proofs.push(decode(&p.proof)?);
    }
    for i in h.events..m {
        proofs.push(proofs[0].clone());
        for j in 0..26 {
            cols[j][i] = cols[j][0];
        }
    }
    Ok((cols, proofs))
}
fn opening(
    h: &Approved,
    query_key: &QueryPK,
    cols: &[Vec<F>],
    r: Fr,
    beta: Fr,
    sums: &[Fr],
) -> AppResult<Vec<u8>> {
    let mut short = vec![F::ZERO; 64 * h.rows];
    for j in 0..26 {
        short[(32 + j) * h.rows..(33 + j) * h.rows].copy_from_slice(&cols[j]);
    }
    let ck = crate::committed::CK {
        powers_of_g: query_key.bases.clone(),
        powers_of_h: Vec::new(),
    };
    let o = audit_cut::opening(
        &ck,
        &short,
        h.rows,
        nova::nf(r),
        nova::nf(beta),
        &sums.iter().copied().map(nova::nf).collect::<Vec<_>>(),
    )?;
    Ok(bincode::serialize(&o)?)
}
fn assemble(
    h: &Approved,
    qpk: &QueryPK,
    cols: &[Vec<F>],
    proofs: &[Proof<Bn254>],
    vector_keys: &Path,
    mode: u8,
    local_vk: &Path,
) -> AppResult<Upgrade> {
    let pp = pk(vector_keys)?;
    let v = vk(vector_keys)?;
    let m = h.events.max(2).next_power_of_two();
    if v.n as usize != m || pp.p.len() != m || pp.q.len() != m {
        return Err("succinct key capacity".into());
    }
    let mut a = proofs.iter().map(|p| p.a).collect::<Vec<_>>();
    let mut b = proofs.iter().map(|p| p.b).collect::<Vec<_>>();
    let mut c = proofs.iter().map(|p| p.c).collect::<Vec<_>>();
    if mode == 2 {
        if m < 28 {
            return Err("copy ablation needs at least28 slots".into());
        }
        let lv: VerifyingKey<Bn254> = load_bin(local_vk)?;
        a.fill(G1Affine::zero());
        b.fill(G2Affine::zero());
        c.fill(G1Affine::zero());
        a[0] = lv.alpha_g1;
        a[1] = lv.gamma_abc_g1[0];
        for j in 0..26 {
            a[j + 2] = lv.gamma_abc_g1[j + 1];
        }
    }
    let commitments = [
        dory::ip(&a, &pp.q),
        dory::ip(&pp.p, &b),
        dory::ip(&c, &pp.q),
    ];
    let mut p = Upgrade {
        header: Header {
            version: V,
            base: bid(h)?,
            key: id(vector_keys)?,
            commitments,
            weighted_b: GT::zero(),
            pairing: GT::zero(),
            #[cfg(not(feature="four-dory-baseline"))]
            auxiliary_cb: dory::ip(&c, &b),
            sum_c: G1Affine::zero(),
            sums: vec![Fr::zero(); 26],
            eval_b: G2Affine::zero(),
        },
        opening: Vec::new(),
        arguments: Vec::new(),
    };
    let mut tr = initial(h, &p.header)?;
    let r = tr.coin(b"row-weight-r");
    let w = weights(r, m);
    let mut bp = b
        .iter()
        .zip(&w)
        .map(|(b, w)| (*b * (*w)).into_affine())
        .collect::<Vec<_>>();
    if mode == 2 {
        let lv: VerifyingKey<Bn254> = load_bin(local_vk)?;
        let total: Fr = w.iter().sum();
        bp[0] = (lv.beta_g2 * total).into_affine();
        bp[1] = (lv.gamma_g2 * total).into_affine();
        for j in 0..26 {
            let sj: Fr = cols[j][..m]
                .iter()
                .zip(&w)
                .map(|(x, w)| nova::fq(*x) * w)
                .sum();
            bp[j + 2] = (lv.gamma_g2 * sj).into_affine();
        }
    }
    p.header.weighted_b = dory::ip(&pp.p, &bp);
    p.header.pairing = dory::ip(&a, &bp);
    p.header.sum_c = msm1(&c, &w);
    for j in 0..26 {
        p.header.sums[j] = cols[j][..m]
            .iter()
            .zip(&w)
            .map(|(x, w)| nova::fq(*x) * w)
            .sum();
    }
    after_r(&mut tr, &p.header);
    let eta = tr.coin(b"weight-copy-eta");
    let beta = tr.coin(b"column-opening-beta");
    p.header.eval_b = msm2(&bp, &weights(eta, m));
    p.opening = opening(h, &qpk, &cols, r, beta, &p.header.sums)?;
    let ctx = context(h, &p)?;
    let mut st = statements(&p.header, r, eta);
    if mode == 2 {
        erase_original_b_evaluation(&mut st);
    }
    let za=vec![G1Affine::zero();m];
    let zb=vec![G2Affine::zero();m];
    let witnesses = if cfg!(feature="four-dory-baseline") {vec![(&a,&bp),(&c,&zb),(&za,&bp),(&za,&b)]} else {vec![(&a,&bp),(&c,&b)]};
    for (i, ((a, b), s)) in witnesses.into_iter().zip(&st).enumerate() {
        let mut cc = ctx.clone();
        cc.extend((i as u64).to_le_bytes());
        p.arguments.push(dory::prove(&pp, &v, s, a, b, &cc)?);
    }
    Ok(p)
}

fn build(
    archive: &Path,
    h: &Approved,
    keys: &Path,
    vector_keys: &Path,
    mode: u8,
) -> AppResult<Upgrade> {
    audit_query::check_handle(h, keys)?;
    if h.columns.len() != 26 {
        return Err("succinct upgrade needs approved exact columns".into());
    }
    let (cols, mut proofs) = inputs(archive, h)?;
    let qpk: QueryPK = nova::bin_load(keys.join("audit.pk.bin"))?;
    for j in 0..26 {
        if audit_cut::query_commit(&qpk, &cols[j])?.group().to_affine() != h.columns[j] {
            return Err("succinct archive differs from exact origin".into());
        }
    }
    if mode == 1 {
        proofs[0].c = (proofs[0].c + ark_bn254::G1Projective::generator()).into_affine();
    }
    assemble(
        h,
        &qpk,
        &cols,
        &proofs,
        vector_keys,
        mode,
        &archive.join("params/local.vk"),
    )
}
fn verify_inner(
    h: &Approved,
    keys: &Path,
    vector_keys: &Path,
    local_vk: &Path,
    p: &Upgrade,
) -> AppResult<()> {
    let cvk = audit_query::check_handle(h, keys)?;
    verify_relations(h, &cvk, vector_keys, local_vk, p, false)
}
fn verify_relations(
    h: &Approved,
    cvk: &audit_cut::CutVK,
    vector_keys: &Path,
    local_vk: &Path,
    p: &Upgrade,
    omit_original_B: bool,
) -> AppResult<()> {
    let v = vk(vector_keys)?;
    let m = h.events.max(2).next_power_of_two();
    let ph = &p.header;
    if h.columns.len() != 26
        || ph.version != V
        || ph.base != bid(h)?
        || ph.key != id(vector_keys)?
        || v.n as usize != m
        || ph.sums.len() != 26
        || p.arguments.len() != ARGUMENTS
    {
        return Err("succinct authorization context/shape".into());
    }
    let mut tr = initial(h, ph)?;
    let r = tr.coin(b"row-weight-r");
    after_r(&mut tr, ph);
    let eta = tr.coin(b"weight-copy-eta");
    let beta = tr.coin(b"column-opening-beta");
    let o: halo2curves::bn256::G1Affine = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(128)
        .reject_trailing_bytes()
        .deserialize(&p.opening)?;
    crate::wire::point(&o)?;
    let (mut comm, mut value, mut w) = (G1::identity(), F::ZERO, F::ONE);
    for j in 0..26 {
        comm += G1::from(h.columns[j]) * w;
        value += nova::nf(ph.sums[j]) * w;
        w *= nova::nf(beta);
    }
    if !audit_cut::pair(
        &[
            (comm - G1::from(cvk.g) * value).to_affine(),
            (-G1::from(o)).to_affine(),
        ],
        &[
            cvk.h,
            (G2::from(cvk.tau_h) - G2::from(cvk.h) * nova::nf(r)).to_affine(),
        ],
    ) {
        return Err("succinct authenticated-input opening".into());
    }
    let ctx = context(h, p)?;
    let mut st = statements(ph, r, eta);
    if omit_original_B {
        erase_original_b_evaluation(&mut st);
    }
    for (i, (s, a)) in st.iter().zip(&p.arguments).enumerate() {
        let mut cc = ctx.clone();
        cc.extend((i as u64).to_le_bytes());
        dory::verify(&v, s, a, &cc)?;
    }
    let key: VerifyingKey<Bn254> = load_bin(local_vk)?;
    if key.gamma_abc_g1.len() != 27 {
        return Err("succinct local key width".into());
    }
    let total = if r == Fr::one() {
        Fr::from(m as u64)
    } else {
        (r.pow([m as u64]) - Fr::one()) * (r - Fr::one()).inverse().unwrap()
    };
    let mut k = key.gamma_abc_g1[0] * total;
    for j in 0..26 {
        k += key.gamma_abc_g1[j + 1] * ph.sums[j];
    }
    if ph.pairing
        != Bn254::multi_pairing(
            [
                (key.alpha_g1 * total).into_affine(),
                ph.sum_c,
                k.into_affine(),
            ],
            [key.beta_g2, key.delta_g2, key.gamma_g2],
        )
    {
        return Err("succinct local-proof batch equation".into());
    }
    Ok(())
}
pub fn prove(
    archive: &Path,
    base_path: &Path,
    keys: &Path,
    vector_keys: &Path,
    out: &Path,
) -> AppResult<serde_json::Value> {
    if out.exists() {
        return Err("succinct output exists".into());
    }
    let h: Approved = load(base_path)?;
    let t = Instant::now();
    let p = build(archive, &h, keys, vector_keys, 0)?;
    let prove_ms = t.elapsed().as_secs_f64() * 1000.;
    let t = Instant::now();
    verify_inner(&h, keys, vector_keys, &archive.join("params/local.vk"), &p)?;
    let self_verify_ms = t.elapsed().as_secs_f64() * 1000.;
    dory::write(out, &p)?;
    Ok(
        serde_json::json!({"status":"pass","succinct_prove_ms":prove_ms,"self_verify_ms":self_verify_ms,"proof_bytes":fs::metadata(out)?.len(),"events":h.events,"dory_rounds":p.arguments[0].rounds.len(),"original_local_proofs_transmitted":0,"private_witnesses_read":false,"execution_reproved":false,"foreign_extractor_used":false}),
    )
}
pub fn verify_root(
    context_dir: &Path,
    n: usize,
    keys: &Path,
    core: &Path,
    vector_keys: &Path,
    path: &Path,
) -> AppResult<serde_json::Value> {
    let t = Instant::now();
    let (h, base) = audit_query::approved_base(context_dir, n, keys, core, false)?;
    let tt = Instant::now();
    let p: Upgrade = read_upgrade(path, h.events.max(2).next_power_of_two())?;
    let decode_ms = tt.elapsed().as_secs_f64() * 1000.;
    verify_inner(
        &h,
        keys,
        vector_keys,
        &context_dir.join("params/local.vk"),
        &p,
    )?;
    Ok(
        serde_json::json!({"status":"pass","succinct_verify_ms":tt.elapsed().as_secs_f64()*1000.,"decode_and_subgroup_ms":decode_ms,"total_verify_ms":t.elapsed().as_secs_f64()*1000.,"upgrade_bytes":fs::metadata(path)?.len(),"total_certificate_bytes":base["certificate_bytes"].as_u64().unwrap_or(0)+fs::metadata(path)?.len(),"private_computation_authorized":true,"original_local_proofs_read":false,"source_table_read":false,"foreign_extractor_used":false,"base_verification":base}),
    )
}
pub fn attacks(
    archive: &Path,
    base_path: &Path,
    keys: &Path,
    vector_keys: &Path,
    path: &Path,
) -> AppResult<serde_json::Value> {
    let h: Approved = load(base_path)?;
    let p: Upgrade = read_upgrade(path, h.events.max(2).next_power_of_two())?;
    verify_inner(&h, keys, vector_keys, &archive.join("params/local.vk"), &p)?;
    let mut cases = Vec::new();
    for i in 0..6 {
        let mut bad = p.clone();
        let label = match i {
            0 => {
                bad.header.base = [0; 32];
                "wrong-base"
            }
            1 => {
                bad.header.commitments[1] +=
                    Bn254::pairing(G1Affine::generator(), G2Affine::generator());
                "changed-B-origin"
            }
            2 => {
                bad.header.sums[11] += Fr::one();
                "changed-input"
            }
            3 => {
                bad.arguments[1].rounds[0].cross[0] +=
                    Bn254::pairing(G1Affine::generator(), G2Affine::generator());
                "changed-copy-proof"
            }
            4 => {
                bad.arguments[0].rounds.pop();
                "missing-Dory-round"
            }
            _ => {
                bad.header.eval_b =
                    (bad.header.eval_b + ark_bn254::G2Projective::generator()).into_affine();
                "changed-copy-evaluation"
            }
        };
        if verify_inner(
            &h,
            keys,
            vector_keys,
            &archive.join("params/local.vk"),
            &bad,
        )
        .is_ok()
        {
            return Err(format!("accepted succinct mutation {label}").into());
        }
        cases.push(label);
    }
    let bad = build(archive, &h, keys, vector_keys, 1)?;
    let error = verify_inner(
        &h,
        keys,
        vector_keys,
        &archive.join("params/local.vk"),
        &bad,
    )
    .unwrap_err()
    .to_string();
    if !error.contains("succinct local-proof batch equation") {
        return Err(format!("bad-local control stopped too soon: {error}").into());
    }
    Ok(
        serde_json::json!({"status":"pass","mutations_rejected":cases,"invalid_local_proof_all_joint_Dory_and_input_checks_pass":true,"invalid_local_proof_rejected_at_final_batch":true}),
    )
}

pub fn audit_key(keys: &Path) -> AppResult<serde_json::Value> {
    let v = vk(keys)?;
    let seed: [u8; 32] = hex::decode(fs::read_to_string(keys.join("public-seed.hex"))?.trim())?
        .try_into()
        .map_err(|_| "seed width")?;
    let (pp, recomputed) = dory::setup_with_seed(v.n as usize, &seed)?;
    if dory::bytes(&recomputed) != dory::bytes(&v) || dory::bytes(&pp) != dory::bytes(&pk(keys)?) {
        return Err("public point-base derivation mismatch".into());
    }
    Ok(
        serde_json::json!({"status":"pass","public_seed_derivation_recomputed":true,"opposite_group_exponent_copies_published":false,"online_verification_runs_this_preprocessing":false}),
    )
}

pub fn copy_ablation(
    archive: &Path,
    base_path: &Path,
    keys: &Path,
    vector_keys: &Path,
) -> AppResult<serde_json::Value> {
    let h: Approved = load(base_path)?;
    let cvk = audit_query::check_handle(&h, keys)?;
    let p = build(archive, &h, keys, vector_keys, 2)?;
    let e = verify_inner(&h, keys, vector_keys, &archive.join("params/local.vk"), &p)
        .unwrap_err()
        .to_string();
    if !e.contains("Dory terminal") {
        return Err(format!("copy ablation failed before Dory: {e}").into());
    }
    verify_relations(
        &h,
        &cvk,
        vector_keys,
        &archive.join("params/local.vk"),
        &p,
        true,
    )?;
    Ok(
        serde_json::json!({"status":"pass","fabricated_original_B_all_identity":true,"all_required_source_input_openings_and_final_batch_pass":true,"omitting_only_original_B_evaluation_accepts":true,"complete_two_joint_verifier_rejects":true,"full_protocol_forgery_claimed":false,"joint_C_B_product_and_C_evaluation_retained":true}),
    )
}

// Large kernel experiments deliberately do NOT claim source-execution authority.
// They pin a table of valid, repeated local statements, but contain NO control
// proof or closed source workflow. The tag cannot pass audit_query::check_handle.
#[derive(serde::Serialize, serde::Deserialize)]
struct KernelContext {
    benchmark_only: bool,
    source_execution_certified: bool,
    table: Approved,
}
#[derive(serde::Serialize, serde::Deserialize)]
struct KernelProducer {
    columns: Vec<Vec<F>>,
    proofs: Vec<String>,
}
pub fn kernel_prepare(
    archive: &Path,
    seed_n: usize,
    n: usize,
    source_keys: &Path,
    out: &Path,
) -> AppResult<serde_json::Value> {
    if out.exists() || n < 2 || !n.is_power_of_two() || seed_n == 0 {
        return Err("kernel fixture arguments/output".into());
    }
    let started = Instant::now();
    let key: VerifyingKey<Bn254> = load_bin(archive.join("params/local.vk"))?;
    let pvk = ark_groth16::prepare_verifying_key(&key);
    let mut seed = Vec::new();
    for i in 0..seed_n {
        let p: Packet = load(archive.join(format!("packets/event-{i}.json")))?;
        let proof: Proof<Bn254> = decode(&p.proof)?;
        let x = p.inputs()?;
        if !ark_groth16::Groth16::<Bn254>::verify_proof(&pvk, &proof, &x)? {
            return Err("invalid kernel seed proof".into());
        }
        seed.push((p, x));
    }
    // Read only the needed prefix from the approved FULL universal SRS file. This
    // does not pretend a prefix is a new adversarial degree boundary.
    let mut reader = std::io::BufReader::new(fs::File::open(source_keys.join("ck.bin"))?);
    let len: u64 = bincode::deserialize_from(&mut reader)?;
    if n as u64 > len {
        return Err("kernel SRS capacity".into());
    }
    let mut bases = Vec::new();
    for _ in 0..n {
        bases.push(bincode::deserialize_from(&mut reader)?);
    }
    let source: QueryPK = nova::bin_load(source_keys.join("audit.pk.bin"))?;
    let qpk = QueryPK {
        bases,
        eval: source.eval,
    };
    let mut columns = vec![vec![F::ZERO; n]; 26];
    let mut proofs = Vec::new();
    for i in 0..n {
        let (p, x) = &seed[i % seed_n];
        for j in 0..26 {
            columns[j][i] = nova::nf(x[j]);
        }
        proofs.push(p.proof.clone());
    }
    let columns_comm = columns
        .iter()
        .map(|c| Ok(audit_cut::query_commit(&qpk, c)?.group().to_affine()))
        .collect::<AppResult<Vec<_>>>()?;
    let base = hex::encode(dory::hash(&bincode::serialize(&(
        b"ProofRelay/v15/benchmark-only",
        n,
        &columns_comm,
    ))?));
    let table = Approved {
        version: "ProofRelay/v15/benchmark-only".into(),
        base_id: base,
        key_id: "NO-source-execution-authority".into(),
        audit_vk_hash: String::new(),
        rows: n,
        events: n,
        scope: "benchmark-only-pinned-input-columns".into(),
        columns: columns_comm,
        comm_w: crate::committed::Comm::from_group(G1::identity()),
    };
    fs::create_dir_all(out)?;
    save(
        out.join("benchmark-context.json"),
        &KernelContext {
            benchmark_only: true,
            source_execution_certified: false,
            table,
        },
    )?;
    nova::bin_save(
        out.join("kernel-producer.bin"),
        &KernelProducer { columns, proofs },
    )?;
    nova::bin_save(out.join("short-opening.pk.bin"), &qpk)?;
    fs::copy(archive.join("params/local.vk"), out.join("local.vk"))?;
    fs::copy(
        source_keys.join("audit.vk.bin"),
        out.join("source-opening.vk.bin"),
    )?;
    let setup = keygen(n, &out.join("vector-keys"))?;
    Ok(
        serde_json::json!({"status":"pass","benchmark_only":true,"source_execution_certified":false,"valid_seed_statements":seed_n,"local_proof_slots":n,"unique_seed_statements":seed_n,"new_private_proofs":0,"preparation_ms":started.elapsed().as_secs_f64()*1000.,"vector_setup":setup}),
    )
}
fn kernel_context(root: &Path) -> AppResult<KernelContext> {
    let c: KernelContext = load(root.join("benchmark-context.json"))?;
    if !c.benchmark_only
        || c.source_execution_certified
        || c.table.version != "ProofRelay/v15/benchmark-only"
    {
        return Err("kernel fixture cannot be source authority".into());
    }
    Ok(c)
}
pub fn kernel_prove(root: &Path, out: &Path) -> AppResult<serde_json::Value> {
    if out.exists() {
        return Err("kernel proof exists".into());
    }
    let started = Instant::now();
    let c = kernel_context(root)?;
    let data: KernelProducer = nova::bin_load(root.join("kernel-producer.bin"))?;
    let proofs = data
        .proofs
        .iter()
        .map(|p| decode::<Proof<Bn254>>(p))
        .collect::<AppResult<Vec<_>>>()?;
    let qpk: QueryPK = nova::bin_load(root.join("short-opening.pk.bin"))?;
    let p = assemble(
        &c.table,
        &qpk,
        &data.columns,
        &proofs,
        &root.join("vector-keys"),
        0,
        &root.join("local.vk"),
    )?;
    let prover_ms = started.elapsed().as_secs_f64() * 1000.;
    let cvk: audit_cut::CutVK = nova::bin_load(root.join("source-opening.vk.bin"))?;
    let t = Instant::now();
    verify_relations(
        &c.table,
        &cvk,
        &root.join("vector-keys"),
        &root.join("local.vk"),
        &p,
        false,
    )?;
    let self_verify_ms = t.elapsed().as_secs_f64() * 1000.;
    dory::write(out, &p)?;
    Ok(
        serde_json::json!({"status":"pass","benchmark_only":true,"source_execution_certified":false,"events":c.table.events,"prove_ms":prover_ms,"self_verify_ms":self_verify_ms,"proof_bytes":fs::metadata(out)?.len()}),
    )
}
pub fn kernel_verify(root: &Path, proof: &Path) -> AppResult<serde_json::Value> {
    let t = Instant::now();
    let c = kernel_context(root)?;
    let p: Upgrade = read_upgrade(proof, c.table.events.max(2).next_power_of_two())?;
    let decode_ms = t.elapsed().as_secs_f64() * 1000.;
    let cvk: audit_cut::CutVK = nova::bin_load(root.join("source-opening.vk.bin"))?;
    verify_relations(
        &c.table,
        &cvk,
        &root.join("vector-keys"),
        &root.join("local.vk"),
        &p,
        false,
    )?;
    Ok(
        serde_json::json!({"status":"pass","benchmark_only":true,"source_execution_certified":false,"private_computation_authorized":false,"events":c.table.events,"verify_ms":t.elapsed().as_secs_f64()*1000.,"decode_and_subgroup_ms":decode_ms,"proof_bytes":fs::metadata(proof)?.len(),"local_proofs_read":0,"source_table_read":false,"dory_rounds_total":2*p.arguments[0].rounds.len(),"linear_field_weight_loop":false}),
    )
}

// Honest owner-side generation of distinct statements; witnesses never leave
// memory. This is NOT a new closed source workflow, and is labelled as such.
#[cfg(not(feature = "minimum"))]
pub fn unique_fixture(
    owner: &Path,
    event: &Path,
    n: usize,
    out: &Path,
) -> AppResult<serde_json::Value> {
    use crate::local::{self, Local, Policy, PrivateEvent};
    use ark_ff::UniformRand;
    if out.exists() || n == 0 {
        return Err("unique fixture output/count".into());
    }
    let policy: Policy = load(owner.join("policy.json"))?;
    let original: PrivateEvent = load(event)?;
    let secret = load_bin(owner.join("agent.secret"))?;
    let t = Instant::now();
    let pk = local::load_proving_key(owner)?;
    let load_ms = t.elapsed().as_secs_f64() * 1000.;
    let pvk = ark_groth16::prepare_verifying_key(&pk.vk);
    fs::create_dir_all(out.join("packets"))?;
    fs::create_dir_all(out.join("params"))?;
    save_bin(out.join("params/local.vk"), &pk.vk)?;
    let t = Instant::now();
    for i in 0..n {
        let mut changed = original.clone();
        let salt = crate::json_adapter::salt();
        changed.salts[3] = encode(&salt);
        changed.public[11] = encode(&local::commit(changed.values[3], salt, local::STATE));
        let changed = local::agent_sign(&policy, secret, changed)?;
        let proof = ark_groth16::Groth16::<Bn254>::create_random_proof_with_reduction(
            Local {
                policy: policy.clone(),
                event: changed.clone(),
            },
            &pk,
            &mut rand::rngs::OsRng,
        )?;
        let packet = Packet {
            public: changed.public,
            proof: encode(&proof),
        };
        if !ark_groth16::Groth16::<Bn254>::verify_proof(&pvk, &proof, &packet.inputs()?)? {
            return Err("fresh private proof invalid".into());
        }
        save(out.join(format!("packets/event-{i}.json")), &packet)?;
        if (i + 1) % 32 == 0 {
            eprintln!("unique valid private proofs {}/{}", i + 1, n);
        }
    }
    Ok(
        serde_json::json!({"status":"pass","new_private_proofs":n,"distinct_statement_coordinate":11,"all_proofs_individually_verified":true,"source_execution_certified":false,"pk_load_ms":load_ms,"generation_ms":t.elapsed().as_secs_f64()*1000.,"private_witnesses_exported":false,"model_calls":0}),
    )
}
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
struct LinearKernel {
    proofs: Vec<Proof<Bn254>>,
    sums: Vec<Fr>,
    opening: Vec<u8>,
}
fn linear_challenges(h: &Approved, p: &LinearKernel) -> AppResult<(Fr, Fr)> {
    let mut tr = Transcript::new(b"ProofRelay/v15/canonical-vector", &bincode::serialize(h)?);
    tr.object(b"original-local-proof-vector", &p.proofs);
    let r = tr.coin(b"row-weight-r");
    tr.object(b"authenticated-input-sums", &p.sums);
    let beta = tr.coin(b"column-opening-beta");
    Ok((r, beta))
}
fn linear_relations(
    h: &Approved,
    cvk: &audit_cut::CutVK,
    local_vk: &Path,
    p: &LinearKernel,
) -> AppResult<()> {
    if p.proofs.len() != h.events || p.sums.len() != 26 {
        return Err("linear kernel shape".into());
    }
    let (r, beta) = linear_challenges(h, p)?;
    let o: halo2curves::bn256::G1Affine = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(128)
        .reject_trailing_bytes()
        .deserialize(&p.opening)?;
    crate::wire::point(&o)?;
    let (mut comm, mut value, mut w) = (G1::identity(), F::ZERO, F::ONE);
    for j in 0..26 {
        comm += G1::from(h.columns[j]) * w;
        value += nova::nf(p.sums[j]) * w;
        w *= nova::nf(beta);
    }
    if !audit_cut::pair(
        &[
            (comm - G1::from(cvk.g) * value).to_affine(),
            (-G1::from(o)).to_affine(),
        ],
        &[
            cvk.h,
            (G2::from(cvk.tau_h) - G2::from(cvk.h) * nova::nf(r)).to_affine(),
        ],
    ) {
        return Err("linear kernel opening".into());
    }
    let key: VerifyingKey<Bn254> = load_bin(local_vk)?;
    let mut ws = vec![Fr::zero(); h.events];
    let (mut total, mut power) = (Fr::zero(), Fr::one());
    for i in 0..h.events.max(2).next_power_of_two() {
        ws[if i < h.events { i } else { 0 }] += power;
        total += power;
        power *= r;
    }

    let c = p
        .proofs
        .iter()
        .zip(&ws)
        .fold(ark_bn254::G1Projective::zero(), |a, (p, w)| a + p.c * (*w));
    let mut k = key.gamma_abc_g1[0] * total;
    for j in 0..26 {
        k += key.gamma_abc_g1[j + 1] * p.sums[j];
    }
    // One final exponentiation, matching the strongest explicit-vector batch.
    let mut aa = p
        .proofs
        .iter()
        .zip(&ws)
        .map(|(p, w)| (p.a * (*w)).into_affine())
        .collect::<Vec<_>>();
    let mut bb = p.proofs.iter().map(|p| p.b).collect::<Vec<_>>();
    aa.extend([
        (-(key.alpha_g1 * total)).into_affine(),
        (-c).into_affine(),
        (-k).into_affine(),
    ]);
    bb.extend([key.beta_g2, key.delta_g2, key.gamma_g2]);
    if !Bn254::multi_pairing(aa, bb).is_zero() {
        return Err("canonical vector batch".into());
    }
    Ok(())
}
fn linear_check(root: &Path, h: &Approved, p: &LinearKernel) -> AppResult<()> {
    let cvk: audit_cut::CutVK = nova::bin_load(root.join("source-opening.vk.bin"))?;
    linear_relations(h, &cvk, &root.join("local.vk"), p)
}
fn read_linear(path: &Path, n: usize) -> AppResult<LinearKernel> {
    let expected = n
        .checked_mul(128)
        .and_then(|x| x.checked_add(920))
        .ok_or("canonical vector size")?;
    let b = crate::wire::read_bounded(path, expected)?;
    if b.len() != expected {
        return Err("canonical vector wire size".into());
    }
    count_at(&b, 0, n as u64)?;
    count_at(&b, 8 + 128 * n, 26)?;
    count_at(&b, 848 + 128 * n, 64)?;
    let mut r = b.as_slice();
    let p = LinearKernel::deserialize_compressed(&mut r)?;
    if !r.is_empty() {
        return Err("canonical vector suffix".into());
    }
    Ok(p)
}
fn canonical_source_build(
    archive: &Path,
    h: &Approved,
    keys: &Path,
    bad: bool,
) -> AppResult<LinearKernel> {
    audit_query::check_handle(h, keys)?;
    let (cols, mut proofs) = inputs(archive, h)?;
    proofs.truncate(h.events);
    if bad {
        proofs[0].c = (proofs[0].c + ark_bn254::G1Projective::generator()).into_affine();
    }
    let qpk: QueryPK = nova::bin_load(keys.join("audit.pk.bin"))?;
    for j in 0..26 {
        if audit_cut::query_commit(&qpk, &cols[j])?.group().to_affine() != h.columns[j] {
            return Err("canonical vector origin".into());
        }
    }
    let mut p = LinearKernel {
        proofs,
        sums: vec![Fr::zero(); 26],
        opening: Vec::new(),
    };
    let (r, _) = linear_challenges(h, &p)?;
    let w = weights(r, h.events.max(2).next_power_of_two());
    for j in 0..26 {
        p.sums[j] = cols[j].iter().zip(&w).map(|(x, w)| nova::fq(*x) * w).sum();
    }
    let (_, beta) = linear_challenges(h, &p)?;
    p.opening = opening(h, &qpk, &cols, r, beta, &p.sums)?;
    Ok(p)
}
pub fn canonical_source_prove(
    archive: &Path,
    base: &Path,
    keys: &Path,
    out: &Path,
) -> AppResult<serde_json::Value> {
    if out.exists() {
        return Err("canonical vector output exists".into());
    }
    let h: Approved = load(base)?;
    let t = Instant::now();
    let p = canonical_source_build(archive, &h, keys, false)?;
    let prove_ms = t.elapsed().as_secs_f64() * 1000.;
    let cvk = audit_query::check_handle(&h, keys)?;
    linear_relations(&h, &cvk, &archive.join("params/local.vk"), &p)?;
    dory::write(out, &p)?;
    Ok(
        serde_json::json!({"status":"pass","prove_ms":prove_ms,"proof_bytes":fs::metadata(out)?.len(),"events":h.events,"source_execution_certified":true,"private_witnesses_read":false}),
    )
}
pub fn canonical_source_verify(
    context: &Path,
    n: usize,
    keys: &Path,
    core: &Path,
    path: &Path,
) -> AppResult<serde_json::Value> {
    let t = Instant::now();
    let (h, base) = audit_query::approved_base(context, n, keys, core, false)?;
    let tt = Instant::now();
    let p = read_linear(path, h.events)?;
    let decode_ms = tt.elapsed().as_secs_f64() * 1000.;
    let cvk = audit_query::check_handle(&h, keys)?;
    linear_relations(&h, &cvk, &context.join("params/local.vk"), &p)?;
    Ok(
        serde_json::json!({"status":"pass","total_verify_ms":t.elapsed().as_secs_f64()*1000.,"upgrade_verify_ms":tt.elapsed().as_secs_f64()*1000.,"decode_and_subgroup_ms":decode_ms,"upgrade_bytes":fs::metadata(path)?.len(),"total_certificate_bytes":base["certificate_bytes"].as_u64().unwrap_or(0)+fs::metadata(path)?.len(),"private_computation_authorized":true,"original_local_proofs_read":h.events,"source_table_read":false,"source_execution_certified":true,"base_verification":base}),
    )
}
pub fn canonical_source_attacks(
    archive: &Path,
    base: &Path,
    keys: &Path,
) -> AppResult<serde_json::Value> {
    let h: Approved = load(base)?;
    let p = canonical_source_build(archive, &h, keys, true)?;
    let cvk = audit_query::check_handle(&h, keys)?;
    let e = linear_relations(&h, &cvk, &archive.join("params/local.vk"), &p)
        .unwrap_err()
        .to_string();
    if e != "canonical vector batch" {
        return Err(format!("canonical control stopped too early:{e}").into());
    }
    Ok(
        serde_json::json!({"status":"pass","invalid_native_proof_reaches_valid_input_opening_and_fails_batch":true}),
    )
}

pub fn linear_kernel_prove(root: &Path, out: &Path) -> AppResult<serde_json::Value> {
    if out.exists() {
        return Err("linear proof exists".into());
    }
    let t = Instant::now();
    let c = kernel_context(root)?;
    let d: KernelProducer = nova::bin_load(root.join("kernel-producer.bin"))?;
    let mut p = LinearKernel {
        proofs: d
            .proofs
            .iter()
            .map(|s| decode(s))
            .collect::<AppResult<Vec<_>>>()?,
        sums: vec![Fr::zero(); 26],
        opening: Vec::new(),
    };
    let (r, _) = linear_challenges(&c.table, &p)?;
    let w = weights(r, c.table.events);
    for j in 0..26 {
        p.sums[j] = d.columns[j]
            .iter()
            .zip(&w)
            .map(|(x, w)| nova::fq(*x) * w)
            .sum();
    }
    let (_, beta) = linear_challenges(&c.table, &p)?;
    let qpk: QueryPK = nova::bin_load(root.join("short-opening.pk.bin"))?;
    p.opening = opening(&c.table, &qpk, &d.columns, r, beta, &p.sums)?;
    let prove_ms = t.elapsed().as_secs_f64() * 1000.;
    linear_check(root, &c.table, &p)?;
    dory::write(out, &p)?;
    Ok(
        serde_json::json!({"status":"pass","benchmark_only":true,"source_execution_certified":false,"prove_ms":prove_ms,"proof_bytes":fs::metadata(out)?.len()}),
    )
}
pub fn linear_kernel_verify(root: &Path, path: &Path) -> AppResult<serde_json::Value> {
    let t = Instant::now();
    let c = kernel_context(root)?;
    let p: LinearKernel = read_linear(path, c.table.events)?;
    let decode_ms = t.elapsed().as_secs_f64() * 1000.;
    linear_check(root, &c.table, &p)?;
    Ok(
        serde_json::json!({"status":"pass","benchmark_only":true,"source_execution_certified":false,"events":c.table.events,"verify_ms":t.elapsed().as_secs_f64()*1000.,"decode_and_subgroup_ms":decode_ms,"proof_bytes":fs::metadata(path)?.len(),"local_proofs_read":p.proofs.len()}),
    )
}

#[cfg(test)]
mod succinct_wire_tests {
    use super::*;
    #[test]
    fn fixed_frame_counts_reject_short_or_huge_vectors() {
        let mut b = vec![0u8; 24];
        b[8..16].copy_from_slice(&26u64.to_le_bytes());
        assert!(count_at(&b, 8, 26).is_ok());
        assert!(count_at(&b, 8, u64::MAX).is_err());
        assert!(count_at(&b, 20, 0).is_err());
    }
}

// Typed execution profile: the control certificate alone grants no authority.
// Both comparison paths use this identical control and exact-origin check.
pub fn control_prove(archive:&Path,n:usize,keys:&Path,control:&Path,vector_keys:&Path,out:&Path,linear:bool)->AppResult<serde_json::Value>{
    if out.exists(){return Err("control upgrade output exists".into());}
    let checked=crate::control_certificate::checked(archive,n,keys,control)?;
    let h=checked.handle;
    let t=Instant::now();
    let prove_ms;
    if linear {
        let p=canonical_source_build(archive,&h,keys,false)?;
        prove_ms=t.elapsed().as_secs_f64()*1000.;
        let cvk=audit_query::check_handle(&h,keys)?;
        linear_relations(&h,&cvk,&archive.join("params/local.vk"),&p)?;
        dory::write(out,&p)?;
    } else {
        let p=build(archive,&h,keys,vector_keys,0)?;
        prove_ms=t.elapsed().as_secs_f64()*1000.;
        verify_inner(&h,keys,vector_keys,&archive.join("params/local.vk"),&p)?;
        dory::write(out,&p)?;
    }
    Ok(serde_json::json!({"status":"pass","events":n,"upgrade_prove_ms":prove_ms,"prove_selfcheck_write_ms":t.elapsed().as_secs_f64()*1000.,"proof_bytes":fs::metadata(out)?.len(),"private_witnesses_read":false,"snarkpack_used":false,"control_check":checked.metrics,"explicit_vector":linear,"dory_arguments":if linear{0}else{ARGUMENTS}}))
}
pub fn control_verify(context:&Path,n:usize,keys:&Path,control:&Path,vector_keys:&Path,path:&Path,linear:bool)->AppResult<serde_json::Value>{
    let t=Instant::now();
    let checked=crate::control_certificate::checked(context,n,keys,control)?;
    let h=checked.handle;
    let local=Instant::now();
    let decode_ms;
    if linear {
        let p=read_linear(path,n)?;
        decode_ms=local.elapsed().as_secs_f64()*1000.;
        let cvk=audit_query::check_handle(&h,keys)?;
        linear_relations(&h,&cvk,&context.join("params/local.vk"),&p)?;
    } else {
        let p=read_upgrade(path,n.max(2).next_power_of_two())?;
        decode_ms=local.elapsed().as_secs_f64()*1000.;
        verify_inner(&h,keys,vector_keys,&context.join("params/local.vk"),&p)?;
    }
    Ok(serde_json::json!({"status":"pass","events":n,"total_verify_ms":t.elapsed().as_secs_f64()*1000.,"upgrade_verify_ms":local.elapsed().as_secs_f64()*1000.,"decode_and_subgroup_ms":decode_ms,"total_certificate_bytes":checked.metrics["certificate_bytes"].as_u64().unwrap()+fs::metadata(path)?.len(),"upgrade_bytes":fs::metadata(path)?.len(),"private_computation_authorized":true,"source_execution_certified":true,"snarkpack_verified":false,"source_table_read":false,"original_local_proofs_read":if linear{n}else{0},"control_verification":checked.metrics}))
}

pub fn control_attacks(archive:&Path,n:usize,keys:&Path,control:&Path,vector_keys:&Path,valid:&Path)->AppResult<serde_json::Value>{
    let checked=crate::control_certificate::checked(archive,n,keys,control)?;
    if checked.metrics["private_computation_authorized"]!=false||checked.metrics["capture_authorized"]!=false{return Err("control promoted authority".into());}
    let h=checked.handle;
    let p=read_upgrade(valid,n.max(2).next_power_of_two())?;
    verify_inner(&h,keys,vector_keys,&archive.join("params/local.vk"),&p)?;
    // Valid Dory commitments/openings for a deliberately invalid native proof.
    let bad=build(archive,&h,keys,vector_keys,1)?;
    let forged_rejected=verify_inner(&h,keys,vector_keys,&archive.join("params/local.vk"),&bad).is_err();
    if !forged_rejected{return Err("invalid local proof promoted by valid Dory arguments".into());}
    let mut changed=p.clone();changed.header.base[0]^=1;
    let context_rejected=verify_inner(&h,keys,vector_keys,&archive.join("params/local.vk"),&changed).is_err();
    if !context_rejected{return Err("different typed control accepted".into());}
    Ok(serde_json::json!({"status":"pass","bare_control_grants_no_authority":true,"valid_dory_for_invalid_native_proof_rejected":forged_rejected,"changed_control_identity_rejected":context_rejected,"capture_bootstrap_from_control_allowed":false}))
}
