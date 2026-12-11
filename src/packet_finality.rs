//! Source-bound packet finality. The archive checkpoint authenticates bytes only.
//! A board must supply its own ordered events and height through a trusted interface.
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

#[path = "role_index.rs"]
mod index;
const PROFILE: &str = "ProofRelay/packet-finality/v1";
const LEAF: u64 = 0x50464c31;
const PAD: u64 = 0x50465031;
const NODE: u64 = 0x50464e31;
const CAPTURE: u64 = 0x50464331;
const WIDTH: usize = 26;
const PROOF_BYTES: usize = 128;

fn digest_limbs(raw: &[u8]) -> [Fr; 2] {
    let h = Sha256::digest(raw);
    [
        Fr::from_le_bytes_mod_order(&h[..16]),
        Fr::from_le_bytes_mod_order(&h[16..]),
    ]
}

fn leaf(i: usize, x: &[Fr], d: &[Fr; 2]) -> Fr {
    let mut fields = vec![Fr::from(LEAF), Fr::from(i as u64)];
    fields.extend_from_slice(x);
    fields.extend_from_slice(d);
    hash(&fields)
}
fn parent(level: usize, l: Fr, r: Fr) -> Fr {
    hash(&[Fr::from(NODE), Fr::from(level as u64), l, r])
}

pub(super) fn constrain_tree(
    cs: ConstraintSystemRef<Fr>,
    active: &[Boolean<Fr>],
    digests: &[[Fr; 2]],
    row: impl Fn(usize) -> Vec<V>,
    directory: Option<&V>,
) -> SR<V> {
    let mut nodes = Vec::with_capacity(active.len());
    let mut heads = vec![V::zero(); 16];
    for (i, on) in active.iter().enumerate() {
        let pos = Fr::from(i as u64);
        let mut fields = vec![V::constant(Fr::from(LEAF)), V::constant(pos)];
        let values = row(i);
        let role = values[3].clone();
        fields.extend(values);
        // Equality to the approved tree binds these cells to the captured SHA limbs.
        for limb in digests[i] {
            fields.push(V::new_witness(cs.clone(), || Ok(limb))?);
        }
        let occupied = hash_var(cs.clone(), &fields)?;
        if directory.is_some() {
            index::append_circuit(cs.clone(), on, &role, &occupied, &mut heads)?;
        }
        let empty = V::constant(hash(&[Fr::from(PAD), pos]));
        nodes.push(V::conditionally_select(on, &occupied, &empty)?);
    }
    if let Some(public) = directory {
        let mut values = vec![V::constant(Fr::from(index::DIRECTORY))];
        values.extend(heads);
        hash_var(cs.clone(), &values)?.enforce_equal(public)?;
    }
    for depth in 0..active.len().trailing_zeros() {
        nodes = nodes
            .chunks_exact(2)
            .map(|pair| {
                hash_var(
                    cs.clone(),
                    &[
                        V::constant(Fr::from(NODE)),
                        V::constant(Fr::from(depth)),
                        pair[0].clone(),
                        pair[1].clone(),
                    ],
                )
            })
            .collect::<SR<_>>()?;
    }
    Ok(nodes.remove(0))
}

pub(super) fn pack_counts(counts: &[u16; 16], capacity: usize) -> Fr {
    let radix = Fr::from((capacity + 1) as u64);
    counts
        .iter()
        .rev()
        .fold(Fr::zero(), |acc, &c| acc * radix + Fr::from(c))
}

pub(super) fn constrain_counts(
    active: &[Boolean<Fr>],
    b: usize,
    row: impl Fn(usize) -> Vec<V>,
) -> SR<V> {
    let mut bins = vec![V::zero(); 16];
    let mut total = V::zero();
    for (i, enabled) in active.iter().enumerate() {
        total += V::from(enabled.clone());
        let role = row(i)[3].clone();
        for (r, bin) in bins.iter_mut().enumerate() {
            let member = role.is_eq(&V::constant(Fr::from(r as u64)))?.and(enabled)?;
            *bin += V::from(member);
        }
    }
    bins.iter()
        .cloned()
        .fold(V::zero(), |a, v| a + v)
        .enforce_equal(&total)?;
    let radix = Fr::from((b + 1) as u64);
    Ok(bins.into_iter().rev().fold(V::zero(), |a, v| a * radix + v))
}

fn role_index(role: Fr) -> Result<usize> {
    let i = role.into_bigint().as_ref()[0] as usize;
    if i >= 16 || role != Fr::from(i as u64) {
        return Err("unregistered role index".into());
    }
    Ok(i)
}
struct Archive {
    packets: Vec<Packet>,
    digests: Vec<[Fr; 2]>,
    levels: Vec<Vec<Fr>>,
}
fn packet_levels(mut leaves: Vec<Fr>, b: usize) -> Vec<Vec<Fr>> {
    for i in leaves.len()..b {
        leaves.push(hash(&[Fr::from(PAD), Fr::from(i as u64)]));
    }
    let mut levels = vec![leaves];
    for depth in 0..b.trailing_zeros() as usize {
        let next = levels[depth]
            .chunks_exact(2)
            .map(|a| parent(depth, a[0], a[1]))
            .collect();
        levels.push(next);
    }
    levels
}

impl Archive {
    fn read(bundle: &Path, n: usize, b: usize) -> Result<Self> {
        if n == 0 || n > b || b > 4096 || !b.is_power_of_two() {
            return Err("packet dimensions".into());
        }
        Self::from_snapshot(packets(bundle, n)?, b)
    }
    fn from_snapshot(packets: Vec<Packet>, b: usize) -> Result<Self> {
        let n = packets.len();
        if n == 0 || n > b || b > 4096 || !b.is_power_of_two() {
            return Err("packet snapshot dimensions".into());
        }
        let mut digests = vec![[Fr::zero(); 2]; b];
        let mut leaves = Vec::with_capacity(b);
        for (i, p) in packets.iter().enumerate() {
            let bytes = hex::decode(&p.proof)?;
            if bytes.len() != PROOF_BYTES {
                return Err("capture requires a fixed-width proof slot".into());
            }
            digests[i] = digest_limbs(&bytes);
            leaves.push(leaf(i, &p.inputs()?, &digests[i]));
        }
        let levels = packet_levels(leaves, b);
        Ok(Self {
            packets,
            digests,
            levels,
        })
    }
    fn root(&self) -> Fr {
        self.levels.last().unwrap()[0]
    }
    fn opening(&self, i: usize) -> Result<Vec<u8>> {
        let p = self.packets.get(i).ok_or("padding cannot be opened")?;
        let mut bytes = (i as u32).to_le_bytes().to_vec();
        for x in p.inputs()? {
            x.serialize_compressed(&mut bytes)?;
        }
        bytes.extend(hex::decode(&p.proof)?);
        for (j, level) in self.levels[..self.levels.len() - 1].iter().enumerate() {
            level[(i >> j) ^ 1].serialize_compressed(&mut bytes)?;
        }
        Ok(bytes)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Parameters {
    profile: String,
    bounds: batch::Bounds,
    local_vk: String,
    source_vk: String,
    source_shape: String,
    pk_digest: String,
}
fn parameters(keys: &Path, bundle: &Path) -> Result<Parameters> {
    parameters_for(keys, bundle, PROFILE)
}
fn parameters_for(keys: &Path, bundle: &Path, profile: &str) -> Result<Parameters> {
    let m: Parameters = load(keys.join("manifest.json"))?;
    m.bounds.validate()?;
    if m.profile != profile
        || !m.bounds.events.is_power_of_two()
        || digest(bundle.join("params/local.vk"))? != m.local_vk
        || digest(keys.join("source.vk"))? != m.source_vk
    {
        return Err("unapproved packet profile/key".into());
    }
    Ok(m)
}
fn source(
    bundle: &Path,
    n: usize,
    bounds: batch::Bounds,
    indexed: bool,
) -> Result<(Circuit, String)> {
    let (mut c, id) = circuit(bundle, n, bounds, Fr::one())?;
    let tree = Archive::read(bundle, n, bounds.events)?;
    for p in &tree.packets {
        c.role_counts[role_index(p.inputs()?[3])?] += 1;
    }
    if indexed {
        c.role_directory = Some(index::directory(&index::heads(&tree)?));
    }
    c.d = tree.root();
    c.packet_leaves = Some(tree.digests);
    c.s.clear();
    Ok((c, id))
}
fn inputs(u: &[Fr], root: Fr, view: Fr, counts: Fr) -> Vec<Fr> {
    [u, &[root, view, counts]].concat()
}
fn setup(bundle: &Path, n: usize, b: usize, p: usize, keys: &Path, indexed: bool) -> Result<Value> {
    let bounds = batch::Bounds {
        events: b,
        program: p,
    };
    bounds.validate()?;
    if !b.is_power_of_two() || n == 0 || n > b {
        return Err("packet profile dimensions".into());
    }
    let (c, source_shape) = source(bundle, n, bounds, indexed)?;
    let cs = ark_relations::r1cs::ConstraintSystem::new_ref();
    c.clone().generate_constraints(cs.clone())?;
    if !cs.is_satisfied()? || cs.num_instance_variables() != 26 + usize::from(indexed) {
        return Err("packet relation".into());
    }
    let constraints = cs.num_constraints();
    drop(cs);
    let pk = Groth16::<Bn254>::generate_random_parameters_with_reduction(c, &mut OsRng)?;
    fs::create_dir(keys)?;
    save_bin(keys.join("source.vk"), &pk.vk)?;
    let mut w = std::io::BufWriter::new(fs::File::create(keys.join("source.pk"))?);
    pk.serialize_uncompressed(&mut w)?;
    w.flush()?;
    let m = Parameters {
        profile: if indexed { index::PROFILE } else { PROFILE }.into(),
        bounds,
        local_vk: digest(bundle.join("params/local.vk"))?,
        source_vk: digest(keys.join("source.vk"))?,
        source_shape,
        pk_digest: digest(keys.join("source.pk"))?,
    };
    save(keys.join("manifest.json"), &m)?;
    Ok(json!({"constraints":constraints,"public_inputs":25 + usize::from(indexed)}))
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Checkpoint {
    root: String,
    signature: Signature,
}

fn signed(u: &[Fr], bounds: batch::Bounds, local_key: &[Fr], root: Fr) -> Fr {
    let mut msg = vec![
        Fr::from(CAPTURE),
        hash(u),
        Fr::from(bounds.events as u64),
        Fr::from(bounds.program as u64),
        root,
    ];
    msg.extend_from_slice(local_key);
    hash(&msg)
}
fn capture(bundle: &Path, n: usize, keys: &Path, issuer: &Path, out: &Path) -> Result<Value> {
    let m = parameters(keys, bundle)?;
    let u = crate::archive_anchor::public(bundle, m.bounds)?;
    if u[0] != Fr::from(n as u64) {
        return Err("checkpoint count".into());
    }
    let tree = Archive::read(bundle, n, m.bounds.events)?;
    let sk = load_bin(issuer.join("issuer-only/authority.secret"))?;
    let policy: Policy = load(bundle.join("policy.json"))?;
    if encode(&(ark_ed_on_bn254::EdwardsProjective::generator() * sk).into_affine())
        != policy.authority
    {
        return Err("capture key".into());
    }
    let root = tree.root();
    let record = Checkpoint {
        root: encode(&root),
        signature: sign(sk, signed(&u, m.bounds, &key_limbs(bundle)?, root)),
    };
    let file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(out)?;
    serde_json::to_writer(file, &record)?;
    Ok(json!({"root":record.root,"record_bytes":fs::metadata(out)?.len()}))
}
fn approved_checkpoint(
    bundle: &Path,
    keys: &Path,
    record: &Path,
) -> Result<(Parameters, Vec<Fr>, Fr)> {
    checkpoint_for(bundle, keys, record, PROFILE)
}
fn checkpoint_for(
    bundle: &Path,
    keys: &Path,
    record: &Path,
    profile: &str,
) -> Result<(Parameters, Vec<Fr>, Fr)> {
    let m = parameters_for(keys, bundle, profile)?;
    let u = crate::archive_anchor::public(bundle, m.bounds)?;
    let n = u[0].into_bigint().as_ref()[0] as usize;
    if n == 0 || n > m.bounds.events || u[0] != Fr::from(n as u64) {
        return Err("approved count".into());
    }
    let rec: Checkpoint = load(record)?;
    let root: Fr = decode(&rec.root)?;
    let policy: Policy = load(bundle.join("policy.json"))?;
    if !crate::journal::signature_valid(
        decode(&policy.authority)?,
        signed(&u, m.bounds, &key_limbs(bundle)?, root),
        &rec.signature,
    )? {
        return Err("checkpoint signature".into());
    }
    Ok((m, u, root))
}
/// Authenticate the exact immutable snapshot used to derive the aggregate's public inputs.
pub(super) fn check_snapshot(
    bundle: &Path, keys: &Path, record: &Path, packets: Vec<Packet>,
    expected_u: &[Fr], bounds: batch::Bounds,
) -> Result<()> {
    let (m, u, root) = approved_checkpoint(bundle, keys, record)?;
    if m.bounds.events != bounds.events || m.bounds.program != bounds.program || u != expected_u
        || u[0] != Fr::from(packets.len() as u64)
        || Archive::from_snapshot(packets, bounds.events)?.root() != root {
        return Err("independent packet checkpoint does not open this execution".into());
    }
    Ok(())
}
// Full replay and selective clients authenticate exactly the same captured packet tree.
fn compact_context(
    bundle: &Path,
    keys: &Path,
    record: &Path,
) -> Result<(Parameters, Vec<Fr>, Fr, usize)> {
    let (parameters, u, root) = approved_checkpoint(bundle, keys, record)?;
    let n = u[0].into_bigint().as_ref()[0] as usize;
    if load::<Value>(bundle.join("expected.json"))?
        != load::<Value>(bundle.join(format!("expected-{n}.json")))?
    {
        return Err("compact replay and checkpoint contexts differ".into());
    }
    Ok((parameters, u, root, n))
}
fn compact_replay(bundle: &Path, keys: &Path, record: &Path, wire: &Path) -> Result<Value> {
    let (parameters, _, root, n) = compact_context(bundle, keys, record)?;
    let received = std::cell::RefCell::new(Vec::new());
    crate::client::replay_with_capture(bundle, n, true, Some(wire), None, Some(&received))?;
    let archive = Archive::from_snapshot(received.into_inner(), parameters.bounds.events)?;
    if archive.root() != root {
        return Err("compact replay packet root".into());
    }
    let rows = crate::archive_view::rows_packets(&archive.packets, parameters.bounds.events)?;
    let view = crate::archive_view::tree(&rows)
        .last()
        .ok_or("empty view")?[0];
    Ok(
        json!({"state":"final-eager","execution_authorized":true,"events":n,
        "root":encode(&root),"view":encode(&view)}),
    )
}

// Trust-matched comparator: replay every compact statement, authenticate a digest
// for every unopened proof and verify original proofs only for the required roles.
fn compact_policy(
    bundle: &Path,
    keys: &Path,
    rec: &Path,
    policy: &Path,
    history: &Path,
    statements: &Path,
    evidence: &Path,
) -> Result<Value> {
    let (parameters, u, root, n) = compact_context(bundle, keys, rec)?;
    let b = parameters.bounds.events;
    let policy: WindowPolicy = load(policy)?;
    let roles: BTreeSet<_> = policy.eager_roles.iter().copied().collect();
    let raw = crate::wire::read_bounded(evidence, n * PROOF_BYTES)?;
    let received = std::cell::RefCell::new(Vec::new());
    let defer_native = |_: &[(Proof<Bn254>, Vec<Fr>)]| -> Result<()> { Ok(()) };
    crate::client::replay_with_capture(
        bundle,
        n,
        true,
        Some(statements),
        Some(&defer_native),
        Some(&received),
    )?;
    let packets = received.into_inner();
    let mut stream = raw.as_slice();
    let mut checked = BTreeMap::new();
    let mut counts = [0u16; 16];
    let mut leaves = Vec::with_capacity(b);
    let mut batch = Vec::new();
    for (i, p) in packets.iter().enumerate() {
        let x = p.inputs()?;
        let role = role_index(x[3])?;
        counts[role] += 1;
        let selected = roles.contains(&role);
        let size = if selected { PROOF_BYTES } else { 32 };
        let buf = stream.get(..size).ok_or("missing policy evidence")?;
        stream = &stream[size..];
        let d = if selected {
            digest_limbs(buf)
        } else {
            [
                Fr::from_le_bytes_mod_order(&buf[..16]),
                Fr::from_le_bytes_mod_order(&buf[16..]),
            ]
        };
        leaves.push(leaf(i, &x, &d));
        if selected {
            batch.push((Proof::<Bn254>::deserialize_compressed(buf)?, x));
            checked.insert(i, role);
        }
    }
    if !stream.is_empty() || packet_levels(leaves, b).last().ok_or("empty tree")?[0] != root {
        return Err("policy evidence/root".into());
    }
    let vk = load_bin(bundle.join("params/local.vk"))?;
    if !batch.is_empty() && !crate::client::batch_verify(&vk, &batch)? {
        return Err("invalid selected proof".into());
    }
    let view = crate::archive_view::tree(&crate::archive_view::rows_packets(&packets, b)?)
        .last()
        .ok_or("empty view")?[0];
    let id = encode(&signed(&u, parameters.bounds, &key_limbs(bundle)?, root));
    let mut result = replay(
        n,
        b,
        root,
        &prepare_verifying_key(&vk),
        &counts,
        &id,
        policy,
        load(history)?,
        checked,
    )?;
    result["view"] = json!(encode(&view));
    result["root"] = json!(encode(&root));
    Ok(result)
}

fn prove(bundle: &Path, n: usize, keys: &Path, out: &Path, indexed: bool) -> Result<Value> {
    let m = parameters_for(keys, bundle, if indexed { index::PROFILE } else { PROFILE })?;
    let (c, id) = source(bundle, n, m.bounds, indexed)?;
    if id != m.source_shape {
        return Err("source shape mismatch".into());
    }
    let bytes = fs::read(keys.join("source.pk"))?;
    if hex::encode(Sha256::digest(&bytes)) != m.pk_digest {
        return Err("proving key digest".into());
    }
    let pk = ProvingKey::<Bn254>::deserialize_uncompressed_unchecked(bytes.as_slice())?;
    let v = c.view;
    let counts = c.role_counts;
    let mut y = inputs(&c.u, c.d, v, pack_counts(&counts, c.b));
    let directory = c.role_directory;
    y.extend(directory);
    let pi = Groth16::<Bn254>::create_random_proof_with_reduction(c, &pk, &mut OsRng)?;
    if !Groth16::<Bn254>::verify_proof(&prepare_verifying_key(&pk.vk), &pi, &y)? {
        return Err("source self-check".into());
    }
    fs::create_dir(out)?;
    if let Some(d) = directory {
        save_bin(out.join("directory.bin"), &d)?;
    }
    save_bin(out.join("source.bin"), &pi)?;
    save_bin(out.join("view.bin"), &v)?;
    fs::write(
        out.join("counts.bin"),
        counts
            .iter()
            .flat_map(|c| c.to_le_bytes())
            .collect::<Vec<_>>(),
    )?;
    Ok(
        json!({"source_proof_bytes":fs::metadata(out.join("source.bin"))?.len(),"view_root":encode(&v)}),
    )
}
fn check_source(u: &[Fr], root: Fr, b: usize, keys: &Path, cert: &Path) -> Result<(Fr, [u16; 16])> {
    check_source_for(u, root, b, keys, cert, None)
}
fn check_source_for(
    u: &[Fr],
    root: Fr,
    b: usize,
    keys: &Path,
    cert: &Path,
    directory: Option<Fr>,
) -> Result<(Fr, [u16; 16])> {
    let vk = load_bin(keys.join("source.vk"))?;
    let pi = load_bin(cert.join("source.bin"))?;
    let v = load_bin(cert.join("view.bin"))?;
    let bytes = crate::wire::read_bounded(cert.join("counts.bin"), 32)?;
    if bytes.len() != 32 {
        return Err("counts length".into());
    }
    let counts: [u16; 16] =
        std::array::from_fn(|i| u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]));
    let n: usize = counts.iter().map(|c| usize::from(*c)).sum();
    if n > b || u[0] != Fr::from(n as u64) {
        return Err("counts outside approved range".into());
    }
    let mut y = inputs(u, root, v, pack_counts(&counts, b));
    y.extend(directory);
    if !Groth16::<Bn254>::verify_proof(&prepare_verifying_key(&vk), &pi, &y)? {
        return Err("source proof does not open checkpoint".into());
    }
    Ok((v, counts))
}
fn authenticate_slot(
    raw: &[u8],
    n: usize,
    b: usize,
    root: Fr,
    vk: &ark_groth16::PreparedVerifyingKey<Bn254>,
) -> Result<(usize, usize, bool)> {
    let depth = b.trailing_zeros() as usize;
    if raw.len() != 4 + 32 * WIDTH + PROOF_BYTES + 32 * depth {
        return Err("opening length".into());
    }
    let i = u32::from_le_bytes(raw[..4].try_into()?) as usize;
    if i >= n {
        return Err("inactive index".into());
    }
    let mut buf = &raw[4..];
    let xs = (0..WIDTH)
        .map(|_| Fr::deserialize_compressed(&mut buf))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let (proof_bytes, mut path) = buf.split_at(PROOF_BYTES);
    let mut h = leaf(i, &xs, &digest_limbs(proof_bytes));
    for j in 0..depth {
        let sibling = Fr::deserialize_compressed(&mut path)?;
        h = if (i >> j) & 1 == 0 {
            parent(j, h, sibling)
        } else {
            parent(j, sibling, h)
        };
    }
    if h != root {
        return Err("opening from another archive/position".into());
    }
    // An authenticated malformed native encoding refutes the slot. A malformed
    // membership proof above never constitutes evidence against an archive.
    let valid = match Proof::<Bn254>::deserialize_compressed(proof_bytes) {
        Ok(p) if encode(&p) == hex::encode(proof_bytes) => {
            Groth16::<Bn254>::verify_proof(vk, &p, &xs)?
        }
        _ => false,
    };
    Ok((i, role_index(xs[3])?, valid))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BoardEvent {
    height: u64,
    opening: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LocalHistory {
    checkpoint_id: String,
    registered_at: u64,
    tip: u64,
    events: Vec<BoardEvent>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WindowPolicy {
    start: u64,
    window: u64,
    eager_roles: Vec<usize>,
}

fn replay(
    n: usize,
    b: usize,
    root: Fr,
    vk: &ark_groth16::PreparedVerifyingKey<Bn254>,
    counts: &[u16; 16],
    checkpoint_id: &str,
    policy: WindowPolicy,
    history: LocalHistory,
    mut checked: BTreeMap<usize, usize>,
) -> Result<Value> {
    let deadline = policy
        .start
        .checked_add(policy.window)
        .ok_or("deadline overflow")?;
    let required: BTreeSet<_> = policy.eager_roles.iter().copied().collect();
    if history.checkpoint_id != checkpoint_id
        || history.registered_at != policy.start
        || policy.window == 0
        || history.tip < policy.start
        || required.len() != policy.eager_roles.len()
        || required.iter().any(|&i| i >= 16)
    {
        return Err("board policy".into());
    }
    let needed: usize = required.iter().map(|&r| usize::from(counts[r])).sum();
    let mut refuted = false;
    let mut ignored = 0;
    let mut previous = policy.start;
    for event in history.events {
        if event.height < previous || event.height > history.tip {
            return Err("unordered local history".into());
        }
        previous = event.height;
        if event.height >= deadline {
            continue;
        }
        let result = hex::decode(&event.opening)
            .ok()
            .and_then(|wire| authenticate_slot(&wire, n, b, root, vk).ok());
        match result {
            Some((_, _, false)) => refuted = true,
            Some((i, r, true)) => {
                checked.insert(i, r);
            }
            None => ignored += 1,
        }
    }
    let covered = checked.values().filter(|r| required.contains(*r)).count();
    let state = if refuted {
        "refuted"
    } else if checked.len() == n {
        "final-eager"
    } else if history.tip >= deadline && needed == covered {
        "final-monitored"
    } else {
        "pending"
    };
    Ok(
        json!({"state":state,"checked_distinct":checked.len(),"ignored_invalid_openings":ignored,
        "required_slots":needed,"covered_required":covered,"deadline":deadline,"execution_authorized":state.starts_with("final-")}),
    )
}

// Linear matched control: unselected packets carry only a SHA-256 digest.
// Roles and row order come from the checked statements, never from an index supplied by the relay.
fn scan_roles(path: &Path) -> Result<BTreeSet<usize>> {
    let p: WindowPolicy = load(path)?;
    let roles: BTreeSet<_> = p.eager_roles.iter().copied().collect();
    if roles.len() != p.eager_roles.len() || roles.iter().any(|&r| r >= 16) {
        return Err("invalid role selection".into());
    }
    Ok(roles)
}
fn scan_export(bundle: &Path, n: usize, policy: &Path, out: &Path) -> Result<Value> {
    let roles = scan_roles(policy)?;
    let mut wire = vec![];
    for packet in packets(bundle, n)? {
        let xs = packet.inputs()?;
        for x in &xs {
            x.serialize_compressed(&mut wire)?;
        }
        let p = hex::decode(&packet.proof)?;
        if p.len() != PROOF_BYTES {
            return Err("proof slot width".into());
        }
        if roles.contains(&role_index(xs[3])?) {
            wire.extend_from_slice(&p);
        } else {
            wire.extend(Sha256::digest(&p));
        }
    }
    fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(out)?
        .write_all(&wire)?;
    Ok(json!({"wire_bytes":wire.len()}))
}
fn scan_selected(
    file: &Path,
    roles: &[usize],
    n: usize,
    b: usize,
    root: Fr,
    vk: &ark_groth16::PreparedVerifyingKey<Bn254>,
) -> Result<BTreeMap<usize, usize>> {
    let data = crate::wire::read_bounded(file, n * (32 * WIDTH + PROOF_BYTES))?;
    let mut reader = data.as_slice();
    let mut leaves = Vec::with_capacity(b);
    let mut positives = BTreeMap::new();
    for i in 0..n {
        let x = (0..WIDTH)
            .map(|_| Fr::deserialize_compressed(&mut reader))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let digest = if roles.contains(&role_index(x[3])?) {
            let raw = reader.get(..PROOF_BYTES).ok_or("missing selected proof")?;
            reader = &reader[PROOF_BYTES..];
            let proof = Proof::<Bn254>::deserialize_compressed(raw)?;
            if encode(&proof) != hex::encode(raw)
                || !Groth16::<Bn254>::verify_proof(vk, &proof, &x)?
            {
                return Err("invalid selected slot".into());
            }
            positives.insert(i, role_index(x[3])?);
            digest_limbs(raw)
        } else {
            let raw = reader.get(..32).ok_or("missing proof digest")?;
            reader = &reader[32..];
            [
                Fr::from_le_bytes_mod_order(&raw[..16]),
                Fr::from_le_bytes_mod_order(&raw[16..]),
            ]
        };
        leaves.push(leaf(i, &x, &digest));
    }
    for i in n..b {
        leaves.push(hash(&[Fr::from(PAD), Fr::from(i as u64)]));
    }
    for d in 0..b.trailing_zeros() as usize {
        leaves = leaves
            .chunks_exact(2)
            .map(|pair| parent(d, pair[0], pair[1]))
            .collect();
    }
    if !reader.is_empty() || leaves[0] != root {
        return Err("incomplete scan".into());
    }
    Ok(positives)
}
// Both transports start with a sorted index set. They differ only in how they
// authenticate the complement: one digest per omitted active slot, or one
// digest per maximal unopened subtree (the standard Merkle multiproof).
fn encode_group(archive: &Archive, indices: &[usize], multi: bool) -> Result<Vec<u8>> {
    let mut out = (indices.len() as u32).to_le_bytes().to_vec();
    for i in indices {
        out.extend((*i as u32).to_le_bytes());
    }
    fn emit(
        a: &Archive,
        indices: &[usize],
        multi: bool,
        level: usize,
        first: usize,
        out: &mut Vec<u8>,
    ) -> Result<()> {
        if indices.is_empty() && multi {
            a.levels[level][first >> level].serialize_compressed(out)?;
        } else if level == 0 {
            if !indices.is_empty() {
                let p = &a.packets[first];
                for x in p.inputs()? {
                    x.serialize_compressed(&mut *out)?;
                }
                out.extend(hex::decode(&p.proof)?);
            } else if first < a.packets.len() {
                a.levels[0][first].serialize_compressed(out)?;
            }
        } else {
            let mid = first + (1 << (level - 1));
            let k = indices.partition_point(|&i| i < mid);
            emit(a, &indices[..k], multi, level - 1, first, out)?;
            emit(a, &indices[k..], multi, level - 1, mid, out)?;
        }
        Ok(())
    }
    emit(
        archive,
        indices,
        multi,
        archive.levels.len() - 1,
        0,
        &mut out,
    )?;
    Ok(out)
}
struct GroupReader<'a> {
    wire: &'a [u8],
    multi: bool,
    n: usize,
    vk: &'a ark_groth16::PreparedVerifyingKey<Bn254>,
    checked: BTreeMap<usize, usize>,
    batch: Option<Vec<(Proof<Bn254>, Vec<Fr>)>>,
}
impl GroupReader<'_> {
    fn node(&mut self, indices: &[usize], level: usize, first: usize) -> Result<Fr> {
        if indices.is_empty() && self.multi {
            return Ok(Fr::deserialize_compressed(&mut self.wire)?);
        }
        if level > 0 {
            let mid = first + (1 << (level - 1));
            let k = indices.partition_point(|&i| i < mid);
            let l = self.node(&indices[..k], level - 1, first)?;
            let r = self.node(&indices[k..], level - 1, mid)?;
            return Ok(parent(level - 1, l, r));
        }
        if indices.is_empty() {
            return if first < self.n {
                Ok(Fr::deserialize_compressed(&mut self.wire)?)
            } else {
                Ok(hash(&[Fr::from(PAD), Fr::from(first as u64)]))
            };
        }
        let x = (0..WIDTH)
            .map(|_| Fr::deserialize_compressed(&mut self.wire))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let raw = self
            .wire
            .get(..PROOF_BYTES)
            .ok_or("missing selected proof")?;
        self.wire = &self.wire[PROOF_BYTES..];
        let p = Proof::<Bn254>::deserialize_compressed(raw)?;
        if encode(&p) != hex::encode(raw) {
            return Err("group proof encoding".into());
        }
        let item = leaf(first, &x, &digest_limbs(raw));
        self.checked.insert(first, role_index(x[3])?);
        if let Some(batch) = &mut self.batch {
            batch.push((p, x));
        } else if !Groth16::<Bn254>::verify_proof(self.vk, &p, &x)? {
            return Err("invalid group opening".into());
        }
        Ok(item)
    }
}
fn group_selected(
    file: &Path,
    multi: bool,
    n: usize,
    b: usize,
    root: Fr,
    vk: &ark_groth16::PreparedVerifyingKey<Bn254>,
) -> Result<BTreeMap<usize, usize>> {
    let data = crate::wire::read_bounded(file, 4 + n * (4 + 32 * WIDTH + PROOF_BYTES) + 32 * b)?;
    group_from_bytes(&data, multi, n, b, root, vk, None)
}
fn group_from_bytes(
    data: &[u8],
    multi: bool,
    n: usize,
    b: usize,
    root: Fr,
    vk: &ark_groth16::PreparedVerifyingKey<Bn254>,
    batch_vk: Option<&VerifyingKey<Bn254>>,
) -> Result<BTreeMap<usize, usize>> {
    let count = u32::from_le_bytes(data.get(..4).ok_or("count header")?.try_into()?) as usize;
    if count > n {
        return Err("opening count".into());
    }
    let header = data.get(4..4 + 4 * count).ok_or("index header")?;
    let indices = header
        .chunks_exact(4)
        .map(|v| u32::from_le_bytes(v.try_into().unwrap()) as usize)
        .collect::<Vec<_>>();
    if indices.last().is_some_and(|&i| i >= n) || indices.windows(2).any(|v| v[0] >= v[1]) {
        return Err("invalid index set".into());
    }
    let mut reader = GroupReader {
        wire: &data[4 + 4 * count..],
        multi,
        n,
        vk,
        checked: BTreeMap::new(),
        batch: batch_vk.map(|_| Vec::new()),
    };
    if reader.node(&indices, b.trailing_zeros() as usize, 0)? != root || !reader.wire.is_empty() {
        return Err("group opening/root".into());
    }
    if let (Some(vk), Some(proofs)) = (batch_vk, reader.batch) {
        if !proofs.is_empty() && !crate::client::batch_verify(vk, &proofs)? {
            return Err("invalid group native batch".into());
        }
    }
    Ok(reader.checked)
}
fn decide(
    bundle: &Path,
    keys: &Path,
    rec: &Path,
    cert: &Path,
    policy: &Path,
    history: &Path,
    direct: Option<(&str, &Path)>,
) -> Result<Value> {
    let (m, u, root) = approved_checkpoint(bundle, keys, rec)?;
    let (view, counts) = check_source(&u, root, m.bounds.events, keys, cert)?;
    let local_vk = load_bin(bundle.join("params/local.vk"))?;
    let vk = prepare_verifying_key(&local_vk);
    let n = u[0].into_bigint().as_ref()[0] as usize;
    let policy: WindowPolicy = load(policy)?;
    let mut checked = BTreeMap::new();
    if let Some((method, file)) = direct {
        if method == "multi-batch" {
            let bytes = crate::wire::read_bounded(
                file,
                4 + n * (4 + 32 * WIDTH + PROOF_BYTES) + 32 * m.bounds.events,
            )?;
            checked =
                group_from_bytes(&bytes, true, n, m.bounds.events, root, &vk, Some(&local_vk))?;
        } else if method == "multi" || method == "leaf-scan" {
            checked = group_selected(file, method == "multi", n, m.bounds.events, root, &vk)?;
        } else if method == "scan" {
            checked = scan_selected(file, &policy.eager_roles, n, m.bounds.events, root, &vk)?;
        } else if method == "select" {
            let width =
                4 + 32 * WIDTH + PROOF_BYTES + 32 * m.bounds.events.trailing_zeros() as usize;
            let data = crate::wire::read_bounded(file, n * width)?;
            if data.len() % width != 0 {
                return Err("truncated direct openings".into());
            }
            for raw in data.chunks_exact(width) {
                let (i, r, valid) = authenticate_slot(raw, n, m.bounds.events, root, &vk)?;
                if !valid {
                    return Err("invalid direct opening".into());
                }
                checked.insert(i, r);
            }
        } else {
            return Err("unknown policy check".into());
        }
    }
    let id = encode(&signed(&u, m.bounds, &key_limbs(bundle)?, root));
    let mut result = replay(
        n,
        m.bounds.events,
        root,
        &vk,
        &counts,
        &id,
        policy,
        load(history)?,
        checked,
    )?;
    result["view"] = json!(encode(&view));
    result["root"] = json!(encode(&root));
    Ok(result)
}
// Native-only authority grants a batch-validity claim for the pinned packet root.
fn native_message(bundle: &Path, u: &[Fr], bounds: batch::Bounds, root: Fr) -> Result<Fr> {
    Ok(hash(&[
        Fr::from(0x4e41543031u64),
        signed(u, bounds, &key_limbs(bundle)?, root),
    ]))
}
fn attest_native(
    bundle: &Path,
    keys: &Path,
    rec: &Path,
    issuer: &Path,
    out: &Path,
) -> Result<Value> {
    let (m, u, root) = approved_checkpoint(bundle, keys, rec)?;
    let n = u[0].into_bigint().as_ref()[0] as usize;
    let archive = Archive::read(bundle, n, m.bounds.events)?;
    if archive.root() != root {
        return Err("native batch archive mismatch".into());
    }
    let mut items = Vec::with_capacity(n);
    for p in &archive.packets {
        let proof: Proof<Bn254> = decode(&p.proof)?;
        if encode(&proof) != p.proof.to_ascii_lowercase() {
            return Err("noncanonical proof".into());
        }
        items.push((proof, p.inputs()?));
    }
    let vk = load_bin(bundle.join("params/local.vk"))?;
    if !crate::client::batch_verify(&vk, &items)? {
        return Err("native batch rejected".into());
    }
    let sk = load_bin(issuer.join("issuer-only/authority.secret"))?;
    let policy: Policy = load(bundle.join("policy.json"))?;
    if encode(&(ark_ed_on_bn254::EdwardsProjective::generator() * sk).into_affine())
        != policy.authority
    {
        return Err("native authority".into());
    }
    let sig = sign(sk, native_message(bundle, &u, m.bounds, root)?);
    let file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(out)?;
    serde_json::to_writer(file, &sig)?;
    Ok(
        json!({"native_validity_attested":true,"source_authorized":false,"events":n,
              "native_receipt_bytes":fs::metadata(out)?.len()}),
    )
}
fn verify_native(
    bundle: &Path,
    keys: &Path,
    rec: &Path,
    cert: &Path,
    native: &Path,
) -> Result<Value> {
    let (m, u, root) = approved_checkpoint(bundle, keys, rec)?;
    let policy: Policy = load(bundle.join("policy.json"))?;
    let sig = load(native)?;
    if !crate::journal::signature_valid(
        decode(&policy.authority)?,
        native_message(bundle, &u, m.bounds, root)?,
        &sig,
    )? {
        return Err("native validity signature".into());
    }
    let (v, _) = check_source(&u, root, m.bounds.events, keys, cert)?;
    Ok(
        json!({"execution_authorized":true,"profile":"attested-native","root":encode(&root),"view":encode(&v)}),
    )
}
pub fn command(args: &[String]) -> Result<Value> {
    let t = Instant::now();
    let mut report = match args {
        [op, b, n, cap, out] if op == "index-material" =>
            index::material(b.as_ref(), n.parse()?, cap.parse()?, out.as_ref())?,
        [op, b, k, rec, cert, pol, h, wire] if op == "index-decision" =>
            index::decide(b.as_ref(), k.as_ref(), rec.as_ref(), cert.as_ref(),
                          pol.as_ref(), h.as_ref(), wire.as_ref())?,
        [op, b, k, rec, cert, pol, h, wire] if op == "multi-batch" =>
            decide(b.as_ref(), k.as_ref(), rec.as_ref(), cert.as_ref(), pol.as_ref(),
                   h.as_ref(), Some(("multi-batch", wire.as_ref())))?,
        [op, b, k, rec, policy, history, statements, evidence] if op == "compact-policy" =>
            compact_policy(b.as_ref(), k.as_ref(), rec.as_ref(), policy.as_ref(), history.as_ref(), statements.as_ref(), evidence.as_ref())?,
        [op, b, k, rec, wire] if op == "compact-replay" =>
            compact_replay(b.as_ref(), k.as_ref(), rec.as_ref(), wire.as_ref())?,
        [op, b, k, rec, issuer, out] if op == "attest-native" => attest_native(
            b.as_ref(),
            k.as_ref(),
            rec.as_ref(),
            issuer.as_ref(),
            out.as_ref(),
        )?,
        [op, b, k, rec, cert, sig] if op == "verify-native" => verify_native(
            b.as_ref(),
            k.as_ref(),
            rec.as_ref(),
            cert.as_ref(),
            sig.as_ref(),
        )?,
        [op, b, n, cap, p, k] if op == "setup" || op == "index-setup" => {
            setup(b.as_ref(), n.parse()?, cap.parse()?, p.parse()?, k.as_ref(), op == "index-setup")?
        }
        [op, b, n, k, issuer, out] if op == "capture" => capture(
            b.as_ref(),
            n.parse()?,
            k.as_ref(),
            issuer.as_ref(),
            out.as_ref(),
        )?,
        [op, b, n, k, out] if op == "prove" || op == "index-prove" => {
            prove(b.as_ref(), n.parse()?, k.as_ref(), out.as_ref(), op == "index-prove")?
        }
        [op, b, k, rec, cert] if op == "check" => {
            let (m, u, r) = approved_checkpoint(b.as_ref(), k.as_ref(), rec.as_ref())?;
            let (v, counts) = check_source(&u, r, m.bounds.events, k.as_ref(), cert.as_ref())?;
            json!({"state":"source-only","checkpoint_id":encode(&signed(&u,m.bounds,&key_limbs(b.as_ref())?,r)),"role_counts":counts,"view":encode(&v),"execution_authorized":false})
        }
        [op, b, n, cap, policy, out] if op == "multi-export" || op == "leaf-scan-export" => {
            let tree = Archive::read(b.as_ref(), n.parse()?, cap.parse()?)?;
            let roles = scan_roles(policy.as_ref())?;
            let mut indices = vec![];
            for (i, p) in tree.packets.iter().enumerate() {
                if roles.contains(&role_index(p.inputs()?[3])?) {
                    indices.push(i);
                }
            }
            let bytes = encode_group(&tree, &indices, op == "multi-export")?;
            fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(out)?
                .write_all(&bytes)?;
            json!({"wire_bytes":bytes.len(),"selected":indices.len()})
        }
        [op, b, n, policy, out] if op == "scan-export" => {
            scan_export(b.as_ref(), n.parse()?, policy.as_ref(), out.as_ref())?
        }
        [op, b, n, cap, out] if op == "open-all" => {
            let tree = Archive::read(b.as_ref(), n.parse()?, cap.parse()?)?;
            fs::create_dir(out)?;
            for i in 0..tree.packets.len() {
                fs::write(Path::new(out).join(format!("{i}.bin")), tree.opening(i)?)?;
            }
            json!({"opened":tree.packets.len()})
        }
        [op, b, n, cap, i, out] if op == "open" => {
            let tree = Archive::read(b.as_ref(), n.parse()?, cap.parse()?)?;
            let wire = tree.opening(i.parse()?)?;
            let mut f = fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(out)?;
            f.write_all(&wire)?;
            json!({"opening_bytes":wire.len()})
        }
        [op, b, k, rec, opening] if op == "judge" => {
            let (m, u, r) = approved_checkpoint(b.as_ref(), k.as_ref(), rec.as_ref())?;
            let vk = prepare_verifying_key(&load_bin(Path::new(b).join("params/local.vk"))?);
            let (i, role, valid) = authenticate_slot(
                &crate::wire::read_bounded(opening, 4096)?,
                u[0].into_bigint().as_ref()[0] as usize,
                m.bounds.events,
                r,
                &vk,
            )?;
            json!({"index":i,"role":role,"native_valid":valid})
        }
        [op, b, k, rec, cert, policy, history] if op == "board" => decide(
            b.as_ref(),
            k.as_ref(),
            rec.as_ref(),
            cert.as_ref(),
            policy.as_ref(),
            history.as_ref(),
            None,
        )?,
        [op, b, k, rec, cert, policy, history, wire]
            if matches!(op.as_str(), "select" | "scan" | "multi" | "leaf-scan") =>
        {
            decide(
                b.as_ref(),
                k.as_ref(),
                rec.as_ref(),
                cert.as_ref(),
                policy.as_ref(),
                history.as_ref(),
                Some((op, wire.as_ref())),
            )?
        }
        [op, b, k, rec, cert] if op == "full-check" => {
            let (m, u, r) = approved_checkpoint(b.as_ref(), k.as_ref(), rec.as_ref())?;
            let (v, counts) = check_source(&u, r, m.bounds.events, k.as_ref(), cert.as_ref())?;
            let n = u[0].into_bigint().as_ref()[0] as usize;
            let tree = Archive::read(b.as_ref(), n, m.bounds.events)?;
            if tree.root() != r {
                return Err("archive did not open checkpoint".into());
            }
            let vk = prepare_verifying_key(&load_bin(Path::new(b).join("params/local.vk"))?);
            for (i, p) in tree.packets.iter().enumerate() {
                let proof: Proof<Bn254> = decode(&p.proof)?;
                if encode(&proof) != p.proof.to_ascii_lowercase()
                    || !Groth16::<Bn254>::verify_proof(&vk, &proof, &p.inputs()?)?
                {
                    return Err(format!("invalid native slot {i}").into());
                }
            }
            json!({"state":"final-eager","role_counts":counts,"checked_distinct":n,"view":encode(&v),"root":encode(&r)})
        }
        _ => return Err("packet-finality command or argument count".into()),
    };
    report["elapsed_ms"] = json!(t.elapsed().as_secs_f64() * 1000.);
    Ok(report)
}
