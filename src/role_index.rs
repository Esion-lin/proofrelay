//! Source-authenticated inverted lists. Both views reuse the identical packet leaf.
use super::*;
pub(super) const PROFILE: &str = "ProofRelay/source-role-index/v1";
pub(super) const DIRECTORY: u64 = 0x52444931;
const APPEND: u64 = 0x52415031;

pub(super) fn append_circuit(
    cs: ConstraintSystemRef<Fr>,
    active: &Boolean<Fr>,
    role: &V,
    leaf: &V,
    heads: &mut [V],
) -> SR<()> {
    let mut members = Vec::with_capacity(heads.len());
    let mut prior = V::zero();
    for (j, head) in heads.iter().enumerate() {
        let member = role.is_eq(&V::constant(Fr::from(j as u64)))?.and(active)?;
        prior += V::conditionally_select(&member, head, &V::zero())?;
        members.push(member);
    }
    let next = hash_var(cs, &[V::constant(Fr::from(APPEND)), prior, leaf.clone()])?;
    for (head, member) in heads.iter_mut().zip(members) {
        *head = V::conditionally_select(&member, &next, head)?;
    }
    Ok(())
}
fn append(prior: Fr, item: Fr) -> Fr {
    hash(&[Fr::from(APPEND), prior, item])
}
pub(super) fn heads(tree: &Archive) -> Result<[Fr; 16]> {
    let mut heads = [Fr::zero(); 16];
    for (i, p) in tree.packets.iter().enumerate() {
        let r = role_index(p.inputs()?[3])?;
        heads[r] = append(heads[r], tree.levels[0][i]);
    }
    Ok(heads)
}
pub(super) fn directory(heads: &[Fr; 16]) -> Fr {
    hash(&[&[Fr::from(DIRECTORY)][..], heads].concat())
}

/// Build reusable serving material once. The opaque directory is never signed.
pub(super) fn material(bundle: &Path, n: usize, b: usize, dest: &Path) -> Result<Value> {
    let tree = Archive::read(bundle, n, b)?;
    let heads = heads(&tree)?;
    let mut lists: [Vec<u8>; 16] = Default::default();
    for (i, p) in tree.packets.iter().enumerate() {
        let x = p.inputs()?;
        let list = &mut lists[role_index(x[3])?];
        list.extend((i as u32).to_le_bytes());
        for v in x {
            v.serialize_compressed(&mut *list)?;
        }
        list.extend(hex::decode(&p.proof)?);
    }
    fs::create_dir(dest)?;
    for (j, list) in lists.iter().enumerate() {
        fs::write(dest.join(format!("{j}.bin")), list)?;
    }
    let mut raw = Vec::new();
    for head in heads {
        head.serialize_compressed(&mut raw)?;
    }
    fs::write(dest.join("heads.bin"), raw)?;
    Ok(json!({"directory":encode(&directory(&heads)),"root":encode(&tree.root())}))
}

pub(super) fn decide(
    bundle: &Path,
    keys: &Path,
    rec: &Path,
    cert: &Path,
    policy: &Path,
    history: &Path,
    wire: &Path,
) -> Result<Value> {
    let (m, u, root) = checkpoint_for(bundle, keys, rec, PROFILE)?;
    let digest: Fr = load_bin(cert.join("directory.bin"))?;
    let (view, counts) = check_source_for(&u, root, m.bounds.events, keys, cert, Some(digest))?;
    let n = counts.iter().map(|&v| usize::from(v)).sum::<usize>();
    let policy: WindowPolicy = load(policy)?;
    let local_vk: VerifyingKey<Bn254> = load_bin(bundle.join("params/local.vk"))?;
    let pvk = prepare_verifying_key(&local_vk);
    let mut checked = BTreeMap::new();
    let mut batch = Vec::new();
    let width = 4 + 32 * WIDTH + PROOF_BYTES;
    // An optional packet-tree multiproof can authenticate incomplete local lists.
    let ceiling = 2 + 16 * 32 + n * width + 4 + n * width + 32 * m.bounds.events;
    let data = crate::wire::read_bounded(wire, ceiling)?;
    let mut reader = data.as_slice();
    let bitmap = u16::deserialize_compressed(&mut reader)?;
    let mut heads = [Fr::zero(); 16];
    for (role, &count) in counts.iter().enumerate() {
        if bitmap & (1 << role) == 0 {
            if count != 0 {
                heads[role] = Fr::deserialize_compressed(&mut reader)?;
            }
            continue;
        }
        let mut previous = None;
        for _ in 0..count {
            let slot = u32::deserialize_compressed(&mut reader)? as usize;
            if slot >= n
                || previous.is_some_and(|v| v >= slot)
                || checked.insert(slot, role).is_some()
            {
                return Err("index order/position".into());
            }
            previous = Some(slot);
            let x = (0..WIDTH)
                .map(|_| Fr::deserialize_compressed(&mut reader))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            if role_index(x[3])? != role {
                return Err("index list role".into());
            }
            let raw = reader.get(..PROOF_BYTES).ok_or("missing indexed packet")?;
            reader = &reader[PROOF_BYTES..];
            let proof = Proof::<Bn254>::deserialize_compressed(raw)?;
            if encode(&proof) != hex::encode(raw) {
                return Err("indexed proof encoding".into());
            }
            heads[role] = append(heads[role], leaf(slot, &x, &digest_limbs(raw)));
            batch.push((proof, x));
        }
    }
    if directory(&heads) != digest {
        return Err("role directory mismatch".into());
    }
    if !batch.is_empty() && !crate::client::batch_verify(&local_vk, &batch)? {
        return Err("invalid indexed native batch".into());
    }
    if !reader.is_empty() {
        checked.extend(group_from_bytes(
            reader,
            true,
            n,
            m.bounds.events,
            root,
            &pvk,
            None,
        )?);
    }
    let id = encode(&signed(&u, m.bounds, &key_limbs(bundle)?, root));
    let mut result = replay(
        n,
        m.bounds.events,
        root,
        &pvk,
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

#[cfg(test)]
mod tests {
    use super::*;
    use ark_relations::r1cs::ConstraintSystem;

    #[test]
    fn directory_and_checkpoint_share_active_leaves() {
        let roles = [2u64, 1, 2, 7];
        let statements: Vec<Vec<Fr>> = roles
            .iter()
            .map(|&r| {
                let mut x = vec![Fr::zero(); WIDTH];
                x[3] = Fr::from(r);
                x
            })
            .collect();
        let digests: Vec<[Fr; 2]> = (0..4).map(|i| digest_limbs(&[i; PROOF_BYTES])).collect();
        let leaves: Vec<_> = (0..3)
            .map(|i| leaf(i, &statements[i], &digests[i]))
            .collect();
        let root = packet_levels(leaves.clone(), 4).last().unwrap()[0];
        let mut correct = [Fr::zero(); 16];
        for i in 0..3 {
            let role = roles[i] as usize;
            correct[role] = append(correct[role], leaves[i]);
        }
        let satisfies = |expected_root: Fr, expected_heads: &[Fr; 16]| {
            let cs = ConstraintSystem::<Fr>::new_ref();
            let active: Vec<_> = (0..4)
                .map(|i| Boolean::new_witness(cs.clone(), || Ok(i < 3)).unwrap())
                .collect();
            let rows: Vec<Vec<_>> = statements
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|v| V::new_witness(cs.clone(), || Ok(*v)).unwrap())
                        .collect()
                })
                .collect();
            let public_dir = V::new_input(cs.clone(), || Ok(directory(expected_heads))).unwrap();
            let public_root = V::new_input(cs.clone(), || Ok(expected_root)).unwrap();
            constrain_tree(
                cs.clone(),
                &active,
                &digests,
                |i| rows[i].clone(),
                Some(&public_dir),
            )
            .unwrap()
            .enforce_equal(&public_root)
            .unwrap();
            cs.is_satisfied().unwrap()
        };
        assert!(satisfies(root, &correct));
        let mut swapped = correct;
        swapped[2] = append(append(Fr::zero(), leaves[2]), leaves[0]);
        assert!(!satisfies(root, &swapped));
        let mut reassigned = correct;
        reassigned.swap(1, 2);
        assert!(!satisfies(root, &reassigned));
        let mut padded = correct;
        padded[7] = append(Fr::zero(), leaf(3, &statements[3], &digests[3]));
        assert!(!satisfies(root, &padded));
        assert!(!satisfies(root + Fr::one(), &correct));
    }
}
