# ProofRelay v25: an attested original-message commitment bridge

## Intended claim and changed interface

The approved output is Execute(context, original-archive identity A, canonical
receipt-view root V). It certifies a supported bounded source evaluation over
endorsed observations, including private local predicates, exact obligation flow,
closed capture frontiers, terminal drain, and required-role coverage. It does not
certify factual model correctness or arbitrary uninstrumented actions.

v25 deliberately changes the recorder interface. Besides retaining original
packets and hashing them, it computes deterministic group-vector commitments and
a full-message challenge. Honest computation of these views is a trust premise.
It neither checks local Groth16 equations nor interprets source execution. This is
more recorder work than v24; it is not a recorder-free compiler for an old signed
root. A previously retained archive can be newly attested while its agents remain
offline. Existing local proofs and native verification key remain unchanged.

## Protocol

Pin context U, native key, source-bridge verifier key, aggregate SRS identifier,
event capacity b >= 2 (power of two), and source-instruction capacity p.
For actual canonical packets (X_i, pi_i), i<N<=b, repeat packet zero for i>=N.
Compute the old original-archive root A; a separate Poseidon row chain D_X binds
U, native key identifier, N, b, and every actual 26-field statement. Compute the
SnarkPack double group commitment com_AB and single group commitment com_C on
the padded original proof vectors. All encodings are typed and length delimited.

Let T encode the version, N, b, p, native key and aggregate SRS hashes, all U,
the original ordered statements and proofs, and both commitments. Set
r=H_FS(T) in F_q^*. Record B contains the context digest, A, D_X, both commitments,
SHA256(T), r and all version/capacity/key identifiers. The recorder durably writes
B and actual packets before issuing a domain-separated signature on B. T and r
are public and deterministic: proof construction may precede the first signature.
The prototype uses SHA512 reduced modulo q, retrying zero with a counter.

The source-bridge relation has exactly 51 public fields: U[22], D_X, r,
S[26], V. Its witness contains source/control advice and statement cells, but
no local proof coordinates or private local witnesses. It imports the approved
source R1CS without changing its variable allocation; enforces the row digest;
computes S_j=sum_{i<b} r^i X_pad[i,j] from those same cells; and certifies V using
an exact canonical receipt selector. r is a nonzero authenticated public input.
There is no hash-oracle gate, pairing, or group-vector commitment in this circuit.

The relay separately proves the standard MT-IPP relation at public r for the
recorded proof commitments. A transcript adapter changes only the initial batch
challenge interface; every inner-product/KZG round remains transcript bound.
The client checks the record and approved keys/context, verifies the source proof,
compares BOTH aggregate commitments and b to B, verifies MT-IPP and the weighted
Groth16 equation using the certified S, and authorizes (U,A,V) only if all pass.

## Noninteractive composition: target games remain separate

Assume honest capture/record views, unforgeable typed signatures, collision
resistance of the row/context hashes, source SNARK knowledge, native Groth16
same-run new-statement recovery, local value binding, and the published MT-IPP
knowledge/binding premises. Local, source and aggregation setup coins are
independent; source relations may contain the already fixed native key digest.
The simulator samples nontarget setups with known coins in each separate game.
The algebraic restrictions and auxiliary-input requirements of the native and
MT-IPP premises are retained. No universal extraction-composition theorem or
standard-model instantiation is claimed.

1. In the source target game, recover source advice. If its actual row vector
   differs from the recorded vector with equal D_X, derive a fixed-width hash
   collision. Otherwise the source, sums and canonical-view relation holds on
   the original rows. One joint bad-source event is charged once.
2. In the MT-IPP target game, recover a vector opening the two pinned commitments.
   The recorder's original vector is already known to the reduction. An unequal
   recovered opening therefore produces an ordinary commitment-binding break;
   an equal opening certifies the inner products of the original proofs. The
   recovered group vector is NEVER supplied to the native local extractor.
3. A fresh full-message oracle query fixes every original pairing residual. In
   a prime-order target group write residuals as g_T^{d_i} for analysis only.
   If any actual equation is false, sum_{i<b}d_i z^i is a nonzero polynomial of
   degree at most b-1, including deterministic repeated-zero padding. Uniform
   nonzero r hits a root with probability at most (b-1)/(q-1). Count all distinct
   adversarial and recorder queries, not only finally signed messages. Selection,
   retries, aborted requests, and proving before signing are included by the
   Q_FS union bound. The reduction need not compute d_i or expose query-time GT
   annotations. Source extraction is not invoked in this oracle game.
4. In the native target game, use only original recorded packets and the original
   algebraic transcript. Select a hidden independent final index in [0,b), abort
   if outside N, and apply the same-run recovery function. Union over the final
   list gives b*epsilon_wSE, plus the honest/simulated proof transition. Do not
   replace b by adaptive N. Old statements use the honest witness log.
5. Exact source refinement and binding of typed value openings turn this list
   into a source evaluation and the same canonical output view.

Thus a sufficient bound is
  epsilon_src + epsilon_MT + epsilon_groupbind + epsilon_sig + epsilon_hash
  + Q_FS*(b-1)/(q-1) + b*epsilon_wSE + epsilon_ZK + epsilon_valuebind.
Signature/hash terms are joint events including frontiers and all record fields.
MT extraction and commitment binding are separate failure events; no numerical
constant-loss claim is made for the internal published extractor. For reduced
SHA512 output, add the statistical hash-to-field deviation (at most on the order
of Q_FS*q/2^512), or use ideal uniform hash-to-nonzero-field in the theorem. The
concrete hash remains a ROM instantiation; moving its evaluation outside the
finite circuit resolves the former oracle-gate mismatch, not Fiat--Shamir's
standard-model limitations.

## Exact reductions relied upon, and what is not new

SnarkPack (ePrint 2021/529), Definition 4 supplies computational commitment
binding against PPT collision finders; Definition 1 and Theorem 3 supply MT-IPP
knowledge for algebraic adversaries in the ROM, under CMs/CMd binding and KZG
knowledge binding. r is explicitly part of the MT-IPP statement. Its group
commitment assumptions include ASSGP/ASDGP; we do not rename them as ordinary DL.
The proof above first compares its extracted opening with a known original
opening in the same MT-IPP target experiment. This avoids invoking the native
local proof theorem on a foreign extractor's output. It does NOT remove the
published algebraic or structured-setup assumptions.

Aggregation, Groth16, hashing, signatures, and Merkle indexing are established.
The systems result is a changed, executable attestation/compilation boundary:
original-message anchoring makes separately optimized source and group proofs
refer to one issued archive, with public conversion after owners disconnect,
without in-circuit pairings or a concrete oracle gate. It trades more deterministic
recording work and logarithmic proof size for cheaper public conversion. A matched
SnarkPack+source replay baseline is required to show why aggregation alone is
insufficient for the client boundary, and Exact remains the conservative reference.
