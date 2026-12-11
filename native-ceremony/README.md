# Auditing the Ethereum ceremony's original signed handoffs

Each row changes four public running products using the contributor's private inputs. The client checks that each contribution key links consecutive products and signs the account identity, and that the Ethereum account signed all four keys. Only the original public encodings are inputs. No setup, prover, model server, private witness or production signing key is needed. This is a native full-coverage policy for a fixed workflow. The general Groth16 source bridge cannot directly consume these BLS12-381 receipts.

## Replay the released records

Use a Go toolchain with cgo and a C compiler. Measurements used Go 1.27.4 on macOS/arm64 and blst 0.3.16. The benchmark sets one Go and blst worker per process. From this directory run

```sh
go build -o /tmp/proofrelay-ceremony .
go test -v ./...
/tmp/proofrelay-ceremony individual 188660fff461d14c07196d5f10deb15a519119ac75b4753916cf1a33085eb7d6 fixtures/t1-n4.bin
/tmp/proofrelay-ceremony fused 188660fff461d14c07196d5f10deb15a519119ac75b4753916cf1a33085eb7d6 fixtures/t1-n4.bin
python3 benchmark.py /tmp/proofrelay-ceremony
```

`individual` checks both pairing equations separately on every track. `replay` combines the two equations per track with independent 128-bit coefficients. `grouped` groups the four BLS equations by identity. `fused` shares a 129-bit coefficient between equations and uses independent 129-bit track coefficients. Each client uses a local CSPRNG. `issue` runs `fused` and then signs the domain-separated accepted digest with a test Ed25519 key. `direct` checks this signature under the client's approved key. The benchmark generates a fresh temporary key and removes it on exit. Domain and policy are fixed by the client. Both independent methods use the same linear-size packet and can use the same kernel.

## Independently establish archive provenance

The [Foundation's final report](https://blog.ethereum.org/2024/01/23/kzg-wrap) gives the full archive's SHA-256. Download the [original 253,714,449-byte transcript](https://media.githubusercontent.com/media/ethereum/kzg-ceremony/main/transcript.json). The verifier needs an independently obtained slice pin. A hash of a whole JSON document does not authenticate an arbitrary claimed subrange on its own. From the local archive reproduce all of the released bytes and the separately documented vehicle case with

```sh
python3 project.py /path/to/transcript.json /tmp/ceremony-slices
diff -qr fixtures /tmp/ceremony-slices
python3 named_case.py /path/to/transcript.json /tmp/vehicle.json
cmp vehicle.json /tmp/vehicle.json
python3 measure_projection.py /path/to/transcript.json
```

The fixed sampling rule takes the earliest disjoint eligible runs of 4, then 16, then 64 contributions in each chronological third. The eight intervals in `fixtures/manifest.json` contain 188 contributions. Each row contains an address (20 bytes), an EIP-712 account signature (65) and four triples of compressed next product (48), key (96) and BLS receipt (48). The 240-byte header includes the policy/version, archive digest, first index, count and four original predecessors. Missing original signatures make the strict policy inapplicable. The [published vehicle contribution](https://blog.ethereum.org/2023/08/02/kzg-special-contributions) illustrates this case outside the timing cohort. `TestDocumentedVehicleContribution` independently checks its four links and four BLS receipts.

## Reading the results

`results/trials.json` retains all one- and two-client observations. `results/summary.json` reports per-window medians over seven repetitions, then medians across windows of equal length. The producer is charged once in both direct-signature arms. Two fresh clients run concurrently. CPU is the sum of child user and system time. Wire counts are per client and exclude preinstalled public keys and slice pins. File fetching and network transfer are outside the timing boundary. `results/projection.json` times full archival hash verification and reprojection from disk separately. `results/controls.json` records seven kinds of rejected changes, including tests with independently recomputed pins. `TestDelegationBoundary` demonstrates that both the original participant signatures and a freshly signed false delegated verdict can pass their signature checks while independent handoff verification rejects the substituted predecessor.
