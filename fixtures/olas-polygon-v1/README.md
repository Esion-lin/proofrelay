# Olas payer reconciliation on Polygon

The snapshot covers blocks 96,960,000 through 96,999,999 on chain 137. The contract is `0x343f2b005cf6d70ba610cd9f1f1927049414b582`. The closing block hash is `0xc963d5096b942dde0d1c42333da2cefe8a57dab93cb4671b66f4c982e8126d95`.

The Olas marketplace index and a separate dRPC scan of 400 consecutive 100-block ranges returned the same 38 requests and 38 successful deliveries. The files retain transaction hashes, block hashes, log positions, raw ABI data, and the service registrations. The nine prior registration receipts can be checked against the events emitted by the marketplace and the Polygon service registry. The reader trusts its chain source and independently approved snapshot. The archive does not carry a Polygon consensus or receipt-trie proof.

Each statement covers all requests from one registered payer in that window. Its outputs are the fulfilled count and sum of delivery block minus request block over matched identifiers. The cryptographic certificate explicitly opens the sum; the count is the cardinality of the installed payer manifest. The laboratory issuer signed the imported log digests and issued the local proofs. The live agents did not issue those additional proofs, and no public model answers or payment amounts were scored.

For example, service 199 requested work at block 96,991,764. The serving Mech delivered the same request ID at block 96,991,799, a gap of 35 blocks. [Request transaction](https://polygonscan.com/tx/0x9d7774ab732b2cf1261ba12ed419eaf393636632dc91f6efa3f8e7c8aa5ddcb5) · [Delivery transaction](https://polygonscan.com/tx/0x5ae875367df53028b2a67063bf382db893d282cf21606dbe2b5aa1d001a8ff70)

## Check the public evidence

Run these commands from the active implementation directory. The second needs the release binary built with the `envelope` feature. Both work offline.

```sh
python3 scripts/olas_records.py
python3 scripts/olas_public.py
```

The second command verifies seven payer statements with each of four methods, checks the output openings and tests eight changes to declarations or outputs. The four manifest mutations are rejected by the approval check; the modified final output is rejected by each cryptographic verifier. The verifier fixtures contain public inputs, verification parameters, the authorized output opening and received certificates. Measures and per-payer raw trials are in `results/olas-polygon-low-fanout.json`.

## Reproduce the collection and measurements

```sh
python3 scripts/olas_records.py --fetch --snapshot-dir /tmp/proofrelay-olas-refetch
python3 scripts/olas_records.py --snapshot-dir /tmp/proofrelay-olas-refetch
```

Regeneration of timings needs the local research setup for issuing fresh native packets, LangGraph and the built Rust binary. From the active implementation directory, run the following in order with a fresh work directory. Build instructions are in the repository README. Benchmarking uses four Rayon threads. Two verifying processes have separate approved-context files and check the same produced certificate concurrently.

```sh
python3 scripts/benchmark_olas.py issue runs/olas-reproduction
python3 scripts/benchmark_olas.py measure runs/olas-reproduction --reps 3
```

The included summary was calculated from three producer trials per method and per payer. The one- and two-verifier wall totals charge the producer once and then use the elapsed time of the corresponding client group. CPU uses process user plus system time. The separate native-ledger check recomputes the public statistic from a cached snapshot. Its output does not grant authority over a private workflow.

[Olas client documentation](https://stack.olas.network/mech-client/) · [Marketplace contract](https://github.com/valory-xyz/autonolas-marketplace/blob/main/contracts/MechMarketplace.sol) · [Polygon deployment addresses](https://stack.olas.network/open-autonomy/advanced_reference/on_chain_addresses/)
