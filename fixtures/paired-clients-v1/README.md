# Two clients on one signed packet root

Run the commands below from the active implementation directory (the directory containing Cargo.toml). Build the envelope-enabled release verifier and replay the decision fixtures:

```sh
cargo build --release --locked --features envelope
python3 scripts/replay_paired_clients.py
python3 scripts/summarize_paired_clients.py
```

Each archive contains one signed record, one source certificate, two policies, independent checkpoint histories, and the corresponding positive and shortened openings. The comparator also consumes the retained public compact wires and approved receiver contexts under `public/cases` and verifier parameters under `public/role-keys/256`. Public decision replay uses no issuing secrets or proving key. It checks all three roots and result views, six complete selections, six withheld members and an additional omission of the controlled retry. Frozen histories reproduce the decisions without running etcd.

## Measurement

Fresh issuance requires the original experiment's locally retained issuer and proving parameters and a POSIX system with Python's wait4. Live board measurements additionally require an etcd 3.6.5 executable and three local loopback members. Supply its absolute path in ETCD. MEAS and FAULT below are previously unused working directories. The commands below write fresh logs to a separate measurement directory.

```sh
OUT=$(mktemp -d)
MEAS="$OUT/paired"
FAULT="$OUT/challenge"
python3 scripts/benchmark_paired_clients.py prepare "$MEAS"
python3 scripts/benchmark_paired_clients.py measure "$MEAS" "$ETCD" "$OUT/paired-clients-nov26.json" --reps 7
python3 scripts/paired_clients_cold.py "$MEAS" "$ETCD" "$OUT/paired-cold-nov26.json"
python3 scripts/paired_clients_challenge.py prepare "$FAULT"
python3 scripts/paired_clients_challenge.py measure "$FAULT" "$ETCD" "$OUT/paired-challenge-nov26.json"
python3 scripts/summarize_paired_clients.py --directory "$OUT"
```

The summary driver by default reads the three recorded observations in `results` and writes `paired-summary-nov26.json`. Use its directory option to summarize fresh measurements. Ready measurements start with locally available evidence and a closed history. The cold timer starts before capture, includes compact publication for all methods, and stops separately at each decision. The monitored cold runs perform a full compact replay before advancing three controlled Raft revisions. No field deadline or network latency is inferred. k=5 and k=10 are divisions of measured shared cost, not additional timed clients.
