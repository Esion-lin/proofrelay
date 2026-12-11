# Checking a workflow by role

The packet checkpoint authenticates an ordered archive. The source proof certifies the exact workflow rows at those positions and their role counts. Clients install the source key, local key, authorized capture key and expected session independently. A 16-role policy can be chosen after issuance. Archived native proofs need no changes.

Use the Rust release binary built with the envelope feature. From the directory containing Cargo.toml, the public fixture can be checked with

    cargo build --release --locked --features envelope --bin proofrelay-converter-v15
    python3 scripts/replay_packet_fixture.py

The fixture contains public inputs only. It exercises the same source proof with two role policies, an invalid original proof, a timely objection, a mandatory opening that was withheld and a silent unmonitored slot that finalizes. A source-only result never authorizes execution.

A checkpoint-specific board history and its registration height must come from an independently finalized source. The local evaluator consumes trusted histories supplied by its caller. The relay must never be allowed to supply an unauthenticated tip, registration, history or role policy. Half-open challenge windows accept objections at heights from registration through the height preceding expiry. Private direct openings may be checked after expiry. Only distinct authenticated and natively valid slots count towards a mandatory role. Each remaining unchecked slot must be accessible with its opening to a timely honest monitor. The registered archive and closed frontiers are assumed nonforking. No protocol here establishes data availability or distributed consensus.

The group transport starts with a little-endian u32 count and sorted u32 active indices. The verifier consumes a depth-first traversal. Each opened leaf carries 26 compressed scalars and 128 proof bytes. The joint opening supplies one field element per maximal unopened subtree. The leaf-scan control supplies one field element per omitted active leaf and reconstructs padding. Both clients reconstruct the same packet root, use the same source-certified counts and process the same history. The statement-scan control independently determines roles by reading the full rows, taking only proof digests for unselected roles. The separate-path control opens every selected packet independently.

To generate fresh measurements from the retained research archives and research issuer fixtures, choose unused output directories.

    python3 scripts/benchmark_packet_finality.py --work /tmp/relay-run --results /tmp/relay-results
    python3 scripts/controls_packet_finality.py --work /tmp/relay-run --results /tmp/relay-results

The retained measurements are in results/role-finality-v1. The native proof bytes and model outputs were collected before this experiment. The format version is independent of the signed v25 bridge. An old immediate-mode attestation cannot be interpreted as a signed packet tree.
