# ProofRelay benchmarks

This repository contains the benchmark code and public verification inputs for *ProofRelay: Source-Bound Proof Conversion for Multi-Agent Workflows*. It includes the v25 Beneš implementation and the subsequent packet-finality, role-index and deployment experiments. The main benchmark has twelve Qwen workflows across four task counts, with 364 model calls and 1,060 original local proofs.

## Build and replay

Use Python 3.11 and a Rust toolchain with Cargo. The benchmark uses four Rayon workers and starts a new verifier process for each sample. Run these commands at the repository root on macOS or Linux.

```sh
python3 build_public.py --tests
python3 reproduce_public.py
python3 scripts/benchmark_public.py --case tasks-8-balanced-rep-0 --repetitions 1
```

The replay verifies the issued certificates, checks both baselines against the same archive and view, and exercises the four-event control. All inputs for these commands are included. Cargo needs its locked dependencies on the first build. After the build, public replay and client timing work offline.

## Rerun the main client benchmark

```sh
python3 scripts/benchmark_public.py --repetitions 15 --output fresh-client-timings.json
```

The driver rotates the order of ProofRelay, Compact+Replay and Aggregate+Replay for each repetition. It checks agreement on the archive root and certified view, writes the raw verifier reports, and prints the median of the three per-workflow medians at each task count. The output path must be new.

The reference run at 190–191 events measured **91.51 ms** for ProofRelay, **265.89 ms** for Compact+Replay and **165.24 ms** for Aggregate+Replay. Fresh timings depend on the machine. The historical per-workflow samples include proof construction and recording. [Raw measurements](results/benchmark-v25.json) · [Scale summary](results/scaling-v25.csv)

## Reproduce other experiments

| Experiment | Entry point | Recorded results |
| --- | --- | --- |
| Delegated execution and archive-only verification | `python3 scripts/replay_deployment_fixture.py` | [Deployment](results/deployment-review-nov25.json) |
| Role coverage and finality | `python3 scripts/replay_packet_fixture.py` | [Role finality](results/role-finality-v1/summary.json) |
| Two clients choosing different roles | [Paired-client guide](fixtures/paired-clients-v1/README.md) | [Paired timings](results/paired-summary-nov26.json) |
| Joint openings, role lists and selective replay | [Role-density guide](fixtures/role-density-v1/README.md) | [Three-way comparison](results/role-density-summary-nov26.json) |
| IETF review requests | [Source records and replay](evidence/ietf-timeline-v1/README.md) | [Timeline](results/ietf-timeline-summary-v1.json) |
| Olas payer reconciliation | [Polygon records and replay](fixtures/olas-polygon-v1/README.md) | [Seven payers](results/olas-polygon-low-fanout.json) |
| Ethereum KZG ceremony handoffs | [Go verifier, tests and timing commands](native-ceremony/README.md) | [Eight intervals](native-ceremony/results/summary.json) |
| Four-event Exact and Full-Batch wrappers | `python3 build_public.py --references`, then `python3 reproduce_public.py --references` | [Wrapper measurements](results/small-reference-v25.json) |

The Go benchmarks use separate modules under `native-ceremony/` and `reference-seal/`. Use Go 1.27 and a C compiler. Live board measurements use three loopback etcd 3.6.5 processes. The public fixtures include the recorded histories for offline replay.

## Collect a fresh workflow population

Use a separate checkout for fresh issuance. The collection and summary scripts write into `runs/` and `results/`. Start a local Ollama server with `qwen3.5:9b` available, install LangGraph 1.0.3 in a Python 3.11 environment, and run the following from that checkout.

```sh
python3 build_public.py
python3 scripts/run_large_population.py
python3 scripts/benchmark_v25.py
python3 scripts/summarize_v25.py
```

Collection generates local issuer material. Conversion generates proving keys for capacities 32, 64, 128 and 256. The recorded capacity-256 proving key alone occupies 1.39 GiB. Fresh collection includes real model calls and can produce different answers. To inspect the paper’s recorded outputs, use [the population](results/large-agents-v25.json) and [the summary](results/summary-v25.json).

The drivers for cold issuance and the historical wrapper comparisons also need the producer-side inputs named in their experiment guides or scripts. In particular, generating the historical wrapper proving runs uses the matching legacy setups. The public verifier inputs, signed records and certificates for replay are under [public](public) and [fixtures](fixtures).
