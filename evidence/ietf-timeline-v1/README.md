# IETF audit timeline

The working-group last call closed on August 18, 2026. By August 24 at 15:49:10 UTC, a public shepherd record listed eleven directorates whose early reviews had been received. Revision 09 became available on October 6 at 12:53:35 UTC. Two distinct people subsequently commissioned operations and security reviews. Both assignment records explicitly name reviewed revision 09. A routing review also examined revision 09, although its request preceded publication. The historical mandate was expert review. All cryptographic audit requests and decisions here are experimental.

- [Dated shepherd record](https://datatracker.ietf.org/api/v1/doc/docevent/1221301/)
- [Revision 09 publication](https://datatracker.ietf.org/api/v1/doc/docevent/1231432/)
- [Operations ticket](https://datatracker.ietf.org/doc/draft-ietf-opsawg-rfc5706bis/reviewrequest/25093/)
- [Security ticket](https://datatracker.ietf.org/doc/draft-ietf-opsawg-rfc5706bis/reviewrequest/25112/)
- [Earlier routing ticket](https://datatracker.ietf.org/doc/draft-ietf-opsawg-rfc5706bis/reviewrequest/25071/)

The inventory file identifies the eleven versioned prior reviews named by the shepherd. Each fingerprint is SHA-256 of the fixed report's rendered text, with links reduced to visible text and CRLF normalized to LF. The archive file separately reconstructs every review lifecycle event ID at the draft-publication cutoff. Repeated notices with distinct IDs are distinct events. Role numbers are derived from teams already in the archive. The requests file holds later tickets, completed assignments and the timing control. Neither experimental issuer takes this file as input.

## Reproduce

Run from the implementation root. Issuance used Python 3.11 with LangGraph 1.0.10, the release converter identified in the measurements, four Rayon threads and etcd 3.6.5. The first two commands are optional online checks against IETF sources. Offline replay checks manifest nonces, the full monitor, all twelve selective decisions and rejection of twelve damaged deliveries. The verifier fixtures contain public inputs and verification keys.

~~~sh
python3 scripts/ietf_timeline.py --check-online
python3 scripts/ietf_review_inventory.py --check-online
python3 scripts/replay_ietf_timeline.py
python3 scripts/summarize_ietf_timeline.py
~~~

For fresh trials, use a new work directory per dataset. The converter and local research issuer used by the other benchmarks must be available for issuance. The lifecycle run reuses the two capacity-256 proving keys. Inventory preparation generates capacity-32 keys. Each bench starts three local board members and reads the ticket roles after issuance.

~~~sh
python3 scripts/benchmark_ietf_timeline.py issue --dataset inventory --work /tmp/relay-inventory-new
python3 scripts/benchmark_ietf_timeline.py prepare --dataset inventory --work /tmp/relay-inventory-new
python3 scripts/benchmark_ietf_timeline.py bench --dataset inventory --work /tmp/relay-inventory-new --etcd /path/to/etcd --output /tmp/inventory-ready.json
~~~

Repeat with the lifecycle dataset and a separate work directory and output. To time fresh continuous cold production, use both new work directories.

~~~sh
python3 scripts/cold_ietf_timeline.py --inventory-work /tmp/relay-inventory-new --lifecycle-work /tmp/relay-lifecycle-new --etcd /path/to/etcd --output /tmp/cold.json
~~~

Each ready sample includes a fresh process, live board history, evidence assembly and local verification. The cold clock is continuous from available signed packets to monitor finality. The projection from draft publication adds separately measured local import and context installation. Source acquisition, WAN delivery, board startup and a production challenge deadline are outside that projection. Historical reviewers did not deploy the laboratory keys or execute these checks.
