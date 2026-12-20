# `H1` — HandshakeDeframer::is_aligned treats complete queued spans as aligned across encryption epoch change

- **Category:** `Historical`
- **Advisory / Commit:** `GHSA-2mjx-qc3c-rqvc` (`f9d4ee92b2`)
- **Source Location:** `rustls/src/msgs/deframer/handshake.rs:95-100`
- **Target Tier-1 Predicate:** `S1_RecordEpochBoundarySound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Historical.H1.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Historical.H1.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_H1_TLS13_RECORD_EPOCH_BOUNDARY` (`test_witness_h1_tls13_record_epoch_boundary`)
- **Unified Rust Patch:** [`patches/historical/h1_revert_f9d4ee92b2_record_epoch_boundary.diff`](../../../../patches/historical/h1_revert_f9d4ee92b2_record_epoch_boundary.diff) (`sha256 = 83120a57228a4f5ece69c567f67f254cfb9d6c8221b6e7a4e6635568cba0b40a`)
