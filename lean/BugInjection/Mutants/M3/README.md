# `M3` — Protected TLS 1.3 ChangeCipherSpec rejection and first-PSK 0-RTT early-data guard omitted

- **Category:** `Mutants`
- **Advisory / Commit:** `commit:fce9c85c15+5ed42b323d` (`fce9c85c15+5ed42b323d`)
- **Source Location:** `rustls/src/msgs/message/inbound.rs:77-79,rustls/src/server/tls13.rs:676`
- **Target Tier-1 Predicate:** `S9_ProtectedCcsAndFirstPskSound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Mutants.M3.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Mutants.M3.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_M3_PROTECTED_CCS_AND_NONFIRST_PSK` (`test_witness_m3_protected_ccs_and_nonfirst_psk`)
- **Unified Rust Patch:** [`patches/mutants/m3_drop_fce9c85c15_protected_ccs_psk.diff`](../../../../patches/mutants/m3_drop_fce9c85c15_protected_ccs_psk.diff) (`sha256 = 939d3344520b14770c4ad343dd7bb825ee7131af4c3970bc1a382fb28009ad3a`)
