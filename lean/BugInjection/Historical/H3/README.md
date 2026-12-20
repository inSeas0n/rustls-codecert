# `H3` — start_traffic flushes buffered inner application data before rejecting ECH to untrusted outer server

- **Category:** `Historical`
- **Advisory / Commit:** `GHSA-vp88-798v-h67f` (`4de14a508f`)
- **Source Location:** `rustls/src/client/tls13.rs:1540-1545`
- **Target Tier-1 Predicate:** `S3_EchRejectionIsolationSound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Historical.H3.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Historical.H3.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_H3_ECH_REJECTION_APPDATA_LEAK` (`test_witness_h3_ech_rejection_appdata_leak`)
- **Unified Rust Patch:** [`patches/historical/h3_revert_4de14a508f_ech_rejection_flush.diff`](../../../../patches/historical/h3_revert_4de14a508f_ech_rejection_flush.diff) (`sha256 = 2e3051674114b951e52371c91c8b428a5d82010d04c1247289908e885d0f88a1`)
