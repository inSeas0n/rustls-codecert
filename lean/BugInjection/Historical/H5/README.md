# `H5` — ClientSessionCommon fmt::Debug emits raw session secret bytes violating observational non-interference

- **Category:** `Historical`
- **Advisory / Commit:** `GHSA-c8m5-c952-6cm4` (`dcdb9464d3+6d0ba089d6`)
- **Source Location:** `rustls/src/msgs/persist.rs:312-332`
- **Target Tier-1 Predicate:** `S5_SessionDebugNonInterference`
- **Lean Disproof (`0 sorry`):** `BugInjection.Historical.H5.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Historical.H5.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_H5_SESSION_DEBUG_SECRET_LEAK` (`test_witness_h5_session_debug_secret_leak`)
- **Unified Rust Patch:** [`patches/historical/h5_revert_dcdb9464d3_session_debug_secret.diff`](../../../../patches/historical/h5_revert_dcdb9464d3_session_debug_secret.diff) (`sha256 = b973da946906e13bcc7a601450c5a3ace7de3ec0c1f6b97e180bd1b33d6558c3`)
