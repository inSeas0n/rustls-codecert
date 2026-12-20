# `H2` — handle_server_hello caches kx_hint prior to server authentication enabling PQ hybrid downgrade

- **Category:** `Historical`
- **Advisory / Commit:** `GHSA-w44r-93j7-qv28` (`f04804fa13`)
- **Source Location:** `rustls/src/client/tls13.rs:1517-1522`
- **Target Tier-1 Predicate:** `S2_PostAuthKxHintSound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Historical.H2.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Historical.H2.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_H2_UNAUTH_KX_HINT_PQ_DOWNGRADE` (`test_witness_h2_unauth_kx_hint_pq_downgrade`)
- **Unified Rust Patch:** [`patches/historical/h2_revert_f04804fa13_unauth_kx_hint.diff`](../../../../patches/historical/h2_revert_f04804fa13_unauth_kx_hint.diff) (`sha256 = 83b6a1efa973ce93234567fa9710a7dfb845436e0ced15dab7d15f6962d81e58`)
