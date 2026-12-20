# `M2` — ExpectClientHello drops post-HRR TLS 1.2 lockout and cipher-suite consistency lock (RFC 9846 s4.2.4)

- **Category:** `Mutants`
- **Advisory / Commit:** `commit:e553a7a70f+185a063b5f+9fafe6dd0c` (`e553a7a70f+185a063b5f+9fafe6dd0c`)
- **Source Location:** `rustls/src/server/hs.rs:355-358,476-487`
- **Target Tier-1 Predicate:** `S8_PostHrrConsistencySound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Mutants.M2.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Mutants.M2.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_M2_POST_HRR_TLS12_CIPHER_DOWNGRADE` (`test_witness_m2_post_hrr_tls12_cipher_downgrade`)
- **Unified Rust Patch:** [`patches/mutants/m2_drop_e553a7a70f_post_hrr_lock.diff`](../../../../patches/mutants/m2_drop_e553a7a70f_post_hrr_lock.diff) (`sha256 = 098f4dab2435af366a8e97e8baa0de7eb7022133622d0445082db4e839b5606d`)
