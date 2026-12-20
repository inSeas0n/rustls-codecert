# `M1` — send_appdata_encrypt checks only first fragment sequence number instead of full batch limit

- **Category:** `Mutants`
- **Advisory / Commit:** `commit:ab3ca337cc+9363630547+74343e7047` (`ab3ca337cc+9363630547+74343e7047`)
- **Source Location:** `rustls/src/common_state.rs:384-394`
- **Target Tier-1 Predicate:** `S7_AeadFragmentedSeqLimitSound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Mutants.M1.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Mutants.M1.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_M1_AEAD_FRAGMENT_SEQ_EXHAUSTION` (`test_witness_m1_aead_fragment_seq_exhaustion`)
- **Unified Rust Patch:** [`patches/mutants/m1_drop_ab3ca337cc_aead_frag_precheck.diff`](../../../../patches/mutants/m1_drop_ab3ca337cc_aead_frag_precheck.diff) (`sha256 = adb24c9b88478c302be6c28d7f40e4d077cb3774bd325b34f4150d39c7cef755`)
