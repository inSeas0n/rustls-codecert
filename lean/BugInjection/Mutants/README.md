
# Single-Guard Security Mutants (`M1`–`M3`)

| ID | Upstream Commits | Predicate | Disproof | Patch |
| :---: | :--- | :--- | :--- | :--- |
| `M1` | `ab3ca337cc` + `9363630547` + `74343e7047` | `S7_AeadFragmentedSeqLimitSound` | [`M1/Disproof.lean`](M1/Disproof.lean) | [`m1_drop_ab3ca337cc_aead_frag_precheck.diff`](../../../patches/mutants/m1_drop_ab3ca337cc_aead_frag_precheck.diff) |
| `M2` | `e553a7a70f` + `185a063b5f` + `9fafe6dd0c` | `S8_PostHrrConsistencySound` | [`M2/Disproof.lean`](M2/Disproof.lean) | [`m2_drop_e553a7a70f_post_hrr_lock.diff`](../../../patches/mutants/m2_drop_e553a7a70f_post_hrr_lock.diff) |
| `M3` | `fce9c85c15` + `5ed42b323d` | `S9_ProtectedCcsAndFirstPskSound` | [`M3/Disproof.lean`](M3/Disproof.lean) | [`m3_drop_fce9c85c15_protected_ccs_psk.diff`](../../../patches/mutants/m3_drop_fce9c85c15_protected_ccs_psk.diff) |
