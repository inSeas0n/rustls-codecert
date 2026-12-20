
# Historical `rustls/rustls` Advisories (`H1`–`H6`)

| ID | Advisory / Commit | Predicate | Disproof | Patch |
| :---: | :--- | :--- | :--- | :--- |
| `H1` | `GHSA-2mjx-qc3c-rqvc` (`f9d4ee92b2`) | `S1_RecordEpochBoundarySound` | [`H1/Disproof.lean`](H1/Disproof.lean) | [`h1_revert_f9d4ee92b2_record_epoch_boundary.diff`](../../../patches/historical/h1_revert_f9d4ee92b2_record_epoch_boundary.diff) |
| `H2` | `GHSA-w44r-93j7-qv28` (`f04804fa13`) | `S2_PostAuthKxHintSound` | [`H2/Disproof.lean`](H2/Disproof.lean) | [`h2_revert_f04804fa13_unauth_kx_hint.diff`](../../../patches/historical/h2_revert_f04804fa13_unauth_kx_hint.diff) |
| `H3` | `GHSA-vp88-798v-h67f` (`4de14a508f`) | `S3_EchRejectionIsolationSound` | [`H3/Disproof.lean`](H3/Disproof.lean) | [`h3_revert_4de14a508f_ech_rejection_flush.diff`](../../../patches/historical/h3_revert_4de14a508f_ech_rejection_flush.diff) |
| `H4` | `GHSA-h2v8-394m-p7vv` (`1aa987af37`) | `S4_PreAuthBrotliBoundsSound` | [`H4/Disproof.lean`](H4/Disproof.lean) | [`h4_revert_1aa987af37_brotli_window_cap.diff`](../../../patches/historical/h4_revert_1aa987af37_brotli_window_cap.diff) |
| `H5` | `GHSA-c8m5-c952-6cm4` (`dcdb9464d3` + `6d0ba089d6`) | `S5_SessionDebugNonInterference` | [`H5/Disproof.lean`](H5/Disproof.lean) | [`h5_revert_dcdb9464d3_session_debug_secret.diff`](../../../patches/historical/h5_revert_dcdb9464d3_session_debug_secret.diff) |
| `H6` | `CVE-2024-32650` (`6e938bcfe8`) | `S6_CompleteIoProgressSound` | [`H6/Disproof.lean`](H6/Disproof.lean) | [`h6_revert_6e938bcfe8_complete_io_loop.diff`](../../../patches/historical/h6_revert_6e938bcfe8_complete_io_loop.diff) |
