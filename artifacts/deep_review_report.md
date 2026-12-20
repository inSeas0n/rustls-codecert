# Deep Review Report: `RustlsCodeCert` v1.0.0 (`rustls/rustls` `v/0.23.49`)

**VERDICT: PASS**

All four audit dimensions pass with **0 P0**, **0 P1**, and **2 minor non-blocking P2 observations** (plus the expected pre-commit `SHA256SUMS.txt` staging prerequisite). Every claim was independently verified against live repository files, SHA-256 digests, upstream `third_party/rustls/rustls/src/` source lines, AST docstring counts, and `cargo tree --offline` with zero file modifications.

---

## 1. Formal Soundness, RFC 9846 Fidelity & Anti-Vacuity (`lean/`) — PASS

- **Toolchain & Zero-Mathlib Purity:**
  - `lean/lean-toolchain:1` pins `leanprover/lean4:v4.37.0` (and no forbidden repo-root `lean-toolchain` exists).
  - `lean/lakefile.toml:4-7` enforces `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]` across `defaultTargets = ["RustlsCodeCert", "Challenge", "VerifyAxioms", "EmitGoldenVectors"]`.
  - `lean/lake-manifest.json:3` has `"packages": []` (`0` Mathlib).
- **Zero Forbidden Primitives:** Comment-stripped scan across all `47` positive `.lean` modules (`46` project-owned + `1` vendored, excluding `lean/neg/`) found **0** occurrences of `sorry`, `admit`, `native_decide`, `bv_decide`, `grind`, `Lean.ofReduceBool`, `axiom`, `unsafe`, `implemented_by`, or `Lean.trustCompiler`.
- **Vendored `ConstellationCoreSingle.lean` Integrity & Genuine Instantiation:**
  - `lean/Vendor/ConstellationCoreSingle.lean` SHA-256 verified verbatim as `b17074225f7f1801c95fa673a6e5383490ef1e4df7ee68d5443efc2cff6737d0` (`1,984` total lines / `1,638` non-comment LOC; `0` edits; matches `artifacts/constellation_core_pin.json:9-16`).
  - Verified direct instantiations across project proofs:
    - `ConstellationCore.Protocol.TransSys`: `lean/Spec/RecordBoundaryModel.lean:84` (`tls13DeframerSys`), `lean/Spec/HandshakePQModel.lean:75` (`clientKxSys`).
    - `InvPreserved` & `inv_holds_all_reachable`: `lean/Proofs/RecordBoundaryProofs.lean:54,87`, `lean/Proofs/HandshakePQProofs.lean:24,63`.
    - `EpochMono` & `epoch_no_rollback` (which invokes `epoch_mono_reachable` at `lean/Vendor/ConstellationCoreSingle.lean:886`): `lean/Proofs/RecordBoundaryProofs.lean:91,103`.
    - `CryptoPrim.{POW64, addNoOverflowU64, addNoOverflowU64_sound}`: `lean/Spec/RecordLimitHRRModel.lean:45`, `lean/Proofs/RecordLimitHRRProofs.lean:72-73,89`.
    - `CertComb.{checkAll, checkAll_sound, checkAll_complete}`: `lean/Spec/RecordLimitHRRModel.lean:58`, `lean/Proofs/RecordLimitHRRProofs.lean:115,126`.
- **Tier-1 `S1`–`S9` & Tier-2 Model Fidelity vs. Live `third_party/rustls/rustls/src/` (`v/0.23.49`):**
  - `S1` / `lean/Spec/RecordBoundaryModel.lean:32-91` matches `msgs/deframer/handshake.rs:95-100`, `common_state.rs:328-337`, and `quic.rs:397-417`. Crucially, `DeframerStep.deliverKeyChanging` (`lean/Spec/RecordBoundaryModel.lean:68-74`) does **not** vacuously reset `pendingSpans`/`trailingBytes`; `tls13_deframer_inv_preserved` (`lean/Proofs/RecordBoundaryProofs.lean:73-77`) genuinely unpacks `hAligned` via `checkKeyChangeAligned_sound` to prove `s.pendingSpans = 0 ∧ s.trailingBytes = 0`.
  - `S2` & `S3` / `lean/Spec/HandshakePQModel.lean:25-87` match `client/tls13.rs:255-272` (`KeyShares::initial`), `client/tls13.rs:1517-1521` (`set_kx_hint` strictly inside `ExpectFinished::handle`), and `client/tls13.rs:1540-1545` (`EchStatus::Rejected` returning `Err` strictly before `start_traffic`).
  - `S4` & `S6` / `lean/Spec/PreAuthBoundsModel.lean:14-73` match `compress.rs:141-154,194,216-238`, `msgs/handshake.rs:1726` (`CERTIFICATE_MAX_SIZE_LIMIT = 0x1_0000`), and `conn.rs:634-736` (`(true, true, true, _) => Err(UnexpectedEof)` at `conn.rs:733`).
  - `S5` / `lean/Spec/SecretRedactionModel.lean:15-83` matches `msgs/persist.rs:75-81,150-181,242-250,312-332,343-385`, `client/handy.rs:201-207`, and `quic.rs:248-253,334-339`.
  - `S7` / `lean/Spec/RecordLimitHRRModel.lean:19-58` matches `record_layer.rs:199-205,254-270` and `common_state.rs:384-394`.
  - `S8` / `lean/Spec/SecuritySpec.lean:59-62` & `lean/Spec/RecordLimitHRRModel.lean:70-79` match RFC 9846 §4.2.2 + §4.2.4 and live `server/hs.rs:355-358` (`!self.previous_hello.is_some()`), `server/hs.rs:476-487` (`before_retry != suite.suite()`), `server/hs.rs:771-778` (`cx.data.sni != sni`), `server/tls13.rs:197-204` (`self.previous_hello.is_some() && early_data_requested`), and `server/test.rs:256` (`second_client_hello_can_withdraw_psk_offer` permitting PSK withdrawal).
  - `S9` / `lean/Spec/SecuritySpec.lean:66-71` & `lean/Spec/RecordLimitHRRModel.lean:84-91` match `msgs/message/inbound.rs:77-79`, `conn.rs:1185-1199`, and `server/tls13.rs:675-683` (`psk_index == 0`).
- **Axiom Audits, Palomar Challenge & Negative Controls:**
  - `lean/VerifyAxioms.lean:12-222`: All **53** theorems pinned with `#guard_msgs #print axioms`: **40/40** public theorems in `lean/Proofs/*.lean` strictly `<= {propext}` (`32` zero-axiom `[]`, `8` `[propext]`, **`0` `Classical.choice`**, **`0` `Quot.sound`**), plus **13** `BugInjection.*` disproofs including independent second-clause disproofs `BugInjection.Mutants.M2.disproof_suite_switch` (`lean/BugInjection/Mutants/M2/Disproof.lean:15-18`, `lean/VerifyAxioms.lean:204-206`) and `BugInjection.Mutants.M3.disproof_nonfirst_psk` (`lean/BugInjection/Mutants/M3/Disproof.lean:17-22`, `lean/VerifyAxioms.lean:212-214`). Only `H5.disproof` and `all_historical_disproofs` use `[propext, Classical.choice]`.
  - `lean/Challenge.lean:20-338`: Exactly **40** curated `example`s + **40** `#guard_msgs #print axioms` pins (`29` zero-choice core proofs + `11` `BugInjection/` disproofs: `32` `[]`, `6` `[propext]`, `2` `[propext, Classical.choice]`), matching `comparator.json["theorem_names"]` in exact order.
  - `lean/neg/neg_01..10_*.lean`: **10/10** non-trivial negative controls covering `S1`–`S9` plus `-DwarningAsError=true -Dwarn.sorry=true` (`neg_10_forbidden_sorry_axiom_guard_false.lean`).

---

## 2. Rust-to-Lean Live Differential Parity & `BugInjection/` Coverage (`harness/`, `patches/`) — PASS

- **Zero-`unsafe` & Pure-Rust Active Dependency Graph:**
  - All 4 project `.rs` files (`harness/src/lib.rs:1`, `harness/tests/golden_vectors_parity.rs:1`, `harness/tests/bug_injection_witnesses.rs:1`, `harness/tests/live_rustls_audit.rs:1`) begin with `#![forbid(unsafe_code)]` with 0 other occurrences of `unsafe`.
  - `harness/Cargo.toml:8` pins `rustls` with `default-features = false, features = ["std", "brotli", "zlib", "custom-provider", "tls12"]`. Live `cargo tree --manifest-path harness/Cargo.toml --offline` confirms a 100% pure-Rust active dependency graph (`brotli`, `brotli-decompressor`, `once_cell`, `rustls-pki-types`, `rustls-webpki`, `subtle`, `zeroize`, `zlib-rs`, dev-dep `serde_json`) with **0** `aws-lc-sys`, **0** `ring`, **0** `cc`, and **0** NASM active dependencies (inactive optional lock entries in `harness/Cargo.lock` are never compiled or linked).
- **Live `64/64` Golden-Vector Differential Parity (`harness/tests/golden_vectors_parity.rs`):**
  - All 9 suites (`8 + 6 + 6 + 10 + 6 + 4 + 10 + 7 + 7 = 64/64` rows matching `artifacts/golden_vectors.json`, asserted via `checked == total_expected` at lines `1006-1009`) drive live `rustls v/0.23.49` state machines, decompressors, and wire parsers:
    1. `record_boundary_vectors` (`136-237`): Live `ClientConnection` / `ServerConnection` deframer alignment checks (coalesced spans & trailing partial bytes).
    2. `quic_space_vectors` (`242-274`): Live `quic::ServerConnection::read_hs_in_space`.
    3. `kx_ech_vectors` (`279-417`): Live `kx_hint` caching gated by `ConfigurableCertVerifier.accept` AND live ECH rejection vs. accepted plaintext record decryption counting `flushed_appdata_bytes`.
    4. `brotli_zlib_vectors` (`422-498`): Live `BROTLI_DECOMPRESSOR` and `ZLIB_DECOMPRESSOR` called on **every** acceptance and rejection row (RFC 7932 `lgwin = 25, 26, 30` and illegal `9`, `out_len = 65537` vs. `65536` cap, invalid zlib CMF `0x88` `CINFO = 8` with valid recomputed FCHECK, `total_out` mismatch `63` vs. `64`).
    5. `complete_io_vectors` (`503-553`): Live threaded `ServerConnection::complete_io` on `ChunkedSliceIo` verifying prompt `UnexpectedEof` within 600 ms.
    6. `debug_noninterference_vectors` (`558-605`): Live two-secret handshakes (`x25519_secret_pair_providers()` + `FixedBlobTicketer`) verifying byte-identical `Debug` output on `Tls13ClientSessionValue` and `quic::ServerConnection`.
    7. `aead_seq_vectors` (`610-658`): Live TLS 1.2 fragmented writes (`max_fragment_size = Some(64)`, `frag_chunk = 59`) across `limit3_provider`, `limit2_provider`, and `limit10_provider` for all 8 small-limit rows, plus `u64::checked_add` verification for the 2 `SEQ_SOFT_LIMIT - 2` upper-boundary rows (explicitly documented at lines `652-653`).
    8. `post_hrr_vectors` (`663-874`): Live `FullWithHelloRetryRequest` server flow including live RFC 9846 §4.2.2 PSK withdrawal (`strip_psk_extension` after asserting `ch1_had_psk` and `had_psk` at lines `761-768,823-825`), TLS 1.2 downgrade, cipher-suite switch, SNI mismatch, `early_data` in CH2, and non-HRR TLS 1.2.
    9. `ccs_early_data_vectors` (`879-1004`): Live plaintext vs. encrypted CCS (both `InboundOpaqueMessage::into_tls13_unpadded_message` and live established TLS 1.3 `ServerConnection`), and live stateful TLS 1.3 0-RTT early data via `const_hmac_provider` + `DisabledTicketer` + `ServerSessionMemoryCache` + `splice_dummy_psk_at_index_zero` (`psk_index = 1`) + ALPN mismatch.
- **`9/9` `BugInjection/` Witnesses, Patches & TempDir Receipt:**
  - `artifacts/rc_cve_reintro_receipt.json` & `artifacts/cve_reintro_report.json`: **`9/9 PASS_BUG_CAUGHT`**, `verdict = "PASS_ALL_BUGS_CAUGHT"`, `live_repo_unchanged = true`. Verified `third_party/rustls` is pristine (`HEAD = b2228364e2f5165f81be82d9d1e8f871a22cf190`, empty `git status --porcelain`).
  - `H5` (`patches/historical/h5_revert_dcdb9464d3_session_debug_secret.diff:14`): `.field("secret", &**secret)` genuinely leaks raw hex secret bytes (`9d92d2947c46d6163323536486d6163323536486d616332353631323334` confirmed in `artifacts/rc_cve_reintro_receipt.json:89`), and `test_witness_h5_session_debug_secret_leak` (`harness/tests/bug_injection_witnesses.rs:235-285`) checks both secret redaction and two-secret observational non-interference.
  - `M2` (`patches/mutants/m2_drop_e553a7a70f_post_hrr_lock.diff` 2 hunks; `harness/tests/bug_injection_witnesses.rs:417-565`): Covers both TLS 1.2 downgrade (Part A) and post-HRR cipher-suite switch (`CipherSuiteDifferedOnRetry`, Part B).
  - `M3` (`patches/mutants/m3_drop_fce9c85c15_protected_ccs_psk.diff` 2 hunks; `harness/tests/bug_injection_witnesses.rs:571-686`): Covers both protected CCS (Part A) and stateful `psk_index = 1` 0-RTT early data (`HandshakeKind::Resumed` + `server.early_data().is_none()`, Part B).
- **Live Sibling-Surface Parity Audit (`harness/tests/live_rustls_audit.rs` & `docs/REPORT.md` §4):**
  - Audit #1 (`115-195`) verifies TLS 1.2 `EncryptError::EncryptExhausted` AND record-level TLS 1.3 `WriteTraffic::encrypt` automatic `KeyUpdate` (`HandshakeType::KeyUpdate = 0x18`, `ContentType::Handshake`, `seq == 1`) followed by post-`KeyUpdate` `ApplicationData` with reset `seq == 0`.
  - Audit #2 (`202-233`) verifies `ZLIB_DECOMPRESSOR` exact roundtrip, trailing bytes, over/under-sized buffers, and invalid CMF `CINFO = 8`.
  - Audit #3 (`240-300`) verifies `quic::{Client,Server}Connection` `Debug`, `read_hs_in_space` cross-space `KeyEpochWithPendingFragment`, and `Tls13ClientSessionValue` `Debug` secret redaction with `quic_params`.
  - `docs/REPORT.md:83-87` conclusions verified directly against `third_party/rustls/rustls/src/conn/unbuffered.rs:445-461`, `common_state.rs:244-322`, and `quic.rs:422-425`: **0 unpatched exploitable defects**, and both defense-in-depth observations accurately match the deployed code.

---

## 3. Anti-Goodhart Dual TCB, Cross-Document Parity & Palomar Comparator — PASS

- **Exact Dual TCB Arithmetic (Independently Recomputed via Read-Only `trust_audit.scan_trust_boundary`):**
  - Fresh in-memory run matches `artifacts/trust_boundary_report.json` (`exact match = True`) and `artifacts/human_review_packet.md` (`exact match = True`, **`2,690` bytes** `<= 8,192 B`):
    - **Stratum 1 (Tier-1 Security Specs):** `34` LOC (`34 / 5,505 = 0.6176% <= 5.00%`; `34 / 7,143 = 0.4760%`).
    - **Stratum 2 (Tier-2 Models):** `256` LOC (`61 + 56 + 51 + 48 + 40 = 256`; `4.6503%`; combined Tier-1 + Tier-2 = `290` LOC = `5.2679%` project-owned / `4.0599%` full-repo).
    - **Stratum 3 (Disjoint Project Proofs):** `1,275` LOC (`23.1608%`).
    - **Stratum 4 (Safe Host):** `3,940` LOC (`2,894` Rust = `1,197 + 892 + 569 + 236` + `1,046` Python = `806 + 240`; `71.5713%`).
    - **Project-Owned 4-Strata Total:** `34 + 256 + 1,275 + 3,940 = 5,505` LOC (`52` files).
    - **Stratum 5 (Vendored `ConstellationCoreSingle.lean`):** `1,638` LOC (`22.9315%`, `1` file) -> **Full 5-Strata Total:** `7,143` LOC (`53` files).
  - **Reconciliation with `artifacts/rc_trust_boundary_receipt.json`:** `total_loc = 7,089`, `machine_verified_loc = 3,203`, `safe_host_loc = 3,886`, `boundary_loc = 0`, `sorry_count = 0`, `files_scanned = 53`:
    - Lean LOC: `34 + 256 + 1,275 + 1,638 = 3,203` (`0`-line delta).
    - Host LOC delta: `3,940 - 3,886 = 54` (`= 7,143 - 7,089`). Independently verified via Python `ast` module: `36` non-empty docstring lines in `scripts/trust_audit.py` + `18` in `tests/test_rustls_codecert.py` = **exact `54`-line docstring delta**.
- **Cross-Document Parity (`64/64` Vectors & Dual TCB Figures):** Verified exact consistency across `README.md`, `llms.txt`, `docs/TRUSTED_BASE.md`, `docs/REPORT.md`, `formalization.yaml`, `.zenodo.json`, `CITATION.cff`, `codemeta.json`, `assets/hero-dark.svg`, `assets/hero-light.svg`, and `lean/EmitGoldenVectors.lean` (`0` stale `60..63` counts anywhere).
- **Comparator, Pins, Patches & Citations:**
  - `comparator.json == comparator/rustls.json`: Byte-for-byte identical (`9,289` bytes), **50/50** SHA-256 hashes verified (`47` positive `.lean` modules + `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`), `40/40` `theorem_names` match `lean/Challenge.lean`, `paranoid_kernel_receipt` reports `KERNEL_PARANOID` with `5/5` kernels passed (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
  - `artifacts/upstream_pin.json`: **15/15** SHA-256 digests verified against `third_party/rustls`.
  - `artifacts/cve_reintro_spec.json`: **9/9** patch SHA-256 digests verified against `patches/{historical,mutants}/*.diff`, with **0** mismatches across `lean/BugInjection/{Historical,Mutants}/bugs.toml`, `witness.json`, `artifacts/hf_bug_injection_export.json`, and `artifacts/cve_reintro_report.json`.
  - `artifacts/citation_audit_summary.json`: **12/12** references verified, `0` fabricated, `0` unresolved, `0` contradicted (`22` supported, `1` inconclusive, `7` no_fulltext).
  - **Pre-Commit Staging Prerequisite (Expected):** `SHA256SUMS.txt` is generated in the final pre-commit 2-pass `agy-verify --write-sha256sums` step immediately following this review.

---

## 4. Embargo, Path-Leak, Attribution & Local-Only Policy Hygiene — PASS

- **Embargo Hygiene:** Full-repo scan across all tracked/project files (including `tests/test_rustls_codecert.py`, `artifacts/`, `docs/`, `lean/`, `harness/`, `scripts/`, `assets/`) confirmed **0** non-allowlisted `*-codecert` references (only allowlisted `rustls-codecert`, `libcrux-codecert`, `wasmtime-codecert`, `codecert-bench`).
- **Path-Leak Hygiene:** **0** machine-local workstation or temp-directory paths detected anywhere in the repository (`artifacts/rc_cve_reintro_receipt.json` cleanly redacts temporary paths with `<TempDir>`).
- **Local-Only Policy:** `git remote -v` is empty (`0` remotes).
- **Attribution, Licensing & Non-Affiliation:** Verified across `LICENSE`, `README.md`, `docs/REPORT.md`, `llms.txt`, `formalization.yaml`, `.zenodo.json`, `CITATION.cff`, and `codemeta.json`:
  - Verbatim MIT license (`LICENSE:1-21`, `Copyright (c) 2026 Jordan D. Endres`).
  - Author `Jordan D. Endres`, ORCID `0009-0007-1081-324X`, Gemini 4 Neon xHigh disclosure, and canonical Google LLC / Google DeepMind / Alphabet Inc. / Springer Nature non-affiliation disclaimer present and consistent across all publication metadata and docs.

---

## Findings Summary

- **P0 (Critical):** None.
- **P1 (Major):** None.
- **P2 (Minor, Non-Blocking Observations):**
  1. `artifacts/constellation_core_pin.json:17-31`: `reused_symbols` lists `ConstellationCore.Protocol.epoch_mono_reachable` (consumed transitively through `epoch_no_rollback` at `lean/Vendor/ConstellationCoreSingle.lean:886`) and does not list `ConstellationCore.CertComb.checkAll_complete` (which is directly invoked at `lean/Proofs/RecordLimitHRRProofs.lean:126` and cited in `docs/REPORT.md:35`). Cosmetic metadata sync only.
  2. `harness/tests/golden_vectors_parity.rs:995-1002`: For the `psk_index >= 1` rows in `ccs_early_data_vectors`, `s2.early_data().is_none()` is verified without asserting `s2.handshake_kind() == Some(HandshakeKind::Resumed)`. Because `harness/tests/bug_injection_witnesses.rs:676-684` already asserts `HandshakeKind::Resumed` on the identical `const_hmac_provider` + `splice_dummy_psk_at_index_zero` setup, this is already proved in the witness suite and is strictly a minor defense-in-depth note.
- **Pre-Commit Staging Note:** Run the final 2-pass `agy-verify --write-sha256sums` step to generate `SHA256SUMS.txt` prior to local commit.
