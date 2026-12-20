# RustlsCodeCert: Real-Code Formal Verification and Bug-Injection Disproof Suite for `rustls/rustls` (`v/0.23.49`, RFC 9846 TLS 1.3)

**Author:** Jordan D. Endres (Independent Researcher, Madison, WI; ORCID `0009-0007-1081-324X`; `https://jordanendres.com`)  
**Date:** December 20, 2026 · **Version:** `1.0.0` · **License:** `MIT`  
**Target Artifact:** `rustls/rustls` tag `v/0.23.49` (pinned read-only commit `b2228364e2f5165f81be82d9d1e8f871a22cf190`, `Apache-2.0 OR ISC OR MIT`)  
**Vendored Shared Proof Canon:** `ConstellationCoreSingle.lean` (`ConstellationCore` v1.0.0 `997e9c0`, SHA-256 `b17074225f7f1801c95fa673a6e5383490ef1e4df7ee68d5443efc2cff6737d0`, `0` edits)

> **Affiliation & AI Disclosure:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Developed with AI assistance from Gemini 4 Neon xHigh; all Lean 4.37.0 proofs, BugInjection disproofs, negative controls, pure-Rust differential tests, and 5-kernel replays were independently machine-checked.

---

## Abstract

Following the publication of IETF RFC 9846 in July 2026 [1], which obsoleted RFC 8446 [2] and tightened TLS 1.3 handshake state-machine invariants, `rustls/rustls` disclosed a cluster of protocol, post-quantum downgrade, Encrypted Client Hello (ECH) isolation, pre-authentication certificate-decompression memory exhaustion, and secret-redaction advisories (`GHSA-2mjx-qc3c-rqvc`, `GHSA-w44r-93j7-qv28`, `GHSA-vp88-798v-h67f`, `GHSA-h2v8-394m-p7vv`, `GHSA-c8m5-c952-6cm4`) alongside its earlier high-severity `complete_io` termination defect (`CVE-2024-32650` / `GHSA-6g7w-8wpp-frhj`). We present `RustlsCodeCert` v1.0.0, a Pure-`Init` Lean 4.37.0 [10] (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 grind`) real-code formal verification and bug-injection disproof campaign targeting the deployed Rust implementation of `rustls v/0.23.49`. `RustlsCodeCert` is the first production verification consumer of the bit-exact vendored shared proof canon `ConstellationCoreSingle.lean`, directly instantiating `TransSys`, `InvPreserved`, `inv_holds_all_reachable`, `EpochMono`, `epoch_no_rollback`, `addNoOverflowU64`, and `checkAll_sound` across five RFC 9846 security pillars. All 40 core positive theorems in `lean/Proofs/*.lean` remain strictly within `{propext}` (`0` `Classical.choice`), and 40 curated headline theorems in `lean/Challenge.lean` replay independently across 5/5 Lean 4 kernels (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`). An executable Lean-to-Rust differential bridge (`EmitGoldenVectors.lean` -> `64/64` golden vectors) and an offline `#![forbid(unsafe_code)]` pure-Rust harness (`0` `aws-lc-sys`/NASM, `13/13` tests passing) validate semantic correspondence directly against live `rustls v/0.23.49`, while 9/9 isolated `TemporaryDirectory()` bug-reintroduction runs (`H1`–`H6` Historical advisories + `M1`–`M3` single-guard security mutants) achieve `9/9 PASS_BUG_CAUGHT` (`live_repo_unchanged = true`). Under Anti-Goodhart Dual TCB accounting (strictly excluding vendored library lines from the project-owned denominator), the Tier-1 specification surface is `0.6176%` (`34 / 5,505` project-owned LOC; `0.4760%` of `7,143` full-repo LOC). A defensive live parity audit of `conn/unbuffered.rs`, `compress.rs` (`zlib-rs`), and `quic.rs` confirms zero unpatched exploitable defects in `v/0.23.49`.

---

## 1. Motivation and Related Work

Formal analysis of TLS 1.3 has established strong symbolic and computational guarantees for protocol drafts and reference implementations: Cremers et al. [7] analyzed handshake state machines in Tamarin, Bhargavan et al. [8] verified ProVerif/CryptoVerif models and reference code, Delignat-Lavaud et al. [9] proved the TLS 1.3 record layer in F\*, and Bhargavan et al. [6] demonstrated verified post-quantum TLS 1.3 in Rust via Bertie (CCS 2025). Yet production TLS libraries such as `rustls/rustls` evolve continuously to support RFC 9846 clarifications [1], RFC 8879 certificate compression [3], RFC 7932 Brotli decompression [4], RFC 9001 QUIC integration [5], RFC 9180 HPKE for ECH [11], and RFC 1950 Zlib streams [12].

Real-world regressions in `rustls` rarely occur inside cryptographic primitives; instead, they arise at subtle state-machine boundaries: handshake messages coalesced across encryption-epoch changes, pre-authentication caching of key-exchange hints that allow post-quantum downgrade, ordering between ECH rejection and buffered plaintext flushing, non-strict Brotli large-window headers allocated before authentication, secret fields formatted in `fmt::Debug`, non-terminating `complete_io` loops on early `close_notify` alerts, and fragmented AEAD sequence-limit or post-HelloRetryRequest (HRR) state checks. `RustlsCodeCert` targets these exact deployed Rust modules in `rustls v/0.23.49` with machine-checked Lean 4.37.0 proofs, non-vacuity disproofs, and live differential execution.

---

## 2. Architecture and `ConstellationCoreSingle.lean` Reuse

### 2.1 Lake Layout and Zero-Choice Discipline

The Lean formalization lives strictly under `lean/` (`"lake_dir": "lean"`, `lean-toolchain = leanprover/lean4:v4.37.0`, `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`, empty `lake-manifest.json`, zero Mathlib). It comprises `47` positive `.lean` modules (`46` project-owned + `1` bit-exact vendored `lean/Vendor/ConstellationCoreSingle.lean`, `107/107` Lake jobs) plus `10` failing kernel-refutation negative controls (`lean/neg/neg_01..10_*.lean`, each exiting `rc = 1`).

Rather than duplicating generic protocol induction and overflow lemmas, `RustlsCodeCert` pins `lean/Vendor/ConstellationCoreSingle.lean` verbatim by SHA-256 (`b17074225f7f...`, `0` edits) and instantiates:
- `ConstellationCore.Protocol.{TransSys, Reachable, InvPreserved, inv_holds_all_reachable}` in Pillars 1 (`tls13DeframerSys`) and 2 (`clientKxSys`);
- `ConstellationCore.Protocol.{EpochMono, ReachableFrom, epoch_no_rollback}` in Pillar 1 (`tls13_read_epoch_no_rollback`);
- `ConstellationCore.CryptoPrim.{POW64, addNoOverflowU64, addNoOverflowU64_sound}` and `ConstellationCore.CertComb.{checkAll, checkAll_sound, checkAll_complete}` in Pillar 5 (`preCheckFragmentedWrite_u64_exact`, `checkAllFragsWithinLimit_sound`, `preCheckFragmentedWrite_implies_checkAll`).

Every one of the `40` public theorems in `lean/Proofs/*.lean` is proved constructively without `Classical.choice`: `32` depend on literally `[]` axioms and `8` depend solely on `[propext]`. Across all `53` audited theorems in `lean/VerifyAxioms.lean` (`40` core `Proofs.*` + `13` `BugInjection.*`, including independent second-clause disproofs for `M2` cipher-suite switching and `M3` non-first-PSK 0-RTT), `43` are zero-axiom, `8` use `[propext]`, and only `2` (`BugInjection.Historical.H5.disproof` and `all_historical_disproofs`, via `String` decidable equality) touch `[propext, Classical.choice]`.

### 2.2 Five RFC 9846 Verification Pillars

| Pillar | Rust Targets (`third_party/rustls/`) | Tier-1 Spec & Key Theorems | Core Axioms |
| :---: | :--- | :--- | :---: |
| **1** | `msgs/deframer/handshake.rs`, `conn.rs`, `common_state.rs`, `quic.rs` | `S1_RecordEpochBoundarySound`; `tls13_deframer_inv_all_reachable`; `tls13_read_epoch_no_rollback`; `quic_read_hs_in_space_aligned` | `[]` |
| **2** | `client/tls13.rs`, `client/ech.rs` | `S2_PostAuthKxHintSound`; `client_kx_inv_all_reachable`; `unauth_server_hello_preserves_pq_preference`; `S3_EchRejectionIsolationSound` | `[]` |
| **3** | `compress.rs`, `msgs/handshake.rs`, `conn.rs` | `S4_PreAuthBrotliBoundsSound`; `brotli_rejects_1gib_window`; `acceptZlibCertDecompress_sound`; `S6_CompleteIoProgressSound`; `complete_io_always_terminates` | `[]` |
| **4** | `msgs/persist.rs`, `client/handy.rs`, `quic.rs` | `S5_SessionDebugNonInterference` across `ClientSessionCommon`, `Tls13ClientSessionValue`, `Tls12ClientSessionValue`, `ServerSessionValue`, `ClientSessionMemoryCache`, `quic::{Client,Server}Connection` | `[]` / `[propext]` |
| **5** | `record_layer.rs`, `common_state.rs`, `server/hs.rs`, `msgs/message/inbound.rs`, `server/tls13.rs` | `S7_AeadFragmentedSeqLimitSound`; `preCheckFragmentedWrite_u64_exact`; `checkAllFragsWithinLimit_sound`; `S8_PostHrrConsistencySound`; `S9_ProtectedCcsAndFirstPskSound` | `[]` / `[propext]` |

---

## 3. Executable Differential Parity and `9/9` `BugInjection/` Verification

### 3.1 Pure-Rust Offline Harness (`#![forbid(unsafe_code)]`)

To eliminate C/NASM build fragility and guarantee deterministic offline replay (`CARGO_NET_OFFLINE=true`), `harness/` compiles `rustls v/0.23.49` strictly with `default-features = false, features = ["std", "brotli", "zlib", "custom-provider", "tls12"]` and a committed `harness/Cargo.lock`. A `#![forbid(unsafe_code)]` deterministic `CryptoProvider`, `Hpke`, `ServerCertVerifier`, and `RecordingSessionStore` drive real `ClientConnection`, `ServerConnection`, `UnbufferedClientConnection`, `UnbufferedServerConnection`, and `quic::{Client,Server}Connection` state machines.

`lean/EmitGoldenVectors.lean` emits `64` structured test vectors across all nine security laws (including live RFC 9846 §4.2.2 post-HRR `pre_shared_key` withdrawal, SNI mismatch, and `ClientHello2` `early_data` rejection) into `artifacts/golden_vectors.json`. `harness/tests/golden_vectors_parity.rs` checks `64/64` vectors directly against live `rustls v/0.23.49` state machines and decompressors with an explicit coverage counter (`checked == total_expected`), passing `13/13` offline Cargo tests (`1` parity + `9` clean witnesses + `3` live audits) cleanly.

### 3.2 `9/9` Machine-Checked Disproofs and Isolated TempDir CVE-Reintroduction

Every historical advisory (`H1`–`H6`) and single-guard mutant (`M1`–`M3`) carries a Lean `Witness.lean`, `NonVacuity.lean`, and `0 sorry` `Disproof.lean` refuting its target Tier-1 predicate (`¬ S_k mutant`), paired 1-to-1 with a `git apply --check`-verified unified `.diff` patch under `patches/{historical,mutants}/` and a canonical `WITNESS_*` test wrapped in `std::panic::catch_unwind`.

Both `scripts/trust_audit.py cve-reintro` and `rc trust-audit cve-reintro` copy `third_party/rustls` and `harness/` into a disposable `TemporaryDirectory()` (excluding only non-workspace bulk directories via `copy_ignore`), verify patch SHA-256 digests, apply each patch, and enforce non-zero exit + exact `WITNESS_*` token (`FAIL_SILENT_PASS_MIRAGE` on `rc == 0`) while confirming live `third_party/rustls` SHA-256 and mtimes remain unchanged (`live_repo_unchanged == true`). Notably, this anti-mirage gate caught an initial `M2` test harness oversight where `PostQuantumAndClassical` sent dual key shares and bypassed `HelloRetryRequest`; adding an explicit `HandshakeKind::FullWithHelloRetryRequest` assertion converted `M2` into a genuine `9/9 PASS_BUG_CAUGHT` suite.

| Bug ID | Upstream Advisory / Commit | Target File(s) | Lean Disproof | TempDir Reintro |
| :---: | :--- | :--- | :--- | :---: |
| `H1` | `GHSA-2mjx-qc3c-rqvc` (`f9d4ee92b2`) | `msgs/deframer/handshake.rs` | `BugInjection.Historical.H1.disproof` | `PASS_BUG_CAUGHT` |
| `H2` | `GHSA-w44r-93j7-qv28` (`f04804fa13`) | `client/tls13.rs` | `BugInjection.Historical.H2.disproof` | `PASS_BUG_CAUGHT` |
| `H3` | `GHSA-vp88-798v-h67f` (`4de14a508f`) | `client/tls13.rs` | `BugInjection.Historical.H3.disproof` | `PASS_BUG_CAUGHT` |
| `H4` | `GHSA-h2v8-394m-p7vv` (`1aa987af37`) | `compress.rs` | `BugInjection.Historical.H4.disproof` | `PASS_BUG_CAUGHT` |
| `H5` | `GHSA-c8m5-c952-6cm4` (`dcdb9464d3`+`6d0ba089d6`) | `msgs/persist.rs` | `BugInjection.Historical.H5.disproof` | `PASS_BUG_CAUGHT` |
| `H6` | `CVE-2024-32650` (`6e938bcfe8`) | `conn.rs` | `BugInjection.Historical.H6.disproof` | `PASS_BUG_CAUGHT` |
| `M1` | `ab3ca337cc`+`9363630547`+`74343e7047` | `common_state.rs` | `BugInjection.Mutants.M1.disproof` | `PASS_BUG_CAUGHT` |
| `M2` | `e553a7a70f`+`185a063b5f`+`9fafe6dd0c` | `server/hs.rs` | `BugInjection.Mutants.M2.disproof` | `PASS_BUG_CAUGHT` |
| `M3` | `fce9c85c15`+`5ed42b323d` | `msgs/message/inbound.rs`, `server/tls13.rs` | `BugInjection.Mutants.M3.disproof` | `PASS_BUG_CAUGHT` |

---

## 4. Defensive Live Sibling-Surface Parity Audit (`rustls v/0.23.49`)

`harness/tests/live_rustls_audit.rs` audited three sibling surfaces of `rustls v/0.23.49` without crafting crash/DoS payloads:

1. **`conn/unbuffered.rs` (`WriteTraffic::encrypt` vs. `conn.rs`):** Confirmed that TLS 1.2 fragmented writes exceeding `confidentiality_limit` fail atomically with `EncryptError::EncryptExhausted` (zero partial fragments), and TLS 1.3 unbuffered writes with `write_seq > 0` automatically trigger `request_key_update_for` + `maybe_refresh_traffic_keys` before crossing the limit. **Defense-in-Depth Observation 1 (non-exploitable):** When `write_seq == 0` under a synthetic sub-slice `confidentiality_limit` smaller than a single `encrypt()` batch, `write_plaintext` defers key refresh until after the batch (only `SEQ_HARD_LIMIT = 2^64 - 2` refuses). For all deployed TLS 1.3 cipher suites (`AES-GCM` `2^23` records ≈ `128 GiB` single contiguous `&[u8]` slice; `ChaCha20Poly1305` `2^64 - 1`), this branch is unreachable on realistic memory budgets.
2. **`compress.rs` (`ZLIB_DECOMPRESSOR` / `zlib-rs`):** Confirmed hardcoded `ZLIB_WINDOW_BITS = 15` (`32 KiB` maximum LZ77 window per RFC 1950 [12]), `64 KiB` output cap (`CERTIFICATE_MAX_SIZE_LIMIT`), rejection of invalid CMF `CINFO = 8` headers, rejection of trailing bytes (`total_in != input.len()`), and rejection of mismatched declared output lengths (`total_out != output.len()`). Zero defects found.
3. **`quic.rs` + `Tls13ClientSessionValue`:** Confirmed `quic::ConnectionCommon::read_hs_in_space` rejects unaligned handshake fragments across QUIC packet-number spaces with `KeyEpochWithPendingFragment`, `quic::{Client,Server}Connection` `Debug` formatters emit strictly their struct names, `quic::Secrets` intentionally omits `Debug`, and `Tls13ClientSessionValue` `Debug` redacts `secret` even with QUIC transport parameters populated. **Defense-in-Depth Observation 2 (non-exploitable):** The legacy `quic::Connection::read_hs` method (already `#[deprecated(since = "0.23.47")]`) remains for backwards compatibility; callers should use `read_hs_in_space`.

**Audit Verdict:** **0 unpatched exploitable defects** confirmed on `rustls v/0.23.49` (`CLEAR FOR MANUAL PUBLIC RELEASE`).

---

## 5. Anti-Goodhart Dual TCB, Palomar 5-Kernel Certification, and Downstream Feeds

Full Post-Freeze Dual TCB accounting is detailed in [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md):
- **Project-Owned 4-Strata Partition (`5,505` LOC, `52` files, excluding vendored `ConstellationCoreSingle.lean`):** Tier-1 `34` LOC (**`0.6176%`** `<= 5.00%`; `2,690 B` review packet) + Tier-2 `256` LOC (`4.6503%`; combined `5.2679%`) + Disjoint Proofs `1,275` LOC (`23.1608%`) + Safe Host `3,940` LOC (`71.5713%`) = `5,505` LOC (`100.00%`).
- **Full 5-Strata Repository Partition (`7,143` LOC, `53` files):** Project-Owned `5,505` LOC + Stratum 5 vendored `ConstellationCoreSingle.lean` `1,638` LOC = `7,143` LOC (`100.00%`; full-repo Tier-1 `0.4760%`).
- **Palomar 5-Kernel Certification:** `agy-verify publish-audit --repos rustls-codecert --check-staging-meta --paranoid --palomar-ready` replays all `40` curated theorems in `lean/Challenge.lean` across `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron` (`KERNEL_PARANOID`, `5/5` passed).
- **Sanitized Downstream Feeds:** `artifacts/codecert_bench_seeds.json` supplies `4` Harbor `1.3` (`network_mode = "no-network"`) TLS 1.3 rungs (`R1`–`R4`), and `artifacts/hf_bug_injection_export.json` exports all `9/9` verified bug-injection rows with zero machine-local paths or embargoed repository references.

---

## References

1. Rescorla, E. (2026). *The Transport Layer Security (TLS) Protocol Version 1.3*. IETF RFC 9846 (obsoletes RFC 8446). DOI: `10.17487/RFC9846`.
2. Rescorla, E. (2018). *The Transport Layer Security (TLS) Protocol Version 1.3*. IETF RFC 8446. DOI: `10.17487/RFC8446`.
3. Ghedini, A., & Vasiliev, V. (2020). *TLS Certificate Compression*. IETF RFC 8879. DOI: `10.17487/RFC8879`.
4. Alakuijala, J., & Szabadka, Z. (2016). *Brotli Compressed Data Format*. IETF RFC 7932. DOI: `10.17487/RFC7932`.
5. Thomson, M., & Turner, S. (2021). *Using TLS to Secure QUIC*. IETF RFC 9001. DOI: `10.17487/RFC9001`.
6. Bhargavan, K., Hansen, L. L., Kiefer, F., Schneider-Bensch, J., & Spitters, B. (2025). Formal Security and Functional Verification of Cryptographic Protocol Implementations in Rust. In *Proceedings of the 2025 ACM SIGSAC Conference on Computer and Communications Security (CCS '25)*. DOI: `10.1145/3719027.3765213`.
7. Cremers, C., Horvat, M., Hoyland, J., Scott, S., & van der Merwe, T. (2017). A Comprehensive Symbolic Analysis of TLS 1.3. In *Proceedings of the 2017 ACM SIGSAC Conference on Computer and Communications Security (CCS '17)*, pp. 1773–1788. DOI: `10.1145/3133956.3134063`.
8. Bhargavan, K., Blanchet, B., & Kobeissi, N. (2017). Verified Models and Reference Implementations for the TLS 1.3 Standard Candidate. In *2017 IEEE Symposium on Security and Privacy (SP)*, pp. 483–502. DOI: `10.1109/SP.2017.26`.
9. Delignat-Lavaud, A., Fournet, C., Kohlweiss, M., Protzenko, J., Rastogi, A., Swamy, N., Zanella-Béguelin, S., Bhargavan, K., Pan, J., & Zinzindohoué, J. K. (2017). Implementing and Proving the TLS 1.3 Record Layer. In *2017 IEEE Symposium on Security and Privacy (SP)*, pp. 463–482. DOI: `10.1109/SP.2017.58`.
10. de Moura, L., & Ullrich, S. (2021). The Lean 4 Theorem Prover and Programming Language. In *Automated Deduction – CADE 28*, LNCS vol. 12699, pp. 625–635. DOI: `10.1007/978-3-030-79876-5_37`.
11. Barnes, R., Bhargavan, K., Lipp, B., & Wood, C. A. (2022). *Hybrid Public Key Encryption*. IETF RFC 9180. DOI: `10.17487/RFC9180`.
12. Deutsch, L. P., & Gailly, J.-L. (1996). *ZLIB Compressed Data Format Specification version 3.3*. IETF RFC 1950. DOI: `10.17487/RFC1950`.
