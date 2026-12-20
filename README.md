<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="RustlsCodeCert v1.0.0: Real-Code Formal Verification and BugInjection Suite for rustls/rustls v/0.23.49" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://jordanendres.com/systems) · [`libcrux-codecert`](https://jordanendres.com/systems) · [`wasmtime-codecert`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# RustlsCodeCert: Real-Code Formal Verification & Bug-Injection Disproof Suite for `rustls/rustls` (`v/0.23.49`, RFC 9846)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25451905.svg)](https://doi.org/10.5281/zenodo.25451905) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE) [![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-137333.svg)](comparator.json)

Pure-`Init` Lean 4 (`v4.37.0`, `0` Mathlib, `0 sorry`) real-code formal verification of the deployed Rust TLS 1.3 state machine and record-security invariants in **`rustls/rustls`** (`v/0.23.49`, commit `b2228364e2f5165f81be82d9d1e8f871a22cf190`, `Apache-2.0 OR ISC OR MIT`), aligned with **IETF RFC 9846**, the `BugInjection/` non-vacuity pattern of `google-deepmind/code-verification`, and the Palomar `Challenge.lean` convention. First production consumer of bit-exact vendored [`ConstellationCoreSingle.lean`](lean/Vendor/ConstellationCoreSingle.lean) (`ConstellationCore` v1.0.0 `997e9c0`, SHA-256 `b17074225f7f...`, `0` edits).

> **Live Audit & Release Status (`CLEAR FOR MANUAL PUBLIC RELEASE`):** All nine RFC 9846 security invariants (`S1`–`S9`) hold on `rustls v/0.23.49`. Our defensive live parity audit of `conn/unbuffered.rs`, `compress.rs` (`zlib-rs`), and `quic.rs` / `Tls13ClientSessionValue` (`live_rustls_audit.rs`) confirmed **0 unpatched exploitable defects** and documented two non-exploitable defense-in-depth parity notes in [`REPORT.md`](docs/REPORT.md). Strictly local-only (`0` upstream PRs, issues, or comments).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Tower (`lean/`)** | **107 / 107** Lake jobs (`47` positive modules = `46` project + `1` vendored; `53` audited theorems; `0` `Classical.choice` across all `40` core `Proofs.*`; `0 sorry`, `0 native_decide`) | `cd lean && lake build` |
| **Palomar 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **40 / 40** curated theorems (`32` zero-axiom, `6` `[propext]`, `2` standard) | [`comparator.json`](comparator.json) · [`Challenge.lean`](lean/Challenge.lean) |
| **Pure-Rust Offline Parity** | **64 / 64** Lean-emitted vectors verified live against `rustls v/0.23.49`; **13 / 13** `#![forbid(unsafe_code)]` offline tests pass (`0` `aws-lc-sys`/NASM) | [`golden_vectors.json`](artifacts/golden_vectors.json) · `cargo test --offline` |
| **`BugInjection/` & CVE-Reintro** | **9 / 9** (`6` Historical GHSAs/CVEs `H1`–`H6` + `3` Mutants `M1`–`M3`) disproved (`0 sorry`) and **9 / 9 `PASS_BUG_CAUGHT`** in TempDir (`live_repo_unchanged = true`) | [`BugInjection/README.md`](lean/BugInjection/README.md) · [`rc_cve_reintro_receipt.json`](artifacts/rc_cve_reintro_receipt.json) |
| **Anti-Goodhart Dual TCB** | **Project-Owned (`5,505` LOC):** Tier-1 `34` (**`0.6176%`** `<= 5.00%`; `2,690 B` packet) + Tier-2 `256` (`5.27%` comb.) + Proofs `1,275` + Host `3,940`. **Full 5-Strata (`7,143` LOC):** `+ 1,638` vendored (`0.4760%` Tier-1) | [`TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`human_review_packet.md`](artifacts/human_review_packet.md) |
| **Neg Controls & Feeds** | **10 / 10** `lean/neg/` kernel refutations (`rc = 1`); **4** Harbor `1.3` `R1`–`R4` TLS seeds; **9 / 9** schema-ready HF BugInjection export rows | [`neg/README.md`](lean/neg/README.md) · [`codecert_bench_seeds.json`](artifacts/codecert_bench_seeds.json) |

## `9 / 9` `BugInjection/` Registry (`H1`–`H6` Historical Advisories + `M1`–`M3` Mutants)

| ID | Advisory / Commit | Target Predicate | Lean Disproof (`0 sorry`) | Canonical `WITNESS_*` Token |
| :---: | :--- | :--- | :--- | :--- |
| `H1` | `GHSA-2mjx-qc3c-rqvc` (`f9d4ee92b2`) | `S1_RecordEpochBoundarySound` | `BugInjection.Historical.H1.disproof` | `WITNESS_H1_TLS13_RECORD_EPOCH_BOUNDARY` |
| `H2` | `GHSA-w44r-93j7-qv28` (`f04804fa13`) | `S2_PostAuthKxHintSound` | `BugInjection.Historical.H2.disproof` | `WITNESS_H2_UNAUTH_KX_HINT_PQ_DOWNGRADE` |
| `H3` | `GHSA-vp88-798v-h67f` (`4de14a508f`) | `S3_EchRejectionIsolationSound` | `BugInjection.Historical.H3.disproof` | `WITNESS_H3_ECH_REJECTION_APPDATA_LEAK` |
| `H4` | `GHSA-h2v8-394m-p7vv` (`1aa987af37`) | `S4_PreAuthBrotliBoundsSound` | `BugInjection.Historical.H4.disproof` | `WITNESS_H4_BROTLI_PREAUTH_WINDOW_1GIB` |
| `H5` | `GHSA-c8m5-c952-6cm4` (`dcdb9464d3`+`6d0ba089d6`) | `S5_SessionDebugNonInterference` | `BugInjection.Historical.H5.disproof` | `WITNESS_H5_SESSION_DEBUG_SECRET_LEAK` |
| `H6` | `CVE-2024-32650` (`6e938bcfe8`) | `S6_CompleteIoProgressSound` | `BugInjection.Historical.H6.disproof` | `WITNESS_H6_COMPLETE_IO_INFINITE_LOOP` |
| `M1` | `ab3ca337cc`+`9363630547`+`74343e7047` | `S7_AeadFragmentedSeqLimitSound` | `BugInjection.Mutants.M1.disproof` | `WITNESS_M1_AEAD_FRAGMENT_SEQ_EXHAUSTION` |
| `M2` | `e553a7a70f`+`185a063b5f`+`9fafe6dd0c` | `S8_PostHrrConsistencySound` | `BugInjection.Mutants.M2.disproof` | `WITNESS_M2_POST_HRR_TLS12_CIPHER_DOWNGRADE` |
| `M3` | `fce9c85c15`+`5ed42b323d` | `S9_ProtectedCcsAndFirstPskSound` | `BugInjection.Mutants.M3.disproof` | `WITNESS_M3_PROTECTED_CCS_AND_NONFIRST_PSK` |

## Quick Local Verification

```powershell
# Run from the repository root (`rustls-codecert/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
Push-Location lean; lake build; Pop-Location
cargo test --manifest-path harness/Cargo.toml --offline
python scripts/trust_audit.py boundary . --max-unverified-ratio 0.05
python scripts/trust_audit.py self-test . --json
python scripts/trust_audit.py cve-reintro . --spec artifacts/cve_reintro_spec.json --timeout 240
pytest tests/test_rustls_codecert.py -v
agy-verify publish-audit --repos rustls-codecert --check-staging-meta --paranoid --palomar-ready --pretty
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (Independent Researcher, Madison, WI, ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com))
- **AI Assistance:** Developed with AI assistance from **Gemini 4 Neon xHigh**; all Lean proofs, disproofs, negative controls, Rust parity checks, and 5-kernel replays were independently machine-verified.
- **License:** [`MIT`](LICENSE). Pinned read-only upstream `rustls/rustls` remains under `Apache-2.0 OR ISC OR MIT`.
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
