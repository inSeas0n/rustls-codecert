# Trusted Computing Base & Anti-Goodhart Dual TCB Audit Guide (`RustlsCodeCert`)

## 1. Anti-Goodhart Dual TCB Accounting Principle

`RustlsCodeCert` is the first real-code verification campaign to consume the bit-exact vendored shared proof canon [`lean/Vendor/ConstellationCoreSingle.lean`](../lean/Vendor/ConstellationCoreSingle.lean) (`ConstellationCore` v1.0.0 commit `997e9c0`, SHA-256 `b17074225f7f1801c95fa673a6e5383490ef1e4df7ee68d5443efc2cff6737d0`, `1,984` total lines / `1,638` non-comment code LOC, `0` local edits).

To prevent vendored proof libraries from artificially inflating the denominator of the human-audit trust-boundary fraction, `scripts/trust_audit.py` enforces **Anti-Goodhart Dual TCB Accounting**:

1. **Strict 4-Strata Project-Owned Partition (`5,505` LOC, strictly EXCLUDING `lean/Vendor/ConstellationCoreSingle.lean`):** The mandatory `<= 5.00%` human-audit Tier-1 gate is evaluated exclusively over project-owned code LOC (`34 / 5,505 = 0.6176%`). A hard-negative unit test inside `scripts/trust_audit.py self-test` (`anti_goodhart_vendor_excluded`) proves that a 500-LOC vendored file cannot rescue a project-owned Tier-1 violation.
2. **Full 5-Strata Repository Partition (`7,143` LOC, including Stratum 5 `ConstellationCoreSingle.lean`):** Reported alongside the project-owned totals for full transparency across all `53` scanned source files (`47` Lean + `4` Rust + `2` Python).

All counts below were computed **after freezing** every `.lean`, `.rs`, and `.py` file via `python scripts/trust_audit.py boundary . --max-unverified-ratio 0.05 --report-out artifacts/trust_boundary_report.json --packet-out artifacts/human_review_packet.md`.

---

## 2. Exact Post-Freeze Dual TCB Partition Tables

### 2.1 Strict 4-Strata Project-Owned Partition (`5,505` LOC · `52` Files)

| Stratum | Scope & Role | Non-Comment LOC | Share of Project LOC | Manual Trust Surface? |
| :--- | :--- | :---: | :---: | :--- |
| **Stratum 1 — Tier-1 Security Specs** | `lean/Spec/SecuritySpec.lean` (`S1`–`S9`) + `0` Rust `unsafe` + `0` forbidden Lean + `0` C FFI | **`34`** | **`0.6176%`** | **Yes (Primary Tier-1 Gate `<= 5.00%`)** |
| **Stratum 2 — Tier-2 Manual Models** | `lean/Spec/*Model.lean` (`5` Rust-to-Lean protocol models) | **`256`** | `4.6503%` | **Yes (Manual Code-to-Model Correspondence)** |
| **Stratum 3 — Disjoint Project Proofs** | `lean/Proofs/`, `lean/BugInjection/`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, `RustlsCodeCert.lean` | **`1,275`** | `23.1608%` | No (Machine-checked by `5/5` Lean kernels) |
| **Stratum 4 — Safe Host Surface** | `#![forbid(unsafe_code)]` Rust harness (`2,894` LOC) + Python audit/pytest (`1,046` LOC) | **`3,940`** | `71.5713%` | No (`0` `unsafe`, offline deterministic) |
| **Project-Owned Total (`100.00%`)** | **`34 + 256 + 1,275 + 3,940`** | **`5,505`** | **`100.00%`** | Combined Tier-1 + Tier-2: **`290` LOC (`5.2679%`)** |

### 2.2 Full 5-Strata Repository Partition (`7,143` LOC · `53` Files)

| Stratum | Scope | Non-Comment LOC | Share of Full Repo |
| :--- | :--- | :---: | :---: |
| Strata 1–4 (Project-Owned) | Tier-1 (`34`) + Tier-2 (`256`) + Disjoint Proofs (`1,275`) + Safe Host (`3,940`) | `5,505` | `77.0685%` |
| **Stratum 5 — Vendored Canon** | `lean/Vendor/ConstellationCoreSingle.lean` (`ConstellationCore` v1.0.0 `997e9c0`, `0` edits) | **`1,638`** | `22.9315%` |
| **Full Repository Total (`100.00%`)** | **`34 + 256 + 1,275 + 3,940 + 1,638`** | **`7,143`** | **`100.00%`** |

- Full-repo Tier-1 ratio: `34 / 7,143 = 0.4760%`
- Full-repo combined Tier-1 + Tier-2 ratio: `290 / 7,143 = 4.0599%`
- Human Review Packet (`artifacts/human_review_packet.md`): **`2,690` bytes** (`<= 8,192 B` cap).

### 2.3 Per-File Breakdown of Manual Audit Surface (`artifacts/trust_boundary_report.json["per_file"]`)

| File | Stratum | Non-Comment LOC | Audited Target in `rustls v/0.23.49` |
| :--- | :--- | :---: | :--- |
| `lean/Spec/SecuritySpec.lean` | Tier-1 Security Spec | `34` | Predicates `S1`–`S9` across all 5 RFC 9846 pillars |
| `lean/Spec/RecordBoundaryModel.lean` | Tier-2 Model | `61` | `msgs/deframer/handshake.rs`, `conn.rs`, `common_state.rs`, `quic.rs` |
| `lean/Spec/HandshakePQModel.lean` | Tier-2 Model | `56` | `client/tls13.rs` (`set_kx_hint`, `KeyShares::initial`, ECH finalization) |
| `lean/Spec/SecretRedactionModel.lean` | Tier-2 Model | `51` | `msgs/persist.rs`, `client/handy.rs`, `quic.rs` `fmt::Debug` |
| `lean/Spec/RecordLimitHRRModel.lean` | Tier-2 Model | `48` | `record_layer.rs`, `common_state.rs`, `server/hs.rs`, `inbound.rs`, `server/tls13.rs` |
| `lean/Spec/PreAuthBoundsModel.lean` | Tier-2 Model | `40` | `compress.rs` (`new_strict`, `ZLIB_WINDOW_BITS`), `conn.rs` (`complete_io`) |
| `lean/Vendor/ConstellationCoreSingle.lean` | Vendored Canon | `1,638` | Shared `Protocol`, `CryptoPrim`, `CertComb` (SHA-256 locked, `0` edits) |

---

## 3. Reconciling `scripts/trust_audit.py` vs. `rc trust-audit boundary`

Running `rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg --pretty` scans the identical `53` source files (`47` Lean + `6` host) and yields `verdict = "PASS_BOUNDARY_WITHIN_BUDGET"`, `sorry_count = 0`, `critical_lean_hole_count = 0`, `boundary_loc = 0`, `machine_verified_loc = 3,203`, `safe_host_loc = 3,886`, and `total_loc = 7,089`.

The two totals reconcile to the exact line:
- **Lean code LOC:** `34 + 256 + 1,275 + 1,638 = 3,203` — **0-line delta** between `scripts/trust_audit.py` and `rc trust-audit boundary`.
- **Host code LOC:** `3,940 - 3,886 = 54` lines — exact AST triple-quoted docstring count stripped by `rc trust-audit boundary` across `scripts/trust_audit.py` and `tests/test_rustls_codecert.py` (`7,143 - 7,089 = 54`).
- **Boundary LOC classification:** `rc trust-audit boundary` reports `0` because the repository contains zero Rust `unsafe`, zero C FFI, and zero forbidden Lean primitives (`sorry`/`axiom`/`native_decide`/`bv_decide`/`grind`); `scripts/trust_audit.py` additionally counts `TRUST_BOUNDARY_SPEC_FILE` (`lean/Spec/SecuritySpec.lean`, `34` LOC) as the explicit Tier-1 human-audit specification surface.

---

## 4. Machine-Checked Axiom & Rust Safety Guarantees

- **Zero-Choice Core Proofs (`lean/Proofs/*.lean`):** All `40` public theorems in `lean/Proofs/*.lean` depend strictly on `<= {propext}` (`32` zero-axiom `[]`, `8` `[propext]`, **`0` `Classical.choice`**, **`0` `Quot.sound`**), audited mechanically by `lean/VerifyAxioms.lean`.
- **Palomar 5-Kernel Replay (`lean/Challenge.lean`):** All `40` curated headline theorems (`29` zero-choice core proofs + `11` `BugInjection/` disproofs: `32` `[]`, `6` `[propext]`, `2` `[propext, Classical.choice]`) replay cleanly across `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron`.
- **Zero-`unsafe` Rust Harness:** Every `.rs` file in `harness/` begins with `#![forbid(unsafe_code)]`, builds `rustls v/0.23.49` with `default-features = false, features = ["std", "brotli", "zlib", "custom-provider", "tls12"]`, and replays offline via committed `harness/Cargo.lock` (`0` `aws-lc-sys`, `0` NASM, `0` C/C++ build dependencies).
