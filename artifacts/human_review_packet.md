# Human-Audit Dual Trust Boundary Review Packet (`rustls-codecert`)

- **Verdict:** `PASS_TRUST_BOUNDARY`
- **Anti-Goodhart Project-Owned Tier-1 (`beta_audit`):** `0.6176%` (`34` / `5505` project-owned LOC; excludes vendored `ConstellationCoreSingle.lean`; threshold `<= 5.00%`)
- **Tier-2 Manual Rust-to-Lean Models (`lean/Spec/*Model.lean`):** `256` LOC (Combined Tier-1 + Tier-2: `290` / `5505` = `5.27%` project-owned; `4.06%` full-repo)
- **Disjoint Project-Owned Verified Proofs (`Proofs/`, `BugInjection/`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, `RustlsCodeCert.lean`):** `1275` LOC (`0 sorry`, `0 axiom`, `0 native_decide`)
- **Safe Host Surface (`#![forbid(unsafe_code)]` Rust `2894` + Python `1046`):** `3940` LOC
- **Exact 4-Strata Project-Owned Sum:** `34 + 256 + 1275 + 3940 = 5505` (`100.00%`)
- **Stratum 5 Vendored `ConstellationCoreSingle.lean` (bit-exact `997e9c0`):** `1638` LOC -> **5-Strata Repo Sum:** `7143` LOC (full-repo Tier-1 `0.4760%`)
- **Audited Rust `unsafe` / Forbidden Lean / C FFI:** `0` / `0` / `0` LOC

## Prioritized Human Review Checklist

| Priority | Location | Category | Declaration / Code |
|---|---|---|---|
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:14` | `tier1_security_spec` | `def S1_RecordEpochBoundarySound (checkKeyChange : Nat → Nat → Nat → Nat → Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:21` | `tier1_security_spec` | `def S2_PostAuthKxHintSound (allowKxHintCache : Bool → Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:26` | `tier1_security_spec` | `def S3_EchRejectionIsolationSound (echFinalize : Bool → Nat → Nat × Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:32` | `tier1_security_spec` | `def S4_PreAuthBrotliBoundsSound (acceptCertDecompress : Nat → Nat → Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:37` | `tier1_security_spec` | `def S5_SessionDebugNonInterference {Pub Sec Out : Type} (debugFmt : Pub → Sec → Out) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:42` | `tier1_security_spec` | `def S6_CompleteIoProgressSound (stepIo : Bool → Bool → Nat → Bool × Nat) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:49` | `tier1_security_spec` | `def S7_AeadFragmentedSeqLimitSound (preCheck : UInt64 → UInt64 → UInt64 → Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:59` | `tier1_security_spec` | `def S8_PostHrrConsistencySound (validateRetry : Bool → Nat → Nat → Nat → Bool → Bool → Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/Spec/SecuritySpec.lean:66` | `tier1_security_spec` | `def S9_ProtectedCcsAndFirstPskSound` |
