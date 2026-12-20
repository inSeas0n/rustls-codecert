/-!
TRUST_BOUNDARY_SPEC_FILE
Tier-1 Security Specifications for `RustlsCodeCert` (`rustls/rustls` `v/0.23.49`, RFC 9846).
This file constitutes the entire Tier-1 human-audit specification surface (`<= 5.0%` of
project-owned LOC, strictly excluding vendored `Vendor/ConstellationCoreSingle.lean`).
Pure-`Init` Lean `4.37.0` (zero Mathlib, zero `Classical.choice`, zero `sorry`).
-/

namespace RustlsCodeCert.Spec

/-- S1 (`H1`, `GHSA-2mjx-qc3c-rqvc`): Key-changing handshake messages require strict record
    boundary alignment (`trailingBytes = 0`, `pendingSpans = 0`) so no lower-epoch message
    can be smuggled across an encryption-level transition. -/
def S1_RecordEpochBoundarySound (checkKeyChange : Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∀ msgEpoch reqEpoch pendingSpans trailingBytes,
    checkKeyChange msgEpoch reqEpoch pendingSpans trailingBytes = true →
    reqEpoch ≤ msgEpoch ∧ pendingSpans = 0 ∧ trailingBytes = 0

/-- S2 (`H2`, `GHSA-w44r-93j7-qv28`): `kx_hint` caching is strictly forbidden before server
    authentication completes, preserving post-quantum hybrid preference on the next ClientHello. -/
def S2_PostAuthKxHintSound (allowKxHintCache : Bool → Bool) : Prop :=
  ∀ serverAuthenticated, allowKxHintCache serverAuthenticated = true → serverAuthenticated = true

/-- S3 (`H3`, `GHSA-vp88-798v-h67f`): When ECH is rejected, zero buffered application-data bytes
    are flushed to the outer server and the `ech_required` alert is queued first. -/
def S3_EchRejectionIsolationSound (echFinalize : Bool → Nat → Nat × Bool) : Prop :=
  ∀ bufferedBytes,
    (echFinalize true bufferedBytes).1 = 0 ∧ (echFinalize true bufferedBytes).2 = true

/-- S4 (`H4`, `GHSA-h2v8-394m-p7vv`): Pre-authentication Brotli certificate decompression
    rejects attacker-controlled large windows (`lgwin > 24`) and output exceeding `65536` bytes. -/
def S4_PreAuthBrotliBoundsSound (acceptCertDecompress : Nat → Nat → Bool) : Prop :=
  ∀ lgwin outLen, acceptCertDecompress lgwin outLen = true → lgwin ≤ 24 ∧ outLen ≤ 65536

/-- S5 (`H5`, `GHSA-c8m5-c952-6cm4`): Session `Debug` formatting satisfies observational
    non-interference with respect to secret key material. -/
def S5_SessionDebugNonInterference {Pub Sec Out : Type} (debugFmt : Pub → Sec → Out) : Prop :=
  ∀ p s1 s2, debugFmt p s1 = debugFmt p s2

/-- S6 (`H6`, `CVE-2024-32650`): Every non-halted `complete_io` iteration strictly decreases
    the buffered-bytes progress measure or transitions to a halted terminal state. -/
def S6_CompleteIoProgressSound (stepIo : Bool → Bool → Nat → Bool × Nat) : Prop :=
  ∀ eof alert buf,
    let res := stepIo eof alert buf
    res.1 = true ∨ res.2 < buf

/-- S7 (`M1`, `ab3ca337cc`+`9363630547`+`74343e7047`): Fragmented AEAD encryption pre-checks
    the entire fragment batch against both `UInt64` overflow and `confidentiality_limit`. -/
def S7_AeadFragmentedSeqLimitSound (preCheck : UInt64 → UInt64 → UInt64 → Bool) : Prop :=
  ∀ seq nFrags limit,
    nFrags.toNat ≥ 1 →
    preCheck seq nFrags limit = true →
    seq.toNat + nFrags.toNat ≤ limit.toNat ∧ seq.toNat + nFrags.toNat < 18446744073709551616

/-- S8 (`M2`, `e553a7a70f`+`185a063b5f`+`9fafe6dd0c`): After HelloRetryRequest (`hrrSent = true`),
    negotiation locks version to TLS 1.3 (`0x0304`), locks the HRR cipher suite (`cs2 = cs1`),
    locks SNI (`sniMatch = true`), and forbids `early_data` in `ClientHello2` (`ch2EarlyData = false`),
    while allowing `pre_shared_key` withdrawal per RFC 9846 §4.2.2. -/
def S8_PostHrrConsistencySound (validateRetry : Bool → Nat → Nat → Nat → Bool → Bool → Bool) : Prop :=
  ∀ ver cs1 cs2 sniMatch ch2EarlyData,
    validateRetry true ver cs1 cs2 sniMatch ch2EarlyData = true →
    ver = 0x0304 ∧ cs2 = cs1 ∧ sniMatch = true ∧ ch2EarlyData = false

/-- S9 (`M3`, `fce9c85c15`+`5ed42b323d`): Protected `ChangeCipherSpec` records at `encLevel >= 1`
    are rejected and TLS 1.3 0-RTT early data requires selecting the first offered PSK (`idx = 0`). -/
def S9_ProtectedCcsAndFirstPskSound
    (acceptCcs : Nat → Bool) (acceptEarlyData : Bool → Nat → Bool → Bool) : Prop :=
  (∀ encLevel, encLevel ≥ 1 → acceptCcs encLevel = false) ∧
  (∀ requested pskIdx metaMatch,
    acceptEarlyData requested pskIdx metaMatch = true →
    requested = true ∧ pskIdx = 0 ∧ metaMatch = true)

end RustlsCodeCert.Spec
