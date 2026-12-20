import RustlsCodeCert

/-!
# Palomar Challenge Restatement & Exact Axiom Pins (`RustlsCodeCert`)

Minimal-import Palomar `Challenge.lean` restating all 40 curated headline theorems
(`29` zero-choice core positive soundness/reachability/non-interference theorems strictly
within `{propext}` + `11` `BugInjection/` machine-checked disproofs across `H1`–`H6` and
`M1`–`M3`) as anonymous `example`s with exact `#guard_msgs (whitespace := lax) in #print axioms`
verification (`0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 grind`).
-/

open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open RustlsCodeCert.Spec

/-! ## Pillar 1: Encryption-Level Record Boundary Alignment (`H1`, `GHSA-2mjx-qc3c-rqvc`) -/

example : S1_RecordEpochBoundarySound checkKeyChangeAligned :=
  RustlsCodeCert.Proofs.checkKeyChangeAligned_sound

example : ∀ trailing, 0 < trailing →
    checkKeyChangeAligned EPOCH_PLAINTEXT EPOCH_HANDSHAKE 1 trailing = false :=
  RustlsCodeCert.Proofs.deframer_rejects_smuggled_plaintext_ee

example : InvPreserved tls13DeframerSys EpochAlignedInv :=
  RustlsCodeCert.Proofs.tls13_deframer_inv_preserved

example : ∀ s, Reachable tls13DeframerSys s → EpochAlignedInv s :=
  RustlsCodeCert.Proofs.tls13_deframer_inv_all_reachable

example : EpochMono tls13DeframerSys (fun s => s.readEpoch) :=
  RustlsCodeCert.Proofs.tls13_deframer_epoch_mono

example : ∀ {s0 s : DeframerState},
    ReachableFrom tls13DeframerSys s0 s → s.readEpoch < s0.readEpoch → False :=
  RustlsCodeCert.Proofs.tls13_read_epoch_no_rollback

example : ∀ {curSpace newSpace pendingSpans trailingBytes : Nat},
    curSpace ≠ newSpace →
    quicReadHsInSpaceOk curSpace newSpace pendingSpans trailingBytes = true →
    pendingSpans = 0 ∧ trailingBytes = 0 :=
  RustlsCodeCert.Proofs.quic_read_hs_in_space_aligned

/-! ## Pillar 2: Authenticated-Only KX Hint & ECH Rejection Isolation (`H2`, `H3`) -/

example : S2_PostAuthKxHintSound allowKxHintCache :=
  RustlsCodeCert.Proofs.allowKxHintCache_sound

example : InvPreserved clientKxSys KxHintAuthInv :=
  RustlsCodeCert.Proofs.client_kx_inv_preserved

example : ∀ s, Reachable clientKxSys s → KxHintAuthInv s :=
  RustlsCodeCert.Proofs.client_kx_inv_all_reachable

example : ∀ {s : ClientKxState},
    Reachable clientKxSys s → s.serverAuthenticated = false →
    s.kxHintSaved = none ∧
    selectNextClientHelloKx KxGroup.x25519Mlkem768 s.kxHintSaved = KxGroup.x25519Mlkem768 :=
  RustlsCodeCert.Proofs.unauth_server_hello_preserves_pq_preference

example : S3_EchRejectionIsolationSound finalizeClientEch :=
  RustlsCodeCert.Proofs.finalizeClientEch_sound

/-! ## Pillar 3: Pre-Auth Brotli Window Bounds & `complete_io` Termination (`H4`, `H6`) -/

example : S4_PreAuthBrotliBoundsSound acceptBrotliStrictDecompress :=
  RustlsCodeCert.Proofs.acceptBrotliStrictDecompress_sound

example : ∀ lgwin outLen, 24 < lgwin → acceptBrotliStrictDecompress lgwin outLen = false :=
  RustlsCodeCert.Proofs.brotli_strict_rejects_large_window

example : ∀ outLen, acceptBrotliStrictDecompress 30 outLen = false :=
  RustlsCodeCert.Proofs.brotli_rejects_1gib_window

example : ∀ {hdrWindowBits outLen totalIn inputLen totalOut : Nat},
    acceptZlibCertDecompress hdrWindowBits outLen totalIn inputLen totalOut = true →
    hdrWindowBits ≤ 15 ∧ outLen ≤ 65536 ∧ totalIn = inputLen ∧ totalOut = outLen :=
  RustlsCodeCert.Proofs.acceptZlibCertDecompress_sound

example : S6_CompleteIoProgressSound completeIoStep :=
  RustlsCodeCert.Proofs.completeIoStep_sound

example : ∀ s, s.halted = false →
    completeIoRank (completeIoTransition s) < completeIoRank s :=
  RustlsCodeCert.Proofs.complete_io_transition_decreases_rank

example : ∀ s, (runCompleteIo (completeIoRank s) s).halted = true :=
  RustlsCodeCert.Proofs.complete_io_always_terminates

/-! ## Pillar 4: Session Secret `Debug` Non-Interference (`H5`) -/

example : S5_SessionDebugNonInterference formatClientCommonDebug :=
  RustlsCodeCert.Proofs.clientCommonDebug_noninterference

example : S5_SessionDebugNonInterference formatTls13SessionDebug :=
  RustlsCodeCert.Proofs.tls13SessionDebug_noninterference

example : S5_SessionDebugNonInterference formatTls12SessionDebug :=
  RustlsCodeCert.Proofs.tls12SessionDebug_noninterference

example : S5_SessionDebugNonInterference formatServerSessionDebug :=
  RustlsCodeCert.Proofs.serverSessionDebug_noninterference

example : S5_SessionDebugNonInterference formatClientCacheDebug :=
  RustlsCodeCert.Proofs.clientCacheDebug_noninterference

/-! ## Pillar 5: AEAD Fragmented Sequence Limits, Post-HRR Lock & Protected CCS / 0-RTT (`M1`–`M3`) -/

example : S7_AeadFragmentedSeqLimitSound preCheckFragmentedWrite :=
  RustlsCodeCert.Proofs.preCheckFragmentedWrite_sound

example : ∀ seq nFrags limit,
    preCheckFragmentedWrite seq nFrags limit = true →
    (seq + nFrags).toNat = seq.toNat + nFrags.toNat :=
  RustlsCodeCert.Proofs.preCheckFragmentedWrite_u64_exact

example : ∀ seq nFrags limit,
    checkAllFragsWithinLimit seq nFrags limit = true →
    ∀ i, i ∈ fragOffsets nFrags.toNat → seq.toNat + i < limit.toNat :=
  RustlsCodeCert.Proofs.checkAllFragsWithinLimit_sound

example : S8_PostHrrConsistencySound validatePostHrrClientHello :=
  RustlsCodeCert.Proofs.validatePostHrrClientHello_sound

example : S9_ProtectedCcsAndFirstPskSound acceptCcsAtLevel acceptEarlyDataTls13 :=
  RustlsCodeCert.Proofs.protectedCcs_and_earlyData_sound

/-! ## `BugInjection/` Machine-Checked Disproofs (`H1`–`H6`, `M1`–`M3`) -/

example : ¬ S1_RecordEpochBoundarySound BugInjection.Historical.H1.checkKeyChangeMutant :=
  BugInjection.Historical.H1.disproof

example : ¬ S2_PostAuthKxHintSound BugInjection.Historical.H2.allowKxHintCacheMutant :=
  BugInjection.Historical.H2.disproof

example : ¬ S3_EchRejectionIsolationSound BugInjection.Historical.H3.finalizeClientEchMutant :=
  BugInjection.Historical.H3.disproof

example : ¬ S4_PreAuthBrotliBoundsSound BugInjection.Historical.H4.acceptBrotliLargeWindowMutant :=
  BugInjection.Historical.H4.disproof

example : ¬ S5_SessionDebugNonInterference BugInjection.Historical.H5.formatClientCommonDebugMutant :=
  BugInjection.Historical.H5.disproof

example : ¬ S6_CompleteIoProgressSound BugInjection.Historical.H6.completeIoStepMutant :=
  BugInjection.Historical.H6.disproof

example : ¬ S7_AeadFragmentedSeqLimitSound BugInjection.Mutants.M1.preCheckFragmentedWriteMutant :=
  BugInjection.Mutants.M1.disproof

example : ¬ S8_PostHrrConsistencySound BugInjection.Mutants.M2.validatePostHrrMutant :=
  BugInjection.Mutants.M2.disproof

example : ¬ S9_ProtectedCcsAndFirstPskSound
    BugInjection.Mutants.M3.acceptCcsMutant
    BugInjection.Mutants.M3.acceptEarlyDataMutant :=
  BugInjection.Mutants.M3.disproof

example :
    ¬ S1_RecordEpochBoundarySound BugInjection.Historical.H1.checkKeyChangeMutant ∧
    ¬ S2_PostAuthKxHintSound BugInjection.Historical.H2.allowKxHintCacheMutant ∧
    ¬ S3_EchRejectionIsolationSound BugInjection.Historical.H3.finalizeClientEchMutant ∧
    ¬ S4_PreAuthBrotliBoundsSound BugInjection.Historical.H4.acceptBrotliLargeWindowMutant ∧
    ¬ S5_SessionDebugNonInterference BugInjection.Historical.H5.formatClientCommonDebugMutant ∧
    ¬ S6_CompleteIoProgressSound BugInjection.Historical.H6.completeIoStepMutant :=
  BugInjection.Proofs.all_historical_disproofs

example :
    ¬ S7_AeadFragmentedSeqLimitSound BugInjection.Mutants.M1.preCheckFragmentedWriteMutant ∧
    ¬ S8_PostHrrConsistencySound BugInjection.Mutants.M2.validatePostHrrMutant ∧
    ¬ S9_ProtectedCcsAndFirstPskSound
        BugInjection.Mutants.M3.acceptCcsMutant
        BugInjection.Mutants.M3.acceptEarlyDataMutant :=
  BugInjection.Proofs.all_mutant_disproofs

/-! ## Exact `#guard_msgs #print axioms` Pins (40 Curated Headline Theorems) -/

/-- info: 'RustlsCodeCert.Proofs.checkKeyChangeAligned_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.checkKeyChangeAligned_sound

/-- info: 'RustlsCodeCert.Proofs.deframer_rejects_smuggled_plaintext_ee' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.deframer_rejects_smuggled_plaintext_ee

/-- info: 'RustlsCodeCert.Proofs.tls13_deframer_inv_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.tls13_deframer_inv_preserved

/-- info: 'RustlsCodeCert.Proofs.tls13_deframer_inv_all_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.tls13_deframer_inv_all_reachable

/-- info: 'RustlsCodeCert.Proofs.tls13_deframer_epoch_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.tls13_deframer_epoch_mono

/-- info: 'RustlsCodeCert.Proofs.tls13_read_epoch_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.tls13_read_epoch_no_rollback

/-- info: 'RustlsCodeCert.Proofs.quic_read_hs_in_space_aligned' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.quic_read_hs_in_space_aligned

/-- info: 'RustlsCodeCert.Proofs.allowKxHintCache_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.allowKxHintCache_sound

/-- info: 'RustlsCodeCert.Proofs.client_kx_inv_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.client_kx_inv_preserved

/-- info: 'RustlsCodeCert.Proofs.client_kx_inv_all_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.client_kx_inv_all_reachable

/-- info: 'RustlsCodeCert.Proofs.unauth_server_hello_preserves_pq_preference' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.unauth_server_hello_preserves_pq_preference

/-- info: 'RustlsCodeCert.Proofs.finalizeClientEch_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.finalizeClientEch_sound

/-- info: 'RustlsCodeCert.Proofs.acceptBrotliStrictDecompress_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.acceptBrotliStrictDecompress_sound

/-- info: 'RustlsCodeCert.Proofs.brotli_strict_rejects_large_window' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.brotli_strict_rejects_large_window

/-- info: 'RustlsCodeCert.Proofs.brotli_rejects_1gib_window' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.brotli_rejects_1gib_window

/-- info: 'RustlsCodeCert.Proofs.acceptZlibCertDecompress_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.acceptZlibCertDecompress_sound

/-- info: 'RustlsCodeCert.Proofs.completeIoStep_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.completeIoStep_sound

/-- info: 'RustlsCodeCert.Proofs.complete_io_transition_decreases_rank' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.complete_io_transition_decreases_rank

/-- info: 'RustlsCodeCert.Proofs.complete_io_always_terminates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.complete_io_always_terminates

/-- info: 'RustlsCodeCert.Proofs.clientCommonDebug_noninterference' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.clientCommonDebug_noninterference

/-- info: 'RustlsCodeCert.Proofs.tls13SessionDebug_noninterference' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.tls13SessionDebug_noninterference

/-- info: 'RustlsCodeCert.Proofs.tls12SessionDebug_noninterference' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.tls12SessionDebug_noninterference

/-- info: 'RustlsCodeCert.Proofs.serverSessionDebug_noninterference' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.serverSessionDebug_noninterference

/-- info: 'RustlsCodeCert.Proofs.clientCacheDebug_noninterference' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.clientCacheDebug_noninterference

/-- info: 'RustlsCodeCert.Proofs.preCheckFragmentedWrite_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.preCheckFragmentedWrite_sound

/-- info: 'RustlsCodeCert.Proofs.preCheckFragmentedWrite_u64_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.preCheckFragmentedWrite_u64_exact

/-- info: 'RustlsCodeCert.Proofs.checkAllFragsWithinLimit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.checkAllFragsWithinLimit_sound

/-- info: 'RustlsCodeCert.Proofs.validatePostHrrClientHello_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.validatePostHrrClientHello_sound

/-- info: 'RustlsCodeCert.Proofs.protectedCcs_and_earlyData_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.protectedCcs_and_earlyData_sound

/-- info: 'BugInjection.Historical.H1.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.H1.disproof

/-- info: 'BugInjection.Historical.H2.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.H2.disproof

/-- info: 'BugInjection.Historical.H3.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.H3.disproof

/-- info: 'BugInjection.Historical.H4.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.H4.disproof

/-- info: 'BugInjection.Historical.H5.disproof' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.H5.disproof

/-- info: 'BugInjection.Historical.H6.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.H6.disproof

/-- info: 'BugInjection.Mutants.M1.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1.disproof

/-- info: 'BugInjection.Mutants.M2.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2.disproof

/-- info: 'BugInjection.Mutants.M3.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3.disproof

/-- info: 'BugInjection.Proofs.all_historical_disproofs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Proofs.all_historical_disproofs

/-- info: 'BugInjection.Proofs.all_mutant_disproofs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Proofs.all_mutant_disproofs
