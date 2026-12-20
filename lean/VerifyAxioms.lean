import RustlsCodeCert

/-!
# Exhaustive Axiom Audit (`VerifyAxioms.lean`)

Pure-`Init` axiom check across all 53 public theorems (`40` core `RustlsCodeCert.Proofs.*`
theorems strictly within `{propext}` with `0` `Classical.choice` + `13` `BugInjection.*`
disproof theorems strictly within `{propext, Classical.choice, Quot.sound}`).
`0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`.
-/

/-- info: 'RustlsCodeCert.Proofs.isAlignedDeframer_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.isAlignedDeframer_sound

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

/-- info: 'RustlsCodeCert.Proofs.finalizeClientEch_accepted_flushes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.finalizeClientEch_accepted_flushes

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

/-- info: 'RustlsCodeCert.Proofs.runCompleteIo_preserves_halted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.runCompleteIo_preserves_halted

/-- info: 'RustlsCodeCert.Proofs.complete_io_terminates_within_rank' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.complete_io_terminates_within_rank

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

/-- info: 'RustlsCodeCert.Proofs.quicConnDebug_noninterference' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.quicConnDebug_noninterference

/-- info: 'RustlsCodeCert.Proofs.uint64_sub_one_toNat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.uint64_sub_one_toNat

/-- info: 'RustlsCodeCert.Proofs.preEncryptAction_nothing_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.preEncryptAction_nothing_lt

/-- info: 'RustlsCodeCert.Proofs.preCheckFragmentedWrite_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.preCheckFragmentedWrite_sound

/-- info: 'RustlsCodeCert.Proofs.preCheckFragmentedWrite_u64_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.preCheckFragmentedWrite_u64_exact

/-- info: 'RustlsCodeCert.Proofs.checkAllFragsWithinLimit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.checkAllFragsWithinLimit_sound

/-- info: 'RustlsCodeCert.Proofs.preCheckFragmentedWrite_implies_checkAll' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.preCheckFragmentedWrite_implies_checkAll

/-- info: 'RustlsCodeCert.Proofs.validatePostHrrClientHello_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.validatePostHrrClientHello_sound

/-- info: 'RustlsCodeCert.Proofs.post_hrr_forbids_tls12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.post_hrr_forbids_tls12

/-- info: 'RustlsCodeCert.Proofs.post_hrr_forbids_suite_switch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.post_hrr_forbids_suite_switch

/-- info: 'RustlsCodeCert.Proofs.protectedCcs_and_earlyData_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.protectedCcs_and_earlyData_sound

/-- info: 'RustlsCodeCert.Proofs.nonfirst_psk_rejects_early_data' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RustlsCodeCert.Proofs.nonfirst_psk_rejects_early_data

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

/-- info: 'BugInjection.Mutants.M2.disproof_suite_switch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2.disproof_suite_switch

/-- info: 'BugInjection.Mutants.M3.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3.disproof

/-- info: 'BugInjection.Mutants.M3.disproof_nonfirst_psk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3.disproof_nonfirst_psk

/-- info: 'BugInjection.Proofs.all_historical_disproofs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Proofs.all_historical_disproofs

/-- info: 'BugInjection.Proofs.all_mutant_disproofs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Proofs.all_mutant_disproofs
