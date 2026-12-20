import Spec.SecuritySpec
import Spec.PreAuthBoundsModel

/-!
Pillar 3 Proofs (`H4` `GHSA-h2v8-394m-p7vv` `1aa987af37`, `H6` `CVE-2024-32650` `6e938bcfe8`):
Pre-Authentication Brotli Window Bounds & Well-Founded `complete_io` Termination.
Axiom ceiling: strictly `<= {propext, Quot.sound}` (`0 Classical.choice`).
-/

namespace RustlsCodeCert.Proofs

open RustlsCodeCert.Spec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-- Tier-1 `S4` Soundness: strict Brotli pre-auth decompression guarantees `lgwin <= 24`
    and `outLen <= 65536` (`CERTIFICATE_MAX_SIZE_LIMIT`). -/
theorem acceptBrotliStrictDecompress_sound :
    S4_PreAuthBrotliBoundsSound acceptBrotliStrictDecompress := by
  intro lgwin outLen h
  have hLeft := bool_and_left h
  have hOut : outLen ≤ CERTIFICATE_MAX_SIZE_LIMIT := of_decide_eq_true (bool_and_right h)
  have hMaxW : lgwin ≤ BROTLI_STRICT_MAX_LGWIN := of_decide_eq_true (bool_and_right hLeft)
  exact ⟨hMaxW, hOut⟩

/-- Attacker-crafted large-window Brotli headers (`lgwin > 24`, including `lgwin = 30` = 1 GiB)
    are unconditionally rejected before authentication. -/
theorem brotli_strict_rejects_large_window (lgwin outLen : Nat) (hLarge : 24 < lgwin) :
    acceptBrotliStrictDecompress lgwin outLen = false := by
  cases h : acceptBrotliStrictDecompress lgwin outLen with
  | false => rfl
  | true =>
    have hs := acceptBrotliStrictDecompress_sound lgwin outLen h
    exact False.elim (Nat.not_lt_of_ge hs.1 hLarge)

/-- Concrete `GHSA-h2v8-394m-p7vv` 1 GiB (`2^30`) Brotli window is rejected at every output size. -/
theorem brotli_rejects_1gib_window (outLen : Nat) :
    acceptBrotliStrictDecompress 30 outLen = false :=
  brotli_strict_rejects_large_window 30 outLen (by decide : 24 < 30)

/-- `ZlibRsDecompressor` enforces hardcoded `ZLIB_WINDOW_BITS = 15`, output `<= 65536`,
    and exact `total_in == input_len` and `total_out == output_len`. -/
theorem acceptZlibCertDecompress_sound
    {hdrWindowBits outLen totalIn inputLen totalOut : Nat}
    (h : acceptZlibCertDecompress hdrWindowBits outLen totalIn inputLen totalOut = true) :
    hdrWindowBits ≤ 15 ∧ outLen ≤ 65536 ∧ totalIn = inputLen ∧ totalOut = outLen := by
  have h123 := bool_and_left h
  have hOutEq : totalOut = outLen := Nat.eq_of_beq_eq_true (bool_and_right h)
  have h12 := bool_and_left h123
  have hInEq : totalIn = inputLen := Nat.eq_of_beq_eq_true (bool_and_right h123)
  have hWin : hdrWindowBits ≤ 15 := of_decide_eq_true (bool_and_left h12)
  have hLen : outLen ≤ 65536 := of_decide_eq_true (bool_and_right h12)
  exact ⟨hWin, hLen, hInEq, hOutEq⟩

/-- Tier-1 `S6` Soundness: every `complete_io` iteration either halts immediately or
    strictly reduces remaining buffered bytes (`0` infinite zero-progress spins). -/
theorem completeIoStep_sound : S6_CompleteIoProgressSound completeIoStep := by
  intro eof alert buf
  dsimp only [completeIoStep]
  cases hStop : (eof || alert) with
  | true =>
    exact Or.inl rfl
  | false =>
    cases buf with
    | zero => exact Or.inl rfl
    | succ b => exact Or.inr (Nat.lt_succ_self b)

/-- Every non-halted `complete_io` transition strictly decreases `completeIoRank`. -/
theorem complete_io_transition_decreases_rank (s : CompleteIoState) (hNotHalted : s.halted = false) :
    completeIoRank (completeIoTransition s) < completeIoRank s := by
  cases s with
  | mk eof alert buf halted =>
    dsimp only at hNotHalted
    rw [hNotHalted]
    dsimp only [completeIoTransition, completeIoRank, completeIoStep]
    cases eof <;> cases alert
    · cases buf with
      | zero => exact Nat.zero_lt_succ 0
      | succ b => exact Nat.lt_succ_self (b + 1)
    · exact Nat.zero_lt_succ buf
    · exact Nat.zero_lt_succ buf
    · exact Nat.zero_lt_succ buf

/-- Halted `complete_io` states are absorbing fixed points of `runCompleteIo`. -/
theorem runCompleteIo_preserves_halted (fuel : Nat) (s : CompleteIoState) (h : s.halted = true) :
    (runCompleteIo fuel s).halted = true := by
  induction fuel generalizing s with
  | zero => exact h
  | succ k ih =>
    dsimp only [runCompleteIo, completeIoTransition]
    rw [h]
    exact ih s h

/-- Well-founded termination bound: `runCompleteIo` reaches `halted = true` in at most
    `completeIoRank s` iterations for every initial state (`CVE-2024-32650` immunity). -/
theorem complete_io_terminates_within_rank :
    ∀ n s, completeIoRank s ≤ n → (runCompleteIo n s).halted = true := by
  intro n
  induction n with
  | zero =>
    intro s hle
    cases hh : s.halted with
    | true => exact hh
    | false =>
      dsimp only [completeIoRank] at hle
      rw [hh] at hle
      exact False.elim (Nat.not_lt_of_ge hle (Nat.zero_lt_succ s.bufferedBytes))
  | succ k ih =>
    intro s hle
    cases hh : s.halted with
    | true => exact runCompleteIo_preserves_halted (k + 1) s hh
    | false =>
      have hDec : completeIoRank (completeIoTransition s) < completeIoRank s :=
        complete_io_transition_decreases_rank s hh
      have hNextLe : completeIoRank (completeIoTransition s) ≤ k :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hDec hle)
      exact ih (completeIoTransition s) hNextLe

/-- Direct corollary: every `complete_io` state terminates within `completeIoRank s` steps. -/
theorem complete_io_always_terminates (s : CompleteIoState) :
    (runCompleteIo (completeIoRank s) s).halted = true :=
  complete_io_terminates_within_rank (completeIoRank s) s (Nat.le_refl _)

end RustlsCodeCert.Proofs
