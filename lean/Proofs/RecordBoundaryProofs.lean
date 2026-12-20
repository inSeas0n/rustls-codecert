import Vendor.ConstellationCoreSingle
import Spec.SecuritySpec
import Spec.RecordBoundaryModel

/-!
Pillar 1 Proofs (`H1`, `GHSA-2mjx-qc3c-rqvc`, `f9d4ee92b2`):
Encryption-Level Record Boundary Alignment.
Instantiates `ConstellationCore.Protocol.{TransSys, InvPreserved, inv_holds_all_reachable,
EpochMono, epoch_mono_reachable, epoch_no_rollback}`.
Axiom ceiling: strictly `<= {propext, Quot.sound}` (`0 Classical.choice`).
-/

namespace RustlsCodeCert.Proofs

open ConstellationCore.Protocol
open RustlsCodeCert.Spec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-- `isAlignedDeframer` holds iff both `pendingSpans = 0` and `trailingBytes = 0`. -/
theorem isAlignedDeframer_sound {pendingSpans trailingBytes : Nat}
    (h : isAlignedDeframer pendingSpans trailingBytes = true) :
    pendingSpans = 0 ∧ trailingBytes = 0 :=
  ⟨Nat.eq_of_beq_eq_true (bool_and_left h), Nat.eq_of_beq_eq_true (bool_and_right h)⟩

/-- Tier-1 `S1` Soundness: `checkKeyChangeAligned` enforces `reqEpoch ≤ msgEpoch`,
    `pendingSpans = 0`, and `trailingBytes = 0` on every key-changing handshake message. -/
theorem checkKeyChangeAligned_sound : S1_RecordEpochBoundarySound checkKeyChangeAligned := by
  intro msgEpoch reqEpoch pendingSpans trailingBytes h
  have hEpoch : reqEpoch ≤ msgEpoch := of_decide_eq_true (bool_and_left h)
  have hAlign := isAlignedDeframer_sound (bool_and_right h)
  exact ⟨hEpoch, hAlign.1, hAlign.2⟩

/-- Plaintext `EncryptedExtensions` smuggled with trailing bytes after `ServerHello` is rejected. -/
theorem deframer_rejects_smuggled_plaintext_ee (trailing : Nat) (hPos : 0 < trailing) :
    checkKeyChangeAligned EPOCH_PLAINTEXT EPOCH_HANDSHAKE 1 trailing = false := by
  cases h : checkKeyChangeAligned EPOCH_PLAINTEXT EPOCH_HANDSHAKE 1 trailing with
  | false => rfl
  | true =>
    have hs := checkKeyChangeAligned_sound EPOCH_PLAINTEXT EPOCH_HANDSHAKE 1 trailing h
    have htr : trailing = 0 := hs.2.2
    rw [htr] at hPos
    exact False.elim (Nat.lt_irrefl 0 hPos)

/-- `EpochAlignedInv` is preserved across all transitions of `tls13DeframerSys`. -/
theorem tls13_deframer_inv_preserved : InvPreserved tls13DeframerSys EpochAlignedInv := by
  constructor
  · intro s hInit
    rw [hInit]
    refine ⟨Nat.le_refl 0, ?_⟩
    intro hFalse
    exact False.elim (Bool.noConfusion hFalse)
  · intro s s' hInv hStep
    cases hStep with
    | bufferFragment addSpans addBytes hNoPend =>
      refine ⟨hInv.1, ?_⟩
      intro hTrue
      rw [hNoPend] at hTrue
      exact False.elim (Bool.noConfusion hTrue)
    | deliverRegular remSpans remBytes hNoPend =>
      refine ⟨Nat.le_refl s.readEpoch, ?_⟩
      intro hTrue
      rw [hNoPend] at hTrue
      exact False.elim (Bool.noConfusion hTrue)
    | deliverKeyChanging msgEpoch reqEpoch hMsg hAligned =>
      have hs := checkKeyChangeAligned_sound msgEpoch reqEpoch s.pendingSpans s.trailingBytes hAligned
      refine ⟨hMsg, ?_⟩
      intro _
      exact ⟨hs.2.1, hs.2.2⟩
    | advanceEpoch nextEpoch _ hMono =>
      refine ⟨Nat.le_trans hInv.1 hMono, ?_⟩
      intro hFalse
      exact False.elim (Bool.noConfusion hFalse)

/-- Every reachable TLS 1.3 deframer state satisfies `EpochAlignedInv`
    (instantiates `ConstellationCore.Protocol.inv_holds_all_reachable`). -/
theorem tls13_deframer_inv_all_reachable :
    ∀ s, Reachable tls13DeframerSys s → EpochAlignedInv s :=
  inv_holds_all_reachable tls13DeframerSys EpochAlignedInv tls13_deframer_inv_preserved

/-- `readEpoch` is monotonically non-decreasing across all TLS 1.3 deframer steps
    (instantiates `ConstellationCore.Protocol.EpochMono`). -/
theorem tls13_deframer_epoch_mono : EpochMono tls13DeframerSys (fun s => s.readEpoch) := by
  intro s s' hStep
  cases hStep with
  | bufferFragment _ _ _ => exact Nat.le_refl s.readEpoch
  | deliverRegular _ _ _ => exact Nat.le_refl s.readEpoch
  | deliverKeyChanging _ _ _ _ => exact Nat.le_refl s.readEpoch
  | advanceEpoch _ _ hMono => exact hMono

/-- TLS 1.3 encryption epochs can never roll back along any reachable execution trace
    (instantiates `ConstellationCore.Protocol.epoch_no_rollback`). -/
theorem tls13_read_epoch_no_rollback {s0 s : DeframerState}
    (hr : ReachableFrom tls13DeframerSys s0 s) (hlt : s.readEpoch < s0.readEpoch) : False :=
  epoch_no_rollback tls13DeframerSys (fun st => st.readEpoch) tls13_deframer_epoch_mono hr hlt

/-- QUIC `read_hs_in_space` (`quic.rs:397-417`): changing QUIC packet-number space requires
    zero pending handshake spans and zero trailing bytes. -/
theorem quic_read_hs_in_space_aligned {curSpace newSpace pendingSpans trailingBytes : Nat}
    (hDiff : curSpace ≠ newSpace)
    (hOk : quicReadHsInSpaceOk curSpace newSpace pendingSpans trailingBytes = true) :
    pendingSpans = 0 ∧ trailingBytes = 0 := by
  dsimp only [quicReadHsInSpaceOk] at hOk
  cases hEq : Nat.beq curSpace newSpace with
  | true => exact False.elim (hDiff (Nat.eq_of_beq_eq_true hEq))
  | false =>
    rw [hEq] at hOk
    exact isAlignedDeframer_sound hOk

end RustlsCodeCert.Proofs
