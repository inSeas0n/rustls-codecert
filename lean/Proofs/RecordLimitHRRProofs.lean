import Vendor.ConstellationCoreSingle
import Spec.SecuritySpec
import Spec.RecordLimitHRRModel

/-!
Pillar 5 Proofs (`M1` `ab3ca337cc`+`9363630547`+`74343e7047`,
`M2` `e553a7a70f`+`185a063b5f`+`9fafe6dd0c`, `M3` `fce9c85c15`+`5ed42b323d`):
AEAD Fragmented Sequence Limits, Post-HRR Lock, and Protected CCS / First-PSK 0-RTT Guard.
Instantiates `ConstellationCore.CryptoPrim.{addNoOverflowU64, addNoOverflowU64_sound}` and
`ConstellationCore.CertComb.{checkAll, checkAll_sound}`.
Axiom ceiling: strictly `<= {propext, Quot.sound}` (`0 Classical.choice`).
-/

namespace RustlsCodeCert.Proofs

open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open RustlsCodeCert.Spec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-- Exact `UInt64` predecessor value when `1 ≤ n.toNat` (constructive, `<= {propext}`, `0 Classical.choice`). -/
theorem uint64_sub_one_toNat {n : UInt64} (hPos : 1 ≤ n.toNat) :
    (n - 1).toNat = n.toNat - 1 := by
  have hlt : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have hdef : (n - 1).toNat = (2 ^ 64 - 1 + n.toNat) % 2 ^ 64 := UInt64.toNat_sub n 1
  have hsplit : n.toNat = 1 + (n.toNat - 1) := by
    rw [Nat.add_comm]
    exact (Nat.sub_add_cancel hPos).symm
  have h2 : (2 ^ 64 - 1) + 1 = 2 ^ 64 := Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 64)
  have h1 : 2 ^ 64 - 1 + n.toNat = (n.toNat - 1) + 2 ^ 64 :=
    calc
      2 ^ 64 - 1 + n.toNat = (2 ^ 64 - 1) + (1 + (n.toNat - 1)) :=
        congrArg (fun x => (2 ^ 64 - 1) + x) hsplit
      _ = ((2 ^ 64 - 1) + 1) + (n.toNat - 1) := (Nat.add_assoc _ _ _).symm
      _ = 2 ^ 64 + (n.toNat - 1) := congrArg (fun x => x + (n.toNat - 1)) h2
      _ = (n.toNat - 1) + 2 ^ 64 := Nat.add_comm _ _
  rw [hdef, h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le n.toNat 1) hlt)

/-- If `preEncryptAction writeSeq limit add = nothing`, then `writeSeq + add < limit`
    and `writeSeq + add < SEQ_HARD_LIMIT`. -/
theorem preEncryptAction_nothing_lt {writeSeq limit add : UInt64}
    (h : preEncryptAction writeSeq limit add = PreEncryptAction.nothing) :
    writeSeq.toNat + add.toNat < limit.toNat ∧
    writeSeq.toNat + add.toNat < SEQ_HARD_LIMIT.toNat := by
  dsimp only [preEncryptAction] at h
  split at h
  · exact False.elim (PreEncryptAction.noConfusion h)
  · rename_i hNotHard
    split at h
    · exact False.elim (PreEncryptAction.noConfusion h)
    · rename_i hNotMax
      exact ⟨Nat.lt_of_not_ge hNotMax, Nat.lt_of_not_ge hNotHard⟩

/-- Tier-1 `S7` Soundness: `preCheckFragmentedWrite` guarantees both
    `seq.toNat + nFrags.toNat ≤ limit.toNat` and no `UInt64` overflow (`< 2^64`). -/
theorem preCheckFragmentedWrite_sound :
    S7_AeadFragmentedSeqLimitSound preCheckFragmentedWrite := by
  intro seq nFrags limit hPos hOk
  have hLeft := bool_and_left hOk
  have hAct : preEncryptAction seq limit (nFrags - 1) = PreEncryptAction.nothing :=
    of_decide_eq_true (bool_and_right hOk)
  have hNoOv : addNoOverflowU64 seq nFrags = true := bool_and_right hLeft
  have hLtPow64 : seq.toNat + nFrags.toNat < POW64 := of_decide_eq_true hNoOv
  have hLtLim : seq.toNat + (nFrags - 1).toNat < limit.toNat :=
    (preEncryptAction_nothing_lt hAct).1
  rw [uint64_sub_one_toNat hPos] at hLtLim
  have hSucc : (seq.toNat + (nFrags.toNat - 1)) + 1 = seq.toNat + nFrags.toNat := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hPos]
  have hLeLim : seq.toNat + nFrags.toNat ≤ limit.toNat := by
    rw [← hSucc]
    exact hLtLim
  exact ⟨hLeLim, hLtPow64⟩

/-- Exact `UInt64` addition preservation for validated fragmented writes
    (directly instantiates `ConstellationCore.CryptoPrim.addNoOverflowU64_sound`). -/
theorem preCheckFragmentedWrite_u64_exact (seq nFrags limit : UInt64)
    (hOk : preCheckFragmentedWrite seq nFrags limit = true) :
    (seq + nFrags).toNat = seq.toNat + nFrags.toNat :=
  addNoOverflowU64_sound seq nFrags (bool_and_right (bool_and_left hOk))

/-- Membership characterization for `fragOffsetsAux`: every `i` in `fragOffsetsAux k cur`
    satisfies `i < cur + k`. -/
private theorem mem_fragOffsetsAux_lt (k cur i : Nat) (hMem : i ∈ fragOffsetsAux k cur) :
    i < cur + k := by
  induction k generalizing cur with
  | zero => cases hMem
  | succ k ih =>
    cases hMem with
    | head =>
      rw [← Nat.add_assoc]
      exact Nat.lt_succ_of_le (Nat.le_add_right i k)
    | tail _ htl =>
      have hRec := ih (cur + 1) htl
      have hEq : cur + 1 + k = cur + (k + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hEq] at hRec
      exact hRec

/-- Every fragment offset in `fragOffsets nFrags` lies strictly below `limit` when
    checked via `ConstellationCore.CertComb.checkAll` (instantiates `checkAll_sound`). -/
theorem checkAllFragsWithinLimit_sound (seq nFrags limit : UInt64)
    (h : checkAllFragsWithinLimit seq nFrags limit = true) :
    ∀ i, i ∈ fragOffsets nFrags.toNat → seq.toNat + i < limit.toNat := by
  intro i hMem
  have hd := checkAll_sound (fun j => decide (seq.toNat + j < limit.toNat))
    (fragOffsets nFrags.toNat) h i hMem
  exact of_decide_eq_true hd

/-- Bridge from `preCheckFragmentedWrite` to `ConstellationCore.CertComb.checkAll`:
    passing the O(1) last-fragment pre-check implies `checkAllFragsWithinLimit = true`. -/
theorem preCheckFragmentedWrite_implies_checkAll (seq nFrags limit : UInt64)
    (hPos : 1 ≤ nFrags.toNat)
    (hOk : preCheckFragmentedWrite seq nFrags limit = true) :
    checkAllFragsWithinLimit seq nFrags limit = true := by
  have hLe := (preCheckFragmentedWrite_sound seq nFrags limit hPos hOk).1
  apply checkAll_complete
  intro i hMem
  have hiLt : i < nFrags.toNat := by
    have h0 := mem_fragOffsetsAux_lt nFrags.toNat 0 i hMem
    rw [Nat.zero_add] at h0
    exact h0
  have hSumLt : seq.toNat + i < seq.toNat + nFrags.toNat := Nat.add_lt_add_left hiLt seq.toNat
  exact decide_eq_true (Nat.lt_of_lt_of_le hSumLt hLe)

/-- Tier-1 `S8` Soundness: post-HRR validation locks negotiated version to TLS 1.3 (`0x0304`),
    locks cipher suite `ch2Suite = ch1Suite`, locks SNI (`sniMatch = true`), and forbids
    `early_data` in `ClientHello2` (`ch2EarlyData = false`). -/
theorem validatePostHrrClientHello_sound :
    S8_PostHrrConsistencySound validatePostHrrClientHello := by
  intro ver cs1 cs2 sniMatch ch2EarlyData h
  dsimp only [validatePostHrrClientHello] at h
  have hL1 := bool_and_left h
  have hNotEd := bool_and_right h
  have hL2 := bool_and_left hL1
  have hSni : sniMatch = true := bool_and_right hL1
  have hVer : ver = TLS_VERSION_1_3 := Nat.eq_of_beq_eq_true (bool_and_left hL2)
  have hCs : cs2 = cs1 := Nat.eq_of_beq_eq_true (bool_and_right hL2)
  have hEd : ch2EarlyData = false := by
    cases ch2EarlyData with
    | false => rfl
    | true => exact Bool.noConfusion hNotEd
  exact ⟨hVer, hCs, hSni, hEd⟩

/-- Post-HRR downgrade to TLS 1.2 (`0x0303`) is unconditionally rejected. -/
theorem post_hrr_forbids_tls12 (cs1 cs2 : Nat) (sniMatch ch2EarlyData : Bool) :
    validatePostHrrClientHello true TLS_VERSION_1_2 cs1 cs2 sniMatch ch2EarlyData = false := rfl

/-- Post-HRR cipher-suite mutation (`cs2 ≠ cs1`) is unconditionally rejected. -/
theorem post_hrr_forbids_suite_switch (ver cs1 cs2 : Nat) (sniMatch ch2EarlyData : Bool)
    (hNe : cs2 ≠ cs1) :
    validatePostHrrClientHello true ver cs1 cs2 sniMatch ch2EarlyData = false := by
  cases h : validatePostHrrClientHello true ver cs1 cs2 sniMatch ch2EarlyData with
  | false => rfl
  | true =>
    have hs := validatePostHrrClientHello_sound ver cs1 cs2 sniMatch ch2EarlyData h
    exact False.elim (hNe hs.2.1)

/-- Tier-1 `S9` Soundness: protected `ChangeCipherSpec` (`encLevel ≥ 1`) is rejected and
    0-RTT early data requires selecting the first offered PSK (`pskIndex = 0`). -/
theorem protectedCcs_and_earlyData_sound :
    S9_ProtectedCcsAndFirstPskSound acceptCcsAtLevel acceptEarlyDataTls13 := by
  constructor
  · intro encLevel hGe
    cases encLevel with
    | zero => exact False.elim (Nat.not_lt_of_ge hGe (by decide : 0 < 1))
    | succ _ => rfl
  · intro requested pskIdx metaMatch h
    have hLeft := bool_and_left h
    have hMeta : metaMatch = true := bool_and_right h
    have hReq : requested = true := bool_and_left hLeft
    have hIdx : pskIdx = 0 := Nat.eq_of_beq_eq_true (bool_and_right hLeft)
    exact ⟨hReq, hIdx, hMeta⟩

/-- Non-first PSK (`pskIndex ≥ 1`) never permits TLS 1.3 0-RTT early data. -/
theorem nonfirst_psk_rejects_early_data (requested : Bool) (pskIdx : Nat) (metaMatch : Bool)
    (hGe : 1 ≤ pskIdx) :
    acceptEarlyDataTls13 requested pskIdx metaMatch = false := by
  cases pskIdx with
  | zero => exact False.elim (Nat.not_lt_of_ge hGe (by decide : 0 < 1))
  | succ k =>
    dsimp only [acceptEarlyDataTls13]
    cases requested <;> rfl

end RustlsCodeCert.Proofs
