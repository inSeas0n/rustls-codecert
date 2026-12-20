import Vendor.ConstellationCoreSingle
import Spec.SecuritySpec
import Spec.HandshakePQModel

/-!
Pillar 2 Proofs (`H2` `GHSA-w44r-93j7-qv28` `f04804fa13`, `H3` `GHSA-vp88-798v-h67f` `4de14a508f`):
Authenticated-Only KX Hint Caching (PQ Hybrid Downgrade Immunity) & ECH Rejection Isolation.
Instantiates `ConstellationCore.Protocol.{TransSys, InvPreserved, inv_holds_all_reachable}`.
Axiom ceiling: strictly `<= {propext, Quot.sound}` (`0 Classical.choice`).
-/

namespace RustlsCodeCert.Proofs

open ConstellationCore.Protocol
open RustlsCodeCert.Spec

/-- Tier-1 `S2` Soundness: `allowKxHintCache` permits persisting a KX hint exclusively
    when server authentication has completed. -/
theorem allowKxHintCache_sound : S2_PostAuthKxHintSound allowKxHintCache := by
  intro serverAuth h
  exact h

/-- `KxHintAuthInv` is preserved across all transitions of `clientKxSys`. -/
theorem client_kx_inv_preserved : InvPreserved clientKxSys KxHintAuthInv := by
  constructor
  · intro s hInit hSome
    rw [hInit] at hSome
    exact False.elim (Bool.noConfusion hSome)
  · intro s s' hInv hStep hSome
    cases hStep with
    | recvServerHello _ _ =>
      exact hInv hSome
    | verifyCert =>
      have hOld : s.serverAuthenticated = true := hInv hSome
      dsimp only [ClientKxState.serverAuthenticated] at hOld ⊢
      cases hc : s.certVerified with
      | false =>
        rw [hc] at hOld
        exact False.elim (Bool.noConfusion hOld)
      | true =>
        rw [hc] at hOld
        exact hOld
    | verifyCertVerify hCert =>
      have hOld : s.serverAuthenticated = true := hInv hSome
      dsimp only [ClientKxState.serverAuthenticated] at hOld ⊢
      rw [hCert] at hOld ⊢
      cases hs : s.sigVerified with
      | false =>
        rw [hs] at hOld
        exact False.elim (Bool.noConfusion hOld)
      | true =>
        rw [hs] at hOld
        exact hOld
    | verifyFinishedAndCacheHint hCert hSig =>
      dsimp only [ClientKxState.serverAuthenticated]
      rw [hCert, hSig]
      rfl

/-- Every reachable client handshake state satisfies `KxHintAuthInv`
    (instantiates `ConstellationCore.Protocol.inv_holds_all_reachable`). -/
theorem client_kx_inv_all_reachable :
    ∀ s, Reachable clientKxSys s → KxHintAuthInv s :=
  inv_holds_all_reachable clientKxSys KxHintAuthInv client_kx_inv_preserved

/-- Unauthenticated on-path `ServerHello` (selecting classical `X25519`) cannot poison `kx_hint`
    or downgrade the subsequent `ClientHello` away from hybrid `X25519MLKEM768`. -/
theorem unauth_server_hello_preserves_pq_preference {s : ClientKxState}
    (hr : Reachable clientKxSys s) (hUnauth : s.serverAuthenticated = false) :
    s.kxHintSaved = none ∧
    selectNextClientHelloKx KxGroup.x25519Mlkem768 s.kxHintSaved = KxGroup.x25519Mlkem768 := by
  have hInv : KxHintAuthInv s := client_kx_inv_all_reachable s hr
  cases hk : s.kxHintSaved with
  | none =>
    exact ⟨rfl, rfl⟩
  | some g =>
    have hSome : s.kxHintSaved.isSome = true := by rw [hk]; rfl
    have hAuth : s.serverAuthenticated = true := hInv hSome
    rw [hUnauth] at hAuth
    exact False.elim (Bool.noConfusion hAuth)

/-- Tier-1 `S3` Soundness: when ECH is rejected, zero buffered plaintext bytes are flushed to
    the outer server and the `ech_required` fatal alert is emitted first. -/
theorem finalizeClientEch_sound : S3_EchRejectionIsolationSound finalizeClientEch := by
  intro bufferedBytes
  exact ⟨rfl, rfl⟩

/-- When ECH is accepted (`echRejected = false`), all buffered plaintext bytes flush normally
    with no `ech_required` alert. -/
theorem finalizeClientEch_accepted_flushes (bufferedBytes : Nat) :
    finalizeClientEch false bufferedBytes = (bufferedBytes, false) := rfl

end RustlsCodeCert.Proofs
