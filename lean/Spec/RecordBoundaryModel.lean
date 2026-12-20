import Vendor.ConstellationCoreSingle
import Spec.SecuritySpec

/-!
Tier-2 Model: Encryption-Level Record Boundary Alignment (`H1`, `GHSA-2mjx-qc3c-rqvc`, `f9d4ee92b2`).
Models `rustls/src/msgs/deframer/handshake.rs` (`HandshakeDeframer::is_aligned`),
`rustls/src/conn.rs` (`take_handshake_message`, `process_more_input`),
`rustls/src/common_state.rs` (`CommonState::check_aligned_handshake`), and
`rustls/src/quic.rs` (`read_hs_in_space`).
-/

namespace RustlsCodeCert.Spec

open ConstellationCore.Protocol

/-- TLS 1.3 record encryption epochs (`0 = Plaintext`, `1 = Handshake`, `2 = Application`). -/
def EPOCH_PLAINTEXT : Nat := 0
def EPOCH_HANDSHAKE : Nat := 1
def EPOCH_APPLICATION : Nat := 2

/-- Modeled deframer & record-layer alignment state for TLS 1.3 handshake progression. -/
structure DeframerState where
  readEpoch : Nat
  lastDeliveredEpoch : Nat
  pendingSpans : Nat
  trailingBytes : Nat
  keyChangePending : Bool
  deriving DecidableEq, Repr

/-- `HandshakeDeframer::is_aligned` (`handshake.rs:95-100`): aligned iff zero pending spans
    and zero unconsumed trailing handshake bytes remain in the record buffer. -/
def isAlignedDeframer (pendingSpans trailingBytes : Nat) : Bool :=
  Nat.beq pendingSpans 0 && Nat.beq trailingBytes 0

/-- `CommonState::check_aligned_handshake` (`common_state.rs:328-337`) combined with epoch check. -/
def checkKeyChangeAligned (msgEpoch reqEpoch pendingSpans trailingBytes : Nat) : Bool :=
  decide (reqEpoch ≤ msgEpoch) && isAlignedDeframer pendingSpans trailingBytes

/-- Initial TLS 1.3 connection deframer state at plaintext epoch 0. -/
def DeframerState.initial : DeframerState :=
  { readEpoch := EPOCH_PLAINTEXT
    lastDeliveredEpoch := EPOCH_PLAINTEXT
    pendingSpans := 0
    trailingBytes := 0
    keyChangePending := false }

/-- Safe deframer invariant: delivered messages never exceed current read epoch,
    and any pending key-change carries zero pending spans and zero trailing bytes. -/
def EpochAlignedInv (s : DeframerState) : Prop :=
  s.lastDeliveredEpoch ≤ s.readEpoch ∧
  (s.keyChangePending = true → s.pendingSpans = 0 ∧ s.trailingBytes = 0)

/-- Atomic transition relation for the TLS 1.3 deframer & encryption-level state machine. -/
inductive DeframerStep : DeframerState → DeframerState → Prop where
  | bufferFragment (s : DeframerState) (addSpans addBytes : Nat)
      (hNoPend : s.keyChangePending = false) :
      DeframerStep s
        { s with
          pendingSpans := s.pendingSpans + addSpans
          trailingBytes := s.trailingBytes + addBytes }
  | deliverRegular (s : DeframerState) (remSpans remBytes : Nat)
      (hNoPend : s.keyChangePending = false) :
      DeframerStep s
        { s with
          lastDeliveredEpoch := s.readEpoch
          pendingSpans := remSpans
          trailingBytes := remBytes }
  | deliverKeyChanging (s : DeframerState) (msgEpoch reqEpoch : Nat)
      (hMsg : msgEpoch ≤ s.readEpoch)
      (hAligned : checkKeyChangeAligned msgEpoch reqEpoch s.pendingSpans s.trailingBytes = true) :
      DeframerStep s
        { s with
          lastDeliveredEpoch := msgEpoch
          keyChangePending := true }
  | advanceEpoch (s : DeframerState) (nextEpoch : Nat)
      (hPend : s.keyChangePending = true)
      (hMono : s.readEpoch ≤ nextEpoch) :
      DeframerStep s
        { s with
          readEpoch := nextEpoch
          keyChangePending := false }

/-- Instantiation of `ConstellationCore.Protocol.TransSys` for the `rustls` TLS 1.3 deframer. -/
def tls13DeframerSys : TransSys DeframerState :=
  { init := fun s => s = DeframerState.initial
    step := DeframerStep }

/-- QUIC `read_hs_in_space` (`quic.rs:397-417`): rejects changing packet number space
    whenever the handshake deframer is unaligned. -/
def quicReadHsInSpaceOk (curSpace newSpace pendingSpans trailingBytes : Nat) : Bool :=
  if Nat.beq curSpace newSpace then true else isAlignedDeframer pendingSpans trailingBytes

end RustlsCodeCert.Spec
