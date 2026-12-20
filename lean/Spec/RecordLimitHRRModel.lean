import Vendor.ConstellationCoreSingle
import Spec.SecuritySpec

/-!
Tier-2 Model: AEAD Fragmented Sequence Limits, Post-HRR Lock & Protected CCS / First-PSK Guard
(`M1` `ab3ca337cc`+`9363630547`+`74343e7047`, `M2` `e553a7a70f`+`185a063b5f`+`9fafe6dd0c`,
`M3` `fce9c85c15`+`5ed42b323d`).
Models `rustls/src/record_layer.rs`, `rustls/src/common_state.rs:384-394`,
`rustls/src/server/hs.rs:355-487`, `rustls/src/msgs/message/inbound.rs:77-79`, and
`rustls/src/server/tls13.rs:675-683`.
-/

namespace RustlsCodeCert.Spec

open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb

/-- `rustls/src/record_layer.rs:269-270`: sequence soft and hard limits. -/
def SEQ_SOFT_LIMIT : UInt64 := 0xffff_ffff_ffff_0000
def SEQ_HARD_LIMIT : UInt64 := 0xffff_ffff_ffff_fffe

/-- `rustls/src/record_layer.rs:254-267`: `PreEncryptAction`. -/
inductive PreEncryptAction where
  | nothing
  | refreshOrClose
  | refuse
  deriving DecidableEq, Repr

/-- `rustls/src/record_layer.rs:199-205`: `RecordLayer::pre_encrypt_action`. -/
def preEncryptAction (writeSeq writeSeqMax add : UInt64) : PreEncryptAction :=
  let sumNat := writeSeq.toNat + add.toNat
  if sumNat ≥ SEQ_HARD_LIMIT.toNat then
    PreEncryptAction.refuse
  else if sumNat ≥ writeSeqMax.toNat then
    PreEncryptAction.refreshOrClose
  else
    PreEncryptAction.nothing

/-- `rustls/src/common_state.rs:384-394` (`send_appdata_encrypt` pre-check for `nFrags` fragments):
    verifies `nFrags >= 1`, `addNoOverflowU64 seq nFrags` (reusing `ConstellationCore.CryptoPrim`),
    and that the final fragment `seq + (nFrags - 1)` remains strictly below `limit`
    (`preEncryptAction seq limit (nFrags - 1) == nothing`). -/
def preCheckFragmentedWrite (seq nFrags limit : UInt64) : Bool :=
  decide (1 ≤ nFrags.toNat) &&
  addNoOverflowU64 seq nFrags &&
  decide (preEncryptAction seq limit (nFrags - 1) = PreEncryptAction.nothing)

/-- Build the explicit list of fragment offsets `[0, 1, ..., n - 1]` for `CertComb.checkAll`. -/
def fragOffsetsAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, cur => cur :: fragOffsetsAux k (cur + 1)

def fragOffsets (n : Nat) : List Nat :=
  fragOffsetsAux n 0

/-- Per-fragment bounds check using `ConstellationCore.CertComb.checkAll`. -/
def checkAllFragsWithinLimit (seq nFrags limit : UInt64) : Bool :=
  checkAll (fun i => decide (seq.toNat + i < limit.toNat)) (fragOffsets nFrags.toNat)

/-- TLS protocol version wire constants (`ProtocolVersion`). -/
def TLS_VERSION_1_2 : Nat := 0x0303
def TLS_VERSION_1_3 : Nat := 0x0304

/-- `rustls/src/server/hs.rs:355-487,776-777` & `server/tls13.rs:197-204`:
    RFC 9846 §4.2.2 + §4.2.4 post-HRR consistency validation.
    When `hrrSent = true`, `tls12_enabled` is forced `false` (only `0x0304` allowed),
    `ch2Suite` must equal `ch1Suite`, SNI must match `ClientHello1` (`sniMatch = true`),
    and `early_data` is forbidden in `ClientHello2` (`ch2EarlyData = false`).
    Withdrawing `pre_shared_key` on `ClientHello2` is explicitly allowed per RFC 9846 §4.2.2. -/
def validatePostHrrClientHello
    (hrrSent : Bool) (negotiatedVer ch1Suite ch2Suite : Nat)
    (sniMatch ch2EarlyData : Bool) : Bool :=
  if hrrSent then
    Nat.beq negotiatedVer TLS_VERSION_1_3 &&
    Nat.beq ch2Suite ch1Suite &&
    sniMatch &&
    !ch2EarlyData
  else
    decide (negotiatedVer = TLS_VERSION_1_2 ∨ negotiatedVer = TLS_VERSION_1_3)

/-- `rustls/src/msgs/message/inbound.rs:77-79` & `conn.rs:1185-1199`:
    `ChangeCipherSpec` is permitted only at plaintext epoch (`encLevel = 0`); any protected
    `ChangeCipherSpec` (`encLevel >= 1`) MUST abort with `IllegalMiddleboxChangeCipherSpec`. -/
def acceptCcsAtLevel (encLevel : Nat) : Bool :=
  Nat.beq encLevel 0

/-- `rustls/src/server/tls13.rs:675-683`: `decide_if_early_data_allowed`.
    Requires `earlyDataRequested = true`, `pskIndex = 0` (first offered PSK only), and
    `metaMatch = true` (fresh ticket, matching version, cipher suite, and ALPN). -/
def acceptEarlyDataTls13 (earlyDataRequested : Bool) (pskIndex : Nat) (metaMatch : Bool) : Bool :=
  earlyDataRequested && Nat.beq pskIndex 0 && metaMatch

end RustlsCodeCert.Spec
