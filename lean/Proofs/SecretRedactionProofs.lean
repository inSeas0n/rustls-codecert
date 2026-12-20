import Spec.SecuritySpec
import Spec.SecretRedactionModel

/-!
Pillar 4 Proofs (`H5`, `GHSA-c8m5-c952-6cm4`, `dcdb9464d3` + `6d0ba089d6`):
Session Secret `Debug` Observational Non-Interference.
Covers `ClientSessionCommon`, `Tls13ClientSessionValue`, `Tls12ClientSessionValue`,
`ServerSessionValue`, `ClientSessionMemoryCache`, and `quic::{Client,Server}Connection`.
Axiom ceiling: strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`).
-/

namespace RustlsCodeCert.Proofs

open RustlsCodeCert.Spec

/-- Tier-1 `S5` Soundness for `ClientSessionCommon::fmt` (`msgs/persist.rs:312-332`). -/
theorem clientCommonDebug_noninterference :
    S5_SessionDebugNonInterference formatClientCommonDebug := by
  intro _ _ _
  rfl

/-- Tier-1 `S5` Soundness for `Tls13ClientSessionValue::fmt` (`msgs/persist.rs:150-168`). -/
theorem tls13SessionDebug_noninterference :
    S5_SessionDebugNonInterference formatTls13SessionDebug := by
  intro _ _ _
  rfl

/-- Tier-1 `S5` Soundness for `Tls12ClientSessionValue::fmt` (`msgs/persist.rs:170-181`). -/
theorem tls12SessionDebug_noninterference :
    S5_SessionDebugNonInterference formatTls12SessionDebug := by
  intro _ _ _
  rfl

/-- Tier-1 `S5` Soundness for `ServerSessionValue::fmt` (`msgs/persist.rs:357-385`). -/
theorem serverSessionDebug_noninterference :
    S5_SessionDebugNonInterference formatServerSessionDebug := by
  intro _ _ _
  rfl

/-- Tier-1 `S5` Soundness for `ClientSessionMemoryCache::fmt` (`client/handy.rs:201-207`). -/
theorem clientCacheDebug_noninterference :
    S5_SessionDebugNonInterference formatClientCacheDebug := by
  intro _ _ _
  rfl

/-- Tier-1 `S5` Soundness for `quic::{Client,Server}Connection::fmt` (`quic.rs:248,334`). -/
theorem quicConnDebug_noninterference :
    S5_SessionDebugNonInterference formatQuicConnDebug := by
  intro _ _ _
  rfl

end RustlsCodeCert.Proofs
