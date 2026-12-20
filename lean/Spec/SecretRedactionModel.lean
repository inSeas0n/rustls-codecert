import Spec.SecuritySpec

/-!
Tier-2 Model: Session Secret `Debug` Non-Interference
(`H5`, `GHSA-c8m5-c952-6cm4`, `dcdb9464d3` + `6d0ba089d6`).
Models `rustls/src/msgs/persist.rs` (`ClientSessionCommon::fmt`, `Tls13ClientSessionValue::fmt`,
`Tls12ClientSessionValue`, `ServerSessionValue::fmt`), `rustls/src/client/handy.rs`
(`ClientSessionMemoryCache::fmt`), and `rustls/src/quic.rs` (`quic::ClientConnection::fmt`,
`quic::ServerConnection::fmt`).
-/

namespace RustlsCodeCert.Spec

/-- Public observable metadata fields of `ClientSessionCommon` (`msgs/persist.rs:242-250`). -/
structure ClientSessionPublic where
  ticketLen : Nat
  epoch : Nat
  lifetimeSecs : Nat
  deriving DecidableEq, Repr

/-- Modeled `ClientSessionCommon` `fmt::Debug` output (`msgs/persist.rs:312-332`):
    explicitly ignores `secret : _` and emits `finish_non_exhaustive()`. -/
def formatClientCommonDebug (pub : ClientSessionPublic) (_secret : List Nat) : String :=
  "ClientSessionCommon { ticket_len: " ++ toString pub.ticketLen ++
  ", epoch: " ++ toString pub.epoch ++
  ", lifetime_secs: " ++ toString pub.lifetimeSecs ++ ", .. }"

/-- Public metadata of `Tls13ClientSessionValue` (`msgs/persist.rs:75-81`). -/
structure Tls13SessionPublic where
  suiteId : Nat
  ageAdd : Nat
  maxEarlyDataSize : Nat
  quicParamsLen : Nat
  common : ClientSessionPublic
  deriving DecidableEq, Repr

/-- Modeled `Tls13ClientSessionValue` `fmt::Debug` output (`msgs/persist.rs:150-168`). -/
def formatTls13SessionDebug (pub : Tls13SessionPublic) (secret : List Nat) : String :=
  "Tls13ClientSessionValue { suite: " ++ toString pub.suiteId ++
  ", age_add: " ++ toString pub.ageAdd ++
  ", max_early_data_size: " ++ toString pub.maxEarlyDataSize ++
  ", common: " ++ formatClientCommonDebug pub.common secret ++
  ", quic_params_len: " ++ toString pub.quicParamsLen ++ " }"

/-- Public metadata of `Tls12ClientSessionValue` (`msgs/persist.rs:171-181`). -/
structure Tls12SessionPublic where
  suiteId : Nat
  extendedMs : Bool
  common : ClientSessionPublic
  deriving DecidableEq, Repr

/-- Modeled `Tls12ClientSessionValue` `fmt::Debug` output (`msgs/persist.rs:170-181`). -/
def formatTls12SessionDebug (pub : Tls12SessionPublic) (secret : List Nat) : String :=
  "Tls12ClientSessionValue { suite: " ++ toString pub.suiteId ++
  ", extended_ms: " ++ toString pub.extendedMs ++
  ", common: " ++ formatClientCommonDebug pub.common secret ++ " }"

/-- Public metadata of `ServerSessionValue` (`msgs/persist.rs:343-355`). -/
structure ServerSessionPublic where
  version : Nat
  cipherSuite : Nat
  extendedMs : Bool
  creationTimeSec : Nat
  ageObfuscationOffset : Nat
  deriving DecidableEq, Repr

/-- Modeled `ServerSessionValue` `fmt::Debug` output (`msgs/persist.rs:357-385`):
    explicitly ignores `master_secret : _` and emits `finish_non_exhaustive()`. -/
def formatServerSessionDebug (pub : ServerSessionPublic) (_masterSecret : List Nat) : String :=
  "ServerSessionValue { version: " ++ toString pub.version ++
  ", cipher_suite: " ++ toString pub.cipherSuite ++
  ", extended_ms: " ++ toString pub.extendedMs ++
  ", creation_time_sec: " ++ toString pub.creationTimeSec ++
  ", age_obfuscation_offset: " ++ toString pub.ageObfuscationOffset ++ ", .. }"

/-- Modeled `ClientSessionMemoryCache` `fmt::Debug` (`client/handy.rs:201-207`):
    omits `self.servers` completely. -/
def formatClientCacheDebug (_capacity : Nat) (_secrets : List (List Nat)) : String :=
  "ClientSessionMemoryCache"

/-- Modeled `quic::ClientConnection` / `quic::ServerConnection` `fmt::Debug` (`quic.rs:248,334`). -/
def formatQuicConnDebug (isServer : Bool) (_trafficSecrets : List Nat) : String :=
  if isServer then "quic::ServerConnection" else "quic::ClientConnection"

end RustlsCodeCert.Spec
