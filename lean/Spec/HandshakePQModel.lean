import Vendor.ConstellationCoreSingle
import Spec.SecuritySpec

/-!
Tier-2 Model: Authenticated-Only KX Hint & ECH Rejection Isolation
(`H2` `GHSA-w44r-93j7-qv28` `f04804fa13`, `H3` `GHSA-vp88-798v-h67f` `4de14a508f`).
Models `rustls/src/client/tls13.rs` (`handle_server_hello`, `KeyShares::initial`,
`ExpectFinished::handle` lines 1517-1546).
-/

namespace RustlsCodeCert.Spec

open ConstellationCore.Protocol

/-- Canonical key-exchange group preference tags (RFC 9846 / `rustls` `NamedGroup`). -/
inductive KxGroup where
  | x25519Mlkem768
  | x25519
  | secp256r1
  deriving DecidableEq, Repr

/-- `rustls/src/client/tls13.rs:1518-1521`: `set_kx_hint` is invoked exclusively in
    `ExpectFinished::handle`, after server Certificate, CertificateVerify, and Finished
    have all been authenticated. -/
def allowKxHintCache (serverAuthenticated : Bool) : Bool :=
  serverAuthenticated

/-- Next `ClientHello` key-share selection (`KeyShares::initial`, `client/tls13.rs:255-272`):
    defaults to `preferred` (`X25519MLKEM768`) unless a persisted `kx_hint` overrides it. -/
def selectNextClientHelloKx (preferred : KxGroup) (kxHint : Option KxGroup) : KxGroup :=
  match kxHint with
  | some g => g
  | none => preferred

/-- Modeled TLS 1.3 client handshake authentication & `kx_hint` cache state. -/
structure ClientKxState where
  certVerified : Bool
  sigVerified : Bool
  finVerified : Bool
  negotiatedGroup : KxGroup
  kxHintSaved : Option KxGroup
  deriving DecidableEq, Repr

def ClientKxState.serverAuthenticated (s : ClientKxState) : Bool :=
  s.certVerified && s.sigVerified && s.finVerified

def ClientKxState.initial : ClientKxState :=
  { certVerified := false
    sigVerified := false
    finVerified := false
    negotiatedGroup := KxGroup.x25519Mlkem768
    kxHintSaved := none }

/-- Security invariant: a cached `kx_hint` can exist only after full server authentication. -/
def KxHintAuthInv (s : ClientKxState) : Prop :=
  s.kxHintSaved.isSome = true → s.serverAuthenticated = true

inductive ClientKxStep : ClientKxState → ClientKxState → Prop where
  | recvServerHello (s : ClientKxState) (g : KxGroup)
      (hPreAuth : s.certVerified = false) :
      ClientKxStep s { s with negotiatedGroup := g }
  | verifyCert (s : ClientKxState) :
      ClientKxStep s { s with certVerified := true }
  | verifyCertVerify (s : ClientKxState) (hCert : s.certVerified = true) :
      ClientKxStep s { s with sigVerified := true }
  | verifyFinishedAndCacheHint (s : ClientKxState)
      (hCert : s.certVerified = true) (hSig : s.sigVerified = true) :
      ClientKxStep s
        { s with
          finVerified := true
          kxHintSaved :=
            if allowKxHintCache true then some s.negotiatedGroup else s.kxHintSaved }

/-- Instantiation of `ConstellationCore.Protocol.TransSys` for `rustls` client KX hint caching. -/
def clientKxSys : TransSys ClientKxState :=
  { init := fun s => s = ClientKxState.initial
    step := ClientKxStep }

/-- Modeled ECH completion order (`rustls/src/client/tls13.rs:1540-1545`):
    returns `(flushedToOuterBytes, echRequiredAlertSent)`.
    When `echRejected = true`, `ech::fatal_alert_required` returns `Err(...)` strictly before
    `cx.common.start_traffic(&mut cx.sendable_plaintext)` executes. -/
def finalizeClientEch (echRejected : Bool) (bufferedPlaintextBytes : Nat) : Nat × Bool :=
  if echRejected then
    (0, true)
  else
    (bufferedPlaintextBytes, false)

end RustlsCodeCert.Spec
