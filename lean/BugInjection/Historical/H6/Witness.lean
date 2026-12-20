
import Spec.SecuritySpec
import Spec.PreAuthBoundsModel

/-!
# H6 Witness (`CVE-2024-32650` / `GHSA-6g7w-8wpp-frhj`, fix `6e938bcfe8`)

Omitting the `(true, true, true, _) => Err(UnexpectedEof)` termination arm in
`ConnectionCommon::complete_io` (`rustls/src/conn.rs:733`) causes an infinite zero-progress
spin when `close_notify` is received mid-handshake followed by EOF.
-/

namespace BugInjection.Historical.H6

open RustlsCodeCert.Spec

/-- Looping `complete_io` step modeling missing EOF+handshaking termination (`CVE-2024-32650`). -/
def completeIoStepMutant (eof alert : Bool) (buf : Nat) : Bool × Nat :=
  if eof && alert then (false, buf) else completeIoStep eof alert buf

def witnessEof : Bool := true
def witnessAlert : Bool := true
def witnessBuf : Nat := 1

end BugInjection.Historical.H6
