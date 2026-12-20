
import Spec.SecuritySpec
import Spec.RecordBoundaryModel

/-!
# H1 Witness (`GHSA-2mjx-qc3c-rqvc`, fix `f9d4ee92b2`)

Reverting `HandshakeDeframer::is_aligned` in `rustls/src/msgs/deframer/handshake.rs:95-100`
to consider complete queued handshake spans aligned lets a plaintext `EncryptedExtensions`
smuggled after `ServerHello` cross the encryption-level boundary.
-/

namespace BugInjection.Historical.H1

open RustlsCodeCert.Spec

/-- Unaligned key-change acceptor modeling pre-`f9d4ee92b2` `is_aligned()` behavior. -/
def checkKeyChangeMutant (_msgEpoch _reqEpoch _pendingSpans _trailingBytes : Nat) : Bool := true

def witnessMsgEpoch : Nat := EPOCH_PLAINTEXT
def witnessReqEpoch : Nat := EPOCH_HANDSHAKE
def witnessPendingSpans : Nat := 1
def witnessTrailingBytes : Nat := 1

end BugInjection.Historical.H1
