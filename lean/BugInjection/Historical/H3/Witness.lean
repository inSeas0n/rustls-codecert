
import Spec.SecuritySpec
import Spec.HandshakePQModel

/-!
# H3 Witness (`GHSA-vp88-798v-h67f`, fix `4de14a508f`)

Invoking `cx.common.start_traffic(&mut cx.sendable_plaintext)` before checking
`cx.data.ech_status == EchStatus::Rejected` in `rustls/src/client/tls13.rs:1540-1545`
flushes buffered inner application data to the untrusted outer server.
-/

namespace BugInjection.Historical.H3

open RustlsCodeCert.Spec

/-- Reordered ECH finalizer modeling pre-`4de14a508f` `start_traffic`-before-check bug. -/
def finalizeClientEchMutant (echRejected : Bool) (bufferedBytes : Nat) : Nat × Bool :=
  (bufferedBytes, echRejected)

def witnessBufferedBytes : Nat := 28

end BugInjection.Historical.H3
