
import Spec.SecuritySpec
import Spec.HandshakePQModel

/-!
# H2 Witness (`GHSA-w44r-93j7-qv28`, fix `f04804fa13`)

Caching `kx_hint` inside `handle_server_hello` in `rustls/src/client/tls13.rs` before
server `Certificate`, `CertificateVerify`, and `Finished` authentication lets an
unauthenticated on-path `ServerHello` poison future ClientHellos away from `X25519MLKEM768`.
-/

namespace BugInjection.Historical.H2

open RustlsCodeCert.Spec

/-- Pre-authentication `kx_hint` caching mutant modeling pre-`f04804fa13` behavior. -/
def allowKxHintCacheMutant (_serverAuthenticated : Bool) : Bool := true

def witnessServerAuthenticated : Bool := false

end BugInjection.Historical.H2
