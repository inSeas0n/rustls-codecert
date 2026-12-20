
import Spec.SecuritySpec
import Spec.RecordLimitHRRModel

/-!
# M2 Witness (`e553a7a70f` + `185a063b5f` + `9fafe6dd0c`)

Dropping `&& !self.previous_hello.is_some()` and `before_retry != suite.suite()` in
`rustls/src/server/hs.rs:355-487` allows a post-HelloRetryRequest `ClientHello2` to
downgrade to TLS 1.2 (`0x0303`) and switch cipher suites, violating RFC 9846 §4.2.4.
-/

namespace BugInjection.Mutants.M2

open RustlsCodeCert.Spec

/-- Permissive post-HRR validator modeling removal of `previous_hello` version & suite locks. -/
def validatePostHrrMutant
    (_hrrSent : Bool) (negotiatedVer _ch1Suite _ch2Suite : Nat)
    (_sniMatch _ch2EarlyData : Bool) : Bool :=
  decide (negotiatedVer = TLS_VERSION_1_2 ∨ negotiatedVer = TLS_VERSION_1_3)

def witnessVer : Nat := TLS_VERSION_1_2
def witnessCs1 : Nat := 0x1301
def witnessCs2 : Nat := 0x1302
def witnessSniMatch : Bool := true
def witnessCh2EarlyData : Bool := false

end BugInjection.Mutants.M2
