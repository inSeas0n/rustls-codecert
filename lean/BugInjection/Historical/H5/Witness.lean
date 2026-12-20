
import Spec.SecuritySpec
import Spec.SecretRedactionModel

/-!
# H5 Witness (`GHSA-c8m5-c952-6cm4`, fix `dcdb9464d3` + `6d0ba089d6`)

Formatting `ClientSessionCommon.secret` inside `fmt::Debug` (`rustls/src/msgs/persist.rs:312-332`)
breaks observational non-interference and exposes raw session secret bytes in debug logs.
-/

namespace BugInjection.Historical.H5

open RustlsCodeCert.Spec

/-- Unredacted `ClientSessionCommon` Debug formatter modeling pre-`dcdb9464d3` secret leak. -/
def formatClientCommonDebugMutant (pub : ClientSessionPublic) (secret : List Nat) : String :=
  formatClientCommonDebug pub secret ++ ", secret: " ++ toString secret

def witnessPub : ClientSessionPublic := ⟨32, 1700000000, 3600⟩
def witnessSecret1 : List Nat := [0xa5, 0xa5, 0xa5, 0xa5]
def witnessSecret2 : List Nat := [0x5a, 0x5a, 0x5a, 0x5a]

end BugInjection.Historical.H5
