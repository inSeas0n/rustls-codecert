
import BugInjection.Historical.H2.Witness

namespace BugInjection.Historical.H2

open RustlsCodeCert.Spec

theorem nonvacuous :
    allowKxHintCacheMutant witnessServerAuthenticated = true ∧
    witnessServerAuthenticated ≠ true := by
  decide

end BugInjection.Historical.H2
