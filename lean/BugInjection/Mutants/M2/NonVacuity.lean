
import BugInjection.Mutants.M2.Witness

namespace BugInjection.Mutants.M2

open RustlsCodeCert.Spec

theorem nonvacuous :
    validatePostHrrMutant true witnessVer witnessCs1 witnessCs2 witnessSniMatch witnessCh2EarlyData = true ∧
    validatePostHrrMutant true TLS_VERSION_1_3 witnessCs1 witnessCs2 witnessSniMatch witnessCh2EarlyData = true ∧
    witnessVer ≠ TLS_VERSION_1_3 ∧
    witnessCs2 ≠ witnessCs1 := by
  decide

end BugInjection.Mutants.M2
