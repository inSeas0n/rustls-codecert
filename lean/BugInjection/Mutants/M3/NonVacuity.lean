
import BugInjection.Mutants.M3.Witness

namespace BugInjection.Mutants.M3

open RustlsCodeCert.Spec

theorem nonvacuous :
    witnessEncLevel ≥ 1 ∧
    acceptCcsMutant witnessEncLevel = true ∧
    acceptEarlyDataMutant true witnessPskIdx true = true ∧
    witnessPskIdx ≠ 0 := by
  decide

end BugInjection.Mutants.M3
