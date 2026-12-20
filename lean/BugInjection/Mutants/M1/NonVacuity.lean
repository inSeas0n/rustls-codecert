
import BugInjection.Mutants.M1.Witness

namespace BugInjection.Mutants.M1

open RustlsCodeCert.Spec

theorem nonvacuous :
    witnessNFrags.toNat ≥ 1 ∧
    preCheckFragmentedWriteMutant witnessSeq witnessNFrags witnessLimit = true ∧
    ¬ (witnessSeq.toNat + witnessNFrags.toNat ≤ witnessLimit.toNat) := by
  decide

end BugInjection.Mutants.M1
