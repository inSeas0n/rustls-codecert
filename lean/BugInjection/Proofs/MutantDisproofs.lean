
import BugInjection.Mutants.M1.Disproof
import BugInjection.Mutants.M2.Disproof
import BugInjection.Mutants.M3.Disproof

namespace BugInjection.Proofs

open RustlsCodeCert.Spec

/-- Conjunction of all 3 machine-checked Security Mutant disproofs (`M1`–`M3`). -/
theorem all_mutant_disproofs :
    ¬ S7_AeadFragmentedSeqLimitSound BugInjection.Mutants.M1.preCheckFragmentedWriteMutant ∧
    ¬ S8_PostHrrConsistencySound BugInjection.Mutants.M2.validatePostHrrMutant ∧
    ¬ S9_ProtectedCcsAndFirstPskSound
        BugInjection.Mutants.M3.acceptCcsMutant
        BugInjection.Mutants.M3.acceptEarlyDataMutant :=
  ⟨BugInjection.Mutants.M1.disproof,
   BugInjection.Mutants.M2.disproof,
   BugInjection.Mutants.M3.disproof⟩

end BugInjection.Proofs
