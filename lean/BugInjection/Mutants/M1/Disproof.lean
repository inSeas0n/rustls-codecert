
import BugInjection.Mutants.M1.NonVacuity

namespace BugInjection.Mutants.M1

open RustlsCodeCert.Spec

theorem disproof : ¬ S7_AeadFragmentedSeqLimitSound preCheckFragmentedWriteMutant := by
  intro h
  have hnv := nonvacuous
  exact hnv.2.2 (h witnessSeq witnessNFrags witnessLimit hnv.1 hnv.2.1).1

end BugInjection.Mutants.M1
