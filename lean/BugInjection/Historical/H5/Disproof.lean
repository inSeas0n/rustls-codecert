
import BugInjection.Historical.H5.NonVacuity

namespace BugInjection.Historical.H5

open RustlsCodeCert.Spec

theorem disproof : ¬ S5_SessionDebugNonInterference formatClientCommonDebugMutant := by
  intro h
  have hnv := nonvacuous
  exact hnv.2 (h witnessPub witnessSecret1 witnessSecret2)

end BugInjection.Historical.H5
