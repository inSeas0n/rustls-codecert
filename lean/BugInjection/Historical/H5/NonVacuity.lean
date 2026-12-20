
import BugInjection.Historical.H5.Witness

namespace BugInjection.Historical.H5

open RustlsCodeCert.Spec

theorem nonvacuous :
    witnessSecret1 ≠ witnessSecret2 ∧
    formatClientCommonDebugMutant witnessPub witnessSecret1 ≠
      formatClientCommonDebugMutant witnessPub witnessSecret2 := by
  decide

end BugInjection.Historical.H5
