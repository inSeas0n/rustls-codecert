
import BugInjection.Historical.H1.Witness

namespace BugInjection.Historical.H1

open RustlsCodeCert.Spec

theorem nonvacuous :
    checkKeyChangeMutant witnessMsgEpoch witnessReqEpoch witnessPendingSpans witnessTrailingBytes = true ∧
    ¬ (witnessReqEpoch ≤ witnessMsgEpoch) ∧
    witnessPendingSpans ≠ 0 ∧
    witnessTrailingBytes ≠ 0 := by
  decide

end BugInjection.Historical.H1
