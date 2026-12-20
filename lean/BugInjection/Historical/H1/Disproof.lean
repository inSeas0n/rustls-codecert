
import BugInjection.Historical.H1.NonVacuity

namespace BugInjection.Historical.H1

open RustlsCodeCert.Spec

theorem disproof : ¬ S1_RecordEpochBoundarySound checkKeyChangeMutant := by
  intro h
  have hnv := nonvacuous
  have hres := h witnessMsgEpoch witnessReqEpoch witnessPendingSpans witnessTrailingBytes hnv.1
  exact hnv.2.1 hres.1

end BugInjection.Historical.H1
