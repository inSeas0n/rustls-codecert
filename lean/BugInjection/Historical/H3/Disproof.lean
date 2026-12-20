
import BugInjection.Historical.H3.NonVacuity

namespace BugInjection.Historical.H3

open RustlsCodeCert.Spec

theorem disproof : ¬ S3_EchRejectionIsolationSound finalizeClientEchMutant := by
  intro h
  have hnv := nonvacuous
  have hzero := (h witnessBufferedBytes).1
  rw [hnv.1] at hzero
  exact hnv.2 hzero

end BugInjection.Historical.H3
