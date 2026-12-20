
import BugInjection.Historical.H2.NonVacuity

namespace BugInjection.Historical.H2

open RustlsCodeCert.Spec

theorem disproof : ¬ S2_PostAuthKxHintSound allowKxHintCacheMutant := by
  intro h
  have hnv := nonvacuous
  exact hnv.2 (h witnessServerAuthenticated hnv.1)

end BugInjection.Historical.H2
