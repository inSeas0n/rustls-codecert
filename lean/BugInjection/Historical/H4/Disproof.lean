
import BugInjection.Historical.H4.NonVacuity

namespace BugInjection.Historical.H4

open RustlsCodeCert.Spec

theorem disproof : ¬ S4_PreAuthBrotliBoundsSound acceptBrotliLargeWindowMutant := by
  intro h
  have hnv := nonvacuous
  exact hnv.2 (h witnessLgwin witnessOutLen hnv.1).1

end BugInjection.Historical.H4
