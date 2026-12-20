
import BugInjection.Mutants.M2.NonVacuity

namespace BugInjection.Mutants.M2

open RustlsCodeCert.Spec

theorem disproof : ¬ S8_PostHrrConsistencySound validatePostHrrMutant := by
  intro h
  have hnv := nonvacuous
  exact hnv.2.2.1 (h witnessVer witnessCs1 witnessCs2 witnessSniMatch witnessCh2EarlyData hnv.1).1

/-- Independent second-clause disproof: even at TLS 1.3 (`0x0304`), switching cipher suites
    (`0x1301 -> 0x1302`) post-HRR violates `S8_PostHrrConsistencySound`. -/
theorem disproof_suite_switch : ¬ S8_PostHrrConsistencySound validatePostHrrMutant := by
  intro h
  have hnv := nonvacuous
  exact hnv.2.2.2 (h TLS_VERSION_1_3 witnessCs1 witnessCs2 witnessSniMatch witnessCh2EarlyData hnv.2.1).2.1

end BugInjection.Mutants.M2
