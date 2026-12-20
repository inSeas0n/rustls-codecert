
import BugInjection.Mutants.M3.NonVacuity

namespace BugInjection.Mutants.M3

open RustlsCodeCert.Spec

theorem disproof : ¬ S9_ProtectedCcsAndFirstPskSound acceptCcsMutant acceptEarlyDataMutant := by
  intro h
  have hnv := nonvacuous
  have hFalse := h.1 witnessEncLevel hnv.1
  rw [hnv.2.1] at hFalse
  exact Bool.noConfusion hFalse

/-- Independent second-clause disproof: even with clean `acceptCcsAtLevel`, dropping
    `psk_index == 0` allows non-first PSK (`psk_index = 1`) 0-RTT early data, refuting `S9`. -/
theorem disproof_nonfirst_psk :
    ¬ S9_ProtectedCcsAndFirstPskSound acceptCcsAtLevel acceptEarlyDataMutant := by
  intro h
  have hnv := nonvacuous
  have hEd := h.2 true witnessPskIdx true hnv.2.2.1
  exact hnv.2.2.2 hEd.2.1

end BugInjection.Mutants.M3
