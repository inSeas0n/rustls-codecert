
import BugInjection.Historical.H6.NonVacuity

namespace BugInjection.Historical.H6

open RustlsCodeCert.Spec

theorem disproof : ¬ S6_CompleteIoProgressSound completeIoStepMutant := by
  intro h
  have hnv := nonvacuous
  cases h witnessEof witnessAlert witnessBuf with
  | inl hHalt =>
    rw [hnv.1] at hHalt
    exact Bool.noConfusion hHalt
  | inr hLt =>
    exact hnv.2 hLt

end BugInjection.Historical.H6
