
import RustlsCodeCert

-- Negative control 05: claiming unredacted Debug mutant satisfies S5 non-interference MUST fail.
example : RustlsCodeCert.Spec.S5_SessionDebugNonInterference
    BugInjection.Historical.H5.formatClientCommonDebugMutant := by
  intro _ _ _
  rfl
