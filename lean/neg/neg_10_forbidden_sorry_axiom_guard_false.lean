
import RustlsCodeCert

-- Negative control 10: forbidden sorry / warning-as-error guard MUST exit non-zero under -DwarningAsError=true -Dwarn.sorry=true.
theorem forbidden_sorry_must_fail : False := by
  sorry
