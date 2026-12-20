
import RustlsCodeCert

-- Negative control 06: zero-progress non-halting complete_io step MUST fail kernel check.
example : RustlsCodeCert.Spec.completeIoStep true true 1 = (false, 1) := by
  decide
