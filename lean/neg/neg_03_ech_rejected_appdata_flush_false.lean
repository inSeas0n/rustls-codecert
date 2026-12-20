
import RustlsCodeCert

-- Negative control 03: flushing buffered app data when ECH is rejected MUST fail kernel check.
example : (RustlsCodeCert.Spec.finalizeClientEch true 28).1 = 28 := by
  decide
