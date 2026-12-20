
import RustlsCodeCert

-- Negative control 09: encrypted CCS or non-first PSK 0-RTT MUST fail kernel check.
example : RustlsCodeCert.Spec.acceptCcsAtLevel 1 = true ∨
    RustlsCodeCert.Spec.acceptEarlyDataTls13 true 1 true = true := by
  decide
