
import RustlsCodeCert

-- Negative control 02: unauthenticated kx_hint persistence MUST fail kernel check.
example : RustlsCodeCert.Spec.allowKxHintCache false = true := by
  decide
