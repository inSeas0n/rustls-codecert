
import RustlsCodeCert

-- Negative control 08: post-HRR TLS 1.2 (0x0303) downgrade MUST fail kernel check.
example : RustlsCodeCert.Spec.validatePostHrrClientHello true 0x0303 0x1301 0x1301 true false = true := by
  decide
