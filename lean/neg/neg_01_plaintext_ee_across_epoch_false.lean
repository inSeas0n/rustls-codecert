
import RustlsCodeCert

-- Negative control 01: plaintext EncryptedExtensions across epoch boundary MUST fail kernel check.
example : RustlsCodeCert.Spec.checkKeyChangeAligned 0 1 1 1 = true := by
  decide
