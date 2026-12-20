
import RustlsCodeCert

-- Negative control 04: accepting 1 GiB (lgwin = 30) Brotli window MUST fail kernel check.
example : RustlsCodeCert.Spec.acceptBrotliStrictDecompress 30 65536 = true := by
  decide
