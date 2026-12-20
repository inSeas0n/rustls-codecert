
import RustlsCodeCert

-- Negative control 07: fragmented write crossing confidentiality_limit MUST fail kernel check.
example : RustlsCodeCert.Spec.preCheckFragmentedWrite 0 3 2 = true := by
  decide
