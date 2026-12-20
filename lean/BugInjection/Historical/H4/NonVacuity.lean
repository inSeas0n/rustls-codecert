
import BugInjection.Historical.H4.Witness

namespace BugInjection.Historical.H4

open RustlsCodeCert.Spec

theorem nonvacuous :
    acceptBrotliLargeWindowMutant witnessLgwin witnessOutLen = true ∧
    ¬ (witnessLgwin ≤ BROTLI_STRICT_MAX_LGWIN) := by
  decide

end BugInjection.Historical.H4
