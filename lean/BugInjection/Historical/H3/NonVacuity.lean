
import BugInjection.Historical.H3.Witness

namespace BugInjection.Historical.H3

open RustlsCodeCert.Spec

theorem nonvacuous :
    (finalizeClientEchMutant true witnessBufferedBytes).1 = witnessBufferedBytes ∧
    witnessBufferedBytes ≠ 0 := by
  decide

end BugInjection.Historical.H3
