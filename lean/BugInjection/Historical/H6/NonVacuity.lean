
import BugInjection.Historical.H6.Witness

namespace BugInjection.Historical.H6

open RustlsCodeCert.Spec

theorem nonvacuous :
    (completeIoStepMutant witnessEof witnessAlert witnessBuf).1 = false ∧
    ¬ ((completeIoStepMutant witnessEof witnessAlert witnessBuf).2 < witnessBuf) := by
  decide

end BugInjection.Historical.H6
