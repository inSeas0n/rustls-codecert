
import BugInjection.Historical.H1.Disproof
import BugInjection.Historical.H2.Disproof
import BugInjection.Historical.H3.Disproof
import BugInjection.Historical.H4.Disproof
import BugInjection.Historical.H5.Disproof
import BugInjection.Historical.H6.Disproof

namespace BugInjection.Proofs

open RustlsCodeCert.Spec

/-- Conjunction of all 6 machine-checked Historical GHSA/CVE disproofs (`H1`–`H6`). -/
theorem all_historical_disproofs :
    ¬ S1_RecordEpochBoundarySound BugInjection.Historical.H1.checkKeyChangeMutant ∧
    ¬ S2_PostAuthKxHintSound BugInjection.Historical.H2.allowKxHintCacheMutant ∧
    ¬ S3_EchRejectionIsolationSound BugInjection.Historical.H3.finalizeClientEchMutant ∧
    ¬ S4_PreAuthBrotliBoundsSound BugInjection.Historical.H4.acceptBrotliLargeWindowMutant ∧
    ¬ S5_SessionDebugNonInterference BugInjection.Historical.H5.formatClientCommonDebugMutant ∧
    ¬ S6_CompleteIoProgressSound BugInjection.Historical.H6.completeIoStepMutant :=
  ⟨BugInjection.Historical.H1.disproof,
   BugInjection.Historical.H2.disproof,
   BugInjection.Historical.H3.disproof,
   BugInjection.Historical.H4.disproof,
   BugInjection.Historical.H5.disproof,
   BugInjection.Historical.H6.disproof⟩

end BugInjection.Proofs
