
import Spec.SecuritySpec
import Spec.RecordLimitHRRModel

/-!
# M1 Witness (`ab3ca337cc` + `9363630547` + `74343e7047`)

Replacing `check_pre_encrypt_action(last)` with `check_pre_encrypt_action(0)` in
`rustls/src/common_state.rs:385` checks only the first fragment (`seq < limit`) instead of
the full fragmented batch (`seq + nFrags <= limit`), permitting partial-fragment limit crossing.
-/

namespace BugInjection.Mutants.M1

open RustlsCodeCert.Spec

/-- First-fragment-only pre-check mutant modeling `check_pre_encrypt_action(0)`. -/
def preCheckFragmentedWriteMutant (seq nFrags limit : UInt64) : Bool :=
  decide (1 ≤ nFrags.toNat) &&
  decide (preEncryptAction seq limit 0 = PreEncryptAction.nothing)

def witnessSeq : UInt64 := 0
def witnessNFrags : UInt64 := 3
def witnessLimit : UInt64 := 2

end BugInjection.Mutants.M1
