
import Spec.SecuritySpec
import Spec.RecordLimitHRRModel

/-!
# M3 Witness (`fce9c85c15` + `5ed42b323d`)

Dropping the protected `ContentType::ChangeCipherSpec` rejection in
`rustls/src/msgs/message/inbound.rs:77-79` and the `psk_index == 0` guard in
`rustls/src/server/tls13.rs:676` permits encrypted CCS and non-first-PSK 0-RTT early data.
-/

namespace BugInjection.Mutants.M3

open RustlsCodeCert.Spec

/-- Unchecked CCS acceptor modeling removal of `inbound.rs:77-79`. -/
def acceptCcsMutant (_encLevel : Nat) : Bool := true

/-- Unchecked 0-RTT early-data acceptor modeling removal of `psk_index == 0` (`server/tls13.rs:676`). -/
def acceptEarlyDataMutant (requested : Bool) (_pskIdx : Nat) (metaMatch : Bool) : Bool :=
  requested && metaMatch

def witnessEncLevel : Nat := 1
def witnessPskIdx : Nat := 1

end BugInjection.Mutants.M3
