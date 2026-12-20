
import Spec.SecuritySpec
import Spec.PreAuthBoundsModel

/-!
# H4 Witness (`GHSA-h2v8-394m-p7vv`, fix `1aa987af37`)

Using `BrotliState::new` instead of `BrotliState::new_strict` in `rustls/src/compress.rs:217`
enables RFC 7932 large-window streams (`lgwin = 25..30`, up to 1 GiB pre-auth allocation).
-/

namespace BugInjection.Historical.H4

open RustlsCodeCert.Spec

/-- Non-strict Brotli acceptor modeling `BrotliState::new` allowing `lgwin <= 30` (1 GiB). -/
def acceptBrotliLargeWindowMutant (lgwin outLen : Nat) : Bool :=
  decide (BROTLI_MIN_LGWIN ≤ lgwin) &&
  decide (lgwin ≤ 30) &&
  decide (outLen ≤ CERTIFICATE_MAX_SIZE_LIMIT)

def witnessLgwin : Nat := 30
def witnessOutLen : Nat := 65536

end BugInjection.Historical.H4
