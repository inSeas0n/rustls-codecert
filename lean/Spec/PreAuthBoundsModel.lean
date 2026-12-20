import Spec.SecuritySpec

/-!
Tier-2 Model: Pre-Authentication Brotli Window Bounds & `complete_io` Termination
(`H4` `GHSA-h2v8-394m-p7vv` `1aa987af37`, `H6` `CVE-2024-32650` `6e938bcfe8`).
Models `rustls/src/compress.rs` (`BrotliState::new_strict`, `ZLIB_WINDOW_BITS`),
`rustls/src/msgs/handshake.rs` (`CERTIFICATE_MAX_SIZE_LIMIT = 0x1_0000`), and
`rustls/src/conn.rs` (`ConnectionCommon::complete_io` lines 634-736).
-/

namespace RustlsCodeCert.Spec

/-- RFC 7932 standard Brotli max `lgwin` enforced by `BrotliState::new_strict` (`compress.rs:217`). -/
def BROTLI_STRICT_MAX_LGWIN : Nat := 24

/-- Minimum valid RFC 7932 Brotli `lgwin` parameter. -/
def BROTLI_MIN_LGWIN : Nat := 10

/-- `rustls/src/msgs/handshake.rs:1726`: `CERTIFICATE_MAX_SIZE_LIMIT = 0x1_0000` (64 KiB). -/
def CERTIFICATE_MAX_SIZE_LIMIT : Nat := 65536

/-- `rustls/src/compress.rs:194`: hardcoded `ZLIB_WINDOW_BITS = 15` (32 KiB max LZ77 window). -/
def ZLIB_WINDOW_BITS : Nat := 15

/-- Modeled `ExpectCompressedCertificate::handle` + `BrotliDecompressor::decompress`
    (`client/tls13.rs:1097-1106`, `server/tls13.rs:996-1005`, `compress.rs:216-238`). -/
def acceptBrotliStrictDecompress (lgwin outLen : Nat) : Bool :=
  decide (BROTLI_MIN_LGWIN ≤ lgwin) &&
  decide (lgwin ≤ BROTLI_STRICT_MAX_LGWIN) &&
  decide (outLen ≤ CERTIFICATE_MAX_SIZE_LIMIT)

/-- Modeled `ZlibRsDecompressor::decompress` (`compress.rs:141-154`):
    fixed `ZLIB_WINDOW_BITS = 15`, exact input/output consumption, output capped at 64 KiB. -/
def acceptZlibCertDecompress (hdrWindowBits outLen totalIn inputLen totalOut : Nat) : Bool :=
  decide (hdrWindowBits ≤ ZLIB_WINDOW_BITS) &&
  decide (outLen ≤ CERTIFICATE_MAX_SIZE_LIMIT) &&
  Nat.beq totalIn inputLen &&
  Nat.beq totalOut outLen

/-- Modeled `ConnectionCommon::complete_io` loop state (`conn.rs:634-736`).
    Returns `(halted, remainingBufferedBytes)` after one loop iteration:
    - If `eof = true` or `alertOrClosed = true` or `buf = 0`, `complete_io` terminates
      immediately (`UnexpectedEof` on `(true, true, true, _)` at `conn.rs:733`, or `Ok((rd, wr))`).
    - Otherwise, at least one byte of handshake/record I/O is consumed (`buf - 1 < buf`). -/
def completeIoStep (eof alertOrClosed : Bool) (bufferedBytes : Nat) : Bool × Nat :=
  if eof || alertOrClosed then
    (true, bufferedBytes)
  else
    match bufferedBytes with
    | 0 => (true, 0)
    | b + 1 => (false, b)

/-- Explicit well-founded termination rank for `complete_io`. -/
structure CompleteIoState where
  eof : Bool
  alertOrClosed : Bool
  bufferedBytes : Nat
  halted : Bool
  deriving DecidableEq, Repr

def completeIoRank (s : CompleteIoState) : Nat :=
  if s.halted then 0 else s.bufferedBytes + 1

def completeIoTransition (s : CompleteIoState) : CompleteIoState :=
  if s.halted then
    s
  else
    let next := completeIoStep s.eof s.alertOrClosed s.bufferedBytes
    { s with halted := next.1, bufferedBytes := next.2 }

def runCompleteIo : Nat → CompleteIoState → CompleteIoState
  | 0, s => s
  | fuel + 1, s => runCompleteIo fuel (completeIoTransition s)

end RustlsCodeCert.Spec
