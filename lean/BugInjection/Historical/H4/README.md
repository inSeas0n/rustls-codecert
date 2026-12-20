# `H4` — BrotliDecompressor::decompress uses non-strict BrotliState allowing 2^30 (1 GiB) pre-auth windows

- **Category:** `Historical`
- **Advisory / Commit:** `GHSA-h2v8-394m-p7vv` (`1aa987af37`)
- **Source Location:** `rustls/src/compress.rs:216-222`
- **Target Tier-1 Predicate:** `S4_PreAuthBrotliBoundsSound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Historical.H4.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Historical.H4.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_H4_BROTLI_PREAUTH_WINDOW_1GIB` (`test_witness_h4_brotli_preauth_window_1gib`)
- **Unified Rust Patch:** [`patches/historical/h4_revert_1aa987af37_brotli_window_cap.diff`](../../../../patches/historical/h4_revert_1aa987af37_brotli_window_cap.diff) (`sha256 = b4d86065ccfc784b0d77dd81e29b09ba77dc825e012e4921f9074962e260736e`)
