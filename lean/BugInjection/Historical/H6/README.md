# `H6` — ConnectionCommon::complete_io infinite zero-progress spin on early close_notify followed by EOF

- **Category:** `Historical`
- **Advisory / Commit:** `CVE-2024-32650/GHSA-6g7w-8wpp-frhj` (`6e938bcfe8`)
- **Source Location:** `rustls/src/conn.rs:729-735`
- **Target Tier-1 Predicate:** `S6_CompleteIoProgressSound`
- **Lean Disproof (`0 sorry`):** `BugInjection.Historical.H6.disproof` ([`Disproof.lean`](Disproof.lean))
- **Non-Vacuity Proof:** `BugInjection.Historical.H6.nonvacuous` ([`NonVacuity.lean`](NonVacuity.lean))
- **Canonical Runtime Token:** `WITNESS_H6_COMPLETE_IO_INFINITE_LOOP` (`test_witness_h6_complete_io_infinite_loop`)
- **Unified Rust Patch:** [`patches/historical/h6_revert_6e938bcfe8_complete_io_loop.diff`](../../../../patches/historical/h6_revert_6e938bcfe8_complete_io_loop.diff) (`sha256 = b7edd6c348aba00935bcd983811bc5f24d12f7de22db8caf12d9ec339385ab2d`)
