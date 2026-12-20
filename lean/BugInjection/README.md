
# `BugInjection/` Non-Vacuity & Disproof Suite (`RustlsCodeCert`)

Machine-checked Pure-`Init` Lean 4.37.0 (`0 sorry`, `0` Mathlib) non-vacuity disproofs and
git-apply-verified Rust patches for all 9 `rustls/rustls` `v/0.23.49` vulnerabilities:

- **Historical GHSAs / CVEs (`H1`–`H6`):** [`Historical/README.md`](Historical/README.md) · [`Historical/bugs.toml`](Historical/bugs.toml)
- **Single-Guard Security Mutants (`M1`–`M3`):** [`Mutants/README.md`](Mutants/README.md) · [`Mutants/bugs.toml`](Mutants/bugs.toml)

Every bug ships `Witness.lean`, `NonVacuity.lean`, `Disproof.lean`, `witness.json`, `README.md`,
and a verified unified diff under `patches/{historical,mutants}/` executed inside disposable
`TemporaryDirectory()` copies (`9/9 PASS_BUG_CAUGHT`, `live_repo_unchanged = true`).
