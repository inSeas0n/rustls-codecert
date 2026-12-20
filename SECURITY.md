# Security Policy & Coordinated Disclosure (`RustlsCodeCert`)

## Scope & Upstream Attribution

`RustlsCodeCert` formally verifies deployed TLS 1.3 / RFC 9846 state-machine and record-security invariants of [`rustls/rustls`](https://github.com/rustls/rustls) pinned read-only at tag `v/0.23.49` (commit `b2228364e2f5165f81be82d9d1e8f871a22cf190`, `Apache-2.0 OR ISC OR MIT`).

## Live Defensive Audit Posture

All nine historical and mutant invariants (`H1`–`H6`, `M1`–`M3`) are patched in `rustls v/0.23.49`. Our defensive-only live parity audit (`harness/tests/live_rustls_audit.rs`) inspects three sibling surfaces (`conn/unbuffered.rs`, `compress.rs` `zlib-rs`, and `quic.rs` / `Tls13ClientSessionValue`) and confirms **zero unpatched exploitable defects** in `v/0.23.49`, while documenting non-exploitable defense-in-depth parity notes in `docs/REPORT.md`.

## Reporting a Vulnerability in `rustls/rustls`

If any future verification pass or downstream user uncovers a previously unknown security defect in `rustls/rustls`:

1. **Private Reporting Channel Only:** Report strictly via the official `rustls/rustls` GitHub Security Advisory endpoint specified in upstream `SECURITY.md`:
   - `https://github.com/rustls/rustls/security/advisories/new`
2. **No Public Exploitation Artifacts:** Never publish crash/DoS payloads, public GitHub issues, uncoordinated PRs, or public dataset rows describing an unpatched defect before coordinated disclosure and patch release conclude.
3. **Fail-Closed Local Embargo:** Hold this repository and `artifacts/hf_bug_injection_export.json` strictly local-only (`0` remotes, `0` pushes) while any unpatched defect remains under coordinated disclosure.

## Contact

- **Campaign Maintainer:** Jordan D. Endres (`jdendres93@gmail.com`, ORCID `https://orcid.org/0009-0007-1081-324X`, Independent Researcher, Madison, WI)
