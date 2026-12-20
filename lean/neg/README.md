
# Negative Controls (`lean/neg/`)

All 10 negative-control files import `RustlsCodeCert` and MUST exit with non-zero status (`rc = 1`)
under `lake env lean -D warningAsError=true -D warn.sorry=true <file>` on genuine Lean 4.37.0
kernel refutation (refuting false claims about `S1`–`S9` and enforcing `-Dwarn.sorry=true`).

| File | Refuted False Claim |
| :--- | :--- |
| `neg_01_plaintext_ee_across_epoch_false.lean` | Smuggled plaintext `EncryptedExtensions` across epoch boundary |
| `neg_02_unauth_kx_hint_write_false.lean` | Pre-authentication `kx_hint` caching |
| `neg_03_ech_rejected_appdata_flush_false.lean` | Flushing buffered application data on ECH rejection |
| `neg_04_brotli_lgwin30_accepted_false.lean` | Accepting `lgwin = 30` (1 GiB) Brotli window |
| `neg_05_debug_secret_nonredacted_false.lean` | Unredacted secret `Debug` mutant satisfying `S5` |
| `neg_06_complete_io_zero_progress_false.lean` | Zero-progress non-halting `complete_io` iteration |
| `neg_07_aead_frag_seq_exceeds_limit_false.lean` | Fragmented AEAD write crossing `confidentiality_limit` |
| `neg_08_post_hrr_tls12_downgrade_false.lean` | Post-HRR TLS 1.2 (`0x0303`) downgrade acceptance |
| `neg_09_protected_ccs_nonfirst_psk_false.lean` | Protected `ChangeCipherSpec` or non-first-PSK 0-RTT |
| `neg_10_forbidden_sorry_axiom_guard_false.lean` | Forbidden `sorry` rejected under `-DwarningAsError=true -Dwarn.sorry=true` |
