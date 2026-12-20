import RustlsCodeCert

/-!
# Executable Lean-to-Rust Golden-Vector Emitter (`EmitGoldenVectors.lean`)

Evaluates the verified Pure-`Init` Lean 4.37.0 specification functions across all 5 pillars
(`S1`–`S9`, `64` total vectors) and emits `../artifacts/golden_vectors.json` (deterministic LF)
for exhaustive `N/N` differential testing against live `rustls v/0.23.49` in
`harness/tests/golden_vectors_parity.rs`.
-/

open RustlsCodeCert.Spec

private def bstr (b : Bool) : String :=
  if b then "true" else "false"

private def joinComma (xs : List String) : String :=
  String.intercalate ",\n" xs

private def actionStr : PreEncryptAction → String
  | PreEncryptAction.nothing => "Nothing"
  | PreEncryptAction.refreshOrClose => "RefreshOrClose"
  | PreEncryptAction.refuse => "Refuse"

private def emitRecordBoundaryVectors : List String :=
  let cases : List (Nat × Nat × Nat × Nat) := [
    (0, 0, 0, 0),
    (1, 1, 0, 0),
    (2, 1, 0, 0),
    (0, 1, 0, 0),
    (0, 1, 1, 1),
    (1, 1, 1, 0),
    (1, 1, 0, 4),
    (2, 2, 0, 0)
  ]
  cases.map fun (me, re, ps, tb) =>
    "    {\"msg_epoch\": " ++ toString me ++
    ", \"req_epoch\": " ++ toString re ++
    ", \"pending_spans\": " ++ toString ps ++
    ", \"trailing_bytes\": " ++ toString tb ++
    ", \"aligned\": " ++ bstr (isAlignedDeframer ps tb) ++
    ", \"key_change_ok\": " ++ bstr (checkKeyChangeAligned me re ps tb) ++ "}"

private def emitQuicSpaceVectors : List String :=
  let cases : List (Nat × Nat × Nat × Nat) := [
    (0, 0, 1, 4),
    (0, 1, 0, 0),
    (0, 1, 1, 0),
    (0, 1, 0, 3),
    (1, 2, 0, 0),
    (1, 2, 2, 8)
  ]
  cases.map fun (cs, ns, ps, tb) =>
    "    {\"cur_space\": " ++ toString cs ++
    ", \"new_space\": " ++ toString ns ++
    ", \"pending_spans\": " ++ toString ps ++
    ", \"trailing_bytes\": " ++ toString tb ++
    ", \"ok\": " ++ bstr (quicReadHsInSpaceOk cs ns ps tb) ++ "}"

private def emitKxEchVectors : List String :=
  let cases : List (Bool × Bool × Nat) := [
    (false, true, 28),
    (false, true, 0),
    (false, false, 64),
    (true, true, 28),
    (true, true, 1024),
    (true, false, 128)
  ]
  cases.map fun (auth, echRej, buf) =>
    let res := finalizeClientEch echRej buf
    "    {\"server_authenticated\": " ++ bstr auth ++
    ", \"allow_kx_hint\": " ++ bstr (allowKxHintCache auth) ++
    ", \"ech_rejected\": " ++ bstr echRej ++
    ", \"buffered_bytes\": " ++ toString buf ++
    ", \"flushed_to_outer\": " ++ toString res.1 ++
    ", \"ech_alert_sent\": " ++ bstr res.2 ++ "}"

private def emitBrotliZlibVectors : List String :=
  let cases : List (Nat × Nat × Nat × Nat × Nat) := [
    (10, 64, 15, 32, 64),
    (16, 4096, 15, 100, 4096),
    (22, 65536, 15, 512, 65536),
    (24, 65536, 15, 512, 65536),
    (25, 64, 15, 32, 64),
    (26, 16, 15, 16, 16),
    (30, 65536, 15, 64, 65536),
    (22, 65537, 15, 64, 65537),
    (9, 64, 16, 32, 64),
    (22, 64, 15, 32, 63)
  ]
  cases.map fun (lgwin, outLen, zwin, tin, tout) =>
    "    {\"lgwin\": " ++ toString lgwin ++
    ", \"out_len\": " ++ toString outLen ++
    ", \"brotli_strict_ok\": " ++ bstr (acceptBrotliStrictDecompress lgwin outLen) ++
    ", \"zlib_window_bits\": " ++ toString zwin ++
    ", \"zlib_total_in\": " ++ toString tin ++
    ", \"zlib_total_out\": " ++ toString tout ++
    ", \"zlib_ok\": " ++ bstr (acceptZlibCertDecompress zwin outLen tin tin tout) ++ "}"

private def emitCompleteIoVectors : List String :=
  let cases : List (Bool × Bool × Nat) := [
    (true, true, 1),
    (true, false, 10),
    (false, true, 5),
    (false, false, 0),
    (false, false, 1),
    (false, false, 8)
  ]
  cases.map fun (eof, alert, buf) =>
    let step := completeIoStep eof alert buf
    let st0 : CompleteIoState := ⟨eof, alert, buf, false⟩
    let rank0 := completeIoRank st0
    let stEnd := runCompleteIo rank0 st0
    "    {\"eof\": " ++ bstr eof ++
    ", \"alert_or_closed\": " ++ bstr alert ++
    ", \"buffered_bytes\": " ++ toString buf ++
    ", \"step_halted\": " ++ bstr step.1 ++
    ", \"step_remaining\": " ++ toString step.2 ++
    ", \"rank\": " ++ toString rank0 ++
    ", \"terminated_within_rank\": " ++ bstr stEnd.halted ++ "}"

private def emitDebugNonInterferenceVectors : List String :=
  let cases : List (Nat × Nat × Nat × List Nat × List Nat) := [
    (32, 1700000000, 3600, [0xa5, 0xa5, 0xa5, 0xa5], [0x5a, 0x5a, 0x5a, 0x5a]),
    (64, 1750000000, 7200, [0x00, 0x11, 0x22, 0x33], [0xff, 0xee, 0xdd, 0xcc]),
    (128, 1760000000, 604800, [0xde, 0xad, 0xbe, 0xef], [0xca, 0xfe, 0xba, 0xbe]),
    (48, 1770000000, 86400, [0x12, 0x34, 0x56, 0x78], [0x9a, 0xbc, 0xde, 0xf0])
  ]
  cases.map fun (tlen, ep, life, s1, s2) =>
    let pub : ClientSessionPublic := ⟨tlen, ep, life⟩
    let d1 := formatClientCommonDebug pub s1
    let d2 := formatClientCommonDebug pub s2
    let spub : ServerSessionPublic := ⟨0x0304, 0x1301, false, ep, 0x12345678⟩
    let sd1 := formatServerSessionDebug spub s1
    let sd2 := formatServerSessionDebug spub s2
    "    {\"ticket_len\": " ++ toString tlen ++
    ", \"epoch\": " ++ toString ep ++
    ", \"lifetime_secs\": " ++ toString life ++
    ", \"client_debug_equal\": " ++ bstr (d1 == d2) ++
    ", \"server_debug_equal\": " ++ bstr (sd1 == sd2) ++ "}"

private def emitAeadSeqVectors : List String :=
  let cases : List (UInt64 × UInt64 × UInt64) := [
    (0, 1, 2),
    (0, 2, 2),
    (0, 3, 2),
    (1, 1, 2),
    (1, 2, 2),
    (8, 1, 10),
    (8, 2, 10),
    (8, 3, 10),
    (SEQ_SOFT_LIMIT - 2, 2, SEQ_SOFT_LIMIT),
    (SEQ_SOFT_LIMIT - 2, 3, SEQ_SOFT_LIMIT)
  ]
  cases.map fun (seq, nf, lim) =>
    let actLast := preEncryptAction seq lim (nf - 1)
    let ok := preCheckFragmentedWrite seq nf lim
    let allOk := checkAllFragsWithinLimit seq nf lim
    "    {\"write_seq\": " ++ toString seq.toNat ++
    ", \"n_frags\": " ++ toString nf.toNat ++
    ", \"limit\": " ++ toString lim.toNat ++
    ", \"pre_encrypt_last\": \"" ++ actionStr actLast ++ "\"" ++
    ", \"pre_check_ok\": " ++ bstr ok ++
    ", \"check_all_ok\": " ++ bstr allOk ++ "}"

private def emitPostHrrVectors : List String :=
  -- (hrrSent, ver, cs1, cs2, sniMatch, ch2EarlyData, ch1PskWithdrawn)
  let cases : List (Bool × Nat × Nat × Nat × Bool × Bool × Bool) := [
    (true, 0x0304, 0x1301, 0x1301, true, false, false),
    (true, 0x0304, 0x1301, 0x1301, true, false, true),
    (true, 0x0303, 0x1301, 0x1301, true, false, false),
    (true, 0x0304, 0x1301, 0x1302, true, false, false),
    (true, 0x0304, 0x1301, 0x1301, false, false, false),
    (true, 0x0304, 0x1301, 0x1301, true, true, false),
    (false, 0x0303, 0x009c, 0x009c, true, false, false)
  ]
  cases.map fun (hrr, ver, cs1, cs2, sniMatch, ch2Ed, pskWithdrawn) =>
    "    {\"hrr_sent\": " ++ bstr hrr ++
    ", \"version\": " ++ toString ver ++
    ", \"ch1_suite\": " ++ toString cs1 ++
    ", \"ch2_suite\": " ++ toString cs2 ++
    ", \"sni_match\": " ++ bstr sniMatch ++
    ", \"ch2_early_data\": " ++ bstr ch2Ed ++
    ", \"ch1_psk_withdrawn\": " ++ bstr pskWithdrawn ++
    ", \"valid\": " ++ bstr (validatePostHrrClientHello hrr ver cs1 cs2 sniMatch ch2Ed) ++ "}"

private def emitCcsEarlyDataVectors : List String :=
  let cases : List (Nat × Bool × Nat × Bool) := [
    (0, true, 0, true),
    (1, true, 0, true),
    (2, true, 0, true),
    (0, true, 1, true),
    (1, true, 1, true),
    (0, false, 0, true),
    (0, true, 0, false)
  ]
  cases.map fun (lvl, req, pidx, mm) =>
    "    {\"enc_level\": " ++ toString lvl ++
    ", \"ccs_accepted\": " ++ bstr (acceptCcsAtLevel lvl) ++
    ", \"early_data_requested\": " ++ bstr req ++
    ", \"psk_index\": " ++ toString pidx ++
    ", \"meta_match\": " ++ bstr mm ++
    ", \"early_data_accepted\": " ++ bstr (acceptEarlyDataTls13 req pidx mm) ++ "}"

def buildGoldenVectorsJson : String :=
  let v1 := emitRecordBoundaryVectors
  let v2 := emitQuicSpaceVectors
  let v3 := emitKxEchVectors
  let v4 := emitBrotliZlibVectors
  let v5 := emitCompleteIoVectors
  let v6 := emitDebugNonInterferenceVectors
  let v7 := emitAeadSeqVectors
  let v8 := emitPostHrrVectors
  let v9 := emitCcsEarlyDataVectors
  let total := v1.length + v2.length + v3.length + v4.length + v5.length +
               v6.length + v7.length + v8.length + v9.length
  "{\n" ++
  "  \"schema_version\": \"rustls-codecert-golden-vectors-v1\",\n" ++
  "  \"upstream_tag\": \"v/0.23.49\",\n" ++
  "  \"upstream_commit\": \"b2228364e2f5165f81be82d9d1e8f871a22cf190\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"total_vectors\": " ++ toString total ++ ",\n" ++
  "  \"record_boundary_vectors\": [\n" ++ joinComma v1 ++ "\n  ],\n" ++
  "  \"quic_space_vectors\": [\n" ++ joinComma v2 ++ "\n  ],\n" ++
  "  \"kx_ech_vectors\": [\n" ++ joinComma v3 ++ "\n  ],\n" ++
  "  \"brotli_zlib_vectors\": [\n" ++ joinComma v4 ++ "\n  ],\n" ++
  "  \"complete_io_vectors\": [\n" ++ joinComma v5 ++ "\n  ],\n" ++
  "  \"debug_noninterference_vectors\": [\n" ++ joinComma v6 ++ "\n  ],\n" ++
  "  \"aead_seq_vectors\": [\n" ++ joinComma v7 ++ "\n  ],\n" ++
  "  \"post_hrr_vectors\": [\n" ++ joinComma v8 ++ "\n  ],\n" ++
  "  \"ccs_early_data_vectors\": [\n" ++ joinComma v9 ++ "\n  ]\n" ++
  "}\n"

def main : IO Unit := do
  let outPath : System.FilePath := "../artifacts/golden_vectors.json"
  IO.FS.writeFile outPath buildGoldenVectorsJson
  IO.println s!"Wrote {outPath} cleanly."
