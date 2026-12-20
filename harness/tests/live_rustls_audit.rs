#![forbid(unsafe_code)]

//! Defensive-Only Live Sibling-Surface Parity Audit for `rustls v/0.23.49`
//! (`b2228364e2f5165f81be82d9d1e8f871a22cf190`).
//!
//! Audits three live sibling surfaces:
//! 1. `conn/unbuffered.rs` (`WriteTraffic::encrypt` fragmented-write record-limit & TLS 1.3
//!    `KeyUpdate` refresh parity against `conn.rs`).
//! 2. `compress.rs` (`ZLIB_DECOMPRESSOR` / `zlib-rs` pre-auth window cap & exact-length checks
//!    against `BROTLI_DECOMPRESSOR`).
//! 3. `quic.rs` + `Tls13ClientSessionValue` (`read_hs_in_space` cross-space alignment & `Debug`
//!    secret redaction parity).

use std::sync::Arc;

use rustls::client::UnbufferedClientConnection;
use rustls::compress::{CompressionLevel, ZLIB_COMPRESSOR, ZLIB_DECOMPRESSOR};
use rustls::pki_types::ServerName;
use rustls::quic;
use rustls::server::UnbufferedServerConnection;
use rustls::unbuffered::{ConnectionState, EncryptError, UnbufferedStatus};
use rustls::{ContentType, Error, PeerMisbehaved};
use rustls_codecert_harness::{
    RecordingSessionStore, do_handshake, full_provider, inspect_det_tls13_record_body,
    limit2_provider, make_client_config, make_server_config, parse_tls_records, transfer_s2c,
};

fn drive_unbuffered_handshake(
    client: &mut UnbufferedClientConnection,
    server: &mut UnbufferedServerConnection,
) {
    let mut c2s = Vec::new();
    let mut s2c = Vec::new();
    for _ in 0..32 {
        let mut progress = false;

        // Advance client
        loop {
            let UnbufferedStatus { discard, state } = client.process_tls_records(&mut s2c);
            let st = state.expect("client unbuffered handshake ok");
            let mut break_inner = false;
            match st {
                ConnectionState::EncodeTlsData(mut enc) => {
                    let mut out = vec![0u8; 16384];
                    let n = enc.encode(&mut out).unwrap();
                    c2s.extend_from_slice(&out[..n]);
                    progress = true;
                }
                ConnectionState::TransmitTlsData(tx) => {
                    tx.done();
                    progress = true;
                }
                ConnectionState::BlockedHandshake { .. }
                | ConnectionState::WriteTraffic(_)
                | ConnectionState::ReadTraffic(_) => {
                    break_inner = true;
                }
                other => panic!("unexpected client unbuffered state: {other:?}"),
            }
            if discard > 0 {
                s2c.drain(..discard);
                progress = true;
            }
            if break_inner {
                break;
            }
        }

        // Advance server
        loop {
            let UnbufferedStatus { discard, state } = server.process_tls_records(&mut c2s);
            let st = state.expect("server unbuffered handshake ok");
            let mut break_inner = false;
            match st {
                ConnectionState::EncodeTlsData(mut enc) => {
                    let mut out = vec![0u8; 16384];
                    let n = enc.encode(&mut out).unwrap();
                    s2c.extend_from_slice(&out[..n]);
                    progress = true;
                }
                ConnectionState::TransmitTlsData(tx) => {
                    tx.done();
                    progress = true;
                }
                ConnectionState::BlockedHandshake { .. }
                | ConnectionState::WriteTraffic(_)
                | ConnectionState::ReadTraffic(_) => {
                    break_inner = true;
                }
                other => panic!("unexpected server unbuffered state: {other:?}"),
            }
            if discard > 0 {
                c2s.drain(..discard);
                progress = true;
            }
            if break_inner {
                break;
            }
        }

        if !client.is_handshaking() && !server.is_handshaking() {
            break;
        }
        assert!(progress, "unbuffered handshake stalled");
    }
    assert!(!client.is_handshaking());
    assert!(!server.is_handshaking());
}

/// Live Audit #1 (`conn/unbuffered.rs`):
/// Verify TLS 1.2 `WriteTraffic::encrypt` rejects fragmented writes crossing `confidentiality_limit`
/// with `EncryptError::EncryptExhausted` AND TLS 1.3 `WriteTraffic::encrypt` automatically triggers
/// `KeyUpdate` refresh when `write_seq > 0` before exceeding `confidentiality_limit`.
#[test]
fn test_live_audit_01_unbuffered_record_limit_and_key_update_parity() {
    // Part A: TLS 1.2 fragmented write crossing confidentiality_limit=2 MUST fail with EncryptExhausted
    let mut ccfg12 = make_client_config(limit2_provider(), &[&rustls::version::TLS12], true, None);
    ccfg12.max_fragment_size = Some(64);
    let scfg12 = Arc::new(make_server_config(limit2_provider(), &[&rustls::version::TLS12]));
    let mut client12 = UnbufferedClientConnection::new(
        Arc::new(ccfg12),
        ServerName::try_from("unbuf12.example.com").unwrap(),
    )
    .unwrap();
    let mut server12 = UnbufferedServerConnection::new(scfg12).unwrap();
    drive_unbuffered_handshake(&mut client12, &mut server12);

    let mut empty = Vec::new();
    let UnbufferedStatus { state, .. } = client12.process_tls_records(&mut empty);
    match state.unwrap() {
        ConnectionState::WriteTraffic(mut wt) => {
            let mut out = vec![0u8; 4096];
            let err = wt.encrypt(&[0xBBu8; 200], &mut out).unwrap_err();
            assert!(
                matches!(err, EncryptError::EncryptExhausted),
                "expected EncryptExhausted on TLS 1.2 over-limit unbuffered write, got {err:?}"
            );
        }
        other => panic!("expected WriteTraffic, got {other:?}"),
    }

    // Part B: TLS 1.3 unbuffered `WriteTraffic::encrypt` with confidentiality_limit=2
    // sends record 0 (`write_seq = 0 -> 1`), then on record 1 (`write_seq = 1 > 0`, `1 + 1 >= 2`)
    // automatically refreshes traffic keys (`request_key_update_for` + `maybe_refresh_traffic_keys`)!
    let mut ccfg13 = make_client_config(limit2_provider(), &[&rustls::version::TLS13], true, None);
    ccfg13.max_fragment_size = Some(64);
    let scfg13 = Arc::new(make_server_config(limit2_provider(), &[&rustls::version::TLS13]));
    let mut client13 = UnbufferedClientConnection::new(
        Arc::new(ccfg13),
        ServerName::try_from("unbuf13.example.com").unwrap(),
    )
    .unwrap();
    let mut server13 = UnbufferedServerConnection::new(scfg13).unwrap();
    drive_unbuffered_handshake(&mut client13, &mut server13);

    let mut empty13 = Vec::new();
    let UnbufferedStatus { state, .. } = client13.process_tls_records(&mut empty13);
    match state.unwrap() {
        ConnectionState::WriteTraffic(mut wt) => {
            // Encrypt identical 12-byte plaintexts so record counts/types cannot be confounded by length!
            let payload = b"record-data!";
            let mut out1 = vec![0u8; 4096];
            let n1 = wt.encrypt(payload, &mut out1).unwrap();
            let recs1 = parse_tls_records(&out1[..n1]);
            assert_eq!(recs1.len(), 1, "first write must emit exactly 1 TLS record");
            let (p1, t1, seq1) = inspect_det_tls13_record_body(&recs1[0].2)
                .expect("valid DetTls13Cipher record 1");
            assert_eq!(t1, u8::from(ContentType::ApplicationData));
            assert_eq!(p1, payload);
            assert_eq!(seq1, 0, "first TLS 1.3 app-data record must use seq=0");

            let mut out2 = vec![0u8; 4096];
            // write_seq == 1 > 0 and 1 + 1 >= confidentiality_limit (2): triggers KeyUpdate + epoch reset!
            let n2 = wt.encrypt(payload, &mut out2).unwrap();
            let recs2 = parse_tls_records(&out2[..n2]);
            assert_eq!(
                recs2.len(),
                2,
                "second write crossing limit=2 must emit 2 records (KeyUpdate + ApplicationData)"
            );
            let (ku_plain, ku_typ, ku_seq) = inspect_det_tls13_record_body(&recs2[0].2)
                .expect("valid DetTls13Cipher KeyUpdate record");
            assert_eq!(ku_typ, u8::from(ContentType::Handshake));
            assert_eq!(ku_plain.first().copied(), Some(0x18), "expected HandshakeType::KeyUpdate (0x18)");
            assert_eq!(ku_seq, 1, "KeyUpdate record must be encrypted under old epoch seq=1");

            let (p2, t2, seq2) = inspect_det_tls13_record_body(&recs2[1].2)
                .expect("valid DetTls13Cipher post-KeyUpdate ApplicationData record");
            assert_eq!(t2, u8::from(ContentType::ApplicationData));
            assert_eq!(p2, payload);
            assert_eq!(seq2, 0, "post-KeyUpdate ApplicationData must reset write_seq to 0");
        }
        other => panic!("expected WriteTraffic, got {other:?}"),
    }
}

/// Live Audit #2 (`compress.rs` `zlib-rs`):
/// Verify `ZLIB_DECOMPRESSOR` enforces exact `total_in` / `total_out` checks, rejects invalid
/// CMF window bits (`CINFO > 7`, i.e., window > 32 KiB / `ZLIB_WINDOW_BITS = 15`), rejects
/// trailing garbage, and rejects output-size under-declaration.
#[test]
fn test_live_audit_02_zlib_preauth_bounds_parity() {
    let payload = b"rustls-codecert-zlib-certificate-chain-payload".to_vec();
    let compressed = ZLIB_COMPRESSOR
        .compress(payload.clone(), CompressionLevel::Interactive)
        .unwrap();

    // 1. Exact roundtrip succeeds
    let mut out = vec![0u8; payload.len()];
    ZLIB_DECOMPRESSOR.decompress(&compressed, &mut out).unwrap();
    assert_eq!(out, payload);

    // 2. Trailing byte after valid zlib stream MUST be rejected (`total_in != input.len()`)
    let mut trailing = compressed.clone();
    trailing.push(0x00);
    assert!(ZLIB_DECOMPRESSOR.decompress(&trailing, &mut out).is_err());

    // 3. Oversized declared output buffer MUST be rejected (`total_out != output.len()`)
    let mut oversized_out = vec![0u8; payload.len() + 1];
    assert!(ZLIB_DECOMPRESSOR.decompress(&compressed, &mut oversized_out).is_err());

    // 4. Undersized declared output buffer MUST be rejected (prevents silent truncation)
    let mut undersized_out = vec![0u8; payload.len() - 1];
    assert!(ZLIB_DECOMPRESSOR.decompress(&compressed, &mut undersized_out).is_err());

    // 5. Invalid CMF byte declaring CINFO=8 (window > 32 KiB / ZLIB_WINDOW_BITS=15) MUST fail
    let mut bad_cmf = compressed.clone();
    bad_cmf[0] = 0x88; // CINFO=8 (64 KiB, illegal in RFC 1950), CM=8 (deflate)
    // Recompute FCHECK so header checksum passes if only checksum were checked
    let fcheck = (31 - ((u16::from(bad_cmf[0]) * 256 + u16::from(bad_cmf[1] & 0xE0)) % 31)) % 31;
    bad_cmf[1] = (bad_cmf[1] & 0xE0) | (fcheck as u8);
    assert!(ZLIB_DECOMPRESSOR.decompress(&bad_cmf, &mut out).is_err());
}

/// Live Audit #3 (`quic.rs` + `Tls13ClientSessionValue`):
/// Verify `quic::Connection::read_hs_in_space` enforces encryption-level handshake alignment
/// across QUIC packet-number spaces AND `quic::{Client,Server}Connection` +
/// `Tls13ClientSessionValue` redact secrets in `fmt::Debug`.
#[test]
fn test_live_audit_03_quic_alignment_and_debug_redaction_parity() {
    let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
    let ccfg = Arc::new(make_client_config(
        full_provider(),
        &[&rustls::version::TLS13],
        true,
        None,
    ));

    let qclient = quic::ClientConnection::new(
        ccfg,
        quic::Version::V1,
        ServerName::try_from("quic.example.com").unwrap(),
        vec![0x01, 0x02],
    )
    .unwrap();
    let mut qserver =
        quic::ServerConnection::new(scfg, quic::Version::V1, vec![0x03, 0x04]).unwrap();

    // 1. QUIC connection Debug impls emit strictly struct name (zero secret fields)
    assert_eq!(format!("{qclient:?}"), "quic::ClientConnection");
    assert_eq!(format!("{qserver:?}"), "quic::ServerConnection");

    // 2. Partial handshake fragment in Initial space followed by space transition to Handshake
    // MUST fail with KeyEpochWithPendingFragment!
    let incomplete_ch = [0x01u8, 0x00, 0x00, 0x40, 0x03, 0x03, 0x11, 0x22];
    qserver
        .read_hs_in_space(&incomplete_ch, quic::Space::Initial)
        .unwrap();
    let err = qserver
        .read_hs_in_space(&[0x00, 0x00], quic::Space::Handshake)
        .unwrap_err();
    assert_eq!(
        err,
        Error::PeerMisbehaved(PeerMisbehaved::KeyEpochWithPendingFragment)
    );

    // 3. Tls13ClientSessionValue Debug omits secret across QUIC-parameterized sessions too
    let store = Arc::new(RecordingSessionStore::default());
    let ccfg2 = Arc::new(make_client_config(
        full_provider(),
        &[&rustls::version::TLS13],
        true,
        Some(store.clone()),
    ));
    let scfg2 = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
    let mut c = rustls::ClientConnection::new(
        ccfg2,
        ServerName::try_from("quic-debug.example.com").unwrap(),
    )
    .unwrap();
    let mut s = rustls::ServerConnection::new(scfg2).unwrap();
    do_handshake(&mut c, &mut s);
    transfer_s2c(&mut s, &mut c);
    c.process_new_packets().unwrap();
    let mut ticket = store.tls13_tickets.lock().unwrap().pop().unwrap();
    ticket.set_quic_params(b"transport-params-v1");
    let dbg = format!("{ticket:?}");
    assert!(!dbg.contains("secret:"), "Tls13ClientSessionValue leaked secret: {dbg}");
    assert!(dbg.contains("quic_params"), "expected public quic_params field in Debug");
}
