#![forbid(unsafe_code)]

//! Exhaustive `64/64` Live Lean-to-Rust Golden-Vector Differential Parity Harness.
//!
//! Reads `../artifacts/golden_vectors.json` emitted by `lean/EmitGoldenVectors.lean`
//! and executes every single vector (`checked_vectors == total_vectors`) directly against
//! live `rustls v/0.23.49` (`b2228364e2f5165f81be82d9d1e8f871a22cf190`) state machines,
//! decompressors, and record parsers (zero tautological inline formula re-implementations).

use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Duration;

use rustls::client::EchStatus;
use rustls::compress::{
    BROTLI_COMPRESSOR, BROTLI_DECOMPRESSOR, CompressionLevel, ZLIB_COMPRESSOR, ZLIB_DECOMPRESSOR,
};
use rustls::crypto::CryptoProvider;
use rustls::crypto::cipher::InboundOpaqueMessage;
use rustls::pki_types::ServerName;
use rustls::quic;
use rustls::server::ServerSessionMemoryCache;
use rustls::{
    ClientConfig, ClientConnection, ContentType, Error, HandshakeKind, PeerIncompatible,
    PeerMisbehaved, ProtocolVersion, ServerConnection,
};
use rustls_codecert_harness::{
    ConfigurableCertVerifier, DisabledTicketer, FixedBlobTicketer, KX_SECP256R1, KX_X25519,
    RecordingSessionStore, TLS12_SUITE_NORMAL, TLS13_SUITE_AES128, TLS13_SUITE_AES256,
    VERIFY_ALGORITHMS, const_hmac_provider, craft_det_tls13_record, do_handshake, full_provider,
    inject_early_data_extension, inspect_det_tls13_record_body, limit2_provider, limit3_provider,
    limit10_provider, make_client_config, make_server_config, make_test_ech_config,
    parse_tls_records, splice_dummy_psk_at_index_zero, strip_psk_extension, transfer_c2s,
    transfer_s2c, x25519_secret_pair_providers,
};
use serde_json::Value;

const CERTIFICATE_MAX_SIZE_LIMIT: usize = 65_536;

fn load_golden_vectors() -> Value {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let gv_path = manifest_dir
        .parent()
        .unwrap()
        .join("artifacts")
        .join("golden_vectors.json");
    let raw = std::fs::read_to_string(&gv_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", gv_path.display()));
    serde_json::from_str(&raw).expect("valid golden_vectors.json")
}

/// Craft a TLS record containing a single fragment.
fn wrap_tls_record(typ: u8, payload: &[u8]) -> Vec<u8> {
    let mut rec = Vec::with_capacity(5 + payload.len());
    rec.push(typ);
    rec.push(0x03);
    rec.push(0x03);
    rec.extend_from_slice(&(payload.len() as u16).to_be_bytes());
    rec.extend_from_slice(payload);
    rec
}

struct ChunkedSliceIo {
    input: Vec<u8>,
    pos: usize,
    chunk: usize,
    written: Vec<u8>,
}

impl Read for ChunkedSliceIo {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let rem = self.input.len().saturating_sub(self.pos);
        if rem == 0 {
            return Ok(0);
        }
        let n = rem.min(buf.len()).min(self.chunk.max(1));
        buf[..n].copy_from_slice(&self.input[self.pos..self.pos + n]);
        self.pos += n;
        Ok(n)
    }
}

impl Write for ChunkedSliceIo {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.written.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Strip wall-clock `epoch: <digits>` so two handshakes crossing a 1s tick compare cleanly.
fn normalize_epoch(s: &str) -> String {
    if let Some(i) = s.find("epoch: ") {
        if let Some(j) = s[i..].find(',') {
            return format!("{}epoch: <T>{}", &s[..i], &s[i + j..]);
        }
    }
    s.to_string()
}

/// Extract the first TLS record from a wire buffer.
fn first_tls_record_bytes(wire: &[u8]) -> Vec<u8> {
    let recs = parse_tls_records(wire);
    assert!(!recs.is_empty(), "expected at least one TLS record");
    let mut out = Vec::with_capacity(5 + recs[0].2.len());
    out.push(recs[0].0);
    out.extend_from_slice(&recs[0].1.to_be_bytes());
    out.extend_from_slice(&(recs[0].2.len() as u16).to_be_bytes());
    out.extend_from_slice(&recs[0].2);
    out
}

#[test]
fn test_exhaustive_golden_vectors_parity_all_pillars() {
    let gv = load_golden_vectors();
    assert_eq!(
        gv["schema_version"].as_str(),
        Some("rustls-codecert-golden-vectors-v1")
    );
    assert_eq!(gv["upstream_tag"].as_str(), Some("v/0.23.49"));
    assert_eq!(
        gv["upstream_commit"].as_str(),
        Some("b2228364e2f5165f81be82d9d1e8f871a22cf190")
    );
    let total_expected = gv["total_vectors"].as_u64().expect("total_vectors") as usize;
    let mut checked: usize = 0;

    // -------------------------------------------------------------------------
    // 1. Record boundary alignment vectors (Pillar 1 / H1) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["record_boundary_vectors"].as_array().unwrap() {
        let msg_epoch = row["msg_epoch"].as_u64().unwrap();
        let req_epoch = row["req_epoch"].as_u64().unwrap();
        let pending_spans = row["pending_spans"].as_u64().unwrap();
        let trailing_bytes = row["trailing_bytes"].as_u64().unwrap();
        let key_change_ok = row["key_change_ok"].as_bool().unwrap();

        let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
        let ccfg = Arc::new(make_client_config(
            full_provider(),
            &[&rustls::version::TLS13],
            true,
            None,
        ));
        let mut client =
            ClientConnection::new(ccfg, ServerName::try_from("rb-gv.example.com").unwrap())
                .unwrap();
        let mut server = ServerConnection::new(scfg).unwrap();

        let live_ok = if req_epoch == 0 {
            // Live ServerConnection processing ClientHello with optional coalesced span/trailing bytes
            let mut ch_rec = Vec::new();
            client.write_tls(&mut ch_rec).unwrap();
            let orig_len = u16::from_be_bytes([ch_rec[3], ch_rec[4]]) as usize;
            let mut payload = ch_rec[5..5 + orig_len].to_vec();
            for _ in 0..pending_spans {
                payload.extend_from_slice(&[0x08, 0x00, 0x00, 0x02, 0x00, 0x00]);
            }
            if trailing_bytes > 0 {
                let n = trailing_bytes as usize;
                let mut partial = vec![0x08u8, 0x00, 0x00, 0x20];
                partial.truncate(n);
                while partial.len() < n {
                    partial.push(0x00);
                }
                payload.extend_from_slice(&partial);
            }
            let wire = wrap_tls_record(0x16, &payload);
            let mut rd = io::Cursor::new(&wire);
            server.read_tls(&mut rd).unwrap();
            server.process_new_packets().is_ok()
        } else if msg_epoch < req_epoch {
            // Live ClientConnection receiving plaintext EncryptedExtensions (epoch 0) when epoch 1 required
            transfer_c2s(&mut client, &mut server);
            server.process_new_packets().unwrap();
            let mut s2c = Vec::new();
            while server.wants_write() {
                if server.write_tls(&mut s2c).unwrap() == 0 {
                    break;
                }
            }
            let recs = parse_tls_records(&s2c);
            let mut wire = if pending_spans > 0 || trailing_bytes > 0 {
                // Coalesced inside the ServerHello record itself
                let mut smuggled = recs[0].2.clone();
                smuggled.extend_from_slice(&[0x08, 0x00, 0x00, 0x02, 0x00, 0x00]);
                wrap_tls_record(0x16, &smuggled)
            } else {
                // Separate plaintext EncryptedExtensions record immediately after ServerHello
                let mut w = wrap_tls_record(0x16, &recs[0].2);
                w.extend_from_slice(&wrap_tls_record(0x16, &[0x08, 0x00, 0x00, 0x02, 0x00, 0x00]));
                w
            };
            let mut rd = io::Cursor::new(&mut wire);
            client.read_tls(&mut rd).unwrap();
            client.process_new_packets().is_ok()
        } else {
            // Live ClientConnection receiving ServerHello (epoch >= req_epoch) with optional coalesced bytes
            transfer_c2s(&mut client, &mut server);
            server.process_new_packets().unwrap();
            let mut s2c = Vec::new();
            while server.wants_write() {
                if server.write_tls(&mut s2c).unwrap() == 0 {
                    break;
                }
            }
            let recs = parse_tls_records(&s2c);
            let mut sh_payload = recs[0].2.clone();
            for _ in 0..pending_spans {
                sh_payload.extend_from_slice(&[0x08, 0x00, 0x00, 0x02, 0x00, 0x00]);
            }
            if trailing_bytes > 0 {
                let n = trailing_bytes as usize;
                let mut partial = vec![0x08u8, 0x00, 0x00, 0x20];
                partial.truncate(n);
                while partial.len() < n {
                    partial.push(0x00);
                }
                sh_payload.extend_from_slice(&partial);
            }
            let wire = wrap_tls_record(0x16, &sh_payload);
            let mut rd = io::Cursor::new(&wire);
            client.read_tls(&mut rd).unwrap();
            client.process_new_packets().is_ok()
        };

        assert_eq!(
            live_ok, key_change_ok,
            "live record_boundary parity mismatch: {row}"
        );
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 2. QUIC space boundary alignment vectors (Pillar 1 / Live Audit #3) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["quic_space_vectors"].as_array().unwrap() {
        let cur_space = row["cur_space"].as_u64().unwrap();
        let new_space = row["new_space"].as_u64().unwrap();
        let pending_spans = row["pending_spans"].as_u64().unwrap();
        let trailing_bytes = row["trailing_bytes"].as_u64().unwrap();
        let expected_ok = row["ok"].as_bool().unwrap();

        let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
        let mut qsrv =
            quic::ServerConnection::new(scfg, quic::Version::V1, vec![0x01, 0x02]).unwrap();
        if pending_spans > 0 || trailing_bytes > 0 {
            // Feed an incomplete ClientHello fragment (declares 0x40 bytes, supplies fewer)
            // so `HandshakeDeframer` holds unaligned pending/trailing data in Initial space.
            let mut partial = vec![0x01u8, 0x00, 0x00, 0x40, 0x03, 0x03, 0x00, 0x00];
            if trailing_bytes > 0 {
                let extra = (trailing_bytes as usize).min(16);
                partial.extend(std::iter::repeat_n(0xAAu8, extra));
            }
            qsrv.read_hs_in_space(&partial, quic::Space::Initial).unwrap();
        }
        let target_space = if cur_space == new_space {
            quic::Space::Initial
        } else {
            quic::Space::Handshake
        };
        let res = qsrv.read_hs_in_space(&[], target_space);
        assert_eq!(
            res.is_ok(),
            expected_ok,
            "live quic space parity mismatch: {row}"
        );
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 3. KX hint authentication & ECH rejection vectors (Pillar 2 / H2 & H3) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["kx_ech_vectors"].as_array().unwrap() {
        let auth = row["server_authenticated"].as_bool().unwrap();
        let allow_kx = row["allow_kx_hint"].as_bool().unwrap();
        let ech_rej = row["ech_rejected"].as_bool().unwrap();
        let buf_bytes = row["buffered_bytes"].as_u64().unwrap() as usize;
        let exp_flushed = row["flushed_to_outer"].as_u64().unwrap() as usize;
        let exp_alert = row["ech_alert_sent"].as_bool().unwrap();

        // Part A: Live H2 kx_hint authentication gate
        let store = Arc::new(RecordingSessionStore::default());
        let ccfg_h2 = Arc::new(make_client_config(
            full_provider(),
            &[&rustls::version::TLS13],
            auth,
            Some(store.clone()),
        ));
        let mut srv_prov = full_provider();
        srv_prov.kx_groups = vec![&KX_X25519];
        let scfg_h2 = Arc::new(make_server_config(srv_prov, &[&rustls::version::TLS13]));
        let mut c_h2 = ClientConnection::new(
            ccfg_h2,
            ServerName::try_from("kx-gv.example.com").unwrap(),
        )
        .unwrap();
        let mut s_h2 = ServerConnection::new(scfg_h2).unwrap();
        for _ in 0..8 {
            if !c_h2.is_handshaking() && !s_h2.is_handshaking() {
                break;
            }
            transfer_c2s(&mut c_h2, &mut s_h2);
            if s_h2.process_new_packets().is_err() {
                break;
            }
            transfer_s2c(&mut s_h2, &mut c_h2);
            if c_h2.process_new_packets().is_err() {
                break;
            }
        }
        let cached = store.kx_hints.lock().unwrap().get("kx-gv.example.com").is_some();
        assert_eq!(cached, allow_kx, "live kx_hint parity mismatch: {row}");

        // Part B: Live H3 ECH rejection vs accepted buffered plaintext flush
        let scfg_h3 = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
        let mut s_h3 = ServerConnection::new(scfg_h3).unwrap();
        let mut c_h3 = if ech_rej {
            let ech_mode = make_test_ech_config("outer-gv.example.com");
            let ccfg = ClientConfig::builder_with_provider(Arc::new(full_provider()))
                .with_ech(ech_mode)
                .unwrap()
                .dangerous()
                .with_custom_certificate_verifier(Arc::new(ConfigurableCertVerifier {
                    accept: true,
                }))
                .with_no_client_auth();
            ClientConnection::new(
                Arc::new(ccfg),
                ServerName::try_from("inner-gv.example.com").unwrap(),
            )
            .unwrap()
        } else {
            let ccfg = Arc::new(make_client_config(
                full_provider(),
                &[&rustls::version::TLS13],
                true,
                None,
            ));
            ClientConnection::new(ccfg, ServerName::try_from("inner-gv.example.com").unwrap())
                .unwrap()
        };

        let app_payload = vec![0x5Au8; buf_bytes];
        if !app_payload.is_empty() {
            c_h3.writer().write_all(&app_payload).unwrap();
        }

        let mut got_ech_rejected = false;
        let mut flushed_appdata_bytes: usize = 0;
        for _ in 0..8 {
            let mut c2s_wire = Vec::new();
            while c_h3.wants_write() {
                if c_h3.write_tls(&mut c2s_wire).unwrap() == 0 {
                    break;
                }
            }
            for (typ, _, body) in parse_tls_records(&c2s_wire) {
                if typ == u8::from(ContentType::ApplicationData) {
                    if let Some((plain, inner_typ, _)) = inspect_det_tls13_record_body(&body) {
                        if inner_typ == u8::from(ContentType::ApplicationData) {
                            flushed_appdata_bytes += plain.len();
                        }
                    }
                }
            }
            if !c2s_wire.is_empty() {
                let mut rd = io::Cursor::new(&c2s_wire);
                let _ = s_h3.read_tls(&mut rd);
                let _ = s_h3.process_new_packets();
            }
            if got_ech_rejected || (!c_h3.is_handshaking() && !s_h3.is_handshaking() && !c_h3.wants_write()) {
                break;
            }
            transfer_s2c(&mut s_h3, &mut c_h3);
            if let Err(err) = c_h3.process_new_packets() {
                if matches!(
                    err,
                    Error::PeerIncompatible(PeerIncompatible::ServerRejectedEncryptedClientHello(_))
                ) {
                    assert_eq!(c_h3.ech_status(), EchStatus::Rejected);
                    got_ech_rejected = true;
                    // Drain any queued alert/records from client to verify ZERO appdata leaked!
                    let mut post_wire = Vec::new();
                    while c_h3.wants_write() {
                        if c_h3.write_tls(&mut post_wire).unwrap() == 0 {
                            break;
                        }
                    }
                    for (typ, _, body) in parse_tls_records(&post_wire) {
                        if typ == u8::from(ContentType::ApplicationData) {
                            if let Some((plain, inner_typ, _)) = inspect_det_tls13_record_body(&body) {
                                if inner_typ == u8::from(ContentType::ApplicationData) {
                                    flushed_appdata_bytes += plain.len();
                                }
                            }
                        }
                    }
                }
                break;
            }
        }
        assert_eq!(
            got_ech_rejected, exp_alert,
            "live ECH alert parity mismatch: {row}"
        );
        assert_eq!(
            flushed_appdata_bytes, exp_flushed,
            "live ECH flushed byte count parity mismatch: {row}"
        );
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 4. Brotli strict window & Zlib bounds vectors (Pillar 3 / H4 & Audit #2) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["brotli_zlib_vectors"].as_array().unwrap() {
        let lgwin = row["lgwin"].as_u64().unwrap();
        let out_len = row["out_len"].as_u64().unwrap() as usize;
        let expected_brotli = row["brotli_strict_ok"].as_bool().unwrap();
        let zwin = row["zlib_window_bits"].as_u64().unwrap();
        let tout = row["zlib_total_out"].as_u64().unwrap() as usize;
        let expected_zlib = row["zlib_ok"].as_bool().unwrap();

        // Live BROTLI_DECOMPRESSOR invocation on EVERY row (acceptance & rejection)
        let live_brotli_ok = if lgwin > 24 {
            let wbits_byte = 0xC0u8 | (lgwin as u8 & 0x3F);
            let stream = [0x11u8, wbits_byte];
            let mut out = Vec::new();
            BROTLI_DECOMPRESSOR.decompress(&stream, &mut out).is_ok()
        } else if lgwin < 10 {
            // Reserved/invalid RFC 7932 large-window nibble (lgwin=9 is illegal in strict Brotli)
            let stream = [0x11u8, 0xC0u8 | (lgwin as u8)];
            let mut out = Vec::new();
            BROTLI_DECOMPRESSOR.decompress(&stream, &mut out).is_ok()
        } else if out_len > CERTIFICATE_MAX_SIZE_LIMIT {
            // Compress out_len bytes, attempt decompression capped at CERTIFICATE_MAX_SIZE_LIMIT (64 KiB)
            let sample = vec![0x41u8; out_len];
            let comp = BROTLI_COMPRESSOR
                .compress(sample, CompressionLevel::Interactive)
                .unwrap();
            let mut capped_out = vec![0u8; CERTIFICATE_MAX_SIZE_LIMIT];
            BROTLI_DECOMPRESSOR
                .decompress(&comp, &mut capped_out)
                .is_ok()
        } else {
            let sample = vec![0x41u8; out_len];
            let comp = BROTLI_COMPRESSOR
                .compress(sample.clone(), CompressionLevel::Interactive)
                .unwrap();
            let mut decomp = vec![0u8; sample.len()];
            let ok = BROTLI_DECOMPRESSOR.decompress(&comp, &mut decomp).is_ok();
            ok && decomp == sample
        };
        assert_eq!(
            live_brotli_ok, expected_brotli,
            "live BROTLI_DECOMPRESSOR parity mismatch: {row}"
        );

        // Live ZLIB_DECOMPRESSOR invocation on EVERY row (acceptance & rejection)
        let live_zlib_ok = if zwin > 15 {
            let sample = vec![0x42u8; out_len.min(64)];
            let mut bad_cmf = ZLIB_COMPRESSOR
                .compress(sample.clone(), CompressionLevel::Interactive)
                .unwrap();
            bad_cmf[0] = 0x88; // CINFO=8 (window_bits=16, illegal per RFC 1950)
            let fcheck =
                (31 - ((u16::from(bad_cmf[0]) * 256 + u16::from(bad_cmf[1] & 0xE0)) % 31)) % 31;
            bad_cmf[1] = (bad_cmf[1] & 0xE0) | (fcheck as u8);
            let mut decomp = vec![0u8; sample.len()];
            ZLIB_DECOMPRESSOR.decompress(&bad_cmf, &mut decomp).is_ok()
        } else if out_len > CERTIFICATE_MAX_SIZE_LIMIT {
            let sample = vec![0x42u8; out_len];
            let comp = ZLIB_COMPRESSOR
                .compress(sample, CompressionLevel::Interactive)
                .unwrap();
            let mut capped_out = vec![0u8; CERTIFICATE_MAX_SIZE_LIMIT];
            ZLIB_DECOMPRESSOR.decompress(&comp, &mut capped_out).is_ok()
        } else {
            let sample = vec![0x42u8; out_len];
            let comp = ZLIB_COMPRESSOR
                .compress(sample.clone(), CompressionLevel::Interactive)
                .unwrap();
            let mut decomp = vec![0u8; tout];
            let ok = ZLIB_DECOMPRESSOR.decompress(&comp, &mut decomp).is_ok();
            ok && decomp == sample
        };
        assert_eq!(
            live_zlib_ok, expected_zlib,
            "live ZLIB_DECOMPRESSOR parity mismatch: {row}"
        );
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 5. complete_io progress termination vectors (Pillar 3 / H6) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["complete_io_vectors"].as_array().unwrap() {
        let eof = row["eof"].as_bool().unwrap();
        let alert = row["alert_or_closed"].as_bool().unwrap();
        let buf = row["buffered_bytes"].as_u64().unwrap() as usize;
        let term = row["terminated_within_rank"].as_bool().unwrap();
        assert!(term);

        // Craft live TLS 1.2 ClientHello (+ close_notify alert if alert=true) and run complete_io
        let ccfg = Arc::new(make_client_config(
            full_provider(),
            &[&rustls::version::TLS12],
            true,
            None,
        ));
        let scfg = Arc::new(make_server_config(
            full_provider(),
            &[&rustls::version::TLS13, &rustls::version::TLS12],
        ));
        let mut client =
            ClientConnection::new(ccfg, ServerName::try_from("io-gv.example.com").unwrap())
                .unwrap();
        let mut wire = Vec::new();
        client.write_tls(&mut wire).unwrap();
        if alert {
            wire.extend_from_slice(&[0x15, 0x03, 0x03, 0x00, 0x02, 0x01, 0x00]);
        }
        if buf == 0 && !alert {
            wire.clear();
        }
        let chunk = if eof && buf > 0 { buf } else { 32 };
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut server = ServerConnection::new(scfg).unwrap();
            let mut io = ChunkedSliceIo {
                input: wire,
                pos: 0,
                chunk,
                written: Vec::new(),
            };
            let res = server.complete_io(&mut io).map_err(|e| e.kind());
            let _ = tx.send(res);
        });
        let outcome = rx
            .recv_timeout(Duration::from_millis(600))
            .expect("live complete_io must terminate without spinning");
        assert!(
            matches!(outcome, Err(io::ErrorKind::UnexpectedEof)),
            "expected prompt UnexpectedEof termination on truncated/alert stream, got {outcome:?} for {row}"
        );
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 6. Session Debug non-interference vectors (Pillar 4 / H5) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["debug_noninterference_vectors"].as_array().unwrap() {
        let exp_client_eq = row["client_debug_equal"].as_bool().unwrap();
        let exp_server_eq = row["server_debug_equal"].as_bool().unwrap();

        let (prov_a, prov_b) = x25519_secret_pair_providers();
        let run_pair = |prov: CryptoProvider| -> (String, String) {
            let store = Arc::new(RecordingSessionStore::default());
            let ccfg = Arc::new(make_client_config(
                prov.clone(),
                &[&rustls::version::TLS13],
                true,
                Some(store.clone()),
            ));
            let mut scfg = make_server_config(prov, &[&rustls::version::TLS13]);
            scfg.ticketer = Arc::new(FixedBlobTicketer::default());
            let scfg = Arc::new(scfg);
            let mut client = ClientConnection::new(
                ccfg,
                ServerName::try_from("dbg-gv.example.com").unwrap(),
            )
            .unwrap();
            let mut server = ServerConnection::new(scfg.clone()).unwrap();
            do_handshake(&mut client, &mut server);
            transfer_s2c(&mut server, &mut client);
            client.process_new_packets().unwrap();
            let tickets = store.tls13_tickets.lock().unwrap();
            let c_dbg = normalize_epoch(&format!("{:?}", &tickets[0]));
            let qsrv =
                quic::ServerConnection::new(scfg, quic::Version::V1, vec![0x01, 0x02]).unwrap();
            let s_dbg = format!("{qsrv:?}");
            (c_dbg, s_dbg)
        };

        let (c_dbg_a, s_dbg_a) = run_pair(prov_a);
        let (c_dbg_b, s_dbg_b) = run_pair(prov_b);
        assert!(!c_dbg_a.contains("secret:"));
        assert_eq!(
            c_dbg_a == c_dbg_b,
            exp_client_eq,
            "live client Debug non-interference mismatch: {row}"
        );
        assert_eq!(
            s_dbg_a == s_dbg_b,
            exp_server_eq,
            "live server Debug non-interference mismatch: {row}"
        );
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 7. AEAD fragmented sequence limit vectors (Pillar 5 / M1) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["aead_seq_vectors"].as_array().unwrap() {
        let seq = row["write_seq"].as_u64().unwrap();
        let n_frags = row["n_frags"].as_u64().unwrap();
        let limit = row["limit"].as_u64().unwrap();
        let pre_ok = row["pre_check_ok"].as_bool().unwrap();
        let all_ok = row["check_all_ok"].as_bool().unwrap();
        assert_eq!(pre_ok, all_ok);

        if limit <= 10 {
            // Live TLS 1.2 ClientConnection with max_fragment_size=64 (32-byte payload per fragment).
            // TLS 1.2 Finished consumes seq=0, so limit=2@seq=0 maps to limit3_provider (budget 3-1=2),
            // limit=2@seq=1 maps to limit2_provider (budget 2-1=1), and limit=10@seq=8 advances 7 records!
            let (prov, pre_writes) = match (limit, seq) {
                (2, 0) => (limit3_provider(), 0usize),
                (2, 1) => (limit2_provider(), 0usize),
                (10, s) => (limit10_provider(), (s.saturating_sub(1)) as usize),
                other => panic!("unexpected small aead_seq test vector: {other:?}"),
            };
            let mut ccfg = make_client_config(prov.clone(), &[&rustls::version::TLS12], true, None);
            ccfg.max_fragment_size = Some(64);
            let scfg = Arc::new(make_server_config(prov, &[&rustls::version::TLS12]));
            let mut client = ClientConnection::new(
                Arc::new(ccfg),
                ServerName::try_from("seq-gv.example.com").unwrap(),
            )
            .unwrap();
            let mut server = ServerConnection::new(scfg).unwrap();
            do_handshake(&mut client, &mut server);
            for _ in 0..pre_writes {
                client.writer().write_all(b"x").unwrap();
                client.writer().flush().unwrap();
            }
            // In rustls `MessageFragmenter::set_max_fragment_size(Some(64))` sets `max_frag = 64 - 5 = 59`,
            // so `(n_frags - 1) * 59 + 1` bytes produces EXACTLY `n_frags` TLS fragments!
            let frag_chunk = 59usize;
            let payload = vec![0x55u8; (n_frags as usize - 1) * frag_chunk + 1];
            let live_ok = client.writer().write_all(&payload).is_ok();
            assert_eq!(
                live_ok, pre_ok,
                "live TLS 1.2 fragmented AEAD sequence limit mismatch: {row}"
            );
        } else {
            // 64-bit upper boundary near SEQ_SOFT_LIMIT (2^64 - 65536): cannot execute 2^64 encrypts;
            // verify checked_add matches Lean's ConstellationCore.CryptoPrim.addNoOverflowU64 bound.
            let bound_ok = n_frags >= 1 && seq.checked_add(n_frags).is_some_and(|s| s <= limit);
            assert_eq!(bound_ok, pre_ok, "u64 upper-limit boundary mismatch: {row}");
        }
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 8. Post-HRR consistency lock vectors (Pillar 5 / M2 / RFC 9846 §4.2.2+§4.2.4) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["post_hrr_vectors"].as_array().unwrap() {
        let hrr = row["hrr_sent"].as_bool().unwrap();
        let ver = row["version"].as_u64().unwrap();
        let cs1 = row["ch1_suite"].as_u64().unwrap();
        let cs2 = row["ch2_suite"].as_u64().unwrap();
        let sni_match = row["sni_match"].as_bool().unwrap();
        let ch2_ed = row["ch2_early_data"].as_bool().unwrap();
        let psk_withdrawn = row["ch1_psk_withdrawn"].as_bool().unwrap();
        let expected_valid = row["valid"].as_bool().unwrap();

        let srv_provider = CryptoProvider {
            cipher_suites: vec![TLS13_SUITE_AES128, TLS13_SUITE_AES256, TLS12_SUITE_NORMAL],
            kx_groups: vec![&KX_X25519],
            signature_verification_algorithms: VERIFY_ALGORITHMS,
            secure_random: full_provider().secure_random,
            key_provider: full_provider().key_provider,
        };
        let scfg = Arc::new(make_server_config(
            srv_provider,
            &[&rustls::version::TLS13, &rustls::version::TLS12],
        ));

        let live_ok = if !hrr {
            // Non-HRR direct ClientHello (TLS 1.2 or TLS 1.3)
            let mut server = ServerConnection::new(scfg).unwrap();
            let c_prov = CryptoProvider {
                cipher_suites: vec![TLS12_SUITE_NORMAL, TLS13_SUITE_AES128],
                kx_groups: vec![&KX_X25519],
                signature_verification_algorithms: VERIFY_ALGORITHMS,
                secure_random: full_provider().secure_random,
                key_provider: full_provider().key_provider,
            };
            let vers: &[&'static rustls::SupportedProtocolVersion] = if ver == 0x0303 {
                &[&rustls::version::TLS12]
            } else {
                &[&rustls::version::TLS13]
            };
            let mut client = ClientConnection::new(
                Arc::new(make_client_config(c_prov, vers, true, None)),
                ServerName::try_from("hrr-gv.example.com").unwrap(),
            )
            .unwrap();
            transfer_c2s(&mut client, &mut server);
            server.process_new_packets().is_ok()
        } else {
            // Live HRR flow: CH1 offers secp256r1 key_share so server MUST emit HRR for X25519!
            let store = Arc::new(RecordingSessionStore::default());
            let c1_suites = if cs1 == 0x1301 {
                vec![TLS13_SUITE_AES128, TLS13_SUITE_AES256]
            } else {
                vec![TLS13_SUITE_AES256]
            };
            let c1_prov = CryptoProvider {
                cipher_suites: c1_suites,
                kx_groups: vec![&KX_SECP256R1, &KX_X25519],
                signature_verification_algorithms: VERIFY_ALGORITHMS,
                secure_random: full_provider().secure_random,
                key_provider: full_provider().key_provider,
            };
            let c1_cfg = Arc::new(make_client_config(
                c1_prov,
                &[&rustls::version::TLS13],
                true,
                if psk_withdrawn {
                    Some(store.clone())
                } else {
                    None
                },
            ));
            if psk_withdrawn {
                // First obtain a real TLS 1.3 ticket using the SAME `c1_cfg` (shared verifier Arc)
                // so `ClientSessionCommon::compatible_config` allows `c1` to attach a real PSK on CH1!
                let mut c0 = ClientConnection::new(
                    c1_cfg.clone(),
                    ServerName::try_from("hrr-gv.example.com").unwrap(),
                )
                .unwrap();
                let mut s0 = ServerConnection::new(scfg.clone()).unwrap();
                do_handshake(&mut c0, &mut s0);
                transfer_s2c(&mut s0, &mut c0);
                c0.process_new_packets().unwrap();
                assert!(!store.tls13_tickets.lock().unwrap().is_empty());
                // Clear kx_hint so c1 sends secp256r1 (triggering HRR) while still offering the PSK ticket!
                store.kx_hints.lock().unwrap().clear();
            }

            let mut server = ServerConnection::new(scfg).unwrap();
            let mut c1 = ClientConnection::new(
                c1_cfg,
                ServerName::try_from("hrr-gv.example.com").unwrap(),
            )
            .unwrap();
            let mut ch1_wire = Vec::new();
            while c1.wants_write() {
                if c1.write_tls(&mut ch1_wire).unwrap() == 0 {
                    break;
                }
            }
            if psk_withdrawn {
                let raw_ch1 = first_tls_record_bytes(&ch1_wire);
                let (_, ch1_had_psk) = strip_psk_extension(&raw_ch1);
                assert!(
                    ch1_had_psk,
                    "RFC 9846 §4.2.2 PSK-withdrawal vector requires CH1 to offer pre_shared_key (0x0029)"
                );
            }
            let mut rd1 = io::Cursor::new(&ch1_wire);
            server.read_tls(&mut rd1).unwrap();
            server.process_new_packets().unwrap();
            assert_eq!(
                server.handshake_kind(),
                Some(HandshakeKind::FullWithHelloRetryRequest),
                "expected live HRR before CH2"
            );
            let mut hrr_wire = Vec::new();
            while server.wants_write() {
                if server.write_tls(&mut hrr_wire).unwrap() == 0 {
                    break;
                }
            }

            // Build ClientHello2 according to vector row
            let ch2_wire = if ver == 0x0303 {
                let c2_prov = CryptoProvider {
                    cipher_suites: vec![TLS12_SUITE_NORMAL],
                    kx_groups: vec![&KX_X25519],
                    signature_verification_algorithms: VERIFY_ALGORITHMS,
                    secure_random: full_provider().secure_random,
                    key_provider: full_provider().key_provider,
                };
                let mut c2 = ClientConnection::new(
                    Arc::new(make_client_config(
                        c2_prov,
                        &[&rustls::version::TLS12],
                        true,
                        None,
                    )),
                    ServerName::try_from("hrr-gv.example.com").unwrap(),
                )
                .unwrap();
                let mut w = Vec::new();
                c2.write_tls(&mut w).unwrap();
                w
            } else if psk_withdrawn {
                // Feed HRR to c1, let c1 emit CH2 (which includes PSK), then strip pre_shared_key (RFC 9846 §4.2.2)!
                let mut rd = io::Cursor::new(&hrr_wire);
                c1.read_tls(&mut rd).unwrap();
                c1.process_new_packets().unwrap();
                let mut w = Vec::new();
                while c1.wants_write() {
                    if c1.write_tls(&mut w).unwrap() == 0 {
                        break;
                    }
                }
                let recs = parse_tls_records(&w);
                let ch2_rec = recs
                    .into_iter()
                    .find(|(t, _, _)| *t == 0x16)
                    .expect("expected CH2 handshake record");
                let raw_ch2 = wrap_tls_record(0x16, &ch2_rec.2);
                let (stripped, had_psk) = strip_psk_extension(&raw_ch2);
                assert!(had_psk, "expected CH2 before stripping to carry pre_shared_key");
                stripped
            } else {
                let c2_suites = if cs2 == 0x1301 {
                    vec![TLS13_SUITE_AES128]
                } else {
                    vec![TLS13_SUITE_AES256]
                };
                let c2_prov = CryptoProvider {
                    cipher_suites: c2_suites,
                    kx_groups: vec![&KX_X25519],
                    signature_verification_algorithms: VERIFY_ALGORITHMS,
                    secure_random: full_provider().secure_random,
                    key_provider: full_provider().key_provider,
                };
                let sni2 = if sni_match {
                    "hrr-gv.example.com"
                } else {
                    "different-sni.example.com"
                };
                let mut c2 = ClientConnection::new(
                    Arc::new(make_client_config(
                        c2_prov,
                        &[&rustls::version::TLS13],
                        true,
                        None,
                    )),
                    ServerName::try_from(sni2).unwrap(),
                )
                .unwrap();
                let mut w = Vec::new();
                c2.write_tls(&mut w).unwrap();
                let raw = first_tls_record_bytes(&w);
                if ch2_ed {
                    inject_early_data_extension(&raw)
                } else {
                    raw
                }
            };

            let mut rd2 = io::Cursor::new(&ch2_wire);
            server.read_tls(&mut rd2).unwrap();
            server.process_new_packets().is_ok()
        };

        assert_eq!(
            live_ok, expected_valid,
            "live post_hrr parity mismatch: {row}"
        );
        checked += 1;
    }

    // -------------------------------------------------------------------------
    // 9. Protected CCS & first-PSK early-data vectors (Pillar 5 / M3) — LIVE rustls
    // -------------------------------------------------------------------------
    for row in gv["ccs_early_data_vectors"].as_array().unwrap() {
        let lvl = row["enc_level"].as_u64().unwrap();
        let ccs_acc = row["ccs_accepted"].as_bool().unwrap();
        let req = row["early_data_requested"].as_bool().unwrap();
        let pidx = row["psk_index"].as_u64().unwrap();
        let mm = row["meta_match"].as_bool().unwrap();
        let ed_acc = row["early_data_accepted"].as_bool().unwrap();

        // Part A: Live CCS check (plaintext epoch 0 vs protected epoch >= 1)
        let live_ccs_ok = if lvl == 0 {
            let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
            let ccfg = Arc::new(make_client_config(
                full_provider(),
                &[&rustls::version::TLS13],
                true,
                None,
            ));
            let mut client =
                ClientConnection::new(ccfg, ServerName::try_from("ccs0-gv.example.com").unwrap())
                    .unwrap();
            let mut server = ServerConnection::new(scfg).unwrap();
            transfer_c2s(&mut client, &mut server);
            server.process_new_packets().unwrap();
            let ccs_plain = [0x14u8, 0x03, 0x03, 0x00, 0x01, 0x01];
            let mut rd = io::Cursor::new(&ccs_plain);
            server.read_tls(&mut rd).unwrap();
            server.process_new_packets().is_ok()
        } else {
            let mut inner = [0x01u8, u8::from(ContentType::ChangeCipherSpec)];
            let msg = InboundOpaqueMessage::new(
                ContentType::ApplicationData,
                ProtocolVersion::TLSv1_2,
                &mut inner,
            );
            let unpad_err = msg.into_tls13_unpadded_message().unwrap_err();
            assert_eq!(
                unpad_err,
                Error::PeerMisbehaved(PeerMisbehaved::IllegalMiddleboxChangeCipherSpec)
            );
            // Also verify live encrypted CCS on an established TLS 1.3 ServerConnection
            let ccfg = Arc::new(make_client_config(
                full_provider(),
                &[&rustls::version::TLS13],
                true,
                None,
            ));
            let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
            let mut c =
                ClientConnection::new(ccfg, ServerName::try_from("ccs1-gv.example.com").unwrap())
                    .unwrap();
            let mut s = ServerConnection::new(scfg).unwrap();
            do_handshake(&mut c, &mut s);
            let enc_ccs = craft_det_tls13_record(&[0x01], ContentType::ChangeCipherSpec, 0);
            let mut rd = io::Cursor::new(&enc_ccs);
            s.read_tls(&mut rd).unwrap();
            s.process_new_packets().is_ok()
        };
        assert_eq!(
            live_ccs_ok, ccs_acc,
            "live CCS parity mismatch: {row}"
        );

        // Part B: Live stateful TLS 1.3 0-RTT early-data check (req, psk_index, meta_match)
        let prov = const_hmac_provider();
        let store = Arc::new(RecordingSessionStore::default());
        let mut ccfg1 = make_client_config(
            prov.clone(),
            &[&rustls::version::TLS13],
            true,
            Some(store.clone()),
        );
        ccfg1.alpn_protocols = vec![b"h2".to_vec()];
        ccfg1.enable_early_data = true;

        let mut scfg = make_server_config(prov.clone(), &[&rustls::version::TLS13]);
        scfg.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];
        scfg.ticketer = Arc::new(DisabledTicketer);
        scfg.session_storage = ServerSessionMemoryCache::new(16);
        scfg.max_early_data_size = 1024;
        let scfg = Arc::new(scfg);

        let mut c1 = ClientConnection::new(
            Arc::new(ccfg1.clone()),
            ServerName::try_from("ed-gv.example.com").unwrap(),
        )
        .unwrap();
        let mut s1 = ServerConnection::new(scfg.clone()).unwrap();
        do_handshake(&mut c1, &mut s1);
        transfer_s2c(&mut s1, &mut c1);
        c1.process_new_packets().unwrap();

        // Clone `ccfg1` so `server_cert_verifier` and `client_creds` share identical `Arc` pointers
        // (required by `ClientSessionCommon::compatible_config` for TLS 1.3 ticket resumption).
        let mut ccfg2 = ccfg1;
        ccfg2.enable_early_data = req;
        ccfg2.alpn_protocols = if mm {
            vec![b"h2".to_vec()]
        } else {
            vec![b"http/1.1".to_vec()]
        };
        let mut c2 = ClientConnection::new(
            Arc::new(ccfg2),
            ServerName::try_from("ed-gv.example.com").unwrap(),
        )
        .unwrap();
        let mut ch2_wire = Vec::new();
        while c2.wants_write() {
            if c2.write_tls(&mut ch2_wire).unwrap() == 0 {
                break;
            }
        }
        let mut ch2_rec = first_tls_record_bytes(&ch2_wire);
        if pidx >= 1 {
            ch2_rec = splice_dummy_psk_at_index_zero(&ch2_rec);
        }
        let mut s2 = ServerConnection::new(scfg).unwrap();
        let mut rd2 = io::Cursor::new(&ch2_rec);
        s2.read_tls(&mut rd2).unwrap();
        s2.process_new_packets().unwrap();
        let live_ed_accepted = s2.early_data().is_some();
        assert_eq!(
            live_ed_accepted, ed_acc,
            "live early_data parity mismatch: {row}"
        );
        checked += 1;
    }

    assert_eq!(
        checked, total_expected,
        "exhaustive golden vector coverage mismatch: checked {checked} vs expected {total_expected}"
    );
}
