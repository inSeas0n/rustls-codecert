#![forbid(unsafe_code)]

//! Deterministic `9/9` `BugInjection/` Runtime Witness Suite (`H1`–`H6`, `M1`–`M3`).
//!
//! Every test passes on pristine `rustls v/0.23.49` (`b2228364e2f5165f81be82d9d1e8f871a22cf190`)
//! and panics with its exact canonical `WITNESS_*` token (wrapped in `std::panic::catch_unwind`)
//! when its corresponding historical revert or single-guard security mutant in
//! `patches/{historical,mutants}/*.diff` is applied inside an isolated `TemporaryDirectory()`.

use std::io::{self, Read, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Duration;

use rustls::client::EchStatus;
use rustls::compress::BROTLI_DECOMPRESSOR;
use rustls::crypto::CryptoProvider;
use rustls::crypto::cipher::InboundOpaqueMessage;
use rustls::pki_types::ServerName;
use rustls::server::ServerSessionMemoryCache;
use rustls::{
    ClientConfig, ClientConnection, ContentType, Error, HandshakeKind, NamedGroup,
    PeerIncompatible, PeerMisbehaved, ProtocolVersion, ServerConnection,
};
use rustls_codecert_harness::{
    ConfigurableCertVerifier, DisabledTicketer, FixedBlobTicketer, KX_SECP256R1, KX_X25519,
    RecordingSessionStore, TLS12_SUITE_NORMAL, TLS13_SUITE_AES128, TLS13_SUITE_AES256,
    VERIFY_ALGORITHMS, const_hmac_provider, do_handshake, full_provider,
    inspect_det_tls13_record_body, limit2_provider, make_client_config, make_server_config,
    make_test_ech_config, parse_tls_records, splice_dummy_psk_at_index_zero, transfer_c2s,
    transfer_s2c, x25519_secret_pair_providers,
};

fn run_witness(token: &'static str, body: impl FnOnce()) {
    let res = catch_unwind(AssertUnwindSafe(body));
    if let Err(payload) = res {
        let msg = if let Some(s) = payload.downcast_ref::<&str>() {
            (*s).to_string()
        } else if let Some(s) = payload.downcast_ref::<String>() {
            s.clone()
        } else {
            "<non-string panic>".to_string()
        };
        if msg.contains(token) {
            panic!("{msg}");
        } else {
            panic!("{token}: {msg}");
        }
    }
}

/// `H1` (`GHSA-2mjx-qc3c-rqvc`, revert `f9d4ee92b2`):
/// Smuggling a complete plaintext `EncryptedExtensions` immediately after `ServerHello` inside
/// the SAME plaintext TLS 1.3 Handshake record MUST be rejected with `KeyEpochWithPendingFragment`.
#[test]
fn test_witness_h1_tls13_record_epoch_boundary() {
    run_witness("WITNESS_H1_TLS13_RECORD_EPOCH_BOUNDARY", || {
        let ccfg = Arc::new(make_client_config(
            full_provider(),
            &[&rustls::version::TLS13],
            true,
            None,
        ));
        let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
        let mut client =
            ClientConnection::new(ccfg, ServerName::try_from("h1.example.com").unwrap()).unwrap();
        let mut server = ServerConnection::new(scfg).unwrap();

        transfer_c2s(&mut client, &mut server);
        server.process_new_packets().unwrap();

        // Capture server's legitimate flight; record 0 is plaintext ServerHello.
        let mut s2c = Vec::new();
        while server.wants_write() {
            if server.write_tls(&mut s2c).unwrap() == 0 {
                break;
            }
        }
        let recs = parse_tls_records(&s2c);
        assert!(!recs.is_empty() && recs[0].0 == 0x16, "expected plaintext ServerHello record");

        // Coalesce a complete plaintext EncryptedExtensions (type 0x08, len 2, exts 0x0000)
        // directly into the same plaintext record as ServerHello!
        let mut smuggled_payload = recs[0].2.clone();
        smuggled_payload.extend_from_slice(&[0x08, 0x00, 0x00, 0x02, 0x00, 0x00]);
        let mut wire = Vec::with_capacity(5 + smuggled_payload.len());
        wire.push(0x16);
        wire.push(0x03);
        wire.push(0x03);
        wire.extend_from_slice(&(smuggled_payload.len() as u16).to_be_bytes());
        wire.extend_from_slice(&smuggled_payload);

        let mut rd = io::Cursor::new(&wire);
        client.read_tls(&mut rd).unwrap();
        let res = client.process_new_packets();
        assert_eq!(
            res.err(),
            Some(Error::PeerMisbehaved(PeerMisbehaved::KeyEpochWithPendingFragment)),
            "WITNESS_H1_TLS13_RECORD_EPOCH_BOUNDARY: plaintext EncryptedExtensions crossed epoch boundary"
        );
    });
}

/// `H2` (`GHSA-w44r-93j7-qv28`, revert `f04804fa13`):
/// An unauthenticated `ServerHello` selecting classical `X25519` (when server authentication fails
/// or has not yet completed) MUST NOT persist `kx_hint`, preserving `X25519MLKEM768` preference.
#[test]
fn test_witness_h2_unauth_kx_hint_pq_downgrade() {
    run_witness("WITNESS_H2_UNAUTH_KX_HINT_PQ_DOWNGRADE", || {
        let store = Arc::new(RecordingSessionStore::default());
        // Client prefers PQ hybrid X25519MLKEM768 over classical X25519, rejects unauthenticated cert.
        let ccfg = Arc::new(make_client_config(
            full_provider(),
            &[&rustls::version::TLS13],
            false,
            Some(store.clone()),
        ));
        // On-path MitM server offers ONLY classical X25519 (forces HRR or selects X25519)
        let mut mitm_provider = full_provider();
        mitm_provider.kx_groups = vec![&KX_X25519];
        let scfg = Arc::new(make_server_config(mitm_provider, &[&rustls::version::TLS13]));

        let server_name = ServerName::try_from("pq.example.com").unwrap();
        let mut client = ClientConnection::new(ccfg, server_name.clone()).unwrap();
        let mut mitm = ServerConnection::new(scfg).unwrap();

        // Round 1 (possibly HRR -> X25519) and Round 2 (ServerHello + Cert -> cert verification fails)
        for _ in 0..4 {
            transfer_c2s(&mut client, &mut mitm);
            let _ = mitm.process_new_packets();
            transfer_s2c(&mut mitm, &mut client);
            if client.process_new_packets().is_err() {
                break;
            }
        }

        let cached = store.kx_hints.lock().unwrap().get("pq.example.com").copied();
        assert_eq!(
            cached, None,
            "WITNESS_H2_UNAUTH_KX_HINT_PQ_DOWNGRADE: unauthenticated ServerHello cached kx_hint={cached:?}"
        );
        // Verify preferred group in full_provider remains PQ hybrid
        assert_eq!(full_provider().kx_groups[0].name(), NamedGroup::X25519MLKEM768);
    });
}

/// `H3` (`GHSA-vp88-798v-h67f`, revert `4de14a508f`):
/// When ECH is rejected by the outer server, buffered `sendable_plaintext` MUST NOT be encrypted
/// or flushed to the outer server before the `ech_required` fatal alert returns `Err(...)`.
#[test]
fn test_witness_h3_ech_rejection_appdata_leak() {
    run_witness("WITNESS_H3_ECH_REJECTION_APPDATA_LEAK", || {
        let ech_mode = make_test_ech_config("public-outer.example.com");
        let ccfg = ClientConfig::builder_with_provider(Arc::new(full_provider()))
            .with_ech(ech_mode)
            .unwrap()
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(ConfigurableCertVerifier { accept: true }))
            .with_no_client_auth();
        let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));

        let mut client = ClientConnection::new(
            Arc::new(ccfg),
            ServerName::try_from("secret-inner.example.com").unwrap(),
        )
        .unwrap();
        let mut outer_server = ServerConnection::new(scfg).unwrap();

        let secret_payload = b"TOP_SECRET_ECH_INNER_PAYLOAD";
        client.writer().write_all(secret_payload).unwrap();

        transfer_c2s(&mut client, &mut outer_server);
        outer_server.process_new_packets().unwrap();
        transfer_s2c(&mut outer_server, &mut client);

        let err = client
            .process_new_packets()
            .expect_err("ECH rejection must return Err");
        assert_eq!(client.ech_status(), EchStatus::Rejected);
        assert!(matches!(
            err,
            Error::PeerIncompatible(PeerIncompatible::ServerRejectedEncryptedClientHello(_))
        ));

        // Inspect EVERY outgoing TLS record queued by the client after ECH rejection!
        let mut out_wire = Vec::new();
        while client.wants_write() {
            if client.write_tls(&mut out_wire).unwrap() == 0 {
                break;
            }
        }
        for (typ, _ver, body) in parse_tls_records(&out_wire) {
            if typ == u8::from(ContentType::ApplicationData) {
                if let Some((plain, inner_typ, _seq)) = inspect_det_tls13_record_body(&body) {
                    assert_ne!(
                        inner_typ,
                        u8::from(ContentType::ApplicationData),
                        "WITNESS_H3_ECH_REJECTION_APPDATA_LEAK: inner app data flushed to outer server (plain={plain:?})"
                    );
                    assert!(
                        !plain.windows(secret_payload.len()).any(|w| w == secret_payload),
                        "WITNESS_H3_ECH_REJECTION_APPDATA_LEAK: secret payload bytes leaked to outer server"
                    );
                }
            }
        }
    });
}

/// `H4` (`GHSA-h2v8-394m-p7vv`, revert `1aa987af37`):
/// `BROTLI_DECOMPRESSOR` (`BrotliState::new_strict`) MUST reject RFC 7932 large-window Brotli
/// bitstreams (`lgwin = 30`, 1 GiB window; 2-byte empty-metablock header `[0x11, 0xDE]`).
#[test]
fn test_witness_h4_brotli_preauth_window_1gib() {
    run_witness("WITNESS_H4_BROTLI_PREAUTH_WINDOW_1GIB", || {
        // 2-byte valid large-window Brotli stream:
        // byte 0 = 0x11 (WBITS large-window escape: bit0=1, bits1..3=000, bits4..6=001, bit7=0)
        // byte 1 = 0xDE (bits0..5 = 30 -> lgwin=30 = 1 GiB; bit6=1 ISLAST, bit7=1 ISLASTEMPTY)
        let large_window_30: [u8; 2] = [0x11, 0xDE];
        let mut out: [u8; 0] = [];
        let res = BROTLI_DECOMPRESSOR.decompress(&large_window_30, &mut out);
        assert!(
            res.is_err(),
            "WITNESS_H4_BROTLI_PREAUTH_WINDOW_1GIB: large-window lgwin=30 stream was accepted"
        );
    });
}

/// `H5` (`GHSA-c8m5-c952-6cm4`, revert `dcdb9464d3` + `6d0ba089d6`):
/// `Tls13ClientSessionValue` / `ClientSessionCommon` `fmt::Debug` MUST redact raw secret bytes
/// and satisfy true two-secret observational non-interference (`debug_a == debug_b` across
/// distinct derived secrets with identical public ticket/epoch/lifetime/cert fields).
#[test]
fn test_witness_h5_session_debug_secret_leak() {
    run_witness("WITNESS_H5_SESSION_DEBUG_SECRET_LEAK", || {
        let (prov_a, prov_b) = x25519_secret_pair_providers();

        let run_one = |prov: CryptoProvider| -> String {
            let store = Arc::new(RecordingSessionStore::default());
            let ccfg = Arc::new(make_client_config(
                prov.clone(),
                &[&rustls::version::TLS13],
                true,
                Some(store.clone()),
            ));
            let mut scfg = make_server_config(prov, &[&rustls::version::TLS13]);
            scfg.ticketer = Arc::new(FixedBlobTicketer::default());
            let mut client =
                ClientConnection::new(ccfg, ServerName::try_from("h5.example.com").unwrap())
                    .unwrap();
            let mut server = ServerConnection::new(Arc::new(scfg)).unwrap();
            do_handshake(&mut client, &mut server);
            transfer_s2c(&mut server, &mut client);
            client.process_new_packets().unwrap();
            let tickets = store.tls13_tickets.lock().unwrap();
            assert!(!tickets.is_empty(), "expected at least one TLS 1.3 ticket");
            format!("{:?}", &tickets[0])
        };

        let debug_a = run_one(prov_a);
        let debug_b = run_one(prov_b);
        assert!(
            !debug_a.contains("secret:"),
            "WITNESS_H5_SESSION_DEBUG_SECRET_LEAK: ClientSessionCommon Debug leaked secret bytes: {debug_a}"
        );
        assert!(
            debug_a.contains(".."),
            "WITNESS_H5_SESSION_DEBUG_SECRET_LEAK: Debug missing finish_non_exhaustive marker: {debug_a}"
        );
        // Normalize wall-clock `epoch` only if the two runs crossed a 1-second boundary.
        let strip_epoch = |s: &str| -> String {
            if let Some(i) = s.find("epoch: ") {
                if let Some(j) = s[i..].find(',') {
                    return format!("{}epoch: <T>{}", &s[..i], &s[i + j..]);
                }
            }
            s.to_string()
        };
        assert_eq!(
            strip_epoch(&debug_a),
            strip_epoch(&debug_b),
            "WITNESS_H5_SESSION_DEBUG_SECRET_LEAK: observational non-interference violated (secret bytes differ in Debug output)"
        );
    });
}

struct SliceIo<'a> {
    input: &'a [u8],
    written: Vec<u8>,
}

impl Read for SliceIo<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.input.len().min(buf.len());
        buf[..n].copy_from_slice(&self.input[..n]);
        self.input = &self.input[n..];
        Ok(n)
    }
}

impl Write for SliceIo<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.written.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// `H6` (`CVE-2024-32650` / `GHSA-6g7w-8wpp-frhj`, revert `6e938bcfe8`):
/// `ServerConnection::complete_io` receiving `ClientHello` followed immediately by `close_notify`
/// + EOF MUST terminate promptly with `UnexpectedEof` rather than spinning infinitely.
#[test]
fn test_witness_h6_complete_io_infinite_loop() {
    run_witness("WITNESS_H6_COMPLETE_IO_INFINITE_LOOP", || {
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
            ClientConnection::new(ccfg, ServerName::try_from("h6.example.com").unwrap()).unwrap();
        let mut wire = Vec::new();
        client.write_tls(&mut wire).unwrap();
        // Append plaintext close_notify warning alert (ContentType=0x15, ver=0x0303, len=2, level=1, desc=0)
        wire.extend_from_slice(&[0x15, 0x03, 0x03, 0x00, 0x02, 0x01, 0x00]);

        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut server = ServerConnection::new(scfg).unwrap();
            let mut io = SliceIo {
                input: &wire,
                written: Vec::new(),
            };
            let res = server.complete_io(&mut io).map_err(|e| e.kind());
            let _ = tx.send(res);
        });

        match rx.recv_timeout(Duration::from_millis(600)) {
            Ok(Err(io::ErrorKind::UnexpectedEof)) => {}
            Ok(other) => panic!(
                "WITNESS_H6_COMPLETE_IO_INFINITE_LOOP: unexpected complete_io result {other:?}"
            ),
            Err(_) => panic!(
                "WITNESS_H6_COMPLETE_IO_INFINITE_LOOP: complete_io hung (>600ms) on early close_notify + EOF"
            ),
        }
    });
}

/// `M1` (`ab3ca337cc` + `9363630547` + `74343e7047`):
/// A fragmented TLS 1.2 write whose last fragment crosses `confidentiality_limit` MUST fail
/// atomically with `EncryptError` BEFORE encrypting any partial fragments.
#[test]
fn test_witness_m1_aead_fragment_seq_exhaustion() {
    run_witness("WITNESS_M1_AEAD_FRAGMENT_SEQ_EXHAUSTION", || {
        let mut ccfg = make_client_config(limit2_provider(), &[&rustls::version::TLS12], true, None);
        ccfg.max_fragment_size = Some(64);
        let scfg = Arc::new(make_server_config(limit2_provider(), &[&rustls::version::TLS12]));

        let mut client = ClientConnection::new(
            Arc::new(ccfg),
            ServerName::try_from("m1.example.com").unwrap(),
        )
        .unwrap();
        let mut server = ServerConnection::new(scfg).unwrap();
        do_handshake(&mut client, &mut server);

        // Drain any leftover handshake bytes so we can inspect records emitted by the failed write.
        let mut sink = Vec::new();
        while client.wants_write() {
            if client.write_tls(&mut sink).unwrap() == 0 {
                break;
            }
        }

        // Write 3 fragments (200 bytes @ max_fragment_size=64 -> 4 fragments).
        // `write_seq` is 1 (after Finished) and `confidentiality_limit` is 2:
        // fragment 0 would fit (`1 < 2`), but fragment 1..3 exceed limit!
        let payload = vec![0xAAu8; 200];
        let res = client.writer().write_all(&payload);
        assert!(
            res.is_err(),
            "WITNESS_M1_AEAD_FRAGMENT_SEQ_EXHAUSTION: over-limit fragmented write succeeded without EncryptError"
        );

        let mut emitted = Vec::new();
        while client.wants_write() {
            if client.write_tls(&mut emitted).unwrap() == 0 {
                break;
            }
        }
        // Only a close_notify alert (0x15) should be queued — ZERO ApplicationData (0x17) fragments!
        let appdata_count = parse_tls_records(&emitted)
            .into_iter()
            .filter(|(typ, _, _)| *typ == u8::from(ContentType::ApplicationData))
            .count();
        assert_eq!(
            appdata_count, 0,
            "WITNESS_M1_AEAD_FRAGMENT_SEQ_EXHAUSTION: partial ApplicationData fragments ({appdata_count}) leaked before limit failure"
        );
    });
}

/// `M2` (`e553a7a70f` + `185a063b5f` + `9fafe6dd0c`):
/// After sending `HelloRetryRequest`, a `ServerConnection` MUST reject a second `ClientHello`
/// that attempts to downgrade to TLS 1.2 (`0x0303`).
#[test]
fn test_witness_m2_post_hrr_tls12_cipher_downgrade() {
    run_witness("WITNESS_M2_POST_HRR_TLS12_CIPHER_DOWNGRADE", || {
        // Server supports BOTH TLS 1.3 and TLS 1.2, and prefers X25519 (only KX group on server).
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
        let mut server = ServerConnection::new(scfg).unwrap();

        // Client 1 sends a TLS 1.3 ClientHello with ONLY a secp256r1 key_share (while advertising
        // [secp256r1, X25519] in supported_groups) so server MUST emit HelloRetryRequest for X25519!
        let c1_provider = CryptoProvider {
            cipher_suites: vec![TLS13_SUITE_AES128, TLS13_SUITE_AES256],
            kx_groups: vec![&KX_SECP256R1, &KX_X25519],
            signature_verification_algorithms: VERIFY_ALGORITHMS,
            secure_random: full_provider().secure_random,
            key_provider: full_provider().key_provider,
        };
        let c1_cfg = Arc::new(make_client_config(
            c1_provider,
            &[&rustls::version::TLS13],
            true,
            None,
        ));
        let mut client1 =
            ClientConnection::new(c1_cfg, ServerName::try_from("m2.example.com").unwrap()).unwrap();
        transfer_c2s(&mut client1, &mut server);
        server.process_new_packets().unwrap();
        assert_eq!(
            server.handshake_kind(),
            Some(HandshakeKind::FullWithHelloRetryRequest),
            "expected server to emit HelloRetryRequest before ClientHello2"
        );
        let mut hrr_wire = Vec::new();
        while server.wants_write() {
            if server.write_tls(&mut hrr_wire).unwrap() == 0 {
                break;
            }
        }
        assert!(!hrr_wire.is_empty(), "expected HelloRetryRequest wire bytes");

        // Now craft ClientHello2 from a TLS 1.2-ONLY client (attempting post-HRR downgrade to 0x0303!)
        let c2_provider = CryptoProvider {
            cipher_suites: vec![TLS12_SUITE_NORMAL],
            kx_groups: vec![&KX_X25519],
            signature_verification_algorithms: VERIFY_ALGORITHMS,
            secure_random: full_provider().secure_random,
            key_provider: full_provider().key_provider,
        };
        let c2_cfg = Arc::new(make_client_config(
            c2_provider,
            &[&rustls::version::TLS12],
            true,
            None,
        ));
        let mut client2 =
            ClientConnection::new(c2_cfg, ServerName::try_from("m2.example.com").unwrap()).unwrap();
        transfer_c2s(&mut client2, &mut server);

        let res = server.process_new_packets();
        assert_eq!(
            res.err(),
            Some(Error::PeerIncompatible(
                PeerIncompatible::Tls12NotOfferedOrEnabled
            )),
            "WITNESS_M2_POST_HRR_TLS12_CIPHER_DOWNGRADE: server did not reject post-HRR TLS 1.2 downgrade"
        );

        // Part B (Hunk 2 of m2 diff): Post-HRR cipher-suite switch (`TLS13_AES_128 -> TLS13_AES_256`)
        // MUST fail with `PeerMisbehaved::CipherSuiteDifferedOnRetry`!
        let srv_provider_b = CryptoProvider {
            cipher_suites: vec![TLS13_SUITE_AES128, TLS13_SUITE_AES256],
            kx_groups: vec![&KX_X25519],
            signature_verification_algorithms: VERIFY_ALGORITHMS,
            secure_random: full_provider().secure_random,
            key_provider: full_provider().key_provider,
        };
        let scfg_b = Arc::new(make_server_config(
            srv_provider_b,
            &[&rustls::version::TLS13],
        ));
        let mut server_b = ServerConnection::new(scfg_b).unwrap();

        let c1_b_provider = CryptoProvider {
            cipher_suites: vec![TLS13_SUITE_AES128, TLS13_SUITE_AES256],
            kx_groups: vec![&KX_SECP256R1, &KX_X25519],
            signature_verification_algorithms: VERIFY_ALGORITHMS,
            secure_random: full_provider().secure_random,
            key_provider: full_provider().key_provider,
        };
        let mut client1_b = ClientConnection::new(
            Arc::new(make_client_config(
                c1_b_provider,
                &[&rustls::version::TLS13],
                true,
                None,
            )),
            ServerName::try_from("m2-suite.example.com").unwrap(),
        )
        .unwrap();
        transfer_c2s(&mut client1_b, &mut server_b);
        server_b.process_new_packets().unwrap();
        assert_eq!(
            server_b.handshake_kind(),
            Some(HandshakeKind::FullWithHelloRetryRequest)
        );
        let mut drain = Vec::new();
        while server_b.wants_write() {
            if server_b.write_tls(&mut drain).unwrap() == 0 {
                break;
            }
        }

        // ClientHello2 withdraws TLS13_AES_128 and offers only TLS13_AES_256!
        let c2_b_provider = CryptoProvider {
            cipher_suites: vec![TLS13_SUITE_AES256],
            kx_groups: vec![&KX_X25519],
            signature_verification_algorithms: VERIFY_ALGORITHMS,
            secure_random: full_provider().secure_random,
            key_provider: full_provider().key_provider,
        };
        let mut client2_b = ClientConnection::new(
            Arc::new(make_client_config(
                c2_b_provider,
                &[&rustls::version::TLS13],
                true,
                None,
            )),
            ServerName::try_from("m2-suite.example.com").unwrap(),
        )
        .unwrap();
        transfer_c2s(&mut client2_b, &mut server_b);
        let res_b = server_b.process_new_packets();
        assert_eq!(
            res_b.err(),
            Some(Error::PeerMisbehaved(
                PeerMisbehaved::CipherSuiteDifferedOnRetry
            )),
            "WITNESS_M2_POST_HRR_TLS12_CIPHER_DOWNGRADE: server did not reject post-HRR cipher suite switch"
        );
    });
}

/// `M3` (`fce9c85c15` + `5ed42b323d`):
/// Protected TLS 1.3 `ChangeCipherSpec` records MUST abort with `IllegalMiddleboxChangeCipherSpec`
/// inside `InboundOpaqueMessage::into_tls13_unpadded_message` (and live TLS 1.3 handshakes).
#[test]
fn test_witness_m3_protected_ccs_and_nonfirst_psk() {
    run_witness("WITNESS_M3_PROTECTED_CCS_AND_NONFIRST_PSK", || {
        // Direct check on InboundOpaqueMessage::into_tls13_unpadded_message for encrypted CCS [0x01, 0x14]
        let mut inner_ccs = [0x01u8, u8::from(ContentType::ChangeCipherSpec)];
        let msg = InboundOpaqueMessage::new(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            &mut inner_ccs,
        );
        let res = msg.into_tls13_unpadded_message();
        assert_eq!(
            res.err(),
            Some(Error::PeerMisbehaved(
                PeerMisbehaved::IllegalMiddleboxChangeCipherSpec
            )),
            "WITNESS_M3_PROTECTED_CCS_AND_NONFIRST_PSK: protected ChangeCipherSpec was not rejected"
        );

        // Also verify end-to-end encrypted CCS injection during a live TLS 1.3 connection
        let ccfg = Arc::new(make_client_config(
            full_provider(),
            &[&rustls::version::TLS13],
            true,
            None,
        ));
        let scfg = Arc::new(make_server_config(full_provider(), &[&rustls::version::TLS13]));
        let mut client =
            ClientConnection::new(ccfg, ServerName::try_from("m3.example.com").unwrap()).unwrap();
        let mut server = ServerConnection::new(scfg).unwrap();
        do_handshake(&mut client, &mut server);

        // Server has decrypted 0 app-data records so far (read_seq == 0); send encrypted inner CCS!
        let enc_ccs = rustls_codecert_harness::craft_det_tls13_record(
            &[0x01],
            ContentType::ChangeCipherSpec,
            0,
        );
        let mut rd = io::Cursor::new(&enc_ccs);
        server.read_tls(&mut rd).unwrap();
        let live_res = server.process_new_packets();
        assert_eq!(
            live_res.err(),
            Some(Error::PeerMisbehaved(
                PeerMisbehaved::IllegalMiddleboxChangeCipherSpec
            )),
            "WITNESS_M3_PROTECTED_CCS_AND_NONFIRST_PSK: live TLS 1.3 connection accepted encrypted CCS"
        );

        // Part B (Hunk 2 of m3 diff): Stateful TLS 1.3 0-RTT early data with valid PSK shifted to
        // `psk_index = 1` MUST reject early data (`server.early_data().is_none()`) even though
        // resumption succeeds (`HandshakeKind::Resumed`).
        let prov = const_hmac_provider();
        let store = Arc::new(RecordingSessionStore::default());
        let mut ccfg_ed = make_client_config(
            prov.clone(),
            &[&rustls::version::TLS13],
            true,
            Some(store.clone()),
        );
        ccfg_ed.enable_early_data = true;
        let ccfg_ed = Arc::new(ccfg_ed);

        let mut scfg_ed = make_server_config(prov, &[&rustls::version::TLS13]);
        scfg_ed.ticketer = Arc::new(DisabledTicketer);
        scfg_ed.session_storage = ServerSessionMemoryCache::new(16);
        scfg_ed.max_early_data_size = 1024;
        let scfg_ed = Arc::new(scfg_ed);

        // Handshake 1: obtain stateful 0-RTT-capable NewSessionTicket
        let mut c1 = ClientConnection::new(
            ccfg_ed.clone(),
            ServerName::try_from("m3-0rtt.example.com").unwrap(),
        )
        .unwrap();
        let mut s1 = ServerConnection::new(scfg_ed.clone()).unwrap();
        do_handshake(&mut c1, &mut s1);
        transfer_s2c(&mut s1, &mut c1);
        c1.process_new_packets().unwrap();
        assert!(!store.tls13_tickets.lock().unwrap().is_empty());

        // Handshake 2: emit resuming ClientHello with early_data_request, then shift valid PSK to index 1
        let mut c2 = ClientConnection::new(
            ccfg_ed,
            ServerName::try_from("m3-0rtt.example.com").unwrap(),
        )
        .unwrap();
        assert!(c2.early_data().is_some(), "client must offer 0-RTT early data");
        let mut ch2_wire = Vec::new();
        while c2.wants_write() {
            if c2.write_tls(&mut ch2_wire).unwrap() == 0 {
                break;
            }
        }
        let recs = parse_tls_records(&ch2_wire);
        let mut ch2_rec = Vec::with_capacity(5 + recs[0].2.len());
        ch2_rec.push(recs[0].0);
        ch2_rec.extend_from_slice(&recs[0].1.to_be_bytes());
        ch2_rec.extend_from_slice(&(recs[0].2.len() as u16).to_be_bytes());
        ch2_rec.extend_from_slice(&recs[0].2);
        let spliced_ch2 = splice_dummy_psk_at_index_zero(&ch2_rec);

        let mut s2 = ServerConnection::new(scfg_ed).unwrap();
        let mut rd2 = io::Cursor::new(&spliced_ch2);
        s2.read_tls(&mut rd2).unwrap();
        s2.process_new_packets().unwrap();
        assert_eq!(
            s2.handshake_kind(),
            Some(HandshakeKind::Resumed),
            "server must resume at psk_index=1"
        );
        assert!(
            s2.early_data().is_none(),
            "WITNESS_M3_PROTECTED_CCS_AND_NONFIRST_PSK: server accepted 0-RTT early data on non-first psk_index=1"
        );
    });
}
