#![forbid(unsafe_code)]

//! Pure-Rust (`#![forbid(unsafe_code)]`) deterministic `CryptoProvider`, `Hpke`,
//! `ServerCertVerifier`, and `ClientSessionStore` test harness for `RustlsCodeCert`.
//!
//! Compiles `rustls v/0.23.49` strictly with `default-features = false` and
//! `features = ["std", "brotli", "zlib", "custom-provider", "tls12"]` (zero `aws-lc-sys`,
//! zero NASM, zero C/C++ dependencies) so all differential parity tests, 9/9 isolated
//! TempDir CVE-reintroduction witnesses, and live defensive audits replay offline.

use std::collections::HashMap;
use std::io;
use std::sync::{Arc, Mutex};

use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::client::{
    ClientConfig, ClientConnection, ClientSessionStore, EchConfig, EchMode,
    Tls12ClientSessionValue, Tls13ClientSessionValue,
};
use rustls::crypto::cipher::{
    AeadKey, InboundOpaqueMessage, InboundPlainMessage, Iv, KeyBlockShape, MessageDecrypter,
    MessageEncrypter, OutboundOpaqueMessage, OutboundPlainMessage, PrefixedPayload,
    Tls12AeadAlgorithm, Tls13AeadAlgorithm, UnsupportedOperationError,
};
use rustls::crypto::hpke::{
    EncapsulatedSecret, Hpke, HpkeOpener, HpkePrivateKey, HpkePublicKey, HpkeSealer, HpkeSuite,
};
use rustls::crypto::{
    ActiveKeyExchange, CipherSuiteCommon, CryptoProvider, GetRandomFailed, KeyExchangeAlgorithm,
    KeyProvider, SecureRandom, SharedSecret, SupportedKxGroup, WebPkiSupportedAlgorithms, hash,
    hmac, tls12, tls13,
};
use rustls::ffdhe_groups::FfdheGroup;
use rustls::internal::msgs::enums::{HpkeAead, HpkeKdf, HpkeKem};
use rustls::internal::msgs::handshake::HpkeSymmetricCipherSuite;
use rustls::pki_types::{
    AlgorithmIdentifier, CertificateDer, EchConfigListBytes, InvalidSignature, PrivateKeyDer,
    ServerName, SignatureVerificationAlgorithm, UnixTime, alg_id,
};
use rustls::quic::{self, HeaderProtectionKey, PacketKey, Tag};
use rustls::server::{ClientHello, ProducesTickets, ResolvesServerCert, ServerConfig, ServerConnection};
use rustls::{
    CipherSuite, ConnectionTrafficSecrets, ContentType, DigitallySignedStruct, Error, NamedGroup,
    PeerMisbehaved, ProtocolVersion, SignatureAlgorithm, SignatureScheme, SupportedCipherSuite,
    Tls12CipherSuite, Tls13CipherSuite, sign,
};

pub const AEAD_MASK: &[u8] = b"RustlsCertMask!";
pub const AEAD_TAG: &[u8] = b"CertTag!";
pub const AEAD_OVERHEAD: usize = 16;

const HASH_OUT_256: &[u8] = b"Hash256Hash256Hash256Hash2561234";
const HASH_OUT_384: &[u8] = b"Hash384Hash384Hash384Hash384Hash384Hash384123456";
const HMAC_OUT_256: &[u8] = b"Hmac256Hmac256Hmac256Hmac2561234";
const HMAC_OUT_384: &[u8] = b"Hmac384Hmac384Hmac384Hmac384Hmac384Hmac384123456";

const KX_SHARE_PQ: &[u8] = b"PQHybridSharePQHybridShare123456";
const KX_SHARE_X25519: &[u8] = b"ClassicalX25519Share123456789012";
const KX_SECRET_PQ: &[u8] = b"PQHybridSharedSecret0123456789AB";
const KX_SECRET_X25519: &[u8] = b"ClassicalSharedSecret0123456789A";
const KX_SECRET_X25519_ALT: &[u8] = b"AlternateSecretValue9876543210XY";

const SIGNATURE_SCHEME: SignatureScheme = SignatureScheme::ECDSA_NISTP256_SHA256;
const DUMMY_SIG: &[u8] = b"RustlsCodeCertDeterministicSignaturePayload0123456789";

/// Minimal syntactically-valid DER blob for dummy leaf certificate (verified by custom verifier).
pub fn dummy_cert_der() -> CertificateDer<'static> {
    CertificateDer::from(vec![0x30, 0x03, 0x02, 0x01, 0x00])
}

#[derive(Debug)]
struct DeterministicRandom;

impl SecureRandom for DeterministicRandom {
    fn fill(&self, bytes: &mut [u8]) -> Result<(), GetRandomFailed> {
        for (i, b) in bytes.iter_mut().enumerate() {
            *b = ((i as u8).wrapping_mul(37)).wrapping_add(0x42);
        }
        Ok(())
    }
}

#[derive(Debug)]
struct DeterministicKeyProvider;

impl KeyProvider for DeterministicKeyProvider {
    fn load_private_key(
        &self,
        _key_der: PrivateKeyDer<'static>,
    ) -> Result<Arc<dyn sign::SigningKey>, Error> {
        Ok(Arc::new(DummySigningKey))
    }
}

#[derive(Debug)]
pub struct DummySigningKey;

impl sign::SigningKey for DummySigningKey {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn sign::Signer>> {
        if offered.contains(&SIGNATURE_SCHEME) {
            Some(Box::new(Self))
        } else {
            None
        }
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::ECDSA
    }
}

impl sign::Signer for DummySigningKey {
    fn sign(&self, _message: &[u8]) -> Result<Vec<u8>, Error> {
        Ok(DUMMY_SIG.to_vec())
    }

    fn scheme(&self) -> SignatureScheme {
        SIGNATURE_SCHEME
    }
}

#[derive(Debug)]
struct DummyCertResolver(Arc<sign::CertifiedKey>);

impl ResolvesServerCert for DummyCertResolver {
    fn resolve(&self, _client_hello: ClientHello<'_>) -> Option<Arc<sign::CertifiedKey>> {
        Some(self.0.clone())
    }
}

pub fn server_cert_resolver() -> Arc<dyn ResolvesServerCert> {
    let ck = sign::CertifiedKey::new(vec![dummy_cert_der()], Arc::new(DummySigningKey));
    Arc::new(DummyCertResolver(Arc::new(ck)))
}

/// Custom verifier that either accepts or rejects server certificates cleanly without `test-ca`.
#[derive(Debug)]
pub struct ConfigurableCertVerifier {
    pub accept: bool,
}

impl ServerCertVerifier for ConfigurableCertVerifier {
    fn verify_server_cert(
        &self,
        _end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, Error> {
        if self.accept {
            Ok(ServerCertVerified::assertion())
        } else {
            Err(Error::General("rejected by ConfigurableCertVerifier".into()))
        }
    }

    fn verify_tls12_signature(
        &self,
        _message: &[u8],
        _cert: &CertificateDer<'_>,
        _dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        if self.accept {
            Ok(HandshakeSignatureValid::assertion())
        } else {
            Err(Error::General("sig rejected".into()))
        }
    }

    fn verify_tls13_signature(
        &self,
        _message: &[u8],
        _cert: &CertificateDer<'_>,
        _dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        if self.accept {
            Ok(HandshakeSignatureValid::assertion())
        } else {
            Err(Error::General("sig rejected".into()))
        }
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        vec![SIGNATURE_SCHEME]
    }
}

#[derive(Debug)]
struct DummyVerifyAlg;

impl SignatureVerificationAlgorithm for DummyVerifyAlg {
    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_P256
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_SHA256
    }

    fn verify_signature(
        &self,
        _public_key: &[u8],
        _message: &[u8],
        signature: &[u8],
    ) -> Result<(), InvalidSignature> {
        if signature == DUMMY_SIG {
            Ok(())
        } else {
            Err(InvalidSignature)
        }
    }
}

static VERIFY_ALG: &dyn SignatureVerificationAlgorithm = &DummyVerifyAlg;
pub static VERIFY_ALGORITHMS: WebPkiSupportedAlgorithms = WebPkiSupportedAlgorithms {
    all: &[VERIFY_ALG],
    mapping: &[(SIGNATURE_SCHEME, &[VERIFY_ALG])],
};

/// Simple deterministic non-cryptographic transcript hash (pure Rust, distinguishes inputs).
struct DetHash256;
struct DetHashCtx256(u64);

impl hash::Hash for DetHash256 {
    fn start(&self) -> Box<dyn hash::Context> {
        Box::new(DetHashCtx256(0xcbf29ce484222325))
    }

    fn hash(&self, data: &[u8]) -> hash::Output {
        let mut ctx = DetHashCtx256(0xcbf29ce484222325);
        ctx.update_slice(data);
        ctx.finalize_output()
    }

    fn algorithm(&self) -> hash::HashAlgorithm {
        hash::HashAlgorithm::SHA256
    }

    fn output_len(&self) -> usize {
        32
    }
}

impl DetHashCtx256 {
    fn update_slice(&mut self, data: &[u8]) {
        for &b in data {
            self.0 ^= b as u64;
            self.0 = self.0.wrapping_mul(0x100000001b3);
        }
    }

    fn finalize_output(&self) -> hash::Output {
        let mut out = [0u8; 32];
        out.copy_from_slice(HASH_OUT_256);
        let h = self.0.to_be_bytes();
        out[0..8].copy_from_slice(&h);
        hash::Output::new(&out)
    }
}

impl hash::Context for DetHashCtx256 {
    fn fork_finish(&self) -> hash::Output {
        self.finalize_output()
    }

    fn fork(&self) -> Box<dyn hash::Context> {
        Box::new(Self(self.0))
    }

    fn finish(self: Box<Self>) -> hash::Output {
        self.finalize_output()
    }

    fn update(&mut self, data: &[u8]) {
        self.update_slice(data);
    }
}

struct DetHash384;
struct DetHashCtx384(u64);

impl hash::Hash for DetHash384 {
    fn start(&self) -> Box<dyn hash::Context> {
        Box::new(DetHashCtx384(0x100000001b3))
    }

    fn hash(&self, data: &[u8]) -> hash::Output {
        let mut ctx = DetHashCtx384(0x100000001b3);
        ctx.update_slice(data);
        ctx.finalize_output()
    }

    fn algorithm(&self) -> hash::HashAlgorithm {
        hash::HashAlgorithm::SHA384
    }

    fn output_len(&self) -> usize {
        48
    }
}

impl DetHashCtx384 {
    fn update_slice(&mut self, data: &[u8]) {
        for &b in data {
            self.0 ^= b as u64;
            self.0 = self.0.wrapping_mul(0x100000001b3);
        }
    }

    fn finalize_output(&self) -> hash::Output {
        let mut out = [0u8; 48];
        out.copy_from_slice(HASH_OUT_384);
        let h = self.0.to_be_bytes();
        out[0..8].copy_from_slice(&h);
        hash::Output::new(&out)
    }
}

impl hash::Context for DetHashCtx384 {
    fn fork_finish(&self) -> hash::Output {
        self.finalize_output()
    }

    fn fork(&self) -> Box<dyn hash::Context> {
        Box::new(Self(self.0))
    }

    fn finish(self: Box<Self>) -> hash::Output {
        self.finalize_output()
    }

    fn update(&mut self, data: &[u8]) {
        self.update_slice(data);
    }
}

struct DetHmac256;
struct DetHmacKey256(Vec<u8>);

impl hmac::Hmac for DetHmac256 {
    fn with_key(&self, key: &[u8]) -> Box<dyn hmac::Key> {
        Box::new(DetHmacKey256(key.to_vec()))
    }

    fn hash_output_len(&self) -> usize {
        32
    }
}

impl hmac::Key for DetHmacKey256 {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> hmac::Tag {
        let mut acc: u64 = 0x9e3779b97f4a7c15;
        for &b in &self.0 {
            acc = acc.wrapping_mul(31).wrapping_add(b as u64);
        }
        for &b in first {
            acc = acc.wrapping_mul(31).wrapping_add(b as u64);
        }
        for m in middle {
            for &b in *m {
                acc = acc.wrapping_mul(31).wrapping_add(b as u64);
            }
        }
        for &b in last {
            acc = acc.wrapping_mul(31).wrapping_add(b as u64);
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(HMAC_OUT_256);
        out[0..8].copy_from_slice(&acc.to_be_bytes());
        hmac::Tag::new(&out)
    }

    fn tag_len(&self) -> usize {
        32
    }
}

struct DetHmac384;
struct DetHmacKey384(Vec<u8>);

impl hmac::Hmac for DetHmac384 {
    fn with_key(&self, key: &[u8]) -> Box<dyn hmac::Key> {
        Box::new(DetHmacKey384(key.to_vec()))
    }

    fn hash_output_len(&self) -> usize {
        48
    }
}

impl hmac::Key for DetHmacKey384 {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> hmac::Tag {
        let mut acc: u64 = 0x517cc1b727220a95;
        for &b in &self.0 {
            acc = acc.wrapping_mul(33).wrapping_add(b as u64);
        }
        for &b in first {
            acc = acc.wrapping_mul(33).wrapping_add(b as u64);
        }
        for m in middle {
            for &b in *m {
                acc = acc.wrapping_mul(33).wrapping_add(b as u64);
            }
        }
        for &b in last {
            acc = acc.wrapping_mul(33).wrapping_add(b as u64);
        }
        let mut out = [0u8; 48];
        out.copy_from_slice(HMAC_OUT_384);
        out[0..8].copy_from_slice(&acc.to_be_bytes());
        hmac::Tag::new(&out)
    }

    fn tag_len(&self) -> usize {
        48
    }
}

struct ActiveKx {
    group: NamedGroup,
    pub_key: &'static [u8],
    secret: &'static [u8],
}

impl ActiveKeyExchange for ActiveKx {
    fn complete(self: Box<Self>, peer: &[u8]) -> Result<SharedSecret, Error> {
        if peer == self.pub_key {
            Ok(SharedSecret::from(self.secret))
        } else {
            Err(Error::from(PeerMisbehaved::InvalidKeyShare))
        }
    }

    fn pub_key(&self) -> &[u8] {
        self.pub_key
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        self.group
    }
}

#[derive(Debug)]
pub struct StaticKxGroup {
    pub name: NamedGroup,
    pub pub_key: &'static [u8],
    pub secret: &'static [u8],
}

impl SupportedKxGroup for StaticKxGroup {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        Ok(Box::new(ActiveKx {
            group: self.name,
            pub_key: self.pub_key,
            secret: self.secret,
        }))
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        self.name
    }
}

pub static KX_PQ_HYBRID: StaticKxGroup = StaticKxGroup {
    name: NamedGroup::X25519MLKEM768,
    pub_key: KX_SHARE_PQ,
    secret: KX_SECRET_PQ,
};

pub static KX_X25519: StaticKxGroup = StaticKxGroup {
    name: NamedGroup::X25519,
    pub_key: KX_SHARE_X25519,
    secret: KX_SECRET_X25519,
};

pub static KX_SECP256R1: StaticKxGroup = StaticKxGroup {
    name: NamedGroup::secp256r1,
    pub_key: KX_SHARE_X25519,
    secret: KX_SECRET_X25519,
};

pub static KX_X25519_ALT: StaticKxGroup = StaticKxGroup {
    name: NamedGroup::X25519,
    pub_key: KX_SHARE_X25519,
    secret: KX_SECRET_X25519_ALT,
};

/// Constant-tag HMAC-256 used strictly for wire-level PSK-index-1 early-data binder tests (`M3`).
struct ConstHmac256;
struct ConstHmacKey256;

impl hmac::Hmac for ConstHmac256 {
    fn with_key(&self, _key: &[u8]) -> Box<dyn hmac::Key> {
        Box::new(ConstHmacKey256)
    }

    fn hash_output_len(&self) -> usize {
        32
    }
}

impl hmac::Key for ConstHmacKey256 {
    fn sign_concat(&self, _first: &[u8], _middle: &[&[u8]], _last: &[u8]) -> hmac::Tag {
        hmac::Tag::new(HMAC_OUT_256)
    }

    fn tag_len(&self) -> usize {
        32
    }
}

struct DetAead;

impl Tls13AeadAlgorithm for DetAead {
    fn encrypter(&self, _key: AeadKey, _iv: Iv) -> Box<dyn MessageEncrypter> {
        Box::new(DetTls13Cipher)
    }

    fn decrypter(&self, _key: AeadKey, _iv: Iv) -> Box<dyn MessageDecrypter> {
        Box::new(DetTls13Cipher)
    }

    fn key_len(&self) -> usize {
        32
    }

    fn extract_keys(
        &self,
        _key: AeadKey,
        _iv: Iv,
    ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        Err(UnsupportedOperationError)
    }
}

impl Tls12AeadAlgorithm for DetAead {
    fn encrypter(&self, _key: AeadKey, _iv: &[u8], _: &[u8]) -> Box<dyn MessageEncrypter> {
        Box::new(DetTls12Cipher)
    }

    fn decrypter(&self, _key: AeadKey, _iv: &[u8]) -> Box<dyn MessageDecrypter> {
        Box::new(DetTls12Cipher)
    }

    fn key_block_shape(&self) -> KeyBlockShape {
        KeyBlockShape {
            enc_key_len: 32,
            fixed_iv_len: 12,
            explicit_nonce_len: 0,
        }
    }

    fn extract_keys(
        &self,
        _key: AeadKey,
        _iv: &[u8],
        _explicit: &[u8],
    ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        Err(UnsupportedOperationError)
    }
}

pub struct DetTls13Cipher;

/// Construct a deterministic TLS 1.3 encrypted record payload matching `DetTls13Cipher`.
pub fn craft_det_tls13_record(inner_payload: &[u8], inner_typ: ContentType, seq: u64) -> Vec<u8> {
    let mut body = Vec::with_capacity(inner_payload.len() + 1 + AEAD_OVERHEAD);
    body.extend_from_slice(inner_payload);
    body.push(u8::from(inner_typ));
    for (p, m) in body.iter_mut().zip(AEAD_MASK.iter().cycle()) {
        *p ^= *m;
    }
    body.extend_from_slice(&seq.to_be_bytes());
    body.extend_from_slice(AEAD_TAG);

    let mut rec = Vec::with_capacity(5 + body.len());
    rec.push(u8::from(ContentType::ApplicationData));
    rec.push(0x03);
    rec.push(0x03);
    rec.extend_from_slice(&(body.len() as u16).to_be_bytes());
    rec.extend_from_slice(&body);
    rec
}

/// Decrypt a `DetTls13Cipher` record body (excluding the 5-byte TLS record header) for inspection.
pub fn inspect_det_tls13_record_body(body: &[u8]) -> Option<(Vec<u8>, u8, u64)> {
    if body.len() < 1 + AEAD_OVERHEAD {
        return None;
    }
    let tag_start = body.len() - AEAD_OVERHEAD;
    if &body[tag_start + 8..] != AEAD_TAG {
        return None;
    }
    let mut seq_bytes = [0u8; 8];
    seq_bytes.copy_from_slice(&body[tag_start..tag_start + 8]);
    let seq = u64::from_be_bytes(seq_bytes);

    let mut plain = body[..tag_start].to_vec();
    for (p, m) in plain.iter_mut().zip(AEAD_MASK.iter().cycle()) {
        *p ^= *m;
    }
    while plain.last() == Some(&0) {
        plain.pop();
    }
    let typ = plain.pop()?;
    Some((plain, typ, seq))
}

impl MessageEncrypter for DetTls13Cipher {
    fn encrypt(
        &mut self,
        m: OutboundPlainMessage<'_>,
        seq: u64,
    ) -> Result<OutboundOpaqueMessage, Error> {
        let total_len = self.encrypted_payload_len(m.payload.len());
        let mut payload = PrefixedPayload::with_capacity(total_len);
        payload.extend_from_chunks(&m.payload);
        payload.extend_from_slice(&m.typ.to_array());
        for (p, mask) in payload.as_mut().iter_mut().zip(AEAD_MASK.iter().cycle()) {
            *p ^= *mask;
        }
        payload.extend_from_slice(&seq.to_be_bytes());
        payload.extend_from_slice(AEAD_TAG);
        Ok(OutboundOpaqueMessage::new(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            payload,
        ))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        payload_len + 1 + AEAD_OVERHEAD
    }
}

impl MessageDecrypter for DetTls13Cipher {
    fn decrypt<'a>(
        &mut self,
        mut m: InboundOpaqueMessage<'a>,
        seq: u64,
    ) -> Result<InboundPlainMessage<'a>, Error> {
        let payload = &mut m.payload;
        let mut expected_tag = Vec::with_capacity(AEAD_OVERHEAD);
        expected_tag.extend_from_slice(&seq.to_be_bytes());
        expected_tag.extend_from_slice(AEAD_TAG);

        if payload.len() < AEAD_OVERHEAD
            || payload.as_ref()[payload.len() - AEAD_OVERHEAD..] != expected_tag
        {
            return Err(Error::DecryptError);
        }
        payload.truncate(payload.len() - AEAD_OVERHEAD);
        for (p, mask) in payload.as_mut().iter_mut().zip(AEAD_MASK.iter().cycle()) {
            *p ^= *mask;
        }
        m.into_tls13_unpadded_message()
    }
}

struct DetTls12Cipher;

impl MessageEncrypter for DetTls12Cipher {
    fn encrypt(
        &mut self,
        m: OutboundPlainMessage<'_>,
        seq: u64,
    ) -> Result<OutboundOpaqueMessage, Error> {
        let total_len = self.encrypted_payload_len(m.payload.len());
        let mut payload = PrefixedPayload::with_capacity(total_len);
        payload.extend_from_chunks(&m.payload);
        for (p, mask) in payload.as_mut().iter_mut().zip(AEAD_MASK.iter().cycle()) {
            *p ^= *mask;
        }
        payload.extend_from_slice(&seq.to_be_bytes());
        payload.extend_from_slice(AEAD_TAG);
        Ok(OutboundOpaqueMessage::new(m.typ, m.version, payload))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        payload_len + AEAD_OVERHEAD
    }
}

impl MessageDecrypter for DetTls12Cipher {
    fn decrypt<'a>(
        &mut self,
        mut m: InboundOpaqueMessage<'a>,
        seq: u64,
    ) -> Result<InboundPlainMessage<'a>, Error> {
        let payload = &mut m.payload;
        let mut expected_tag = Vec::with_capacity(AEAD_OVERHEAD);
        expected_tag.extend_from_slice(&seq.to_be_bytes());
        expected_tag.extend_from_slice(AEAD_TAG);

        if payload.len() < AEAD_OVERHEAD
            || payload.as_ref()[payload.len() - AEAD_OVERHEAD..] != expected_tag
        {
            return Err(Error::DecryptError);
        }
        payload.truncate(payload.len() - AEAD_OVERHEAD);
        for (p, mask) in payload.as_mut().iter_mut().zip(AEAD_MASK.iter().cycle()) {
            *p ^= *mask;
        }
        Ok(m.into_plain_message())
    }
}

struct DetQuicAlg;
struct DetQuicPacketKey;
struct DetQuicHpKey;

impl quic::Algorithm for DetQuicAlg {
    fn packet_key(&self, _key: AeadKey, _iv: Iv) -> Box<dyn PacketKey> {
        Box::new(DetQuicPacketKey)
    }

    fn header_protection_key(&self, _key: AeadKey) -> Box<dyn HeaderProtectionKey> {
        Box::new(DetQuicHpKey)
    }

    fn aead_key_len(&self) -> usize {
        32
    }
}

impl PacketKey for DetQuicPacketKey {
    fn encrypt_in_place(
        &self,
        _packet_number: u64,
        _header: &[u8],
        _payload: &mut [u8],
    ) -> Result<Tag, Error> {
        Ok(Tag::from([0u8; 16].as_slice()))
    }

    fn decrypt_in_place<'a>(
        &self,
        _packet_number: u64,
        _header: &[u8],
        payload: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let n = payload.len().saturating_sub(16);
        Ok(&payload[..n])
    }

    fn tag_len(&self) -> usize {
        16
    }

    fn confidentiality_limit(&self) -> u64 {
        u64::MAX
    }

    fn integrity_limit(&self) -> u64 {
        u64::MAX
    }
}

impl HeaderProtectionKey for DetQuicHpKey {
    fn encrypt_in_place(
        &self,
        _sample: &[u8],
        _first: &mut u8,
        _packet_number: &mut [u8],
    ) -> Result<(), Error> {
        Ok(())
    }

    fn decrypt_in_place(
        &self,
        _sample: &[u8],
        _first: &mut u8,
        _packet_number: &mut [u8],
    ) -> Result<(), Error> {
        Ok(())
    }

    fn sample_len(&self) -> usize {
        16
    }
}

pub static TLS13_SUITE_AES128: SupportedCipherSuite =
    SupportedCipherSuite::Tls13(&Tls13CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
            hash_provider: &DetHash256,
            confidentiality_limit: 1 << 23,
        },
        hkdf_provider: &tls13::HkdfUsingHmac(&DetHmac256),
        aead_alg: &DetAead,
        quic: Some(&DetQuicAlg),
    });

pub static TLS13_SUITE_AES256: SupportedCipherSuite =
    SupportedCipherSuite::Tls13(&Tls13CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS13_AES_256_GCM_SHA384,
            hash_provider: &DetHash384,
            confidentiality_limit: 1 << 23,
        },
        hkdf_provider: &tls13::HkdfUsingHmac(&DetHmac384),
        aead_alg: &DetAead,
        quic: Some(&DetQuicAlg),
    });

pub static TLS13_SUITE_LIMIT2: SupportedCipherSuite =
    SupportedCipherSuite::Tls13(&Tls13CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
            hash_provider: &DetHash256,
            confidentiality_limit: 2,
        },
        hkdf_provider: &tls13::HkdfUsingHmac(&DetHmac256),
        aead_alg: &DetAead,
        quic: Some(&DetQuicAlg),
    });

pub static TLS12_SUITE_LIMIT2: SupportedCipherSuite =
    SupportedCipherSuite::Tls12(&Tls12CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            hash_provider: &DetHash256,
            confidentiality_limit: 2,
        },
        kx: KeyExchangeAlgorithm::ECDHE,
        sign: &[SIGNATURE_SCHEME],
        prf_provider: &tls12::PrfUsingHmac(&DetHmac256),
        aead_alg: &DetAead,
    });

pub static TLS12_SUITE_LIMIT3: SupportedCipherSuite =
    SupportedCipherSuite::Tls12(&Tls12CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            hash_provider: &DetHash256,
            confidentiality_limit: 3,
        },
        kx: KeyExchangeAlgorithm::ECDHE,
        sign: &[SIGNATURE_SCHEME],
        prf_provider: &tls12::PrfUsingHmac(&DetHmac256),
        aead_alg: &DetAead,
    });

pub static TLS12_SUITE_LIMIT10: SupportedCipherSuite =
    SupportedCipherSuite::Tls12(&Tls12CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            hash_provider: &DetHash256,
            confidentiality_limit: 10,
        },
        kx: KeyExchangeAlgorithm::ECDHE,
        sign: &[SIGNATURE_SCHEME],
        prf_provider: &tls12::PrfUsingHmac(&DetHmac256),
        aead_alg: &DetAead,
    });

pub static TLS13_SUITE_CONST_HMAC: SupportedCipherSuite =
    SupportedCipherSuite::Tls13(&Tls13CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
            hash_provider: &DetHash256,
            confidentiality_limit: 1 << 23,
        },
        hkdf_provider: &tls13::HkdfUsingHmac(&ConstHmac256),
        aead_alg: &DetAead,
        quic: Some(&DetQuicAlg),
    });

pub static TLS12_SUITE_NORMAL: SupportedCipherSuite =
    SupportedCipherSuite::Tls12(&Tls12CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            hash_provider: &DetHash256,
            confidentiality_limit: 1 << 23,
        },
        kx: KeyExchangeAlgorithm::ECDHE,
        sign: &[SIGNATURE_SCHEME],
        prf_provider: &tls12::PrfUsingHmac(&DetHmac256),
        aead_alg: &DetAead,
    });

/// Full deterministic provider with PQ hybrid (`X25519MLKEM768`) preferred over `X25519`,
/// both TLS 1.3 suites and TLS 1.2 suite.
pub fn full_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: vec![TLS13_SUITE_AES128, TLS13_SUITE_AES256, TLS12_SUITE_NORMAL],
        kx_groups: vec![&KX_PQ_HYBRID, &KX_X25519],
        signature_verification_algorithms: VERIFY_ALGORITHMS,
        secure_random: &DeterministicRandom,
        key_provider: &DeterministicKeyProvider,
    }
}

/// Deterministic provider with `confidentiality_limit = 2` for testing M1 & unbuffered parity.
pub fn limit2_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: vec![TLS13_SUITE_LIMIT2, TLS12_SUITE_LIMIT2],
        kx_groups: vec![&KX_X25519],
        signature_verification_algorithms: VERIFY_ALGORITHMS,
        secure_random: &DeterministicRandom,
        key_provider: &DeterministicKeyProvider,
    }
}

/// Deterministic provider with `confidentiality_limit = 3` (post-Finished TLS 1.2 budget = 2).
pub fn limit3_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: vec![TLS13_SUITE_AES128, TLS12_SUITE_LIMIT3],
        kx_groups: vec![&KX_X25519],
        signature_verification_algorithms: VERIFY_ALGORITHMS,
        secure_random: &DeterministicRandom,
        key_provider: &DeterministicKeyProvider,
    }
}

/// Deterministic provider with `confidentiality_limit = 10` for live AEAD sequence parity (`M1`).
pub fn limit10_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: vec![TLS13_SUITE_AES128, TLS12_SUITE_LIMIT10],
        kx_groups: vec![&KX_X25519],
        signature_verification_algorithms: VERIFY_ALGORITHMS,
        secure_random: &DeterministicRandom,
        key_provider: &DeterministicKeyProvider,
    }
}

/// Deterministic provider with constant-tag HMAC for live `psk_index == 1` 0-RTT tests (`M3`).
pub fn const_hmac_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: vec![TLS13_SUITE_CONST_HMAC],
        kx_groups: vec![&KX_X25519],
        signature_verification_algorithms: VERIFY_ALGORITHMS,
        secure_random: &DeterministicRandom,
        key_provider: &DeterministicKeyProvider,
    }
}

/// X25519-only provider pair with identical public parameters and distinct derived secrets (`H5`).
pub fn x25519_secret_pair_providers() -> (CryptoProvider, CryptoProvider) {
    let p1 = CryptoProvider {
        cipher_suites: vec![TLS13_SUITE_AES128],
        kx_groups: vec![&KX_X25519],
        signature_verification_algorithms: VERIFY_ALGORITHMS,
        secure_random: &DeterministicRandom,
        key_provider: &DeterministicKeyProvider,
    };
    let p2 = CryptoProvider {
        cipher_suites: vec![TLS13_SUITE_AES128],
        kx_groups: vec![&KX_X25519_ALT],
        signature_verification_algorithms: VERIFY_ALGORITHMS,
        secure_random: &DeterministicRandom,
        key_provider: &DeterministicKeyProvider,
    };
    (p1, p2)
}

/// Deterministic pure-Rust `Hpke` for ECH rejection testing (`H3`).
#[derive(Debug)]
pub struct DummyHpke;

#[derive(Debug)]
struct DummyHpkeSealer;

impl HpkeSealer for DummyHpkeSealer {
    fn seal(&mut self, _aad: &[u8], plaintext: &[u8]) -> Result<Vec<u8>, Error> {
        let mut out = plaintext.to_vec();
        out.extend_from_slice(&[0xEE; 16]);
        Ok(out)
    }
}

#[derive(Debug)]
struct DummyHpkeOpener;

impl HpkeOpener for DummyHpkeOpener {
    fn open(&mut self, _aad: &[u8], ciphertext: &[u8]) -> Result<Vec<u8>, Error> {
        if ciphertext.len() < 16 {
            return Err(Error::DecryptError);
        }
        Ok(ciphertext[..ciphertext.len() - 16].to_vec())
    }
}

impl Hpke for DummyHpke {
    fn seal(
        &self,
        _info: &[u8],
        aad: &[u8],
        plaintext: &[u8],
        pub_key: &HpkePublicKey,
    ) -> Result<(EncapsulatedSecret, Vec<u8>), Error> {
        let (enc, mut sealer) = self.setup_sealer(&[], pub_key)?;
        let ct = sealer.seal(aad, plaintext)?;
        Ok((enc, ct))
    }

    fn setup_sealer(
        &self,
        _info: &[u8],
        _pub_key: &HpkePublicKey,
    ) -> Result<(EncapsulatedSecret, Box<dyn HpkeSealer + 'static>), Error> {
        Ok((EncapsulatedSecret(vec![0x77; 32]), Box::new(DummyHpkeSealer)))
    }

    fn open(
        &self,
        enc: &EncapsulatedSecret,
        info: &[u8],
        aad: &[u8],
        ciphertext: &[u8],
        secret_key: &HpkePrivateKey,
    ) -> Result<Vec<u8>, Error> {
        let mut opener = self.setup_opener(enc, info, secret_key)?;
        opener.open(aad, ciphertext)
    }

    fn setup_opener(
        &self,
        _enc: &EncapsulatedSecret,
        _info: &[u8],
        _secret_key: &HpkePrivateKey,
    ) -> Result<Box<dyn HpkeOpener + 'static>, Error> {
        Ok(Box::new(DummyHpkeOpener))
    }

    fn generate_key_pair(&self) -> Result<(HpkePublicKey, HpkePrivateKey), Error> {
        Ok((
            HpkePublicKey(vec![0x11; 32]),
            HpkePrivateKey::from(vec![0x22; 32]),
        ))
    }

    fn suite(&self) -> HpkeSuite {
        HpkeSuite {
            kem: HpkeKem::DHKEM_X25519_HKDF_SHA256,
            sym: HpkeSymmetricCipherSuite {
                kdf_id: HpkeKdf::HKDF_SHA256,
                aead_id: HpkeAead::AES_128_GCM,
            },
        }
    }
}

pub static DUMMY_HPKE: &dyn Hpke = &DummyHpke;

/// Build a valid RFC draft-18 (`0xfe0d`) `EchConfig` bytes payload for `public_name`.
pub fn make_test_ech_config(public_name: &str) -> EchMode {
    let mut contents = Vec::new();
    // KeyConfig: config_id(1)=1, kem_id(2)=0x0020 (X25519), public_key(u16 len=32 + 32B)
    contents.push(1u8);
    contents.extend_from_slice(&0x0020u16.to_be_bytes());
    contents.extend_from_slice(&32u16.to_be_bytes());
    contents.extend_from_slice(&[0x11u8; 32]);
    // cipher_suites: u16 len = 4, kdf_id=0x0001 (HKDF_SHA256), aead_id=0x0001 (AES_128_GCM)
    contents.extend_from_slice(&4u16.to_be_bytes());
    contents.extend_from_slice(&0x0001u16.to_be_bytes());
    contents.extend_from_slice(&0x0001u16.to_be_bytes());
    // maximum_name_length(1) = 64
    contents.push(64u8);
    // public_name: u8 len + bytes
    let pn = public_name.as_bytes();
    contents.push(pn.len() as u8);
    contents.extend_from_slice(pn);
    // extensions: u16 len = 0
    contents.extend_from_slice(&0u16.to_be_bytes());

    let mut config = Vec::new();
    config.extend_from_slice(&0xfe0du16.to_be_bytes());
    config.extend_from_slice(&(contents.len() as u16).to_be_bytes());
    config.extend_from_slice(&contents);

    let mut list = Vec::new();
    list.extend_from_slice(&(config.len() as u16).to_be_bytes());
    list.extend_from_slice(&config);

    let ech = EchConfig::new(EchConfigListBytes::from(list), &[DUMMY_HPKE]).unwrap();
    EchMode::Enable(ech)
}

/// Deterministic pass-through ticketer for TLS 1.3 resumption & `Debug` redaction tests.
#[derive(Debug, Default)]
pub struct DeterministicTicketer;

impl ProducesTickets for DeterministicTicketer {
    fn enabled(&self) -> bool {
        true
    }

    fn lifetime(&self) -> u32 {
        3600
    }

    fn encrypt(&self, plain: &[u8]) -> Option<Vec<u8>> {
        Some(plain.to_vec())
    }

    fn decrypt(&self, cipher: &[u8]) -> Option<Vec<u8>> {
        Some(cipher.to_vec())
    }
}

/// Fixed-blob ticketer emitting byte-identical opaque ticket blobs across distinct secrets (`H5`).
#[derive(Debug, Default)]
pub struct FixedBlobTicketer {
    stored: Mutex<Option<Vec<u8>>>,
}

impl ProducesTickets for FixedBlobTicketer {
    fn enabled(&self) -> bool {
        true
    }

    fn lifetime(&self) -> u32 {
        3600
    }

    fn encrypt(&self, plain: &[u8]) -> Option<Vec<u8>> {
        *self.stored.lock().unwrap() = Some(plain.to_vec());
        Some(vec![0x54u8; 32])
    }

    fn decrypt(&self, _cipher: &[u8]) -> Option<Vec<u8>> {
        self.stored.lock().unwrap().clone()
    }
}

/// Disabled ticketer forcing stateful `ServerSessionMemoryCache` resumption (required for 0-RTT).
#[derive(Debug, Default)]
pub struct DisabledTicketer;

impl ProducesTickets for DisabledTicketer {
    fn enabled(&self) -> bool {
        false
    }

    fn lifetime(&self) -> u32 {
        0
    }

    fn encrypt(&self, _plain: &[u8]) -> Option<Vec<u8>> {
        None
    }

    fn decrypt(&self, _cipher: &[u8]) -> Option<Vec<u8>> {
        None
    }
}

/// Split raw TLS wire bytes into `(content_type, version, body_slice)` records.
pub fn parse_tls_records(mut raw: &[u8]) -> Vec<(u8, u16, Vec<u8>)> {
    let mut out = Vec::new();
    while raw.len() >= 5 {
        let typ = raw[0];
        let ver = u16::from_be_bytes([raw[1], raw[2]]);
        let len = u16::from_be_bytes([raw[3], raw[4]]) as usize;
        if raw.len() < 5 + len {
            break;
        }
        out.push((typ, ver, raw[5..5 + len].to_vec()));
        raw = &raw[5 + len..];
    }
    out
}

/// Locate the `extensions_len` offset inside a single TLS record containing a `ClientHello`.
fn client_hello_extensions_offset(rec: &[u8]) -> usize {
    assert!(rec.len() >= 5 + 4 + 34 && rec[0] == 0x16 && rec[5] == 0x01);
    let mut pos = 5 + 4 + 34; // record(5) + hs(4) + legacy_ver(2) + random(32)
    let sid_len = rec[pos] as usize;
    pos += 1 + sid_len;
    let cs_len = u16::from_be_bytes([rec[pos], rec[pos + 1]]) as usize;
    pos += 2 + cs_len;
    let cm_len = rec[pos] as usize;
    pos += 1 + cm_len;
    pos
}

fn rewrite_ch_header_lengths(rec: &mut [u8], ext_off: usize, new_ext_len: usize) {
    rec[ext_off..ext_off + 2].copy_from_slice(&(new_ext_len as u16).to_be_bytes());
    let hs_body_len = rec.len() - 9;
    rec[6] = ((hs_body_len >> 16) & 0xff) as u8;
    rec[7] = ((hs_body_len >> 8) & 0xff) as u8;
    rec[8] = (hs_body_len & 0xff) as u8;
    let rec_len = rec.len() - 5;
    rec[3..5].copy_from_slice(&(rec_len as u16).to_be_bytes());
}

/// Prepend an unknown dummy PSK identity at index 0 in a TLS 1.3 `ClientHello` record,
/// shifting the real PSK identity to `psk_index = 1` (with matching dummy 32-byte binder).
pub fn splice_dummy_psk_at_index_zero(ch_record: &[u8]) -> Vec<u8> {
    let ext_off = client_hello_extensions_offset(ch_record);
    let ext_len = u16::from_be_bytes([ch_record[ext_off], ch_record[ext_off + 1]]) as usize;
    let mut pos = ext_off + 2;
    let end = pos + ext_len;
    let mut psk_ext_pos = None;
    while pos + 4 <= end {
        let etyp = u16::from_be_bytes([ch_record[pos], ch_record[pos + 1]]);
        let elen = u16::from_be_bytes([ch_record[pos + 2], ch_record[pos + 3]]) as usize;
        if etyp == 0x0029 {
            psk_ext_pos = Some((pos, elen));
            break;
        }
        pos += 4 + elen;
    }
    let (ppos, pelen) = psk_ext_pos.expect("ClientHello must contain pre_shared_key (0x0029)");
    let body_start = ppos + 4;
    let ids_len = u16::from_be_bytes([ch_record[body_start], ch_record[body_start + 1]]) as usize;
    let ids_start = body_start + 2;
    let ids_end = ids_start + ids_len;
    let binders_len = u16::from_be_bytes([ch_record[ids_end], ch_record[ids_end + 1]]) as usize;
    let binders_start = ids_end + 2;
    let binders_end = binders_start + binders_len;

    let dummy_id: [u8; 10] = [0x00, 0x04, 0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x00, 0x00, 0x00];
    let mut dummy_binder = Vec::with_capacity(33);
    dummy_binder.push(32u8);
    dummy_binder.extend_from_slice(&[0x11u8; 32]);

    let delta = dummy_id.len() + dummy_binder.len();
    let mut out = Vec::with_capacity(ch_record.len() + delta);
    out.extend_from_slice(&ch_record[..ppos + 2]);
    out.extend_from_slice(&((pelen + delta) as u16).to_be_bytes());
    out.extend_from_slice(&((ids_len + dummy_id.len()) as u16).to_be_bytes());
    out.extend_from_slice(&dummy_id);
    out.extend_from_slice(&ch_record[ids_start..ids_end]);
    out.extend_from_slice(&((binders_len + dummy_binder.len()) as u16).to_be_bytes());
    out.extend_from_slice(&dummy_binder);
    out.extend_from_slice(&ch_record[binders_start..binders_end]);
    out.extend_from_slice(&ch_record[binders_end..]);

    rewrite_ch_header_lengths(&mut out, ext_off, ext_len + delta);
    out
}

/// Append an empty `early_data` (`0x002a`) extension to a `ClientHello` record (for HRR testing).
pub fn inject_early_data_extension(ch_record: &[u8]) -> Vec<u8> {
    let ext_off = client_hello_extensions_offset(ch_record);
    let ext_len = u16::from_be_bytes([ch_record[ext_off], ch_record[ext_off + 1]]) as usize;
    let insert_at = ext_off + 2 + ext_len;
    let mut out = Vec::with_capacity(ch_record.len() + 4);
    out.extend_from_slice(&ch_record[..insert_at]);
    out.extend_from_slice(&[0x00, 0x2a, 0x00, 0x00]); // ExtensionType::EarlyData (len=0)
    out.extend_from_slice(&ch_record[insert_at..]);
    rewrite_ch_header_lengths(&mut out, ext_off, ext_len + 4);
    out
}

/// Remove the `pre_shared_key` (`0x0029`) extension from a `ClientHello` record (RFC 9846 §4.2.2).
/// Returns `(rewritten_record, was_present)`.
pub fn strip_psk_extension(ch_record: &[u8]) -> (Vec<u8>, bool) {
    let ext_off = client_hello_extensions_offset(ch_record);
    let ext_len = u16::from_be_bytes([ch_record[ext_off], ch_record[ext_off + 1]]) as usize;
    let mut pos = ext_off + 2;
    let end = pos + ext_len;
    while pos + 4 <= end {
        let etyp = u16::from_be_bytes([ch_record[pos], ch_record[pos + 1]]);
        let elen = u16::from_be_bytes([ch_record[pos + 2], ch_record[pos + 3]]) as usize;
        let next = pos + 4 + elen;
        if etyp == 0x0029 {
            let mut out = Vec::with_capacity(ch_record.len() - (4 + elen));
            out.extend_from_slice(&ch_record[..pos]);
            out.extend_from_slice(&ch_record[next..]);
            rewrite_ch_header_lengths(&mut out, ext_off, ext_len - (4 + elen));
            return (out, true);
        }
        pos = next;
    }
    (ch_record.to_vec(), false)
}

/// Inspectable `ClientSessionStore` that records `kx_hint` calls and TLS 1.3 tickets.
#[derive(Debug, Default)]
pub struct RecordingSessionStore {
    pub kx_hints: Mutex<HashMap<String, NamedGroup>>,
    pub tls13_tickets: Mutex<Vec<Tls13ClientSessionValue>>,
    pub tls12_sessions: Mutex<HashMap<String, Tls12ClientSessionValue>>,
}

impl ClientSessionStore for RecordingSessionStore {
    fn set_kx_hint(&self, server_name: ServerName<'static>, group: NamedGroup) {
        self.kx_hints
            .lock()
            .unwrap()
            .insert(server_name.to_str().into_owned(), group);
    }

    fn kx_hint(&self, server_name: &ServerName<'_>) -> Option<NamedGroup> {
        self.kx_hints
            .lock()
            .unwrap()
            .get(server_name.to_str().as_ref())
            .copied()
    }

    fn set_tls12_session(&self, server_name: ServerName<'static>, value: Tls12ClientSessionValue) {
        self.tls12_sessions
            .lock()
            .unwrap()
            .insert(server_name.to_str().into_owned(), value);
    }

    fn tls12_session(&self, server_name: &ServerName<'_>) -> Option<Tls12ClientSessionValue> {
        self.tls12_sessions
            .lock()
            .unwrap()
            .get(server_name.to_str().as_ref())
            .cloned()
    }

    fn remove_tls12_session(&self, server_name: &ServerName<'static>) {
        self.tls12_sessions
            .lock()
            .unwrap()
            .remove(server_name.to_str().as_ref());
    }

    fn insert_tls13_ticket(&self, _server_name: ServerName<'static>, value: Tls13ClientSessionValue) {
        self.tls13_tickets.lock().unwrap().push(value);
    }

    fn take_tls13_ticket(&self, _server_name: &ServerName<'static>) -> Option<Tls13ClientSessionValue> {
        self.tls13_tickets.lock().unwrap().pop()
    }
}

/// Transfer all pending TLS bytes from `src` to `dst`.
pub fn transfer_c2s(client: &mut ClientConnection, server: &mut ServerConnection) -> usize {
    let mut buf = Vec::new();
    while client.wants_write() {
        let n = client.write_tls(&mut buf).unwrap();
        if n == 0 {
            break;
        }
    }
    let mut rd = io::Cursor::new(&buf);
    while (rd.position() as usize) < buf.len() {
        let n = server.read_tls(&mut rd).unwrap();
        if n == 0 {
            break;
        }
    }
    buf.len()
}

pub fn transfer_s2c(server: &mut ServerConnection, client: &mut ClientConnection) -> usize {
    let mut buf = Vec::new();
    while server.wants_write() {
        let n = server.write_tls(&mut buf).unwrap();
        if n == 0 {
            break;
        }
    }
    let mut rd = io::Cursor::new(&buf);
    while (rd.position() as usize) < buf.len() {
        let n = client.read_tls(&mut rd).unwrap();
        if n == 0 {
            break;
        }
    }
    buf.len()
}

pub fn do_handshake(client: &mut ClientConnection, server: &mut ServerConnection) {
    for _ in 0..16 {
        if !client.is_handshaking() && !server.is_handshaking() {
            break;
        }
        transfer_c2s(client, server);
        server.process_new_packets().unwrap();
        transfer_s2c(server, client);
        client.process_new_packets().unwrap();
    }
    assert!(!client.is_handshaking());
    assert!(!server.is_handshaking());
}

pub fn make_client_config(
    provider: CryptoProvider,
    versions: &[&'static rustls::SupportedProtocolVersion],
    accept_cert: bool,
    store: Option<Arc<RecordingSessionStore>>,
) -> ClientConfig {
    let mut cfg = ClientConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(versions)
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(ConfigurableCertVerifier {
            accept: accept_cert,
        }))
        .with_no_client_auth();
    if let Some(s) = store {
        cfg.resumption = rustls::client::Resumption::store(s);
    }
    cfg
}

pub fn make_server_config(
    provider: CryptoProvider,
    versions: &[&'static rustls::SupportedProtocolVersion],
) -> ServerConfig {
    let mut cfg = ServerConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(versions)
        .unwrap()
        .with_no_client_auth()
        .with_cert_resolver(server_cert_resolver());
    cfg.ticketer = Arc::new(DeterministicTicketer);
    cfg
}
