//! The checksummed frame around each `.wsmeta` and `.wswarm` payload
//!
//! A frame is a magic, the format, image format, host version and generator contract, the
//! payload's length, a SHA-256 over all of them with the compiler build, CPU target and keys,
//! then for a warm entry its code image's key, and the payload

use super::key::{self, Key};
use color_eyre::eyre::{Result, eyre};
use sha2::{Digest, Sha256};

/// Magic, format, image format, host version, generator contract, payload length, SHA-256
const HEADER_LEN: usize = 8 + 4 + 4 + 8 + 8 + 8 + 32;
/// A warm header also ends with the hex key of its code image
pub(super) const WARM_HEADER_LEN: usize = HEADER_LEN + 64;
pub(super) const META_MAGIC: &[u8; 8] = b"WSMETA\0\n";
const WARM_MAGIC: &[u8; 8] = b"WSWARM\0\n";
const SETTLED_MAGIC: &[u8; 8] = b"WSSETT\0\n";
const META_FORMAT: u32 = 2;
const WARM_FORMAT: u32 = 2;
const SETTLED_FORMAT: u32 = 1;

#[derive(Clone, Copy)]
pub(super) enum Frame<'k> {
    Meta,
    /// Holds the key of the code image the entry pairs with
    Warm(&'k Key),
    /// Standalone warm entry for a check settled during startup without a code image
    Settled,
}

impl<'k> Frame<'k> {
    fn magic(self) -> &'static [u8; 8] {
        match self {
            Self::Meta => META_MAGIC,
            Self::Warm(_) => WARM_MAGIC,
            Self::Settled => SETTLED_MAGIC,
        }
    }

    fn format(self) -> u32 {
        match self {
            Self::Meta => META_FORMAT,
            Self::Warm(_) => WARM_FORMAT,
            Self::Settled => SETTLED_FORMAT,
        }
    }

    fn checksum_domain(self) -> &'static [u8] {
        match self {
            Self::Meta => b"warpspec-jit-meta-v1",
            Self::Warm(_) => b"warpspec-warm-startup-v1",
            Self::Settled => b"warpspec-warm-settled-v1",
        }
    }

    fn code_key(self) -> Option<&'k Key> {
        match self {
            Self::Meta | Self::Settled => None,
            Self::Warm(key) => Some(key),
        }
    }

    /// `payload` framed as the entry `key`
    pub(super) fn encode(self, key: &Key, payload: &[u8]) -> Result<Vec<u8>> {
        let target = warpspec_cranelift::target_id().map_err(|e| eyre!(e))?;
        let mut out = self.header(key, &target, payload);
        out.extend_from_slice(payload);
        Ok(out)
    }

    /// The payload of `bytes`, none unless this compiler build framed exactly it as the entry
    /// `key` for this CPU target
    pub(super) fn payload<'b>(self, key: &Key, bytes: &'b [u8]) -> Option<&'b [u8]> {
        let len = HEADER_LEN + self.code_key().map_or(0, |k| k.bytes().len());
        let (header, payload) = bytes.split_at_checked(len)?;
        let target = warpspec_cranelift::target_id().ok()?;
        (header == self.header(key, &target, payload)).then_some(payload)
    }

    fn header(self, key: &Key, target: &str, payload: &[u8]) -> Vec<u8> {
        let code_key = self.code_key().map_or(&[][..], Key::bytes);
        let mut out = Vec::with_capacity(HEADER_LEN + code_key.len() + payload.len());
        out.extend_from_slice(self.magic());
        out.extend_from_slice(&self.versions());
        out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.checksum(key, target, payload));
        out.extend_from_slice(code_key);
        out
    }

    fn versions(self) -> Vec<u8> {
        let mut out = vec![];
        out.extend_from_slice(&self.format().to_le_bytes());
        out.extend_from_slice(&warpspec_cranelift::wscode::FORMAT.to_le_bytes());
        out.extend_from_slice(&warpspec_host::HOST_VERSION.to_le_bytes());
        out.extend_from_slice(&warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes());
        out
    }

    fn checksum(self, key: &Key, target: &str, payload: &[u8]) -> [u8; 32] {
        let mut hash = Sha256::new();
        hash.update(self.checksum_domain());
        hash.update(self.versions());
        let parts = [
            Some(key::code_build().as_bytes()),
            Some(target.as_bytes()),
            Some(key.bytes()),
            self.code_key().map(Key::bytes),
            Some(payload),
        ];
        for part in parts.into_iter().flatten() {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
        hash.finalize().into()
    }
}

/// The code image key a warm entry's first [`WARM_HEADER_LEN`] bytes name, none when they are
/// not a warm header. Nothing else of the header is checked
pub(super) fn paired_code_key(head: &[u8]) -> Option<Key> {
    let header = head.get(..WARM_HEADER_LEN)?;
    header
        .starts_with(WARM_MAGIC)
        .then(|| std::str::from_utf8(&header[HEADER_LEN..]).ok())?
        .and_then(Key::parse)
}

/// Whether `head` begins with a standalone settled-startup frame header
pub(super) fn is_settled_header(head: &[u8]) -> bool {
    head.len() >= HEADER_LEN && head.starts_with(SETTLED_MAGIC)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(digit: &str) -> Key {
        Key::parse(&digit.repeat(64)).unwrap()
    }

    #[test]
    fn a_frame_gives_its_payload_only_whole_and_under_its_own_keys() {
        let (entry, code, other) = (key("a"), key("b"), key("c"));
        for frame in [Frame::Meta, Frame::Warm(&code), Frame::Settled] {
            let bytes = frame.encode(&entry, b"payload").unwrap();
            assert_eq!(frame.payload(&entry, &bytes), Some(&b"payload"[..]));
            assert_eq!(frame.payload(&other, &bytes), None);
            assert_eq!(Frame::Warm(&other).payload(&entry, &bytes), None);
            for end in 0..bytes.len() {
                assert_eq!(frame.payload(&entry, &bytes[..end]), None, "{end}");
            }
            for at in 0..bytes.len() {
                let mut damaged = bytes.clone();
                damaged[at] ^= 1;
                assert_eq!(frame.payload(&entry, &damaged), None, "{at}");
            }
        }
    }

    #[test]
    fn only_a_warm_header_names_a_code_key() {
        let (entry, code) = (key("a"), key("b"));
        let warm = Frame::Warm(&code).encode(&entry, b"payload").unwrap();
        let named = |head: &[u8]| paired_code_key(head).map(|k| k.to_string());
        assert_eq!(named(&warm[..WARM_HEADER_LEN]), Some("b".repeat(64)));
        assert_eq!(named(&warm[..WARM_HEADER_LEN - 1]), None);
        let meta = Frame::Meta.encode(&entry, &[b'b'; 128]).unwrap();
        assert_eq!(named(&meta), None);
        let settled = Frame::Settled.encode(&entry, &[b'b'; 128]).unwrap();
        assert_eq!(named(&settled), None);
        assert!(is_settled_header(&settled));
        assert!(!is_settled_header(&warm));
        assert!(!is_settled_header(&meta));
        assert!(!is_settled_header(&settled[..HEADER_LEN - 1]));
    }

    /// Files already in a cache stay readable only while these bytes stay where they are
    #[test]
    fn header_fields_keep_their_offsets() {
        let (entry, code) = (key("a"), key("b"));
        let bytes = Frame::Warm(&code).encode(&entry, b"payload").unwrap();
        assert_eq!(&bytes[..8], b"WSWARM\0\n");
        assert_eq!(bytes[8..12], 2u32.to_le_bytes());
        assert_eq!(bytes[32..40], 7u64.to_le_bytes());
        assert_eq!(&bytes[72..136], code.bytes());
        assert_eq!(&bytes[136..], b"payload");

        let settled = Frame::Settled.encode(&entry, b"payload").unwrap();
        assert_eq!(&settled[..8], b"WSSETT\0\n");
        assert_eq!(settled[8..12], 1u32.to_le_bytes());
        assert_eq!(settled[32..40], 7u64.to_le_bytes());
        assert_eq!(&settled[72..], b"payload");
    }
}
