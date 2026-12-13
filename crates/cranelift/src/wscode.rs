//! `.wscode`: a model's compiled code kept on disk, so a later process maps it executable in
//! well under a millisecond instead of compiling the model again
//!
//! A file holds the search's [`ModelImage`] and, for a model whose PROPERTIES need the
//! liveness pass, its [`LiveImage`]: each the relocatable machine code, the constants it reads
//! and the list of runtime functions its import table names (see `image.rs`). There is no
//! separate relocation list. Private calls are PC-relative and linked in the image before
//! serialization. Files omit debug and unwind information and record the CPU target
//! ([`crate::target_id`]: the triple, the ISA's features and Cranelift's settings) and with
//! the key its writer filed it under, which must cover everything else that decides what the
//! code means (the format, the model ABI, the build and the model), and checksummed, so a file
//! for another CPU, another key's, or one truncated or corrupted is refused rather than run.
//! None of that proves the machine code is what this build compiles, which only the file's
//! writer can vouch for, so [`Artifact::decode`] is unsafe
//!
//! ```text
//! magic "WSCODE\0\n"  format u32  import hash u64  target (u32 length, bytes)  key (u32 length, bytes)
//! body length u64  checksum u64
//! body: meta JSON (u32 length, bytes, Init's states left out)  Init's states (u32 count, u64s)
//!       arena seed JSON (u32 length, bytes; `null` without an arena)
//!       has invariant_failed u8  model image  has liveness u8  [3 × u32 widths, live image]
//! ```

use warpspec_lir::ir::{Intern, Meta};

use crate::image::{Image, Reader, put_bytes, put_u32};
use crate::{LiveImage, ModelImage};

/// The version of the layout below; a change to it, or to how an image's code reaches its data,
/// imports and sink, takes a new one. 7: the sink records each successor event in Next's order
/// (`fast_gen`, `sync_emit`, `on_overflow`); 8: an image's fault codes may carry
/// `FAULT_MODULE` and its meta `init_constraint_error`; 4 to 6 named other sink layouts, so an
/// image written with any of them is rebuilt. 9 adds private calls within an image
/// 10 assigns stable import IDs and checks the import table hash
/// 11 stores a single optional initial stop in the metadata
pub const FORMAT: u32 = 11;

/// The bytes every `.wscode` file starts with, which tell a compiled model apart from a file
/// warpspec did not write
pub const MAGIC: &[u8; 8] = b"WSCODE\0\n";

/// What a `.wscode` file holds: the compiled search and, when the PROPERTIES need it, the
/// compiled liveness atoms
#[derive(Clone, Debug, PartialEq)]
pub struct Artifact {
    pub model: ModelImage,
    pub live: Option<LiveImage>,
}

impl Artifact {
    /// The file's bytes, stamped with this host's CPU target and `key`; an error only when
    /// Cranelift has no target for this host, which compiled nothing
    pub fn encode(&self, key: &[u8]) -> Result<Vec<u8>, String> {
        let target = crate::target_id().map_err(|e| e.to_string())?;
        let (image, meta, one_by_one, intern) = self.model.parts();
        let mut body = Vec::with_capacity(image.size() + 4096);
        let mut bare = meta.clone();
        let init = std::mem::take(&mut bare.init);
        put_bytes(
            &mut body,
            &serde_json::to_vec(&bare).expect("Meta serializes"),
        );
        put_u32(&mut body, init.len() as u32);
        for w in &init {
            body.extend_from_slice(&w.to_le_bytes());
        }
        put_bytes(
            &mut body,
            &serde_json::to_vec(&intern).expect("Intern serializes"),
        );
        body.push(u8::from(one_by_one));
        image.encode(&mut body);
        match &self.live {
            None => body.push(0),
            Some(l) => {
                body.push(1);
                let (image, widths) = l.parts();
                for w in widths {
                    put_u32(&mut body, w as u32);
                }
                image.encode(&mut body);
            }
        }
        let mut out = Vec::with_capacity(body.len() + 64 + key.len());
        out.extend_from_slice(MAGIC);
        put_u32(&mut out, FORMAT);
        out.extend_from_slice(&crate::image::IMPORT_HASH.to_le_bytes());
        put_bytes(&mut out, target.as_bytes());
        put_bytes(&mut out, key);
        out.extend_from_slice(&(body.len() as u64).to_le_bytes());
        out.extend_from_slice(&checksum(&body).to_le_bytes());
        out.extend_from_slice(&body);
        Ok(out)
    }

    /// The artifact `encode` wrote stamped with `key`; an error for a file of another format,
    /// CPU target or key, or one cut short or corrupted
    ///
    /// # Safety
    ///
    /// Loading what this returns maps the file's machine code executable and runs it, and the
    /// checks above catch a mistake, not a forgery: `bytes` must be what [`Artifact::encode`]
    /// wrote, in a build of this crate whose compiler emits the same code, which the key must
    /// name. Bytes from anyone the caller does not trust as it trusts its own executable may
    /// run anything
    pub unsafe fn decode(bytes: &[u8], key: &[u8]) -> Result<Self, String> {
        let mut r = Reader(bytes);
        if r.take(MAGIC.len())? != MAGIC {
            return Err("not a .wscode file".into());
        }
        let format = r.u32()?;
        if format != FORMAT {
            return Err(format!(
                "a .wscode file of format {format}, not this build's {FORMAT}"
            ));
        }
        let target = crate::target_id().map_err(|e| e.to_string())?;
        if r.u64()? != crate::image::IMPORT_HASH {
            return Err("incompatible .wscode import table".into());
        }
        let theirs = r.bytes()?;
        if theirs != target.as_bytes() {
            return Err(format!(
                "a .wscode file compiled for {}, not this host's {target}",
                String::from_utf8_lossy(theirs)
            ));
        }
        if r.bytes()? != key {
            return Err("a .wscode file of another key".into());
        }
        let len = r.u64()?;
        let sum = r.u64()?;
        if len != r.0.len() as u64 {
            return Err("a .wscode file of the wrong length".into());
        }
        if checksum(r.0) != sum {
            return Err("a corrupted .wscode file".into());
        }
        let mut meta: Meta = serde_json::from_slice(r.bytes()?)
            .map_err(|e| format!("the .wscode file's metadata: {e}"))?;
        let n = r.u32()? as usize;
        let init = r.take(n.checked_mul(8).ok_or("too many initial words")?)?;
        meta.init = init
            .as_chunks::<8>()
            .0
            .iter()
            .map(|c| u64::from_le_bytes(*c))
            .collect();
        let intern: Option<Intern> = serde_json::from_slice(r.bytes()?)
            .map_err(|e| format!("the .wscode file's arena seed: {e}"))?;
        let one_by_one = flag(&mut r)?;
        let model = ModelImage::from_parts(Image::decode(&mut r)?, meta, one_by_one, intern);
        let live = if flag(&mut r)? {
            let widths = [r.u32()? as usize, r.u32()? as usize, r.u32()? as usize];
            Some(LiveImage::from_parts(Image::decode(&mut r)?, widths))
        } else {
            None
        };
        if !r.0.is_empty() {
            return Err("trailing bytes in the .wscode file".into());
        }
        Ok(Artifact { model, live })
    }
}

fn flag(r: &mut Reader<'_>) -> Result<bool, String> {
    match r.take(1)?[0] {
        0 => Ok(false),
        1 => Ok(true),
        b => Err(format!("a flag of {b}")),
    }
}

/// A fast 64-bit checksum, to catch a damaged file rather than to resist a forged one: a file
/// in the cache is as trusted as the `warpspec` that reads it
fn checksum(bytes: &[u8]) -> u64 {
    const K: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut h = K ^ bytes.len() as u64;
    let (words, rest) = bytes.as_chunks::<8>();
    for c in words {
        h = (h ^ u64::from_le_bytes(*c)).wrapping_mul(K).rotate_left(31);
    }
    let mut tail = [0u8; 8];
    tail[..rest.len()].copy_from_slice(rest);
    h = (h ^ u64::from_le_bytes(tail)).wrapping_mul(K);
    h ^ (h >> 29)
}
