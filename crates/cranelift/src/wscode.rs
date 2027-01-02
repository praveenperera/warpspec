//! `.wscode`: a model's compiled code kept on disk, so a later process maps it executable in
//! well under a millisecond instead of compiling the model again
//!
//! A file holds either a verdict model ([`Artifact`]: the search's [`ModelImage`] and, for a
//! model whose PROPERTIES need the liveness pass, its [`LiveImage`]) or a probe
//! ([`ProbeArtifact`]: a [`ProbeImage`] alone), each the relocatable machine code, the
//! constants it reads and the list of runtime functions its import table names (see
//! `image.rs`). The header records which ([`ImagePurpose`]), and each reader refuses a file of
//! the other purpose, so a probe written to disk never loads back as a verdict model. There is
//! no separate relocation list. Private calls are PC-relative and linked in the image before
//! serialization. Files omit debug and unwind information and record the CPU target
//! ([`crate::target_id`]: the triple, the ISA's features and Cranelift's settings) and with
//! the key its writer filed it under, which must cover everything else that decides what the
//! code means (the format, the build and the model), and checksummed, so a file
//! for another CPU, another key's, or one truncated or corrupted is refused rather than run.
//! None of that proves the machine code is what this build compiles, which only the file's
//! writer can vouch for, so [`Artifact::decode`] is unsafe
//!
//! ```text
//! magic "WSCODE\0\n"  format u32  import hash u64  target (u32 length, bytes)  key (u32 length, bytes)
//! purpose u8 (1 verdict, 2 probe)  body length u64  checksum u64
//! body: meta JSON (u32 length, bytes, Init's states left out)  Init's states (u32 count, u64s)
//!       arena seed JSON (u32 length, bytes; `null` without an arena)
//!       module digest (u32 length, UTF-8 hex bytes)
//!       has invariant_failed u8  model image  has traced u8  [traced image]
//!       has liveness u8  [3 × u32 widths, live image]
//! ```
//!
//! A probe's body has no liveness part: it ends after the model image

use std::{collections::BTreeMap, num::NonZeroU64};
use warpspec_lir::MissingChecks;
use warpspec_lir::ir::{Intern, Meta};

use crate::image::{Image, Reader, put_bytes, put_len, put_u32};
use crate::{ImageParts, ImagePurpose, LiveImage, ModelImage, ProbeImage};

/// The version of the layout below; a change to it, or to how an image's code reaches its data,
/// imports and sink, takes a new one. 7: the sink records each successor event in Next's order
/// (`fast_gen`, `sync_emit`, `on_overflow`); 8: an image's fault codes may carry
/// `FAULT_MODULE` and its meta `init_constraint_error`; 4 to 6 named other sink layouts, so an
/// image written with any of them is rebuilt. 9 adds private calls within an image
/// 10 assigns stable import IDs and checks the import table hash
/// 11 stores a single optional initial stop in the metadata
/// 12 records the image's purpose, verdict or probe, in the header
/// 13 requires an explicit dropped-check declaration
/// 14 records the verified module's IR digest in the image body
/// 15 carries typed `TrapReason` bits in compiled fault codes
/// 16 optionally stores compiled trace walks alongside a verdict model image
/// 17 reloads the sink length after a full chunk is forwarded
/// 18 states check coverage once and drops the context parameter of entry points
/// 21 flags a build that failed at its successor's fingerprint and lists the variables a
/// candidate may leave unbuilt
pub const FORMAT: u32 = 21;

/// The bytes every `.wscode` file starts with, which tell a compiled model apart from a file
/// warpspec did not write
pub const MAGIC: &[u8; 8] = b"WSCODE\0\n";

/// What a verdict `.wscode` file holds: the compiled search and, when the PROPERTIES need it,
/// the compiled liveness atoms
#[derive(Clone, Debug, PartialEq)]
pub struct Artifact {
    pub model: ModelImage,
    pub live: Option<LiveImage>,
}

/// Whether this host can use a well-formed verdict image
#[derive(Debug, PartialEq, Eq)]
pub enum Compatibility {
    /// Compiled for this CPU
    Native,
    /// Compiled for another target or CPU feature set
    OtherTarget,
}

// match module_digest's first-occurrence numbering without changing diagnostic metadata
fn normalized(mut meta: Meta) -> Meta {
    let mut ids = BTreeMap::new();
    for site in &mut meta.sites {
        if let Some(expr) = &mut site.expr {
            let next = NonZeroU64::new(ids.len() as u64 + 1).expect("bounded by the site count");
            *expr = *ids.entry(*expr).or_insert(next);
        }
    }
    meta
}

impl Artifact {
    /// Check a cache entry without making its machine code available to run
    pub fn inspect(bytes: &[u8], key: &[u8]) -> Result<Compatibility, String> {
        let (body, target) = checked_frame(bytes, key, ImagePurpose::Verdict)?;
        Self::parse(body)?;
        Ok(target)
    }

    /// Whether all host-visible state and IR contents agree with the freshly verified program
    pub fn matches_module(&self, module: &warpspec_lir::VerifiedModule) -> bool {
        let parts = self.model.parts();
        let Ok(digest) = module.digest() else {
            return false;
        };
        parts.module_digest == digest
            && (parts.meta == module.meta
                || normalized(parts.meta.clone()) == normalized(module.meta.clone()))
            && parts.intern == module.intern
            && self.live.is_some() == matches!(module.live, warpspec_lir::ir::Liveness::Lowered(_))
    }

    /// The file's bytes, stamped with this host's CPU target, `key` and the verdict purpose; an
    /// error only when Cranelift has no target for this host, which compiled nothing
    pub fn encode(&self, key: &[u8]) -> Result<Vec<u8>, String> {
        let mut body = body(self.model.parts())?;
        match &self.live {
            None => body.push(0),
            Some(l) => {
                body.push(1);
                let (image, widths) = l.parts();
                for w in widths {
                    put_len(&mut body, w, "liveness width")?;
                }
                image.encode(&mut body)?;
            }
        }
        frame(ImagePurpose::Verdict, key, &body)
    }

    /// The verdict artifact `encode` wrote stamped with `key`; an error for a probe's file, an
    /// image without the checks on pruned states or another check TLC makes, or one of another
    /// format, CPU target or key, or one cut short or corrupted
    ///
    /// # Safety
    ///
    /// Loading what this returns maps the file's machine code executable and runs it, and the
    /// checks above catch a mistake, not a forgery: `bytes` must be what [`Artifact::encode`]
    /// wrote, in a build of this crate whose compiler emits the same code, which the key must
    /// name. Bytes from anyone the caller does not trust as it trusts its own executable may
    /// run anything
    pub unsafe fn decode(bytes: &[u8], key: &[u8]) -> Result<Self, String> {
        Self::parse(unframe(bytes, key, ImagePurpose::Verdict)?)
    }

    fn parse(mut r: Reader<'_>) -> Result<Self, String> {
        let parts = parts(&mut r)?;
        // a verdict keeps every check, as verification required of the module the image was
        // compiled from
        match parts.meta.checks.verdict() {
            Ok(_) => {}
            Err(MissingChecks::Pruned | MissingChecks::ConfiguredAndPruned) => {
                return Err("a verdict image without the checks on pruned states".into());
            }
            Err(MissingChecks::Configured(_)) => {
                return Err("a verdict image without a check TLC makes".into());
            }
        }
        let model = ModelImage::from_parts(parts);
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

/// What a probe's `.wscode` file holds: the compiled probe, which loads only as a
/// [`crate::CompiledProbe`]
#[derive(Clone, Debug, PartialEq)]
pub struct ProbeArtifact {
    /// The compiled probe
    pub probe: ProbeImage,
}

impl ProbeArtifact {
    /// Whether all host-visible state and IR contents agree with the freshly verified probe
    pub fn matches_module(&self, module: &warpspec_lir::ProbeModule) -> bool {
        let parts = self.probe.parts();
        let Ok(digest) = module.digest() else {
            return false;
        };
        parts.module_digest == digest
            && (parts.meta == module.meta
                || normalized(parts.meta.clone()) == normalized(module.meta.clone()))
            && parts.intern == module.intern
    }

    /// The file's bytes, stamped with this host's CPU target, `key` and the probe purpose
    pub fn encode(&self, key: &[u8]) -> Result<Vec<u8>, String> {
        frame(ImagePurpose::Probe, key, &body(self.probe.parts())?)
    }

    /// The probe `encode` wrote stamped with `key`; an error for a verdict model's file, an image
    /// that calls the checker's runtime, or one of another format, CPU target or key, or one cut
    /// short or corrupted
    ///
    /// # Safety
    ///
    /// As [`Artifact::decode`]'s
    pub unsafe fn decode(bytes: &[u8], key: &[u8]) -> Result<Self, String> {
        let mut r = unframe(bytes, key, ImagePurpose::Probe)?;
        let parts = parts(&mut r)?;
        // a probe performs no effect, as compiling it required of its module
        if parts.meta.runtime {
            return Err("a probe image that calls the checker's runtime".into());
        }
        if parts.traced.is_some() {
            return Err("a probe image that carries trace walks".into());
        }
        let probe = ProbeImage::from_parts(parts);
        if !r.0.is_empty() {
            return Err("trailing bytes in the .wscode file".into());
        }
        Ok(ProbeArtifact { probe })
    }
}

/// The body every image starts with: its metadata, Init's states, its arena seed, whether it
/// has `invariant_failed`, and its code
fn body(parts: &ImageParts) -> Result<Vec<u8>, String> {
    let mut body = Vec::with_capacity(parts.image.size() + 4096);
    let mut bare = parts.meta.clone();
    let init = std::mem::take(&mut bare.init);
    put_bytes(
        &mut body,
        &serde_json::to_vec(&bare).expect("Meta serializes"),
    )?;
    put_len(&mut body, init.len(), "initial state words")?;
    for w in &init {
        body.extend_from_slice(&w.to_le_bytes());
    }
    put_bytes(
        &mut body,
        &serde_json::to_vec(&parts.intern).expect("Intern serializes"),
    )?;
    put_bytes(&mut body, parts.module_digest.as_bytes())?;
    body.push(u8::from(parts.one_by_one));
    parts.image.encode(&mut body)?;
    match &parts.traced {
        None => body.push(0),
        Some(traced) => {
            body.push(1);
            traced.encode(&mut body)?;
        }
    }
    Ok(body)
}

/// The image [`body`] wrote
fn parts(r: &mut Reader<'_>) -> Result<ImageParts, String> {
    let mut meta = serde_json::from_slice::<warpspec_lir::ir::Meta>(r.bytes()?)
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
    let module_digest = std::str::from_utf8(r.bytes()?)
        .map_err(|_| "invalid module digest in the .wscode file")?
        .to_owned();
    if module_digest.len() != 64
        || !module_digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err("invalid module digest in the .wscode file".into());
    }
    let one_by_one = flag(r)?;
    let image = Image::decode(r)?;
    let traced = if flag(r)? {
        let traced = crate::TracedImage::decode(r, meta.runtime, module_digest.clone())?;
        if traced.words() != meta.words {
            return Err("a traced image of another state width".into());
        }
        Some(traced)
    } else {
        None
    };
    Ok(ImageParts {
        image,
        traced,
        meta,
        one_by_one,
        intern,
        module_digest,
    })
}

/// The whole file: the header naming `purpose`, then `body`
fn frame(purpose: ImagePurpose, key: &[u8], body: &[u8]) -> Result<Vec<u8>, String> {
    let target = crate::target_id().map_err(|e| e.to_string())?;
    let mut out = Vec::with_capacity(body.len() + 64 + key.len());
    out.extend_from_slice(MAGIC);
    put_u32(&mut out, FORMAT);
    out.extend_from_slice(&crate::image::IMPORT_HASH.to_le_bytes());
    put_bytes(&mut out, target.as_bytes())?;
    put_bytes(&mut out, key)?;
    out.push(purpose.tag());
    out.extend_from_slice(&(body.len() as u64).to_le_bytes());
    out.extend_from_slice(&checksum(body).to_le_bytes());
    out.extend_from_slice(body);
    Ok(out)
}

/// The body of a file [`frame`] wrote for `want` under `key`, its header checked
fn unframe<'a>(bytes: &'a [u8], key: &[u8], want: ImagePurpose) -> Result<Reader<'a>, String> {
    match checked_frame(bytes, key, want)? {
        (body, Compatibility::Native) => Ok(body),
        (_, Compatibility::OtherTarget) => {
            Err("a .wscode file compiled for another CPU target, not this host's".into())
        }
    }
}

fn checked_frame<'a>(
    bytes: &'a [u8],
    key: &[u8],
    want: ImagePurpose,
) -> Result<(Reader<'a>, Compatibility), String> {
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
    let theirs = std::str::from_utf8(r.bytes()?).map_err(|_| "invalid CPU target")?;
    let compatibility = if theirs == target {
        Compatibility::Native
    } else {
        Compatibility::OtherTarget
    };
    if r.bytes()? != key {
        return Err("a .wscode file of another key".into());
    }
    let tag = r.take(1)?[0];
    match ImagePurpose::from_tag(tag) {
        Some(got) if got == want => {}
        Some(got) => return Err(format!("a .wscode file of {got}, not {want}")),
        None => return Err(format!("a .wscode file of unknown purpose {tag}")),
    }
    let len = r.u64()?;
    let sum = r.u64()?;
    if len != r.0.len() as u64 {
        return Err("a .wscode file of the wrong length".into());
    }
    if checksum(r.0) != sum {
        return Err("a corrupted .wscode file".into());
    }
    Ok((r, compatibility))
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

#[cfg(test)]
mod tests {
    use warpspec_gen::fixtures::width;
    use warpspec_lir::{CheckCoverage, MissingChecks, PrunedChecks};

    use super::{Artifact, ImageParts, ImagePurpose, ModelImage, ProbeArtifact, body, frame};

    /// `parts` written as a file of `purpose`, as a writer that skipped the compilers' checks would
    fn forged(purpose: ImagePurpose, parts: &ImageParts) -> Vec<u8> {
        let mut body = body(parts).expect("body encodes");
        if purpose == ImagePurpose::Verdict {
            // no liveness part
            body.push(0);
        }
        frame(purpose, b"key", &body).expect("a host target")
    }

    #[test]
    fn a_missing_check_policy_is_not_a_verdict_even_with_a_valid_checksum() {
        rejects_bad_meta(|meta| {
            assert_eq!(
                meta.as_object_mut().unwrap().remove("checks"),
                Some(serde_json::json!({ "Complete": "NotNeeded" }))
            );
        });
    }

    #[test]
    fn a_misspelled_metadata_field_is_refused_even_with_a_valid_checksum() {
        rejects_bad_meta(|meta| meta["cheks"] = true.into());
    }

    fn rejects_bad_meta(change: impl FnOnce(&mut serde_json::Value)) {
        let image = ModelImage::compile(&width(1), false).unwrap();
        let mut bytes = body(image.parts()).expect("body encodes");
        let size = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
        let mut meta: serde_json::Value = serde_json::from_slice(&bytes[4..4 + size]).unwrap();
        change(&mut meta);
        let mut changed = vec![];
        super::put_bytes(&mut changed, &serde_json::to_vec(&meta).unwrap()).unwrap();
        changed.extend_from_slice(&bytes.split_off(4 + size));
        changed.push(0);
        let file = frame(ImagePurpose::Verdict, b"key", &changed).unwrap();
        // SAFETY: only the metadata changed from an image this test compiled
        assert!(unsafe { Artifact::decode(&file, b"key") }.is_err());
    }

    #[test]
    fn a_file_whose_image_its_purpose_never_compiles_is_refused() {
        let intact = ModelImage::compile(&width(1), false)
            .expect("compile")
            .parts()
            .clone();
        assert!(!intact.meta.runtime && intact.meta.checks == CheckCoverage::UNPRUNED);
        let mut unpruned = intact.clone();
        unpruned.meta.checks = CheckCoverage::Incomplete(MissingChecks::Pruned);
        let mut effects = intact.clone();
        effects.meta.runtime = true;
        let mut dropped = intact.clone();
        dropped.meta.checks =
            CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
        // SAFETY: each file holds this build's encoding of an image it compiled, its metadata
        // changed; none is loaded
        unsafe {
            assert!(Artifact::decode(&forged(ImagePurpose::Verdict, &intact), b"key").is_ok());
            assert!(ProbeArtifact::decode(&forged(ImagePurpose::Probe, &intact), b"key").is_ok());
            // a verdict keeps the checks on pruned states; a probe may leave them out
            assert_eq!(
                Artifact::decode(&forged(ImagePurpose::Verdict, &unpruned), b"key"),
                Err("a verdict image without the checks on pruned states".into())
            );
            assert!(ProbeArtifact::decode(&forged(ImagePurpose::Probe, &unpruned), b"key").is_ok());
            // a probe performs no effect; a verdict model may
            assert_eq!(
                ProbeArtifact::decode(&forged(ImagePurpose::Probe, &effects), b"key"),
                Err("a probe image that calls the checker's runtime".into())
            );
            assert!(Artifact::decode(&forged(ImagePurpose::Verdict, &effects), b"key").is_ok());
            // a probe may leave out a PROPERTY or INVARIANT; a verdict keeps every check
            assert_eq!(
                Artifact::decode(&forged(ImagePurpose::Verdict, &dropped), b"key"),
                Err("a verdict image without a check TLC makes".into())
            );
            assert!(ProbeArtifact::decode(&forged(ImagePurpose::Probe, &dropped), b"key").is_ok());
        }
    }

    #[test]
    fn matches_module_rejects_different_function_bodies_with_same_meta() {
        use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
        use warpspec_lir::ir::{Int, Liveness, Pass, Ty};

        let build = |delta: u64| {
            let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
            m.set_init(1, vec![0], 1);
            let word = Ty::Int(Int::U64);
            let count = Ty::Int(Int::U32);
            let state = Ty::Array(Box::new(word.clone()), 1);
            m.func("successors", count.clone(), true, |f| {
                let s = f.param("s", state.clone(), Pass::Ref)?;
                let mut b = f.body();
                let x = s.get().index(V::u64(0))?;
                let next = x.wrapping_add(V::u64(delta))?.rem_trunc(V::u64(10))?;
                b.sink_generated()?;
                b.sink_emit(V::array(word.clone(), vec![next])?)?;
                b.ret(V::u32(1))
            })
            .unwrap();
            m.func("invariants_hold", count, false, |f| {
                let _s = f.param("s", state.clone(), Pass::Ref)?;
                let mut b = f.body();
                b.ret(V::u32(0))
            })
            .unwrap();
            m.func("fingerprint", word, false, |f| {
                let s = f.param("s", state, Pass::Ref)?;
                let mut b = f.body();
                b.ret(s.get().index(V::u64(0))?.wrapping_add(V::u64(1))?)
            })
            .unwrap();
            warpspec_lir::verify(m.finish().unwrap()).unwrap()
        };

        let m1 = build(2);
        let m2 = build(5);
        assert_eq!(m1.meta, m2.meta);
        assert_eq!(m1.intern, m2.intern);
        assert_eq!(
            matches!(m1.live, Liveness::Lowered(_)),
            matches!(m2.live, Liveness::Lowered(_))
        );

        let artifact = Artifact {
            model: ModelImage::compile(&m1, false).expect("compile m1"),
            live: None,
        };
        let bytes = artifact.encode(b"key").expect("encode");
        // SAFETY: bytes were encoded from an image this test just compiled
        let decoded = unsafe { Artifact::decode(&bytes, b"key") }.expect("decode");
        assert!(decoded.matches_module(&m1));
        assert!(!decoded.matches_module(&m2));

        let p1 = warpspec_lir::verify_probe(m1.into_module()).unwrap();
        let p2 = warpspec_lir::verify_probe(m2.into_module()).unwrap();
        let probe = ProbeArtifact {
            probe: crate::ProbeImage::compile(&p1).expect("compile p1"),
        };
        let probe_bytes = probe.encode(b"key").expect("encode probe");
        // SAFETY: bytes were encoded from a probe image this test just compiled
        let decoded_probe =
            unsafe { ProbeArtifact::decode(&probe_bytes, b"key") }.expect("decode probe");
        assert!(decoded_probe.matches_module(&p1));
        assert!(!decoded_probe.matches_module(&p2));
    }

    #[test]
    fn rejects_invalid_module_digest_even_with_valid_checksum() {
        let intact = ModelImage::compile(&width(1), false)
            .expect("compile")
            .parts()
            .clone();
        for bad in ["", "not-a-digest", &"g".repeat(64), &"0".repeat(63)] {
            let mut parts = intact.clone();
            parts.module_digest = bad.into();
            // SAFETY: forged file holds this build's image with an invalid digest; never loaded
            unsafe {
                assert_eq!(
                    Artifact::decode(&forged(ImagePurpose::Verdict, &parts), b"key"),
                    Err("invalid module digest in the .wscode file".into())
                );
                assert_eq!(
                    ProbeArtifact::decode(&forged(ImagePurpose::Probe, &parts), b"key"),
                    Err("invalid module digest in the .wscode file".into())
                );
            }
        }
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn encode_rejects_oversized_liveness_width() {
        let model = ModelImage::compile(&width(1), false).expect("compile");
        let live = crate::LiveImage::from_parts(
            model.parts().image.clone(),
            [u32::MAX as usize + 1, 0, 0],
        );
        let artifact = Artifact {
            model,
            live: Some(live),
        };
        let err = artifact
            .encode(b"key")
            .expect_err("oversized liveness width must fail");
        assert!(err.contains("exceeds u32::MAX"), "{err}");
    }

    #[test]
    fn model_image_with_traced_validates_module_width_and_runtime() {
        use warpspec_gen::pipeline::{self, CompileOptions, CompileRequest, CompileTarget};
        use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

        let compile_spec = |body: &str| {
            let dir = tempfile::tempdir().unwrap();
            let tla = dir.path().join("M.tla");
            let cfg = dir.path().join("M.cfg");
            std::fs::write(&tla, body).unwrap();
            std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
            startup(
                &tla,
                &cfg,
                RunConfig::recorded(Options::default(), Default::default()),
                |out| {
                    let StartupOutcome::Ready(ready) = out else {
                        panic!("expected ready run");
                    };
                    let snap = ready.snapshot().unwrap().clone();
                    let input = snap
                        .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                            EffectGrant::Denied,
                        )))
                        .unwrap();
                    let package = pipeline::compile(&input, CompileOptions::default()).unwrap();
                    Ok(package.lir().expect("verdict LIR").clone())
                },
            )
            .unwrap()
        };

        let m1 = compile_spec(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n====\n",
        );
        let m2 = compile_spec(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 2) % 3\n====\n",
        );
        let m_wide = compile_spec(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y, z\nInit == x = 0 /\\ y = 0 /\\ z = 0\nNext == x' = (x + 1) % 1000000000 /\\ y' = (y + 1) % 1000000000 /\\ z' = (z + 1) % 1000000000\n====\n",
        );
        assert_ne!(m_wide.meta.words, m1.meta.words);

        let base = ModelImage::compile(&m1, false).expect("compile base");
        assert!(!base.has_traced());

        // matching module succeeds and roundtrips cleanly through .wscode
        let traced_m1 = crate::TracedImage::compile(&m1, false).expect("compile traced m1");
        let attached = base
            .clone()
            .with_traced(traced_m1)
            .expect("matching traced attaches");
        assert!(attached.has_traced());
        let artifact = Artifact {
            model: attached.clone(),
            live: None,
        };
        let encoded = artifact.encode(b"key").expect("encode");
        // SAFETY: encoded from images compiled in this test
        let decoded = unsafe { Artifact::decode(&encoded, b"key") }.expect("decode");
        assert!(decoded.model.has_traced());
        assert_eq!(decoded.model, attached);

        // different module body with identical state width is rejected
        let traced_m2 = crate::TracedImage::compile(&m2, false).expect("compile traced m2");
        let err = base
            .clone()
            .with_traced(traced_m2)
            .expect_err("different module digest must be rejected");
        assert!(err.reason.contains("different module"), "{err}");

        // different state width is rejected
        if m_wide.meta.words != m1.meta.words {
            let traced_wide =
                crate::TracedImage::compile(&m_wide, false).expect("compile traced wide");
            let err = base
                .clone()
                .with_traced(traced_wide)
                .expect_err("different state width must be rejected");
            assert!(err.reason.contains("state width"), "{err}");
        }

        // mismatched runtime requirement is rejected
        let traced_rt = crate::TracedImage::compile(&m1, true).expect("compile traced runtime");
        let err = base
            .with_traced(traced_rt)
            .expect_err("different runtime requirement must be rejected");
        assert!(err.reason.contains("runtime"), "{err}");
    }
}
