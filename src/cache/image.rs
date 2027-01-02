//! Native code images: reading, compiling, publishing and upgrading `.wscode` entries

use super::{
    entry::{Encoded, EntryFile},
    key::Key,
    lease::{PublishPermit, Published, SharedLayout, StagedEntry},
    meta::JitMeta,
    policy::Limits,
};
use color_eyre::eyre::{Result, eyre};
use std::path::Path;
use warpspec_cranelift::{
    LiveImage, ModelImage, TracedImage,
    wscode::{Artifact, Compatibility},
};
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_lir::VerifiedModule;

/// Whether an image must hold its trace walks or leave a walk to compile them when it needs them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TraceCode {
    Lazy,
    Eager,
}

/// The encoded image the cache holds under a key, whose bytes came from nowhere else
pub(super) struct StoredImage<'l> {
    layout: &'l SharedLayout,
    key: &'l Key,
    bytes: Vec<u8>,
}

impl<'l> StoredImage<'l> {
    pub(super) fn read(layout: &'l SharedLayout, key: &'l Key) -> Option<Self> {
        let bytes = EntryFile::Code.read(layout.root(), key).ok()?;
        Some(Self { layout, key, bytes })
    }

    /// The metadata the cache holds of exactly this image, which is the only one it may be
    /// run by
    pub(super) fn meta(&self) -> Option<JitMeta> {
        JitMeta::paired(self.layout, self.key, &self.bytes)
    }

    /// Marks the image as used
    pub(super) fn touch(&self) {
        EntryFile::Code.touch(self.layout, self.key);
    }

    /// Marks the image's metadata as used
    pub(super) fn touch_meta(&self) {
        EntryFile::Meta.touch(self.layout, self.key);
    }

    /// Publishes the image's metadata, made from its `package`, unless it is there already.
    /// Whether this wrote any
    fn repair_meta(&self, permit: PublishPermit<'_>, package: &CompiledPackage) -> bool {
        if self.meta().is_some() {
            self.touch_meta();
            return false;
        }
        JitMeta::of(package, &self.bytes)
            .and_then(|meta| meta.encode(self.key))
            .and_then(|meta| permit.stage(&meta).ok())
            .is_some_and(|staged| staged.publish().is_ok())
    }

    /// Whether the image is intact and runs on this CPU target, without loading it
    pub(super) fn is_native(&self) -> bool {
        matches!(
            Artifact::inspect(&self.bytes, self.key.bytes()),
            Ok(Compatibility::Native)
        )
    }

    /// The image, none when it is damaged or of another format, CPU target or key
    pub(super) fn load(&self) -> Option<Artifact> {
        // SAFETY: the bytes were read from this user's compiler cache under this key, and the
        // frame's checksum binds them to it
        unsafe { Artifact::decode(&self.bytes, self.key.bytes()) }.ok()
    }
}

/// A compiled package known to hold the verified module of a verdict
#[derive(Clone, Copy)]
pub(super) struct VerdictPackage<'p> {
    package: &'p CompiledPackage,
    module: &'p VerifiedModule,
}

impl<'p> VerdictPackage<'p> {
    pub(super) fn of(package: &'p CompiledPackage) -> Option<Self> {
        let module = package.lir()?;
        Some(Self { package, module })
    }

    pub(super) fn compiled(self) -> &'p CompiledPackage {
        self.package
    }
}

/// What one request for a code image did with the cache
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CacheOutcome {
    /// The cache held the image, so nothing was compiled
    Hit,
    /// Compiled, and now in the cache
    Published,
    /// Compiled, but another check published the image meanwhile, which is the one given
    LostRace,
    /// Compiled, and too large to keep
    TooLarge,
    /// Compiled, as the limits keep no image
    Disabled,
    /// Compiled, and not kept: the cache could not be written, or a file warpspec did not write
    /// has the name of the entry
    NotKept,
}

/// One verdict package's code image in the cache at `root`
pub(super) struct ImageEntry<'a> {
    pub(super) root: &'a Path,
    pub(super) key: &'a Key,
    pub(super) verdict: VerdictPackage<'a>,
    pub(super) limits: Limits,
}

impl ImageEntry<'_> {
    /// The image the cache already holds, none on a miss. A hit writes the image's metadata
    /// when it has none
    pub(super) fn cached(&self, trace: TraceCode) -> Result<Option<Artifact>> {
        if !self.limits.keeps_images() {
            return Ok(None);
        }
        let layout = SharedLayout::hold(self.root)?;
        let Some((image, artifact)) = self.usable(&layout, trace) else {
            return Ok(None);
        };
        image.touch();
        if self.sync_meta(&layout, &image) {
            self.limits.trim(layout.release());
        }
        Ok(Some(artifact))
    }

    /// The image, compiled and published on a miss, and what that did with the cache
    pub(super) fn cached_or_compiled(&self, trace: TraceCode) -> Result<(Artifact, CacheOutcome)> {
        if let Some(artifact) = self.cached(trace)? {
            return Ok((artifact, CacheOutcome::Hit));
        }
        let artifact = self.compile(trace)?;
        if !self.limits.keeps_images() {
            return Ok((artifact, CacheOutcome::Disabled));
        }
        self.publish(artifact, trace)
    }

    pub(super) fn compile(&self, trace: TraceCode) -> Result<Artifact> {
        let m = self.verdict.module;
        let runtime = m.meta.runtime;
        Ok(Artifact {
            model: match trace {
                TraceCode::Eager => ModelImage::compile_with_traced(m, runtime)?,
                TraceCode::Lazy => ModelImage::compile(m, runtime)?,
            },
            live: LiveImage::compile(m)?,
        })
    }

    /// The stored image of exactly this module, with the trace code `trace` asks for
    fn usable<'l>(
        &'l self,
        layout: &'l SharedLayout,
        trace: TraceCode,
    ) -> Option<(StoredImage<'l>, Artifact)> {
        let image = StoredImage::read(layout, self.key)?;
        let artifact = image.load()?;
        let has_trace = trace == TraceCode::Lazy
            || self.verdict.module.shape().is_none()
            || artifact.model.has_traced();
        (artifact.matches_module(self.verdict.module) && has_trace).then_some((image, artifact))
    }

    /// Publishes metadata for the stored image when its own is missing or another image's. A
    /// full hit takes no permit
    fn sync_meta(&self, layout: &SharedLayout, image: &StoredImage<'_>) -> bool {
        if image.meta().is_some() {
            image.touch_meta();
            return false;
        }
        let Ok(permit) = layout.publish_permit() else {
            return false;
        };
        // another check may have replaced the image before this one got the permit
        self.usable(layout, TraceCode::Lazy)
            .is_some_and(|(image, _)| image.repair_meta(permit, self.verdict.package))
    }

    /// Publishes the freshly compiled `artifact`, or gives the image another check published
    /// meanwhile, so an image without trace code never replaces one with it
    pub(super) fn publish(
        &self,
        artifact: Artifact,
        trace: TraceCode,
    ) -> Result<(Artifact, CacheOutcome)> {
        let bytes = artifact.encode(self.key.bytes()).map_err(|e| eyre!(e))?;
        let Some(encoded) = EntryFile::Code.encoded(self.key, bytes) else {
            return Ok((artifact, CacheOutcome::TooLarge));
        };
        let layout = SharedLayout::hold(self.root)?;
        let permit = layout.publish_permit()?;
        let published = match self.usable(&layout, trace) {
            Some((image, winner)) => {
                image.touch();
                image.repair_meta(permit, self.verdict.package);
                (winner, CacheOutcome::LostRace)
            }
            None => {
                let meta = JitMeta::of(self.verdict.package, encoded.bytes())
                    .and_then(|meta| meta.encode(self.key));
                let kept = permit
                    .stage_image(&encoded, meta.as_ref())
                    .and_then(StagedEntry::publish);
                match kept {
                    Ok(Published::Whole | Published::ImageOnly) => {
                        (artifact, CacheOutcome::Published)
                    }
                    Err(_) => return Ok((artifact, CacheOutcome::NotKept)),
                }
            }
        };
        self.limits.trim(layout.release());
        Ok(published)
    }
}

/// What a trace code upgrade did to an entry that now holds trace code and its metadata
enum Upgrade {
    AlreadyWhole,
    Wrote,
}

/// Adds the lazily compiled `traced` walks to the image the cache holds under `key`. Whether
/// the cache holds an image with trace code and its metadata afterwards
pub(super) fn persist_traced(
    root: &Path,
    limits: Limits,
    key: &Key,
    traced: TracedImage,
    package: Option<&CompiledPackage>,
) -> bool {
    if !limits.keeps_images() {
        return false;
    }
    let Ok(layout) = SharedLayout::hold(root) else {
        return false;
    };
    match upgrade(&layout, limits, key, traced, package) {
        None => false,
        Some(Upgrade::AlreadyWhole) => true,
        Some(Upgrade::Wrote) => {
            limits.trim(layout.release());
            SharedLayout::hold(root).is_ok_and(|layout| {
                EntryFile::Code.exists(&layout, key) && EntryFile::Meta.exists(&layout, key)
            })
        }
    }
}

/// None when the entry is missing, damaged or another module's, its metadata cannot be made, or
/// the upgraded pair would not fit `limits`, each of which leaves the entry as it was
fn upgrade(
    layout: &SharedLayout,
    limits: Limits,
    key: &Key,
    traced: TracedImage,
    package: Option<&CompiledPackage>,
) -> Option<Upgrade> {
    let permit = layout.publish_permit().ok()?;
    let stored = StoredImage::read(layout, key)?;
    let mut artifact = stored.load()?;
    if let Some(module) = package.and_then(CompiledPackage::lir)
        && !artifact.matches_module(module)
    {
        return None;
    }
    let old_meta = stored.meta();
    let fits = |image: &[u8], meta: &Encoded<'_>| {
        limits.fits_budget((image.len() as u64).saturating_add(meta.bytes().len() as u64))
    };
    if artifact.model.has_traced() {
        if old_meta.is_some() {
            return Some(Upgrade::AlreadyWhole);
        }
        let meta = JitMeta::of(package?, &stored.bytes)?.encode(key)?;
        if !fits(&stored.bytes, &meta) {
            return None;
        }
        permit.stage(&meta).ok()?.publish().ok()?;
        return Some(Upgrade::Wrote);
    }
    artifact.model = artifact.model.with_traced(traced).ok()?;
    let image = EntryFile::Code.encoded(key, artifact.encode(key.bytes()).ok()?)?;
    let meta = match old_meta {
        Some(old) => old.for_image(image.bytes()),
        None => JitMeta::of(package?, image.bytes())?,
    }
    .encode(key)?;
    if !fits(image.bytes(), &meta) {
        return None;
    }
    match permit
        .stage_image(&image, Some(&meta))
        .ok()?
        .publish()
        .ok()?
    {
        Published::Whole => Some(Upgrade::Wrote),
        Published::ImageOnly => None,
    }
}
