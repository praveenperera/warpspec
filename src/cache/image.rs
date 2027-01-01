//! Native code images: reading, compiling, publishing and upgrading `.wscode` entries

use super::{
    entry::{EntryFile, StagedEntry},
    key::Key,
    lease::{PublishPermit, Published, SharedLayout},
    meta::{self, JitMeta},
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
pub(super) struct StoredImage<'k> {
    key: &'k Key,
    bytes: Vec<u8>,
}

impl<'k> StoredImage<'k> {
    pub(super) fn read(layout: &SharedLayout, key: &'k Key) -> Option<Self> {
        let bytes = EntryFile::Code.read(layout.root(), key).ok()?;
        Some(Self { key, bytes })
    }

    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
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

/// One verdict package's code image in the cache at `root`
pub(super) struct ImageEntry<'a> {
    pub(super) root: &'a Path,
    pub(super) key: &'a Key,
    pub(super) verdict: VerdictPackage<'a>,
    pub(super) limits: Limits,
}

impl<'a> ImageEntry<'a> {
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
        EntryFile::Code.touch(&layout, self.key);
        let wrote_meta = self.sync_meta(&layout, &image);
        drop(layout);
        if wrote_meta {
            self.limits.trim(self.root);
        }
        Ok(Some(artifact))
    }

    /// The image and whether the cache already held it, compiling and publishing it on a miss
    pub(super) fn cached_or_compiled(&self, trace: TraceCode) -> Result<(Artifact, bool)> {
        if let Some(artifact) = self.cached(trace)? {
            return Ok((artifact, true));
        }
        let artifact = self.compile(trace)?;
        if !self.limits.keeps_images() {
            return Ok((artifact, false));
        }
        let published = self.publish(artifact, trace)?;
        self.limits.trim(self.root);
        Ok((published, false))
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
    fn usable(
        &self,
        layout: &SharedLayout,
        trace: TraceCode,
    ) -> Option<(StoredImage<'a>, Artifact)> {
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
        if meta::is_current(layout, self.key, image.bytes()) {
            return false;
        }
        let Ok(permit) = layout.publish_permit() else {
            return false;
        };
        let Some((image, _)) = self.usable(layout, TraceCode::Lazy) else {
            return false;
        };
        meta::repair(
            layout,
            permit,
            self.key,
            self.verdict.package,
            image.bytes(),
        )
    }

    /// Publishes the freshly compiled `artifact`, or gives the image another check published
    /// meanwhile, so an image without trace code never replaces one with it
    pub(super) fn publish(&self, artifact: Artifact, trace: TraceCode) -> Result<Artifact> {
        let encoded = artifact.encode(self.key.bytes()).map_err(|e| eyre!(e))?;
        if !EntryFile::Code.admits(&encoded) {
            return Ok(artifact);
        }
        let layout = SharedLayout::hold(self.root)?;
        let permit = layout.publish_permit()?;
        if let Some((image, winner)) = self.usable(&layout, trace) {
            EntryFile::Code.touch(&layout, self.key);
            meta::repair(
                &layout,
                permit,
                self.key,
                self.verdict.package,
                image.bytes(),
            );
            return Ok(winner);
        }
        let meta = JitMeta::of(self.verdict.package, &encoded).and_then(|m| m.encode(self.key));
        publish_pair(&layout, permit, self.key, &encoded, meta.as_deref())?;
        Ok(artifact)
    }
}

fn publish_pair(
    layout: &SharedLayout,
    permit: PublishPermit<'_>,
    key: &Key,
    image: &[u8],
    meta: Option<&[u8]>,
) -> Result<Published> {
    let entry = StagedEntry::Image {
        image: EntryFile::Code.stage(layout, key, image)?,
        meta: meta.and_then(|bytes| EntryFile::Meta.stage(layout, key, bytes).ok()),
    };
    Ok(permit.publish(entry)?)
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
    let upgrade = SharedLayout::hold(root)
        .ok()
        .and_then(|layout| upgrade(&layout, limits, key, traced, package));
    match upgrade {
        None => false,
        Some(Upgrade::AlreadyWhole) => true,
        Some(Upgrade::Wrote) => {
            limits.trim(root);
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
    let old_meta = JitMeta::read(layout.root(), key).filter(|m| m.describes(stored.bytes()));
    let fits = |image: &[u8], meta: &[u8]| {
        limits.fits_budget((image.len() as u64).saturating_add(meta.len() as u64))
    };
    if artifact.model.has_traced() {
        if old_meta.is_some() {
            return Some(Upgrade::AlreadyWhole);
        }
        let meta = JitMeta::of(package?, stored.bytes())?.encode(key)?;
        if !fits(stored.bytes(), &meta) {
            return None;
        }
        let staged = EntryFile::Meta.stage(layout, key, &meta).ok()?;
        permit.publish(StagedEntry::Meta(staged)).ok()?;
        return Some(Upgrade::Wrote);
    }
    artifact.model = artifact.model.with_traced(traced).ok()?;
    let image = artifact.encode(key.bytes()).ok()?;
    let meta = match old_meta {
        Some(old) => old.for_image(&image),
        None => JitMeta::of(package?, &image)?,
    }
    .encode(key)?;
    if !EntryFile::Code.admits(&image) || !fits(&image, &meta) {
        return None;
    }
    let published = publish_pair(layout, permit, key, &image, Some(&meta)).ok()?;
    (published == Published::Whole).then_some(Upgrade::Wrote)
}
