//! Where each cache entry lives, what marks it as warpspec's, and how a staged one is committed

use super::{key::Key, lease::Published, lease::SharedLayout};
use color_eyre::eyre::{Result, ensure};
use std::{
    io::{self, Read},
    path::Path,
};
use warpspec_cachefile::{CacheDir, Replace, StagedFile, touch_if_stale};

/// A kind of entry kept as one file per key
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EntryFile {
    /// A native code image
    Code,
    /// The metadata of the code image with the same key
    Meta,
    /// What startup found for a spec and cfg, naming the code image it pairs with
    Warm,
}

impl EntryFile {
    pub(super) const ALL: [Self; 3] = [Self::Code, Self::Meta, Self::Warm];

    pub(super) fn dir(self, root: &Path) -> CacheDir {
        CacheDir::under(
            root,
            match self {
                Self::Code => "v1/code",
                Self::Meta => "v1/meta",
                Self::Warm => "v1/warm",
            },
        )
    }

    fn extension(self) -> &'static str {
        match self {
            Self::Code => ".wscode",
            Self::Meta => ".wsmeta",
            Self::Warm => ".wswarm",
        }
    }

    /// The largest file of this kind that is read or written
    fn max_bytes(self) -> u64 {
        match self {
            Self::Code => 512 << 20,
            Self::Meta => 64 << 20,
            Self::Warm => 4 << 20,
        }
    }

    pub(super) fn admits(self, bytes: &[u8]) -> bool {
        bytes.len() as u64 <= self.max_bytes()
    }

    fn name(self, key: &Key) -> String {
        format!("{key}{}", self.extension())
    }

    /// The key the file name `name` gives, none when it does not name this kind of entry
    pub(super) fn key_of(self, name: &str) -> Option<Key> {
        name.strip_suffix(self.extension()).and_then(Key::parse)
    }

    pub(crate) fn read(self, root: &Path, key: &Key) -> Result<Vec<u8>> {
        let name = self.name(key);
        let file = self.dir(root).open_regular(&name)?;
        let max = self.max_bytes();
        let mut bytes = vec![];
        file.take(max + 1).read_to_end(&mut bytes)?;
        ensure!(self.admits(&bytes), "oversized cache entry {name}");
        Ok(bytes)
    }

    pub(super) fn exists(self, layout: &SharedLayout, key: &Key) -> bool {
        self.dir(layout.root()).open_regular(self.name(key)).is_ok()
    }

    /// Marks the entry as used, which eviction orders by
    pub(super) fn touch(self, layout: &SharedLayout, key: &Key) {
        if let Ok(file) = self.dir(layout.root()).open_regular(self.name(key)) {
            touch_if_stale(&file);
        }
    }

    pub(super) fn stage(
        self,
        layout: &SharedLayout,
        key: &Key,
        bytes: &[u8],
    ) -> io::Result<StagedFile> {
        self.dir(layout.root()).stage(self.name(key), bytes)
    }
}

/// A whole entry written but not yet visible to any reader. Only
/// [`PublishPermit::publish`](super::lease::PublishPermit::publish) makes it visible, and
/// dropping it instead removes what was written
#[must_use = "a staged entry is removed when dropped unpublished"]
pub(crate) enum StagedEntry {
    Image {
        image: StagedFile,
        /// None when the image has no metadata a warm check could use
        meta: Option<StagedFile>,
    },
    Meta(StagedFile),
    Warm(StagedFile),
    Runner {
        exe: StagedFile,
        /// Names the bytes of `exe`, so a runner without its stamp is never run
        stamp: StagedFile,
    },
}

impl StagedEntry {
    /// Renames each file into place, the one that completes the entry last. Each destination
    /// sits in a directory of warpspec's own, where the name alone proves ownership
    pub(super) fn commit(self) -> io::Result<Published> {
        match self {
            Self::Image { image, meta } => {
                image.publish(Replace::Any)?;
                // metadata names the image it describes, so an earlier image's is never used
                Ok(match meta.map(|m| m.publish(Replace::Any)) {
                    Some(Ok(())) => Published::Whole,
                    Some(Err(_)) | None => Published::ImageOnly,
                })
            }
            Self::Meta(file) | Self::Warm(file) => {
                file.publish(Replace::Any)?;
                Ok(Published::Whole)
            }
            Self::Runner { exe, stamp } => {
                exe.publish(Replace::Any)?;
                stamp.publish(Replace::Any)?;
                Ok(Published::Whole)
            }
        }
    }
}

/// The file in an entry directory that proves the directory is warpspec's
pub(super) struct Marker {
    pub(super) file: &'static str,
    pub(super) text: String,
}

impl Marker {
    /// Of the runner entry named `key`
    pub(super) fn model(key: &str) -> Self {
        Self {
            file: ".warpspec-model",
            text: format!("warpspec-model\n{key}\n"),
        }
    }

    /// Of the shared build directory named `tree`
    pub(super) fn target(tree: &str) -> Self {
        Self {
            file: ".warpspec-target",
            text: format!("warpspec-host-target\n{tree}\n"),
        }
    }

    /// Of the NVRTC tree named `name`, whose marker goes on to list its files
    pub(super) fn nvrtc(name: &str) -> Self {
        Self {
            file: ".warpspec-nvrtc",
            text: format!("warpspec-tree-v1\nnvrtc {name}\n"),
        }
    }

    /// The marker file's text in `dir`, none when it is missing, foreign or not text
    pub(super) fn read(&self, dir: &CacheDir) -> Option<String> {
        let mut text = String::new();
        dir.open_regular(self.file)
            .ok()?
            .read_to_string(&mut text)
            .ok()?;
        Some(text)
    }

    pub(super) fn marks(&self, dir: &CacheDir) -> bool {
        self.read(dir).is_some_and(|text| text == self.text)
    }
}
