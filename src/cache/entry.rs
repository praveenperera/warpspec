//! Where each cache entry lives, what marks it as warpspec's, and what may be stored as one

use super::{key::Key, lease::SharedLayout};
use color_eyre::eyre::{Result, ensure};
use std::{
    io::{self, Read},
    path::Path,
};
use warpspec_cachefile::{CacheDir, StagedFile, touch_if_stale};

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

    /// `bytes` as the entry of this kind under `key`, which they were encoded for, none when
    /// they are more than a reader takes
    pub(super) fn encoded(self, key: &Key, bytes: Vec<u8>) -> Option<Encoded<'_>> {
        (bytes.len() as u64 <= self.max_bytes()).then_some(Encoded {
            file: self,
            key,
            bytes,
        })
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
        ensure!(bytes.len() as u64 <= max, "oversized cache entry {name}");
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
}

/// The bytes of one entry no reader refuses for their size, with where they belong
pub(super) struct Encoded<'k> {
    file: EntryFile,
    key: &'k Key,
    bytes: Vec<u8>,
}

impl Encoded<'_> {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Writes the bytes where no reader looks. Only [`super::lease`] calls this, for an entry
    /// its permit then publishes
    pub(super) fn stage(&self, root: &Path) -> io::Result<StagedFile> {
        self.file
            .dir(root)
            .stage(self.file.name(self.key), &self.bytes)
    }
}

/// A kind of entry kept as one directory per name, which a marker in it proves is warpspec's
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EntryTree {
    /// A model's runner that rustc built, by its key. Releases before 0.5.0 wrote these and the
    /// next two, which nothing reads now
    Runner,
    /// A directory runners were built in, by the hash of the runtime sources
    Target,
    /// The runtime sources 0.4.0 built runners from, by their hash
    Runtime,
    /// An NVRTC install, by its version and platform
    Nvrtc,
}

impl EntryTree {
    /// The directory under the cache root that holds the entries
    pub(super) fn dir(self) -> &'static str {
        match self {
            Self::Runner => "v1/models",
            Self::Target => "v1/targets",
            Self::Runtime => "v1/runtime",
            Self::Nvrtc => "nvrtc",
        }
    }

    #[cfg(test)]
    pub(super) fn entry(self, root: &Path, name: &str) -> MarkedDir {
        MarkedDir {
            dir: CacheDir::under(root, Path::new(self.dir()).join(name)),
            marker: self.marker(name),
        }
    }

    fn marker(self, name: &str) -> Marker {
        let (file, text) = match self {
            Self::Runner => (".warpspec-model", format!("warpspec-model\n{name}\n")),
            Self::Target => (
                ".warpspec-target",
                format!("warpspec-host-target\n{name}\n"),
            ),
            // the markers of both trees go on to list their files
            Self::Runtime => (".complete", format!("warpspec-tree-v1\nruntime {name}\n")),
            Self::Nvrtc => (
                ".warpspec-nvrtc",
                format!("warpspec-tree-v1\nnvrtc {name}\n"),
            ),
        };
        Marker { file, text }
    }

    /// Whether `dir`, named `name`, is warpspec's entry of this kind
    pub(super) fn owns(self, name: &str, dir: &CacheDir) -> bool {
        let is_hash =
            || matches!(name.len(), 16 | 20 | 64) && name.bytes().all(|b| b.is_ascii_hexdigit());
        let marker = self.marker(name);
        match self {
            Self::Runner | Self::Target => is_hash() && marker.marks(dir),
            Self::Runtime => is_hash() && marker.heads(dir),
            Self::Nvrtc => is_nvrtc_name(name) && marker.heads(dir),
        }
    }
}

/// `<major>.<minor>.<patch>-<platform>`
fn is_nvrtc_name(name: &str) -> bool {
    name.split_once('-').is_some_and(|(version, platform)| {
        version.split('.').count() == 3
            && version.split('.').all(|n| n.parse::<u32>().is_ok())
            && !platform.is_empty()
    })
}

/// Where one entry of an [`EntryTree`] belongs, with the marker that proves one there is it
#[cfg(test)]
pub(super) struct MarkedDir {
    pub(super) dir: CacheDir,
    pub(super) marker: Marker,
}

/// The file in an entry directory that proves the directory is warpspec's
pub(super) struct Marker {
    pub(super) file: &'static str,
    pub(super) text: String,
}

impl Marker {
    /// The marker file's text in `dir`, none when it is missing, foreign or not text
    fn read(&self, dir: &CacheDir) -> Option<String> {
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

    /// Whether the marker file in `dir` starts as this one does
    fn heads(&self, dir: &CacheDir) -> bool {
        self.read(dir)
            .is_some_and(|text| text.starts_with(&self.text))
    }
}
