//! Where each cache entry lives, what marks it as warpspec's, and what may be stored as one

use super::{
    frame::{META_MAGIC, WARM_MAGIC},
    inventory,
    key::Key,
    lease::SharedLayout,
    nvrtc::STAGING,
};
use color_eyre::eyre::{Result, ensure};
use std::{
    fs::File,
    io::{self, Read},
    path::Path,
};
use warpspec_cachefile::{CacheDir, Replace, StagedFile, partial_of, touch_if_stale};
use warpspec_cranelift::wscode;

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
    /// The directory under the cache root that holds the entries
    pub(super) const fn place(self) -> &'static str {
        match self {
            Self::Code => "v1/code",
            Self::Meta => "v1/meta",
            Self::Warm => "v1/warm",
        }
    }

    pub(super) fn dir(self, root: &Path) -> CacheDir {
        CacheDir::under(root, self.place())
    }

    /// The first bytes of every whole file of this kind
    fn magic(self) -> &'static [u8] {
        match self {
            Self::Code => wscode::MAGIC,
            Self::Meta => META_MAGIC,
            Self::Warm => WARM_MAGIC,
        }
    }

    /// Whether warpspec wrote `file`, which has the name of an entry of this kind. A name alone
    /// proves nothing, so a file without the header is somebody else's: no write replaces it and
    /// no cleanup removes it. A damaged one with the header is still warpspec's
    pub(super) fn owns(self, file: &mut File) -> bool {
        Extent::Whole.starts(file, self.magic())
    }

    /// Whether warpspec staged `file`, which a killed writer may have left anywhere in its
    /// first bytes
    pub(super) fn owns_staged(self, file: &mut File) -> bool {
        Extent::Staged.starts(file, self.magic())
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

/// How much of a file its writer is known to have written
#[derive(Clone, Copy)]
enum Extent {
    Whole,
    /// Any part, none included
    Staged,
}

impl Extent {
    /// Whether `file` starts as one with this `header` does, as far as it was written
    fn starts(self, file: &mut File, header: &[u8]) -> bool {
        let mut head = vec![];
        file.take(header.len() as u64)
            .read_to_end(&mut head)
            .is_ok_and(|_| match self {
                Self::Whole => head == header,
                Self::Staged => header.starts_with(&head),
            })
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
    pub(super) fn stage(&self, root: &Path) -> io::Result<StagedEntryFile> {
        Ok(StagedEntryFile {
            kind: self.file,
            file: self
                .file
                .dir(root)
                .stage(self.file.name(self.key), &self.bytes)?,
        })
    }
}

/// One entry's file, written but not yet under its name
pub(super) struct StagedEntryFile {
    kind: EntryFile,
    file: StagedFile,
}

impl StagedEntryFile {
    /// Gives the file its name. Fails, leaving what stands there alone, when that is not a file
    /// warpspec wrote ([`EntryFile::owns`])
    pub(super) fn publish(self) -> io::Result<()> {
        let Self { kind, file } = self;
        file.publish(Replace::Owned(&|found| kind.owns(found)))
    }
}

/// A kind of entry kept as one directory per name. A marker in it says who made it, and its
/// contents whether anything else was put in it since ([`inventory`])
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EntryTree {
<<<<<<< HEAD
    /// A model's rustc runner, by its key. Older releases kept a model's sources there too
||||||| 3e86a7b80
    /// A model's rustc runner, by its key
=======
    /// A model's runner that rustc built, by its key. Releases before 0.5.0 wrote these and the
    /// next two, which nothing reads now
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    Runner,
    /// A directory runners were built in, by the hash of the runtime sources
    Target,
<<<<<<< HEAD
    /// An NVRTC install, by its version and platform, or the one being unpacked
||||||| 3e86a7b80
    /// An NVRTC install, by its version and platform
=======
    /// The runtime sources 0.4.0 built runners from, by their hash
    Runtime,
    /// An NVRTC install, by its version and platform
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    Nvrtc,
    /// The runtime sources older releases built runners with, by their hash
    Runtime,
    /// The modules older releases gave the generator, by their hash
    Bundled,
}

/// Which releases wrote the directory an entry is in
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Layout {
    /// Under `v1/`, or `nvrtc/` beside it: every directory is marked
    Current,
    /// Directly under the cache root, by releases that did not mark what they made
    Old,
}

/// The cargo target directory of the releases that built every runner in one
pub(super) const SHARED_BUILD: &str = "target";

/// Whether `dir`, named [`SHARED_BUILD`], is the one runners were built in. It has no marker, so
/// a Rust project's own `target/`, which has a `Cargo.toml` beside it, is never taken for it
pub(super) fn owns_shared_build(dir: &Path) -> bool {
    let is_project = dir
        .parent()
        .is_none_or(|parent| parent.join("Cargo.toml").symlink_metadata().is_ok());
    !is_project
        && inventory::holds_host_artifact(dir)
        && inventory::is_build_tree(dir, EntryTree::Target.marker("").file)
}

/// A file older releases kept per key and this one neither reads nor writes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OldRecord {
    /// What the generator made of a spec and cfg
    Inputs,
    /// The SHA-256 of a generator executable
    Digest,
}

impl OldRecord {
    pub(super) const fn place(self) -> &'static str {
        match self {
            Self::Inputs => "v1/inputs",
            Self::Digest => "v1/digests",
        }
    }

    /// Whether warpspec wrote the file `name` of `dir`, whole or staged
    pub(super) fn owns(self, dir: &CacheDir, name: &str) -> bool {
        let staged = partial_of(name);
        let leaf = staged.unwrap_or(name);
        let (key, len, header) = match self {
            Self::Inputs => (
                leaf.strip_suffix(".json"),
                64,
                &br#"{"warpspec_cache":"warpspec-inputs-v1","generated":{"#[..],
            ),
            Self::Digest => (Some(leaf), 32, &b"warpspec-digest-v1\n"[..]),
        };
        let extent = staged.map_or(Extent::Whole, |_| Extent::Staged);
        key.is_some_and(|key| inventory::is_lower_hex(key, len))
            && dir
                .open_regular(name)
                .is_ok_and(|mut file| extent.starts(&mut file, header))
    }
}

impl EntryTree {
    /// The directory under the cache root that holds the entries
    pub(super) const fn place(self) -> &'static str {
        match self {
            Self::Runner => "v1/models",
            Self::Target => "v1/targets",
            Self::Runtime => "v1/runtime",
            Self::Nvrtc => "nvrtc",
            Self::Runtime => "v1/runtime",
            Self::Bundled => "v1/bundled",
        }
    }

    #[cfg(test)]
    pub(super) fn entry(self, root: &Path, name: &str) -> MarkedDir {
        MarkedDir {
            dir: CacheDir::under(root, Path::new(self.place()).join(name)),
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
<<<<<<< HEAD
            // the rest are marked by a manifest, which goes on to list the files
||||||| 3e86a7b80
            // the marker goes on to list the files of the install
=======
            // the markers of both trees go on to list their files
            Self::Runtime => (".complete", format!("warpspec-tree-v1\nruntime {name}\n")),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            Self::Nvrtc => (
                ".warpspec-nvrtc",
                format!("warpspec-tree-v1\nnvrtc {name}\n"),
            ),
            Self::Runtime => (".complete", format!("warpspec-tree-v1\nruntime {name}\n")),
            Self::Bundled => (".complete", format!("warpspec-tree-v1\nbundled {name}\n")),
        };
        Marker { file, text }
    }

    /// Whether the marker in `dir` names it as the entry `name`, without reading what it holds
    pub(super) fn is_marked(self, name: &str, dir: &CacheDir) -> bool {
        self.marker(name).heads(dir)
    }

    /// Whether `dir`, named `name`, is warpspec's entry of this kind and holds nothing else. A
    /// directory with a file warpspec does not know is somebody's, whatever its marker says
    pub(super) fn owns(self, name: &str, dir: &Path, layout: Layout) -> bool {
        let is_hash = || matches!(name.len(), 16 | 20 | 64) && is_lower_hex(name);
        let marker = self.marker(name);
        let marked = || marker.marks(&CacheDir::root(dir));
        match self {
<<<<<<< HEAD
            Self::Runner => {
                is_hash()
                    && (marked() || layout == Layout::Old && inventory::holds_model_file(dir))
                    && inventory::is_model_tree(dir, marker.file)
            }
            Self::Target => {
                is_hash()
                    && (marked() || layout == Layout::Old && inventory::holds_host_artifact(dir))
                    && inventory::is_build_tree(dir, marker.file)
            }
            Self::Nvrtc => {
                // an install being unpacked lists nothing yet
                if name == STAGING {
                    return marked();
                }
                // a later install set one aside as `.<name>.replaced`
                let installed = name
                    .strip_prefix('.')
                    .and_then(|n| n.strip_suffix(".replaced"))
                    .unwrap_or(name);
                is_nvrtc_name(installed) && self.marker(installed).lists(dir)
            }
            Self::Runtime | Self::Bundled => {
                is_hash()
                    && (marker.lists(dir)
                        || layout == Layout::Old && inventory::is_named_runtime(dir, name))
            }
||||||| 3e86a7b80
            Self::Runner | Self::Target => is_hash() && marker.marks(dir),
            Self::Nvrtc => {
                is_nvrtc_name(name)
                    && marker
                        .read(dir)
                        .is_some_and(|text| text.starts_with(&marker.text))
            }
=======
            Self::Runner | Self::Target => is_hash() && marker.marks(dir),
            Self::Runtime => is_hash() && marker.heads(dir),
            Self::Nvrtc => is_nvrtc_name(name) && marker.heads(dir),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    }
}

fn is_lower_hex(name: &str) -> bool {
    inventory::is_lower_hex(name, name.len())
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

/// The file in an entry directory that says warpspec made the directory
pub(super) struct Marker {
    pub(super) file: &'static str,
    pub(super) text: String,
}

impl Marker {
    pub(super) fn marks(&self, dir: &CacheDir) -> bool {
        let mut text = vec![];
        dir.open_regular(self.file)
            .and_then(|file| file.take(self.text.len() as u64 + 1).read_to_end(&mut text))
            .is_ok_and(|_| text == self.text.as_bytes())
    }

    /// Whether the marker starts as this one does, whatever files it goes on to list
    fn heads(&self, dir: &CacheDir) -> bool {
        let mut head = vec![];
        dir.open_regular(self.file)
            .and_then(|file| file.take(self.text.len() as u64).read_to_end(&mut head))
            .is_ok_and(|_| head == self.text.as_bytes())
    }

    /// Whether the marker is a manifest that lists exactly what `dir` holds
    fn lists(&self, dir: &Path) -> bool {
        let (version, title) = self.text.split_once('\n').unwrap_or_default();
        inventory::is_listed_tree(dir, self.file, version, title.trim_end())
    }

    /// Whether the marker file in `dir` starts as this one does
    fn heads(&self, dir: &CacheDir) -> bool {
        self.read(dir)
            .is_some_and(|text| text.starts_with(&self.text))
    }
}
