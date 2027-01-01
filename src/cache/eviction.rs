//! Finds the entries warpspec owns in a cache and removes them, oldest first
//!
//! [`scan`] lists only what a marker, header or key name proves is warpspec's, and [`trim`]
//! removes from that list. Removing takes the layout to itself, so every entry it sees is either
//! published or abandoned by a process that was killed, and it skips a runner that is leased

use super::{
    entry::{EntryFile, Marker},
    frame::{META_MAGIC, WARM_HEADER_LEN, paired_code_key},
    kernel::kernel_dir,
    key::Key,
    lease::{ArtifactLease, ExclusiveLayout},
};
use crate::device::CudaCompiler;
use std::{
    collections::HashMap,
    fs,
    io::{self, Read},
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};
use warpspec_cachefile::{CacheDir, ExistingDir, partial_of};
use warpspec_cuda::compile::{KERNEL_HEAD, is_kernel_head};

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Area {
    Models,
    Code,
    Target,
    Nvrtc,
}

/// What an entry is to the others around it, which decides when it goes
#[derive(Clone, Debug)]
pub(super) enum Role {
    /// Stands alone
    Whole,
    /// Warm metadata of the code image with this key, useless without it
    MetaOf(Key),
    /// A warm startup of the code image with this key, useless without it
    WarmOf(Key),
    /// A staged file whose writer was killed before publishing it
    Abandoned,
}

pub(crate) struct Entry {
    pub path: PathBuf,
    pub area: Area,
    pub old: bool,
    pub size: u64,
    pub used: SystemTime,
    /// Only a native image can be inspected by the JIT
    pub key: Option<Key>,
    pub(super) role: Role,
}

impl Entry {
    /// A standalone entry at `path`, none when it is gone by now
    fn measured(path: PathBuf, area: Area, old: bool) -> io::Result<Option<Self>> {
        let (size, used) = match measure(&path) {
            Ok(measured) => measured,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        Ok(Some(Self {
            path,
            area,
            old,
            size,
            used,
            key: None,
            role: Role::Whole,
        }))
    }

    /// Whether the code cache limit counts this, as it does an image and all that belongs to it
    pub(super) fn is_jit(&self) -> bool {
        self.key.is_some() || !matches!(self.role, Role::Whole)
    }

    /// Whether a program in this entry may be running
    fn is_leased(&self) -> io::Result<bool> {
        match self.area {
            Area::Models => ArtifactLease::is_held(&CacheDir::root(&self.path)),
            Area::Code | Area::Target | Area::Nvrtc => Ok(false),
        }
    }

    /// Takes the exclusive hold, since a check may be reading the entry without it
    fn remove(&self, _layout: &ExclusiveLayout) -> io::Result<()> {
        match self.area {
            Area::Code => fs::remove_file(&self.path),
            Area::Models | Area::Target | Area::Nvrtc => fs::remove_dir_all(&self.path),
        }
    }
}

/// The old standalone build had no ownership stamp, so only status may see it
pub(crate) fn legacy_runner(root: &Path) -> io::Result<Option<(PathBuf, u64)>> {
    let dir = CacheDir::under(root, "runner");
    if dir.probe()? != ExistingDir::Real {
        return Ok(None);
    }
    let (size, _) = measure(&dir.path())?;
    Ok(Some((dir.path(), size)))
}

/// Every entry warpspec owns under `root`, least recently used first
pub(crate) fn scan(root: &Path) -> io::Result<Vec<Entry>> {
    if !root.try_exists()? {
        return Ok(vec![]);
    }
    if !root.is_dir() {
        return Err(io::Error::other("cache root is not a directory"));
    }
    let mut entries = vec![];
    for (dir, area, old) in [
        ("v1/models", Area::Models, false),
        ("models", Area::Models, true),
        ("v1/targets", Area::Target, false),
        ("targets", Area::Target, true),
        ("v1/target", Area::Target, false),
        ("target", Area::Target, true),
        ("nvrtc", Area::Nvrtc, false),
    ] {
        scan_trees(&CacheDir::under(root, dir), area, old, &mut entries)?;
    }
    scan_images(&EntryFile::Code.dir(root), false, &mut entries)?;
    scan_images(&CacheDir::under(root, "code"), true, &mut entries)?;
    for (dir, old) in [
        (kernel_dir(root, CudaCompiler::DirectPtx), false),
        (CacheDir::under(root, "ptx"), true),
        (kernel_dir(root, CudaCompiler::Nvrtc), false),
        (CacheDir::under(root, "cuda"), true),
    ] {
        for (name, path) in files_in(&dir)? {
            if owned_kernel(&dir, &name) {
                entries.extend(Entry::measured(path, Area::Code, old)?);
            }
        }
    }
    scan_paired(root, EntryFile::Meta, &mut entries)?;
    scan_paired(root, EntryFile::Warm, &mut entries)?;
    for file in EntryFile::ALL {
        scan_abandoned(root, file, &mut entries)?;
    }
    entries.sort_by(|a, b| (a.used, &a.path).cmp(&(b.used, &b.path)));
    Ok(entries)
}

fn scan_trees(dir: &CacheDir, area: Area, old: bool, entries: &mut Vec<Entry>) -> io::Result<()> {
    for (name, path, kind) in items_in(dir)? {
        if kind.is_dir() && owned_tree(&path, area, &name) {
            entries.extend(Entry::measured(path, area, old)?);
        }
    }
    Ok(())
}

fn scan_images(dir: &CacheDir, old: bool, entries: &mut Vec<Entry>) -> io::Result<()> {
    for (name, path) in files_in(dir)? {
        let Some(key) = EntryFile::Code.key_of(&name) else {
            continue;
        };
        entries.extend(Entry::measured(path, Area::Code, old)?.map(|entry| Entry {
            key: Some(key),
            ..entry
        }));
    }
    Ok(())
}

fn scan_paired(root: &Path, file: EntryFile, entries: &mut Vec<Entry>) -> io::Result<()> {
    let dir = file.dir(root);
    for (name, path) in files_in(&dir)? {
        let Some(role) = paired_role(&dir, file, &name) else {
            continue;
        };
        entries
            .extend(Entry::measured(path, Area::Code, false)?.map(|entry| Entry { role, ..entry }));
    }
    Ok(())
}

fn scan_abandoned(root: &Path, file: EntryFile, entries: &mut Vec<Entry>) -> io::Result<()> {
    for (name, path) in files_in(&file.dir(root))? {
        if partial_of(&name)
            .and_then(|leaf| file.key_of(leaf))
            .is_none()
        {
            continue;
        }
        entries.extend(
            Entry::measured(path, Area::Code, false)?.map(|entry| Entry {
                role: Role::Abandoned,
                ..entry
            }),
        );
    }
    Ok(())
}

/// The name, path and type of everything in `dir`, nothing when it is not a real directory
fn items_in(dir: &CacheDir) -> io::Result<Vec<(String, PathBuf, fs::FileType)>> {
    if dir.probe()? != ExistingDir::Real {
        return Ok(vec![]);
    }
    let mut items = vec![];
    for item in fs::read_dir(dir.path())? {
        let item = item?;
        // warpspec writes no name that is not UTF-8
        if let Ok(name) = item.file_name().into_string() {
            items.push((name, item.path(), item.file_type()?));
        }
    }
    Ok(items)
}

fn files_in(dir: &CacheDir) -> io::Result<Vec<(String, PathBuf)>> {
    Ok(items_in(dir)?
        .into_iter()
        .filter(|(_, _, kind)| kind.is_file())
        .map(|(name, path, _)| (name, path))
        .collect())
}

fn owned_tree(path: &Path, area: Area, name: &str) -> bool {
    let dir = CacheDir::root(path);
    let is_hash =
        || matches!(name.len(), 16 | 20 | 64) && name.bytes().all(|b| b.is_ascii_hexdigit());
    match area {
        Area::Models => is_hash() && Marker::model(name).marks(&dir),
        Area::Target => is_hash() && Marker::target(name).marks(&dir),
        Area::Nvrtc => {
            let marker = Marker::nvrtc(name);
            is_nvrtc_name(name)
                && marker
                    .read(&dir)
                    .is_some_and(|text| text.starts_with(&marker.text))
        }
        Area::Code => false,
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

/// The code image the file `name` of `dir` belongs to, by its header, none when it is foreign
fn paired_role(dir: &CacheDir, file: EntryFile, name: &str) -> Option<Role> {
    let key = file.key_of(name)?;
    match file {
        EntryFile::Code => None,
        EntryFile::Meta => {
            let head = head_of(dir, name, META_MAGIC.len())?;
            (head == META_MAGIC).then_some(Role::MetaOf(key))
        }
        EntryFile::Warm => paired_code_key(&head_of(dir, name, WARM_HEADER_LEN)?).map(Role::WarmOf),
    }
}

fn owned_kernel(dir: &CacheDir, name: &str) -> bool {
    let Some((key, extension)) = name.rsplit_once('.') else {
        return false;
    };
    let cubin = match extension {
        "cubin" => true,
        "ptx" => false,
        _ => return false,
    };
    // accept 64-digit keys and 20-digit legacy or liveness keys; ownership still requires the header
    matches!(key.len(), 20 | 64)
        && key.bytes().all(|b| b.is_ascii_hexdigit())
        && head_of(dir, name, KERNEL_HEAD as usize)
            .is_some_and(|head| is_kernel_head(cubin, &head, false))
}

/// Up to the first `len` bytes of the regular file `name`
fn head_of(dir: &CacheDir, name: &str, len: usize) -> Option<Vec<u8>> {
    let mut head = vec![];
    dir.open_regular(name)
        .and_then(|file| file.take(len as u64).read_to_end(&mut head))
        .ok()?;
    Some(head)
}

fn measure(path: &Path) -> io::Result<(u64, SystemTime)> {
    let meta = fs::symlink_metadata(path)?;
    if meta.is_symlink() {
        return Ok((0, SystemTime::UNIX_EPOCH));
    }
    if meta.is_file() {
        return Ok((meta.len(), meta.modified()?));
    }
    let mut total = 0u64;
    let mut used = SystemTime::UNIX_EPOCH;
    for entry in fs::read_dir(path)? {
        let (bytes, time) = measure(&entry?.path())?;
        total = total.saturating_add(bytes);
        used = used.max(time);
    }
    if used == SystemTime::UNIX_EPOCH {
        used = meta.modified()?;
    }
    Ok((total, used))
}

#[derive(Clone, Copy)]
pub(crate) enum Limit {
    Age(Duration),
    Bytes(u64),
    Clean,
}

/// Whether a trim removes what it selects. Removing takes proof that no check is using the cache
#[derive(Clone, Copy)]
pub(crate) enum Removal<'l> {
    DryRun,
    Under(&'l ExclusiveLayout),
}

/// What a trim removed, or would have
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Trimmed {
    pub(crate) entries: usize,
    pub(crate) bytes: u64,
    /// Entries the limit selected but a running check still leases
    pub(crate) leased: usize,
}

/// Removes those of `entries` that `limit` does not keep, in this order:
///
/// 1. files abandoned before they were published, whatever the limit
/// 2. `.wswarm` and `.wsmeta` files whose `.wscode` is gone, oldest first
/// 3. the rest, least recently used first. A live `.wswarm` and then `.wsmeta` go right before
///    their own `.wscode`, so a tight limit drops them and keeps the image, while stale models
///    and runners still go before a fresh image and all that belongs to it
///
/// Removing a `.wscode` removes what belongs to it too, leaving no orphan
pub(crate) fn trim(entries: Vec<Entry>, limit: Limit, removal: Removal<'_>) -> io::Result<Trimmed> {
    let mut eviction = Eviction::new(entries, removal);
    for at in 0..eviction.entries.len() {
        if eviction.keeps(at, limit) {
            continue;
        }
        eviction.evict(at)?;
    }
    Ok(eviction.trimmed)
}

struct Eviction<'l> {
    entries: Vec<Entry>,
    removal: Removal<'l>,
    /// Entries of `entries` already settled, as evicted or as leased
    settled: Vec<bool>,
    /// What belongs to each code image, by the image's key
    paired: HashMap<String, Vec<usize>>,
    left: u64,
    trimmed: Trimmed,
}

impl<'l> Eviction<'l> {
    fn new(mut entries: Vec<Entry>, removal: Removal<'l>) -> Self {
        let images: HashMap<String, SystemTime> = entries
            .iter()
            .filter_map(|e| e.key.as_ref().map(|k| (k.to_string(), e.used)))
            .collect();
        entries.sort_by_cached_key(|e| (eviction_order(e, &images), e.path.clone()));
        let mut paired: HashMap<String, Vec<usize>> = HashMap::new();
        for (at, entry) in entries.iter().enumerate() {
            if let Role::MetaOf(key) | Role::WarmOf(key) = &entry.role {
                paired.entry(key.to_string()).or_default().push(at);
            }
        }
        Self {
            settled: vec![false; entries.len()],
            left: entries.iter().fold(0, |n, e| n.saturating_add(e.size)),
            paired,
            removal,
            entries,
            trimmed: Trimmed::default(),
        }
    }

    fn keeps(&self, at: usize, limit: Limit) -> bool {
        let entry = &self.entries[at];
        if matches!(entry.role, Role::Abandoned) {
            return false;
        }
        match limit {
            Limit::Bytes(max) => self.left <= max,
            Limit::Age(max) => entry.used.elapsed().unwrap_or_default() <= max,
            Limit::Clean => false,
        }
    }

    /// Evicts the entry and, for a code image, all that belongs to it
    fn evict(&mut self, at: usize) -> io::Result<()> {
        self.evict_one(at)?;
        let image = self.entries[at].key.as_ref().map(Key::to_string);
        for at in image
            .and_then(|key| self.paired.remove(&key))
            .unwrap_or_default()
        {
            self.evict_one(at)?;
        }
        Ok(())
    }

    fn evict_one(&mut self, at: usize) -> io::Result<()> {
        if std::mem::replace(&mut self.settled[at], true) {
            return Ok(());
        }
        let entry = &self.entries[at];
        if entry.is_leased()? {
            self.trimmed.leased += 1;
            return Ok(());
        }
        match self.removal {
            Removal::DryRun => {}
            Removal::Under(layout) => entry.remove(layout)?,
        }
        self.trimmed.entries += 1;
        self.trimmed.bytes = self.trimmed.bytes.saturating_add(entry.size);
        self.left = self.left.saturating_sub(entry.size);
        Ok(())
    }
}

/// The place [`trim`] gives `entry`, where `images` holds when each live code image was last
/// used: its step, its time within the step, and its rank beside the image it belongs to
fn eviction_order(entry: &Entry, images: &HashMap<String, SystemTime>) -> (u8, SystemTime, u8) {
    let (image, rank) = match &entry.role {
        Role::Abandoned => return (0, entry.used, 0),
        Role::Whole => return (2, entry.used, 2),
        Role::WarmOf(key) => (key, 0),
        Role::MetaOf(key) => (key, 1),
    };
    match images.get(&image.to_string()) {
        None => (1, entry.used, rank),
        Some(&image_used) => (2, entry.used.min(image_used), rank),
    }
}
