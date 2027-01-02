//! Finds the entries warpspec owns in a cache and removes them, oldest first
//!
//! [`scan`] lists only what a marker, header or key name proves is warpspec's, and [`trim`]
//! removes from that list. Removing takes the layout to itself, so every entry it sees is either
//! published or abandoned by a process that was killed, and it skips a runner that is leased

use super::{
    entry::{EntryFile, EntryTree},
    frame::{META_MAGIC, WARM_HEADER_LEN, paired_code_key},
    kernel::kernel_dir,
    key::Key,
    lease::{ArtifactLease, ExclusiveLayout},
};
use crate::device::{Backend, CudaCompiler};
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
    /// The code image with this key
    Image(Key),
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
    /// The key of a code image, which alone the JIT can inspect
    pub key: Option<Key>,
    pub(super) role: Role,
}

impl Entry {
    /// The entry at `path`, none when it is gone by now
    fn measured(path: PathBuf, area: Area, old: bool, role: Role) -> io::Result<Option<Self>> {
        let (size, used) = match measure(&path) {
            Ok(measured) => measured,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        let key = match &role {
            Role::Image(key) => Some(key.clone()),
            Role::Whole | Role::MetaOf(_) | Role::WarmOf(_) | Role::Abandoned => None,
        };
        Ok(Some(Self {
            path,
            area,
            old,
            size,
            used,
            key,
            role,
        }))
    }

    /// Whether the code cache limit counts this, as it does an image and all that belongs to it
    pub(super) fn is_jit(&self) -> bool {
        match self.role {
            Role::Image(_) | Role::MetaOf(_) | Role::WarmOf(_) | Role::Abandoned => true,
            Role::Whole => false,
        }
    }

    /// Removes the entry unless a program in it may be running. The only way an entry is removed
    fn reclaim(&self, removal: Removal<'_>) -> io::Result<Reclaimed> {
        let leased = match self.area {
            Area::Models => ArtifactLease::is_held(&CacheDir::root(&self.path))?,
            Area::Code | Area::Target | Area::Nvrtc => false,
        };
        if leased {
            return Ok(Reclaimed::Leased);
        }
        match (removal, self.area) {
            (Removal::DryRun, _) => {}
            (Removal::Under(layout), Area::Code) => layout.remove_file(&self.path)?,
            (Removal::Under(layout), Area::Models | Area::Target | Area::Nvrtc) => {
                layout.remove_tree(&self.path)?;
            }
        }
        Ok(Reclaimed::Removed)
    }
}

enum Reclaimed {
    /// Gone, or would be if this were no dry run
    Removed,
    Leased,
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
    for (dir, tree, old) in [
        (EntryTree::Runner.dir(), EntryTree::Runner, false),
        ("models", EntryTree::Runner, true),
        (EntryTree::Target.dir(), EntryTree::Target, false),
        ("targets", EntryTree::Target, true),
        ("v1/target", EntryTree::Target, false),
        ("target", EntryTree::Target, true),
        (EntryTree::Nvrtc.dir(), EntryTree::Nvrtc, false),
    ] {
        scan_trees(&CacheDir::under(root, dir), tree, old, &mut entries)?;
    }
    scan_images(&EntryFile::Code.dir(root), false, &mut entries)?;
    scan_images(&CacheDir::under(root, "code"), true, &mut entries)?;
    for (dir, old) in [
        (
            kernel_dir(root, Backend::Cuda(CudaCompiler::DirectPtx)),
            false,
        ),
        (CacheDir::under(root, "ptx"), true),
        (kernel_dir(root, Backend::Cuda(CudaCompiler::Nvrtc)), false),
        (CacheDir::under(root, "cuda"), true),
    ] {
        for (name, path) in files_in(&dir)? {
            if owned_kernel(&dir, &name) {
                entries.extend(Entry::measured(path, Area::Code, old, Role::Whole)?);
            }
        }
    }
    for (name, path) in files_in(&kernel_dir(root, Backend::Metal))? {
        if let Some(role) = metal_role(&name) {
            entries.extend(Entry::measured(path, Area::Code, false, role)?);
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

fn scan_trees(
    dir: &CacheDir,
    tree: EntryTree,
    old: bool,
    entries: &mut Vec<Entry>,
) -> io::Result<()> {
    let area = match tree {
        EntryTree::Runner => Area::Models,
        EntryTree::Target => Area::Target,
        EntryTree::Nvrtc => Area::Nvrtc,
    };
    for (name, path, kind) in items_in(dir)? {
        if kind.is_dir() && tree.owns(&name, &CacheDir::root(&path)) {
            entries.extend(Entry::measured(path, area, old, Role::Whole)?);
        }
    }
    Ok(())
}

fn scan_images(dir: &CacheDir, old: bool, entries: &mut Vec<Entry>) -> io::Result<()> {
    for (name, path) in files_in(dir)? {
        let Some(key) = EntryFile::Code.key_of(&name) else {
            continue;
        };
        entries.extend(Entry::measured(path, Area::Code, old, Role::Image(key))?);
    }
    Ok(())
}

fn scan_paired(root: &Path, file: EntryFile, entries: &mut Vec<Entry>) -> io::Result<()> {
    let dir = file.dir(root);
    for (name, path) in files_in(&dir)? {
        let Some(role) = paired_role(&dir, file, &name) else {
            continue;
        };
        entries.extend(Entry::measured(path, Area::Code, false, role)?);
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
        entries.extend(Entry::measured(path, Area::Code, false, Role::Abandoned)?);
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

/// What the file `name` of the Metal area is: a binary archive, named by the hashes of its
/// machine and its program, or one whose writer was killed. None when it is foreign
fn metal_role(name: &str) -> Option<Role> {
    let (archive, rest) = name.split_once(".metalarchive")?;
    let (machine, program) = archive.split_once('-')?;
    let hash =
        |text: &str, len: usize| text.len() == len && text.bytes().all(|b| b.is_ascii_hexdigit());
    if !(hash(machine, 16) && hash(program, 24)) {
        return None;
    }
    match rest {
        "" => Some(Role::Whole),
        rest => rest.starts_with(".partial-").then_some(Role::Abandoned),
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
    paired: HashMap<Key, Vec<usize>>,
    left: u64,
    trimmed: Trimmed,
}

impl<'l> Eviction<'l> {
    fn new(mut entries: Vec<Entry>, removal: Removal<'l>) -> Self {
        let images: HashMap<Key, SystemTime> = entries
            .iter()
            .filter_map(|e| e.key.clone().map(|key| (key, e.used)))
            .collect();
        entries.sort_by_cached_key(|e| (eviction_order(e, &images), e.path.clone()));
        let mut paired: HashMap<Key, Vec<usize>> = HashMap::new();
        for (at, entry) in entries.iter().enumerate() {
            if let Role::MetaOf(key) | Role::WarmOf(key) = &entry.role {
                paired.entry(key.clone()).or_default().push(at);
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
        let Some(image) = &self.entries[at].key else {
            return Ok(());
        };
        for at in self.paired.remove(image).unwrap_or_default() {
            self.evict_one(at)?;
        }
        Ok(())
    }

    fn evict_one(&mut self, at: usize) -> io::Result<()> {
        if std::mem::replace(&mut self.settled[at], true) {
            return Ok(());
        }
        let entry = &self.entries[at];
        match entry.reclaim(self.removal)? {
            Reclaimed::Leased => self.trimmed.leased += 1,
            Reclaimed::Removed => {
                self.trimmed.entries += 1;
                self.trimmed.bytes = self.trimmed.bytes.saturating_add(entry.size);
                self.left = self.left.saturating_sub(entry.size);
            }
        }
        Ok(())
    }
}

/// The place [`trim`] gives `entry`, where `images` holds when each live code image was last
/// used: its step, its time within the step, and its rank beside the image it belongs to
fn eviction_order(entry: &Entry, images: &HashMap<Key, SystemTime>) -> (u8, SystemTime, u8) {
    let (image, rank) = match &entry.role {
        Role::Abandoned => return (0, entry.used, 0),
        Role::Whole | Role::Image(_) => return (2, entry.used, 2),
        Role::WarmOf(key) => (key, 0),
        Role::MetaOf(key) => (key, 1),
    };
    match images.get(image) {
        None => (1, entry.used, rank),
        Some(&image_used) => (2, entry.used.min(image_used), rank),
    }
}
