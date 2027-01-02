//! Finds the entries warpspec owns in a cache and removes them, oldest first
//!
<<<<<<< HEAD
//! [`scan`] lists only what [`super::entry`] proves warpspec wrote, by its header or by its
//! marker and everything in it, and [`trim`] removes from that list. Removing takes the layout
//! to itself, so every entry it sees is either published or abandoned by a process that was
//! killed, and it skips a runner that is leased and what a running older release may be using
||||||| 3e86a7b80
//! [`scan`] lists only what a marker, header or key name proves is warpspec's, and [`trim`]
//! removes from that list. Removing takes the layout to itself, so every entry it sees is either
//! published or abandoned by a process that was killed, and it skips a runner that is leased
=======
//! [`scan`] lists only what a marker, header or key name proves is warpspec's, and [`trim`]
//! removes from that list. Removing takes the layout to itself, so every entry it sees is either
//! published or abandoned by a process that was killed. Runners a release before 0.5.0 built, and
//! what it built them from, go before anything a check still reads, except one such a release runs
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

use super::{
    entry::{EntryFile, EntryTree, Layout, OldRecord, SHARED_BUILD, owns_shared_build},
    frame::{WARM_HEADER_LEN, paired_code_key},
    inventory,
    kernel::kernel_place,
    key::Key,
<<<<<<< HEAD
    lease::{ArtifactLease, ExclusiveLayout, OlderHold, OlderLocks},
};
use crate::{
    device::{Backend, CudaCompiler},
    runner::runtime::Tree,
||||||| 3e86a7b80
    lease::{ArtifactLease, ExclusiveLayout},
=======
    lease::{ExclusiveLayout, is_leased},
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
};
use std::{
    collections::{HashMap, hash_map::Entry as Slot},
    fs,
    io::{self, Read},
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};
use warpspec_cachefile::{CacheDir, ExistingDir, partial_of};
use warpspec_cuda::compile::{KERNEL_HEAD, is_kernel_head};

/// What an entry holds
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Area {
    /// Rustc runners, and what older releases generated for a model
    Models,
    /// Native code images with their metadata and warm startups
    Code,
    /// The cargo directories runners are built in
    Build,
    /// Runtime sources and modules older releases built runners with
    Runtime,
    /// CUDA kernels and Metal archives
    Kernels,
    /// Executable digests older releases remembered
    Digests,
    Nvrtc,
}

impl Area {
    pub(crate) const ALL: [Self; 7] = [
        Self::Models,
        Self::Code,
        Self::Build,
        Self::Runtime,
        Self::Kernels,
        Self::Digests,
        Self::Nvrtc,
    ];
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
<<<<<<< HEAD
    /// Read by no check of this release: a staged file whose writer was killed before
    /// publishing it, or what only another release used
    Leftover,
||||||| 3e86a7b80
    /// A staged file whose writer was killed before publishing it
    Abandoned,
=======
    /// A staged file whose writer was killed before publishing it
    Abandoned,
    /// What a release before 0.5.0 kept for its rustc runners
    Retired,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}

pub(crate) struct Entry {
    pub path: PathBuf,
    pub area: Area,
    /// Whether it is outside the layout, where only releases before it wrote
    pub old: bool,
    pub size: u64,
    pub files: u64,
    /// The newest modification time of a file in it
    pub used: SystemTime,
    /// The key of a code image, which alone the JIT can inspect
    pub key: Option<Key>,
    pub(super) role: Role,
}

impl Entry {
    /// The entry at `path`, none when it is gone by now
    fn measured(path: PathBuf, area: Area, layout: Layout, role: Role) -> io::Result<Option<Self>> {
        let Measured { bytes, files, used } = match measure(&path) {
            Ok(measured) => measured,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        let key = match &role {
            Role::Image(key) => Some(key.clone()),
<<<<<<< HEAD
            Role::Whole | Role::MetaOf(_) | Role::WarmOf(_) | Role::Leftover => None,
||||||| 3e86a7b80
            Role::Whole | Role::MetaOf(_) | Role::WarmOf(_) | Role::Abandoned => None,
=======
            Role::Whole | Role::MetaOf(_) | Role::WarmOf(_) | Role::Abandoned | Role::Retired => {
                None
            }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        };
        Ok(Some(Self {
            path,
            area,
            old: layout == Layout::Old,
            size: bytes,
            files,
            used,
            key,
            role,
        }))
    }

    /// Whether the code cache limit counts this, as it does an image and all that belongs to it
    pub(super) fn is_jit(&self) -> bool {
<<<<<<< HEAD
        self.area == Area::Code
    }

    /// Whether no check of this release reads it, so it goes whatever the limit
    pub(super) fn is_leftover(&self) -> bool {
        matches!(self.role, Role::Leftover)
    }

    /// The locks an older release may be using this entry under, which [`ExclusiveLayout`] does
    /// not take
    fn older_locks(&self) -> Option<OlderLocks> {
        match (self.old, self.area) {
            (true, _) => Some(OlderLocks::BeforeLayout),
            (false, Area::Nvrtc) => Some(OlderLocks::NvrtcInstall),
            (false, _) => None,
||||||| 3e86a7b80
        match self.role {
            Role::Image(_) | Role::MetaOf(_) | Role::WarmOf(_) | Role::Abandoned => true,
            Role::Whole => false,
=======
        match self.role {
            Role::Image(_) | Role::MetaOf(_) | Role::WarmOf(_) | Role::Abandoned => true,
            Role::Whole | Role::Retired => false,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    }

<<<<<<< HEAD
    fn is_leased(&self) -> io::Result<bool> {
        match self.area {
            Area::Models if self.path.is_dir() => {
                ArtifactLease::is_held(&CacheDir::root(&self.path))
||||||| 3e86a7b80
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
=======
    /// Removes the entry unless a program in it may be running. The only way an entry is removed
    fn reclaim(&self, removal: Removal<'_>) -> io::Result<Reclaimed> {
        let leased = match self.area {
            Area::Models => is_leased(&CacheDir::root(&self.path))?,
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
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            }
            Area::Models
            | Area::Code
            | Area::Build
            | Area::Runtime
            | Area::Kernels
            | Area::Digests
            | Area::Nvrtc => Ok(false),
        }
    }
}

/// What a directory of the cache holds entries of
#[derive(Clone, Copy)]
enum Holds {
    Trees(EntryTree),
    Files(EntryFile),
    Kernels,
    /// Metal binary archives
    Archives,
    Records(OldRecord),
    /// The one entry is the directory itself ([`SHARED_BUILD`])
    SharedBuild,
}

/// Every directory under the cache root that this release or an older one writes entries in
const PLACES: [(&str, Holds, Layout); 22] = {
    use {EntryTree::*, Holds::*, Layout::*};
    [
        (Runner.place(), Trees(Runner), Current),
        (Target.place(), Trees(Target), Current),
        (Runtime.place(), Trees(Runtime), Current),
        (Bundled.place(), Trees(Bundled), Current),
        ("v1/target", SharedBuild, Current),
        (EntryFile::Code.place(), Files(EntryFile::Code), Current),
        (EntryFile::Meta.place(), Files(EntryFile::Meta), Current),
        (EntryFile::Warm.place(), Files(EntryFile::Warm), Current),
        (
            kernel_place(Backend::Cuda(CudaCompiler::DirectPtx)),
            Kernels,
            Current,
        ),
        (
            kernel_place(Backend::Cuda(CudaCompiler::Nvrtc)),
            Kernels,
            Current,
        ),
        (kernel_place(Backend::Metal), Archives, Current),
        (
            OldRecord::Inputs.place(),
            Records(OldRecord::Inputs),
            Current,
        ),
        (
            OldRecord::Digest.place(),
            Records(OldRecord::Digest),
            Current,
        ),
        (Nvrtc.place(), Trees(Nvrtc), Current),
        ("models", Trees(Runner), Old),
        ("targets", Trees(Target), Old),
        ("runtime", Trees(Runtime), Old),
        ("bundled", Trees(Bundled), Old),
        (SHARED_BUILD, SharedBuild, Old),
        ("code", Files(EntryFile::Code), Old),
        ("ptx", Kernels, Old),
        ("cuda", Kernels, Old),
    ]
};

/// The directories under the cache root that a check of this release may write in
pub(super) fn written_places() -> impl Iterator<Item = &'static str> {
    use EntryTree::{Bundled, Nvrtc, Runner, Runtime, Target};
    PLACES
        .iter()
        .filter(|(_, holds, layout)| {
            *layout == Layout::Current
                && match holds {
                    Holds::Trees(Runner | Target)
                    | Holds::Files(_)
                    | Holds::Kernels
                    | Holds::Archives => true,
                    Holds::Trees(Nvrtc | Runtime | Bundled)
                    | Holds::Records(_)
                    | Holds::SharedBuild => false,
                }
        })
        .map(|(place, ..)| *place)
}

/// Which entries a scan looks for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scan {
    All,
    /// Those a trim after a check may count, which never includes an NVRTC install
    Trimmed,
    /// Those outside the layout
    Old,
}

impl Scan {
    fn covers(self, holds: Holds, layout: Layout) -> bool {
        match self {
            Self::All => true,
            Self::Trimmed => {
                layout == Layout::Current && !matches!(holds, Holds::Trees(EntryTree::Nvrtc))
            }
            Self::Old => layout == Layout::Old,
        }
    }
}

/// Whether `dir`, a path under the cache root, is one entries are written in
pub(super) fn is_place(dir: &Path) -> bool {
    PLACES
        .iter()
        .any(|(place, holds, _)| dir == Path::new(place) && !matches!(holds, Holds::SharedBuild))
}

/// Every entry warpspec owns under `root`, least recently used first
pub(crate) fn scan(root: &Path) -> io::Result<Vec<Entry>> {
    scan_for(root, Scan::All)
}

pub(crate) fn scan_for(root: &Path, scan: Scan) -> io::Result<Vec<Entry>> {
    if !root.try_exists()? {
        return Ok(vec![]);
    }
    if !root.is_dir() {
        return Err(io::Error::other("cache root is not a directory"));
    }
    let mut entries = vec![];
<<<<<<< HEAD
    for (place, holds, layout) in PLACES {
        if scan.covers(holds, layout) {
            scan_place(&CacheDir::under(root, place), holds, layout, &mut entries)?;
||||||| 3e86a7b80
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
        (kernel_dir(root, CudaCompiler::DirectPtx), false),
        (CacheDir::under(root, "ptx"), true),
        (kernel_dir(root, CudaCompiler::Nvrtc), false),
        (CacheDir::under(root, "cuda"), true),
    ] {
        for (name, path) in files_in(&dir)? {
            if owned_kernel(&dir, &name) {
                entries.extend(Entry::measured(path, Area::Code, old, Role::Whole)?);
            }
=======
    for (dir, tree, old) in [
        (EntryTree::Runner.dir(), EntryTree::Runner, false),
        ("models", EntryTree::Runner, true),
        (EntryTree::Target.dir(), EntryTree::Target, false),
        ("targets", EntryTree::Target, true),
        ("v1/target", EntryTree::Target, false),
        ("target", EntryTree::Target, true),
        (EntryTree::Runtime.dir(), EntryTree::Runtime, false),
        (EntryTree::Nvrtc.dir(), EntryTree::Nvrtc, false),
    ] {
        scan_trees(&CacheDir::under(root, dir), tree, old, &mut entries)?;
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
                entries.extend(Entry::measured(path, Area::Code, old, Role::Whole)?);
            }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    }
    entries.sort_by(|a, b| (a.used, &a.path).cmp(&(b.used, &b.path)));
    Ok(entries)
}

fn scan_place(
    dir: &CacheDir,
    holds: Holds,
    layout: Layout,
    entries: &mut Vec<Entry>,
) -> io::Result<()> {
<<<<<<< HEAD
    if let Holds::SharedBuild = holds {
        if dir.probe()? == ExistingDir::Real && owns_shared_build(&dir.path()) {
            let role = left_by_older(layout);
            entries.extend(Entry::measured(dir.path(), Area::Build, layout, role)?);
        }
        return Ok(());
    }
||||||| 3e86a7b80
    let area = match tree {
        EntryTree::Runner => Area::Models,
        EntryTree::Target => Area::Target,
        EntryTree::Nvrtc => Area::Nvrtc,
    };
=======
    let (area, role) = match tree {
        EntryTree::Runner => (Area::Models, Role::Retired),
        EntryTree::Target | EntryTree::Runtime => (Area::Target, Role::Retired),
        EntryTree::Nvrtc => (Area::Nvrtc, Role::Whole),
    };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    for (name, path, kind) in items_in(dir)? {
<<<<<<< HEAD
        let owned = match holds {
            Holds::Trees(tree) => (kind.is_dir() && tree.owns(&name, &path, layout))
                .then(|| tree_entry(tree, &name, layout)),
            Holds::Files(file) if kind.is_file() => {
                file_role(dir, file, &name).map(|role| (Area::Code, role))
            }
            Holds::Kernels if kind.is_file() => {
                kernel_role(dir, &name).map(|role| (Area::Kernels, role))
            }
            Holds::Archives if kind.is_file() => {
                archive_role(&name).map(|role| (Area::Kernels, role))
            }
            Holds::Records(record) => (kind.is_file() && record.owns(dir, &name)).then(|| {
                let area = match record {
                    OldRecord::Inputs => Area::Models,
                    OldRecord::Digest => Area::Digests,
                };
                (area, Role::Leftover)
            }),
            Holds::Files(_) | Holds::Kernels | Holds::Archives | Holds::SharedBuild => None,
        };
        if let Some((area, role)) = owned {
            entries.extend(Entry::measured(path, area, layout, role)?);
||||||| 3e86a7b80
        if kind.is_dir() && tree.owns(&name, &CacheDir::root(&path)) {
            entries.extend(Entry::measured(path, area, old, Role::Whole)?);
=======
        if kind.is_dir() && tree.owns(&name, &CacheDir::root(&path)) {
            entries.extend(Entry::measured(path, area, old, role.clone())?);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    }
    Ok(())
}

/// The role of what only older releases used. Outside the layout it goes by its age alone
/// ([`sweep_old`])
fn left_by_older(layout: Layout) -> Role {
    match layout {
        Layout::Current => Role::Leftover,
        Layout::Old => Role::Whole,
    }
}

fn tree_entry(tree: EntryTree, name: &str, layout: Layout) -> (Area, Role) {
    match tree {
        EntryTree::Runner => (Area::Models, Role::Whole),
        // no check of this release builds in another's directory
        EntryTree::Target if name != Tree::hash() => (Area::Build, left_by_older(layout)),
        EntryTree::Target => (Area::Build, Role::Whole),
        EntryTree::Nvrtc => (Area::Nvrtc, Role::Whole),
        EntryTree::Runtime | EntryTree::Bundled => (Area::Runtime, left_by_older(layout)),
    }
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

/// What the file `name` of `dir` is to the code images, none when warpspec did not write it
fn file_role(dir: &CacheDir, file: EntryFile, name: &str) -> Option<Role> {
    let mut open = dir.open_regular(name).ok()?;
    if let Some(leaf) = partial_of(name) {
        file.key_of(leaf)?;
        return file.owns_staged(&mut open).then_some(Role::Leftover);
    }
    let key = file.key_of(name)?;
    if !file.owns(&mut open) {
        return None;
    }
    Some(match file {
        EntryFile::Code => Role::Image(key),
        EntryFile::Meta => Role::MetaOf(key),
        // one cut short names no image, so nothing will ever use it
        EntryFile::Warm => head_of(dir, name, WARM_HEADER_LEN)
            .and_then(|head| paired_code_key(&head))
            .map_or(Role::Leftover, Role::WarmOf),
    })
}

/// What the file `name` among the Metal archives is: one named by the hashes of its machine and
/// its program, or what a killed writer left of it. None when warpspec did not write it
fn archive_role(name: &str) -> Option<Role> {
    let (stem, rest) = name.split_once(".metalarchive")?;
    if !inventory::is_archive_stem(stem) {
        return None;
    }
    match rest {
        "" => Some(Role::Whole),
        rest => rest.starts_with(".partial-").then_some(Role::Leftover),
    }
}

fn kernel_role(dir: &CacheDir, name: &str) -> Option<Role> {
    let staged = partial_of(name);
    let (key, extension) = staged.unwrap_or(name).rsplit_once('.')?;
    let cubin = match extension {
        "cubin" => true,
        "ptx" => false,
        _ => return None,
    };
    // accept 64-digit keys and 20-digit legacy or liveness keys; ownership still requires the header
    let is_key = matches!(key.len(), 20 | 64) && key.bytes().all(|b| b.is_ascii_hexdigit());
    let head = head_of(dir, name, KERNEL_HEAD as usize)?;
    if !is_key || !is_kernel_head(cubin, &head, staged.is_some()) {
        return None;
    }
    Some(match staged {
        Some(_) => Role::Leftover,
        None => Role::Whole,
    })
}

/// Up to the first `len` bytes of the regular file `name`
fn head_of(dir: &CacheDir, name: &str, len: usize) -> Option<Vec<u8>> {
    let mut head = vec![];
    dir.open_regular(name)
        .and_then(|file| file.take(len as u64).read_to_end(&mut head))
        .ok()?;
    Some(head)
}

/// What a file or directory takes, without following a symlink
pub(super) struct Measured {
    pub(super) bytes: u64,
    pub(super) files: u64,
    pub(super) used: SystemTime,
}

pub(super) fn measure(path: &Path) -> io::Result<Measured> {
    let meta = fs::symlink_metadata(path)?;
    if !meta.is_dir() {
        return Ok(Measured {
            bytes: meta.len(),
            files: 1,
            used: meta.modified()?,
        });
    }
    let mut total = Measured {
        bytes: 0,
        files: 0,
        used: SystemTime::UNIX_EPOCH,
    };
    for child in fs::read_dir(path)? {
        let child = measure(&child?.path())?;
        total.bytes = total.bytes.saturating_add(child.bytes);
        total.files = total.files.saturating_add(child.files);
        if child.files > 0 {
            total.used = total.used.max(child.used);
        }
    }
    // only its own time is left to tell when an empty directory was used
    if total.files == 0 {
        total.used = meta.modified()?;
    }
    Ok(total)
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
#[derive(Default)]
pub(crate) struct Trimmed {
    pub(crate) removed: Vec<Entry>,
    pub(crate) failed: Vec<(Entry, io::Error)>,
    /// What it left because the limit keeps it or somebody is using it
    pub(crate) kept: Vec<Entry>,
    /// How many of `kept` the limit selected but a running check still leases
    pub(crate) leased: usize,
    /// How many of `kept` the limit selected but an older release may be using
    pub(crate) older_busy: usize,
}

impl Trimmed {
    /// The bytes of everything removed
    pub(crate) fn bytes(&self) -> u64 {
        total_bytes(&self.removed)
    }
}

pub(crate) fn total_bytes(entries: &[Entry]) -> u64 {
    entries.iter().fold(0, |n, e| n.saturating_add(e.size))
}

/// Removes those of `entries` that `limit` does not keep, in this order:
///
<<<<<<< HEAD
/// 1. what no check of this release reads, whatever the limit: files abandoned before they were
///    published, and what older releases left in the layout
/// 2. `.wswarm` and `.wsmeta` files whose `.wscode` is gone, oldest first
/// 3. entries larger than a size limit by themselves, which would push out all that fits
/// 4. the rest, least recently used first. A live `.wswarm` and then `.wsmeta` go right before
///    their own `.wscode`, so a tight limit drops them and keeps the image, while stale models
///    and runners still go before a fresh image and all that belongs to it
||||||| 3e86a7b80
/// 1. files abandoned before they were published, whatever the limit
/// 2. `.wswarm` and `.wsmeta` files whose `.wscode` is gone, oldest first
/// 3. the rest, least recently used first. A live `.wswarm` and then `.wsmeta` go right before
///    their own `.wscode`, so a tight limit drops them and keeps the image, while stale models
///    and runners still go before a fresh image and all that belongs to it
=======
/// 1. files abandoned before they were published, whatever the limit
/// 2. what nothing reads, oldest first: `.wswarm` and `.wsmeta` files whose `.wscode` is gone,
///    and the runners, build directories and runtime sources of a release before 0.5.0
/// 3. the rest, least recently used first. A live `.wswarm` and then `.wsmeta` go right before
///    their own `.wscode`, so a tight limit drops them and keeps the image
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
///
/// Removing a `.wscode` removes what belongs to it too, leaving no orphan. An entry that cannot
/// be removed does not keep the others
pub(crate) fn trim(entries: Vec<Entry>, limit: Limit, removal: Removal<'_>) -> Trimmed {
    Eviction::new(entries, limit, removal).run()
}

/// Removes entries outside the layout that nothing changed for this long, as the release that
/// wrote them is gone by then
pub(crate) const OLD_GRACE: Duration = Duration::from_secs(7 * 86_400);

/// Removes what releases before the layout wrote and nothing changed for [`OLD_GRACE`]
pub(super) fn sweep_old(layout: &ExclusiveLayout) {
    if let Ok(entries) = scan_for(layout.root(), Scan::Old) {
        trim(entries, Limit::Age(OLD_GRACE), Removal::Under(layout));
    }
}

/// Why an entry the limit selected stays
enum Kept {
    Leased,
    OlderBusy,
}

struct Eviction<'l> {
    /// Each entry until it is settled, as removed, failed or kept in use
    entries: Vec<Option<Entry>>,
    limit: Limit,
    removal: Removal<'l>,
    /// What belongs to each code image, by the image's key
    paired: HashMap<Key, Vec<usize>>,
    /// The locks of older releases taken so far, none when somebody holds them
    older: HashMap<OlderLocks, Option<OlderHold>>,
    left: u64,
    trimmed: Trimmed,
}

impl<'l> Eviction<'l> {
    fn new(mut entries: Vec<Entry>, limit: Limit, removal: Removal<'l>) -> Self {
        let images: HashMap<Key, SystemTime> = entries
            .iter()
            .filter_map(|e| e.key.clone().map(|key| (key, e.used)))
            .collect();
        entries.sort_by_cached_key(|e| (eviction_order(e, &images, limit), e.path.clone()));
        let mut paired: HashMap<Key, Vec<usize>> = HashMap::new();
        for (at, entry) in entries.iter().enumerate() {
            if let Role::MetaOf(key) | Role::WarmOf(key) = &entry.role {
                paired.entry(key.clone()).or_default().push(at);
            }
        }
        Self {
            left: total_bytes(&entries),
            entries: entries.into_iter().map(Some).collect(),
            limit,
            removal,
            paired,
            older: HashMap::new(),
            trimmed: Trimmed::default(),
        }
    }

    fn run(mut self) -> Trimmed {
        for at in 0..self.entries.len() {
            if self.entries[at].as_ref().is_some_and(|e| !self.keeps(e)) {
                self.evict(at);
            }
        }
        self.trimmed.kept.extend(self.entries.into_iter().flatten());
        self.trimmed
    }

    fn keeps(&self, entry: &Entry) -> bool {
        if entry.is_leftover() {
            return false;
        }
        match self.limit {
            Limit::Bytes(max) => self.left <= max,
            Limit::Age(max) => entry.used.elapsed().unwrap_or_default() <= max,
            Limit::Clean => false,
        }
    }

    /// Evicts the entry and, for a code image, all that belongs to it
    fn evict(&mut self, at: usize) {
        let image = self.entries[at].as_ref().and_then(|e| e.key.clone());
        self.evict_one(at);
        let Some(image) = image else { return };
        for at in self.paired.remove(&image).unwrap_or_default() {
            self.evict_one(at);
        }
    }

    fn evict_one(&mut self, at: usize) {
        let Some(entry) = self.entries[at].take() else {
            return;
        };
        match self.reclaim(&entry) {
            Ok(None) => {
                self.left = self.left.saturating_sub(entry.size);
                self.trimmed.removed.push(entry);
            }
            Ok(Some(kept)) => {
                match kept {
                    Kept::Leased => self.trimmed.leased += 1,
                    Kept::OlderBusy => self.trimmed.older_busy += 1,
                }
                self.trimmed.kept.push(entry);
            }
            Err(e) => self.trimmed.failed.push((entry, e)),
        }
    }

    /// Removes `entry` unless somebody may be using it, and says so. The only way an entry is
    /// removed
    fn reclaim(&mut self, entry: &Entry) -> io::Result<Option<Kept>> {
        if entry.is_leased()? {
            return Ok(Some(Kept::Leased));
        }
        let layout = match self.removal {
            Removal::DryRun => return Ok(None),
            Removal::Under(layout) => layout,
        };
        if let Some(locks) = entry.older_locks() {
            let hold = match self.older.entry(locks) {
                Slot::Occupied(held) => held.into_mut(),
                Slot::Vacant(slot) => slot.insert(layout.try_hold_older(locks)?),
            };
            if hold.is_none() {
                return Ok(Some(Kept::OlderBusy));
            }
            // the scan took no such lock, so an older release may have written this since
            if measure(&entry.path)?.used != entry.used {
                return Ok(Some(Kept::OlderBusy));
            }
        }
        layout.remove(&entry.path)?;
        Ok(None)
    }
}

/// The place [`trim`] gives `entry`, where `images` holds when each live code image was last
/// used: its step, its time within the step, and its rank beside the image it belongs to
fn eviction_order(
    entry: &Entry,
    images: &HashMap<Key, SystemTime>,
    limit: Limit,
) -> (u8, SystemTime, u8) {
    let (image, rank) = match &entry.role {
<<<<<<< HEAD
        Role::Leftover => return (0, entry.used, 0),
        Role::Whole | Role::Image(_) => {
            let fits = !matches!(limit, Limit::Bytes(max) if entry.size > max);
            return (if fits { 3 } else { 2 }, entry.used, 2);
        }
||||||| 3e86a7b80
        Role::Abandoned => return (0, entry.used, 0),
        Role::Whole | Role::Image(_) => return (2, entry.used, 2),
=======
        Role::Abandoned => return (0, entry.used, 0),
        Role::Retired => return (1, entry.used, 0),
        Role::Whole | Role::Image(_) => return (2, entry.used, 2),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        Role::WarmOf(key) => (key, 0),
        Role::MetaOf(key) => (key, 1),
    };
    match images.get(image) {
        None => (1, entry.used, rank),
        Some(&image_used) => (3, entry.used.min(image_used), rank),
    }
}
