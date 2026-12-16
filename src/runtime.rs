//! The host driver, its storage and arena crates and the kernel sources embedded at build time
//! (build.rs), written out under the cache so `warpspec` needs no repository checkout to
//! compile a runner

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use color_eyre::eyre::{Result, WrapErr, eyre};

use crate::cache::{Cache, Provenance};

include!(concat!(env!("OUT_DIR"), "/runtime_files.rs"));

/// Hash of every embedded file and its path: the runtime tree's directory name, and part of
/// every model's cache key, so a changed driver never reuses a runner built from the old one.
/// build.rs computes it, so naming the runtime costs a check nothing
pub fn hash() -> &'static str {
    HASH
}

/// Why this build cannot check specs: its build found no runtime sources to embed, as when a
/// packaged dependency lost the manifest it was written with
pub const NOT_EMBEDDED: &str = "this warpspec was built without the runtime sources, as its build script warned; install a release binary (https://github.com/praveenperera/warpspec/releases) or reinstall it with `cargo install warpspec`";

/// Whether this build embedded the runtime sources every check writes into the cache, or why
/// not; `check` and `doctor` both ask this
pub fn embedded() -> Result<(), &'static str> {
    if EMBEDDED { Ok(()) } else { Err(NOT_EMBEDDED) }
}

/// Why this build cannot build cuda-oxide GPU runners: the kernel crate is never published, so
/// a build from crates.io has none to embed
pub const NO_CUDA_OXIDE_KERNELS: &str =
    "this warpspec was built from crates.io, which carries no cuda-oxide kernel crate";

/// Whether this build embedded the cuda-oxide kernel crate `WARPSPEC_CUDA_BACKEND=oxide`
/// builds each GPU runner from, or why not. The direct PTX and NVRTC GPU paths and every CPU
/// backend need no kernel crate
pub fn cuda_oxide_kernels() -> Result<(), &'static str> {
    if CUDA_OXIDE_KERNELS {
        Ok(())
    } else {
        Err(NO_CUDA_OXIDE_KERNELS)
    }
}

/// A directory holding the embedded files in the repository's layout
#[derive(Clone, Debug)]
pub struct Tree {
    pub root: PathBuf,
}

impl Tree {
    pub fn host_dir(&self) -> PathBuf {
        self.root.join("host")
    }

    pub fn kernels_dir(&self) -> PathBuf {
        self.root.join("kernels")
    }
}

/// The shared tree under `runtime/<hash>/`: the embedded files except the GPU kernels,
/// which only a GPU build reads, from its own full copy (`write_into`)
#[derive(Clone, Debug)]
pub struct SharedTree {
    pub root: PathBuf,
}

impl SharedTree {
    pub fn host_dir(&self) -> PathBuf {
        self.root.join("host")
    }
}

/// The generator's bundled modules (TLC's Bags) under `bundled/<hash>/`, apart from the shared
/// tree so a check that builds no runner with rustc writes only them
#[derive(Clone, Debug)]
pub struct Bundled {
    pub root: PathBuf,
}

impl Bundled {
    /// The directory passed as the generator's last `--lib`, so an installed generator finds
    /// the modules without its source directory
    pub fn modules_dir(&self) -> PathBuf {
        self.root.join("gen/modules")
    }
}

/// Embedded contents of the bundled TLA+ module `name` under `gen/modules/`, if any
pub fn bundled_module_contents(name: &str) -> Option<&'static str> {
    BUNDLED_FILES.iter().find_map(|(rel, contents)| {
        (rel.strip_prefix("gen/modules/") == Some(name)).then_some(*contents)
    })
}

/// Whether `name` is a bundled TLA+ module embedded under `gen/modules/`
pub fn is_bundled_module(name: &str) -> bool {
    bundled_module_contents(name).is_some()
}

/// Whether the shared tree holds the embedded file `rel`
fn shared_file(rel: &str) -> bool {
    !rel.starts_with("kernels/")
}

/// Whether the bundled tree holds the embedded file `rel`
fn bundled_file(rel: &str) -> bool {
    rel.starts_with("gen/modules/")
}

/// The driver sources' directory in the shared tree `shared` writes, known before the tree is,
/// so a runner's cache key, which reads the cargo config a build there would, needs no tree
pub fn shared_host_dir(cache: &Cache) -> PathBuf {
    cache.runtime_dir(hash()).join("host")
}

/// Which tree warpspec writes under a cache directory with a `warpspec-tree-v1` manifest
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeKind {
    /// `runtime/<hash>/`: embedded host, intern, value, store, tableau and bundled module sources
    Runtime,
    /// `bundled/<hash>/`: the generator's bundled `.tla` modules alone
    Bundled,
    /// `models/<key>/gpu-src/`: per-model copy of all embedded sources plus generated PTX
    GpuSrc,
    /// `nvrtc/<version>-<platform>/`: NVIDIA's NVRTC, its builtins and `LICENSE` as an install
    /// unpacked them, with the relative SONAME links NVIDIA's Linux archives carry
    Nvrtc,
}

impl TreeKind {
    /// Directory or manifest tag naming this tree kind
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Runtime => crate::cache::RUNTIME,
            Self::Bundled => crate::cache::BUNDLED,
            Self::GpuSrc => "gpu-src",
            Self::Nvrtc => crate::cache::NVRTC,
        }
    }

    /// Name of the manifest file inside this tree
    fn manifest_file(self) -> &'static str {
        match self {
            Self::Runtime | Self::Bundled => ".complete",
            Self::GpuSrc => GPU_SRC_MANIFEST,
            Self::Nvrtc => NVRTC_MANIFEST,
        }
    }

    /// Embedded file filter for `Runtime` and `Bundled`
    fn filter(self) -> fn(&str) -> bool {
        match self {
            Self::Runtime => shared_file,
            Self::Bundled => bundled_file,
            Self::GpuSrc => |_| true,
            Self::Nvrtc => |_| false,
        }
    }

    /// Whether the tree may hold relative symlinks, each listed in its manifest with its target
    fn allows_links(self) -> bool {
        self == Self::Nvrtc
    }

    /// Whether `rel` is a valid relative path shape for a manifest entry of this tree kind
    fn allows_manifest_rel(self, rel: &str) -> bool {
        if rel.is_empty()
            || rel == ".complete"
            || rel == GPU_SRC_MANIFEST
            || rel == NVRTC_MANIFEST
            || rel.starts_with('/')
            || rel.ends_with('/')
            || rel.contains('\\')
            || rel
                .split('/')
                .any(|c| c.is_empty() || c == "." || c == "..")
        {
            return false;
        }
        match self {
            Self::Bundled => rel
                .strip_prefix("gen/modules/")
                .is_some_and(|name| !name.contains('/') && name.ends_with(".tla")),
            Self::Runtime => runtime_manifest_rel_ok(rel),
            Self::GpuSrc => {
                runtime_manifest_rel_ok(rel)
                    || rel.strip_prefix("kernels/").is_some_and(|rest| {
                        matches!(rest, "Cargo.toml" | "Cargo.lock" | "rust-toolchain.toml")
                            || (rest.starts_with("src/") && rest.ends_with(".rs"))
                            || rest
                                .strip_prefix("ptx/")
                                .is_some_and(|f| !f.contains('/') && f.ends_with(".ptx"))
                    })
            }
            // NVIDIA's license and the libraries `nvrtc_install` unpacks, in the directory
            // each archive keeps them in
            Self::Nvrtc => {
                rel == "LICENSE"
                    || ["lib/", "bin/x64/", "bin/"]
                        .iter()
                        .find_map(|d| rel.strip_prefix(d))
                        .is_some_and(|name| {
                            !name.contains('/') && crate::nvrtc_install::is_library_name(name)
                        })
            }
        }
    }
}

fn runtime_manifest_rel_ok(rel: &str) -> bool {
    let Some((head, rest)) = rel.split_once('/') else {
        return false;
    };
    let source = |rest: &str| rest.starts_with("src/") && rest.ends_with(".rs");
    match head {
        "abi" => matches!(rest, "Cargo.toml" | "build.rs") || source(rest),
        "host" => matches!(rest, "Cargo.toml" | "Cargo.lock" | "build.rs") || source(rest),
        "intern" => {
            matches!(rest, "Cargo.toml" | "build.rs")
                || ((rest.starts_with("src/") || rest.starts_with("benches/"))
                    && rest.ends_with(".rs"))
        }
        "store" | "tableau" | "value" => matches!(rest, "Cargo.toml" | "build.rs") || source(rest),
        // the shared model files trees before warpspec-store held at the root
        "model" => rest.ends_with(".rs"),
        "gen" => rest
            .strip_prefix("modules/")
            .is_some_and(|name| !name.contains('/') && name.ends_with(".tla")),
        _ => false,
    }
}

/// First line of every warpspec tree manifest (`.complete` in `v1/runtime/<hash>/` and
/// `v1/bundled/<hash>/`, `.warpspec-manifest` in `v1/models/<key>/gpu-src/`, `.warpspec-nvrtc`
/// in `nvrtc/<install>/`)
pub const TREE_MANIFEST_VERSION: &str = "warpspec-tree-v1";

/// Ownership manifest written inside `models/<key>/gpu-src/`
pub const GPU_SRC_MANIFEST: &str = ".warpspec-manifest";

/// Ownership manifest an NVRTC install writes inside `nvrtc/<version>-<platform>/` before it
/// renames the tree into place
pub const NVRTC_MANIFEST: &str = ".warpspec-nvrtc";

/// Upper bound on a tree manifest's byte length
const MAX_MANIFEST_BYTES: u64 = 1 << 20;

/// What a manifest lists at one relative path
#[derive(Clone, Debug, PartialEq, Eq)]
enum ManifestEntry {
    /// A regular file of this lowercase hex SHA-256 and byte length, listed as
    /// `<sha256> <len> <rel>`
    File { sha256: String, len: u64 },
    /// A symlink to this sibling name, listed as `link <target> <rel>`, in a tree whose kind
    /// allows links ([`TreeKind::allows_links`])
    Link { target: String },
}

/// Parsed manifest of a warpspec-written tree: what every relative path holds
struct TreeManifest {
    files: BTreeMap<String, ManifestEntry>,
}

/// Renders a deterministic `warpspec-tree-v1` manifest for `kind`, `hash` and `entries`
fn render_manifest(
    kind: TreeKind,
    hash: &str,
    entries: &BTreeMap<String, ManifestEntry>,
) -> String {
    let mut out = format!("{TREE_MANIFEST_VERSION}\n{} {hash}\n", kind.as_str());
    for (rel, entry) in entries {
        match entry {
            ManifestEntry::File { sha256, len } => out.push_str(&format!("{sha256} {len} {rel}\n")),
            ManifestEntry::Link { target } => out.push_str(&format!("link {target} {rel}\n")),
        }
    }
    out
}

/// Renders a deterministic `warpspec-tree-v1` manifest for `kind`, `hash` and `files`
pub(crate) fn render_tree_manifest<'a>(
    kind: TreeKind,
    hash: &str,
    files: impl IntoIterator<Item = (&'a str, &'a [u8])>,
) -> String {
    let entries = files
        .into_iter()
        .map(|(rel, bytes)| {
            let entry = ManifestEntry::File {
                sha256: crate::cache::hash_bytes(bytes),
                len: bytes.len() as u64,
            };
            (rel.to_string(), entry)
        })
        .collect();
    render_manifest(kind, hash, &entries)
}

/// Whether `target`, what a link in a tree of `kind` points at, names a sibling the tree may
/// hold: a bare library name, never a path out of its directory
fn link_target_ok(kind: TreeKind, target: &str) -> bool {
    kind.allows_links()
        && !target.contains(['/', '\\'])
        && crate::nvrtc_install::is_library_name(target)
}

/// Cached `warpspec-tree-v1` manifest for this binary's active `Runtime` or `Bundled` tree
fn embedded_tree_manifest(kind: TreeKind) -> &'static str {
    static RUNTIME_MANIFEST: OnceLock<String> = OnceLock::new();
    static BUNDLED_MANIFEST: OnceLock<String> = OnceLock::new();
    match kind {
        TreeKind::Runtime => RUNTIME_MANIFEST.get_or_init(|| {
            render_tree_manifest(
                TreeKind::Runtime,
                hash(),
                FILES
                    .iter()
                    .filter(|(rel, _)| shared_file(rel))
                    .map(|(rel, contents)| (*rel, contents.as_bytes())),
            )
        }),
        TreeKind::Bundled => BUNDLED_MANIFEST.get_or_init(|| {
            render_tree_manifest(
                TreeKind::Bundled,
                hash(),
                BUNDLED_FILES
                    .iter()
                    .map(|(rel, contents)| (*rel, contents.as_bytes())),
            )
        }),
        TreeKind::GpuSrc | TreeKind::Nvrtc => {
            unreachable!("gpu-src and NVRTC manifests are rendered per tree")
        }
    }
}

/// Parses a `warpspec-tree-v1` manifest for `expected_kind` and optional `expected_hash`
fn parse_tree_manifest(
    text: &str,
    expected_kind: TreeKind,
    expected_hash: Option<&str>,
) -> Option<TreeManifest> {
    let mut lines = text.lines();
    if lines.next()? != TREE_MANIFEST_VERSION {
        return None;
    }
    let (kind_str, manifest_hash) = lines.next()?.split_once(' ')?;
    if kind_str != expected_kind.as_str() {
        return None;
    }
    match expected_hash {
        Some(h) if manifest_hash != h => return None,
        None if !crate::cache::is_hex(manifest_hash, 16) => return None,
        _ => {}
    }
    let mut files = BTreeMap::new();
    for line in lines {
        let mut parts = line.splitn(3, ' ');
        let head = parts.next()?;
        let second = parts.next()?;
        let rel = parts.next()?;
        let entry = if head == "link" {
            if !link_target_ok(expected_kind, second) {
                return None;
            }
            ManifestEntry::Link {
                target: second.to_string(),
            }
        } else {
            if !crate::cache::is_hex(head, 64) {
                return None;
            }
            ManifestEntry::File {
                sha256: head.to_string(),
                len: second.parse().ok()?,
            }
        };
        if !expected_kind.allows_manifest_rel(rel) || files.insert(rel.to_string(), entry).is_some()
        {
            return None;
        }
    }
    if files.is_empty() {
        return None;
    }
    Some(TreeManifest { files })
}

/// Reads the regular file `leaf` directly inside `dir` (never following a symlink) if its size
/// is at most `limit` bytes
fn read_regular_limited(dir: &Path, leaf: &str, limit: u64) -> Option<Vec<u8>> {
    let file = warpspec_cachefile::open_regular_under(dir, Path::new(leaf)).ok()?;
    let meta = file.metadata().ok()?;
    if meta.len() > limit {
        return None;
    }
    let mut buf = Vec::with_capacity(meta.len() as usize);
    file.take(limit + 1).read_to_end(&mut buf).ok()?;
    (buf.len() as u64 <= limit).then_some(buf)
}

/// Whether the regular file `leaf` directly inside `dir` (never following a symlink) is exactly
/// `len` bytes with this lowercase hex SHA-256, hashed as it streams so a large library is never
/// held in memory
fn regular_file_matches(dir: &Path, leaf: &str, len: u64, sha256: &str) -> bool {
    use sha2::{Digest, Sha256};
    let Ok(file) = warpspec_cachefile::open_regular_under(dir, Path::new(leaf)) else {
        return false;
    };
    if file.metadata().map(|m| m.len()).ok() != Some(len) {
        return false;
    }
    let mut hasher = Sha256::new();
    let mut reader = file.take(len.saturating_add(1));
    let mut buf = vec![0u8; 64 << 10];
    let mut read = 0u64;
    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                read = read.saturating_add(n as u64);
                hasher.update(&buf[..n]);
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return false,
        }
    }
    read == len && format!("{:x}", hasher.finalize()) == sha256
}

/// Verifies that the real directory `dir` holds exactly the entries listed in `manifest` (each
/// file matching its expected byte length and SHA-256 digest, each link, where the kind allows
/// links, pointing at its listed target), the manifest file itself, and no extra files,
/// unexpected directories, other symlinks or special files at any depth
fn verify_dir_against_manifest(dir: &Path, kind: TreeKind, manifest: &TreeManifest) -> bool {
    let Ok(meta) = std::fs::symlink_metadata(dir) else {
        return false;
    };
    if meta.is_symlink() || !meta.is_dir() {
        return false;
    }
    let mut expected = manifest.files.clone();
    let mut allowed_dirs = BTreeSet::new();
    for rel in expected.keys() {
        let mut cur = rel.as_str();
        while let Some((parent, _)) = cur.rsplit_once('/') {
            allowed_dirs.insert(parent.to_string());
            cur = parent;
        }
    }
    let manifest_name = kind.manifest_file();
    fn walk(
        cur: &Path,
        prefix: &str,
        manifest_name: &str,
        expected: &mut BTreeMap<String, ManifestEntry>,
        allowed_dirs: &BTreeSet<String>,
    ) -> bool {
        let Ok(entries) = std::fs::read_dir(cur) else {
            return false;
        };
        for entry in entries {
            let Ok(entry) = entry else {
                return false;
            };
            let Ok(ft) = entry.file_type() else {
                return false;
            };
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return false;
            };
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            let ok = if ft.is_symlink() {
                // only a link the manifest lists, still pointing where it did
                matches!(expected.remove(&rel), Some(ManifestEntry::Link { target })
                    if std::fs::read_link(entry.path())
                        .is_ok_and(|t| t.to_str() == Some(target.as_str())))
            } else if ft.is_dir() {
                allowed_dirs.contains(&rel)
                    && walk(&entry.path(), &rel, manifest_name, expected, allowed_dirs)
            } else if ft.is_file() && rel == manifest_name {
                true
            } else if ft.is_file() {
                matches!(expected.remove(&rel), Some(ManifestEntry::File { sha256, len })
                    if regular_file_matches(cur, name, len, &sha256))
            } else {
                false
            };
            if !ok {
                return false;
            }
        }
        true
    }
    walk(dir, "", manifest_name, &mut expected, &allowed_dirs) && expected.is_empty()
}

/// Writes `GPU_SRC_MANIFEST` inside `dir` covering every file currently in `dir`
pub(crate) fn write_gpu_src_manifest(dir: &Path) -> Result<()> {
    let mut files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    fn collect(cur: &Path, prefix: &str, out: &mut BTreeMap<String, Vec<u8>>) -> Result<()> {
        for entry in std::fs::read_dir(cur)
            .wrap_err_with(|| format!("read GPU source directory {}", cur.display()))?
        {
            let entry = entry.wrap_err_with(|| format!("read entry in {}", cur.display()))?;
            let ft = entry
                .file_type()
                .wrap_err_with(|| format!("stat {}", entry.path().display()))?;
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return Err(eyre!("non-UTF-8 path in {}", cur.display()));
            };
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            if ft.is_symlink() {
                return Err(eyre!("unexpected symlink {}", entry.path().display()));
            }
            if ft.is_dir() {
                collect(&entry.path(), &rel, out)?;
            } else if ft.is_file() {
                if rel == GPU_SRC_MANIFEST {
                    continue;
                }
                if !TreeKind::GpuSrc.allows_manifest_rel(&rel) {
                    return Err(eyre!(
                        "unexpected GPU source file {}",
                        entry.path().display()
                    ));
                }
                let bytes = std::fs::read(entry.path())
                    .wrap_err_with(|| format!("read {}", entry.path().display()))?;
                out.insert(rel, bytes);
            } else {
                return Err(eyre!("unexpected special entry {}", entry.path().display()));
            }
        }
        Ok(())
    }
    collect(dir, "", &mut files)?;
    let manifest = render_tree_manifest(
        TreeKind::GpuSrc,
        hash(),
        files.iter().map(|(k, v)| (k.as_str(), v.as_slice())),
    );
    warpspec_cachefile::write_atomic_under(
        dir,
        Path::new(GPU_SRC_MANIFEST),
        manifest.as_bytes(),
        warpspec_cachefile::Replace::Any,
    )
    .wrap_err_with(|| format!("write {}", dir.join(GPU_SRC_MANIFEST).display()))?;
    Ok(())
}

/// Whether `dir` is provably a warpspec-owned `runtime/<hash>/` or `bundled/<hash>/` tree:
/// the single ownership rule shared by `doctor`, writers (`shared`/`bundled`), `cache status`,
/// `cache prune`, `cache clean` and auto-eviction
///
/// - For this binary's active hash (`EMBEDDED && hash == runtime::hash()`), the tree must match
///   the embedded files byte-for-byte with no extra files, edits, symlinks or special files (in
///   `v1/`, `.complete` must also equal the exact `warpspec-tree-v1` manifest).
/// - For another version's hash in `v1/` (`Provenance::Layout`), `.complete` must parse as a
///   valid `warpspec-tree-v1` manifest for `(kind, hash)` and every file in `dir` must match it
///   by byte length and SHA-256 with no extra or missing files.
/// - For another version's hash written before `v1/` (`Provenance::Legacy`), a `warpspec-tree-v1`
///   manifest is verified when present, else 0.2's plain `<hash>` `.complete` and layout rules
///   apply.
pub(crate) fn is_owned_tree(
    kind: TreeKind,
    hash_name: &str,
    dir: &Path,
    provenance: Provenance,
) -> bool {
    debug_assert!(matches!(kind, TreeKind::Runtime | TreeKind::Bundled));
    let Some(bytes) = read_regular_limited(dir, ".complete", MAX_MANIFEST_BYTES) else {
        return false;
    };
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return false;
    };
    if EMBEDDED && hash_name == hash() {
        let marker_ok = match provenance {
            Provenance::Layout => text == embedded_tree_manifest(kind),
            Provenance::Legacy => text == embedded_tree_manifest(kind) || text.trim() == hash_name,
        };
        if !marker_ok {
            return false;
        }
        return match kind {
            TreeKind::Runtime => {
                holds_exactly_dir(dir, FILES.iter().filter(|(rel, _)| shared_file(rel)))
            }
            TreeKind::Bundled => holds_exactly_dir(dir, BUNDLED_FILES.iter()),
            TreeKind::GpuSrc | TreeKind::Nvrtc => false,
        };
    }
    if let Some(manifest) = parse_tree_manifest(text, kind, Some(hash_name)) {
        return verify_dir_against_manifest(dir, kind, &manifest);
    }
    // `v1/` always writes and requires a `warpspec-tree-v1` manifest; only pre-`v1/` legacy
    // trees written by 0.2 have a plain `<hash>` `.complete`
    if provenance == Provenance::Layout {
        return false;
    }
    if text.trim() != hash_name {
        return false;
    }
    match kind {
        TreeKind::Runtime => crate::cache::is_legacy_02_runtime_tree(dir),
        TreeKind::Bundled => crate::cache::is_legacy_02_bundled_tree(dir),
        TreeKind::GpuSrc | TreeKind::Nvrtc => false,
    }
}

/// Every file 0.2.0 and 0.2.1 wrote into a `models/<key>/gpu-src/` tree besides its PTX: the
/// runtime sources their `cli/build.rs` embedded. Frozen here, as this release embeds other
/// sources at other paths (and a crates.io build embeds no `kernels/`)
const GPU_SRC_02_FILES: &[&str] = &[
    "gen/modules/Bags.tla",
    "host/Cargo.lock",
    "host/Cargo.toml",
    "host/src/checkpoint.rs",
    "host/src/continue_check.rs",
    "host/src/coverage.rs",
    "host/src/dfid.rs",
    "host/src/dump.rs",
    "host/src/explore.rs",
    "host/src/fair.rs",
    "host/src/generated.rs",
    "host/src/lamport.rs",
    "host/src/lib.rs",
    "host/src/liveness.rs",
    "host/src/main.rs",
    "host/src/memory.rs",
    "host/src/model_abi.rs",
    "host/src/rt.rs",
    "host/src/simulate.rs",
    "host/src/spill.rs",
    "host/src/spill/cpu.rs",
    "host/src/spill/gpu.rs",
    "host/src/trace.rs",
    "kernels/Cargo.lock",
    "kernels/Cargo.toml",
    "kernels/rust-toolchain.toml",
    "kernels/src/lib.rs",
    "kernels/src/models.rs",
    "model/cset.rs",
    "model/ewd998.rs",
    "model/fair.rs",
    "model/lamport.rs",
    "model/spill.rs",
];

/// Whether `dir` is provably a `models/<key>/gpu-src/` tree warpspec wrote, with no unexpected
/// files, user edits or symlinks. Used by both `gpu_build::tree` and cache maintenance
pub(crate) fn is_owned_gpu_src_tree(dir: &Path, stamped: bool) -> bool {
    if let Some(bytes) = read_regular_limited(dir, GPU_SRC_MANIFEST, MAX_MANIFEST_BYTES)
        && let Ok(text) = std::str::from_utf8(&bytes)
        && let Some(manifest) = parse_tree_manifest(text, TreeKind::GpuSrc, None)
    {
        return verify_dir_against_manifest(dir, TreeKind::GpuSrc, &manifest);
    }
    if stamped {
        return false;
    }
    // pre-`v1/` legacy `gpu-src/` had no manifest: accept only the paths 0.2 wrote plus
    // `kernels/ptx/*.ptx`, rejecting any extra `.rs` files such as `experiment.rs`
    let allowed_files: BTreeSet<&str> = GPU_SRC_02_FILES.iter().copied().collect();
    let mut allowed_dirs: BTreeSet<String> = BTreeSet::new();
    for rel in &allowed_files {
        let mut cur = *rel;
        while let Some((parent, _)) = cur.rsplit_once('/') {
            allowed_dirs.insert(parent.to_string());
            cur = parent;
        }
    }
    allowed_dirs.insert("kernels/ptx".to_string());
    fn walk(
        cur: &Path,
        prefix: &str,
        allowed_files: &BTreeSet<&str>,
        allowed_dirs: &BTreeSet<String>,
    ) -> bool {
        let Ok(entries) = std::fs::read_dir(cur) else {
            return false;
        };
        for entry in entries {
            let Ok(entry) = entry else {
                return false;
            };
            let Ok(ft) = entry.file_type() else {
                return false;
            };
            if ft.is_symlink() {
                return false;
            }
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return false;
            };
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            let ok = if ft.is_dir() {
                allowed_dirs.contains(&rel)
                    && walk(&entry.path(), &rel, allowed_files, allowed_dirs)
            } else if ft.is_file() {
                allowed_files.contains(rel.as_str())
                    || rel
                        .strip_prefix("kernels/ptx/")
                        .is_some_and(|f| !f.contains('/') && f.ends_with(".ptx"))
            } else {
                false
            };
            if !ok {
                return false;
            }
        }
        true
    }
    std::fs::symlink_metadata(dir).is_ok_and(|m| !m.is_symlink() && m.is_dir())
        && walk(dir, "", &allowed_files, &allowed_dirs)
}

/// Writes [`NVRTC_MANIFEST`] inside `dir`, an NVRTC tree an install unpacked and has not yet
/// renamed to `nvrtc/<install>/`, listing every file by length and SHA-256 and every SONAME
/// link by target, so maintenance can tell it from anything else under `nvrtc/` and from an
/// install edited since. Refuses a tree holding anything an install does not unpack
pub(crate) fn write_nvrtc_manifest(dir: &Path, install: &str) -> Result<(), String> {
    fn collect(
        cur: &Path,
        prefix: &str,
        out: &mut BTreeMap<String, ManifestEntry>,
    ) -> Result<(), String> {
        let entries = std::fs::read_dir(cur).map_err(|e| format!("read {}: {e}", cur.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("read {}: {e}", cur.display()))?;
            let path = entry.path();
            let ft = entry
                .file_type()
                .map_err(|e| format!("stat {}: {e}", path.display()))?;
            let name = entry.file_name();
            let name = name
                .to_str()
                .ok_or_else(|| format!("non-UTF-8 path {}", path.display()))?;
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            if ft.is_dir() {
                collect(&path, &rel, out)?;
                continue;
            }
            let item = if ft.is_symlink() {
                let target = std::fs::read_link(&path)
                    .map_err(|e| format!("read link {}: {e}", path.display()))?;
                let target = target
                    .to_str()
                    .filter(|t| link_target_ok(TreeKind::Nvrtc, t))
                    .ok_or_else(|| format!("unexpected link {}", path.display()))?;
                ManifestEntry::Link {
                    target: target.to_string(),
                }
            } else if ft.is_file() {
                let mut hasher = <sha2::Sha256 as sha2::Digest>::new();
                let mut file = warpspec_cachefile::open_regular_under(cur, Path::new(name))
                    .map_err(|e| format!("open {}: {e}", path.display()))?;
                let len = std::io::copy(&mut file, &mut hasher)
                    .map_err(|e| format!("read {}: {e}", path.display()))?;
                ManifestEntry::File {
                    sha256: format!("{:x}", sha2::Digest::finalize(hasher)),
                    len,
                }
            } else {
                return Err(format!("unexpected special file {}", path.display()));
            };
            if !TreeKind::Nvrtc.allows_manifest_rel(&rel) {
                return Err(format!("unexpected NVRTC file {}", path.display()));
            }
            out.insert(rel, item);
        }
        Ok(())
    }
    let mut entries = BTreeMap::new();
    collect(dir, "", &mut entries)?;
    if entries.is_empty() {
        return Err(format!("{} holds no NVRTC", dir.display()));
    }
    let manifest = render_manifest(TreeKind::Nvrtc, install, &entries);
    warpspec_cachefile::write_atomic_under(
        dir,
        Path::new(NVRTC_MANIFEST),
        manifest.as_bytes(),
        warpspec_cachefile::Replace::Any,
    )
    .map_err(|e| format!("write {}: {e}", dir.join(NVRTC_MANIFEST).display()))
}

/// Whether `dir` is provably the NVRTC install `install` (`<version>-<platform>`) warpspec
/// wrote, whether at `nvrtc/<install>/` or set aside as `nvrtc/.<install>.replaced/`: a real
/// directory whose [`NVRTC_MANIFEST`] names `install` and lists exactly what it holds, each
/// file unedited and each link pointing where it did. The one rule `nvrtc_install`, `cache
/// status`, `cache clean` and `doctor` share, so a directory a user made under `nvrtc/`, an
/// install from a release that wrote no manifest, or an install with a foreign or edited file
/// is `other` and kept
pub(crate) fn is_owned_nvrtc_tree(dir: &Path, install: &str) -> bool {
    let Some(bytes) = read_regular_limited(dir, NVRTC_MANIFEST, MAX_MANIFEST_BYTES) else {
        return false;
    };
    std::str::from_utf8(&bytes)
        .ok()
        .and_then(|text| parse_tree_manifest(text, TreeKind::Nvrtc, Some(install)))
        .is_some_and(|manifest| verify_dir_against_manifest(dir, TreeKind::Nvrtc, &manifest))
}

/// The shared tree under `runtime/<hash>/`, written once, which the rustc runner builds read
pub fn shared(cache: &Cache) -> Result<SharedTree> {
    let hash = hash();
    let root = cache.runtime_dir(hash);
    ensure_tree(cache, TreeKind::Runtime, hash)?;
    Ok(SharedTree { root })
}

/// The generator's bundled modules under `bundled/<hash>/`, written once
pub fn bundled(cache: &Cache) -> Result<Bundled> {
    let hash = hash();
    let root = cache.bundled_dir(hash);
    ensure_tree(cache, TreeKind::Bundled, hash)?;
    Ok(Bundled { root })
}

/// Installs the tree at `<cache.root>/<top>/<hash>/` unless it is complete, marking it used by
/// this session so its own trim keeps it, and noting the write when it installed one. Under
/// `--no-cache` the session never trims, so installing a shared dependency there evicts nothing
fn ensure_tree(cache: &Cache, kind: TreeKind, hash: &str) -> Result<()> {
    let root = cache.root.join(kind.as_str()).join(hash);
    cache.protect(&root);
    if is_complete(&cache.root, kind, hash) {
        return Ok(());
    }

    // serialize concurrent repairs of one runtime hash so a process that saw a pruned tree
    // before another finished installing it never moves the new tree aside. std locks with
    // flock on Linux and macOS and LockFileEx on Windows, each held per open file, so threads
    // of one process that each open the lock exclude each other too
    let _lock = cache.runtime_lock(hash)?;
    install(cache, kind, hash, |_| {})?;
    cache.note_write();
    Ok(())
}

/// The state of this binary's `runtime/<hash>/` or `bundled/<hash>/` tree in a cache layout, as
/// the check that installs it would find it, read without changing anything
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeHealth {
    /// Finished: a check uses it as it is
    Complete,
    /// Absent, or incomplete with only unmodified embedded files in it: a check installs it
    Repairable,
    /// A symlink or non-directory, or a tree holding an edited embedded file, a foreign file, a
    /// symlink or a special file: every check that needs it stops with this error and keeps it
    Refused(String),
}

/// The health of this binary's `top` tree (`runtime` or `bundled`) under the layout `layout`,
/// by the same rules [`shared`] and [`bundled`] install it by, without writing, locking or
/// moving anything
pub fn tree_health(layout: &Path, top: &str) -> TreeHealth {
    let hash = hash();
    let kind = match top {
        crate::cache::RUNTIME => TreeKind::Runtime,
        crate::cache::BUNDLED => TreeKind::Bundled,
        _ => return TreeHealth::Refused(format!("{top} holds no embedded tree")),
    };
    if is_complete(layout, kind, hash) {
        return TreeHealth::Complete;
    }
    let root = layout.join(top).join(hash);
    match std::fs::symlink_metadata(&root) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return TreeHealth::Repairable,
        Err(e) => return TreeHealth::Refused(format!("read {}: {e}", root.display())),
        Ok(_) => {}
    }
    // a check reaches the tree only through real area directories
    if let Err(e) = warpspec_cachefile::verify_real_dir_under(layout, Path::new(top)) {
        return TreeHealth::Refused(format!("{}: {e}", layout.join(top).display()));
    }
    match verify_replaceable_incomplete_tree(&root, kind) {
        Ok(()) => TreeHealth::Repairable,
        Err(e) => TreeHealth::Refused(format!("{e:#}")),
    }
}

/// Whether `<layout>/<kind>/<hash>/` holds a finished tree: anchored at `layout` without
/// following symlinks, with `.complete` equal to this binary's `warpspec-tree-v1` manifest,
/// and holding exactly the embedded files of `kind` byte-for-byte with nothing else. The same
/// predicate backs `doctor`, `runtime::shared`/`bundled` and cache maintenance so they never
/// disagree on whether a tree is owned or foreign
fn is_complete(layout: &Path, kind: TreeKind, hash: &str) -> bool {
    let rel = Path::new(kind.as_str()).join(hash);
    if warpspec_cachefile::verify_real_dir_under(layout, &rel).is_err() {
        return false;
    }
    is_owned_tree(kind, hash, &layout.join(rel), Provenance::Layout)
}

/// Whether the real directory `dir` holds exactly the embedded `files`, each a regular file
/// matching its embedded contents byte-for-byte, `.complete`, and the directories between them,
/// with no other entry and no symlink anywhere
fn holds_exactly_dir(
    dir: &Path,
    files: impl Iterator<Item = &'static (&'static str, &'static str)>,
) -> bool {
    let mut expected: BTreeMap<String, &str> = files
        .map(|(rel, contents)| (rel.to_string(), *contents))
        .collect();
    let mut dirs = BTreeSet::new();
    for rel in expected.keys() {
        let mut cur = rel.as_str();
        while let Some((parent, _)) = cur.rsplit_once('/') {
            dirs.insert(parent.to_string());
            cur = parent;
        }
    }
    fn walk(
        dir: &Path,
        prefix: &str,
        expected: &mut BTreeMap<String, &str>,
        dirs: &BTreeSet<String>,
    ) -> bool {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return false;
        };
        for entry in entries {
            let Ok(entry) = entry else {
                return false;
            };
            let Ok(ft) = entry.file_type() else {
                return false;
            };
            if ft.is_symlink() {
                return false;
            }
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return false;
            };
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            let ok = if ft.is_dir() {
                dirs.contains(&rel) && walk(&entry.path(), &rel, expected, dirs)
            } else if ft.is_file() && rel == ".complete" {
                true
            } else if ft.is_file() {
                expected.remove(&rel).is_some_and(|contents| {
                    read_regular_limited(dir, name, contents.len() as u64)
                        .is_some_and(|b| b == contents.as_bytes())
                })
            } else {
                false
            };
            if !ok {
                return false;
            }
        }
        true
    }
    walk(dir, "", &mut expected, &dirs) && expected.is_empty()
}

/// Verifies that an incomplete directory at `root` contains only real directories and unmodified
/// regular files belonging to the embedded tree `kind` selects (plus an optional matching
/// `.complete` manifest), with at least one embedded file present and no modified files, foreign
/// files, symlinks or special files, so replacing it can never destroy user edits or data
fn verify_replaceable_incomplete_tree(root: &Path, kind: TreeKind) -> Result<()> {
    let meta = std::fs::symlink_metadata(root)
        .wrap_err_with(|| format!("read incomplete cache directory {}", root.display()))?;
    if meta.is_symlink() || !meta.is_dir() {
        return Err(eyre!(
            "refusing to replace {}: not a real directory",
            root.display()
        ));
    }
    let keep = kind.filter();
    let expected_manifest = embedded_tree_manifest(kind);
    let mut allowed_files: BTreeMap<&str, &str> = BTreeMap::new();
    let mut allowed_dirs: BTreeSet<String> = BTreeSet::new();
    for (rel, contents) in FILES.iter().filter(|(rel, _)| keep(rel)) {
        allowed_files.insert(*rel, *contents);
        let mut cur = *rel;
        while let Some((parent, _)) = cur.rsplit_once('/') {
            allowed_dirs.insert(parent.to_string());
            cur = parent;
        }
    }
    fn walk(
        root: &Path,
        cur: &Path,
        prefix: &str,
        expected_manifest: &str,
        allowed_files: &BTreeMap<&str, &str>,
        allowed_dirs: &BTreeSet<String>,
        saw_embedded: &mut bool,
    ) -> Result<()> {
        let entries = std::fs::read_dir(cur)
            .wrap_err_with(|| format!("read incomplete cache directory {}", cur.display()))?;
        for entry in entries {
            let entry = entry.wrap_err_with(|| format!("read entry in {}", cur.display()))?;
            let ft = entry
                .file_type()
                .wrap_err_with(|| format!("stat {}", entry.path().display()))?;
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return Err(eyre!(
                    "refusing to replace incomplete cache directory {}: contains non-UTF-8 entry {}",
                    root.display(),
                    entry.path().display()
                ));
            };
            if ft.is_symlink() {
                return Err(eyre!(
                    "refusing to replace incomplete cache directory {}: contains symlink {}",
                    root.display(),
                    entry.path().display()
                ));
            }
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            if ft.is_dir() {
                if !allowed_dirs.contains(&rel) {
                    return Err(eyre!(
                        "refusing to replace incomplete cache directory {}: contains unexpected directory {}",
                        root.display(),
                        entry.path().display()
                    ));
                }
                walk(
                    root,
                    &entry.path(),
                    &rel,
                    expected_manifest,
                    allowed_files,
                    allowed_dirs,
                    saw_embedded,
                )?;
            } else if ft.is_file() {
                if rel == ".complete" {
                    let Some(bytes) = read_regular_limited(cur, name, MAX_MANIFEST_BYTES) else {
                        return Err(eyre!(
                            "refusing to replace modified cache directory {}: {} does not match expected stamp",
                            root.display(),
                            entry.path().display()
                        ));
                    };
                    if bytes != expected_manifest.as_bytes() {
                        return Err(eyre!(
                            "refusing to replace modified cache directory {}: {} does not match expected stamp",
                            root.display(),
                            entry.path().display()
                        ));
                    }
                    continue;
                }
                let Some(&expected) = allowed_files.get(rel.as_str()) else {
                    return Err(eyre!(
                        "refusing to replace incomplete cache directory {}: contains unexpected file {}",
                        root.display(),
                        entry.path().display()
                    ));
                };
                let Some(bytes) = read_regular_limited(cur, name, expected.len() as u64) else {
                    return Err(eyre!(
                        "refusing to replace modified cache directory {}: {} does not match embedded contents",
                        root.display(),
                        entry.path().display()
                    ));
                };
                if bytes != expected.as_bytes() {
                    return Err(eyre!(
                        "refusing to replace modified cache directory {}: {} does not match embedded contents",
                        root.display(),
                        entry.path().display()
                    ));
                }
                *saw_embedded = true;
            } else {
                return Err(eyre!(
                    "refusing to replace incomplete cache directory {}: contains special entry {}",
                    root.display(),
                    entry.path().display()
                ));
            }
        }
        Ok(())
    }
    let mut saw_embedded = false;
    walk(
        root,
        root,
        "",
        expected_manifest,
        &allowed_files,
        &allowed_dirs,
        &mut saw_embedded,
    )?;
    if !saw_embedded {
        return Err(eyre!(
            "refusing to replace foreign or empty cache directory {}: missing embedded files",
            root.display()
        ));
    }
    Ok(())
}

/// The points in `install` where a test publishes a tree the way a binary from before the
/// runtime lock could, without taking it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    Staged,
    MovedAside,
}

/// How many times `install` replaces an incomplete tree before giving up on a cache that
/// another process keeps rewriting
const INSTALL_ATTEMPTS: usize = 4;

/// Installs the embedded files `kind` picks at `<cache.root>/<kind>/<hash>/` unless a complete
/// one is there. A concurrent process may publish a complete tree at any point; one for the
/// same hash holds the same files, so a complete tree found there is kept rather than moved
/// aside or treated as a failed install. An incomplete directory that holds any foreign file,
/// edited file or symlink is refused and preserved untouched
fn install(cache: &Cache, kind: TreeKind, hash: &str, mut at: impl FnMut(Step)) -> Result<()> {
    if is_complete(&cache.root, kind, hash) {
        return Ok(());
    }

    let top = kind.as_str();
    let root = cache.root.join(top).join(hash);
    // the tree is staged in a subdirectory, as the scratch directory itself carries its stamp
    let stage = cache.scratch("runtime")?;
    let tree = stage.path().join("tree");
    write_files(&tree, kind.filter())?;
    std::fs::write(tree.join(".complete"), embedded_tree_manifest(kind))?;
    warpspec_cachefile::ensure_real_dir_under(&cache.root, Path::new(top))
        .wrap_err_with(|| format!("create {}", cache.root.join(top).display()))?;
    at(Step::Staged);

    for _ in 0..INSTALL_ATTEMPTS {
        if is_complete(&cache.root, kind, hash) {
            return Ok(());
        }
        // never let POSIX `rename` silently overwrite a pre-existing empty foreign directory
        if root.symlink_metadata().is_err() {
            match std::fs::rename(&tree, &root) {
                Ok(()) => return Ok(()),
                Err(err) => {
                    if root.symlink_metadata().is_err() {
                        return Err(err).wrap_err_with(|| {
                            format!("could not write the runtime sources to {}", root.display())
                        });
                    }
                }
            }
            if is_complete(&cache.root, kind, hash) {
                return Ok(());
            }
        }

        // only replace an incomplete tree that contains exclusively unmodified embedded
        // files; never delete a directory that holds edited files, foreign files or symlinks
        verify_replaceable_incomplete_tree(&root, kind)?;
        let stale = cache.scratch("runtime-stale")?;
        match std::fs::rename(&root, stale.path().join("tree")) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(e).wrap_err_with(|| {
                    format!(
                        "move incomplete runtime sources aside from {}",
                        root.display()
                    )
                });
            }
        }
        at(Step::MovedAside);
    }

    if is_complete(&cache.root, kind, hash) {
        return Ok(());
    }
    Err(eyre!(
        "could not write the runtime sources to {}: another process kept replacing them",
        root.display()
    ))
}

/// Writes every embedded file under `dir`
pub fn write_into(dir: &Path) -> Result<Tree> {
    write_files(dir, |_| true)
}

/// Writes the embedded files `keep` picks under `dir`
fn write_files(dir: &Path, keep: impl Fn(&str) -> bool) -> Result<Tree> {
    embedded().map_err(|e| eyre!(e))?;
    for (rel, contents) in FILES.iter().filter(|(rel, _)| keep(rel)) {
        let path = dir.join(rel);
        std::fs::create_dir_all(path.parent().expect("a file has a parent"))
            .wrap_err_with(|| format!("create {}", path.display()))?;
        std::fs::write(&path, contents).wrap_err_with(|| format!("write {}", path.display()))?;
    }

    Ok(Tree {
        root: dir.to_path_buf(),
    })
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::sync::mpsc;
    use std::time::{Duration, SystemTime, UNIX_EPOCH};

    use super::{
        BUNDLED_FILES, FILES, GPU_SRC_02_FILES, Step, TreeKind, bundled, bundled_file,
        embedded_tree_manifest, hash, install, is_complete, is_owned_gpu_src_tree, is_owned_tree,
        render_tree_manifest, shared, shared_file, write_files, write_gpu_src_manifest, write_into,
    };
    use crate::cache::{Cache, Provenance};

    #[test]
    fn runners_embed_the_value_core_alone_with_its_own_manifest() {
        let embedded = |rel: &str| FILES.iter().find_map(|(r, c)| (*r == rel).then_some(*c));
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let on_disk =
            |rel: &str| std::fs::read_to_string(root.join(rel)).expect("a repository file");
        // the manifest and build script as written, not one made up for the runner
        assert_eq!(
            embedded("value/Cargo.toml"),
            Some(on_disk("crates/value/Cargo.toml").as_str())
        );
        assert_eq!(
            embedded("value/build.rs"),
            Some(on_disk("crates/value/build.rs").as_str())
        );
        assert!(embedded("value/src/canon.rs").is_some());
        // the TLC object model is no part of any runner
        let model: Vec<&str> = FILES
            .iter()
            .map(|(rel, _)| *rel)
            .filter(|rel| rel.starts_with("tlc-value/") || rel.contains("tlc_value"))
            .collect();
        assert_eq!(model, Vec::<&str>::new());
        assert!(
            FILES.iter().all(
                |(_, c)| !c.contains("warpspec_tlc_value") && !c.contains("warpspec-tlc-value")
            )
        );
    }

    #[test]
    fn the_bundled_run_is_exactly_the_bundled_files() {
        let filtered: Vec<_> = FILES.iter().filter(|(rel, _)| bundled_file(rel)).collect();
        let run: Vec<_> = BUNDLED_FILES.iter().collect();
        assert!(!run.is_empty());
        assert!(run.iter().any(|(rel, _)| *rel == "gen/modules/Bags.tla"));
        assert_eq!(run, filtered);
    }

    fn cache(dir: &Path) -> Cache {
        Cache::for_test(dir.to_path_buf())
    }

    /// A tree missing `.complete` and most embedded files, as a CI cache's cleanup leaves it,
    /// while the remaining file still holds its unmodified embedded bytes
    fn prune(root: &Path) {
        let cargo_toml = FILES
            .iter()
            .find_map(|(rel, contents)| (*rel == "host/Cargo.toml").then_some(*contents))
            .expect("host/Cargo.toml is embedded");
        std::fs::create_dir_all(root.join("host")).expect("a pruned tree");
        std::fs::write(root.join("host/Cargo.toml"), cargo_toml).expect("a pruned manifest");
    }

    /// Distinct mtime [`publish_unlocked`] stamps on `.complete` so a test can tell that
    /// concurrent publisher's tree apart from the one `install` staged
    const UNLOCKED_STAMP_SECS: u64 = 1_500_000_000;

    /// Publishes a complete tree at `root` concurrently without taking the runtime lock,
    /// stamping `.complete` with [`UNLOCKED_STAMP_SECS`] so [`published_unlocked`] can tell it
    /// apart
    fn publish_unlocked(cache: &Cache, root: &Path) {
        let tmp = cache.scratch("unlocked").expect("a scratch directory");
        let tree = tmp.path().join("tree");
        write_files(&tree, shared_file).expect("the tree");
        let complete = tree.join(".complete");
        std::fs::write(&complete, embedded_tree_manifest(TreeKind::Runtime)).expect("the marker");
        std::fs::File::options()
            .write(true)
            .open(&complete)
            .unwrap()
            .set_modified(UNIX_EPOCH + Duration::from_secs(UNLOCKED_STAMP_SECS))
            .unwrap();
        std::fs::rename(&tree, root).expect("publish");
    }

    /// Whether the tree at `root` is the one [`publish_unlocked`] published
    fn published_unlocked(root: &Path) -> bool {
        std::fs::metadata(root.join(".complete"))
            .and_then(|m| m.modified())
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .is_some_and(|d| d.as_secs() == UNLOCKED_STAMP_SECS)
    }

    fn scratch_entries(cache: &Cache) -> Vec<PathBuf> {
        std::fs::read_dir(cache.root.join("tmp"))
            .map(|d| d.map(|e| e.expect("an entry").path()).collect())
            .unwrap_or_default()
    }

    #[test]
    fn a_tree_published_after_the_pruned_one_moves_aside_is_kept() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let root = cache.runtime_dir(hash());
        prune(&root);

        let mut steps = Vec::new();
        install(&cache, TreeKind::Runtime, hash(), |step| {
            steps.push(step);
            if step == Step::MovedAside {
                publish_unlocked(&cache, &root);
            }
        })
        .expect("install accepts the published tree");

        assert_eq!(steps, [Step::Staged, Step::MovedAside]);
        assert!(is_complete(&cache.root, TreeKind::Runtime, hash()));
        assert!(published_unlocked(&root), "the published tree was replaced");
        assert!(root.join("host/Cargo.toml").is_file());
        assert_eq!(scratch_entries(&cache), Vec::<PathBuf>::new());
    }

    #[test]
    fn a_tree_published_while_staging_is_never_moved_aside() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let root = cache.runtime_dir(hash());
        prune(&root);

        let mut steps = Vec::new();
        install(&cache, TreeKind::Runtime, hash(), |step| {
            steps.push(step);
            if step == Step::Staged {
                std::fs::remove_dir_all(&root).expect("the pruned tree");
                publish_unlocked(&cache, &root);
            }
        })
        .expect("install accepts the published tree");

        assert_eq!(steps, [Step::Staged]);
        assert!(published_unlocked(&root), "the published tree moved aside");
        assert_eq!(scratch_entries(&cache), Vec::<PathBuf>::new());
    }

    #[test]
    fn a_pruned_tree_is_replaced() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let root = cache.runtime_dir(hash());
        prune(&root);

        let tree = shared(&cache).expect("the shared tree");
        assert_eq!(tree.root, root);
        assert!(is_complete(&cache.root, TreeKind::Runtime, hash()));
        assert!(root.join(".complete").is_file());
        let manifest = std::fs::read_to_string(root.join("host/Cargo.toml")).unwrap();
        assert!(manifest.contains("warpspec-host"));
        assert!(root.join("host/src/lib.rs").is_file());
        assert_eq!(scratch_entries(&cache), Vec::<PathBuf>::new());
    }

    #[test]
    fn incomplete_bundled_or_runtime_with_foreign_file_is_refused_and_preserved() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let b = bundled(&cache).expect("initial bundled install");
        let notes = b.root.join("notes.txt");
        std::fs::remove_file(b.root.join(".complete")).unwrap();
        std::fs::write(&notes, "review fixture notes\n").unwrap();

        let err = bundled(&cache).expect_err("must refuse incomplete bundled dir with notes.txt");
        assert!(
            err.to_string().contains("unexpected file"),
            "unexpected error: {err:#}"
        );
        assert_eq!(
            std::fs::read_to_string(&notes).unwrap(),
            "review fixture notes\n"
        );

        let r = cache.runtime_dir(hash());
        prune(&r);
        let r_notes = r.join("notes.txt");
        std::fs::write(&r_notes, "keep runtime notes\n").unwrap();
        let err = shared(&cache).expect_err("must refuse incomplete runtime dir with notes.txt");
        assert!(
            err.to_string().contains("unexpected file"),
            "unexpected error: {err:#}"
        );
        assert_eq!(
            std::fs::read_to_string(&r_notes).unwrap(),
            "keep runtime notes\n"
        );
    }

    /// A finished tree is trusted only as exactly the embedded files: a module planted in it,
    /// as a file or a symlink, or an embedded file edited in place, makes it unfinished and
    /// refused with the user's file preserved untouched; an empty pre-existing directory is
    /// likewise refused
    #[test]
    fn a_finished_tree_holding_anything_else_or_edited_is_refused() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let b = bundled(&cache).expect("the bundled tree");
        assert!(is_complete(&cache.root, TreeKind::Bundled, hash()));

        let planted = b.modules_dir().join("Planted.tla");
        std::fs::write(&planted, "---- MODULE Planted ----\n====\n").unwrap();
        assert!(!is_complete(&cache.root, TreeKind::Bundled, hash()));
        let err = bundled(&cache).expect_err("a planted module is refused");
        assert!(err.to_string().contains("unexpected file"), "{err:#}");
        assert!(planted.is_file());
        std::fs::remove_file(&planted).unwrap();

        #[cfg(unix)]
        {
            let outside = dir.path().join("Outside.tla");
            std::fs::write(&outside, "---- MODULE Outside ----\n====\n").unwrap();
            std::os::unix::fs::symlink(&outside, &planted).unwrap();
            assert!(!is_complete(&cache.root, TreeKind::Bundled, hash()));
            let err = bundled(&cache).expect_err("a planted link is refused");
            assert!(err.to_string().contains("symlink"), "{err:#}");
            assert!(std::fs::symlink_metadata(&planted).is_ok());
            std::fs::remove_file(&planted).unwrap();
        }

        let bags = b.modules_dir().join("Bags.tla");
        let edited = "---- MODULE Bags ----\n\\* user edit\n====\n";
        std::fs::write(&bags, edited).unwrap();
        assert!(!is_complete(&cache.root, TreeKind::Bundled, hash()));
        let err = bundled(&cache).expect_err("an edited bundled module must be refused");
        assert!(
            err.to_string().contains("does not match embedded contents"),
            "{err:#}"
        );
        assert_eq!(std::fs::read_to_string(&bags).unwrap(), edited);

        // an empty pre-existing directory at bundled/<hash> is also refused, never overwritten
        let dir2 = tempfile::tempdir().expect("a temporary directory");
        let cache2 = Cache::for_test(dir2.path().to_path_buf());
        let empty = cache2.bundled_dir(hash());
        std::fs::create_dir_all(&empty).unwrap();
        let err = bundled(&cache2).expect_err("empty pre-existing bundled dir must be refused");
        assert!(
            err.to_string().contains("missing embedded files"),
            "{err:#}"
        );
        assert!(std::fs::read_dir(&empty).unwrap().next().is_none());
    }

    #[test]
    fn threads_repairing_one_cache_and_two_caches_all_succeed() {
        let one = tempfile::tempdir().expect("a temporary directory");
        let two = tempfile::tempdir().expect("a temporary directory");
        let caches = [cache(one.path()), cache(two.path())];
        for cache in &caches {
            prune(&cache.runtime_dir(hash()));
        }

        let barrier = std::sync::Barrier::new(8);
        std::thread::scope(|s| {
            for i in 0..8 {
                let cache = &caches[i % 2];
                let barrier = &barrier;
                s.spawn(move || {
                    barrier.wait();
                    let tree = shared(cache).expect("the shared tree");
                    assert!(tree.host_dir().join("Cargo.toml").is_file());
                });
            }
        });
        for cache in &caches {
            let root = cache.runtime_dir(hash());
            assert!(is_complete(&cache.root, TreeKind::Runtime, hash()));
            assert!(root.join(".complete").is_file());
            assert!(root.join("host/src/lib.rs").is_file());
        }
    }

    #[test]
    fn the_runtime_lock_excludes_threads_of_one_process_per_cache() {
        let one = tempfile::tempdir().expect("a temporary directory");
        let two = tempfile::tempdir().expect("a temporary directory");
        let held = cache(one.path()).runtime_lock(hash()).expect("the lock");

        let (other_tx, other_rx) = mpsc::channel();
        let (same_tx, same_rx) = mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let _lock = cache(two.path()).runtime_lock(hash()).expect("the lock");
                other_tx.send(()).expect("send");
            });
            s.spawn(|| {
                let _lock = cache(one.path()).runtime_lock(hash()).expect("the lock");
                same_tx.send(()).expect("send");
            });

            other_rx
                .recv_timeout(Duration::from_secs(10))
                .expect("an independent cache's lock never waits");
            assert!(
                same_rx.recv_timeout(Duration::from_millis(300)).is_err(),
                "a second open of a held lock went through"
            );
            drop(held);
            same_rx
                .recv_timeout(Duration::from_secs(10))
                .expect("the lock is taken once released");
        });
    }

    /// build.rs names the runtime as hashing the embedded files here would
    #[test]
    fn the_build_time_hash_is_the_files_hash() {
        let full =
            crate::cache::hash_parts(FILES.iter().flat_map(|(p, c)| [p.as_bytes(), c.as_bytes()]));
        assert_eq!(hash(), &full[..16]);
    }

    /// A check that runs no rustc build writes the bundled modules alone
    #[test]
    fn the_bundled_tree_holds_only_the_generator_modules() {
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().to_path_buf());
        let b = bundled(&cache).unwrap();
        assert!(b.modules_dir().join("Bags.tla").is_file());
        assert!(!b.root.join("host").exists());
        assert!(!cache.runtime_dir(hash()).exists());
        let s = shared(&cache).unwrap();
        assert!(s.host_dir().join("Cargo.toml").is_file());
        assert!(!s.root.join("kernels").exists());
    }

    /// An unexpected `.rs` file or a same-length in-place edit inside an active or stale
    /// `runtime/`, `bundled/`, or `gpu-src/` tree makes it unowned so maintenance and writers
    /// both refuse to delete it
    #[test]
    fn unexpected_files_and_same_length_edits_make_trees_unowned() {
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().to_path_buf());
        let s = shared(&cache).unwrap();
        assert!(is_owned_tree(
            TreeKind::Runtime,
            hash(),
            &s.root,
            Provenance::Layout
        ));

        // unexpected .rs file inside active runtime/host/src/
        let experiment = s.root.join("host/src/experiment.rs");
        std::fs::write(&experiment, "pub fn keep_this() {}\n").unwrap();
        assert!(!is_owned_tree(
            TreeKind::Runtime,
            hash(),
            &s.root,
            Provenance::Layout
        ));
        std::fs::remove_file(&experiment).unwrap();
        assert!(is_owned_tree(
            TreeKind::Runtime,
            hash(),
            &s.root,
            Provenance::Layout
        ));

        // same-length edit to an embedded runtime file
        let lib = s.root.join("host/src/lib.rs");
        let orig = std::fs::read(&lib).unwrap();
        let mut edited = orig.clone();
        edited[0] ^= 0x01;
        std::fs::write(&lib, &edited).unwrap();
        assert!(!is_owned_tree(
            TreeKind::Runtime,
            hash(),
            &s.root,
            Provenance::Layout
        ));
        assert!(matches!(
            super::tree_health(&cache.root, crate::cache::RUNTIME),
            super::TreeHealth::Refused(_)
        ));
        std::fs::write(&lib, &orig).unwrap();

        // stale runtime tree with a valid manifest: owned until an extra .rs file or edit arrives
        let stale_hash = "0000000000000000";
        let stale = dir.path().join("runtime").join(stale_hash);
        std::fs::create_dir_all(stale.join("host/src")).unwrap();
        let cargo_toml = b"[package]\nname = \"warpspec-host\"\n";
        let lib_rs = b"// old host\n";
        std::fs::write(stale.join("host/Cargo.toml"), cargo_toml).unwrap();
        std::fs::write(stale.join("host/src/lib.rs"), lib_rs).unwrap();
        let manifest = render_tree_manifest(
            TreeKind::Runtime,
            stale_hash,
            [
                ("host/Cargo.toml", cargo_toml.as_slice()),
                ("host/src/lib.rs", lib_rs.as_slice()),
            ],
        );
        std::fs::write(stale.join(".complete"), &manifest).unwrap();
        assert!(is_owned_tree(
            TreeKind::Runtime,
            stale_hash,
            &stale,
            Provenance::Layout
        ));
        let stale_exp = stale.join("host/src/experiment.rs");
        std::fs::write(&stale_exp, "pub fn keep_stale() {}\n").unwrap();
        assert!(!is_owned_tree(
            TreeKind::Runtime,
            stale_hash,
            &stale,
            Provenance::Layout
        ));
        std::fs::remove_file(&stale_exp).unwrap();
        // same-length edit to stale host/src/lib.rs fails SHA-256 manifest verification
        std::fs::write(stale.join("host/src/lib.rs"), b"// new host\n").unwrap();
        assert!(!is_owned_tree(
            TreeKind::Runtime,
            stale_hash,
            &stale,
            Provenance::Layout
        ));

        // a 0.2 gpu-src, with no manifest, holds 0.2's sources, kernels/ included, and its PTX
        let legacy = dir.path().join("legacy-gpu-src");
        for rel in GPU_SRC_02_FILES
            .iter()
            .chain(&["kernels/ptx/tla_gpu.sm_120.ptx"])
        {
            let path = legacy.join(rel);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, "// 0.2\n").unwrap();
        }
        assert!(is_owned_gpu_src_tree(&legacy, false));
        assert!(!is_owned_gpu_src_tree(&legacy, true));
        std::fs::write(legacy.join("model/experiment.rs"), "pub fn keep() {}\n").unwrap();
        assert!(!is_owned_gpu_src_tree(&legacy, false));

        // gpu-src with manifest rejects unexpected experiment.rs
        let gpu_src = dir.path().join("gpu-src");
        write_into(&gpu_src).unwrap();
        write_gpu_src_manifest(&gpu_src).unwrap();
        assert!(is_owned_gpu_src_tree(&gpu_src, true));
        std::fs::write(gpu_src.join("host/src/experiment.rs"), "pub fn keep() {}\n").unwrap();
        assert!(!is_owned_gpu_src_tree(&gpu_src, true));
        let _ = SystemTime::now();
    }
}
