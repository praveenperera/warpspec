//! Embeds the sources `warpspec check` builds each generated model against: the host driver
//! crate, the interned-value arena and the visited-set storage it depends on, the kernel crate
//! for cuda-oxide GPU runs and the generator's bundled modules. Walking the directories, not
//! listing files, keeps a new file under host/src or kernels/src embedded without touching
//! this script
//!
//! The runtime packages (warpspec-host, warpspec-intern, warpspec-value, warpspec-store,
//! warpspec-tableau and warpspec-modules) are direct dependencies whose build scripts report their source directories through their
//! `links` keys (`DEP_WARPSPEC_HOST_ROOT` and the rest), so the same tree comes together in the
//! repository and from packaged crates, as `cargo install warpspec` builds them. A packaged
//! crate's original manifest, with its path dependencies, is its `Cargo.toml.orig`, and
//! `cargo package` rewrites host's Cargo.lock to name the sibling crates from the registry, so
//! the embedded lock file names them by path again. The cuda-oxide kernel crate is never
//! published: only a build in the repository embeds it

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

/// Where this crate is being built from
enum Layout {
    /// The warpspec repository, whose root holds crates/kernels and the code build's sources
    Repository { root: PathBuf },
    /// A packaged crate on its own; its dependencies come pinned by Cargo.lock
    Packaged { manifest: PathBuf },
}

impl Layout {
    fn detect(manifest: PathBuf) -> Self {
        if manifest.join("crates/host/Cargo.toml").is_file()
            && manifest.join("crates/kernels/Cargo.toml").is_file()
        {
            Self::Repository { root: manifest }
        } else {
            Self::Packaged { manifest }
        }
    }
}

/// One file of the runtime tree: its path in the tree and the file whose contents it holds
struct Entry {
    rel: String,
    source: PathBuf,
}

/// A runtime package's sources as a dependency's build script reports them
#[derive(Clone)]
struct Package {
    /// Its directory in the runtime tree, which its siblings' path dependencies name
    tree_dir: &'static str,
    root: PathBuf,
    /// The manifest as written, with its path dependencies
    manifest: PathBuf,
}

impl Package {
    /// The package whose `links` key is `links`, from its build script's `root` metadata; a
    /// `packaged` one keeps its manifest as written beside the one cargo normalized
    fn from_links(tree_dir: &'static str, links: &str, packaged: bool) -> Result<Self, String> {
        let var = format!("DEP_{}_ROOT", links.to_uppercase());
        println!("cargo::rerun-if-env-changed={var}");
        let root = PathBuf::from(
            std::env::var_os(&var)
                .unwrap_or_else(|| panic!("{links}'s build script reports its root as {var}")),
        );
        let manifest = root.join(if packaged {
            "Cargo.toml.orig"
        } else {
            "Cargo.toml"
        });
        if !manifest.is_file() {
            return Err(format!(
                "{} is missing, the manifest as written with its path dependencies",
                manifest.display()
            ));
        }
        Ok(Self {
            tree_dir,
            root,
            manifest,
        })
    }

    /// The package's `[package].name`
    fn name(&self) -> String {
        let text = std::fs::read_to_string(&self.manifest)
            .unwrap_or_else(|e| panic!("read {}: {e}", self.manifest.display()));
        let manifest: toml::Table = toml::from_str(&text)
            .unwrap_or_else(|e| panic!("parse {}: {e}", self.manifest.display()));
        manifest
            .get("package")
            .and_then(|p| p.get("name"))
            .and_then(toml::Value::as_str)
            .unwrap_or_else(|| panic!("{} names no package", self.manifest.display()))
            .to_owned()
    }

    /// The manifest as written, `rest` (files relative to the package root) and every `.rs`
    /// file under its `src/`
    fn entries(&self, rest: &[&str]) -> Vec<Entry> {
        let mut out = vec![Entry {
            rel: format!("{}/Cargo.toml", self.tree_dir),
            source: self.manifest.clone(),
        }];
        for rel in rest {
            out.push(Entry {
                rel: format!("{}/{rel}", self.tree_dir),
                source: self.root.join(rel),
            });
        }
        for rel in walk(&self.root, "src", true, "rs") {
            out.push(Entry {
                rel: format!("{}/{}", self.tree_dir, slashed(&rel)),
                source: self.root.join(rel),
            });
        }
        println!(
            "cargo::rerun-if-changed={}",
            self.root.join("src").display()
        );
        out
    }
}

/// The runtime tree's packages, from their build scripts' reports
struct Runtime {
    abi: Package,
    host: Package,
    intern: Package,
    store: Package,
    tableau: Package,
    value: Package,
    modules: Package,
}

impl Runtime {
    /// The packages, `packaged` when this crate builds outside the repository
    fn from_dependencies(packaged: bool) -> Result<Self, String> {
        Ok(Self {
            abi: Package::from_links("abi", "warpspec_abi", packaged)?,
            host: Package::from_links("host", "warpspec_host", packaged)?,
            intern: Package::from_links("intern", "warpspec_intern", packaged)?,
            store: Package::from_links("store", "warpspec_store", packaged)?,
            tableau: Package::from_links("tableau", "warpspec_tableau", packaged)?,
            value: Package::from_links("value", "warpspec_value", packaged)?,
            modules: Package::from_links("gen/modules", "warpspec_modules", packaged)?,
        })
    }

    /// Every file of the tree but the kernels, with host's Cargo.lock naming the sibling
    /// packages by path, written under `out_dir` when it had to change
    fn entries(&self, out_dir: &Path) -> Vec<Entry> {
        let mut files = self.host.entries(&["build.rs"]);
        files.push(Entry {
            rel: "host/Cargo.lock".to_owned(),
            source: path_locked(
                &self.host.root.join("Cargo.lock"),
                &[
                    self.abi.name(),
                    self.intern.name(),
                    self.store.name(),
                    self.tableau.name(),
                    self.value.name(),
                ],
                out_dir,
            ),
        });
        files.extend(self.abi.entries(&["build.rs"]));
        // intern's manifest declares this bench target, so cargo wants the file to exist
        files.extend(self.intern.entries(&["build.rs", "benches/intern.rs"]));
        files.extend(self.store.entries(&["build.rs"]));
        // the cached runner has no workspace or semantic front end
        let manifest = out_dir.join("tableau.toml");
        write_if_changed(&manifest, format!(
            "[package]\nname = \"warpspec-tableau\"\nversion = \"{}\"\nedition = \"2024\"\n[features]\nfrontend = []\n",
            env!("CARGO_PKG_VERSION")
        )).expect("write the runtime tableau manifest");
        files.extend(
            Package {
                manifest,
                ..self.tableau.clone()
            }
            .entries(&[]),
        );
        // only the canonical core, which needs neither the workspace nor the object model's
        // dependencies
        let manifest = out_dir.join("value.toml");
        write_if_changed(&manifest, format!(
            "[package]\nname = \"warpspec-value\"\nversion = \"{}\"\nedition = \"2024\"\n[features]\nobject-model = []\n",
            env!("CARGO_PKG_VERSION")
        )).expect("write the runtime value manifest");
        files.extend(
            Package {
                manifest,
                ..self.value.clone()
            }
            .entries(&[]),
        );
        for rel in walk(&self.modules.root, "", false, "tla") {
            files.push(Entry {
                rel: format!("{}/{}", self.modules.tree_dir, slashed(&rel)),
                source: self.modules.root.join(rel),
            });
        }
        println!("cargo::rerun-if-changed={}", self.modules.root.display());
        files
    }
}

/// `lock`, or a copy of it under `out_dir` with no registry source or checksum on the packages
/// named `by_path`, which the runtime tree holds beside host and host's manifest names by path:
/// `cargo package` resolves them from the registry when it writes a packaged crate's lock, and
/// the runner build's `--locked` must find the lock agree with the manifest
fn path_locked(lock: &Path, by_path: &[String], out_dir: &Path) -> PathBuf {
    let text =
        std::fs::read_to_string(lock).unwrap_or_else(|e| panic!("read {}: {e}", lock.display()));
    let mut parsed: toml::Table =
        toml::from_str(&text).unwrap_or_else(|e| panic!("parse {}: {e}", lock.display()));
    let names: BTreeSet<&str> = by_path.iter().map(String::as_str).collect();
    let mut changed = false;
    let packages = parsed
        .get_mut("package")
        .and_then(toml::Value::as_array_mut)
        .unwrap_or_else(|| panic!("{} lists no packages", lock.display()));
    for package in packages.iter_mut().filter_map(toml::Value::as_table_mut) {
        let named = package
            .get("name")
            .and_then(toml::Value::as_str)
            .is_some_and(|n| names.contains(n));
        if named {
            changed |= package.remove("source").is_some();
            changed |= package.remove("checksum").is_some();
        }
        // a dependency named with its source, `name version (source)`, when two packages
        // share a name
        if let Some(deps) = package
            .get_mut("dependencies")
            .and_then(toml::Value::as_array_mut)
        {
            for dep in deps.iter_mut() {
                let Some(spec) = dep.as_str() else { continue };
                let mut words = spec.split(' ');
                let name = words.next().unwrap_or_default();
                if names.contains(name) && spec.contains(" (") {
                    let bare = spec.split(" (").next().unwrap_or(spec).to_owned();
                    *dep = toml::Value::String(bare);
                    changed = true;
                }
            }
        }
    }
    if !changed {
        return lock.to_path_buf();
    }
    println!("cargo::rerun-if-changed={}", lock.display());
    let dir = out_dir.join("runtime/host");
    std::fs::create_dir_all(&dir).expect("create the runtime lock's directory");
    let out = dir.join("Cargo.lock");
    let body = toml::to_string(&parsed).expect("serialize Cargo.lock");
    write_if_changed(
        &out,
        format!(
            "# This file is automatically @generated by Cargo.\n# It is not intended for manual editing.\n{body}"
        ),
    )
    .expect("write the runtime's Cargo.lock");
    out
}

/// The cuda-oxide kernel crate, which only the repository has
fn kernel_entries(root: &Path) -> Vec<Entry> {
    let crates_root = root.join("crates");
    let mut rels: Vec<PathBuf> = [
        "kernels/Cargo.toml",
        "kernels/Cargo.lock",
        "kernels/rust-toolchain.toml",
    ]
    .into_iter()
    .map(PathBuf::from)
    .collect();
    rels.extend(walk(&crates_root, "kernels/src", true, "rs"));
    println!(
        "cargo::rerun-if-changed={}",
        crates_root.join("kernels/src").display()
    );
    rels.into_iter()
        .map(|rel| Entry {
            rel: slashed(&rel),
            source: crates_root.join(rel),
        })
        .collect()
}

fn write_if_changed(path: impl AsRef<Path>, contents: String) -> std::io::Result<()> {
    let path = path.as_ref();
    if std::fs::read(path).is_ok_and(|old| old == contents.as_bytes()) {
        return Ok(());
    }
    std::fs::write(path, contents)
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let manifest = PathBuf::from(
        std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR"),
    );
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    let layout = Layout::detect(manifest);
    let runtime = Runtime::from_dependencies(matches!(layout, Layout::Packaged { .. }));
    match runtime {
        Ok(runtime) => {
            let mut files = runtime.entries(&out_dir);
            let kernels = match &layout {
                Layout::Repository { root } => {
                    files.extend(kernel_entries(root));
                    true
                }
                Layout::Packaged { .. } => false,
            };
            runtime_files(files, kernels, &out_dir);
        }
        Err(why) => {
            println!(
                "cargo::warning=no runtime sources are embedded, so this warpspec cannot check specs: {why}"
            );
            write_if_changed(
                out_dir.join("runtime_files.rs"),
                format!(
                    "/// No files: this build found no runtime sources to embed\npub const FILES: &[(&str, &str)] = &[];\n/// No bundled modules either\npub const BUNDLED_FILES: &[(&str, &str)] = &[];\n/// Names the empty runtime by the crate's version\npub const HASH: &str = \"packaged-{}\";\n/// Whether the runtime sources were embedded\npub const EMBEDDED: bool = false;\n/// Whether the cuda-oxide kernel crate was embedded\npub const CUDA_OXIDE_KERNELS: bool = false;\n",
                    std::env::var("CARGO_PKG_VERSION").unwrap_or_default()
                ),
            )
            .expect("write runtime_files.rs");
        }
    }
    match layout {
        Layout::Repository { root } => code_build(&root, &code_build_files(&root), &out_dir),
        Layout::Packaged { manifest } => {
            // a registry's crates never change under one version, which Cargo.lock pins, so
            // the lock file and this crate's own glue name the compiled code
            let mut files = vec![
                PathBuf::from("Cargo.lock"),
                PathBuf::from("src/zero_rustc.rs"),
            ];
            files.extend(walk(&manifest, "src/zero_rustc", true, "rs"));
            files.retain(|f| manifest.join(f).is_file());
            code_build(&manifest, &files, &out_dir);
        }
    }
}

/// `rel` with forward slashes, as the runtime tree names its files on every host
fn slashed(rel: &Path) -> String {
    rel.to_str().expect("utf-8 path").replace('\\', "/")
}

/// Writes `runtime_files.rs`: every runtime source in `files` and their hash, and whether
/// they hold the cuda-oxide `kernels`
fn runtime_files(mut files: Vec<Entry>, kernels: bool, out_dir: &Path) {
    files.sort_by(|a, b| a.rel.cmp(&b.rel));
    files.dedup_by(|a, b| a.rel == b.rel);

    let mut out = String::from(
        "/// The runtime tree's files, as `(relative path, contents)`\npub const FILES: &[(&str, &str)] = &[\n",
    );
    // the runtime's hash, over each path and its contents length-prefixed as
    // `cache::hash_parts` hashes, so a check need not hash half a megabyte of sources to name it
    let mut hash = Sha256::new();
    for Entry { rel, source } in &files {
        assert!(
            source.is_file(),
            "missing runtime source {}",
            source.display()
        );
        if !source.starts_with(out_dir) {
            println!("cargo::rerun-if-changed={}", source.display());
        }
        let contents = std::fs::read(source).expect("read a runtime source");
        for part in [rel.as_bytes(), contents.as_slice()] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
        writeln!(
            out,
            "    ({rel:?}, include_str!({:?})),",
            source.to_str().expect("utf-8 path")
        )
        .expect("write to a String");
    }
    out.push_str("];\n");
    // the bundled modules are one run of the sorted list, so a warm check can verify its
    // bundled tree without touching every embedded path, each beside its contents in rodata
    let bundled: Vec<usize> = files
        .iter()
        .enumerate()
        .filter(|(_, e)| e.rel.starts_with("gen/modules/"))
        .map(|(i, _)| i)
        .collect();
    let (first, end) = match (bundled.first(), bundled.last()) {
        (Some(&first), Some(&last)) => (first, last + 1),
        _ => (0, 0),
    };
    assert_eq!(
        end - first,
        bundled.len(),
        "bundled modules are not contiguous"
    );
    writeln!(
        out,
        "/// The bundled modules, the `gen/modules/` run of `FILES`\npub const BUNDLED_FILES: &[(&str, &str)] = FILES.split_at({end}).0.split_at({first}).1;"
    )
    .expect("write to a String");
    let digest: String = hash.finalize().iter().map(|b| format!("{b:02x}")).collect();
    writeln!(
        out,
        "/// The first 16 hex digits of the SHA-256 over every file's path and contents\npub const HASH: &str = {:?};",
        &digest[..16]
    )
    .expect("write to a String");
    out.push_str(
        "/// Whether the runtime sources were embedded\npub const EMBEDDED: bool = true;\n",
    );
    writeln!(
        out,
        "/// Whether the cuda-oxide kernel crate was embedded, which only a build in the repository has\npub const CUDA_OXIDE_KERNELS: bool = {kernels};"
    )
    .expect("write to a String");

    write_if_changed(out_dir.join("runtime_files.rs"), out).expect("write runtime_files.rs");
}

/// The repository's source directories whose code names a build's compiled code: the
/// Cranelift backend and the IR it compiles, the arena whose seeded handles that code names as
/// constants, the value core that orders and builds the arena's values, and the zero-rustc JIT
const CODE_BUILD_DIRS: [&str; 6] = [
    "crates/abi/src",
    "crates/cranelift/src",
    "crates/lir/src",
    "crates/intern/src",
    "crates/value/src",
    "src/zero_rustc",
];

/// The repository files, relative to its root, whose contents name a build's compiled code
fn code_build_files(root: &Path) -> Vec<PathBuf> {
    let mut files = vec![
        PathBuf::from("Cargo.lock"),
        PathBuf::from("crates/abi/Cargo.toml"),
        PathBuf::from("crates/cranelift/Cargo.toml"),
        PathBuf::from("crates/lir/Cargo.toml"),
        PathBuf::from("crates/intern/Cargo.toml"),
        PathBuf::from("crates/value/Cargo.toml"),
        PathBuf::from("src/zero_rustc.rs"),
        PathBuf::from("crates/host/src/model_abi.rs"),
        PathBuf::from("crates/host/src/rt.rs"),
    ];
    for dir in CODE_BUILD_DIRS {
        files.extend(walk(root, dir, true, "rs"));
    }
    files
}

/// Names the build of everything that decides what a cached `.wscode` file's code means:
/// the Cranelift backend and the IR it compiles, the arena whose seeded handles the code names
/// as constants, the zero-rustc JIT's glue and the model ABI it fills, every dependency's version, and the compiler, target and profile, so a file
/// another build wrote is never loaded. Hashed here so a check never hashes `warpspec` itself
fn code_build(root: &Path, files: &[PathBuf], out_dir: &Path) {
    let mut files = files.to_vec();
    files.sort();
    files.dedup();
    let mut hash = Sha256::new();
    for rel in &files {
        let abs = root.join(rel);
        println!("cargo::rerun-if-changed={}", abs.display());
        let contents =
            std::fs::read(&abs).unwrap_or_else(|e| panic!("read {}: {e}", abs.display()));
        let rel = slashed(rel);
        for part in [rel.as_bytes(), contents.as_slice()] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
    }
    for dir in CODE_BUILD_DIRS {
        let dir = root.join(dir);
        if dir.is_dir() {
            println!("cargo::rerun-if-changed={}", dir.display());
        }
    }
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let version = std::process::Command::new(rustc)
        .arg("-vV")
        .output()
        .map(|o| o.stdout)
        .unwrap_or_default();
    for part in [
        version.as_slice(),
        std::env::var("TARGET").unwrap_or_default().as_bytes(),
        std::env::var("PROFILE").unwrap_or_default().as_bytes(),
        std::env::var("CARGO_PKG_VERSION")
            .unwrap_or_default()
            .as_bytes(),
    ] {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    let digest: String = hash.finalize().iter().map(|b| format!("{b:02x}")).collect();
    write_if_changed(
        out_dir.join("code_build.rs"),
        format!(
            "/// The first 16 hex digits of the SHA-256 naming this build's compiled code\npub const CODE_BUILD: &str = {:?};\n",
            &digest[..16]
        ),
    )
    .expect("write code_build.rs");
}

/// Paths relative to `root` of the files with extension `ext` under `root/dir`
fn walk(root: &Path, dir: &str, recurse: bool, ext: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut stack = vec![root.join(dir)];
    while let Some(d) = stack.pop() {
        for entry in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("read {}: {e}", d.display())) {
            let path = entry.expect("directory entry").path();
            if path.is_dir() {
                if recurse {
                    stack.push(path);
                }
            } else if path.extension().is_some_and(|e| e == ext) {
                found.push(path.strip_prefix(root).expect("under root").to_path_buf());
            }
        }
    }
    found
}
