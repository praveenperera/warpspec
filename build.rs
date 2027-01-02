//! Names this build by everything that decides what its cached code means, so a check never runs
//! a file another build wrote. In the repository that is the sources themselves. A packaged
//! crate, as `cargo install warpspec` builds it, has its dependencies pinned by Cargo.lock

use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

/// Where this crate is being built from
enum Layout {
    /// The warpspec repository, whose root holds the crates and the code build's sources
    Repository { root: PathBuf },
    /// A packaged crate on its own; its dependencies come pinned by Cargo.lock
    Packaged { manifest: PathBuf },
}

impl Layout {
    fn detect(manifest: PathBuf) -> Self {
        let is_root = |dir: &Path| {
            dir.join("crates/host/Cargo.toml").is_file()
                && dir.join("crates/gen/Cargo.toml").is_file()
        };
        // crates/reference compiles the same sources with this script
        let reference = manifest.ends_with("crates/reference");
        match manifest.ancestors().nth(2).filter(|_| reference) {
            Some(root) if is_root(root) => Self::Repository {
                root: root.to_path_buf(),
            },
            _ if is_root(&manifest) => Self::Repository { root: manifest },
            _ => Self::Packaged { manifest },
        }
    }
}

fn write_if_changed(path: impl AsRef<Path>, contents: String) -> std::io::Result<()> {
    let path = path.as_ref();
    if std::fs::read(path).is_ok_and(|old| old == contents.as_bytes()) {
        return Ok(());
    }
    std::fs::write(path, contents)
}

pub fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let manifest = PathBuf::from(
        std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR"),
    );
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    let layout = Layout::detect(manifest);
    match layout {
        Layout::Repository { root } => code_build(&root, &code_build_files(&root), &out_dir),
        Layout::Packaged { manifest } => {
            // a registry's crates never change under one version, which Cargo.lock pins, so
            // the lock file and this crate's own glue name the compiled code
            let mut files = vec![PathBuf::from("Cargo.lock"), PathBuf::from("Cargo.toml")];
            files.extend(walk(&manifest, "src", true, "rs"));
            files.retain(|f| manifest.join(f).is_file());
            code_build(&manifest, &files, &out_dir);
        }
    }
}

/// `rel` with forward slashes, so a source has one name on every host
fn slashed(rel: &Path) -> String {
    rel.to_str().expect("utf-8 path").replace('\\', "/")
}

/// The repository's source directories whose code names a build's compiled code: the front
/// end, the interpreter startup handoff, the Cranelift backend and the IR it compiles, the
/// arena whose seeded handles that code names as constants, the value core that orders and
/// builds the arena's values, and the drivers that search with it
const CODE_BUILD_DIRS: [&str; 15] = [
    "crates/abi/src",
    "crates/cranelift/src",
    "crates/lir/src",
    "crates/intern/src",
    "crates/value/src",
    "crates/tlc-value/src",
    "crates/syntax/src",
    "crates/sema/src",
    "crates/interp/src",
    "crates/trace/src",
    "crates/gen/src",
    "crates/host/src",
    "crates/store/src",
    "crates/tableau/src",
    "src",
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
        PathBuf::from("crates/tlc-value/Cargo.toml"),
        PathBuf::from("crates/syntax/Cargo.toml"),
        PathBuf::from("crates/sema/Cargo.toml"),
        PathBuf::from("crates/interp/Cargo.toml"),
        PathBuf::from("crates/trace/Cargo.toml"),
        PathBuf::from("Cargo.toml"),
        PathBuf::from("crates/gen/Cargo.toml"),
        PathBuf::from("crates/lir/build.rs"),
        PathBuf::from("crates/host/Cargo.toml"),
        PathBuf::from("crates/store/Cargo.toml"),
        PathBuf::from("crates/tableau/Cargo.toml"),
    ];
    // a spec's own sources are in each key, but not the text of a module built in
    files.extend(walk(root, "crates/modules", true, "tla"));
    for dir in CODE_BUILD_DIRS {
        files.extend(walk(root, dir, true, "rs"));
    }
    files
}

/// Names the build of everything that decides what a cached `.wscode` file's code means:
/// the Cranelift backend and the IR it compiles, the arena whose seeded handles the code names
/// as constants, the JIT's glue, the host drivers and the model ABI between them, every
/// dependency's version, and the compiler, target and profile, so a file another build wrote is
/// never loaded. Hashed here so a check never hashes `warpspec` itself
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
    write_if_changed(out_dir.join("code_build.rs"), format!(
        "/// SHA-256 identity of the compiler and its cache contract\npub const CODE_BUILD: &str = {digest:?};\n"
    )).expect("write code_build.rs");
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
