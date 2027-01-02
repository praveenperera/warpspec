//! Names the checkout's sources a runner is built from. The build script compiles the digest in
//! and a build checks that the checkout still has it, so a runner is never filed under sources
//! it was not built from

use sha2::{Digest, Sha256};
use std::{
    io,
    path::{Path, PathBuf},
};

/// The crates of a runner, each of which the host driver's manifest names by path
const CRATES: [&str; 7] = [
    "crates/abi",
    "crates/host",
    "crates/intern",
    "crates/store",
    "crates/tableau",
    "crates/trace",
    "crates/value",
];

/// Every file of the checkout at `root` a runner is built from, relative to it: the crates'
/// sources, build scripts and manifests, the host's lock, and the workspace manifest the crates
/// take their versions and lints from
pub fn files(root: &Path) -> io::Result<Vec<PathBuf>> {
    let mut found = vec!["Cargo.toml".into(), "crates/host/Cargo.lock".into()];
    for name in CRATES {
        for file in ["Cargo.toml", "build.rs"] {
            let file = Path::new(name).join(file);
            if root.join(&file).is_file() {
                found.push(file);
            }
        }
        let mut dirs = vec![Path::new(name).join("src")];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(root.join(&dir))? {
                let entry = entry?;
                let path = dir.join(entry.file_name());
                if entry.file_type()?.is_dir() {
                    dirs.push(path);
                } else {
                    found.push(path);
                }
            }
        }
    }
    found.sort();
    Ok(found)
}

/// The digest of every file [`files`] lists, by path and contents
pub fn digest(root: &Path) -> io::Result<String> {
    let mut hash = Sha256::new();
    for file in files(root)? {
        let contents = std::fs::read(root.join(&file))?;
        for part in [file.as_os_str().as_encoded_bytes(), &contents] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
    }
    Ok(format!("{:x}", hash.finalize()))
}
