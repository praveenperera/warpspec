//! The NVRTC installs of a cache, one directory per version and platform under `nvrtc/`
//!
//! An install is unpacked in a staging directory and renamed into place whole, so no other
//! check loads part of one. Its marker lists every file it holds, which is how a later install
//! tells a copy it may replace from a directory the user keeps files in

use super::{entry::EntryTree, lease::SharedLayout};
use crate::download::{Digest, TempDir};
use std::{
    collections::BTreeMap,
    fs, io,
    path::{Path, PathBuf},
};
use warpspec_cachefile::{CacheDir, ExclusiveLock};

/// The file whose lock an install holds
const LOCK: &str = "install.lock";

/// The name of the one staging directory, which the lock's holder alone writes
pub(super) const STAGING: &str = ".install";

/// The NVRTC installs of the cache at one root
pub(crate) struct Installs {
    root: PathBuf,
}

impl Installs {
    pub(crate) fn under(root: PathBuf) -> Self {
        Self { root }
    }

    fn dir(&self) -> CacheDir {
        CacheDir::under(&self.root, EntryTree::Nvrtc.place())
    }

    /// Where the install `name` belongs
    pub(crate) fn path(&self, name: &str) -> PathBuf {
        self.dir().path().join(name)
    }

    /// The library directories of the installs for `platform`, those of `preferred` first and
    /// then the newest version's
    pub(crate) fn library_dirs(&self, platform: &str, preferred: Option<&str>) -> Vec<PathBuf> {
        let suffix = format!("-{platform}");
        let mut found: Vec<(bool, Vec<u32>, PathBuf)> = fs::read_dir(self.dir().path())
            .into_iter()
            .flatten()
            .filter_map(|entry| {
                let name = entry.ok()?.file_name().into_string().ok()?;
                let path = self.path(&name);
                if !EntryTree::Nvrtc.is_marked(&name, &CacheDir::root(&path)) {
                    return None;
                }
                let version = name.strip_suffix(&suffix)?.split('.');
                let version = version.map(|n| n.parse().ok()).collect::<Option<_>>()?;
                Some((Some(name.as_str()) == preferred, version, path))
            })
            .collect();
        found.sort_by(|a, b| b.cmp(a));
        found
            .into_iter()
            .flat_map(|(_, _, install)| {
                if cfg!(windows) {
                    // CUDA 13 keeps its DLLs in bin\x64, CUDA 12 in bin
                    vec![install.join("bin").join("x64"), install.join("bin")]
                } else {
                    vec![install.join("lib")]
                }
            })
            .collect()
    }

    /// Waits for any other install into this cache, and keeps the next one and every trim
    /// waiting
    pub(crate) fn permit(&self) -> Result<InstallPermit<'_>, String> {
        let dir = self.dir();
        let held = |e: &dyn std::fmt::Display| format!("lock {}: {e}", dir.path().display());
        let layout = SharedLayout::hold(&self.root).map_err(|e| held(&e))?;
        let lock = dir.lock_exclusive(LOCK).map_err(|e| held(&e))?;
        Ok(InstallPermit {
            installs: self,
            _lock: lock,
            _layout: layout,
        })
    }
}

/// The right to install NVRTC into one cache
pub(crate) struct InstallPermit<'a> {
    installs: &'a Installs,
    _lock: ExclusiveLock,
    _layout: SharedLayout,
}

impl InstallPermit<'_> {
    /// An empty directory to unpack an install in, which goes with everything in it unless it
    /// is published. What a killed install left there is removed first
    pub(crate) fn stage(&self) -> Result<StagedInstall<'_>, String> {
        let path = self.installs.path(STAGING);
        let failed = |what: &str, e: io::Error| format!("{what} {}: {e}", path.display());
        match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(failed("read", e)),
            Ok(_) if EntryTree::Nvrtc.is_marked(STAGING, &CacheDir::root(&path)) => {
                fs::remove_dir_all(&path).map_err(|e| failed("remove", e))?;
            }
            // a process killed before it wrote the marker leaves an empty directory
            Ok(_) => fs::remove_dir(&path).map_err(|e| failed("remove", e))?,
        }
        fs::create_dir(&path).map_err(|e| failed("create", e))?;
        let staging = TempDir(path.clone());
        let marker = EntryTree::Nvrtc.entry(&self.installs.root, STAGING).marker;
        fs::write(path.join(marker.file), marker.text).map_err(|e| failed("mark", e))?;
        Ok(StagedInstall {
            installs: self.installs,
            staging,
        })
    }
}

/// An install being unpacked, which no check can load yet
#[must_use = "a staged install is removed when dropped unpublished"]
pub(crate) struct StagedInstall<'a> {
    installs: &'a Installs,
    staging: TempDir,
}

impl StagedInstall<'_> {
    pub(crate) fn path(&self) -> &Path {
        self.staging.path()
    }

    /// Makes `tree`, a directory in this one, the install `name`. It replaces a copy only when
    /// that copy's marker lists every file in it
    pub(crate) fn publish(self, tree: &Path, name: &str) -> Result<PathBuf, String> {
        let entry = EntryTree::Nvrtc.entry(&self.installs.root, name);
        let dest = entry.dir.path();
        let text = Files::of(tree)?.render(&entry.marker.text);
        let marker = tree.join(entry.marker.file);
        fs::write(&marker, text).map_err(|e| format!("write {}: {e}", marker.display()))?;

        let aside = self.staging.path().join("replaced");
        let replaces = match fs::symlink_metadata(&dest) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => false,
            Err(e) => return Err(format!("read {}: {e}", dest.display())),
            Ok(_) if is_replaceable(&dest, name) => true,
            Ok(_) => {
                return Err(format!(
                    "refusing to replace {}: it holds no warpspec NVRTC manifest ({}) listing \
                     what is there; move it elsewhere to install again",
                    dest.display(),
                    entry.marker.file
                ));
            }
        };
        if replaces {
            fs::rename(&dest, &aside).map_err(|e| format!("move {} aside: {e}", dest.display()))?;
        }
        fs::rename(tree, &dest).map_err(|e| {
            let why = format!("move {} to {}: {e}", tree.display(), dest.display());
            match replaces.then(|| fs::rename(&aside, &dest)) {
                Some(Err(e)) => format!("{why}; the copy it was to replace is lost: {e}"),
                Some(Ok(())) | None => why,
            }
        })?;
        Ok(dest)
    }
}

/// Whether the directory at `path` is the install `name` and holds nothing else
fn is_replaceable(path: &Path, name: &str) -> bool {
    let dir = CacheDir::root(path);
    if !EntryTree::Nvrtc.is_marked(name, &dir) {
        return false;
    }
    let marker = EntryTree::Nvrtc.entry(Path::new(""), name).marker;
    let (Ok(text), Ok(paths)) = (fs::read_to_string(path.join(marker.file)), paths_in(path)) else {
        return false;
    };
    let listed = Files::listed(&text);
    paths
        .iter()
        .all(|path| path == marker.file || listed.contains(&path.as_str()))
}

/// What an install holds, by path with `/` between names
struct Files(BTreeMap<String, File>);

enum File {
    Regular { sha256: Digest, len: u64 },
    Link { target: String },
}

impl Files {
    fn of(tree: &Path) -> Result<Self, String> {
        let file = |rel: &String| -> Result<File, String> {
            let path = tree.join(rel);
            let failed = |e: io::Error| format!("read {}: {e}", path.display());
            let meta = fs::symlink_metadata(&path).map_err(failed)?;
            if meta.is_symlink() {
                let target = fs::read_link(&path).map_err(failed)?;
                let target = target.to_string_lossy().into_owned();
                return Ok(File::Link { target });
            }
            Ok(File::Regular {
                sha256: Digest::of_file(&path)?,
                len: meta.len(),
            })
        };
        paths_in(tree)
            .map_err(|e| format!("read {}: {e}", tree.display()))?
            .into_iter()
            .map(|rel| Ok((rel.clone(), file(&rel)?)))
            .collect::<Result<_, String>>()
            .map(Self)
    }

    /// The marker text: `head`, then a line per file that ends in its path
    fn render(&self, head: &str) -> String {
        let mut text = head.to_owned();
        for (rel, file) in &self.0 {
            text.push_str(&match file {
                File::Regular { sha256, len } => format!("{sha256} {len} {rel}\n"),
                File::Link { target } => format!("link {target} {rel}\n"),
            });
        }
        text
    }

    /// The paths a marker of [`Self::render`] lists
    fn listed(text: &str) -> Vec<&str> {
        text.lines()
            .skip(2)
            .filter_map(|line| line.splitn(3, ' ').nth(2))
            .collect()
    }
}

/// The path of everything under `dir` that is no directory, with `/` between names
fn paths_in(dir: &Path) -> io::Result<Vec<String>> {
    fn walk(dir: &Path, prefix: &str, out: &mut Vec<String>) -> io::Result<()> {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let name = entry.file_name();
            let rel = format!("{prefix}{}", name.to_string_lossy());
            if entry.file_type()?.is_dir() {
                walk(&entry.path(), &format!("{rel}/"), out)?;
            } else {
                out.push(rel);
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(dir, "", &mut out)?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn install(installs: &Installs, name: &str, files: &[(&str, &str)]) -> Result<PathBuf, String> {
        let permit = installs.permit()?;
        let staged = permit.stage()?;
        let tree = staged.path().join("tree");
        for (rel, contents) in files {
            let path = tree.join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, contents).unwrap();
        }
        staged.publish(&tree, name)
    }

    #[test]
    fn managed_installs_come_preferred_first_then_newest() {
        let cache = tempfile::tempdir().unwrap();
        let installs = Installs::under(cache.path().to_owned());
        let lib = [("lib/libnvrtc.so", "x")];
        for name in [
            "12.9.86-linux-x86_64",
            "13.5.37-linux-x86_64",
            "13.10.1-linux-x86_64",
            "13.5.37-windows-x86_64",
            "13.6.1-linux-sbsa",
        ] {
            install(&installs, name, &lib).unwrap();
        }
        // names an install has, without the marker of one
        for foreign in ["13.11.0-linux-x86_64", "junk-linux-x86_64"] {
            fs::create_dir(installs.path(foreign)).unwrap();
        }
        let dirs = |preferred| installs.library_dirs("linux-x86_64", preferred);
        let first = |versions: [&str; 3]| -> Vec<PathBuf> {
            let named = |v| installs.path(&format!("{v}-linux-x86_64"));
            versions.map(named).to_vec()
        };
        let of = |dirs: Vec<PathBuf>| {
            let mut out: Vec<PathBuf> = Vec::new();
            for dir in dirs {
                let install = dir
                    .ancestors()
                    .find(|a| a.parent() == Some(&installs.path("")));
                let install = install.unwrap().to_owned();
                if out.last() != Some(&install) {
                    out.push(install);
                }
            }
            out
        };
        assert_eq!(
            of(dirs(Some("12.9.86-linux-x86_64"))),
            first(["12.9.86", "13.10.1", "13.5.37"])
        );
        assert_eq!(of(dirs(None)), first(["13.10.1", "13.5.37", "12.9.86"]));
        let empty = Installs::under(cache.path().join("empty"));
        assert!(empty.library_dirs("linux-x86_64", None).is_empty());
    }

    /// Only a directory whose marker lists everything in it is replaced
    #[test]
    fn an_install_never_replaces_files_it_did_not_write() {
        let cache = tempfile::tempdir().unwrap();
        let installs = Installs::under(cache.path().to_owned());
        let name = "77.3.1-linux-x86_64";
        let files = [("LICENSE", "NVIDIA"), ("lib/libnvrtc.so", "one")];
        let dir = install(&installs, name, &files).unwrap();
        assert_eq!(dir, installs.path(name));
        let marker = dir.join(".warpspec-nvrtc");
        let text = fs::read_to_string(&marker).unwrap();
        assert_eq!(
            text,
            "warpspec-tree-v1\nnvrtc 77.3.1-linux-x86_64\n\
             0890f456684a70f1a9f1dbcee40c1fe847b76f338581a9a1d9202c76b1c175f4 6 LICENSE\n\
             7692c3ad3540bb803c020b3aee66cd8887123234ea0c6e7143c0add73ff431ed 3 lib/libnvrtc.so\n"
        );

        let newer = [("LICENSE", "NVIDIA"), ("lib/libnvrtc.so", "two")];
        install(&installs, name, &newer).unwrap();
        let library = dir.join("lib/libnvrtc.so");
        assert_eq!(fs::read_to_string(&library).unwrap(), "two");

        for (extra, contents) in [("notes.txt", "mine"), ("lib/libnvrtc.so.76", "old")] {
            fs::write(dir.join(extra), contents).unwrap();
            let err = install(&installs, name, &files).unwrap_err();
            assert!(err.contains("holds no warpspec NVRTC manifest"), "{err}");
            assert_eq!(fs::read_to_string(dir.join(extra)).unwrap(), contents);
            fs::remove_file(dir.join(extra)).unwrap();
        }
        fs::remove_file(&marker).unwrap();
        let err = install(&installs, name, &files).unwrap_err();
        assert!(err.contains("holds no warpspec NVRTC manifest"), "{err}");
        assert_eq!(fs::read_to_string(&library).unwrap(), "two");
        assert!(!installs.path(STAGING).exists());
    }

    /// What a killed install left is cleared by the next one and by `cache clean`
    #[test]
    fn an_abandoned_install_is_cleared() {
        let cache = tempfile::tempdir().unwrap();
        let installs = Installs::under(cache.path().to_owned());
        let permit = installs.permit().unwrap();
        let staged = permit.stage().unwrap();
        fs::write(staged.path().join("nvrtc.tar.xz"), "half").unwrap();
        std::mem::forget(staged);
        let left: Vec<_> = crate::cache::eviction::scan(cache.path())
            .unwrap()
            .into_iter()
            .map(|e| (e.path, e.area))
            .collect();
        assert_eq!(
            left,
            [(installs.path(STAGING), crate::cache::eviction::Area::Nvrtc)]
        );
        let staged = permit.stage().unwrap();
        assert!(!staged.path().join("nvrtc.tar.xz").exists());
        drop(staged);
        assert!(!installs.path(STAGING).exists());
    }
}
