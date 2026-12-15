//! File observations shared by the interpreter and generator replay

use crate::{Fault, R};
use std::path::Path;

/// What an operator could read at a resolved path
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FileWas {
    /// No file or directory exists
    Missing,
    /// The path names a directory
    Dir,
    /// The file is readable
    Bytes(Vec<u8>),
    /// The file exists but reading it failed
    Unreadable(String),
}

/// How a pending write changes the file tree
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Update {
    /// Append to the file or create it in an existing directory
    Append,
    /// Replace the file in an existing directory
    Replace,
    /// Create missing parent directories and replace the file
    ReplaceWithParents,
}

/// A view of an ordered write that has not reached disk
#[derive(Clone, Copy)]
pub struct Write<'a> {
    /// Resolved destination
    pub path: &'a Path,
    /// Encoded payload
    pub data: &'a [u8],
    /// File and directory changes
    pub update: Update,
}

/// Disk identity at the time of a lookup, retained across generator replay
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Identity {
    /// Device and inode of a file or directory
    Existing(u64, u64),
    /// Uncreated suffix relative to the closest existing directory
    Missing {
        /// Parent device and inode
        parent: (u64, u64),
        /// Components that do not exist yet
        suffix: std::path::PathBuf,
        /// Whether the volume distinguishes ASCII case
        case_sensitive: Option<bool>,
    },
    /// No reliable file identity is available
    Unknown,
}

impl Identity {
    /// Resolve an absolute path without creating a file or directory
    pub fn lookup(path: &Path) -> Self {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            for base in path.ancestors() {
                match base.metadata() {
                    Ok(m) if base == path => return Self::Existing(m.dev(), m.ino()),
                    Ok(m) => {
                        return Self::Missing {
                            parent: (m.dev(), m.ino()),
                            suffix: path.strip_prefix(base).unwrap().to_owned(),
                            case_sensitive: case_sensitive(base),
                        };
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    Err(_) => break,
                }
            }
        }
        #[cfg(not(unix))]
        let _ = path;
        Self::Unknown
    }

    fn aliases(&self, other: &Self) -> R<bool> {
        let ambiguous =
            || Fault::unsupported("cannot determine whether a pending write aliases a file read");
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Err(ambiguous()),
            (Self::Existing(..), Self::Existing(..)) => Ok(self == other),
            (Self::Existing(..), Self::Missing { .. })
            | (Self::Missing { .. }, Self::Existing(..)) => Ok(false),
            (
                Self::Missing {
                    parent,
                    suffix,
                    case_sensitive,
                },
                Self::Missing {
                    parent: other_parent,
                    suffix: other_suffix,
                    ..
                },
            ) => {
                if parent != other_parent || suffix == other_suffix {
                    return Ok(parent == other_parent);
                }
                let left = suffix.as_os_str();
                let right = other_suffix.as_os_str();
                // Unicode normalization can also alias names on Apple volumes
                if cfg!(target_os = "macos") && (!left.is_ascii() || !right.is_ascii()) {
                    return Err(ambiguous());
                }
                if !left.eq_ignore_ascii_case(right) {
                    return Ok(false);
                }
                case_sensitive.map(|s| !s).ok_or_else(ambiguous)
            }
        }
    }
}

#[cfg(target_os = "macos")]
fn case_sensitive(dir: &Path) -> Option<bool> {
    use std::os::unix::ffi::OsStrExt;
    let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).ok()?;
    // SAFETY: the terminated path remains live throughout the call
    match unsafe { libc::pathconf(path.as_ptr(), libc::_PC_CASE_SENSITIVE) } {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    }
}

#[cfg(all(unix, not(target_os = "macos")))]
fn case_sensitive(_: &Path) -> Option<bool> {
    Some(true)
}

fn same_path(a: &Path, b: &Path, lookup: &mut impl FnMut(&Path) -> Identity) -> R<bool> {
    if a == b {
        return Ok(true);
    }
    lookup(a).aliases(&lookup(b))
}

impl Write<'_> {
    /// Whether this operation creates the given parent if it is missing
    pub fn creates_directory(
        &self,
        dir: &Path,
        lookup: &mut impl FnMut(&Path) -> Identity,
    ) -> R<bool> {
        if self.update != Update::ReplaceWithParents {
            return Ok(false);
        }
        let depth = dir.components().count();
        let Some(distance) = self.path.components().count().checked_sub(depth) else {
            return Ok(false);
        };
        if distance == 0 {
            return Ok(false);
        }
        same_path(dir, self.path.ancestors().nth(distance).unwrap(), lookup)
    }
}

impl FileWas {
    /// Apply pending writes in order without changing the read access of an existing file
    pub fn overlay<'a>(
        mut self,
        path: &Path,
        writes: impl Iterator<Item = Write<'a>>,
        mut lookup: impl FnMut(&Path) -> Identity,
    ) -> R<Self> {
        for write in writes {
            if self == Self::Missing && write.creates_directory(path, &mut lookup)? {
                return Ok(Self::Dir);
            }
            if !same_path(path, write.path, &mut lookup)? {
                continue;
            }
            match &mut self {
                // opening an existing file for truncation preserves its permissions
                Self::Dir | Self::Unreadable(_) => return Ok(self),
                Self::Missing => self = Self::Bytes(write.data.to_vec()),
                Self::Bytes(bytes) => {
                    if write.update != Update::Append {
                        bytes.clear();
                    }
                    bytes.extend_from_slice(write.data);
                }
            }
        }
        Ok(self)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn hard_links_share_replacements_and_appends_in_order() {
        let dir = tempfile::tempdir().unwrap();
        let a = dir.path().join("state");
        let b = dir.path().join("link");
        fs::write(&a, b"old").unwrap();
        fs::hard_link(&a, &b).unwrap();
        let writes = [
            Write {
                path: &a,
                data: b"first",
                update: Update::Replace,
            },
            Write {
                path: &b,
                data: b"second",
                update: Update::Replace,
            },
            Write {
                path: &a,
                data: b"!",
                update: Update::Append,
            },
        ];
        for path in [&a, &b] {
            let base = FileWas::Bytes(fs::read(path).unwrap());
            let pending = writes.into_iter();
            assert_eq!(
                base.overlay(path, pending, Identity::lookup).unwrap(),
                FileWas::Bytes(b"second!".to_vec())
            );
            assert_eq!(fs::read(path).unwrap(), b"old");
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn pending_names_follow_the_volumes_case_rules() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::write(root.join("Probe"), b"").unwrap();
        let folds = root.join("probe").exists();
        let target = root.join("Sub/Out.json");
        let view = |path: &Path| {
            let w = Write {
                path: &target,
                data: b"[1]",
                update: Update::ReplaceWithParents,
            };
            FileWas::Missing
                .overlay(path, [w].into_iter(), Identity::lookup)
                .unwrap()
        };
        assert_eq!(
            view(&root.join("sub")),
            if folds {
                FileWas::Dir
            } else {
                FileWas::Missing
            }
        );
        assert_eq!(
            view(&root.join("sub/out.json")),
            if folds {
                FileWas::Bytes(b"[1]".to_vec())
            } else {
                FileWas::Missing
            }
        );
        assert_eq!(view(&root.join("Sub/other.json")), FileWas::Missing);
    }
}
