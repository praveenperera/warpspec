//! File observations shared by the interpreter and generator replay

use crate::Gate;
use std::borrow::Cow;
use std::collections::HashMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
use warpspec_value::{Fault, R};

#[cfg(windows)]
mod windows;
#[cfg(windows)]
use windows::{can_create, case_sensitive, file_id};

#[cfg(unix)]
fn file_id(_: &Path, metadata: &std::fs::Metadata) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    Some((metadata.dev(), metadata.ino()))
}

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
    /// Volume and file identifier of an existing file or directory
    Existing(u64, u64),
    /// Uncreated suffix relative to the closest existing directory
    Missing {
        /// Parent volume and directory identifier
        parent: (u64, u64),
        /// Components that do not exist yet
        suffix: PathBuf,
        /// Whether the volume distinguishes ASCII case
        case_sensitive: Option<bool>,
    },
    /// No reliable file identity is available
    Unknown,
}

impl Identity {
    /// Resolve an absolute path without creating a file or directory
    pub fn lookup(path: &Path) -> Self {
        Self::resolve(path, 40)
    }

    fn resolve(path: &Path, remaining: usize) -> Self {
        #[cfg(any(unix, windows))]
        {
            for base in path.ancestors() {
                match base.metadata() {
                    Ok(m) => {
                        let Some((volume, id)) = file_id(base, &m) else {
                            return Self::Unknown;
                        };
                        if base == path {
                            return Self::Existing(volume, id);
                        }
                        return Self::Missing {
                            parent: (volume, id),
                            suffix: path.strip_prefix(base).unwrap().to_owned(),
                            case_sensitive: case_sensitive(base),
                        };
                    }
                    Err(e)
                        if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) =>
                    {
                        // metadata follows the link and misses it until a pending write
                        // creates its target, which can also be a directory
                        match base.symlink_metadata() {
                            Ok(m) if m.is_symlink() && remaining > 0 => {
                                let Ok(mut target) = link_target(base) else {
                                    return Self::Unknown;
                                };
                                target.extend(path.strip_prefix(base).unwrap().components());
                                return Self::resolve(&target, remaining - 1);
                            }
                            Err(e)
                                if matches!(
                                    e.kind(),
                                    ErrorKind::NotFound | ErrorKind::NotADirectory
                                ) =>
                            {
                                continue;
                            }
                            _ => return Self::Unknown,
                        }
                    }
                    Err(_) => break,
                }
            }
        }
        #[cfg(not(any(unix, windows)))]
        let _ = (path, remaining);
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
                    case_sensitive: other_case_sensitive,
                },
            ) => {
                if parent != other_parent || suffix == other_suffix {
                    return Ok(parent == other_parent);
                }
                let left = suffix.as_os_str();
                let right = other_suffix.as_os_str();
                // non-ASCII names may alias under volume-specific case and normalization rules
                if cfg!(any(target_os = "macos", windows))
                    && (!left.is_ascii() || !right.is_ascii())
                {
                    return Err(ambiguous());
                }
                if !left.eq_ignore_ascii_case(right) {
                    return Ok(false);
                }
                case_sensitive
                    .or(*other_case_sensitive)
                    .map(|s| !s)
                    .ok_or_else(ambiguous)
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

/// Whether two paths name the same file, including uncreated targets and links
pub fn same_path(a: &Path, b: &Path, lookup: &mut impl FnMut(&Path) -> Identity) -> R<bool> {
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
        for parent in self.path.ancestors().skip(1) {
            if same_path(dir, parent, lookup)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn link_target(link: &Path) -> io::Result<PathBuf> {
    let target = link.read_link()?;
    Ok(link.parent().unwrap_or(Path::new("")).join(target))
}

fn invalid(path: &Path) -> Fault {
    Fault::unsupported(format!("cannot write to {}", path.display()))
}

fn destination(path: &Path) -> R<Cow<'_, Path>> {
    let mut dest = Cow::Borrowed(path);
    for _ in 0..40 {
        match dest.symlink_metadata() {
            Ok(m) if m.is_symlink() => {
                dest = Cow::Owned(link_target(&dest).map_err(|_| invalid(path))?);
            }
            _ => return Ok(dest),
        }
    }
    Err(invalid(path))
}

#[cfg(unix)]
fn can_create(dir: &Path, _: bool) -> bool {
    use std::os::unix::ffi::OsStrExt;
    let Ok(path) = std::ffi::CString::new(dir.as_os_str().as_bytes()) else {
        return false;
    };
    // SAFETY: the terminated path remains live throughout the permission check
    unsafe { libc::access(path.as_ptr(), libc::W_OK | libc::X_OK) == 0 }
}

#[cfg(not(any(unix, windows)))]
fn can_create(dir: &Path, _: bool) -> bool {
    dir.is_dir()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Destination {
    File,
    Directory,
}

/// Whether writing `path` replaces what it holds, which a pipe or a device keeps
pub fn is_replaced(path: &Path) -> bool {
    std::fs::metadata(path).map_or(true, |m| m.is_file())
}

/// What `dir` holds, nothing when it cannot be read
pub fn listed(dir: &Path) -> impl Iterator<Item = PathBuf> {
    let entries = std::fs::read_dir(dir).into_iter().flatten();
    entries.filter_map(|entry| Some(entry.ok()?.path()))
}

/// Whether creating a missing file would fail for lack of directory permissions
pub fn creation_denied(path: &Path) -> bool {
    path.ancestors()
        .skip(1)
        .enumerate()
        .find(|(_, dir)| dir.exists())
        .is_some_and(|(depth, dir)| dir.is_dir() && !can_create(dir, depth > 0))
}

/// Check the full ordered set without creating directories or truncating files
pub fn check_destinations<'a>(
    writes: impl Iterator<Item = Write<'a>>,
    memory: &Gate,
    probe_write: impl Fn(&Path) -> io::Result<()>,
) -> R<()> {
    let mut planned = HashMap::new();
    for write in writes {
        let path = destination(write.path)?;
        // create_dir_all runs on the original parent, never on a link's target parent
        let mkdir = write.update == Update::ReplaceWithParents && matches!(path, Cow::Borrowed(_));
        for (depth, p) in path.ancestors().enumerate() {
            let kind = if p == path {
                Destination::File
            } else {
                Destination::Directory
            };
            match p.symlink_metadata() {
                Ok(m) if m.is_file() && kind == Destination::File => {
                    probe_write(p).map_err(|_| invalid(p))?;
                    break;
                }
                Ok(_)
                    if kind == Destination::Directory && p.is_dir() && can_create(p, depth > 1) =>
                {
                    break;
                }
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                _ => return Err(invalid(p)),
            }
            // only missing names can change kind as earlier writes create their parents
            let Identity::Missing {
                parent,
                mut suffix,
                case_sensitive,
            } = Identity::lookup(p)
            else {
                return Err(invalid(p));
            };
            if case_sensitive != Some(true) {
                if !suffix.as_os_str().is_ascii() {
                    return Err(invalid(p));
                }
                suffix.as_mut_os_str().make_ascii_lowercase();
            }
            let key = (parent, suffix);
            if let Some(previous) = planned.get(&key) {
                if *previous != kind {
                    return Err(invalid(p));
                }
                break;
            }
            if kind == Destination::Directory && !mkdir {
                return Err(invalid(p));
            }
            crate::memory::admit_hashmap_insert(&mut planned, key, kind, memory, || {
                "runtime file destinations".into()
            })?;
        }
    }
    Ok(())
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

#[cfg(all(test, any(unix, windows)))]
mod tests {
    use super::*;
    use std::fs;

    #[cfg(unix)]
    #[test]
    fn missing_targets_follow_link_chains_and_refuse_cycles() {
        use std::os::unix::fs::symlink;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        symlink("nested/target", root.join("link")).unwrap();
        symlink("link", root.join("indirect")).unwrap();
        let target = root.join("nested/target/out");
        let write = Write {
            path: &target,
            data: b"row",
            update: Update::ReplaceWithParents,
        };
        let view = |name: &str| {
            FileWas::Missing.overlay(&root.join(name), [write].into_iter(), Identity::lookup)
        };
        assert_eq!(view("indirect").unwrap(), FileWas::Dir);
        assert_eq!(
            view("indirect/out").unwrap(),
            FileWas::Bytes(b"row".to_vec())
        );
        symlink("loop", root.join("loop")).unwrap();
        assert!(matches!(view("loop"), Err(Fault::Unsupported(_))));
        fs::write(root.join("file"), b"").unwrap();
        assert_eq!(view("file/child").unwrap(), FileWas::Missing);
    }

    #[test]
    fn either_lookup_can_supply_the_case_rule() {
        let name = |suffix: &str, case_sensitive| Identity::Missing {
            parent: (1, 2),
            suffix: suffix.into(),
            case_sensitive,
        };
        let lower = name("out", None);
        let upper = name("OUT", Some(false));
        assert!(lower.aliases(&upper).unwrap());
        assert!(upper.aliases(&lower).unwrap());
        assert!(lower.aliases(&Identity::Unknown).is_err());
    }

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

    #[cfg(any(target_os = "macos", windows))]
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

/// A CommunityModules operator that writes the bytes it encodes to a file, as its Java opens
/// that file and reports what stops it (TLC 2026.11.28 with CommunityModules-deps)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileWriter {
    /// `Json!JsonSerialize`
    Json,
    /// `Json!ndJsonSerialize`
    NdJson,
    /// `CBOR!CBORSerialize`
    Cbor,
    /// `IOUtils!IOSerialize`
    IoSerialize,
    /// `CSV!CSVWrite`
    CsvWrite,
    /// `CSV!CSVWriteRecord`
    CsvWriteRecord,
}

/// Why a writer's Java cannot open the file it names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unopened {
    /// The name is a directory, on disk or made by a write the check holds
    Directory,
    /// The directory the name is in is missing, and the writer makes none
    NoParent,
    /// The name leads through a file as if it were a directory
    NotDirectory,
    /// The process cannot open or create the file for writing
    PermissionDenied,
}

impl Unopened {
    /// What a `java.io.FileOutputStream` says after the name
    const fn reason(self) -> &'static str {
        match self {
            Self::Directory => "Is a directory",
            Self::NoParent => "No such file or directory",
            Self::NotDirectory => "Not a directory",
            Self::PermissionDenied => "Permission denied",
        }
    }
}

impl FileWriter {
    /// Whether it adds its bytes to the end of the file rather than replacing it
    pub const fn appends(self) -> bool {
        matches!(self, Self::CsvWrite | Self::CsvWriteRecord)
    }

    /// Whether it makes the directories its path names; `IOUtils.ioSerialize` opens a
    /// `FileOutputStream` and the CSV writers call `Files.write`, which make none
    pub const fn creates_parents(self) -> bool {
        match self {
            Self::Json | Self::NdJson | Self::Cbor => true,
            Self::IoSerialize | Self::CsvWrite | Self::CsvWriteRecord => false,
        }
    }

    /// The error TLC evaluates the operator to when Java cannot open `shown`, the path as the
    /// spec spells it
    pub fn unopened(self, shown: &str, why: Unopened) -> String {
        const STRING: &str = "tlc2.value.impl.StringValue";
        const VALUE: &str = "tlc2.value.impl.Value";
        const THROWS: &str = "throws java.io.IOException";
        let (method, detail) = match (self, why) {
            (
                Self::Cbor,
                Unopened::Directory | Unopened::NotDirectory | Unopened::PermissionDenied,
            ) => {
                return format!(
                    "CBORSerialize could not write {shown}: java.nio.file.FileSystemException: {shown}: {}.",
                    why.reason()
                );
            }
            (Self::Json | Self::NdJson | Self::Cbor, Unopened::NoParent) => {
                unreachable!("{self:?} makes the directories its path names")
            }
            (
                Self::Json,
                Unopened::Directory | Unopened::NotDirectory | Unopened::PermissionDenied,
            ) => (
                format!(
                    "public static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.serialize({STRING},{VALUE}) {THROWS}"
                ),
                format!("{shown} ({})", why.reason()),
            ),
            (
                Self::NdJson,
                Unopened::Directory | Unopened::NotDirectory | Unopened::PermissionDenied,
            ) => (
                format!(
                    "public static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.ndSerialize({STRING},{VALUE}) {THROWS}"
                ),
                format!("{shown} ({})", why.reason()),
            ),
            (Self::IoSerialize, why) => (
                format!(
                    "public static final tlc2.value.IValue tlc2.overrides.IOUtils.ioSerialize(tlc2.value.IValue,{STRING},tlc2.value.impl.BoolValue) {THROWS}"
                ),
                format!("{shown} ({})", why.reason()),
            ),
            (Self::CsvWrite, why) => (
                format!(
                    "public static {VALUE} tlc2.overrides.CSV.write({STRING},{VALUE},{STRING}) {THROWS}"
                ),
                csv_unopened(shown, why),
            ),
            (Self::CsvWriteRecord, why) => (
                format!(
                    "public static {VALUE} tlc2.overrides.CSV.writeRecord({VALUE},{STRING},tlc2.value.impl.BoolValue,{STRING}) {THROWS}"
                ),
                csv_unopened(shown, why),
            ),
        };
        format!(
            "Attempted to apply the operator overridden by the Java method\n{method},\nbut it produced the following error:\n{detail}"
        )
    }
}

/// What `Files.write` says when it cannot open `shown`: a `FileSystemException`, or a
/// `NoSuchFileException`, whose message is the path alone
fn csv_unopened(shown: &str, why: Unopened) -> String {
    match why {
        Unopened::Directory | Unopened::NotDirectory | Unopened::PermissionDenied => {
            format!("{shown}: {}", why.reason())
        }
        Unopened::NoParent => shown.to_string(),
    }
}
