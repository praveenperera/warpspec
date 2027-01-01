//! Which existing file an atomic write may replace

use std::{
    ffi::OsStr,
    fs::File,
    io::{self, ErrorKind},
};

/// Which regular file an atomic write may replace at its destination
///
/// Every writer names the rule that proves an existing file there is warpspec's own, the same
/// rule maintenance uses to count and remove it, so a write never destroys a file maintenance
/// would keep as foreign. The rule is checked through a handle opened without following a
/// symlink, once before the write and again just before the rename
#[derive(Clone, Copy)]
pub enum Replace<'a> {
    /// Any regular file: the destination sits in a directory warpspec's ownership stamp proves
    /// it owns (such as `models/<key>/`), or one this write created, where a file of this name is
    /// warpspec's by its name
    Any,
    /// Only a regular file `owns` accepts from its first bytes; any other is foreign, and the
    /// write fails with [`ErrorKind::AlreadyExists`] and leaves it intact
    Owned(&'a dyn Fn(&mut File) -> bool),
}

impl std::fmt::Debug for Replace<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Any => f.write_str("Any"),
            Self::Owned(_) => f.write_str("Owned"),
        }
    }
}

/// What stands at a path, seen without following a symlink or reparse point
pub(crate) enum Found {
    Missing,
    Dir,
    File,
    /// A symlink, junction or other reparse point, FIFO, socket or device
    Other,
}

impl Replace<'_> {
    /// Whether `found` at `leaf` may be replaced, calling `open` only for a regular file under
    /// [`Self::Owned`]
    pub(crate) fn admits(
        self,
        found: Found,
        leaf: &OsStr,
        open: impl FnOnce() -> io::Result<File>,
    ) -> io::Result<()> {
        match found {
            Found::Missing => Ok(()),
            Found::File => self.admits_file(leaf, open),
            Found::Dir | Found::Other => Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!(
                    "refusing to overwrite non-regular cache entry {}",
                    leaf.to_string_lossy()
                ),
            )),
        }
    }

    fn admits_file(self, leaf: &OsStr, open: impl FnOnce() -> io::Result<File>) -> io::Result<()> {
        let Self::Owned(owns) = self else {
            return Ok(());
        };
        let mut file = match open() {
            Ok(file) => file,
            // a file removed since it was seen leaves nothing to keep
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(e),
        };
        if owns(&mut file) {
            Ok(())
        } else {
            Err(io::Error::new(
                ErrorKind::AlreadyExists,
                format!(
                    "refusing to replace foreign cache file {}",
                    leaf.to_string_lossy()
                ),
            ))
        }
    }
}
