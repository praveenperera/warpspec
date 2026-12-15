//! File observations shared by the interpreter and generator replay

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
pub struct Write<'a> {
    /// Resolved destination
    pub path: &'a Path,
    /// Encoded payload
    pub data: &'a [u8],
    /// File and directory changes
    pub update: Update,
}

impl Write<'_> {
    /// Whether this operation creates the given parent if it is missing
    pub fn creates_directory(&self, dir: &Path) -> bool {
        self.update == Update::ReplaceWithParents && self.path != dir && self.path.starts_with(dir)
    }
}

impl FileWas {
    /// Apply pending writes in order without changing the read access of an existing file
    pub fn overlay<'a>(mut self, path: &Path, writes: impl Iterator<Item = Write<'a>>) -> Self {
        for write in writes {
            if self == Self::Missing && write.creates_directory(path) {
                return Self::Dir;
            }
            if write.path != path {
                continue;
            }
            match &mut self {
                // opening an existing file for truncation preserves its permissions
                Self::Dir | Self::Unreadable(_) => return self,
                Self::Missing => self = Self::Bytes(write.data.to_vec()),
                Self::Bytes(bytes) => {
                    if write.update != Update::Append {
                        bytes.clear();
                    }
                    bytes.extend_from_slice(write.data);
                }
            }
        }
        self
    }
}
