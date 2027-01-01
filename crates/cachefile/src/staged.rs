//! A cache file written in full under a partial name, then renamed into place

use crate::{
    Replace,
    platform::{self, Destination},
};
use std::{
    ffi::{OsStr, OsString},
    fs::{File, Metadata},
    io::{self, ErrorKind, Write},
    sync::atomic::{AtomicU64, Ordering},
};

const PARTIAL: &str = ".partial-";

/// How many partial names are tried before a write gives up
const PARTIAL_ATTEMPTS: u32 = 64;

/// A complete file beside its destination that no reader can find yet
///
/// [`Self::publish`] consumes it, so one staged file is published at most once. Dropped without
/// being published, on an error, a panic or a lost race, it removes its partial file
#[must_use = "a staged file is removed when dropped unpublished"]
pub struct StagedFile {
    dest: Destination,
    partial: OsString,
}

impl StagedFile {
    /// Writes `bytes` beside `dest`, with the permissions of `like` where the platform keeps them
    pub(crate) fn write(
        dest: Destination,
        bytes: &[u8],
        like: Option<&Metadata>,
    ) -> io::Result<Self> {
        let (staged, mut file) = Self::create(dest)?;
        file.write_all(bytes)?;
        if let Some(like) = like {
            platform::keep_permissions(&file, like)?;
        }
        drop(file);
        staged.dest.confirm_partial(&staged.partial)?;
        Ok(staged)
    }

    fn create(dest: Destination) -> io::Result<(Self, File)> {
        for _ in 0..PARTIAL_ATTEMPTS {
            let partial = next_partial_name(dest.leaf());
            match dest.create_partial(&partial) {
                Ok(file) => return Ok((Self { dest, partial }, file)),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::new(
            ErrorKind::AlreadyExists,
            format!(
                "could not create temporary file beside {}",
                dest.leaf().to_string_lossy()
            ),
        ))
    }

    /// Renames the file over its destination, where `replace` admits what stands there now
    pub fn publish(self, replace: Replace<'_>) -> io::Result<()> {
        self.dest.admits(replace)?;
        self.dest.rename_partial(&self.partial)
    }
}

impl Drop for StagedFile {
    fn drop(&mut self) {
        // after a publish the partial name is gone and this finds nothing
        self.dest.remove_partial(&self.partial);
    }
}

impl Destination {
    pub(crate) fn admits(&self, replace: Replace<'_>) -> io::Result<()> {
        replace.admits(self.found()?, self.leaf(), || self.open_regular())
    }
}

/// Unique partial filename beside `leaf` in the same directory: `<leaf>.partial-<pid>-<seq>`
fn next_partial_name(leaf: &OsStr) -> OsString {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let mut name = leaf.to_os_string();
    name.push(format!(
        "{PARTIAL}{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    name
}

/// The destination file name of a staged file named `name`, none when no staged write names a
/// file so. A killed process leaves such a file behind
pub fn partial_of(name: &str) -> Option<&str> {
    let (leaf, tag) = name.rsplit_once(PARTIAL)?;
    let (pid, seq) = tag.split_once('-')?;
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    (!leaf.is_empty() && digits(pid) && digits(seq)).then_some(leaf)
}
