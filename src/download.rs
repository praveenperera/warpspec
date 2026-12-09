//! What a consented download from the network needs: consent and how to ask for it, a
//! fetcher, staging directories removed when dropped, and SHA-256 checks of what arrived
//!
//! `nvrtc_install` downloads with these; the `Fetch` and `Prompt` traits let its tests copy
//! local files and answer prompts instead

use std::io::{BufRead, IsTerminal, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use sha2::{Digest, Sha256};

/// How a downloaded release is packed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArchiveKind {
    TarXz,
    Zip,
}

/// Whether a download may run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Consent {
    /// A flag or environment variable allowed it
    Granted,
    /// An interactive terminal: ask, defaulting to no
    Ask,
    /// Neither: never download
    Refused,
}

/// Whether stdin, stdout and stderr are all a terminal outside CI, so a prompt can be
/// answered; a run piped anywhere, such as into `tee`, never prompts
pub fn interactive() -> bool {
    interactive_with(
        [
            std::io::stdin().is_terminal(),
            std::io::stdout().is_terminal(),
            std::io::stderr().is_terminal(),
        ],
        std::env::var_os("CI").as_deref(),
    )
}

/// [`interactive`] given whether stdin, stdout and stderr are terminals and the value of `CI`
pub fn interactive_with(terminals: [bool; 3], ci: Option<&std::ffi::OsStr>) -> bool {
    terminals.iter().all(|&t| t) && ci.is_none_or(|v| v.is_empty() || v == "false")
}

/// Downloads a URL to a file
pub trait Fetch {
    fn fetch(&self, url: &str, dest: &Path) -> Result<(), String>;
}

/// `curl` over HTTPS only
pub struct Curl;

impl Fetch for Curl {
    fn fetch(&self, url: &str, dest: &Path) -> Result<(), String> {
        let out = crate::proc::output(
            Command::new("curl")
                .args([
                    "--proto",
                    "=https",
                    "--tlsv1.2",
                    "-fsSL",
                    "--retry",
                    "2",
                    "-o",
                ])
                .arg(dest)
                .arg(url),
        )
        .map_err(|e| format!("run curl: {e}"))?;
        if out.status.success() {
            Ok(())
        } else {
            Err(format!(
                "curl {url} failed: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ))
        }
    }
}

/// Asks the person at the terminal whether to download
pub trait Prompt {
    fn confirm(&mut self, message: &str) -> bool;
}

/// Asks on stderr and reads the answer from stdin, defaulting to no
pub struct Terminal;

impl Prompt for Terminal {
    fn confirm(&mut self, message: &str) -> bool {
        eprint!("{message} [y/N] ");
        let _ = std::io::stderr().flush();
        let mut line = String::new();
        if std::io::stdin().lock().read_line(&mut line).is_err() {
            return false;
        }
        matches!(line.trim().to_ascii_lowercase().as_str(), "y" | "yes")
    }
}

/// A directory removed with everything in it when dropped
pub(crate) struct TempDir(pub(crate) PathBuf);

impl TempDir {
    pub(crate) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Lowercase hex SHA-256 of the file at `path`
pub fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = std::fs::File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 16];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("read {}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A prompt needs all three standard streams on a terminal outside CI, so a run piped into
    /// `tee` or reading a file never asks
    #[test]
    fn only_a_run_wholly_at_a_terminal_is_interactive() {
        use std::ffi::OsStr;
        assert!(interactive_with([true; 3], None));
        assert!(interactive_with([true; 3], Some(OsStr::new("false"))));
        assert!(interactive_with([true; 3], Some(OsStr::new(""))));
        assert!(!interactive_with([true; 3], Some(OsStr::new("true"))));
        assert!(!interactive_with([false, true, true], None));
        assert!(!interactive_with([true, false, true], None));
        assert!(!interactive_with([true, true, false], None));
    }

    #[test]
    fn sha256_of_a_known_file() {
        let r = tempfile::tempdir().expect("a temporary directory");
        let f = r.path().join("abc");
        std::fs::write(&f, "abc").unwrap();
        assert_eq!(
            sha256_file(&f).unwrap(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    /// Dropping a staging directory removes it and everything in it
    #[test]
    fn temp_dir_removes_itself() {
        let r = tempfile::tempdir().expect("a temporary directory");
        let dir = r.path().join("staging");
        std::fs::create_dir_all(dir.join("nested")).unwrap();
        std::fs::write(dir.join("nested/file"), "x").unwrap();
        drop(TempDir(dir.clone()));
        assert!(!dir.exists());
    }
}
