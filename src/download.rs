//! What a consented download from the network needs: consent and how to ask for it, the
//! system's `curl` and `tar`, staging directories removed when dropped, and SHA-256 checks of
//! what arrived
use std::fmt;
use std::io::{BufRead, IsTerminal, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use sha2::{Digest as _, Sha256};

/// Whether the user lets a check download something
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Consent {
    /// Nothing is downloaded, and nobody is asked
    #[default]
    Refused,
    /// A yes at the terminal allows it, where there is one to ask at
    Ask,
    /// Given on the command line or in the environment
    Granted,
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

/// A SHA-256 digest, shown as 64 lowercase hex digits
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Digest([u8; 32]);

impl Digest {
    /// The digest 64 hex digits give, none for anything else
    pub(crate) const fn parse_hex(hex: &str) -> Option<Self> {
        let hex = hex.as_bytes();
        if hex.len() != 64 {
            return None;
        }
        let mut out = [0u8; 32];
        let mut i = 0;
        while i < 64 {
            let digit = match hex[i] {
                d @ b'0'..=b'9' => d - b'0',
                d @ b'a'..=b'f' => d - b'a' + 10,
                d @ b'A'..=b'F' => d - b'A' + 10,
                _ => return None,
            };
            out[i / 2] = out[i / 2] << 4 | digit;
            i += 1;
        }
        Some(Self(out))
    }

    /// The digest of the file at `path`
    pub(crate) fn of_file(path: &Path) -> Result<Self, String> {
        sha256(path).map(Self)
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|b| write!(f, "{b:02x}"))
    }
}

/// Downloads one file
pub(crate) trait Fetch {
    fn fetch(&self, url: &str, dest: &Path) -> Result<(), String>;
}

/// The system's `curl`, over the protocols it may use
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Curl {
    Https,
    /// Plain HTTP too, only for a server the user named
    HttpOrHttps,
}

impl Fetch for Curl {
    fn fetch(&self, url: &str, dest: &Path) -> Result<(), String> {
        let protocols = match self {
            Self::Https => "=https",
            Self::HttpOrHttps => "=http,https",
        };
        let out = crate::proc::output(
            Command::new("curl")
                .args(["--proto", protocols, "--tlsv1.2", "-fsSL", "--retry", "2"])
                .args(["-w", "%{http_code}", "-o"])
                .arg(dest)
                .arg(url),
        )
        .map_err(|e| format!("run curl: {e}"))?;
        if out.status.success() {
            return Ok(());
        }
        // curl exits 22 when -f turns an HTTP error into a failure, and -w still prints the code
        let http = String::from_utf8_lossy(&out.stdout)
            .trim()
            .parse::<u16>()
            .ok();
        match (out.status.code(), http) {
            (Some(22), Some(404)) => Err(format!("download {url}: not found (HTTP 404)")),
            _ => Err(format!(
                "download {url}: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            )),
        }
    }
}

/// An archive `tar` reads
pub(crate) struct Archive<'a>(pub(crate) &'a Path);

impl Archive<'_> {
    /// The path of each entry, as the archive spells it
    pub(crate) fn entries(&self) -> Result<Vec<String>, String> {
        let mut tar = tar();
        tar.arg("-tf").arg(self.0);
        Ok(self.run(tar, "list")?.lines().map(str::to_owned).collect())
    }

    /// Unpacks every entry
    pub(crate) fn unpack(&self, into: &Path) -> Result<(), String> {
        self.unpack_only(&[], into)
    }

    /// Unpacks the entries `names`, all of them when it is empty
    pub(crate) fn unpack_only(&self, names: &[&str], into: &Path) -> Result<(), String> {
        let mut tar = tar();
        tar.arg("-xf").arg(self.0).arg("-C").arg(into).args(names);
        self.run(tar, "unpack").map(drop)
    }

    fn run(&self, mut tar: Command, what: &str) -> Result<String, String> {
        let out = crate::proc::output(&mut tar).map_err(|e| format!("run tar: {e}"))?;
        if out.status.success() {
            Ok(String::from_utf8_lossy(&out.stdout).into_owned())
        } else {
            Err(format!(
                "{what} {}: {}",
                self.0.display(),
                String::from_utf8_lossy(&out.stderr).trim()
            ))
        }
    }
}

/// `tar`, on Windows the system's bsdtar, which reads .zip
fn tar() -> Command {
    if cfg!(windows) {
        std::env::var_os("SystemRoot")
            .map(|root| Path::new(&root).join("System32").join("tar.exe"))
            .filter(|p| p.is_file())
            .map_or_else(|| Command::new("tar"), Command::new)
    } else {
        Command::new("tar")
    }
}

fn sha256(path: &Path) -> Result<[u8; 32], String> {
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
    Ok(h.finalize().into())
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
            Digest::of_file(&f).unwrap().to_string(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn a_digest_is_exactly_64_hex_digits() {
        let digest = |hex: &str| Digest::parse_hex(hex).map(|d| d.to_string());
        assert_eq!(digest(&"AB".repeat(32)), Some("ab".repeat(32)));
        for bad in [
            "a".repeat(63),
            "a".repeat(65),
            "g".repeat(64),
            format!("+{}", "a".repeat(63)),
            "é".repeat(32),
        ] {
            assert_eq!(digest(&bad), None, "{bad}");
        }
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
