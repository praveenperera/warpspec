//! A published release: what its files are called, where they come from, and the checks a
//! downloaded binary passes before anything is replaced

use super::{BIN, REPO, platform, private_dir::ScratchDir, version::Version};
use std::{
    collections::BTreeMap,
    fmt,
    path::{Path, PathBuf},
    process::Command,
};

/// Overrides the GitHub API base for the repository, `{base}/releases/latest`
pub(super) const API_ENV: &str = "WARPSPEC_UPGRADE_API";

/// Overrides the download base, `{base}/{tag}/{asset}`
pub(super) const DOWNLOAD_ENV: &str = "WARPSPEC_UPGRADE_DOWNLOAD";

/// The release's combined checksum file, one `sha256sum` line per archive
pub(super) const SUMS: &str = "SHA256SUMS.txt";

/// A release target this binary can be replaced from, as release.yml names its archives
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Target {
    LinuxX64,
    LinuxArm64,
    MacArm64,
    MacX64,
    WindowsX64,
}

impl Target {
    /// The target this binary was built for, when a release ships one
    pub(super) fn current() -> Option<Self> {
        if cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        )) {
            Some(Self::LinuxX64)
        } else if cfg!(all(
            target_os = "linux",
            target_arch = "aarch64",
            target_env = "gnu"
        )) {
            Some(Self::LinuxArm64)
        } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(Self::MacArm64)
        } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
            Some(Self::MacX64)
        } else if cfg!(all(
            target_os = "windows",
            target_arch = "x86_64",
            target_env = "msvc"
        )) {
            Some(Self::WindowsX64)
        } else {
            None
        }
    }

    pub(super) fn triple(self) -> &'static str {
        match self {
            Self::LinuxX64 => "x86_64-unknown-linux-gnu",
            Self::LinuxArm64 => "aarch64-unknown-linux-gnu",
            Self::MacArm64 => "aarch64-apple-darwin",
            Self::MacX64 => "x86_64-apple-darwin",
            Self::WindowsX64 => "x86_64-pc-windows-msvc",
        }
    }

    /// The archive release.yml uploads for `version`: a .zip for Windows, a .tar.gz for the rest
    fn archive(self, version: &Version) -> String {
        let extension = match self {
            Self::WindowsX64 => "zip",
            Self::LinuxX64 | Self::LinuxArm64 | Self::MacArm64 | Self::MacX64 => "tar.gz",
        };
        format!("{BIN}-{}-{}.{extension}", version.tag(), self.triple())
    }

    fn binary(self) -> String {
        match self {
            Self::WindowsX64 => format!("{BIN}.exe"),
            Self::LinuxX64 | Self::LinuxArm64 | Self::MacArm64 | Self::MacX64 => BIN.to_owned(),
        }
    }
}

/// A SHA-256 digest, parsed from 64 hex digits
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Digest([u8; 32]);

impl Digest {
    pub(super) fn parse_hex(hex: &str) -> Option<Self> {
        if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
        }
        Some(Self(out))
    }

    fn of_file(path: &Path) -> Result<Self, String> {
        let hex = crate::download::sha256_file(path)?;
        Self::parse_hex(&hex).ok_or_else(|| format!("{hex:?} is not a SHA-256 digest"))
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|b| write!(f, "{b:02x}"))
    }
}

/// A checksum file's digests by file name
pub(super) struct Checksums(BTreeMap<String, Digest>);

impl Checksums {
    /// `sha256sum` output: `<hex>  <name>`, or `<hex> *<name>` in binary mode; lines that are
    /// neither are skipped, and a name listed twice with different digests is refused
    pub(super) fn parse(text: &str) -> Result<Self, String> {
        let mut sums = BTreeMap::new();
        for line in text.lines() {
            let Some((hex, name)) = line.trim_end().split_once(char::is_whitespace) else {
                continue;
            };
            let name = name.trim_start();
            let name = name.strip_prefix('*').unwrap_or(name);
            let Some(digest) = Digest::parse_hex(hex) else {
                continue;
            };
            if sums
                .insert(name.to_owned(), digest)
                .is_some_and(|d| d != digest)
            {
                return Err(format!("the checksums list {name} twice, differently"));
            }
        }
        Ok(Self(sums))
    }

    pub(super) fn get(&self, name: &str) -> Option<Digest> {
        self.0.get(name).copied()
    }
}

/// The tag a GitHub API answer's release carries
pub(super) fn release_tag(url: &str, text: &str) -> Result<String, String> {
    #[derive(serde::Deserialize)]
    struct Release {
        tag_name: String,
    }
    serde_json::from_str::<Release>(text)
        .map(|release| release.tag_name)
        .map_err(|e| format!("{url} is not a GitHub release: {e}"))
}

/// Where a release's metadata and assets come from
pub(super) struct Source {
    api: String,
    download: String,
    /// Whether plain HTTP may be used, only for a base set by environment
    allow_http: bool,
}

impl Source {
    pub(super) fn from_env() -> Self {
        let var = |name| std::env::var(name).ok().filter(|v| !v.is_empty());
        let api = var(API_ENV);
        let download = var(DOWNLOAD_ENV);
        let allow_http = api.is_some() || download.is_some();
        Self {
            api: api.unwrap_or_else(|| format!("https://api.github.com/repos/{REPO}")),
            download: download
                .unwrap_or_else(|| format!("https://github.com/{REPO}/releases/download")),
            allow_http,
        }
    }

    /// Downloads `url` to `dest`
    pub(super) fn fetch(&self, url: &str, dest: &Path) -> Result<(), String> {
        let protocols = if self.allow_http {
            "=http,https"
        } else {
            "=https"
        };
        let out = crate::proc::output(
            Command::new("curl")
                .args(["--proto", protocols, "-fsSL", "--retry", "2"])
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

    /// Downloads `url` by way of `dest` and gives its text
    fn fetch_text(&self, url: &str, dest: &Path) -> Result<String, String> {
        self.fetch(url, dest)?;
        std::fs::read_to_string(dest).map_err(|e| format!("read {}: {e}", dest.display()))
    }

    /// The latest published release's version, as GitHub's API names it (never a prerelease)
    pub(super) fn latest(&self, scratch: &ScratchDir) -> Result<Version, String> {
        let url = format!("{}/releases/latest", self.api);
        let text = self.fetch_text(&url, &scratch.path().join("latest.json"))?;
        Version::parse(&release_tag(&url, &text)?)
    }

    /// Fails unless GitHub has a published release with exactly this tag
    pub(super) fn require_release(
        &self,
        version: &Version,
        scratch: &ScratchDir,
    ) -> Result<(), String> {
        let tag = version.tag();
        let url = format!("{}/releases/tags/{tag}", self.api);
        let text = self
            .fetch_text(&url, &scratch.path().join("release.json"))
            .map_err(|e| format!("no release {tag}: {e}"))?;
        let named = release_tag(&url, &text)?;
        if named == tag {
            Ok(())
        } else {
            Err(format!("{url} names release {named}, not {tag}"))
        }
    }

    fn asset_url(&self, version: &Version, asset: &str) -> String {
        format!("{}/{}/{asset}", self.download, version.tag())
    }

    /// The archive's digest from the release's `SHA256SUMS.txt`
    fn expected_digest(
        &self,
        version: &Version,
        archive: &str,
        scratch: &ScratchDir,
    ) -> Result<Digest, String> {
        let text = self.fetch_text(&self.asset_url(version, SUMS), &scratch.path().join(SUMS))?;
        Checksums::parse(&text)?
            .get(archive)
            .ok_or_else(|| format!("{SUMS} of {} lists no {archive}", version.tag()))
    }

    /// Downloads `version`'s archive for `target`, checks it against the release's checksums,
    /// unpacks it and runs the new warpspec's `--version`. Returns the new binary's path in
    /// `scratch`
    pub(super) fn fetch_binary(
        &self,
        version: &Version,
        target: Target,
        scratch: &ScratchDir,
    ) -> Result<PathBuf, String> {
        let archive = target.archive(version);
        let expected = self.expected_digest(version, &archive, scratch)?;
        let archive_path = scratch.path().join(&archive);
        eprintln!("warpspec: downloading {archive}");
        self.fetch(&self.asset_url(version, &archive), &archive_path)?;
        let actual = Digest::of_file(&archive_path)?;
        if actual != expected {
            return Err(format!(
                "checksum mismatch for {archive}: expected {expected}, got {actual}; nothing was replaced"
            ));
        }

        let unpacked = scratch.path().join(format!("unpacked-{}", version.tag()));
        std::fs::create_dir(&unpacked)
            .map_err(|e| format!("create {}: {e}", unpacked.display()))?;
        extract(&archive_path, &unpacked)?;
        let bin = archive_entry(&unpacked, &target.binary(), &archive)?;
        check_runs(&bin, version)?;
        Ok(bin)
    }
}

/// The unpacked archive's entry `name`, which must be a regular file
pub(super) fn archive_entry(dir: &Path, name: &str, archive: &str) -> Result<PathBuf, String> {
    let path = dir.join(name);
    match std::fs::symlink_metadata(&path) {
        Ok(m) if m.file_type().is_file() => Ok(path),
        Ok(_) => Err(format!(
            "{archive}'s {name} is not a regular file; nothing was replaced"
        )),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            Err(format!("{archive} holds no {name}; nothing was replaced"))
        }
        Err(e) => Err(format!("read {}: {e}", path.display())),
    }
}

/// Unpacks a release archive; tar on Windows is the system's bsdtar, which reads .zip
pub(super) fn extract(archive: &Path, into: &Path) -> Result<(), String> {
    let mut tar = if cfg!(windows) {
        std::env::var_os("SystemRoot")
            .map(|root| Path::new(&root).join("System32").join("tar.exe"))
            .filter(|p| p.is_file())
            .map_or_else(|| Command::new("tar"), Command::new)
    } else {
        Command::new("tar")
    };
    tar.arg("-xf").arg(archive).arg("-C").arg(into);
    let out = crate::proc::output(&mut tar).map_err(|e| format!("run tar: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "unpack {}: {}",
            archive.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

/// What a binary's `--version` printed
pub(super) struct VersionReport {
    text: String,
    /// The version, when the binary succeeded and printed `warpspec <version>`
    version: Option<Version>,
}

impl VersionReport {
    /// Runs `bin --version`; failing to start it is an error
    fn of(bin: &Path) -> std::io::Result<Self> {
        let out = crate::proc::output(Command::new(bin).arg("--version"))?;
        let text = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        let version = text
            .strip_prefix(BIN)
            .and_then(|rest| rest.strip_prefix(' '))
            .and_then(|v| Version::parse(v).ok())
            .filter(|_| out.status.success());
        Ok(Self { text, version })
    }
}

/// The version the warpspec at `bin` reports, none when it cannot run or names none
pub(super) fn reported_version(bin: &Path) -> Option<Version> {
    VersionReport::of(bin).ok()?.version
}

/// Runs a new binary's `--version` before anything is replaced, so a binary that cannot run
/// here, or is another version than the tag, never lands
pub(super) fn check_runs(bin: &Path, want: &Version) -> Result<(), String> {
    platform::make_executable(bin)
        .map_err(|e| format!("make {} executable: {e}", bin.display()))?;
    let report = VersionReport::of(bin).map_err(|e| format!("run the new {BIN}: {e}"))?;
    match report.version {
        Some(v) if v == *want => Ok(()),
        _ => Err(format!(
            "the downloaded {BIN} reports {:?}, not {BIN} {want}; nothing was replaced",
            report.text
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checksums_parse_sha256sum_output() {
        let a = "a".repeat(64);
        let b = "0123456789abcdef".repeat(4);
        let text = format!("{a}  one.tar.gz\n{b} *two.zip\nnot a line\nshort  three\n");
        let sums = Checksums::parse(&text).unwrap();
        assert_eq!(sums.get("one.tar.gz").unwrap().to_string(), a);
        assert_eq!(sums.get("two.zip").unwrap().to_string(), b);
        assert!(sums.get("three").is_none());
        let clash = format!("{a}  x\n{b}  x\n");
        assert!(Checksums::parse(&clash).is_err());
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

    #[test]
    fn archives_are_named_as_the_release_workflow_names_them() {
        let v = Version::parse("v0.5.0-rc.1").unwrap();
        assert_eq!(
            Target::LinuxX64.archive(&v),
            "warpspec-v0.5.0-rc.1-x86_64-unknown-linux-gnu.tar.gz"
        );
        assert_eq!(
            Target::WindowsX64.archive(&v),
            "warpspec-v0.5.0-rc.1-x86_64-pc-windows-msvc.zip"
        );
        assert_eq!(
            Target::MacArm64.archive(&v),
            "warpspec-v0.5.0-rc.1-aarch64-apple-darwin.tar.gz"
        );
        assert_eq!(Target::MacArm64.binary(), "warpspec");
        assert_eq!(Target::WindowsX64.binary(), "warpspec.exe");
    }

    #[test]
    fn a_release_answer_names_its_tag_or_is_refused() {
        let tag = |text| release_tag("http://api", text);
        assert_eq!(
            tag(r#"{"id":1,"tag_name":"v0.5.0"}"#),
            Ok("v0.5.0".to_owned())
        );
        for bad in ["", "{}", r#"{"tag_name":null}"#, "<html>"] {
            let err = tag(bad).unwrap_err();
            assert!(
                err.starts_with("http://api is not a GitHub release: "),
                "{bad}: {err}"
            );
        }
    }

    /// A link, a directory or a missing entry in an archive is an error
    #[cfg(unix)]
    #[test]
    fn non_file_archive_entries_are_refused() {
        let t = tempfile::tempdir().unwrap();
        std::fs::write(t.path().join("warpspec"), "bin").unwrap();
        std::os::unix::fs::symlink("/etc/passwd", t.path().join("link")).unwrap();
        std::fs::create_dir(t.path().join("dir")).unwrap();
        assert_eq!(
            archive_entry(t.path(), "warpspec", "a.tar.gz").unwrap(),
            t.path().join("warpspec")
        );
        for (name, why) in [
            ("missing", "a.tar.gz holds no missing"),
            ("link", "is not a regular file"),
            ("dir", "is not a regular file"),
        ] {
            let err = archive_entry(t.path(), name, "a.tar.gz").unwrap_err();
            assert!(err.contains(why), "{name}: {err}");
        }
    }
}
