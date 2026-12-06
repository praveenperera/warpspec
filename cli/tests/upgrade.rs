//! `warpspec upgrade` against a release served from a local HTTP server: a copy of the built
//! warpspec runs from a temporary install directory, so the upgrade replaces the copy, never
//! the binary cargo built. The fake releases are shell scripts, so most tests run on Unix; the
//! real release test runs everywhere, Windows' .zip included
// the server's lookups and request log serve the Unix tests
#![cfg_attr(not(unix), allow(dead_code))]

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Arc, Mutex};

use sha2::{Digest, Sha256};

#[path = "support/harness.rs"]
mod harness;

const EXE: &str = std::env::consts::EXE_SUFFIX;

/// The installed version, which every test compares the served release with
const INSTALLED: &str = env!("CARGO_PKG_VERSION");

/// A release asset server: GET `/repo/releases/latest` and `/download/<tag>/<asset>`
struct Server {
    base: String,
    files: Arc<Mutex<HashMap<String, Vec<u8>>>>,
    /// Paths answered with an HTTP error instead of their file
    errors: Arc<Mutex<HashMap<String, u16>>>,
    requests: Arc<Mutex<Vec<String>>>,
    /// Runs on each request's path before it is answered
    hook: Arc<Mutex<Option<Hook>>>,
}

type Hook = Box<dyn FnMut(&str) + Send>;

impl Server {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind a local port");
        let base = format!("http://{}", listener.local_addr().unwrap());
        let files: Arc<Mutex<HashMap<String, Vec<u8>>>> = Arc::default();
        let requests: Arc<Mutex<Vec<String>>> = Arc::default();
        let errors: Arc<Mutex<HashMap<String, u16>>> = Arc::default();
        let hook: Arc<Mutex<Option<Hook>>> = Arc::default();
        let (f, r, e, h) = (
            files.clone(),
            requests.clone(),
            errors.clone(),
            hook.clone(),
        );
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { continue };
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut first = String::new();
                if reader.read_line(&mut first).is_err() {
                    continue;
                }
                loop {
                    let mut line = String::new();
                    if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" {
                        break;
                    }
                }
                let path = first.split_whitespace().nth(1).unwrap_or("").to_owned();
                r.lock().unwrap().push(path.clone());
                if let Some(hook) = h.lock().unwrap().as_mut() {
                    hook(&path);
                }
                let error = e.lock().unwrap().get(&path).copied();
                let body = match error {
                    Some(_) => None,
                    None => f.lock().unwrap().get(&path).cloned(),
                };
                let head = match (&body, error) {
                    (Some(b), _) => format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                        b.len()
                    ),
                    (None, code) => format!(
                        "HTTP/1.1 {} Error\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                        code.unwrap_or(404)
                    ),
                };
                let _ = stream.write_all(head.as_bytes());
                if let Some(b) = body {
                    let _ = stream.write_all(&b);
                }
            }
        });
        Self {
            base,
            files,
            errors,
            requests,
            hook,
        }
    }

    /// Runs `hook` on each later request's path before the server answers it
    fn on_request(&self, hook: impl FnMut(&str) + Send + 'static) {
        *self.hook.lock().unwrap() = Some(Box::new(hook));
    }

    /// Answers `path` with HTTP `code`, whatever file it has
    fn fail(&self, path: &str, code: u16) {
        self.errors.lock().unwrap().insert(path.to_owned(), code);
    }

    fn put(&self, path: &str, body: impl Into<Vec<u8>>) {
        self.files
            .lock()
            .unwrap()
            .insert(path.to_owned(), body.into());
    }

    /// Publishes `tag` as a release the API names by its tag
    fn release(&self, tag: &str) {
        self.put(
            &format!("/repo/releases/tags/{tag}"),
            format!(r#"{{"tag_name":"{tag}","draft":false}}"#),
        );
    }

    fn latest(&self, tag: &str) {
        self.put(
            "/repo/releases/latest",
            format!(r#"{{"tag_name":"{tag}","draft":false}}"#),
        );
    }

    fn requested(&self, suffix: &str) -> bool {
        self.requests
            .lock()
            .unwrap()
            .iter()
            .any(|p| p.ends_with(suffix))
    }
}

fn triple() -> &'static str {
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "x86_64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "aarch64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "aarch64-apple-darwin"
    } else if cfg!(target_os = "macos") {
        "x86_64-apple-darwin"
    } else {
        "x86_64-pc-windows-msvc"
    }
}

/// This target's archive name for `tag`
fn archive_name(tag: &str) -> String {
    let ext = if cfg!(windows) { "zip" } else { "tar.gz" };
    format!("warpspec-{tag}-{}.{ext}", triple())
}

/// Packs `members` of `stage` as release.yml does: a .tar.gz, or a .zip on Windows, which the
/// system's bsdtar writes
fn pack(archive: &Path, stage: &Path, members: &[&str]) {
    let mut tar = if cfg!(windows) {
        let root = std::env::var_os("SystemRoot").expect("SystemRoot is set");
        let mut cmd = Command::new(Path::new(&root).join("System32").join("tar.exe"));
        cmd.arg("-a").arg("-cf");
        cmd
    } else {
        let mut cmd = Command::new("tar");
        cmd.arg("-czf");
        cmd
    };
    let st = tar
        .arg(archive)
        .arg("-C")
        .arg(stage)
        .args(members)
        .status()
        .expect("run tar");
    assert!(st.success());
}

/// Serves `archive` as `tag`'s release for this target, with SHA256SUMS.txt listing it
fn serve(server: &Server, tag: &str, archive: &Path) -> Vec<u8> {
    let name = archive_name(tag);
    let bytes = std::fs::read(archive).unwrap();
    server.put(&format!("/download/{tag}/{name}"), bytes.clone());
    server.put(
        &format!("/download/{tag}/SHA256SUMS.txt"),
        format!(
            "{}  warpspec-{tag}-other-target.zip\n{}  {name}\n",
            "0".repeat(64),
            sha256_hex(&bytes)
        ),
    );
    bytes
}

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// A script standing in for a release's binary: it reports `version` as clap does, and for
/// warpspec that it runs tla-gpu-gen, as this build does
#[cfg(unix)]
fn fake_binary(name: &str, version: &str) -> String {
    format!(
        "#!/bin/sh\nif [ \"$1\" = upgrade ]; then echo \"generator: companion\"; exit 0; fi\necho \"{name} {version}\"\n"
    )
}

/// A fake warpspec of a release that has the generator built in
#[cfg(unix)]
fn fake_builtin(version: &str) -> String {
    format!(
        "#!/bin/sh\nif [ \"$1\" = upgrade ]; then echo \"generator: builtin\"; exit 0; fi\necho \"warpspec {version}\"\n"
    )
}

/// A tla-gpu-gen as releases before 0.3.0 ship it: clap rejects `--version`, and `--help`
/// prints the usage
#[cfg(unix)]
fn legacy_generator() -> &'static str {
    "#!/bin/sh\nif [ \"$1\" = --help ]; then echo 'Usage: tla-gpu-gen [OPTIONS] <SPEC> <CFG> <OUT>'; exit 0; fi\necho \"error: unexpected argument '$1' found\" >&2\nexit 2\n"
}

/// What a published archive holds under the name tla-gpu-gen
#[cfg(unix)]
#[derive(Clone, Copy)]
enum Gen {
    Shipped,
    /// A generator from before `tla-gpu-gen --version`
    Legacy,
    /// No generator, and a warpspec with one built in
    Omitted,
    /// No generator, though the warpspec still runs one
    Missing,
    /// A generator that fails to run
    Broken,
    /// A symbolic link, which is neither a generator nor its absence
    Link,
}

/// Publishes `tag` for this target: a .tar.gz holding a fake warpspec and `generator`, and
/// SHA256SUMS.txt listing it. Returns the archive's bytes
#[cfg(unix)]
fn publish(server: &Server, work: &Path, tag: &str, generator: Gen) -> Vec<u8> {
    let version = tag.trim_start_matches('v');
    let stage = work.join(format!("stage-{tag}"));
    std::fs::create_dir_all(&stage).unwrap();
    let mut members = vec!["warpspec"];
    let bin = match generator {
        Gen::Omitted => fake_builtin(version),
        _ => fake_binary("warpspec", version),
    };
    write_exe(&stage.join("warpspec"), &bin);
    match generator {
        Gen::Shipped => {
            write_exe(
                &stage.join("tla-gpu-gen"),
                &fake_binary("tla-gpu-gen", version),
            );
            members.push("tla-gpu-gen");
        }
        Gen::Legacy => {
            write_exe(&stage.join("tla-gpu-gen"), legacy_generator());
            members.push("tla-gpu-gen");
        }
        Gen::Omitted | Gen::Missing => {}
        Gen::Broken => {
            write_exe(&stage.join("tla-gpu-gen"), "#!/bin/sh\nexit 7\n");
            members.push("tla-gpu-gen");
        }
        Gen::Link => {
            std::os::unix::fs::symlink("warpspec", stage.join("tla-gpu-gen")).unwrap();
            members.push("tla-gpu-gen");
        }
    }
    let archive = work.join(archive_name(tag));
    pack(&archive, &stage, &members);
    serve(server, tag, &archive)
}

#[cfg(unix)]
fn write_exe(path: &Path, text: &str) {
    std::fs::write(path, text).unwrap();
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
}

/// A copy of the built warpspec in `dir`, which the upgrade then replaces. It is a hard link
/// to [`linkable`], never to the built binary: every link and unlink changes the inode's
/// change time, which `cache::file_identity` reads, so a check run from a binary another test
/// links would see it replaced. A test that runs `check` from the install takes
/// [`install_alone`]
fn install(dir: &Path) -> PathBuf {
    std::fs::create_dir_all(dir).unwrap();
    let exe = dir.join(format!("warpspec{EXE}"));
    // a hard link costs nothing; the upgrade renames over the name, never writes through it
    if std::fs::hard_link(linkable(), &exe).is_err() {
        std::fs::copy(env!("CARGO_BIN_EXE_warpspec"), &exe).unwrap();
    }
    exe
}

/// A copy of the built warpspec in `dir` whose inode nothing else shares, for a test that runs
/// `check` from it: a check finding its generator beside it compares the install's identity,
/// change time included, before and after it takes the upgrade lock
fn install_alone(dir: &Path) -> PathBuf {
    std::fs::create_dir_all(dir).unwrap();
    let exe = dir.join(format!("warpspec{EXE}"));
    std::fs::copy(env!("CARGO_BIN_EXE_warpspec"), &exe).unwrap();
    exe
}

/// A copy of the built warpspec only [`install`] links to, made once per build beside the
/// tests' temporary directories, where it can be linked. Copies of earlier builds are removed
fn linkable() -> &'static Path {
    static COPY: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    COPY.get_or_init(|| {
        let built = Path::new(env!("CARGO_BIN_EXE_warpspec"));
        let meta = std::fs::metadata(built).unwrap();
        let modified = meta
            .modified()
            .unwrap()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("upgrade-linkable");
        std::fs::create_dir_all(&dir).unwrap();
        let name = format!("warpspec-{}-{modified}{EXE}", meta.len());
        let copy = dir.join(&name);
        for entry in std::fs::read_dir(&dir).unwrap().flatten() {
            // a copy another test process is still making is left to it
            let stale = entry
                .file_name()
                .to_str()
                .is_some_and(|n| n != name && !n.ends_with(".partial"));
            if stale {
                let _ = std::fs::remove_file(entry.path());
            }
        }
        if !copy.is_file() {
            // renamed into place whole, so a concurrent test process never links half a copy
            let partial = dir.join(format!("{name}.{}.partial", std::process::id()));
            std::fs::copy(built, &partial).unwrap();
            std::fs::rename(&partial, &copy).unwrap();
        }
        copy
    })
}

fn upgrade(server: &Server, exe: &Path, home: &Path, args: &[&str]) -> Output {
    upgrade_cmd(server, exe, home, args)
        .output()
        .expect("run warpspec upgrade")
}

fn upgrade_cmd(server: &Server, exe: &Path, home: &Path, args: &[&str]) -> Command {
    let mut cmd = Command::new(exe);
    cmd.arg("upgrade")
        .args(args)
        .env("WARPSPEC_UPGRADE_API", format!("{}/repo", server.base))
        .env(
            "WARPSPEC_UPGRADE_DOWNLOAD",
            format!("{}/download", server.base),
        )
        .env("HOME", home)
        .env("CARGO_HOME", home.join(".cargo"))
        .env("CI", "true")
        // a stand-in store, which no test's install is in unless it asks
        .env("NIX_STORE_DIR", home.join("nix/store"))
        .env_remove("CARGO_INSTALL_ROOT");
    cmd
}

fn text(out: &Output) -> String {
    format!(
        "status {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn tmp() -> tempfile::TempDir {
    // beside the built binary, on the same filesystem, so `install` can hard link it
    tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR")).unwrap()
}

#[cfg(unix)]
#[test]
fn check_reports_without_touching_the_install() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();

    server.latest("v99.0.0");
    let out = upgrade(&server, &exe, t.path(), &["--check"]);
    assert!(out.status.success(), "{}", text(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains(&format!(
            "warpspec v99.0.0 is available (installed: {INSTALLED})"
        )),
        "{}",
        text(&out)
    );
    assert!(stdout.contains("upgrade with: warpspec upgrade"));
    assert!(
        !server.requested(".tar.gz"),
        "--check downloaded an archive"
    );

    server.latest(&format!("v{INSTALLED}"));
    let out = upgrade(&server, &exe, t.path(), &["--check"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        format!("warpspec {INSTALLED} is up to date")
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    assert_eq!(std::fs::read_dir(t.path().join("bin")).unwrap().count(), 1);
}

#[cfg(unix)]
#[test]
fn verified_release_replaces_both_binaries() {
    let server = Server::start();
    let t = tmp();
    let bin = t.path().join("bin");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "old generator");
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);

    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        fake_binary("tla-gpu-gen", "99.0.0")
    );
    let mode = std::fs::metadata(&exe).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o755);
    // nothing staged is left behind
    let mut names: Vec<_> = std::fs::read_dir(&bin)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    assert_eq!(names, [".warpspec-upgrade.lock", "tla-gpu-gen", "warpspec"]);

    // the replaced binary runs as the new release
    let out = Command::new(&exe).arg("--version").output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "warpspec 99.0.0"
    );
}

#[cfg(unix)]
#[test]
fn already_latest_downloads_nothing() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();
    server.latest(&format!("v{INSTALLED}"));
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stdout).contains("is up to date"));
    assert!(!server.requested("SHA256SUMS.txt"));
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

#[cfg(unix)]
#[test]
fn tampered_archive_leaves_the_install_alone() {
    let server = Server::start();
    let t = tmp();
    let bin = t.path().join("bin");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "old generator");
    let before = std::fs::read(&exe).unwrap();
    server.latest("v99.0.0");
    let mut bytes = publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    // a flipped byte after the checksums were published
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    server.put(
        &format!("/download/v99.0.0/warpspec-v99.0.0-{}.tar.gz", triple()),
        bytes,
    );

    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("checksum mismatch"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        "old generator"
    );
}

#[cfg(unix)]
#[test]
fn archive_missing_from_the_checksums_is_refused() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    server.put(
        "/download/v99.0.0/SHA256SUMS.txt",
        format!("{}  something-else.tar.gz\n", "1".repeat(64)),
    );
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("SHA256SUMS.txt of v99.0.0 lists no"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

/// The releases before 0.3.0 as published: a .sha256 beside the archive and no
/// SHA256SUMS.txt, and a tla-gpu-gen without `--version`, which `--help` shows runs. From 0.3.0
/// on the generator must report the release's version
#[cfg(unix)]
#[test]
fn published_pre_0_3_release_installs() {
    let server = Server::start();
    let t = tmp();
    let bin = t.path().join("bin");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "old generator");
    let bytes = publish(&server, t.path(), "v0.2.1", Gen::Legacy);
    server
        .files
        .lock()
        .unwrap()
        .remove("/download/v0.2.1/SHA256SUMS.txt");
    let base = format!("warpspec-v0.2.1-{}", triple());
    server.put(
        &format!("/download/v0.2.1/{base}.sha256"),
        format!("{}  {base}.tar.gz\n", sha256_hex(&bytes)),
    );
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--version", "v0.2.1"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "0.2.1")
    );
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        legacy_generator()
    );

    let exe = install(&t.path().join("strict"));
    let before = std::fs::read(&exe).unwrap();
    publish(&server, t.path(), "v0.3.0", Gen::Legacy);
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--version", "v0.3.0"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("the downloaded tla-gpu-gen reports"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

/// Only a release without SHA256SUMS.txt falls back to the archive's own .sha256; a server
/// refusing it (here HTTP 403) stops the upgrade before the archive is fetched
#[cfg(unix)]
#[test]
fn checksums_refused_by_the_server_stop_the_upgrade() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();
    server.latest("v99.0.0");
    let bytes = publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let base = format!("warpspec-v99.0.0-{}", triple());
    server.put(
        &format!("/download/v99.0.0/{base}.sha256"),
        format!("{}  {base}.tar.gz\n", sha256_hex(&bytes)),
    );
    server.fail("/download/v99.0.0/SHA256SUMS.txt", 403);
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("SHA256SUMS.txt"),
        "{}",
        text(&out)
    );
    assert!(!server.requested(".sha256"), "fell back to the sidecar");
    assert!(!server.requested(".tar.gz"), "fetched the archive");
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

#[cfg(unix)]
#[test]
fn legacy_generator_is_kept_unless_asked() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    // the release after the fold ships warpspec alone
    publish(&server, t.path(), "v99.0.0", Gen::Omitted);

    let bin = t.path().join("kept");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "legacy generator");
    // --yes skips the confirmation but never removes the generator
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        "legacy generator"
    );
    assert!(String::from_utf8_lossy(&out.stderr).contains("--remove-legacy-gen"));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_builtin("99.0.0")
    );

    let bin = t.path().join("removed");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "legacy generator");
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(!bin.join("tla-gpu-gen").exists());
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_builtin("99.0.0")
    );
}

/// While a release still ships tla-gpu-gen, warpspec runs it, so the flag never removes it
#[cfg(unix)]
#[test]
fn shipped_generator_is_never_removed() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let bin = t.path().join("bin");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "old generator");
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        fake_binary("tla-gpu-gen", "99.0.0")
    );
}

#[cfg(unix)]
#[test]
fn package_manager_installs_get_their_own_command() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);

    // the commands name canonical paths, which hold no character a shell needs quoted here
    let root = std::fs::canonicalize(t.path()).unwrap();
    let git = "--git https://github.com/praveenperera/warpspec warpspec tla-gpu-gen";
    std::fs::create_dir_all(t.path().join("app")).unwrap();
    std::fs::write(t.path().join("app/package.json"), "{}").unwrap();
    // `npm install -g` links prefix/bin/warpspec into the package it installed
    let global = t.path().join("npm-prefix");
    std::fs::create_dir_all(global.join("lib/node_modules/warpspec/bin")).unwrap();
    std::fs::create_dir_all(global.join("bin")).unwrap();
    std::fs::write(global.join("lib/node_modules/warpspec/bin/warpspec.js"), "").unwrap();
    std::os::unix::fs::symlink(
        "../lib/node_modules/warpspec/bin/warpspec.js",
        global.join("bin/warpspec"),
    )
    .unwrap();
    let cases = [
        (
            t.path().join("Cellar/warpspec/0.2.1/bin"),
            "brew upgrade warpspec".to_owned(),
        ),
        (
            t.path().join(".cargo/bin"),
            format!(
                "cargo install --locked --force --root {} {git}",
                root.join(".cargo").display()
            ),
        ),
        (
            t.path()
                .join("npm-prefix/lib/node_modules/@warpspec/linux-x64-gnu"),
            format!(
                "npm install -g --prefix {} warpspec@latest",
                root.join("npm-prefix").display()
            ),
        ),
        (
            t.path().join("bare/node_modules/@warpspec/linux-x64-gnu"),
            format!(
                "npm --prefix {} install --no-save --package-lock=false warpspec@latest",
                root.join("bare").display()
            ),
        ),
        (
            t.path()
                .join("nix/store/0123456789abcdfghijklmnpqrsvwxyz-warpspec-0.2.1/bin"),
            "the Nix profile or configuration that installed it".to_owned(),
        ),
        (
            t.path().join("app/node_modules/@warpspec/linux-x64-gnu"),
            format!(
                "npm --prefix {} install warpspec@latest",
                root.join("app").display()
            ),
        ),
    ];
    for (dir, command) in cases {
        let exe = install(&dir);
        let before = std::fs::read(&exe).unwrap();
        let out = upgrade(&server, &exe, t.path(), &["--yes"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!("upgrade it with: {command}")),
            "{}",
            text(&out)
        );
        assert_eq!(std::fs::read(&exe).unwrap(), before);

        let out = upgrade(&server, &exe, t.path(), &["--check"]);
        assert!(out.status.success(), "{}", text(&out));
        let want = format!("upgrade with: {command}");
        assert!(
            String::from_utf8_lossy(&out.stdout)
                .lines()
                .any(|l| l == want),
            "{}",
            text(&out)
        );
    }

    // a symlink into the Cellar, as brew links bin/warpspec, is judged by its target
    let link_dir = t.path().join("linked-bin");
    std::fs::create_dir_all(&link_dir).unwrap();
    let link = link_dir.join("warpspec");
    std::os::unix::fs::symlink(t.path().join("Cellar/warpspec/0.2.1/bin/warpspec"), &link).unwrap();
    let out = upgrade(&server, &link, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stderr).contains("brew upgrade warpspec"));
    assert!(
        std::fs::symlink_metadata(&link)
            .unwrap()
            .file_type()
            .is_symlink()
    );

    // --force replaces a cargo install, never a Homebrew one
    let exe = t.path().join(".cargo/bin/warpspec");
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--force"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );
    let out = upgrade(&server, &link, t.path(), &["--yes", "--force"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let nix = t
        .path()
        .join("nix/store/0123456789abcdfghijklmnpqrsvwxyz-warpspec-0.2.1/bin/warpspec");
    let before = std::fs::read(&nix).unwrap();
    let out = upgrade(&server, &nix, t.path(), &["--yes", "--force"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("is managed by Nix"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&nix).unwrap(), before);
}

/// `--remove-legacy-gen` on an install at the latest release asks the installed warpspec, not
/// the release: this build runs tla-gpu-gen, so a same-version release with a built-in
/// generator never takes it away, and the install still checks a spec
#[cfg(unix)]
#[test]
fn legacy_cleanup_keeps_a_generator_the_install_runs() {
    let server = Server::start();
    let t = tmp();
    let tag = format!("v{INSTALLED}");
    server.latest(&tag);
    publish(&server, t.path(), &tag, Gen::Omitted);
    let bin = t.path().join("bin");
    let exe = install_alone(&bin);
    let before = std::fs::read(&exe).unwrap();
    std::fs::copy(harness::generator(), bin.join("tla-gpu-gen")).unwrap();

    let out = upgrade(&server, &exe, t.path(), &["--remove-legacy-gen"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("the installed warpspec runs it"),
        "{}",
        text(&out)
    );
    assert!(bin.join("tla-gpu-gen").is_file());
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    check_lock(&exe, t.path());
}

/// A tla-gpu-gen entry that is a link is refused before anything changes, never read as a
/// release without a generator that `--remove-legacy-gen` may act on
#[cfg(unix)]
#[test]
fn linked_generator_entry_is_refused() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Link);
    let bin = t.path().join("bin");
    let exe = install(&bin);
    let before = std::fs::read(&exe).unwrap();
    write_exe(&bin.join("tla-gpu-gen"), "old generator");

    let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("tla-gpu-gen is not a regular file"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        "old generator"
    );
}

/// A tag with build metadata names no release asset, so it is refused rather than fetched as
/// the release without it
#[cfg(unix)]
#[test]
fn tag_with_build_metadata_is_refused() {
    let server = Server::start();
    let t = tmp();
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();
    let out = upgrade(
        &server,
        &exe,
        t.path(),
        &["--yes", "--version", "v99.0.0+build.1"],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stderr).contains("is not a version"));
    assert!(!server.requested(".tar.gz"));
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

/// `--check --version` names a release only once GitHub has it
#[cfg(unix)]
#[test]
fn check_of_an_unpublished_tag_fails() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    server.release("v99.0.0");
    let out = upgrade(
        &server,
        &exe,
        t.path(),
        &["--check", "--version", "v99.0.0"],
    );
    assert!(out.status.success(), "{}", text(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("warpspec v99.0.0 is available"),
        "{}",
        text(&out)
    );
    // the command repeats the tag, which a bare upgrade would not look up
    assert!(
        stdout
            .lines()
            .any(|l| l == "upgrade with: warpspec upgrade --version v99.0.0"),
        "{}",
        text(&out)
    );

    let out = upgrade(
        &server,
        &exe,
        t.path(),
        &["--check", "--version", "v999999.0.0"],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("no release v999999.0.0"),
        "{}",
        text(&out)
    );
    assert!(out.stdout.is_empty(), "{}", text(&out));
}

/// A `cargo install --root` (or `CARGO_INSTALL_ROOT`) install is cargo's, as its records say,
/// and is replaced only with `--force`
#[cfg(unix)]
#[test]
fn custom_cargo_roots_are_cargos() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);

    // the records `cargo install --root` writes beside bin/
    let root = t.path().join("tools");
    let exe = install(&root.join("bin"));
    std::fs::write(
        root.join(".crates2.json"),
        r#"{"installs":{"warpspec 0.2.1 (git+https://github.com/praveenperera/warpspec)":{"bins":["tla-gpu-gen","warpspec"]}}}"#,
    )
    .unwrap();
    let before = std::fs::read(&exe).unwrap();
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    // the printed command names this root, which a bare `cargo install` would not reach
    let want = format!(
        "upgrade it with: cargo install --locked --force --root {} --git https://github.com/praveenperera/warpspec warpspec tla-gpu-gen",
        std::fs::canonicalize(&root).unwrap().display()
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(&want),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--force"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );

    // another package's records that mention warpspec only as a feature
    let root = t.path().join("other-tools");
    let exe = install(&root.join("bin"));
    std::fs::write(
        root.join(".crates2.json"),
        r#"{"installs":{"other 1.0.0 (path+file:///src/other)":{"bins":["other"],"features":["warpspec"]}}}"#,
    )
    .unwrap();
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );

    // a root whose bin/ links to the real directory is named as cargo knows it, whether
    // CARGO_INSTALL_ROOT names it or the binary is started through the link
    let exe = install(&t.path().join("shared/bin"));
    let linked = t.path().join("linked-tools");
    std::fs::create_dir_all(&linked).unwrap();
    std::os::unix::fs::symlink(exe.parent().unwrap(), linked.join("bin")).unwrap();
    std::fs::write(
        linked.join(".crates.toml"),
        "[v1]\n\"warpspec 0.2.1\" = [\"warpspec\"]\n",
    )
    .unwrap();
    let before = std::fs::read(&exe).unwrap();
    let want = format!("--root {} --git", linked.display());
    let out = upgrade_cmd(&server, &exe, t.path(), &["--yes"])
        .env("CARGO_INSTALL_ROOT", &linked)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(&want),
        "{}",
        text(&out)
    );
    let out = upgrade(&server, &linked.join("bin/warpspec"), t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(&want),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);

    // invoking the same symlinked bin/ by bare name through PATH must also detect Cargo
    let path_env = match std::env::var_os("PATH") {
        Some(existing) => std::env::join_paths(
            std::iter::once(linked.join("bin")).chain(std::env::split_paths(&existing)),
        )
        .unwrap(),
        None => std::env::join_paths([linked.join("bin")]).unwrap(),
    };
    let out = upgrade_cmd(&server, Path::new("warpspec"), t.path(), &["--yes"])
        .env("PATH", &path_env)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("managed by cargo"), "{}", text(&out));
    assert!(stderr.contains(&want), "{}", text(&out));
    assert_eq!(std::fs::read(&exe).unwrap(), before);

    // CARGO_INSTALL_ROOT with no records yet
    let root = t.path().join("env-root");
    let exe = install(&root.join("bin"));
    let before = std::fs::read(&exe).unwrap();
    let out = upgrade_cmd(&server, &exe, t.path(), &["--yes"])
        .env("CARGO_INSTALL_ROOT", &root)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    let out = upgrade_cmd(&server, &exe, t.path(), &["--yes", "--force"])
        .env("CARGO_INSTALL_ROOT", &root)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );
}

/// A hoisted npm workspace install names the workspace member depending on warpspec, or gives
/// `--workspace=<member>` guidance when multiple members depend on it
#[cfg(unix)]
#[test]
fn hoisted_npm_workspace_upgrade_names_member() {
    let server = Server::start();
    let t = tmp();
    let ws = t.path().join("workspace");
    let exe = install(&ws.join("node_modules/@warpspec/linux-x64-gnu"));
    let before = std::fs::read(&exe).unwrap();
    std::fs::create_dir_all(ws.join("packages/tool")).unwrap();
    std::fs::write(
        ws.join("package.json"),
        r#"{"private":true,"workspaces":["packages/*"]}"#,
    )
    .unwrap();
    std::fs::write(
        ws.join("packages/tool/package.json"),
        r#"{"name":"tool","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();

    let out = upgrade(&server, &exe, t.path(), &["--version", "v0.1.0"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let stderr = String::from_utf8_lossy(&out.stderr);
    let ws_canon = std::fs::canonicalize(&ws).unwrap();
    assert!(
        stderr.contains(&format!(
            "npm --prefix {} install --workspace=tool warpspec@0.1.0",
            ws_canon.display()
        )),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);

    std::fs::create_dir_all(ws.join("packages/other")).unwrap();
    std::fs::write(
        ws.join("packages/other/package.json"),
        r#"{"name":"other","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let out = upgrade(&server, &exe, t.path(), &["--version", "v0.1.0"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(&format!(
            "npm --prefix {} install --workspace=<member> warpspec@0.1.0 (members: other, tool)",
            ws_canon.display()
        )),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

/// A release must bring a generator that runs, unless its warpspec has one built in; either
/// failure stops before anything is replaced, so a working install never loses its generator
#[cfg(unix)]
#[test]
fn release_without_a_working_generator_is_refused() {
    for (generator, message) in [
        (Gen::Missing, "but its warpspec still needs one"),
        (Gen::Broken, "the downloaded tla-gpu-gen reports"),
    ] {
        let server = Server::start();
        let t = tmp();
        server.latest("v99.0.0");
        publish(&server, t.path(), "v99.0.0", generator);
        let bin = t.path().join("bin");
        let exe = install(&bin);
        let before = std::fs::read(&exe).unwrap();
        write_exe(&bin.join("tla-gpu-gen"), "old generator");
        let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(message),
            "{}",
            text(&out)
        );
        assert_eq!(std::fs::read(&exe).unwrap(), before);
        assert_eq!(
            std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
            "old generator"
        );
    }
}

/// An upgrade waits for another holding the install's lock before it replaces anything
#[cfg(unix)]
#[test]
fn upgrade_waits_for_the_install_lock() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let bin = t.path().join("bin");
    let exe = install(&bin);
    let before = std::fs::read(&exe).unwrap();
    let held = std::fs::File::create(bin.join(".warpspec-upgrade.lock")).unwrap();
    held.lock().unwrap();

    let mut child = upgrade_cmd(&server, &exe, t.path(), &["--yes"])
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    // long enough to download and stage; the swap must still wait
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    while !server.requested(".tar.gz") && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    std::thread::sleep(std::time::Duration::from_millis(500));
    assert!(
        child.try_wait().unwrap().is_none(),
        "the upgrade did not wait"
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);

    drop(held);
    assert!(child.wait().unwrap().success());
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );
}

/// A bare upgrade that finds a newer release installed while it waited for the lock leaves it
/// in place, as it would had that release been installed before it started
#[cfg(unix)]
#[test]
fn bare_upgrade_never_replaces_a_newer_concurrent_install() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let bin = t.path().join("bin");
    let exe = install(&bin);
    let held = std::fs::File::create(bin.join(".warpspec-upgrade.lock")).unwrap();
    held.lock().unwrap();

    let child = upgrade_cmd(&server, &exe, t.path(), &["--yes"])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    while !server.requested(".tar.gz") && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    assert!(server.requested(".tar.gz"), "the upgrade never downloaded");
    // another upgrade installs a newer pair while this one holds its stale decision; renamed
    // into place, as an upgrade does, so the running binary is never written through
    let newer = [
        ("warpspec", fake_binary("warpspec", "100.0.0")),
        ("tla-gpu-gen", fake_binary("tla-gpu-gen", "100.0.0")),
    ];
    for (name, text) in &newer {
        let staged = bin.join(format!(".{name}.newer"));
        write_exe(&staged, text);
        std::fs::rename(&staged, bin.join(name)).unwrap();
    }
    drop(held);

    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("warpspec 100.0.0 is up to date"),
        "{}",
        text(&out)
    );
    for (name, text) in &newer {
        assert_eq!(&std::fs::read_to_string(bin.join(name)).unwrap(), text);
    }
}

/// Under a group-writable umask the scratch directory holding the release files is still
/// private to the user, from the checksum download on
#[cfg(unix)]
#[test]
fn scratch_stays_private_under_a_group_umask() {
    let server = Server::start();
    let t = tmp();
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let temp = t.path().join("tmp");
    std::fs::create_dir(&temp).unwrap();
    std::fs::set_permissions(&temp, std::fs::Permissions::from_mode(0o700)).unwrap();
    let seen: Arc<Mutex<Vec<(String, u32)>>> = Arc::default();
    let (record, dir) = (seen.clone(), temp.clone());
    server.on_request(move |path| {
        if path.ends_with("SHA256SUMS.txt") || path.ends_with(".tar.gz") {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let meta = entry.unwrap().metadata().unwrap();
                record
                    .lock()
                    .unwrap()
                    .push((path.to_owned(), meta.permissions().mode() & 0o777));
            }
        }
    });
    let exe = install(&t.path().join("bin"));
    let inner = upgrade_cmd(&server, &exe, t.path(), &["--yes", "--version", "v99.0.0"]);
    let mut cmd = Command::new("sh");
    cmd.arg("-c")
        .arg("umask 002 && exec \"$@\"")
        .arg("sh")
        .arg(inner.get_program())
        .args(inner.get_args())
        .env("TMPDIR", &temp);
    for (key, value) in inner.get_envs() {
        match value {
            Some(v) => cmd.env(key, v),
            None => cmd.env_remove(key),
        };
    }
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 2, "{seen:?}");
    for (path, mode) in seen.iter() {
        assert_eq!(*mode, 0o700, "scratch mode at {path}");
    }
}

/// The release as release.yml packs it, with the real warpspec and tla-gpu-gen: the upgrade
/// stages and swaps both (the .zip on Windows) and the installed pair then checks a spec
#[test]
fn real_release_installs_a_working_pair() {
    let server = Server::start();
    let t = tmp();
    let tag = format!("v{INSTALLED}");
    let stage = t.path().join("stage");
    std::fs::create_dir_all(&stage).unwrap();
    let bin_name = format!("warpspec{EXE}");
    let gen_name = format!("tla-gpu-gen{EXE}");
    std::fs::copy(env!("CARGO_BIN_EXE_warpspec"), stage.join(&bin_name)).unwrap();
    std::fs::copy(harness::generator(), stage.join(&gen_name)).unwrap();
    let archive = t.path().join(archive_name(&tag));
    pack(&archive, &stage, &[&bin_name, &gen_name]);
    serve(&server, &tag, &archive);

    let bin = t.path().join("bin");
    let exe = install(&bin);
    // a generator that cannot run, so only the upgrade makes the install work
    std::fs::write(bin.join(&gen_name), "not a generator").unwrap();
    // the user's own backups, which the swap (Windows' included) must never take
    let backups = [format!("{bin_name}.old"), format!("{gen_name}.old")];
    for b in &backups {
        std::fs::write(bin.join(b), format!("user's {b}")).unwrap();
    }
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--version", &tag]);
    assert!(out.status.success(), "{}", text(&out));
    for b in &backups {
        assert_eq!(
            std::fs::read_to_string(bin.join(b)).unwrap(),
            format!("user's {b}")
        );
    }
    assert_eq!(
        std::fs::read(bin.join(&gen_name)).unwrap(),
        std::fs::read(harness::generator()).unwrap()
    );

    check_lock(&exe, t.path());
}

/// The model the Homebrew formula's `test do` block checks, taken from the template: its
/// heredoc and its cfg string. It must pass `warpspec check`, as `brew test` runs it
#[test]
fn homebrew_formula_model_checks() {
    let formula =
        std::fs::read_to_string(harness::repo().join("packaging/homebrew/warpspec.rb.in")).unwrap();
    let mut lines = formula.lines();
    lines
        .by_ref()
        .find(|l| {
            l.trim_end()
                .ends_with("(testpath/\"Lock.tla\").write <<~TLA")
        })
        .expect("the formula writes Lock.tla from a heredoc");
    let body: Vec<&str> = lines.by_ref().take_while(|l| l.trim() != "TLA").collect();
    // <<~ strips the common indentation
    let indent = body
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap();
    let spec: String = body
        .iter()
        .map(|l| format!("{}\n", &l[indent.min(l.len())..]))
        .collect();
    let cfg = lines
        .find_map(|l| l.trim().strip_prefix("(testpath/\"Lock.cfg\").write \""))
        .and_then(|l| l.strip_suffix('"'))
        .expect("the formula writes Lock.cfg from a string")
        .replace("\\n", "\n");

    let t = tmp();
    std::fs::write(t.path().join("Lock.tla"), spec).unwrap();
    std::fs::write(t.path().join("Lock.cfg"), cfg).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["check", "Lock.tla", "--cpu", "--json", "--cache-dir"])
        .arg(harness::cache_dir())
        .current_dir(t.path())
        .env("WARPSPEC_GEN", harness::generator())
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["result"], "ok", "{}", text(&out));
    assert_eq!(report["stats"]["distinct"], 2, "{}", text(&out));
    assert_eq!(report["stats"]["generated"], 3, "{}", text(&out));
}

/// Checks the skill's Lock example with the warpspec at `exe`, which must find its generator
/// beside it, and asserts TLC's result
fn check_lock(exe: &Path, work: &Path) {
    let specs = work.join("specs");
    std::fs::create_dir_all(&specs).unwrap();
    for f in ["Lock.tla", "Lock.cfg"] {
        std::fs::copy(
            harness::repo().join("skills/warpspec/examples").join(f),
            specs.join(f),
        )
        .unwrap();
    }
    let out = Command::new(exe)
        .args(["check", "Lock.tla", "--cpu", "--json", "--cache-dir"])
        .arg(harness::cache_dir())
        .current_dir(&specs)
        .env_remove("WARPSPEC_GEN")
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["result"], "ok", "{}", text(&out));
    assert_eq!(report["stats"]["distinct"], 20, "{}", text(&out));
}

/// A stand-in for the installed tla-gpu-gen that runs the real one, then, the first time only,
/// waits after it for the test to say go on, so the test can act between a check's generation
/// and the evaluations after its search
#[cfg(unix)]
const PAUSING_GENERATOR: &str = r#"#!/bin/sh
"$TEST_REAL_GEN" "$@"
status=$?
if [ ! -e "$TEST_PAUSE/ready" ]; then
  touch "$TEST_PAUSE/ready"
  while [ ! -e "$TEST_PAUSE/resume" ]; do sleep 0.05; done
fi
exit "$status"
"#;

/// `warpspec check` of the ALIAS spec that reads TLCExt's Trace, with the generator at `gen`
/// (beside `exe`, or through WARPSPEC_GEN when `env_gen`) pausing in `pause` after generating
#[cfg(unix)]
fn paused_alias_check(
    exe: &Path,
    gen_path: &Path,
    env_gen: bool,
    pause: &Path,
    backend: &str,
) -> std::process::Child {
    std::fs::create_dir_all(pause).unwrap();
    let spec = harness::repo().join("cli/tests/specs/AliasTraceLen.tla");
    let mut cmd = Command::new(exe);
    cmd.arg("check")
        .arg(&spec)
        .args(["--cpu", "--cpu-backend", backend, "--json", "--cache-dir"])
        .arg(harness::cache_dir())
        .env("TEST_REAL_GEN", harness::generator())
        .env("TEST_PAUSE", pause)
        .env_remove("WARPSPEC_GEN")
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    if env_gen {
        cmd.env("WARPSPEC_GEN", gen_path);
    }
    let mut child = cmd.spawn().unwrap();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
    while !pause.join("ready").exists() {
        assert!(
            child.try_wait().unwrap().is_none(),
            "the check ended before its generation"
        );
        assert!(
            std::time::Instant::now() < deadline,
            "the generator did not pause"
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    child
}

/// The check's ALIAS trace is TLC's, over all three states, with Trace's length and head
#[cfg(unix)]
fn assert_tlc_alias_trace(out: &Output) {
    assert_eq!(out.status.code(), Some(12), "{}", text(out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["violation"]["property"], "Small", "{}", text(out));
    assert_eq!(
        report["alias"]["error"],
        serde_json::Value::Null,
        "{}",
        text(out)
    );
    let vars: Vec<_> = report["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["vars"].clone())
        .collect();
    assert_eq!(
        vars,
        [
            serde_json::json!({"first": 0, "len": 1, "x": 0}),
            serde_json::json!({"first": 0, "len": 2, "x": 1}),
            serde_json::json!({"first": 0, "len": 3, "x": 2}),
        ],
        "{}",
        text(out)
    );
}

/// A check keeps the generator it started with until its last evaluation: an upgrade that
/// starts once the model is generated waits for the check, whose ALIAS trace stays TLC's on
/// both CPU backends, and then installs the release. A generator replaced where no upgrade
/// lock covers it stops the check with an error and no trace
#[cfg(unix)]
#[test]
fn upgrade_during_a_check_never_changes_its_trace() {
    let server = Server::start();
    let t = tmp();
    server.release("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    // the runners both backends build, compiled before any check is timed
    for backend in ["jit", "rustc"] {
        let warm = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("check")
            .arg(harness::repo().join("cli/tests/specs/AliasTraceLen.tla"))
            .args(["--cpu", "--cpu-backend", backend, "--json", "--cache-dir"])
            .arg(harness::cache_dir())
            .env("WARPSPEC_GEN", harness::generator())
            .output()
            .unwrap();
        assert_tlc_alias_trace(&warm);
    }

    for backend in ["jit", "rustc"] {
        let bin = t.path().join(format!("bin-{backend}"));
        let exe = install_alone(&bin);
        let gen_path = bin.join("tla-gpu-gen");
        write_exe(&gen_path, PAUSING_GENERATOR);
        let pause = t.path().join(format!("pause-{backend}"));
        let check = paused_alias_check(&exe, &gen_path, false, &pause, backend);

        let mut upgrade = upgrade_cmd(&server, &exe, t.path(), &["--yes", "--version", "v99.0.0"])
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while !server.requested(".tar.gz") && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        std::thread::sleep(std::time::Duration::from_millis(500));
        assert!(
            upgrade.try_wait().unwrap().is_none(),
            "the upgrade did not wait for the check"
        );
        assert_eq!(
            std::fs::read_to_string(&gen_path).unwrap(),
            PAUSING_GENERATOR
        );

        std::fs::write(pause.join("resume"), "").unwrap();
        let out = check.wait_with_output().unwrap();
        assert_tlc_alias_trace(&out);
        let upgraded = upgrade.wait_with_output().unwrap();
        assert!(upgraded.status.success(), "{}", text(&upgraded));
        assert!(
            String::from_utf8_lossy(&upgraded.stderr).contains("waiting for running checks"),
            "{}",
            text(&upgraded)
        );
        assert_eq!(
            std::fs::read_to_string(&gen_path).unwrap(),
            fake_binary("tla-gpu-gen", "99.0.0")
        );

        // WARPSPEC_GEN in a directory no upgrade locks, replaced by a copy after generating
        let external = t.path().join(format!("external-{backend}"));
        std::fs::create_dir_all(&external).unwrap();
        let gen_path = external.join("tla-gpu-gen");
        write_exe(&gen_path, PAUSING_GENERATOR);
        let pause = t.path().join(format!("pause-external-{backend}"));
        let check = paused_alias_check(
            env!("CARGO_BIN_EXE_warpspec").as_ref(),
            &gen_path,
            true,
            &pause,
            backend,
        );
        let replacement = external.join("replacement");
        write_exe(&replacement, PAUSING_GENERATOR);
        std::fs::rename(&replacement, &gen_path).unwrap();
        std::fs::write(pause.join("resume"), "").unwrap();
        let out = check.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["trace"], serde_json::Value::Null, "{}", text(&out));
        assert!(
            report.to_string().contains("changed while the check ran"),
            "{}",
            text(&out)
        );
    }
}

/// A stable `WARPSPEC_GEN` launcher whose underlying generator binary is swapped between model
/// generation and ALIAS evaluation stops cleanly (exit 1, no trace) on both CPU backends
#[cfg(unix)]
#[test]
fn launcher_swapped_underlying_generator_stops_check_cleanly() {
    let t = tmp();
    let spec = harness::repo().join("cli/tests/specs/AliasTraceLen.tla");
    let alternate = t.path().join("AliasTraceLen.tla");
    std::fs::write(
        &alternate,
        std::fs::read_to_string(&spec)
            .unwrap()
            .replace("Len(Trace)", "Len(Trace) + 100"),
    )
    .unwrap();
    let real_gen = harness::generator();

    for backend in ["jit", "rustc"] {
        let work = t.path().join(format!("work-{backend}"));
        let bindir = work.join("bin");
        std::fs::create_dir_all(&bindir).unwrap();
        let exe = install_alone(&bindir);
        let gen_path = bindir.join("tla-gpu-gen");
        std::fs::copy(real_gen, &gen_path).unwrap();

        let ready = work.join("ready");
        let resume = work.join("resume");
        let launcher = work.join("launcher");
        write_exe(
            &launcher,
            &format!(
                "#!/bin/sh\n\
                 \"{}\" \"$@\"\n\
                 result=$?\n\
                 if [ ! -e \"{}\" ]; then\n\
                   : > \"{}\"\n\
                   while [ ! -e \"{}\" ]; do sleep 0.02; done\n\
                 fi\n\
                 exit \"$result\"\n",
                gen_path.display(),
                ready.display(),
                ready.display(),
                resume.display(),
            ),
        );

        let check = Command::new(&exe)
            .arg("check")
            .arg(&spec)
            .args([
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ])
            .args(["--cache-dir"])
            .arg(harness::cache_dir())
            .env("WARPSPEC_GEN", &launcher)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();

        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
        while !ready.exists() && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        assert!(ready.exists(), "launcher did not reach pause on {backend}");

        // swap the underlying generator in `bindir` while the launcher file itself is untouched
        let replacement = work.join("replacement-gen");
        write_exe(
            &replacement,
            &format!(
                "#!/bin/sh\n\
                 case \" $* \" in\n\
                   *\" --eval-alias \"*) shift; set -- \"{}\" \"$@\" ;;\n\
                 esac\n\
                 exec \"{}\" \"$@\"\n",
                alternate.display(),
                real_gen.display(),
            ),
        );
        std::fs::rename(&replacement, &gen_path).unwrap();
        std::fs::write(&resume, "").unwrap();

        let out = check.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{backend}: {}", text(&out));
        let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["trace"], serde_json::Value::Null, "{}", text(&out));
        assert!(
            report.to_string().contains("changed while the check ran"),
            "{}",
            text(&out)
        );
    }
}

/// A sibling CLI that starts while an upgrade holds the install lock and replaces both binaries
/// stops cleanly after acquiring the lock instead of running the new generator
#[cfg(unix)]
#[test]
fn sibling_cli_replaced_before_lock_acquired_stops_cleanly() {
    let t = tmp();
    let bindir = t.path().join("bin");
    std::fs::create_dir_all(&bindir).unwrap();
    let exe = install_alone(&bindir);
    let gen_path = bindir.join("tla-gpu-gen");
    std::fs::copy(harness::generator(), &gen_path).unwrap();

    // hold the exclusive upgrade lock before launching the old sibling CLI
    let lock_path = bindir.join(".warpspec-upgrade.lock");
    let lock_file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)
        .unwrap();
    lock_file.lock().unwrap();

    let mut check = Command::new(&exe)
        .arg("check")
        .arg(harness::repo().join("cli/tests/specs/AliasTraceLen.tla"))
        .args(["--cpu", "--cpu-backend", "jit", "--threads", "1", "--json"])
        .args(["--cache-dir"])
        .arg(harness::cache_dir())
        .env_remove("WARPSPEC_GEN")
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();

    // give the child time to block on the shared upgrade lock
    std::thread::sleep(std::time::Duration::from_millis(250));
    assert!(
        check.try_wait().unwrap().is_none(),
        "sibling CLI did not wait on the upgrade lock"
    );

    // replace both binaries in `bindir` while holding the exclusive lock, then release it
    let new_gen = bindir.join("tla-gpu-gen.new");
    std::fs::copy(harness::generator(), &new_gen).unwrap();
    std::fs::rename(&new_gen, &gen_path).unwrap();
    let new_cli = bindir.join("warpspec.new");
    std::fs::copy(env!("CARGO_BIN_EXE_warpspec"), &new_cli).unwrap();
    std::fs::rename(&new_cli, &exe).unwrap();
    drop(lock_file);

    let out = check.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["trace"], serde_json::Value::Null, "{}", text(&out));
    assert!(
        report
            .to_string()
            .contains("was replaced before this check acquired the upgrade lock"),
        "{}",
        text(&out)
    );
}

/// A generator reinstalled with the same bytes (a new inode and times) still answers a check
/// whose model it finds in the cache: the cache key names the generator by its bytes, and the
/// running file's identity is held only within one check, so the warm retry's ALIAS trace is
/// the cold run's on both CPU backends
#[cfg(unix)]
#[test]
fn byte_identical_reinstall_keeps_warm_alias_checks() {
    let t = tmp();
    let spec = harness::repo().join("cli/tests/specs/AliasTraceLen.tla");
    for backend in ["jit", "rustc"] {
        let work = t.path().join(format!("work-{backend}"));
        let bindir = work.join("bin");
        let exe = install_alone(&bindir);
        let gen_path = bindir.join(format!("tla-gpu-gen{EXE}"));
        std::fs::copy(harness::generator(), &gen_path).unwrap();
        let cache = work.join("cache");
        let check = || {
            let out = Command::new(&exe)
                .arg("check")
                .arg(&spec)
                .args(["--cpu", "--cpu-backend", backend, "--threads", "1"])
                .args(["--json", "--cache-dir"])
                .arg(&cache)
                .env_remove("WARPSPEC_GEN")
                .output()
                .unwrap();
            let report: serde_json::Value = serde_json::from_slice(&out.stdout)
                .unwrap_or_else(|e| panic!("{backend}: {e}: {}", text(&out)));
            (out, report)
        };
        let (cold_out, cold) = check();
        assert_eq!(
            cold_out.status.code(),
            Some(12),
            "{backend}: {}",
            text(&cold_out)
        );
        assert_eq!(cold["result"], "violation", "{backend}: {cold}");
        assert_ne!(cold["alias"], serde_json::Value::Null, "{backend}: {cold}");

        // reinstall the same bytes through a rename, as an installer does
        let staged = bindir.join("tla-gpu-gen.new");
        std::fs::copy(harness::generator(), &staged).unwrap();
        std::fs::rename(&staged, &gen_path).unwrap();

        for attempt in 0..2 {
            let (out, warm) = check();
            assert_eq!(
                out.status.code(),
                Some(12),
                "{backend} retry {attempt}: {}",
                text(&out)
            );
            assert_eq!(warm["cache"]["hit"], true, "{backend}: {warm}");
            for field in ["result", "trace", "alias"] {
                assert_eq!(warm[field], cold[field], "{backend} {field}: {warm}");
            }
        }
    }
}

/// Auto-widening generates each wider layout with the generator the narrow one came from, so
/// a `WARPSPEC_GEN` launcher that runs another generator binary for the wider layout stops
/// the check (exit 1, no verdict or trace) on both CPU backends, and one that runs the same
/// binary for both widens to TLC's count
#[cfg(unix)]
#[test]
fn widening_never_switches_generators() {
    let t = tmp();
    let specs = harness::repo().join("cli/tests/specs");
    let gen_a = t.path().join("gen-a");
    let gen_b = t.path().join("gen-b");
    std::fs::copy(harness::generator(), &gen_a).unwrap();
    std::fs::copy(harness::generator(), &gen_b).unwrap();
    // the wider layout's generator reads a spec that counts to 64 rather than 100
    let alternate = t.path().join("alternate");
    std::fs::create_dir_all(&alternate).unwrap();
    let original = std::fs::read_to_string(specs.join("WidenCount.tla")).unwrap();
    let edited = original.replace("x < 100", "x < 64");
    assert_ne!(edited, original, "WidenCount counts to 100");
    std::fs::write(alternate.join("WidenCount.tla"), edited).unwrap();
    std::fs::copy(
        specs.join("WidenCount.cfg"),
        alternate.join("WidenCount.cfg"),
    )
    .unwrap();

    for (wide, code) in [(&gen_b, 1), (&gen_a, 0)] {
        let launcher = t.path().join("launcher");
        let wide_args = if wide == &gen_b {
            format!(
                "shift 2; exec \"{}\" \"{}\" \"{}\" \"$@\"",
                wide.display(),
                alternate.join("WidenCount.tla").display(),
                alternate.join("WidenCount.cfg").display()
            )
        } else {
            format!("exec \"{}\" \"$@\"", wide.display())
        };
        write_exe(
            &launcher,
            &format!(
                "#!/bin/sh\n\
                 case \" $* \" in\n\
                   *' --int-bits 10 '*) {wide_args} ;;\n\
                   *) exec \"{}\" \"$@\" ;;\n\
                 esac\n",
                gen_a.display()
            ),
        );
        for backend in ["jit", "rustc"] {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("check")
                .arg(specs.join("WidenCount.tla"))
                .args(["--cpu", "--cpu-backend", backend, "--threads", "1"])
                .args(["--json", "--cache-dir"])
                .arg(t.path().join("cache"))
                .env("WARPSPEC_GEN", &launcher)
                .output()
                .unwrap();
            let what = format!("{backend} wide={}: {}", wide.display(), text(&out));
            assert_eq!(out.status.code(), Some(code), "{what}");
            let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            if code == 0 {
                assert_eq!(report["result"], "ok", "{what}");
                assert_eq!(report["stats"]["distinct"], 101, "{what}");
            } else {
                assert_eq!(report["result"], "stopped", "{what}");
                assert_eq!(report["trace"], serde_json::Value::Null, "{what}");
                assert!(
                    report.to_string().contains("changed while the check ran"),
                    "{what}"
                );
            }
        }
    }
}
