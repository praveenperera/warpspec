//! `warpspec upgrade` against a release served from a local HTTP server: a copy of the built
//! warpspec runs from a temporary install directory, so the upgrade replaces the copy, never
//! the binary cargo built. The fake releases are shell scripts, so most tests run on Unix; the
//! real release test runs everywhere, Windows' .zip included
// the server's lookups and request log serve the Unix tests
#![cfg_attr(not(unix), allow(dead_code))]

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Output, Stdio};
use std::sync::{Arc, Mutex, RwLock};

use sha2::{Digest, Sha256};

#[path = "support/harness.rs"]
mod harness;

const EXE: &str = std::env::consts::EXE_SUFFIX;

/// The installed version, which every test compares the served release with
const INSTALLED: &str = env!("CARGO_PKG_VERSION");

// a fork can inherit a writable executable descriptor from another test and
// cause ETXTBSY until exec closes it. Only exclude writes during spawn
static EXEC_WRITE_LOCK: RwLock<()> = RwLock::new(());

fn copy_exe(path: &Path) {
    let _guard = EXEC_WRITE_LOCK.write().unwrap();
    std::fs::copy(env!("CARGO_BIN_EXE_warpspec"), path).unwrap();
}

fn spawn_cmd(cmd: &mut Command) -> std::io::Result<Child> {
    let _guard = EXEC_WRITE_LOCK.read().unwrap();
    cmd.spawn()
}

fn output_cmd(cmd: &mut Command) -> std::io::Result<Output> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    spawn_cmd(cmd)?.wait_with_output()
}

fn status_cmd(cmd: &mut Command) -> std::io::Result<ExitStatus> {
    spawn_cmd(cmd)?.wait()
}

/// A release asset server: GET `/repo/releases/latest` and `/download/<tag>/<asset>`
struct Server {
    base: String,
    files: Files,
    /// Paths answered with an HTTP error instead of their file
    errors: Arc<Mutex<HashMap<String, u16>>>,
    requests: Arc<Mutex<Vec<String>>>,
    /// Runs on each request's path before it is answered
    hook: Arc<Mutex<Option<Hook>>>,
}

type Files = Arc<Mutex<HashMap<String, Arc<Vec<u8>>>>>;

type Hook = Box<dyn FnMut(&str) + Send>;

impl Server {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind a local port");
        let base = format!("http://{}", listener.local_addr().unwrap());
        let files: Files = Arc::default();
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

    fn put(&self, path: &str, body: impl Into<Vec<u8>>) -> Arc<Vec<u8>> {
        let body = Arc::new(body.into());
        self.files
            .lock()
            .unwrap()
            .insert(path.to_owned(), body.clone());
        body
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
    let st = status_cmd(tar.arg(archive).arg("-C").arg(stage).args(members)).expect("run tar");
    assert!(st.success());
}

/// Serves `archive` as `tag`'s release for this target, with SHA256SUMS.txt listing it
fn serve(server: &Server, tag: &str, archive: &Path) -> Arc<Vec<u8>> {
    let name = archive_name(tag);
    let bytes = std::fs::read(archive).unwrap();
    server.put(
        &format!("/download/{tag}/SHA256SUMS.txt"),
        format!(
            "{}  warpspec-{tag}-other-target.zip\n{}  {name}\n",
            "0".repeat(64),
            sha256_hex(&bytes)
        ),
    );
    server.put(&format!("/download/{tag}/{name}"), bytes)
}

fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

// parallel tests must not each keep two copies of the debug binary in memory
fn sha256_file(path: &Path) -> String {
    let mut file = std::fs::File::open(path).unwrap();
    let mut hash = Sha256::new();
    let mut buf = [0; 64 * 1024];
    loop {
        let n = file.read(&mut buf).unwrap();
        if n == 0 {
            return format!("{:x}", hash.finalize());
        }
        hash.update(&buf[..n]);
    }
}

/// A script standing in for a release's warpspec: it reports `version` as clap does
#[cfg(unix)]
fn fake_binary(version: &str) -> String {
    format!("#!/bin/sh\necho \"warpspec {version}\"\n")
}

/// Publishes `tag` for this target: a .tar.gz holding a fake warpspec, and SHA256SUMS.txt
/// listing it. Returns the archive's bytes
#[cfg(unix)]
fn publish(server: &Server, work: &Path, tag: &str) -> Arc<Vec<u8>> {
    let stage = work.join(format!("stage-{tag}"));
    std::fs::create_dir_all(&stage).unwrap();
    let version = tag.trim_start_matches('v');
    write_exe(&stage.join("warpspec"), &fake_binary(version));
    publish_stage(server, work, tag, &stage)
}

/// Publishes the warpspec entry of `stage` as `tag`'s archive
#[cfg(unix)]
fn publish_stage(server: &Server, work: &Path, tag: &str, stage: &Path) -> Arc<Vec<u8>> {
    let archive = work.join(archive_name(tag));
    pack(&archive, stage, &["warpspec"]);
    serve(server, tag, &archive)
}

#[cfg(unix)]
fn write_exe(path: &Path, text: &str) {
    let _guard = EXEC_WRITE_LOCK.write().unwrap();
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
        copy_exe(&exe);
    }
    exe
}

/// A copy of the built warpspec in `dir` whose inode nothing else shares, for a test that runs
/// `check` from it: a check finding its generator beside it compares the install's identity,
/// change time included, before and after it takes the upgrade lock
fn install_alone(dir: &Path) -> PathBuf {
    std::fs::create_dir_all(dir).unwrap();
    let exe = dir.join(format!("warpspec{EXE}"));
    copy_exe(&exe);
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
            copy_exe(&partial);
            std::fs::rename(&partial, &copy).unwrap();
        }
        copy
    })
}

fn upgrade(server: &Server, exe: &Path, home: &Path, args: &[&str]) -> Output {
    output_cmd(&mut upgrade_cmd(server, exe, home, args)).expect("run warpspec upgrade")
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
    let before = sha256_file(&exe);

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
    assert_eq!(sha256_file(&exe), before);
    assert_eq!(std::fs::read_dir(t.path().join("bin")).unwrap().count(), 1);
}

#[cfg(unix)]
#[test]
fn verified_release_replaces_the_binary() {
    let server = Server::start();
    let t = tmp();
    let bin = t.path().join("bin");
    let exe = install(&bin);
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0");

    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("99.0.0")
    );
    let mode = std::fs::metadata(&exe).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o755);
    // nothing staged is left behind
    let mut names: Vec<_> = std::fs::read_dir(&bin)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    assert_eq!(names, [".warpspec-upgrade.lock", "warpspec"]);

    // the replaced binary runs as the new release
    let out = output_cmd(Command::new(&exe).arg("--version")).unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "warpspec 99.0.0"
    );
}

/// An older release's separate generator program beside the binary is not the upgrade's to touch
#[cfg(unix)]
#[test]
fn an_upgrade_leaves_an_old_generator_program_alone() {
    let server = Server::start();
    let t = tmp();
    let bin = t.path().join("bin");
    let exe = install(&bin);
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0");
    let generator = bin.join("tla-gpu-gen");
    std::fs::write(&generator, "legacy generator").unwrap();

    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("99.0.0")
    );
    assert_eq!(
        std::fs::read_to_string(&generator).unwrap(),
        "legacy generator"
    );

    // the option that removed it is gone, so asking for it changes nothing
    let exe = install(&bin);
    let before = sha256_file(&exe);
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
    assert!(!out.status.success(), "{}", text(&out));
    assert_eq!(sha256_file(&exe), before);
    assert!(generator.exists());
}

#[cfg(unix)]
#[test]
fn already_latest_downloads_nothing() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = sha256_file(&exe);
    server.latest(&format!("v{INSTALLED}"));
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stdout).contains("is up to date"));
    assert!(!server.requested("SHA256SUMS.txt"));
    assert_eq!(sha256_file(&exe), before);
}

#[cfg(unix)]
#[test]
fn tampered_archive_leaves_the_install_alone() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = sha256_file(&exe);
    server.latest("v99.0.0");
    let mut bytes = publish(&server, t.path(), "v99.0.0").as_ref().clone();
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
    assert_eq!(sha256_file(&exe), before);
}

#[cfg(unix)]
#[test]
fn archive_missing_from_the_checksums_is_refused() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = sha256_file(&exe);
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0");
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
    assert_eq!(sha256_file(&exe), before);
}

/// Releases before 0.3.0 are refused by name, with nothing looked up, fetched or replaced
#[cfg(unix)]
#[test]
fn releases_before_0_3_are_refused() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = sha256_file(&exe);
    server.release("v0.2.1");
    publish(&server, t.path(), "v0.2.1");
    for mode in ["--yes", "--check"] {
        let out = upgrade(&server, &exe, t.path(), &[mode, "--version", "v0.2.1"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(
                "warpspec v0.2.1 is too old to install; the oldest supported release is v0.3.0"
            ),
            "{}",
            text(&out)
        );
    }
    assert!(!server.requested(""), "looked up a refused release");
    assert_eq!(sha256_file(&exe), before);
}

/// The install scripts and the GitHub Action refuse a release before 0.3.0 in the words the
/// upgrade command uses
#[test]
fn installers_refuse_releases_before_0_3() {
    const TOO_OLD: &str = "is too old to install; the oldest supported release is v0.3.0";
    for installer in ["scripts/install.sh", "scripts/install.ps1", "action.yml"] {
        let text =
            std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(installer)).unwrap();
        assert!(text.contains(TOO_OLD), "{installer}");
    }
    #[cfg(unix)]
    for tag in ["v0.1.0", "v0.2.1"] {
        let to = tmp();
        let out = output_cmd(
            Command::new("sh")
                .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("scripts/install.sh"))
                .args(["--tag", tag, "--to"])
                .arg(to.path()),
        )
        .unwrap();
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        let refusal = format!("warpspec {tag} {TOO_OLD}");
        assert!(text(&out).contains(&refusal), "{}", text(&out));
        assert_eq!(std::fs::read_dir(to.path()).unwrap().count(), 0, "{tag}");
    }
}

/// The upgrade command and install scripts of v0.3.0 to v0.4.0 install a release only when it
/// prints exactly this line
#[test]
fn earlier_upgraders_accept_this_build() {
    let out = output_cmd(
        Command::new(env!("CARGO_BIN_EXE_warpspec")).args(["upgrade", "--print-generator"]),
    )
    .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "generator: builtin"
    );
}

/// A release whose SHA256SUMS.txt the server does not serve (here HTTP 403 and 404) stops the
/// upgrade before the archive is fetched
#[cfg(unix)]
#[test]
fn missing_checksums_stop_the_upgrade() {
    for status in [403, 404] {
        let server = Server::start();
        let t = tmp();
        let exe = install(&t.path().join("bin"));
        let before = sha256_file(&exe);
        server.latest("v99.0.0");
        publish(&server, t.path(), "v99.0.0");
        server.fail("/download/v99.0.0/SHA256SUMS.txt", status);
        let out = upgrade(&server, &exe, t.path(), &["--yes"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("SHA256SUMS.txt"),
            "{}",
            text(&out)
        );
        assert!(!server.requested(".tar.gz"), "fetched the archive");
        assert_eq!(sha256_file(&exe), before);
    }
}

#[cfg(unix)]
#[test]
fn package_manager_installs_get_their_own_command() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0");

    // the commands name canonical paths, which hold no character a shell needs quoted here
    let root = std::fs::canonicalize(t.path()).unwrap();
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
                "cargo install --locked --force --root {} warpspec",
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
        let before = sha256_file(&exe);
        let out = upgrade(&server, &exe, t.path(), &["--yes"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!("upgrade it with: {command}")),
            "{}",
            text(&out)
        );
        assert_eq!(sha256_file(&exe), before);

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
        fake_binary("99.0.0")
    );
    let out = upgrade(&server, &link, t.path(), &["--yes", "--force"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let nix = t
        .path()
        .join("nix/store/0123456789abcdfghijklmnpqrsvwxyz-warpspec-0.2.1/bin/warpspec");
    let before = sha256_file(&nix);
    let out = upgrade(&server, &nix, t.path(), &["--yes", "--force"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("is managed by Nix"),
        "{}",
        text(&out)
    );
    assert_eq!(sha256_file(&nix), before);
}

/// An archive whose warpspec is a link, does not run or is another version is refused before
/// anything changes
#[cfg(unix)]
#[test]
fn release_without_a_working_binary_is_refused() {
    type Stage = fn(&Path);
    let cases: [(Stage, &str); 3] = [
        (
            |bin| std::os::unix::fs::symlink("/bin/true", bin).unwrap(),
            "warpspec is not a regular file",
        ),
        (
            |bin| write_exe(bin, "#!/bin/sh\nexit 7\n"),
            "the downloaded warpspec reports",
        ),
        (
            |bin| write_exe(bin, &fake_binary("98.0.0")),
            "the downloaded warpspec reports \"warpspec 98.0.0\"",
        ),
    ];
    for (write, message) in cases {
        let server = Server::start();
        let t = tmp();
        server.latest("v99.0.0");
        let stage = t.path().join("stage");
        std::fs::create_dir_all(&stage).unwrap();
        write(&stage.join("warpspec"));
        publish_stage(&server, t.path(), "v99.0.0", &stage);
        let exe = install(&t.path().join("bin"));
        let before = sha256_file(&exe);

        let out = upgrade(&server, &exe, t.path(), &["--yes"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(message),
            "{}",
            text(&out)
        );
        assert_eq!(sha256_file(&exe), before);
    }
}

/// A tag with build metadata names no release asset, so it is refused rather than fetched as
/// the release without it
#[cfg(unix)]
#[test]
fn tag_with_build_metadata_is_refused() {
    let server = Server::start();
    let t = tmp();
    publish(&server, t.path(), "v99.0.0");
    let exe = install(&t.path().join("bin"));
    let before = sha256_file(&exe);
    let out = upgrade(
        &server,
        &exe,
        t.path(),
        &["--yes", "--version", "v99.0.0+build.1"],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stderr).contains("is not a version"));
    assert!(!server.requested(".tar.gz"));
    assert_eq!(sha256_file(&exe), before);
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
    publish(&server, t.path(), "v99.0.0");

    // the records `cargo install --root` writes beside bin/
    let root = t.path().join("tools");
    let exe = install(&root.join("bin"));
    std::fs::write(
        root.join(".crates2.json"),
        r#"{"installs":{"warpspec 0.2.1 (git+https://github.com/praveenperera/warpspec)":{"bins":["warpspec"]}}}"#,
    )
    .unwrap();
    let before = sha256_file(&exe);
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    // the printed command names this root, which a bare `cargo install` would not reach
    let want = format!(
        "upgrade it with: cargo install --locked --force --root {} warpspec",
        std::fs::canonicalize(&root).unwrap().display()
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(&want),
        "{}",
        text(&out)
    );
    assert_eq!(sha256_file(&exe), before);
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--force"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("99.0.0")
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
        fake_binary("99.0.0")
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
    let before = sha256_file(&exe);
    let want = format!("--root {} warpspec", linked.display());
    let out = output_cmd(
        upgrade_cmd(&server, &exe, t.path(), &["--yes"]).env("CARGO_INSTALL_ROOT", &linked),
    )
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
    assert_eq!(sha256_file(&exe), before);

    // invoking the same symlinked bin/ by bare name through PATH must also detect Cargo
    let path_env = match std::env::var_os("PATH") {
        Some(existing) => std::env::join_paths(
            std::iter::once(linked.join("bin")).chain(std::env::split_paths(&existing)),
        )
        .unwrap(),
        None => std::env::join_paths([linked.join("bin")]).unwrap(),
    };
    let out = output_cmd(
        upgrade_cmd(&server, Path::new("warpspec"), t.path(), &["--yes"]).env("PATH", &path_env),
    )
    .unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("managed by cargo"), "{}", text(&out));
    assert!(stderr.contains(&want), "{}", text(&out));
    assert_eq!(sha256_file(&exe), before);

    // CARGO_INSTALL_ROOT with no records yet
    let root = t.path().join("env-root");
    let exe = install(&root.join("bin"));
    let before = sha256_file(&exe);
    let out = output_cmd(
        upgrade_cmd(&server, &exe, t.path(), &["--yes"]).env("CARGO_INSTALL_ROOT", &root),
    )
    .unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert_eq!(sha256_file(&exe), before);
    let out = output_cmd(
        upgrade_cmd(&server, &exe, t.path(), &["--yes", "--force"])
            .env("CARGO_INSTALL_ROOT", &root),
    )
    .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("99.0.0")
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
    let before = sha256_file(&exe);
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

    let out = upgrade(&server, &exe, t.path(), &["--version", "v0.3.0"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let stderr = String::from_utf8_lossy(&out.stderr);
    let ws_canon = std::fs::canonicalize(&ws).unwrap();
    assert!(
        stderr.contains(&format!(
            "npm --prefix {} install --workspace=tool warpspec@0.3.0",
            ws_canon.display()
        )),
        "{}",
        text(&out)
    );
    assert_eq!(sha256_file(&exe), before);

    std::fs::create_dir_all(ws.join("packages/other")).unwrap();
    std::fs::write(
        ws.join("packages/other/package.json"),
        r#"{"name":"other","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let out = upgrade(&server, &exe, t.path(), &["--version", "v0.3.0"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(&format!(
            "npm --prefix {} install --workspace=<member> warpspec@0.3.0 (members: other, tool)",
            ws_canon.display()
        )),
        "{}",
        text(&out)
    );
    assert_eq!(sha256_file(&exe), before);
}

/// An upgrade waits for another holding the install's lock before it replaces anything
#[cfg(unix)]
#[test]
fn upgrade_waits_for_the_install_lock() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0");
    let bin = t.path().join("bin");
    let exe = install(&bin);
    let before = sha256_file(&exe);
    let held = std::fs::File::create(bin.join(".warpspec-upgrade.lock")).unwrap();
    held.lock().unwrap();

    let mut child = spawn_cmd(
        upgrade_cmd(&server, &exe, t.path(), &["--yes"])
            .stdout(Stdio::null())
            .stderr(Stdio::null()),
    )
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
    assert_eq!(sha256_file(&exe), before);

    drop(held);
    assert!(child.wait().unwrap().success());
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("99.0.0")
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
    publish(&server, t.path(), "v99.0.0");
    let bin = t.path().join("bin");
    let exe = install(&bin);
    let held = std::fs::File::create(bin.join(".warpspec-upgrade.lock")).unwrap();
    held.lock().unwrap();

    let child = spawn_cmd(
        upgrade_cmd(&server, &exe, t.path(), &["--yes"])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    )
    .unwrap();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    while !server.requested(".tar.gz") && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    assert!(server.requested(".tar.gz"), "the upgrade never downloaded");
    // another upgrade installs a newer release while this one holds its stale decision; renamed
    // into place, as an upgrade does, so the running binary is never written through
    let newer = fake_binary("100.0.0");
    let staged = bin.join(".warpspec.newer");
    write_exe(&staged, &newer);
    std::fs::rename(&staged, &exe).unwrap();
    drop(held);

    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("warpspec 100.0.0 is up to date"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read_to_string(&exe).unwrap(), newer);
}

/// Under a group-writable umask the scratch directory holding the release files is still
/// private to the user, from the checksum download on
#[cfg(unix)]
#[test]
fn scratch_stays_private_under_a_group_umask() {
    let server = Server::start();
    let t = tmp();
    publish(&server, t.path(), "v99.0.0");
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
    let out = output_cmd(&mut cmd).unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 2, "{seen:?}");
    for (path, mode) in seen.iter() {
        assert_eq!(*mode, 0o700, "scratch mode at {path}");
    }
}

/// The release as release.yml packs it, with the single warpspec binary: the upgrade stages
/// and swaps it (the .zip on Windows), and the installed binary then checks a spec
#[test]
fn real_release_installs_a_working_binary() {
    let server = Server::start();
    let t = tmp();
    let tag = format!("v{INSTALLED}");
    let stage = t.path().join("stage");
    std::fs::create_dir_all(&stage).unwrap();
    let bin_name = format!("warpspec{EXE}");
    copy_exe(&stage.join(&bin_name));
    let archive = t.path().join(archive_name(&tag));
    pack(&archive, &stage, &[&bin_name]);
    serve(&server, &tag, &archive);

    let bin = t.path().join("bin");
    let exe = install(&bin);
    // the user's own backup, which the swap (Windows' included) must never take
    let backup = bin.join(format!("{bin_name}.old"));
    std::fs::write(&backup, "user's backup").unwrap();
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--version", &tag]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(std::fs::read_to_string(&backup).unwrap(), "user's backup");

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
    let out = output_cmd(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["check", "Lock.tla", "--cpu", "--json", "--cache-dir"])
            .arg(harness::cache_dir())
            .current_dir(t.path()),
    )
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
    let out = output_cmd(
        Command::new(exe)
            .args(["check", "Lock.tla", "--cpu", "--json", "--cache-dir"])
            .arg(harness::cache_dir())
            .current_dir(&specs),
    )
    .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["result"], "ok", "{}", text(&out));
    assert_eq!(report["stats"]["distinct"], 20, "{}", text(&out));
}

/// A warpspec binary reinstalled with the same bytes (a new inode and times) still answers a
/// check whose model it finds in the cache: the cache key names the binary by its bytes, so
/// the warm retry's ALIAS trace matches the cold run's
#[cfg(unix)]
#[test]
fn byte_identical_reinstall_keeps_warm_alias_checks() {
    let t = tmp();
    let spec = harness::repo().join("tests/specs/AliasTraceLen.tla");
    let backend = "jit";
    let work = t.path().join(format!("work-{backend}"));
    let bindir = work.join("bin");
    let exe = install_alone(&bindir);
    let cache = work.join("cache");
    let check = || {
        let out = output_cmd(
            Command::new(&exe)
                .arg("check")
                .arg(&spec)
                .args(["--cpu", "--cpu-backend", backend, "--threads", "1"])
                .args(["--json", "--cache-dir"])
                .arg(&cache),
        )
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
    let staged = bindir.join("warpspec.new");
    copy_exe(&staged);
    std::fs::rename(&staged, &exe).unwrap();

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

/// A CLI process that blocks on `.warpspec-upgrade.lock` while an upgrade replaces the
/// installed executable must stop cleanly after the lock is released instead of continuing
/// and writing cache records keyed on the replacement file's SHA-256
#[cfg(unix)]
#[test]
fn replaced_cli_waiting_on_upgrade_lock_stops_without_caching() {
    let t = tmp();
    let bindir = t.path().join("bin");
    let exe = install_alone(&bindir);
    let cache = t.path().join("cache");

    // hold the exclusive upgrade lock before starting the old CLI
    let lock_path = bindir.join(".warpspec-upgrade.lock");
    let lock_file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)
        .unwrap();
    lock_file.lock().unwrap();

    let mut check = spawn_cmd(
        Command::new(&exe)
            .arg("check")
            .arg(harness::repo().join("tests/specs/AliasTraceLen.tla"))
            .args(["--cpu", "--cpu-backend", "jit", "--threads", "1", "--json"])
            .args(["--cache-dir"])
            .arg(&cache)
            .env("WARPSPEC_TIER0", "off")
            .env("WARPSPEC_NO_GPU", "1")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    )
    .unwrap();

    // give the child time to block on the shared upgrade lock inside Generator::pin
    std::thread::sleep(std::time::Duration::from_millis(250));
    assert!(
        check.try_wait().unwrap().is_none(),
        "CLI did not block on the upgrade lock"
    );

    // replace the installed executable while holding the exclusive lock, then release it
    let replacement = bindir.join("warpspec.replacement");
    write_exe(&replacement, "#!/bin/sh\nexit 0\n");
    std::fs::rename(&replacement, &exe).unwrap();
    drop(lock_file);

    let out = check.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["result"], "stopped", "{}", text(&out));
    assert!(
        report
            .to_string()
            .contains("was replaced before this check acquired the upgrade lock"),
        "{}",
        text(&out)
    );
    // no input record or executable digest may be published under the replacement file
    for area in ["inputs", "digests"] {
        let dir = cache.join("v1").join(area);
        if dir.is_dir() {
            let entries: Vec<_> = std::fs::read_dir(&dir)
                .unwrap()
                .map(|e| e.unwrap().file_name())
                .collect();
            assert!(
                entries.is_empty(),
                "expected no {area}/ entries for replaced CLI, found {entries:?}"
            );
        }
    }
}
