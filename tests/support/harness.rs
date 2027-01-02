//! What the `warpspec` integration tests share: the checkout, the built-in generator
//! (`warpspec __gen`), a runner cache, and the JSON report's fields. Each test crate includes
//! this file and uses only part of it
#![allow(dead_code)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Output};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use serde_json::Value;

/// The repository root
pub fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The workspace's target directory, where the tests keep their generator build and cache
pub fn target() -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("target"))
}

/// Runs the built-in generator as a subprocess via `warpspec __gen`
pub fn gen_cmd() -> Command {
    guard_unfiltered_audit();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("__gen");
    cmd
}

/// The cache every test shares, so the runner's dependencies compile once per checkout
///
/// CI sets `WARPSPEC_TEST_CACHE_DIR` outside `target/` so `Swatinem/rust-cache`'s target cleanup
/// never strips warpspec's markers and embedded modules while leaving empty directories behind
pub fn cache_dir() -> PathBuf {
    guard_unfiltered_audit();
    std::env::var_os("WARPSPEC_TEST_CACHE_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| target().join("cli-test-cache"))
}

/// The variable that lets `soundness_audit` run every test at once, as a release does
pub const FULL_SOUNDNESS_AUDIT: &str = "WARPSPEC_FULL_SOUNDNESS_AUDIT";

/// The libtest options that take their value from the next argument
const LIBTEST_VALUE_OPTIONS: &[&str] = &[
    "--skip",
    "--color",
    "--format",
    "--logfile",
    "--test-threads",
    "--shuffle-seed",
    "-Z",
];

/// Whether libtest `args` (without `argv[0]`) name at least one test filter, so the run is
/// not the whole suite; `--skip` only narrows the suite, so it is no filter, and an empty
/// filter matches every test, so any empty one makes the run whole
pub fn has_test_filter<S: AsRef<str>>(args: &[S]) -> bool {
    let mut filters = Vec::new();
    let mut args = args.iter().map(AsRef::as_ref);
    while let Some(arg) = args.next() {
        if arg == "--" {
            filters.extend(args.by_ref());
        } else if LIBTEST_VALUE_OPTIONS.contains(&arg) {
            args.next();
        } else if arg.is_empty() || !arg.starts_with('-') {
            filters.push(arg);
        }
    }
    !filters.is_empty() && filters.iter().all(|f| !f.is_empty())
}

/// Whether a test binary whose `argv[0]` is `argv0` may run with `args`, given
/// [`FULL_SOUNDNESS_AUDIT`]'s value `full`: only `soundness_audit` refuses a run with no test
/// filter, since its whole suite takes 40 minutes or more and runs only before a release
pub fn audit_run_allowed<S: AsRef<str>>(argv0: &str, args: &[S], full: Option<&str>) -> bool {
    let stem = Path::new(argv0)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let audit = stem == "soundness_audit" || stem.starts_with("soundness_audit-");
    !audit || full == Some("1") || has_test_filter(args)
}

/// Stops an unfiltered `soundness_audit` run before any test does work: a panic would fail
/// only the tests that reach the harness while the rest run on, so the process exits
fn guard_unfiltered_audit() {
    static REFUSAL: OnceLock<Option<String>> = OnceLock::new();
    let refusal = REFUSAL.get_or_init(|| {
        let mut argv = std::env::args();
        let argv0 = argv.next().unwrap_or_default();
        let args: Vec<String> = argv.collect();
        let full = std::env::var(FULL_SOUNDNESS_AUDIT).ok();
        (!audit_run_allowed(&argv0, &args, full.as_deref())).then(|| {
            format!(
                "refusing to run the whole soundness_audit suite: it takes 40 minutes or more \
                 and runs only before a release. Pass a module or test filter \
                 (`cargo test --test soundness_audit <module>`), run one shard \
                 (`scripts/ci_tests.py run soundness_audit K/18`), or set \
                 {FULL_SOUNDNESS_AUDIT}=1 and {TEST_RUSTC}=1 for an intentional full run"
            )
        })
    });
    if let Some(refusal) = refusal {
        // libtest captures `eprintln!` and would drop it on exit, so write past the capture
        let _ = writeln!(std::io::stderr(), "error: {refusal}");
        std::process::exit(101);
    }
}

/// The backend a test names for the default backend checked cold with tier 0 on, as a user's
/// first check runs: [`warpspec`] passes it as `--cpu-backend auto`, leaves tier 0 on
/// and keeps the native code cache out (`WARPSPEC_CODE_CACHE_MAX=0`), so an image an earlier
/// run cached never makes the check warm, and a suite looping over its backends checks tier
/// 0's verdicts against TLC's too
pub const AUTO_COLD: &str = "auto-cold";

/// Opt-in environment variable enabling per-spec `--cpu-backend rustc` subprocess runs inside
/// differential backend loops (enabled on nightly/release runs, off in default per-PR loops)
pub const TEST_RUSTC: &str = "WARPSPEC_TEST_RUSTC";

/// Whether per-spec `--cpu-backend rustc` checks are enabled in differential backend loops
pub fn test_rustc_enabled() -> bool {
    std::env::var(TEST_RUSTC).is_ok_and(|v| v == "1")
}

/// What a test that has nothing left to run panics with, so that it is not listed as passed
const ONLY_RUSTC: &str = "this test only runs rustc: set WARPSPEC_TEST_RUSTC=1 to run it, or leave \
                          such tests out with `cargo test -- --skip _on_rustc`";

/// The rows that run, those of the `rustc` backend only where `rustc` is set
///
/// # Panics
///
/// When that leaves none of the rows it was given
pub fn rows_to_run<R>(
    rows: impl IntoIterator<Item = R>,
    backend: impl for<'r> Fn(&'r R) -> &'r str,
    rustc: bool,
) -> Vec<R> {
    let mut given = false;
    let kept: Vec<R> = rows
        .into_iter()
        .inspect(|_| given = true)
        .filter(|row| rustc || backend(row) != "rustc")
        .collect();
    assert!(!given || !kept.is_empty(), "{ONLY_RUSTC}");
    kept
}

/// Filters `"rustc"` out of a slice of CPU backend names unless [`TEST_RUSTC`] is `"1"`, and
/// panics as [`rows_to_run`] does
pub fn active_backends<'a>(backends: &[&'a str]) -> Vec<&'a str> {
    active_rows(backends.iter().copied(), |backend| backend)
}

/// The rows of a test's table whose backend, which `backend` names, [`active_backends`] keeps
pub fn active_rows<R>(
    rows: impl IntoIterator<Item = R>,
    backend: impl for<'r> Fn(&'r R) -> &'r str,
) -> Vec<R> {
    rows_to_run(rows, backend, test_rustc_enabled())
}

/// The backend a row of command line flags selects last, or none
pub fn selected<'a>(flags: &[&'a str]) -> &'a str {
    flags.last().copied().unwrap_or_default()
}

/// The rustc runner, or the JIT where [`TEST_RUSTC`] leaves the runner out: for a check that
/// needs one more compiled engine to hand its work to
pub fn rustc_or_jit() -> &'static str {
    if test_rustc_enabled() { "rustc" } else { "jit" }
}

/// Static CPU backend pair whose active slice omits `"rustc"` unless [`TEST_RUSTC`] is `"1"`
#[derive(Clone, Copy)]
pub struct BackendList {
    pub all: &'static [&'static str],
    pub fast: &'static [&'static str],
}

impl BackendList {
    /// The backends that run
    ///
    /// # Panics
    ///
    /// When `all` names some and [`TEST_RUSTC`] leaves none
    pub fn as_slice(self) -> &'static [&'static str] {
        self.to_run(test_rustc_enabled())
    }

    /// [`BackendList::as_slice`] with `rustc` runs on or off
    pub fn to_run(self, rustc: bool) -> &'static [&'static str] {
        let run = if rustc { self.all } else { self.fast };
        assert!(!run.is_empty() || self.all.is_empty(), "{ONLY_RUSTC}");
        run
    }

    pub fn iter(self) -> std::slice::Iter<'static, &'static str> {
        self.as_slice().iter()
    }

    pub fn len(self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(self) -> bool {
        self.as_slice().is_empty()
    }
}

impl IntoIterator for BackendList {
    type Item = &'static str;
    type IntoIter = std::iter::Copied<std::slice::Iter<'static, &'static str>>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter().copied()
    }
}

/// The `--cpu-backend` value of a backend a test names, which is [`AUTO_COLD`]'s `auto`.
/// Private, so no caller can pass [`AUTO_COLD`] on as `auto` and lose [`keep_cold`]
fn cli_backend(backend: &str) -> &str {
    if backend == AUTO_COLD {
        "auto"
    } else {
        backend
    }
}

/// Keeps a check of `backend` cold with tier 0 on where `backend` is [`AUTO_COLD`]: no native
/// code cache to make it warm, and none of tier 0's variables a test's environment may set
fn keep_cold<'c>(cmd: &'c mut Command, backend: &str) -> &'c mut Command {
    if backend == AUTO_COLD {
        cmd.env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_POLICY")
            .env_remove("WARPSPEC_TIER0_RACE")
            .env_remove("WARPSPEC_TIER0_MAX_STATES")
            .env_remove("WARPSPEC_TIER0_MAX_MS")
            .env_remove("WARPSPEC_COMPILE_MAX_MS")
            .env("WARPSPEC_CODE_CACHE_MAX", "0");
    }
    cmd
}

/// Selects the CPU backend a test names on a command, the only way a test passes one to a
/// command it builds itself, so an [`AUTO_COLD`] check stays cold
pub trait SelectCpu {
    /// Selects `backend` through `WARPSPEC_CPU_BACKEND`
    fn cpu_backend_env(&mut self, backend: &str) -> &mut Self;
    /// Selects `backend` through `--cpu-backend`
    fn cpu_backend_arg(&mut self, backend: &str) -> &mut Self;
}

impl SelectCpu for Command {
    fn cpu_backend_env(&mut self, backend: &str) -> &mut Self {
        self.env("WARPSPEC_CPU_BACKEND", cli_backend(backend));
        keep_cold(self, backend)
    }

    fn cpu_backend_arg(&mut self, backend: &str) -> &mut Self {
        self.args(["--cpu-backend", cli_backend(backend)]);
        keep_cold(self, backend)
    }
}

pub fn warpspec(args: &[&str]) -> Command {
    guard_unfiltered_audit();
    let cold = args
        .windows(2)
        .any(|w| w[0] == "--cpu-backend" && w[1] == AUTO_COLD);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(args.iter().map(|a| cli_backend(a)))
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_TIER0_POLICY")
        .env_remove("WARPSPEC_TIER0_RACE")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_TIER0_MAX_STATES")
        .env_remove("WARPSPEC_TIER0_MAX_MS")
        .env_remove("WARPSPEC_COMPILE_MAX_MS")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .current_dir(repo());
    if cold {
        keep_cold(&mut cmd, AUTO_COLD).env_remove("WARPSPEC_NO_GPU");
    } else {
        // the tests check the compiled pipeline, which tier 0 would stand in for on a cold
        // check; tests of tier 0 turn it back on with `tier0` or `AUTO_COLD`
        cmd.env("WARPSPEC_TIER0", "off");
    }
    cmd
}

/// `warpspec(args)` with tier 0 on, as a user's check runs
pub fn tier0(args: &[&str]) -> Command {
    let mut cmd = warpspec(args);
    cmd.env_remove("WARPSPEC_TIER0");
    cmd
}

/// What ends a cold default check whose compiled model is ready before tier 0's probe is done
#[derive(Clone, Copy, Debug)]
pub enum ProbeOutrun {
    /// The JIT, which needs no help from the interpreter
    Compiled,
    /// The interpreter's own run, after the JIT stops at something it does not support
    Fallback,
}

/// Whether tier 0's probe answered `v`, a cold default check of a spec it can answer. On a
/// loaded machine the compiled model can be ready first, and then `outrun` must end the check
pub fn probe_answered(v: &Value, outrun: ProbeOutrun, at: &str) -> bool {
    if v["tier0"]["outcome"] == "checked" {
        assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
        assert_eq!(v["speculative"], "tier0", "{at}: {v}");
        return true;
    }
    match outrun {
        ProbeOutrun::Compiled => assert_probe_outrun(v, at),
        ProbeOutrun::Fallback => {
            assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
            assert!(v["speculative"].is_null(), "{at}: {v}");
            assert_eq!(v["tier0"]["outcome"], "fallback", "{at}: {v}");
            assert_eq!(v["tier0"]["fallback_kind"], "unsupported", "{at}: {v}");
        }
    }
    false
}

/// Checks that the JIT ended `v` after the check gave tier 0's probe up
pub fn assert_probe_outrun(v: &Value, at: &str) {
    assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
    assert!(v["speculative"].is_null(), "{at}: {v}");
    assert_eq!(v["tier0"]["outcome"], "promoted", "{at}: {v}");
    assert_eq!(
        v["tier0"]["reason"], "still searching when the compiled model was ready",
        "{at}: {v}"
    );
}

/// Runs `cmd` under an address-space limit (`RLIMIT_AS`) of `bytes`, so a test can check
/// that a search too large for it stops with a report; only Linux, where the interpreter
/// reads the memory the process holds, bounds its search by it
#[cfg(target_os = "linux")]
pub fn limit_address_space(cmd: &mut Command, bytes: u64) -> &mut Command {
    use std::os::unix::process::CommandExt;
    // SAFETY: setrlimit is a plain system call, safe between fork and exec
    unsafe {
        cmd.pre_exec(move || {
            let limit = libc::rlimit {
                rlim_cur: bytes,
                rlim_max: bytes,
            };
            if libc::setrlimit(libc::RLIMIT_AS, &limit) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            // no core dump, should the process abort under the limit
            let none = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            libc::setrlimit(libc::RLIMIT_CORE, &none);
            Ok(())
        })
    }
}

pub fn run(args: &[&str]) -> Output {
    warpspec(args).output().expect("run warpspec")
}

pub fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

pub fn json(o: &Output) -> Value {
    let report: serde_json::Map<String, Value> =
        serde_json::from_slice(&o.stdout).unwrap_or_else(|e| {
            panic!(
                "stdout is not one JSON object ({e}): {}\nstderr: {}",
                stdout(o),
                String::from_utf8_lossy(&o.stderr)
            )
        });
    assert!(!report.is_empty(), "empty JSON report: {o:?}");
    Value::Object(report)
}

/// distinct, generated and depth from a JSON report that gives an answer, where its search
/// finished or where a failure stopped it
pub fn counts(v: &Value) -> (u64, u64, u64) {
    let s = closing(v);
    (
        s["distinct"].as_u64().expect("distinct"),
        s["generated"].as_u64().expect("generated"),
        s["depth"].as_u64().expect("depth"),
    )
}

/// Plants `path` as a check would leave it in a cache layout (`.../v1/...`): about `bytes` bytes
/// in the format warpspec writes in its area (a JSON object in `inputs/`, `<id>\n<digest>` in
/// `digests/`, whatever `bytes`, the `.wscode` magic in `code/`, PTX text or an ELF cubin in
/// `ptx/` and `cuda/`), with the ownership stamp of the `models/<key>/` or `tmp/<name>/`
/// directory it is in. Outside a layout, as releases before it wrote, it is `bytes` of `a`
pub fn plant_cache_file(path: &Path, bytes: usize) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let names: Vec<&str> = path
        .components()
        .filter_map(|c| c.as_os_str().to_str())
        .collect();
    let Some(v1) = names.iter().rposition(|n| *n == "v1") else {
        std::fs::write(path, vec![b'a'; bytes]).unwrap();
        return;
    };
    let rel = &names[v1 + 1..];
    let base = path.ancestors().nth(rel.len()).unwrap().to_path_buf();
    if let [top @ ("models" | "tmp"), entry, _, ..] = rel {
        let (marker, text) = match *top {
            "models" => (".warpspec-model", format!("warpspec-model\n{entry}\n")),
            _ => (".warpspec-scratch", format!("warpspec-scratch\n{entry}\n")),
        };
        let dir = base.join(top).join(entry);
        let marker = dir.join(marker);
        if !marker.exists() {
            std::fs::write(&marker, text).unwrap();
            // a stamp is older than anything in its directory, so it never makes an entry
            // look recently used
            std::fs::File::options()
                .write(true)
                .open(&marker)
                .unwrap()
                .set_modified(std::time::SystemTime::UNIX_EPOCH)
                .unwrap();
        }
    }
    let name = *rel.last().unwrap();
    let pad = |head: &[u8], fill: u8| {
        let mut out = head.to_vec();
        out.resize(bytes.max(head.len()), fill);
        out
    };
    let content = match rel {
        ["inputs", _] => {
            let record = format!(
                "{{\"warpspec_cache\":\"warpspec-inputs-v1\",\"generated\":{{\"digest\":\"{}\",\"notes\":[],\"summary\":null}}}}",
                "0".repeat(64)
            );
            pad(record.as_bytes(), b' ')
        }
        ["digests", _] => {
            let key = name.split(".partial-").next().unwrap();
            format!(
                "warpspec-digest-v1\n{key}{}\n{}\n",
                "0".repeat(64 - key.len()),
                "d".repeat(64)
            )
            .into_bytes()
        }
        ["code", _] if name != "write.lock" => pad(b"WSCODE\0\n", b'a'),
        ["ptx" | "cuda", _] if name.contains(".cubin") => pad(b"WSCUBIN1\x7fELF", b'a'),
        ["ptx" | "cuda", _] => pad(b"// warpspec-ptx-v1\n.version 8.0\n", b' '),
        _ => vec![b'a'; bytes],
    };
    std::fs::write(path, content).unwrap();
}

/// Writes the `.warpspec-nvrtc` manifest an NVRTC install leaves in `install`
/// (`<cache>/nvrtc/<version>-<platform>/`, or its `.<install>.replaced` copy), listing every
/// file by length and SHA-256 and every link by target as they are now, and dated as old as
/// the oldest of them so it never makes the install look recently used; the manifest's length.
/// Plant the install's files first
pub fn stamp_nvrtc(install: &Path) -> u64 {
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    use std::time::SystemTime;
    fn collect(
        dir: &Path,
        prefix: &str,
        lines: &mut BTreeMap<String, String>,
        oldest: &mut Option<SystemTime>,
    ) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name().into_string().unwrap();
            let rel = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}/{name}")
            };
            let ft = entry.file_type().unwrap();
            if ft.is_dir() {
                collect(&entry.path(), &rel, lines, oldest);
            } else if ft.is_symlink() {
                let target = std::fs::read_link(entry.path()).unwrap();
                let line = format!("link {} {rel}", target.to_str().unwrap());
                lines.insert(rel, line);
            } else if name != ".warpspec-nvrtc" {
                let mut hasher = Sha256::new();
                let len =
                    std::io::copy(&mut std::fs::File::open(entry.path()).unwrap(), &mut hasher)
                        .unwrap();
                let modified = entry.metadata().unwrap().modified().unwrap();
                *oldest = Some(oldest.map_or(modified, |o| o.min(modified)));
                let sha = format!("{:x}", hasher.finalize());
                lines.insert(rel.clone(), format!("{sha} {len} {rel}"));
            }
        }
    }
    let name = install.file_name().unwrap().to_str().unwrap();
    let name = name
        .strip_prefix('.')
        .and_then(|n| n.strip_suffix(".replaced"))
        .unwrap_or(name);
    let mut lines = BTreeMap::new();
    let mut oldest = None;
    collect(install, "", &mut lines, &mut oldest);
    let mut text = format!("warpspec-tree-v1\nnvrtc {name}\n");
    for line in lines.values() {
        text.push_str(line);
        text.push('\n');
    }
    let manifest = install.join(".warpspec-nvrtc");
    std::fs::write(&manifest, &text).unwrap();
    std::fs::File::options()
        .write(true)
        .open(&manifest)
        .unwrap()
        .set_modified(oldest.unwrap_or(SystemTime::UNIX_EPOCH))
        .unwrap();
    text.len() as u64
}

/// Bound a subprocess check and reap the child even if it never exits
pub fn wait_for_exit(child: &mut Child, timeout: Duration) -> ExitStatus {
    let deadline = Instant::now() + timeout;
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("search did not exit within {timeout:?}");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

/// The totals a check that gives an answer closed with: its statistics where the search
/// finished, else the counts where a failure stopped it
pub fn closing(v: &Value) -> &Value {
    if v["stats"].is_null() {
        continued_stop(v)
    } else {
        &v["stats"]
    }
}

/// The kind of a typed refusal: `generation` where startup or the compiler refused the spec,
/// even if the interpreter then refused it too, and `runner` where an engine the report names
/// had begun its search
pub fn refusal_kind(v: &Value) -> &'static str {
    if v["cpu_backend"].is_null() || v["tier0"]["outcome"] == "refused" {
        "generation"
    } else {
        "runner"
    }
}

/// The only counts in a report that stopped on a failure, continued or not
pub fn continued_stop(v: &Value) -> &Value {
    assert!(v["stats"].is_null(), "{v}");
    match (&v["compiled_bfs"], &v["stopped_bfs"]) {
        (t @ Value::Object(_), Value::Null) | (Value::Null, t @ Value::Object(_)) => t,
        _ => panic!("expected exactly one set of closing counts: {v}"),
    }
}

/// Distinct states, generated states and depth at a continued stop
pub fn continued_counts(v: &Value) -> (u64, u64, u64) {
    let s = continued_stop(v);
    (
        s["distinct"].as_u64().unwrap(),
        s["generated"].as_u64().unwrap(),
        s["depth"].as_u64().unwrap(),
    )
}
