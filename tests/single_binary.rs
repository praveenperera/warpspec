//! Single-binary, zero-cargo, stripped-PATH smoke test: copies ONLY the `warpspec` executable
//! into an isolated temporary directory (no `tla-gpu-gen` on disk, `PATH=""`, `CARGO` and
//! `RUSTC` pointing at `/nonexistent`) and verifies JIT, `VIEW`, >64-word states, interned
//! values, liveness, and Tier-0 end to end

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Mutex;

use serde_json::Value;

/// Serializes copying the test executable against concurrent child `spawn` calls in the same test
/// binary so a forked sibling never inherits the open writable fd and triggers Linux `ETXTBSY`
static COPY_SPAWN_LOCK: Mutex<()> = Mutex::new(());

struct Isolated {
    _dir: tempfile::TempDir,
    bin: PathBuf,
    cache: PathBuf,
    work: PathBuf,
}

impl Isolated {
    fn new() -> Self {
        let dir = tempfile::tempdir().expect("create temp dir");
        let bin_dir = dir.path().join("bin");
        let cache = dir.path().join("cache");
        let work = dir.path().join("work");
        std::fs::create_dir_all(&bin_dir).expect("create bin dir");
        std::fs::create_dir_all(&work).expect("create work dir");

        let bin = bin_dir.join(format!("warpspec{}", std::env::consts::EXE_SUFFIX));
        {
            let _guard = COPY_SPAWN_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            std::fs::copy(env!("CARGO_BIN_EXE_warpspec"), &bin).expect("copy warpspec binary");
        }
        // prove no companion tla-gpu-gen exists beside the copied binary
        assert!(
            !bin_dir
                .join(format!("tla-gpu-gen{}", std::env::consts::EXE_SUFFIX))
                .exists()
        );

        Self {
            _dir: dir,
            bin,
            cache,
            work,
        }
    }

    fn write_spec(&self, name: &str, tla: &str, cfg: &str) -> PathBuf {
        let spec = self.work.join(format!("{name}.tla"));
        std::fs::write(&spec, tla).expect("write .tla");
        std::fs::write(self.work.join(format!("{name}.cfg")), cfg).expect("write .cfg");
        spec
    }

    fn cmd(&self, args: &[&str]) -> Command {
        let mut cmd = Command::new(&self.bin);
        cmd.args(args)
            .current_dir(&self.work)
            .env("PATH", "")
            .env("CARGO", "/nonexistent/cargo")
            .env("RUSTC", "/nonexistent/rustc")
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CACHE_DIR", &self.cache)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env_remove("RUSTC_WRAPPER")
            .env_remove("RUSTUP_TOOLCHAIN");
        cmd
    }

    fn check_jit(&self, spec: &Path) -> (Output, Value) {
        let out = self
            .cmd(&[
                "check",
                spec.to_str().expect("utf-8 path"),
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
            ])
            .env("WARPSPEC_TIER0", "off")
            .output()
            .expect("run isolated warpspec jit");
        let v = parse_json(&out);
        (out, v)
    }
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
        panic!(
            "stdout is not JSON ({e}): {stdout}\nstderr: {}",
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (
        v["stats"]["distinct"].as_u64().expect("distinct"),
        v["stats"]["generated"].as_u64().expect("generated"),
        v["stats"]["depth"].as_u64().expect("depth"),
    )
}

#[test]
fn single_binary_without_cargo_or_path_checks_all_modes() {
    let iso = Isolated::new();

    // 0. doctor reports ready with the built-in JIT and no Rust toolchain
    let doc_out = iso
        .cmd(&["doctor", "--json"])
        .output()
        .expect("run isolated doctor");
    assert_eq!(doc_out.status.code(), Some(0), "{doc_out:?}");
    let doc = parse_json(&doc_out);
    assert_eq!(doc["ok"], true, "{doc}");
<<<<<<< HEAD
    assert_eq!(doc["cpu"]["cranelift"]["ok"], true, "{doc}");
    assert_eq!(doc["runtime"]["embedded"], true, "{doc}");
    assert_eq!(doc["rust"]["cargo"], Value::Null, "{doc}");
    assert_eq!(doc["rust"]["rustc"], Value::Null, "{doc}");
    assert_eq!(doc["rust"]["available"], false, "{doc}");
||||||| 3e86a7b80
    assert_eq!(doc["jit"]["available"], true, "{doc}");
    assert_eq!(doc["runtime"]["available"], true, "{doc}");
    assert_eq!(doc["rust"]["cargo"], Value::Null, "{doc}");
    assert_eq!(doc["rust"]["rustc"], Value::Null, "{doc}");
    assert_eq!(doc["rust"]["available"], false, "{doc}");
=======
    assert_eq!(doc["jit"]["available"], true, "{doc}");
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

    // 1. JIT basic safety violation + trace
    let basic = iso.write_spec(
        "BasicJit",
        "---- MODULE BasicJit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let (out, v) = iso.check_jit(&basic);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(v["trace"].as_array().expect("trace").len(), 4, "{v}");

    // 2. VIEW deduplication under JIT
    let view = iso.write_spec(
        "ViewJit",
        "---- MODULE ViewJit ----\nEXTENDS Naturals\nVARIABLES x, step\nInit == x = 0 /\\ step = 0\nNext == x' = (x + 1) % 3 /\\ step' = (step + 1) % 10\nV == x\n====\n",
        "INIT Init\nNEXT Next\nVIEW V\n",
    );
    let (out, v) = iso.check_jit(&view);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (3, 4, 3), "{v}");

    // 3. >64-word state under JIT (5 functions x 60 entries x 16 bits > 64 words)
    let wide = iso.write_spec(
        "WideState",
        "---- MODULE WideState ----\n\
         EXTENDS Naturals\n\
         VARIABLES f1, f2, f3, f4, f5, k\n\
         Init == /\\ k = 0\n\
                 /\\ f1 = [i \\in 1..60 |-> i * 1000]\n\
                 /\\ f2 = [i \\in 1..60 |-> i * 1000]\n\
                 /\\ f3 = [i \\in 1..60 |-> i * 1000]\n\
                 /\\ f4 = [i \\in 1..60 |-> i * 1000]\n\
                 /\\ f5 = [i \\in 1..60 |-> i * 1000]\n\
         Next == /\\ k' = (k + 1) % 3\n\
                 /\\ f1' = [f1 EXCEPT ![1] = (k + 1) * 1000]\n\
                 /\\ f2' = [f2 EXCEPT ![1] = (k + 1) * 1000]\n\
                 /\\ f3' = [f3 EXCEPT ![1] = (k + 1) * 1000]\n\
                 /\\ f4' = [f4 EXCEPT ![1] = (k + 1) * 1000]\n\
                 /\\ f5' = [f5 EXCEPT ![1] = (k + 1) * 1000]\n\
         ====\n",
        "INIT Init\nNEXT Next\n",
    );
    let (out, v) = iso.check_jit(&wide);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    let words: u64 = v["model"]
        .as_str()
        .expect("model summary")
        .split_whitespace()
        .next()
        .expect("word count")
        .parse()
        .expect("numeric word count");
    assert!(words > 64, "expected >64-word state: {v}");
    assert_eq!(counts(&v), (4, 5, 4), "{v}");

    // 4. Interned values (Ty::Dyn arena) under JIT: heterogeneous records force arena handles
    let interned = iso.write_spec(
        "InternedDyn",
        "---- MODULE InternedDyn ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = [tag |-> \"num\", v |-> 0]\nNext == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])\n        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"set\", v |-> {1, 2}])\n        \\/ (x.tag = \"set\" /\\ x' = [tag |-> \"num\", v |-> 0])\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    let (out, v) = iso.check_jit(&interned);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (3, 4, 3), "{v}");

    // 5. Liveness (both passing and failing with lasso trace) under JIT
    let live_ok = iso.write_spec(
        "LiveOk",
        "---- MODULE LiveOk ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nReach2 == <>(x = 2)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Reach2\n",
    );
    let (out, v) = iso.check_jit(&live_ok);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (3, 4, 3), "{v}");

    let live_fail = iso.write_spec(
        "LiveFail",
        "---- MODULE LiveFail ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nReach2 == <>(x = 2)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Reach2\n",
    );
    let (out, v) = iso.check_jit(&live_fail);
    assert_eq!(out.status.code(), Some(13), "{v}");
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert!(v["lasso_trace"].is_object(), "{v}");

    // 6. Tier-0 (cold default check, no cache)
    let tier0 = iso.write_spec(
        "Tier0Cold",
        "---- MODULE Tier0Cold ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nInv == x < 4\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let out = iso
        .cmd(&[
            "check",
            tier0.to_str().expect("utf-8 path"),
            "--cpu",
            "--no-cache",
            "--json",
        ])
        .output()
        .expect("run isolated tier-0");
    let v = parse_json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(counts(&v), (4, 5, 4), "{v}");
}

/// Sending `SIGTERM` to `warpspec` while an in-process `IOExec` command is running must kill
/// the spawned `IOExec` child and its grandchildren cleanly without leaving an orphaned `sleep`
/// process alive
#[cfg(unix)]
#[test]
fn sigterm_during_ioexec_kills_child_process() {
    use std::os::unix::process::ExitStatusExt;
    use std::time::{Duration, Instant};

    fn alive(pid: i32) -> bool {
        #[cfg(target_os = "linux")]
        if let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) {
            return !stat
                .rsplit_once(") ")
                .is_some_and(|(_, rest)| rest.starts_with('Z') || rest.starts_with('X'));
        }
        // SAFETY: kill with signal 0 only checks process existence
        unsafe { libc::kill(pid, 0) == 0 }
    }

    let dir = tempfile::tempdir().expect("create temp dir");
    let cache = dir.path().join("cache");

    for backend in ["jit", "interp"] {
        let pid_file = dir.path().join(format!("sleep-{backend}.pid"));
        let mod_name = format!("SigtermIoExec_{backend}");
        let spec = dir.path().join(format!("{mod_name}.tla"));
        let cfg = dir.path().join(format!("{mod_name}.cfg"));
        std::fs::write(
            &spec,
            format!(
                "---- MODULE {mod_name} ----\n\
                 EXTENDS Naturals, IOUtils\n\
                 ASSUME IOExec(<<\"/bin/sh\", \"-c\", \"sleep 30 & echo $! > '{}'; wait\">>).exitValue = 0\n\
                 VARIABLE x\n\
                 Init == x = 0\n\
                 Next == UNCHANGED x\n\
                 ====\n",
                pid_file.display(),
            ),
        )
        .expect("write spec");
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").expect("write cfg");

        let mut cmd = Command::new(harness::program(backend));
        cmd.args([
            "check",
            spec.to_str().expect("utf-8"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
            "--cache-dir",
            cache.to_str().expect("utf-8"),
        ])
        .env("WARPSPEC_TIER0", "off")
        .env("WARPSPEC_NO_GPU", "1");
        let mut child = {
            let _guard = COPY_SPAWN_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            cmd.stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn warpspec")
        };

        let deadline = Instant::now() + Duration::from_secs(15);
        let sleep_pid: i32 = loop {
            if let Ok(text) = std::fs::read_to_string(&pid_file)
                && let Ok(pid) = text.trim().parse::<i32>()
            {
                break pid;
            }
            assert!(
                child.try_wait().expect("poll warpspec").is_none(),
                "{backend}: warpspec exited before IOExec wrote pidfile"
            );
            assert!(
                Instant::now() < deadline,
                "{backend}: timed out waiting for IOExec pidfile"
            );
            std::thread::sleep(Duration::from_millis(20));
        };
        assert!(alive(sleep_pid), "{backend}: sleep {sleep_pid} not alive");

        // SAFETY: sending SIGTERM to our direct child process
        let rc = unsafe { libc::kill(child.id() as i32, libc::SIGTERM) };
        assert_eq!(rc, 0, "{backend}: kill(SIGTERM) failed");

        let out = child.wait_with_output().expect("wait for warpspec");
        assert_eq!(
            out.status.signal(),
            Some(libc::SIGTERM),
            "{backend}: expected SIGTERM exit, got {:?}\nstderr: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );

        let kill_deadline = Instant::now() + Duration::from_secs(5);
        while alive(sleep_pid) {
            if Instant::now() >= kill_deadline {
                // SAFETY: clean up leaked sleeper before panicking
                unsafe { libc::kill(sleep_pid, libc::SIGKILL) };
                panic!("{backend}: IOExec sleep pid {sleep_pid} outlived warpspec after SIGTERM");
            }
            std::thread::sleep(Duration::from_millis(20));
        }
    }
}
