//! End-to-end checks of the `tlc`, `bench`, `scan-features` and `submit` commands: each runs
//! the built xtask binary against a scratch repository root, with fake `java`, `homebased`
//! and host binaries on PATH that record how they were called

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use tempfile::TempDir;
use uuid::{Uuid, Version};

/// Variables the commands read, cleared so the caller's environment can't leak into a test
const ENV_INPUTS: [&str; 19] = [
    "WARPSPEC_TLC_CACHE_DIR",
    "WARPSPEC_TLC_NO_CACHE",
    "JAVA_TOOL_OPTIONS",
    "_JAVA_OPTIONS",
    "JDK_JAVA_OPTIONS",
    "TLC_HEAP",
    "TLC_JAVA_OPTS",
    "TLC_METADIR",
    "ORACLE_CFGS",
    "ORACLE_JOBS",
    "ORACLE_TIMEOUT",
    "ORACLE_HEAP",
    "CPU_CMD",
    "HOST_BIN",
    "TLAMC_MODE",
    "GPU_TIMEOUT",
    "GPU_MEDIUM",
    "GPU_LOW",
    "XTASK_REPO_ROOT",
];

/// A scratch repository root plus a directory of fake programs put first on PATH
struct Sandbox {
    dir: TempDir,
}

impl Sandbox {
    fn new() -> Self {
        // the shell reports the physical working directory even if the temp root is a symlink
        let temp = std::env::temp_dir().canonicalize().expect("temp root");
        let sandbox = Self {
            dir: TempDir::new_in(temp).expect("temp dir"),
        };
        fs::create_dir_all(sandbox.bin()).expect("bin dir");
        fs::create_dir_all(sandbox.root()).expect("root dir");
        sandbox
    }

    fn root(&self) -> PathBuf {
        self.dir.path().join("repo")
    }

    fn bin(&self) -> PathBuf {
        self.dir.path().join("bin")
    }

    fn home(&self) -> PathBuf {
        self.dir.path().join("home")
    }

    fn write(&self, relative: &str, text: &str) -> PathBuf {
        let path = self.root().join(relative);
        write_file(&path, text);
        path
    }

    /// Installs an executable shell script `name` in the fake bin directory
    fn fake(&self, name: &str, script: &str) {
        let path = self.bin().join(name);
        write_executable(&path, script);
    }

    fn xtask(&self, args: &[&str]) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_xtask"));
        for name in ENV_INPUTS {
            cmd.env_remove(name);
        }

        let path = std::env::var("PATH").unwrap_or_default();
        cmd.args(args)
            .current_dir(self.root())
            .env("XTASK_REPO_ROOT", self.root())
            .env("HOME", self.home())
            .env("WARPSPEC_TLC_CACHE_DIR", self.dir.path().join("cache"))
            .env("PATH", format!("{}:{path}", self.bin().display()));
        cmd
    }
}

fn write_file(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().expect("parent")).expect("parent dir");
    fs::write(path, text).expect("write fixture");
}

fn write_executable(path: &Path, script: &str) {
    write_file(path, script);
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod");
}

fn run(cmd: &mut Command) -> Output {
    cmd.output().expect("run xtask")
}

fn stdout(out: &Output) -> String {
    String::from_utf8(out.stdout.clone()).expect("utf-8 stdout")
}

fn stderr(out: &Output) -> String {
    String::from_utf8(out.stderr.clone()).expect("utf-8 stderr")
}

fn assert_success(out: &Output) {
    assert!(
        out.status.success(),
        "xtask failed: {}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        stdout(out),
        stderr(out)
    );
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

/// A fake `java` printing its working directory and each argument, then TLC-like output with
/// the chatter a kept log drops, on both streams
const ECHO_JAVA: &str = r#"#!/usr/bin/env bash
echo "cwd=$PWD"
for a in "$@"; do echo "arg=$a"; done
echo "Parsing file /tmp/x/Naturals.tla"
echo "Semantic processing of module Naturals"
echo "Progress(3) at 2026-01-01 00:00:00: 9 states generated"
echo "Checkpointing of run states/x"
echo "Error: Invariant Safe is violated." >&2
echo "9 states generated, 5 distinct states found, 0 states left on queue."
exit "${FAKE_JAVA_EXIT:-0}"
"#;

fn java_args(stdout: &str) -> Vec<&str> {
    stdout
        .lines()
        .filter_map(|line| line.strip_prefix("arg="))
        .collect()
}

#[test]
fn tlc_run_execs_java_with_the_pinned_jars_and_flags() {
    let sb = Sandbox::new();
    sb.fake("java", ECHO_JAVA);
    let spec = sb.write("specs/demo/Demo.tla", "---- MODULE Demo ----\n====\n");
    let out = run(sb
        .xtask(&["tlc", "run", "3"])
        .arg(&spec)
        .args(["Demo.cfg", "-deadlock", "-depth", "5"])
        .env("TLC_JAVA_OPTS", " -Da=1   -Db=2 ")
        .env("TLC_HEAP", "2g")
        .env("TLC_METADIR", "/var/tmp/xtask-test-states"));
    assert_success(&out);

    let text = stdout(&out);
    let root = sb.root();
    let tools = root.join("tools");
    assert_eq!(
        text.lines().next().unwrap(),
        format!("cwd={}", root.join("specs/demo").display())
    );
    let args = java_args(&text);
    let metadir = args[15];
    assert!(
        metadir.starts_with("/var/tmp/xtask-test-states/Demo-w3-"),
        "metadir {metadir}"
    );
    assert!(metadir.rsplit('-').next().unwrap().parse::<u32>().is_ok());
    let expected = [
        "-XX:+UseParallelGC".to_owned(),
        "-Xmx2g".to_owned(),
        "-XX:MaxDirectMemorySize=24g".to_owned(),
        "-Da=1".to_owned(),
        "-Db=2".to_owned(),
        format!("-DTLA-Library={}", tools.join("tlapm-lib").display()),
        "-cp".to_owned(),
        format!(
            "{}:{}",
            tools.join("tla2tools.jar").display(),
            tools.join("CommunityModules-deps.jar").display()
        ),
        "tlc2.TLC".to_owned(),
        "-workers".to_owned(),
        "3".to_owned(),
        "-config".to_owned(),
        "Demo.cfg".to_owned(),
        "-cleanup".to_owned(),
        "-metadir".to_owned(),
    ];
    assert_eq!(
        args[..15],
        expected.iter().map(String::as_str).collect::<Vec<_>>()[..]
    );
    assert_eq!(args[16..], ["-deadlock", "-depth", "5", "Demo.tla"]);

    // flags win over the environment, and an empty variable means the default
    let out = run(sb
        .xtask(&["tlc", "run", "--heap", "7g", "auto"])
        .arg(&spec)
        .arg("Demo.cfg")
        .env("TLC_HEAP", "5g")
        .env("TLC_METADIR", ""));
    assert_success(&out);
    let text = stdout(&out);
    let args = java_args(&text);
    assert_eq!(args[1], "-Xmx7g");
    assert_eq!(args[8], "auto");
    assert!(
        args[13].starts_with("/var/tmp/tlc-states/Demo-wauto-"),
        "{}",
        args[14]
    );
}

#[test]
fn tlc_bench_keeps_a_filtered_log_with_wall_time() {
    let sb = Sandbox::new();
    sb.fake("java", ECHO_JAVA);
    sb.write("specs/demo/Demo.tla", "");
    let out = run(&mut sb.xtask(&[
        "tlc",
        "bench",
        "2",
        "specs/demo/Demo.tla",
        "Demo.cfg",
        "demo-w2",
        "-deadlock",
    ]));
    assert_success(&out);

    let log = read(&sb.root().join("results/tlc/demo-w2.log"));
    let lines: Vec<&str> = log.lines().collect();
    let header = regex::Regex::new(
        r"^host=\S+ date=\d{4}-\d\d-\d\d \d\d:\d\d:\d\d C[SD]T workers=2 cfg=Demo\.cfg$",
    )
    .unwrap();
    assert!(header.is_match(lines[0]), "header {:?}", lines[0]);
    assert!(lines[1].contains("load average"), "uptime {:?}", lines[1]);
    let body = &lines[2..];
    assert_eq!(
        body[0],
        format!("cwd={}", sb.root().join("specs/demo").display())
    );
    assert!(body.contains(&"arg=-deadlock"));
    assert!(body.contains(&"Error: Invariant Safe is violated."));
    assert!(body.contains(&"9 states generated, 5 distinct states found, 0 states left on queue."));
    for noise in [
        "Parsing file",
        "Semantic processing",
        "Progress(",
        "Checkpointing",
    ] {
        assert!(!log.contains(noise), "{noise} kept in the log");
    }

    let wall = regex::Regex::new(r"^wall_s=\d+\.\d$").unwrap();
    assert!(wall.is_match(body.last().unwrap()), "{:?}", body.last());
    // the console gets exactly what the log got after its header
    assert_eq!(stdout(&out).lines().collect::<Vec<_>>(), body);
}

#[test]
fn tlc_bench_exits_with_tlc_status_and_no_wall_time() {
    let sb = Sandbox::new();
    sb.fake("java", ECHO_JAVA);
    sb.write("specs/demo/Demo.tla", "");
    let out = run(sb
        .xtask(&[
            "tlc",
            "bench",
            "1",
            "specs/demo/Demo.tla",
            "Demo.cfg",
            "demo-fail",
        ])
        .env("FAKE_JAVA_EXIT", "12"));
    assert_eq!(out.status.code(), Some(12));
    let log = read(&sb.root().join("results/tlc/demo-fail.log"));
    assert!(log.contains("Error: Invariant Safe is violated."));
    assert!(!log.contains("wall_s="));
}

#[test]
fn tlc_profile_records_jfr_and_splits_it() {
    let sb = Sandbox::new();
    // JfrSplit runs through the same java; the fake tells the two calls apart by argument
    sb.fake(
        "java",
        r#"#!/usr/bin/env bash
if [[ $1 == *JfrSplit.java ]]; then echo "samples 0 of $2"; exit 0; fi
for a in "$@"; do echo "arg=$a"; done
"#,
    );
    sb.write("specs/demo/Demo.tla", "");
    let out = run(sb
        .xtask(&[
            "tlc",
            "profile",
            "4",
            "specs/demo/Demo.tla",
            "Demo.cfg",
            "demo-jfr",
        ])
        .env("TLC_JAVA_OPTS", "-Dkeep=1"));
    assert_success(&out);
    let jfr = sb.root().join("results/tlc/demo-jfr.jfr");
    let text = stdout(&out);
    let args = java_args(&text);
    assert_eq!(
        args[3],
        format!(
            "-XX:StartFlightRecording=filename={},settings=profile",
            jfr.display()
        )
    );
    assert_eq!(args[4], "-Dkeep=1");
    let split = read(&sb.root().join("results/tlc/demo-jfr-split.md"));
    assert_eq!(split, format!("samples 0 of {}\n", jfr.display()));
    assert!(text.ends_with(&format!("\n{split}")));
}

#[test]
fn examples_oracle_runs_uncounted_models_caches_and_retries_timeouts() {
    let sb = Sandbox::new();
    sb.fake(
        "java",
        r#"#!/usr/bin/env bash
if [[ $1 == -version ]]; then echo "test java"; exit 0; fi
echo "${!#}" >> "$XTASK_REPO_ROOT/calls"
if [[ ${!#} == Slow.tla ]]; then echo "Progress(1) at now: 3 states generated"; exec sleep 20; fi
echo "Starting..."
while [[ $1 != -teSpecOutDir && $# -gt 0 ]]; do shift; done
echo "Trace directory: $2"
echo "7 states generated, 4 distinct states found, 0 states left on queue."
echo "Model checking completed. No error has been found."
echo "warning on stderr" >&2
"#,
    );
    let ex = "corpus/examples/specifications";
    sb.write(
        &format!("{ex}/demo/manifest.json"),
        r#"{"modules": [
  {"path": "specifications/demo/Counted.tla", "features": [], "models": [
    {"path": "specifications/demo/Counted.cfg", "mode": "exhaustive search",
     "distinctStates": 4, "totalStates": 7, "stateDepth": 2}]},
  {"path": "specifications/demo/Compose.tla", "features": ["action composition"], "models": [
    {"path": "specifications/demo/Compose.cfg", "mode": "exhaustive search", "distinctStates": 4},
    {"path": "specifications/demo/Sim.cfg", "mode": {"simulate": {"traceCount": 5}}}]},
  {"path": "specifications/demo/sub/Slow.tla", "models": [
    {"path": "specifications/demo/sub/Slow.cfg", "mode": "exhaustive search"}]}
]}"#,
    );
    let jar = sb.write("tools/tla2tools.jar", "");
    zip::ZipWriter::new(fs::File::create(jar).unwrap())
        .finish()
        .unwrap();
    for spec in [
        "Counted.tla",
        "Compose.tla",
        "sub/Slow.tla",
        "Counted.cfg",
        "Compose.cfg",
        "sub/Slow.cfg",
    ] {
        sb.write(&format!("{ex}/demo/{spec}"), "");
    }

    let out = run(sb
        .xtask(&["tlc", "examples-oracle"])
        .env("ORACLE_TIMEOUT", "1"));
    assert_success(&out);
    assert_eq!(
        stdout(&out),
        "specifications/demo/Compose.cfg: 7 states generated, 4 distinct states found, 0 states left on queue.\n\
         specifications/demo/sub/Slow.cfg: ORACLE TIMEOUT after 1 s\n"
    );

    let logs = sb.root().join("results/tlc/examples");
    let root = sb.root();
    let tools = root.join("tools");
    let compose = read(&logs.join("demo_compose-w1.log"));
    let (prefix, rest) = compose.split_once(" -teSpecOutDir ").unwrap();
    let (scratch, suffix) = rest.split_once(" -metadir ").unwrap();
    assert_eq!(scratch, "<trace-dir>");
    let compose = format!("{prefix} -metadir {suffix}");
    let header = format!(
        "# java -XX:+UseParallelGC -Xmx6g -Dtlc2.tool.impl.Tool.cdot=true -cp {}:{}:{} tlc2.TLC \
         -workers 1 -config {} -cleanup -metadir /var/tmp/tlc-oracle/demo_compose Compose.tla\n",
        tools.join("tla2tools.jar").display(),
        tools.join("CommunityModules-deps.jar").display(),
        tools.join("tlapm-lib").display(),
        root.join(ex).join("demo/Compose.cfg").display()
    );
    // stdout then stderr, as the script concatenated them
    assert_eq!(
        compose,
        format!(
            "{header}Starting...\nTrace directory: <trace-dir>\n7 states generated, 4 distinct states found, 0 states left on queue.\n\
             Model checking completed. No error has been found.\nwarning on stderr\n"
        )
    );
    let slow = read(&logs.join("demo_sub_slow-w1.log"));
    assert!(
        slow.starts_with("# java -XX:+UseParallelGC -Xmx6g -cp "),
        "{slow}"
    );
    assert!(slow.ends_with("Progress(1) at now: 3 states generated\n\nORACLE TIMEOUT after 1 s\n"));

    // prove a hit by counting Java launches, not by trusting the old log
    let calls = root.join("calls");
    fs::write(&calls, "").unwrap();
    let out = run(sb.xtask(&["tlc", "examples-oracle", "--timeout", "1"]).env(
        "ORACLE_CFGS",
        "specifications/demo/Compose.cfg,specifications/demo/Counted.cfg",
    ));
    assert_success(&out);
    assert_eq!(
        stdout(&out),
        "specifications/demo/Counted.cfg: 7 states generated, 4 distinct states found, 0 states left on queue.\n\
         specifications/demo/Compose.cfg: 7 states generated, 4 distinct states found, 0 states left on queue.\n"
    );
    assert_eq!(read(&calls), "Counted.tla\n");
    assert!(read(&logs.join("demo_compose-w1.log")).contains("Trace directory: <trace-dir>\n"));
    let compose_only = [
        "tlc",
        "examples-oracle",
        "--cfgs",
        "specifications/demo/Compose.cfg",
    ];
    assert_success(&run(sb
        .xtask(&compose_only)
        .env("WARPSPEC_TLC_NO_CACHE", "1")));
    assert_eq!(read(&calls), "Counted.tla\nCompose.tla\n");
    sb.write(&format!("{ex}/demo/Compose.cfg"), "INIT NewInit\n");
    assert_success(&run(&mut sb.xtask(&compose_only)));
    assert_eq!(read(&calls), "Counted.tla\nCompose.tla\nCompose.tla\n");
    let retry = run(&mut sb.xtask(&[
        "tlc",
        "examples-oracle",
        "--timeout",
        "1",
        "--cfgs",
        "specifications/demo/sub/Slow.cfg",
    ]));
    assert_success(&retry);
    assert_eq!(
        stdout(&retry),
        "specifications/demo/sub/Slow.cfg: ORACLE TIMEOUT after 1 s\n"
    );
    assert_eq!(
        read(&calls),
        "Counted.tla\nCompose.tla\nCompose.tla\nSlow.tla\n"
    );
}

#[test]
fn bench_cpu_tees_the_host_json() {
    let sb = Sandbox::new();
    write_executable(
        &sb.home()
            .join(".cache/tla-gpu/target-host/release/warpspec-host"),
        "#!/usr/bin/env bash\nprintf '{\"cmd\": \"%s\", \"args\": \"%s\"}\\n' \"$1\" \"${*:2}\"\n",
    );
    let out = run(sb
        .xtask(&[
            "bench",
            "cpu",
            "lm-t",
            "--n",
            "4",
            "--max-clock",
            "5",
            "--inline",
        ])
        .env("CPU_CMD", "lm-cpu-bfs"));
    assert_success(&out);
    let json = "{\"cmd\": \"lm-cpu-bfs\", \"args\": \"--n 4 --max-clock 5 --inline\"}\n";
    assert_eq!(read(&sb.root().join("results/cpu/lm-t.json")), json);
    let text = stdout(&out);
    let (uptime, rest) = text.split_once('\n').unwrap();
    assert!(uptime.contains("load average"), "{uptime}");
    assert_eq!(rest, json);
}

#[test]
fn submit_gpu_writes_the_job_spec_and_submits_it() {
    let sb = Sandbox::new();
    let calls = sb.dir.path().join("homebased.calls");
    sb.fake(
        "homebased",
        &format!(
            "#!/usr/bin/env bash\nprintf '%s\\n' \"$@\" > {}\necho job-id-from-homebased\n",
            calls.display()
        ),
    );
    let out = run(sb
        .xtask(&["submit", "gpu", "lm big", "gencheck,genbench"])
        .env("GPU_TIMEOUT", "2h")
        .env("GPU_MEDIUM", "blocks it's merge"));
    assert_success(&out);
    assert_eq!(stdout(&out), "job-id-from-homebased\n");

    let args: Vec<String> = read(&calls).lines().map(str::to_owned).collect();
    assert_eq!(
        args[..5],
        ["resource", "job", "submit", "--job-id", args[4].as_str()]
    );
    let id = &args[4];
    let uuid = Uuid::parse_str(id).unwrap();
    assert_eq!(uuid.get_version(), Some(Version::Random));
    assert_eq!(uuid.to_string(), *id);
    let jobs = sb.root().join("jobs");
    let spec_path = jobs.join(format!("lm big-{}.json", &id[..8]));
    let log = jobs.join(format!("lm big-{}.log", &id[..8]));
    assert_eq!(
        args[5..],
        ["--spec", &spec_path.display().to_string(), "--quiet"]
    );
    assert_eq!(
        stderr(&out),
        format!("log: {} (priority medium, timeout 2h)\n", log.display())
    );

    let root = sb.root().display().to_string();
    let xtask_bin = env!("CARGO_BIN_EXE_xtask");
    let command = format!(
        "{xtask_bin} verify gpu-suite 'lm big' gencheck,genbench > '{}' 2>&1",
        log.display()
    );
    let expected = serde_json::json!({
        "api_version": 1,
        "name": "tla-gpu lm big (medium: blocks it's merge)",
        "cwd": root,
        "timeout": "2h",
        "priority": "medium",
        "preempt": {"mode": "wait"},
        "resource": "gpu0",
        "steps": [{"type": "task", "command": ["bash", "-c", command]}],
    });
    let spec: serde_json::Value = serde_json::from_str(&read(&spec_path)).unwrap();
    assert_eq!(spec, expected);
    // key order and indentation as json.dump(indent=2) wrote them
    assert!(read(&spec_path).starts_with("{\n  \"api_version\": 1,\n  \"name\": "));

    // a build phase is refused before anything is written or submitted
    fs::remove_file(&calls).unwrap();
    let out = run(&mut sb.xtask(&["submit", "gpu", "t", "check,build"]));
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("build is not a GPU phase"));
    assert!(!calls.exists());
}

#[test]
fn submit_cpu_wraps_the_command_in_a_niced_scope() {
    let sb = Sandbox::new();
    sb.fake("homebased", "#!/usr/bin/env bash\nprintf '%s\\n' \"$@\"\n");
    let out = run(&mut sb.xtask(&[
        "submit",
        "cpu",
        "sweep",
        "--timeout",
        "6h",
        "--after",
        "task-1",
        "--dry-run",
        "--",
        "bash",
        "-c",
        "echo ${x}",
    ]));
    assert_success(&out);
    assert_eq!(
        stdout(&out).lines().collect::<Vec<_>>(),
        [
            "task",
            "run",
            "--name",
            "sweep",
            "--timeout",
            "6h",
            "--after",
            "task-1",
            "--dry-run",
            "--",
            "systemd-run",
            "--user",
            "--scope",
            "-q",
            "--nice=10",
            "--expand-environment=no",
            "--",
            "bash",
            "-c",
            "echo ${x}",
        ]
    );

    // no command after `--` is a usage error, before homebased is called
    let out = run(&mut sb.xtask(&["submit", "cpu", "sweep", "--timeout", "6h"]));
    assert_eq!(out.status.code(), Some(2));
    assert!(
        stderr(&out).contains("usage: xtask submit cpu"),
        "{}",
        stderr(&out)
    );
    assert_eq!(stdout(&out), "");
}

/// A small corpus covering EXTENDS through an ancestor directory, nested comments, CRLF line
/// ends, liveness properties, cfg overrides and an unreadable model
fn scan_examples_fixture(sb: &Sandbox) -> PathBuf {
    let root = sb.root().join("examples");
    let files: [(&str, &str); 9] = [
        (
            "specifications/alpha/manifest.json",
            r#"{"modules": [
  {"path": "specifications/alpha/Alpha.tla", "features": ["pluscal"], "models": [
    {"path": "specifications/alpha/Alpha.cfg", "mode": "exhaustive search", "result": "success",
     "runtime": "00:00:01", "distinctStates": 12, "totalStates": 30, "stateDepth": 4},
    {"path": "specifications/alpha/AlphaSim.cfg", "mode": {"simulate": {"traceCount": 10}},
     "result": "success", "runtime": "00:00:05"}]},
  {"path": "specifications/alpha/Missing.tla", "features": [], "models": [
    {"path": "specifications/alpha/Missing.cfg", "mode": "exhaustive search", "result": "failure",
     "runtime": "00:00:00", "distinctStates": 99, "workers": 2}]}
]}"#,
        ),
        (
            "specifications/alpha/Alpha.tla",
            "---- MODULE Alpha ----\nEXTENDS Naturals, Sequences\n  , FiniteSetsExt, Helper\n\
             (* --algorithm alpha (* nested CHOOSE *) ENABLED *)\nVARIABLES x, q\n\
             Init == x = 0 /\\ q = <<>>\nNext == x' = x + 1 /\\ q' = Append(q, x) \\* ENABLED here\n\
             Spec == Init /\\ [][Next]_<<x, q>> /\\ WF_x(Next)\nLive == <>(x > 3)\nSafe == x \\in Nat\n====\n",
        ),
        (
            "specifications/Helper.tla",
            "---- MODULE Helper ----\nEXTENDS TLC\nMax(S) == CHOOSE m \\in S : \\A n \\in S : n <= m\n\
             R == [a |-> 1, b |-> \"s\"]\n====\n",
        ),
        (
            "specifications/alpha/Alpha.cfg",
            "SPECIFICATION Spec\nINVARIANT Safe\nPROPERTIES Live Safe\n",
        ),
        (
            "specifications/alpha/AlphaSim.cfg",
            "INIT Init\nNEXT Next\n",
        ),
        (
            "specifications/beta/manifest.json",
            r#"{"modules": [
  {"path": "specifications/beta/Beta.tla", "features": [], "models": [
    {"path": "specifications/beta/Beta.cfg", "mode": "exhaustive search", "result": "success",
     "runtime": "00:00:02", "distinctStates": 340, "workers": 1}]}
]}"#,
        ),
        (
            "specifications/beta/Beta.tla",
            "---- MODULE Beta ----\r\nEXTENDS Integers\r\nCONSTANT Proc\r\nVARIABLE f\r\n\
             Init == f = [p \\in Proc |-> 0]\r\nNext == f' = [f EXCEPT ![1] = @ + 1]\r\n\
             TypeOK == f \\in [Proc -> Int]\r\n====\r\n",
        ),
        (
            "specifications/beta/Beta.cfg",
            "CONSTANTS Proc <- MCProc\r\nSYMMETRY Sym\r\nINIT Init\r\nNEXT Next\r\n\
             INVARIANTS TypeOK\r\nCHECK_DEADLOCK FALSE\r\n",
        ),
        (
            "specifications/beta/tools/Override.java",
            "class Override {}\n",
        ),
    ];
    for (path, text) in files {
        write_file(&root.join(path), text);
    }

    root
}

// the expected outputs are what scripts/scan_features.py wrote for these fixtures before the
// port replaced it, with the error cell masked
const EXAMPLES_MODELS_TSV: &str = include_str!("fixtures/scan/examples-models.tsv");
const EXAMPLES_SUMMARY_MD: &str = include_str!("fixtures/scan/examples-summary.md");
const EXAMPLES_ORACLE_TSV: &str = include_str!("fixtures/scan/examples-oracle.tsv");
const INDUSTRIAL_MODELS_TSV: &str = include_str!("fixtures/scan/industrial-models.tsv");
const INDUSTRIAL_SUMMARY_MD: &str = include_str!("fixtures/scan/industrial-summary.md");

/// The error cell holds the reader's own message, which the fixtures leave out
fn without_error_cells(tsv: &str) -> String {
    tsv.lines()
        .map(|line| {
            let cells: Vec<&str> = line.split('\t').collect();
            match cells
                .iter()
                .position(|c| c.contains("NotFound") || c.contains("FileNotFoundError"))
            {
                Some(i) => {
                    let mut cells = cells.clone();
                    cells[i] = "<error>";
                    cells.join("\t")
                }
                None => line.to_owned(),
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

#[test]
fn scan_features_examples_matches_the_python_scan() {
    let sb = Sandbox::new();
    let corpus = scan_examples_fixture(&sb);
    let prefix = sb.root().join("out/examples");
    fs::create_dir_all(prefix.parent().unwrap()).unwrap();
    let out = run(sb
        .xtask(&["scan-features", "examples"])
        .arg(&corpus)
        .arg(&prefix));
    assert_success(&out);
    let models = read(&sb.root().join("out/examples-models.tsv"));
    assert_eq!(without_error_cells(&models), EXAMPLES_MODELS_TSV);
    assert!(
        models.contains("NotFound"),
        "the missing module's row records its error"
    );
    assert_eq!(
        read(&sb.root().join("out/examples-summary.md")),
        EXAMPLES_SUMMARY_MD
    );
    assert_eq!(
        read(&sb.root().join("out/examples-oracle.tsv")),
        EXAMPLES_ORACLE_TSV
    );
}

/// One directory per repository: a cfg beside its module, a cfg whose directory has one
/// module, one beside only an MC module (skipped), a cfg with no model keyword (skipped) and
/// a PlusCal spec
fn scan_industrial_fixture(sb: &Sandbox) -> PathBuf {
    let root = sb.root().join("repos");
    let files: [(&str, &str); 9] = [
        (
            "repo-a/specs/Foo.tla",
            "---- MODULE Foo ----\nEXTENDS Naturals, Common\nVARIABLE x\nInit == x = 0\n\
             Next == x' = (x + 1) % 3\nInv == x \\in 0..2\n====\n",
        ),
        (
            "repo-a/Common.tla",
            "---- MODULE Common ----\nEXTENDS SequencesExt\nAny == UNION {{1}}\n====\n",
        ),
        (
            "repo-a/specs/Foo.cfg",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "repo-a/other/Bar.cfg",
            "  SPECIFICATION Spec\nPROPERTY Prop\n",
        ),
        (
            "repo-a/other/Baz.tla",
            "---- MODULE Baz ----\nVARIABLE y\nSpec == y = 0 /\\ [][y' = y]_y\nProp == []<>(y = 0)\n====\n",
        ),
        ("repo-a/mc/X.cfg", "INIT Init\nNEXT Next\n"),
        ("repo-a/mc/MCX.tla", "---- MODULE MCX ----\n====\n"),
        (
            "repo-a/notes.cfg",
            "\\* INIT only in a comment\nCONSTANT N = 3\n",
        ),
        (
            "repo-b/Spec.tla",
            "---- MODULE Spec ----\n(* --fair algorithm spec *)\nVARIABLE pc\nInit == pc = \"a\"\n\
             Next == pc' = \"b\"\nSpec == Init /\\ [][Next]_pc /\\ SF_pc(Next)\n====\n",
        ),
    ];
    for (path, text) in files {
        write_file(&root.join(path), text);
    }

    write_file(
        &root.join("repo-b/Spec.cfg"),
        "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n",
    );
    root
}

#[test]
fn scan_features_industrial_matches_the_python_scan() {
    let sb = Sandbox::new();
    let corpus = scan_industrial_fixture(&sb);
    let out = run(sb
        .xtask(&["scan-features", "industrial"])
        .arg(&corpus)
        .arg("industrial"));
    assert_success(&out);
    assert_eq!(
        read(&sb.root().join("industrial-models.tsv")),
        INDUSTRIAL_MODELS_TSV
    );
    assert_eq!(
        read(&sb.root().join("industrial-summary.md")),
        INDUSTRIAL_SUMMARY_MD
    );

    // an unreadable cfg stops the scan instead of dropping its model from the totals
    let cfg = corpus.join("repo-b/Spec.cfg");
    fs::set_permissions(&cfg, fs::Permissions::from_mode(0o000)).expect("chmod");
    if fs::read(&cfg).is_ok() {
        // root reads it anyway, so there is no unreadable file to scan
        return;
    }

    let out = run(sb
        .xtask(&["scan-features", "industrial"])
        .arg(&corpus)
        .arg("industrial-unreadable"));
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("could not read"), "{}", stderr(&out));
    assert!(!sb.root().join("industrial-unreadable-models.tsv").exists());
}
