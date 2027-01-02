use serde_json::Value;
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};
use warpspec_cranelift::wscode::Artifact;

fn run_warpspec(
    root: &Path,
    cache: &Path,
    args: &[&str],
    env: &[(&str, &str)],
) -> (Option<i32>, Value) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(root)
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("XDG_CACHE_HOME")
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CACHE_DIR", cache)
        .args(args);
    for (k, v) in env {
        cmd.env(k, v);
    }
    let output = cmd.output().unwrap();
    let json: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\nstatus={:?}\nstdout={}\nstderr={}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (output.status.code(), json)
}

fn tla2tools_jar() -> Option<PathBuf> {
    let path = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tools/tla2tools.jar"));
    path.is_file().then_some(path)
}

fn has_java() -> bool {
    Command::new("java")
        .arg("-version")
        .output()
        .is_ok_and(|o| o.status.success())
}

struct TlcResult {
    exit_code: i32,
    generated: u64,
    distinct: u64,
    violated_invariant: Option<String>,
    stdout: String,
}

fn run_tlc(root: &Path, spec: &str, cfg: &str) -> Option<TlcResult> {
    let jar = tla2tools_jar()?;
    if !has_java() {
        return None;
    }
    let meta = root.join("tlc-meta");
    let _ = fs::remove_dir_all(&meta);
    let mut child = Command::new("java")
        .args(["-XX:+UseParallelGC", "-cp"])
        .arg(&jar)
        .args([
            "tlc2.TLC",
            "-cleanup",
            "-noGenerateSpecTE",
            "-workers",
            "1",
            "-metadir",
        ])
        .arg(&meta)
        .args(["-config", cfg, spec])
        .current_dir(root)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out_pipe = child.stdout.take().unwrap();
    let mut err_pipe = child.stderr.take().unwrap();
    let out_reader = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let err_reader = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });
    let deadline = Instant::now() + Duration::from_secs(30);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            let stdout = String::from_utf8_lossy(&out_reader.join().unwrap()).into_owned();
            let stderr = String::from_utf8_lossy(&err_reader.join().unwrap()).into_owned();
            panic!("TLC timed out after 30s on {spec}/{cfg}:\n{stdout}\n{stderr}");
        }
        thread::sleep(Duration::from_millis(25));
    };
    let stdout = String::from_utf8_lossy(&out_reader.join().unwrap()).into_owned();
    let stderr_bytes = err_reader.join().unwrap();
    let stderr = String::from_utf8_lossy(&stderr_bytes);
    let code = status.code().expect("tlc exit code");
    let mut generated = None;
    let mut distinct = None;
    let mut violated_invariant = None;
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("Error: Invariant ")
            && let Some(inv) = rest.strip_suffix(" is violated.")
        {
            violated_invariant = Some(inv.to_owned());
        }
        if line.contains("states generated,") && line.contains("distinct states found") {
            let parts: Vec<&str> = line.split_whitespace().collect();
            for (i, w) in parts.iter().enumerate() {
                if *w == "states" && parts.get(i + 1) == Some(&"generated,") && i > 0 {
                    generated = parts[i - 1].replace(',', "").parse::<u64>().ok();
                }
                if *w == "distinct" && parts.get(i + 1) == Some(&"states") && i > 0 {
                    distinct = parts[i - 1].replace(',', "").parse::<u64>().ok();
                }
            }
        }
    }
    Some(TlcResult {
        exit_code: code,
        generated: generated
            .unwrap_or_else(|| panic!("missing TLC generated count:\n{stdout}\n{stderr}")),
        distinct: distinct
            .unwrap_or_else(|| panic!("missing TLC distinct count:\n{stdout}\n{stderr}")),
        violated_invariant,
        stdout,
    })
}

fn decode_cached(cache: &Path, key: &str) -> Artifact {
    let bytes = fs::read(cache.join(format!("v1/code/{key}.wscode"))).unwrap();
    // SAFETY: decoded from the .wscode image this test binary just wrote
    unsafe { Artifact::decode(&bytes, key.as_bytes()) }.unwrap()
}

#[test]
fn interned_arena_warm_fast_path_persists_traced_and_respects_cache_policies() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");

    // 1. Interned-arena passing model
    fs::write(
        root.join("ArenaWarm.tla"),
        "\
---- MODULE ArenaWarm ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x.v < 3 /\\ x' = [tag |-> \"num\", v |-> x.v + 1])
        \\/ (x.tag = \"num\" /\\ x.v = 3 /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"set\", v |-> {1, 2}])
        \\/ (x.tag = \"set\" /\\ x' = [tag |-> \"num\", v |-> 0])
Inv == x.tag \\in {\"num\", \"seq\", \"set\"}
====
",
    )
    .unwrap();
    fs::write(
        root.join("ArenaWarm.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    if let Some(tlc) = run_tlc(root, "ArenaWarm.tla", "ArenaWarm.cfg") {
        assert_eq!(tlc.exit_code, 0, "{}", tlc.stdout);
        assert_eq!(tlc.distinct, 6, "{}", tlc.stdout);
        assert_eq!(tlc.generated, 7, "{}", tlc.stdout);
    }

    // --no-cache, --cache-max 0, and WARPSPEC_CODE_CACHE_MAX=0 bypass cache writes completely
    for (extra, env) in [
        (&["--no-cache"][..], &[][..]),
        (&["--cache-max", "0"][..], &[][..]),
        (&[][..], &[("WARPSPEC_CODE_CACHE_MAX", "0")][..]),
    ] {
        let mut args = vec![
            "check",
            "ArenaWarm.tla",
            "ArenaWarm.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "1",
            "--json",
        ];
        args.extend_from_slice(extra);
        let (code, rep) = run_warpspec(root, &cache, &args, env);
        assert_eq!(code, Some(0), "{rep}");
        assert_eq!(rep["stats"]["distinct"], 6, "{rep}");
        assert_eq!(rep["stats"]["generated"], 7, "{rep}");
        assert!(rep["cache"].is_null(), "{rep}");
        assert!(!cache.join("v1/code").exists());
        assert!(!cache.join("v1/warm").exists());
    }

    // Cold run compiles model, lazily compiles traced on row 0, persists traced, and writes .wswarm
    let base_args = [
        "check",
        "ArenaWarm.tla",
        "ArenaWarm.cfg",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--threads",
        "1",
        "--json",
    ];
    let (c_cold, cold) = run_warpspec(root, &cache, &base_args, &[]);
    assert_eq!(c_cold, Some(0), "{cold}");
    assert_eq!(cold["stats"]["distinct"], 6, "{cold}");
    assert_eq!(cold["stats"]["generated"], 7, "{cold}");
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    assert_eq!(cold["cache"]["inputs_hit"], false, "{cold}");
    let key = cold["cache"]["key"].as_str().unwrap().to_owned();
    assert!(
        decode_cached(&cache, &key).model.has_traced(),
        "cold interned-arena run must persist lazily built traced image into .wscode"
    );
    assert_eq!(fs::read_dir(cache.join("v1/warm")).unwrap().count(), 1);

    // Warm run takes the pre-startup warm fast path across thread counts and auto/jit modes
    for (backend, threads) in [("jit", "1"), ("jit", "4"), ("auto", "1"), ("auto", "4")] {
        let args = [
            "check",
            "ArenaWarm.tla",
            "ArenaWarm.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            threads,
            "--json",
        ];
        let (c_warm, warm) = run_warpspec(root, &cache, &args, &[]);
        assert_eq!(c_warm, Some(0), "{backend}/{threads}: {warm}");
        assert_eq!(warm["cpu_backend"], "jit", "{backend}/{threads}: {warm}");
        assert_eq!(warm["stats"]["distinct"], 6, "{warm}");
        assert_eq!(warm["stats"]["generated"], 7, "{warm}");
        assert_eq!(warm["cache"]["hit"], true, "{warm}");
        assert_eq!(warm["cache"]["inputs_hit"], false, "{warm}");
        assert_eq!(warm["cache"]["key"], key, "{warm}");
        assert_eq!(
            warm["timings"]["generate_s"].as_f64().unwrap(),
            0.0,
            "{warm}"
        );
        assert_eq!(warm["timings"]["build_s"].as_f64().unwrap(), 0.0, "{warm}");
        assert!(
            warm["notes"]
                .as_array()
                .unwrap()
                .iter()
                .any(|n| n == "Interned values are held as handles"),
            "warm fast path must preserve interned-handles note: {warm}"
        );
    }

    // 2. Non-arena passing model must NOT eagerly compile or persist trace walks on cold run
    fs::write(
        root.join("PlainPass.tla"),
        "---- MODULE PlainPass ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 5\n====\n",
    )
    .unwrap();
    fs::write(
        root.join("PlainPass.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let (c_plain, plain) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "PlainPass.tla",
            "PlainPass.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_plain, Some(0), "{plain}");
    let plain_key = plain["cache"]["key"].as_str().unwrap();
    assert!(
        !decode_cached(&cache, plain_key).model.has_traced(),
        "passing non-arena model must not eagerly compile traced image into .wscode"
    );
}

#[test]
fn interned_arena_first_state_violation_matches_tlc_cold_and_warm() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");

    // Interned-arena model whose invariant fails in the first state's successors; the second
    // disjunct on row 0 is also valid so exact TLC branch order determines the counterexample
    fs::write(
        root.join("FirstStateArenaViol.tla"),
        "\
---- MODULE FirstStateArenaViol ----
EXTENDS Naturals, Sequences
VARIABLES tag, payload
Init == tag = \"init\" /\\ payload = [kind |-> \"num\", v |-> 0]
BadFirst == tag = \"init\" /\\ tag' = \"bad\" /\\ payload' = [kind |-> \"seq\", v |-> <<1, 2>>]
GoodSecond == tag = \"init\" /\\ tag' = \"ok\" /\\ payload' = [kind |-> \"set\", v |-> {1, 2}]
Loop == tag # \"init\" /\\ tag' = tag /\\ payload' = payload
Next == BadFirst \\/ GoodSecond \\/ Loop
Inv == tag # \"bad\"
====
",
    )
    .unwrap();
    fs::write(
        root.join("FirstStateArenaViol.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // Ground truth from pinned TLC faafd17 (verified live when tla2tools.jar + java are present)
    let (expected_code, expected_generated, expected_distinct) =
        if let Some(tlc) = run_tlc(root, "FirstStateArenaViol.tla", "FirstStateArenaViol.cfg") {
            assert_eq!(tlc.exit_code, 12, "{}", tlc.stdout);
            assert_eq!(
                tlc.violated_invariant.as_deref(),
                Some("Inv"),
                "{}",
                tlc.stdout
            );
            assert!(
                tlc.stdout.contains("tag = \"bad\"") && tlc.stdout.contains("<<1, 2>>"),
                "expected first-state BadFirst trace from TLC:\n{}",
                tlc.stdout
            );
            (tlc.exit_code, tlc.generated, tlc.distinct)
        } else {
            (12, 2, 2)
        };

    let check = |backend: &str, extra: &[&str]| {
        let mut args = vec![
            "check",
            "FirstStateArenaViol.tla",
            "FirstStateArenaViol.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ];
        args.extend_from_slice(extra);
        run_warpspec(root, &cache, &args, &[])
    };

    // Cold run: reports exact TLC violation, persists traced into .wscode, writes no .wswarm
    let (c_cold, cold) = check("jit", &[]);
    assert_eq!(c_cold, Some(expected_code), "{cold}");
    assert_eq!(cold["result"], "violation", "{cold}");
    assert_eq!(cold["violation"]["property"], "Inv", "{cold}");
    assert_eq!(
        cold["compiled_bfs"]["generated"], expected_generated,
        "{cold}"
    );
    assert_eq!(
        cold["compiled_bfs"]["distinct"], expected_distinct,
        "{cold}"
    );
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    let trace = cold["trace"].as_array().unwrap();
    assert_eq!(trace.len(), 2, "{cold}");
    assert_eq!(trace[0]["vars"]["tag"], "init", "{cold}");
    assert_eq!(trace[1]["vars"]["tag"], "bad", "{cold}");
    assert_eq!(
        trace[1]["vars"]["payload"]["v"],
        serde_json::json!([1, 2]),
        "{cold}"
    );
    let key = cold["cache"]["key"].as_str().unwrap().to_owned();
    assert!(
        decode_cached(&cache, &key).model.has_traced(),
        "cold first-state violation must persist lazily compiled traced image"
    );
    assert!(
        !cache.join("v1/warm").exists()
            || fs::read_dir(cache.join("v1/warm"))
                .unwrap()
                .next()
                .is_none(),
        "violating model must not write a passing .wswarm entry"
    );

    // Warm runs in both jit and auto hit the upgraded .wscode with zero compile time and match
    // cold/TLC counts and trace exactly
    for backend in ["jit", "auto"] {
        let (c_warm, warm) = check(backend, &[]);
        assert_eq!(c_warm, Some(expected_code), "{backend}: {warm}");
        assert_eq!(warm["cpu_backend"], "jit", "{backend}: {warm}");
        assert_eq!(warm["result"], "violation", "{backend}: {warm}");
        assert_eq!(warm["violation"], cold["violation"], "{backend}: {warm}");
        assert_eq!(
            warm["compiled_bfs"]["generated"], expected_generated,
            "{backend}: {warm}"
        );
        assert_eq!(
            warm["compiled_bfs"]["distinct"], expected_distinct,
            "{backend}: {warm}"
        );
        assert_eq!(
            warm["compiled_bfs"], cold["compiled_bfs"],
            "{backend}: {warm}"
        );
        assert_eq!(warm["trace"], cold["trace"], "{backend}: {warm}");
        assert_eq!(warm["cache"]["hit"], true, "{backend}: {warm}");
        assert_eq!(warm["cache"]["key"], key, "{backend}: {warm}");
        assert_eq!(
            warm["timings"]["generate_s"].as_f64().unwrap(),
            0.0,
            "{backend}: {warm}"
        );
        assert_eq!(
            warm["timings"]["build_s"].as_f64().unwrap(),
            0.0,
            "{backend}: {warm}"
        );
    }
}

#[test]
fn check_and_conform_keep_distinct_cache_keys_on_interned_arena_model() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");

    fs::write(
        root.join("ConformArena.tla"),
        "\
---- MODULE ConformArena ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"num\", v |-> 0])
====
",
    )
    .unwrap();
    fs::write(
        root.join("ConformArena.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    fs::write(
        root.join("trace.jsonl"),
        "{\"x\":{\"tag\":\"num\",\"v\":0}}\n{\"x\":{\"tag\":\"seq\",\"v\":[1,2]}}\n",
    )
    .unwrap();

    // check (Streaming plan) writes its .wscode (upgraded with traced) + .wswarm
    let (c_check, check_rep) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ConformArena.tla",
            "ConformArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_check, Some(0), "{check_rep}");
    assert_eq!(check_rep["stats"]["distinct"], 2, "{check_rep}");
    let check_key = check_rep["cache"]["key"].as_str().unwrap().to_owned();
    assert!(decode_cached(&cache, &check_key).model.has_traced());

    // conform (Buffered plan) uses a separate cache key and never collides with check's streaming key
    let (c_conf, conf_rep) = run_warpspec(
        root,
        &cache,
        &[
            "conform",
            "ConformArena.tla",
            "ConformArena.cfg",
            "trace.jsonl",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_conf, Some(0), "{conf_rep}");
    assert_eq!(conf_rep["verdict"], "conforms", "{conf_rep}");

    let code_entries: Vec<PathBuf> = fs::read_dir(cache.join("v1/code"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(
        code_entries.len(),
        2,
        "check (Streaming) and conform (Buffered) must keep distinct .wscode entries: {code_entries:?}"
    );

    // Repeat check still hits its own upgraded streaming key cleanly
    let (c_warm, warm_rep) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ConformArena.tla",
            "ConformArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_warm, Some(0), "{warm_rep}");
    assert_eq!(warm_rep["cache"]["hit"], true, "{warm_rep}");
    assert_eq!(warm_rep["cache"]["key"], check_key, "{warm_rep}");
    assert_eq!(
        warm_rep["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{warm_rep}"
    );
    assert_eq!(
        warm_rep["timings"]["build_s"].as_f64().unwrap(),
        0.0,
        "{warm_rep}"
    );
}

#[test]
fn cache_corruption_truncation_and_concurrent_writes_stay_safe() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");

    fs::write(
        root.join("ConcurrentArena.tla"),
        "\
---- MODULE ConcurrentArena ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x.v < 4 /\\ x' = [tag |-> \"num\", v |-> x.v + 1])
        \\/ (x.tag = \"num\" /\\ x.v = 4 /\\ x' = [tag |-> \"seq\", v |-> <<1, 2, 3>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"num\", v |-> 0])
====
",
    )
    .unwrap();
    fs::write(
        root.join("ConcurrentArena.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // 4 concurrent cold processes race to compile, persist traced, and write .wswarm
    let run_parallel = |n: usize| {
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..n)
                .map(|_| {
                    scope.spawn(|| {
                        run_warpspec(
                            root,
                            &cache,
                            &[
                                "check",
                                "ConcurrentArena.tla",
                                "ConcurrentArena.cfg",
                                "--cpu",
                                "--cpu-backend",
                                "jit",
                                "--threads",
                                "1",
                                "--json",
                            ],
                            &[],
                        )
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect::<Vec<_>>()
        })
    };

    let cold_runs = run_parallel(4);
    let key = cold_runs[0].1["cache"]["key"].as_str().unwrap().to_owned();
    for (code, rep) in &cold_runs {
        assert_eq!(*code, Some(0), "{rep}");
        assert_eq!(rep["stats"]["distinct"], 6, "{rep}");
        assert_eq!(rep["stats"]["generated"], 7, "{rep}");
        assert_eq!(rep["cache"]["key"], key, "{rep}");
    }
    assert!(decode_cached(&cache, &key).model.has_traced());

    // 4 concurrent warm processes all hit cleanly
    let warm_runs = run_parallel(4);
    for (code, rep) in &warm_runs {
        assert_eq!(*code, Some(0), "{rep}");
        assert_eq!(rep["stats"]["distinct"], 6, "{rep}");
        assert_eq!(rep["stats"]["generated"], 7, "{rep}");
        assert_eq!(rep["cache"]["hit"], true, "{rep}");
        assert_eq!(rep["timings"]["generate_s"].as_f64().unwrap(), 0.0, "{rep}");
        assert_eq!(rep["timings"]["build_s"].as_f64().unwrap(), 0.0, "{rep}");
    }

    // Truncated .wscode, corrupt .wsmeta, and corrupt .wswarm all recover cleanly without panicking
    let code_path = cache.join(format!("v1/code/{key}.wscode"));
    let meta_path = cache.join(format!("v1/meta/{key}.wsmeta"));
    let warm_path = fs::read_dir(cache.join("v1/warm"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let full_bytes = fs::read(&code_path).unwrap();

    // Truncate .wscode to half its length
    fs::write(&code_path, &full_bytes[..full_bytes.len() / 2]).unwrap();
    let (c_trunc, r_trunc) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ConcurrentArena.tla",
            "ConcurrentArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_trunc, Some(0), "{r_trunc}");
    assert_eq!(r_trunc["stats"]["distinct"], 6, "{r_trunc}");
    assert!(decode_cached(&cache, &key).model.has_traced());

    // Corrupt .wsmeta
    fs::write(&meta_path, b"bad meta").unwrap();
    let (c_meta, r_meta) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ConcurrentArena.tla",
            "ConcurrentArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_meta, Some(0), "{r_meta}");
    assert_eq!(r_meta["stats"]["distinct"], 6, "{r_meta}");

    // Corrupt .wswarm
    fs::write(&warm_path, b"bad warm").unwrap();
    let (c_warm_bad, r_warm_bad) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ConcurrentArena.tla",
            "ConcurrentArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_warm_bad, Some(0), "{r_warm_bad}");
    assert_eq!(r_warm_bad["stats"]["distinct"], 6, "{r_warm_bad}");
    assert_eq!(r_warm_bad["cache"]["hit"], true, "{r_warm_bad}");
}

#[test]
fn warm_interned_arena_respects_view_compact_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");

    fs::write(
        root.join("ViewArena.tla"),
        "\
---- MODULE ViewArena ----
EXTENDS Naturals, Sequences
VARIABLES x, y
Init == x = [tag |-> \"num\", v |-> 0] /\\ y = 0
Next == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>] /\\ y' = (y + 1) % 2)
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"num\", v |-> 0] /\\ y' = (y + 1) % 2)
V == x
====
",
    )
    .unwrap();
    fs::write(
        root.join("ViewArena.cfg"),
        "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // Warm the cache with a normal passing check (persists traced + .wswarm)
    let (c1, r1) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ViewArena.tla",
            "ViewArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
        ],
        &[],
    );
    assert_eq!(c1, Some(0), "{r1}");
    assert_eq!(r1["stats"]["distinct"], 2, "{r1}");
    assert_eq!(fs::read_dir(cache.join("v1/warm")).unwrap().count(), 1);

    // Warm run with --compact 64 must NOT accept VIEW under --compact; must match --no-cache
    let (c_warm, r_warm) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ViewArena.tla",
            "ViewArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--compact",
            "64",
            "--json",
        ],
        &[],
    );
    let (c_cold, r_cold) = run_warpspec(
        root,
        &cache,
        &[
            "check",
            "ViewArena.tla",
            "ViewArena.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--compact",
            "64",
            "--no-cache",
            "--json",
        ],
        &[],
    );
    assert_eq!(c_cold, Some(1), "{r_cold}");
    assert_eq!(c_warm, c_cold, "{r_warm} vs {r_cold}");
    assert_eq!(r_warm["result"], "stopped", "{r_warm}");
    assert_eq!(r_warm["error"], r_cold["error"], "{r_warm} vs {r_cold}");
}

#[test]
fn non_traced_build_only_never_downgrades_cached_traced_image_or_meta() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");

    fs::write(
        root.join("BuildRaceArena.tla"),
        "\
---- MODULE BuildRaceArena ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x.v < 3 /\\ x' = [tag |-> \"num\", v |-> x.v + 1])
        \\/ (x.tag = \"num\" /\\ x.v = 3 /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"set\", v |-> {1, 2}])
        \\/ (x.tag = \"set\" /\\ x' = [tag |-> \"num\", v |-> 0])
Inv == x.tag \\in {\"num\", \"seq\", \"set\"}
====
",
    )
    .unwrap();
    fs::write(
        root.join("BuildRaceArena.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // 1. Cold check upgrades .wscode with trace walks and writes paired .wsmeta + .wswarm
    let check_args = [
        "check",
        "BuildRaceArena.tla",
        "BuildRaceArena.cfg",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--threads",
        "1",
        "--json",
    ];
    let build_only_args = [
        "check",
        "BuildRaceArena.tla",
        "BuildRaceArena.cfg",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--threads",
        "1",
        "--build-only",
        "--json",
    ];
    let (c_cold, cold) = run_warpspec(root, &cache, &check_args, &[]);
    assert_eq!(c_cold, Some(0), "{cold}");
    let key = cold["cache"]["key"].as_str().unwrap().to_owned();
    let code_path = cache.join(format!("v1/code/{key}.wscode"));
    let meta_path = cache.join(format!("v1/meta/{key}.wsmeta"));
    let upgraded_code = fs::read(&code_path).unwrap();
    let upgraded_meta = fs::read(&meta_path).unwrap();
    assert!(decode_cached(&cache, &key).model.has_traced());

    // Running --build-only after a traced upgrade must leave both .wscode and .wsmeta intact
    let (c_build, build_rep) = run_warpspec(root, &cache, &build_only_args, &[]);
    assert_eq!(c_build, Some(0), "{build_rep}");
    assert_eq!(fs::read(&code_path).unwrap(), upgraded_code);
    assert_eq!(fs::read(&meta_path).unwrap(), upgraded_meta);

    // 2. Race concurrent --build-only and normal checks on a fresh cache; once a check upgrades
    // .wscode, no concurrent --build-only may downgrade it or write stale metadata
    let race_cache = root.join("race-cache");
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for i in 0..4 {
            let args: &[&str] = if i % 2 == 0 {
                &build_only_args
            } else {
                &check_args
            };
            handles.push(scope.spawn(|| run_warpspec(root, &race_cache, args, &[])));
        }
        for handle in handles {
            let (code, rep) = handle.join().unwrap();
            assert_eq!(code, Some(0), "{rep}");
        }
    });
    assert!(
        decode_cached(&race_cache, &key).model.has_traced(),
        "concurrent --build-only must never leave .wscode downgraded without trace walks"
    );

    let (c_warm, warm) = run_warpspec(root, &race_cache, &check_args, &[]);
    assert_eq!(c_warm, Some(0), "{warm}");
    assert_eq!(warm["stats"]["distinct"], 6, "{warm}");
    assert_eq!(warm["stats"]["generated"], 7, "{warm}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(
        warm["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{warm}"
    );
    assert_eq!(warm["timings"]["build_s"].as_f64().unwrap(), 0.0, "{warm}");
}

#[test]
fn tight_code_cache_budget_preserves_original_pair_when_traced_pair_exceeds_limit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    fs::write(
        root.join("TightBudgetArena.tla"),
        "\
---- MODULE TightBudgetArena ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x.v < 3 /\\ x' = [tag |-> \"num\", v |-> x.v + 1])
        \\/ (x.tag = \"num\" /\\ x.v = 3 /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"set\", v |-> {1, 2}])
        \\/ (x.tag = \"set\" /\\ x' = [tag |-> \"num\", v |-> 0])
Inv == x.tag \\in {\"num\", \"seq\", \"set\"}
====
",
    )
    .unwrap();
    fs::write(
        root.join("TightBudgetArena.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let check_args = [
        "check",
        "TightBudgetArena.tla",
        "TightBudgetArena.cfg",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--threads",
        "1",
        "--json",
    ];
    let build_only_args = [
        "check",
        "TightBudgetArena.tla",
        "TightBudgetArena.cfg",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--threads",
        "1",
        "--build-only",
        "--json",
    ];

    // Measure exact bare pair size and upgraded pair size
    let bare_cache = root.join("bare-measure");
    let (c_bare, bare_rep) = run_warpspec(root, &bare_cache, &build_only_args, &[]);
    assert_eq!(c_bare, Some(0), "{bare_rep}");
    let key = bare_rep["cache"]["key"].as_str().unwrap().to_owned();
    let bare_code_len = fs::metadata(bare_cache.join(format!("v1/code/{key}.wscode")))
        .unwrap()
        .len();
    let bare_meta_len = fs::metadata(bare_cache.join(format!("v1/meta/{key}.wsmeta")))
        .unwrap()
        .len();

    let full_cache = root.join("full-measure");
    let (c_full, full_rep) = run_warpspec(root, &full_cache, &check_args, &[]);
    assert_eq!(c_full, Some(0), "{full_rep}");
    let upgraded_code_len = fs::metadata(full_cache.join(format!("v1/code/{key}.wscode")))
        .unwrap()
        .len();
    let upgraded_meta_len = fs::metadata(full_cache.join(format!("v1/meta/{key}.wsmeta")))
        .unwrap()
        .len();
    assert!(
        upgraded_code_len > bare_code_len,
        "upgraded traced image must be larger than bare image"
    );

    // Choose a budget that fits bare (.wscode + .wsmeta) AND fits upgraded .wscode alone,
    // but does NOT fit upgraded (.wscode + .wsmeta): upgrade must refuse without evicting .wsmeta
    let tight_limit = upgraded_code_len.max(bare_code_len + bare_meta_len);
    assert!(
        tight_limit < upgraded_code_len + upgraded_meta_len,
        "fixture sizes must leave a gap between image-only and pair budgets: bare=({bare_code_len}+{bare_meta_len}), upgraded=({upgraded_code_len}+{upgraded_meta_len})"
    );
    let tight_limit_str = tight_limit.to_string();
    let tight_env = [("WARPSPEC_CODE_CACHE_MAX", tight_limit_str.as_str())];

    let tight_cache = root.join("tight-cache");
    let (c_cold, cold) = run_warpspec(root, &tight_cache, &check_args, &tight_env);
    assert_eq!(c_cold, Some(0), "{cold}");
    assert_eq!(cold["stats"]["distinct"], 6, "{cold}");
    assert_eq!(cold["stats"]["generated"], 7, "{cold}");
    assert!(
        !decode_cached(&tight_cache, &key).model.has_traced(),
        "upgrade must be skipped when upgraded image + metadata exceeds WARPSPEC_CODE_CACHE_MAX"
    );
    assert!(
        tight_cache.join(format!("v1/meta/{key}.wsmeta")).is_file(),
        "original .wsmeta must remain intact instead of being evicted by post-upgrade trim"
    );

    // Repeat warm check under the same tight budget must keep zero generation time
    let (c_warm, warm) = run_warpspec(root, &tight_cache, &check_args, &tight_env);
    assert_eq!(c_warm, Some(0), "{warm}");
    assert_eq!(warm["stats"]["distinct"], 6, "{warm}");
    assert_eq!(warm["stats"]["generated"], 7, "{warm}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(
        warm["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "preserving original .wsmeta must keep repeat generation time at 0: {warm}"
    );
    // the limit kept the trace code out, so the search has it compiled again, and that time is
    // the build's
    assert!(warm["timings"]["build_s"].as_f64().unwrap() > 0.0, "{warm}");

    // Once the budget fits the combined upgraded pair, upgrade commits and keeps both files
    let pair_limit_str = (upgraded_code_len + upgraded_meta_len).to_string();
    let pair_env = [("WARPSPEC_CODE_CACHE_MAX", pair_limit_str.as_str())];
    let pair_cache = root.join("pair-cache");
    let (c_pair_cold, pair_cold) = run_warpspec(root, &pair_cache, &check_args, &pair_env);
    assert_eq!(c_pair_cold, Some(0), "{pair_cold}");
    assert!(
        decode_cached(&pair_cache, &key).model.has_traced(),
        "combined pair budget must allow traced upgrade"
    );
    assert!(
        pair_cache.join(format!("v1/meta/{key}.wsmeta")).is_file(),
        "combined pair budget must retain .wsmeta after trim"
    );
    let (c_pair_warm, pair_warm) = run_warpspec(root, &pair_cache, &check_args, &pair_env);
    assert_eq!(c_pair_warm, Some(0), "{pair_warm}");
    assert_eq!(pair_warm["cache"]["hit"], true, "{pair_warm}");
    assert_eq!(
        pair_warm["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{pair_warm}"
    );
    assert_eq!(
        pair_warm["timings"]["build_s"].as_f64().unwrap(),
        0.0,
        "{pair_warm}"
    );
}
