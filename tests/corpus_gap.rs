//! Interpreter checks for the corpus models that use module-scoped overrides,
//! local definitions, graph layout or a trace read during startup, and compiled checks of
//! the models whose branches and recursion the compiler must not copy

use std::path::Path;

use warpspec_interp::{Limits, Options, Recorded, RunConfig, Stop, Verdict, check_with};

#[path = "../crates/interp/tests/support/effects.rs"]
mod effects;

fn model(directory: &str, name: &str, suffix: &str, counts: Option<(u64, u64, u64)>) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("corpus/examples/specifications")
        .join(directory);
    let result = check_with(
        &dir.join(format!("{name}.tla")),
        &dir.join(format!("{name}{suffix}.cfg")),
        RunConfig {
            grant: Recorded::default(),
            options: Options::default(),
            limits: Limits {
                max_distinct: counts.is_none().then_some(100),
                ..Limits::default()
            },
        },
    );
    match counts {
        Some(want) => {
            let r = result.unwrap();
            assert_eq!(r.verdict, Verdict::Passed);
            assert_eq!((r.stats.generated, r.stats.distinct, r.stats.depth), want);
            assert!(r.trace.is_none());
        }
        // the large models must reach the state limit, even on a slow machine
        None => assert_eq!(
            result,
            Err(Stop::Limit("more than 100 distinct states".into()))
        ),
    }
}

#[test]
fn least_circular_substring_small() {
    model(
        "LeastCircularSubstring",
        "MCLeastCircularSubstring",
        "Small",
        Some((8681, 8554, 95)),
    );
}

#[test]
fn least_circular_substring_medium() {
    model(
        "LeastCircularSubstring",
        "MCLeastCircularSubstring",
        "Medium",
        None,
    );
}

#[test]
fn paxos() {
    model("Paxos", "MCPaxos", "", Some((82, 25, 9)));
}

#[test]
fn paxos_small() {
    model("PaxosHowToWinATuringAward", "MCPaxos", "Small", None);
}

#[test]
fn paxos_tiny() {
    model(
        "PaxosHowToWinATuringAward",
        "MCPaxos",
        "Tiny",
        Some((23563, 3921, 17)),
    );
}

#[test]
fn transitive_closure() {
    model(
        "TransitiveClosure",
        "TransitiveClosure",
        "",
        Some((0, 0, 0)),
    );
}

#[test]
fn animation_starts_search() {
    model("ewd687a", "EWD687a_anim", "", None);
}

#[test]
fn missing_trace_fails_the_first_assumption_that_reads_n() {
    if std::env::var_os("JSON").is_some() {
        // the log path belongs to this process, so leave other tests' inputs alone
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("--exact")
            .arg(std::thread::current().name().unwrap())
            .env_remove("JSON")
            .status()
            .unwrap();
        assert!(status.success());
        return;
    }
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("corpus/examples/specifications/ewd998/EWD998ChanTrace.tla");
    let r = check_with(
        &p,
        &p.with_extension("cfg"),
        RunConfig {
            grant: effects::read_only(),
            options: Options::default(),
            limits: Limits::default(),
        },
    )
    .unwrap();
    let Verdict::Assumption {
        error: Some((at, error)),
        ..
    } = &r.verdict
    else {
        panic!("{:?}", r.verdict)
    };
    assert_eq!(
        at,
        "line 11, col 23 to line 11, col 37 of module EWD998Chan"
    );
    assert_eq!(
        error.to_string(),
        concat!(
            "Attempted to apply the operator overridden by the Java method\n",
            "public static tlc2.value.IValue tlc2.overrides.Json.ndDeserialize(tlc2.value.impl.StringValue) throws java.io.IOException,\n",
            "but it produced the following error:\n",
            "specifications/ewd998/EWD998ChanTrace.ndjson (No such file or directory)"
        )
    );
    assert!(r.stats.init.is_none());
    assert!(r.trace.is_none());
}

/// The exit code and the report of a check of `tla` on the CPU backend `backend`
fn checked(tla: &Path, cfg: &Path, backend: &str) -> (Option<i32>, serde_json::Value) {
    let cache = tempfile::tempdir().expect("cache dir");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["check"])
        .arg(tla)
        .arg(cfg)
        .args([
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
            "--threads",
            "4",
        ])
        .arg("--cache-dir")
        .arg(cache.path())
        .env_remove("WARPSPEC_TIER0")
        .env_remove("WARPSPEC_CACHE_DIR")
        .output()
        .expect("run warpspec");
    let v = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{backend}: {e}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code(), v)
}

/// A comparison of two sequences that recurses to their end, and successors and invariants
/// that branch on overlapping ranges of a buffer, fit the compiler's limit
#[test]
fn recursion_and_branches_compile_within_the_limit() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/examples/specifications");
    if !root.is_dir() {
        eprintln!("skipped: no corpus/examples checkout");
        return;
    }
    for (tla, cfg, counts) in [
        (
            "LeastCircularSubstring/MCLeastCircularSubstring.tla",
            "LeastCircularSubstring/MCLeastCircularSubstringSmall.cfg",
            [8_681, 8_554, 95],
        ),
        (
            "braf/BufferedRandomAccessFile.tla",
            "braf/BufferedRandomAccessFile.cfg",
            [128_581, 3_316, 10],
        ),
    ] {
        let (code, v) = checked(&root.join(tla), &root.join(cfg), "jit");
        assert_eq!(code, Some(0), "{tla}: {v}");
        assert_eq!(v["result"], "ok", "{tla}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{tla}: {v}");
        let met = ["generated", "distinct", "depth"].map(|n| v["stats"][n].as_u64());
        assert_eq!(met, counts.map(Some), "{tla}: {v}");
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "large filtered initial search in the interpreter"
)]
fn bakery_answers_on_every_cpu_backend() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/examples/specifications");
    if !root.is_dir() {
        eprintln!("skipped: no corpus/examples checkout");
        return;
    }
    let path = root.join("Bakery-Boulangerie/MCBakery");
    let tla = path.with_extension("tla");
    let cfg = path.with_extension("cfg");
    for backend in ["jit", "auto", "interp"] {
        let (code, v) = checked(&tla, &cfg, backend);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        if backend == "auto" {
            assert!(
                matches!(v["cpu_backend"].as_str(), Some("jit" | "interp")),
                "{backend}: {v}"
            );
        } else {
            assert_eq!(v["cpu_backend"], backend, "{backend}: {v}");
        }
        assert_eq!(v["stats"]["distinct"], 655_200, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 3_403_584, "{backend}: {v}");
        assert_eq!(v["stats"]["depth"], 1, "{backend}: {v}");
        assert_eq!(v["stats"]["init_generated"], 655_200, "{backend}: {v}");
    }
}
