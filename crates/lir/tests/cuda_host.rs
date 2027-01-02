//! The CUDA dialect's host oracle: the CUDA C++ NVRTC compiles (cuda/src/lib.rs `source()`:
//! `program_head`, cuda/cu/prelude.cuh and the model), with `#define WS_HOST` first and the
//! host BFS of tests/host/bfs.h in place of cuda/cu/bfs.cuh, built with the host's C++
//! compiler and searched on the CPU. It must reach TLC's counts and match the MSL host
//! result on every GPU-eligible model small enough for the catalog sweep.
#![cfg(unix)]

#[path = "support/pipeline_fixtures.rs"]
pub mod fixtures;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use fixtures::{gpu, gpu_module, gpu_probe, interpreted};
use warpspec_abi::walk::StepRule;
use warpspec_gen::pipeline::DeclineReason;
use warpspec_interp::{NextCause, Verdict};
use warpspec_lir::gpu::{EntryPoint, PrunedCoverage, step_rule_source};
use warpspec_lir::{CheckCoverage, MissingChecks};
use warpspec_lir::{Dialect, ModelMeta, program_head};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn host_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host")
}

/// Init's states and the host BFS, after the model
fn driver(meta: &ModelMeta) -> String {
    let words = meta.words as u64;
    let mut init: Vec<String> = meta.init.iter().map(|w| format!("{w}ull")).collect();
    // C++ has no empty array
    if init.is_empty() {
        init.push("0ull".into());
    }
    // Init's pruned states' failed checks, one 0 after them as C++ has no empty array
    let pruned: Vec<u32> = meta
        .checks
        .pruned_codes()
        .map_or_else(Vec::new, |c| c.init.clone());
    let pruned_words: Vec<String> = pruned.iter().chain([&0]).map(|c| format!("{c}u")).collect();
    format!(
        "#define WS_NINIT {n}ull\n#define WS_INIT_GENERATED {gen}ull\n\
         #define WS_NINIT_PRUNED {np}ull\n\
         static const unsigned ws_init_pruned[] = {{{pruned_words}}};\n\
         static const unsigned long long ws_init_words[] = {{{init}}};\n#include \"{bfs}\"\n",
        n = meta.init.len() as u64 / words,
        gen = meta.init_generated,
        np = pruned.len(),
        pruned_words = pruned_words.join(", "),
        init = init.join(", "),
        bfs = host_dir().join("bfs.h").display(),
    )
}

/// The CUDA translation unit: NVRTC's source for the model, built for the host
fn cuda_tu(code: &str, meta: &ModelMeta) -> String {
    format!(
        "#define WS_HOST\n{defs}#include \"{prelude}\"\n{code}\n{driver}",
        defs = program_head(meta.words, Dialect::Cuda),
        prelude = root().join("crates/cuda/cu/prelude.cuh").display(),
        driver = driver(meta),
    )
}

/// The translation unit of `d`'s walks (cuda/cu/sim.cuh, or metal/msl/sim.metal's behind the
/// MSL shim) over the model `src`, built for the host, which walks `traces` behaviors of at
/// most `depth` steps from `seed`
fn sim_tu(
    name: &str,
    d: Dialect,
    generate: bool,
    traces: u64,
    depth: u64,
    seed: u64,
) -> (String, ModelMeta) {
    // the walks check the states the CONSTRAINT prunes, as the CPU's do
    let low = gpu(name, d).unwrap_or_else(|e| panic!("{name}: {e}"));
    let meta = low.meta().clone();
    let slots = &meta.tlc_action_ids;
    let rule = if generate {
        StepRule::Successor
    } else {
        // every action of these models has a slot, and slots follow the actions
        let actions = slots.last().expect("a slot") + 1;
        StepRule::Action { actions }
    };
    let rule = step_rule_source(rule, slots, d).expect("a rule the kernels take");
    let words = meta.words as u64;
    let init: Vec<String> = meta.init.iter().map(|w| format!("{w}ull")).collect();
    let pruned = meta
        .checks
        .pruned_codes()
        .map_or_else(Vec::new, |c| c.init.clone());
    let pruned_words: Vec<String> = pruned.iter().chain(&[0]).map(|c| format!("{c}u")).collect();
    let (head, driver) = match d {
        Dialect::Cuda => (
            format!(
                "#define WS_HOST\n{defs}#include \"{prelude}\"\n{code}\n{rule}#include \"{sim}\"\n",
                defs = program_head(meta.words, Dialect::Cuda),
                prelude = root().join("crates/cuda/cu/prelude.cuh").display(),
                code = low.code(),
                sim = root().join("crates/cuda/cu/sim.cuh").display(),
            ),
            "sim.h",
        ),
        Dialect::Msl => {
            // the kernels need Metal; the step and its sink before them are plain functions
            let sim = std::fs::read_to_string(root().join("crates/metal/msl/sim.metal"))
                .expect("the MSL walks");
            let cut = sim
                .find("/// Behavior `id`'s walk at its initial state")
                .expect("ws_sim_begin in sim.metal");
            (
                format!("{}{rule}{}\n", msl_head(low.code(), &meta), &sim[..cut]),
                "msl_sim.h",
            )
        }
    };
    let tu = format!(
        "{head}\
         #define WS_NINIT {n}ull\n#define WS_SIM_TRACES {traces}ull\n#define WS_SIM_DEPTH {depth}ull\n\
         #define WS_SIM_SEED {seed}ull\n#define WS_SIM_DEADLOCK {deadlock}\n\
         #define WS_NINIT_PRUNED {np}ull\n\
         static const unsigned ws_init_pruned[] = {{{pruned_words}}};\n\
         static const unsigned long long ws_init_words[] = {{{init}}};\n#include \"{driver}\"\n",
        np = pruned.len(),
        pruned_words = pruned_words.join(", "),
        n = meta.init.len() as u64 / words,
        deadlock = meta.check_deadlock,
        init = init.join(", "),
        driver = host_dir().join(driver).display(),
    );
    (tu, meta)
}

/// The MSL translation unit, as tests/lower.rs builds it: metal/msl/prelude.metal behind the
/// MSL shim
fn msl_tu(code: &str, meta: &ModelMeta) -> String {
    format!("{}{}", msl_head(code, meta), driver(meta))
}

/// metal/msl/prelude.metal behind the MSL shim, then the model
fn msl_head(code: &str, meta: &ModelMeta) -> String {
    let prelude: String = std::fs::read_to_string(root().join("crates/metal/msl/prelude.metal"))
        .expect("the MSL prelude")
        .lines()
        .filter(|l| !l.starts_with("#include <metal_stdlib>") && !l.starts_with("using namespace"))
        .map(|l| format!("{l}\n"))
        .collect();
    format!(
        "#include <cstdio>\n#include \"{shim}\"\n{defs}{prelude}\n{code}\n",
        shim = host_dir().join("msl_shim.h").display(),
        defs = program_head(meta.words, Dialect::Msl),
    )
}

/// Builds `tu` as `tag` with `c++ -std=c++17 -O1` (or `CXX`), runs it and gives its JSON line
fn build_run(tag: &str, tu: &str, flags: &[&str]) -> Result<String, String> {
    // tests build the same model at once, and a build being written cannot be run
    static BUILDS: AtomicUsize = AtomicUsize::new(0);
    let n = BUILDS.fetch_add(1, Ordering::Relaxed);
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("cuda-host");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let (src, exe) = (
        dir.join(format!("{tag}-{n}.cpp")),
        dir.join(format!("{tag}-{n}")),
    );
    std::fs::write(&src, tu).map_err(|e| e.to_string())?;
    let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
    let out = Command::new(&cxx)
        .args(["-std=c++17", "-O1", "-w"])
        .args(flags)
        .arg("-o")
        .arg(&exe)
        .arg(&src)
        .output()
        .map_err(|e| format!("run {cxx} (set CXX to a C++17 compiler): {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{tag}: {cxx} failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let out = Command::new(&exe).output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("{tag}: the host build exited with {}", out.status));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// Run the same GPU verdict through either host compiler
fn host_search(
    name: &str,
    module: &warpspec_lir::VerifiedModule,
    d: Dialect,
) -> Result<String, String> {
    let low = warpspec_lir::lower_module(module.clone(), name, d)
        .map_err(|e| format!("{name} {d:?}: {e}"))?;
    match d {
        Dialect::Cuda => build_run(
            &format!("{name}.cuda"),
            &cuda_tu(low.code(), low.meta()),
            &[],
        ),
        // MSL's char is signed, which AArch64 Linux's C++ char is not
        Dialect::Msl => build_run(
            &format!("{name}.msl"),
            &msl_tu(low.code(), low.meta()),
            &["-fsigned-char"],
        ),
    }
}

fn cuda_search(name: &str) -> Result<String, String> {
    let module = gpu_module(name).map_err(|e| format!("{name}: {e}"))?;
    host_search(name, &module, Dialect::Cuda)
}

fn line(distinct: u64, generated: u64, depth: u64, stop: &str, code: u64) -> String {
    format!(
        "{{\"distinct\":{distinct},\"generated\":{generated},\"depth\":{depth},\"stop\":\"{stop}\",\"code\":{code}}}"
    )
}

#[test]
fn cardinality_fault_stops_before_the_first_successor() {
    let decline = gpu_module("cardinality_fault").unwrap_err();
    assert!(
        matches!(decline, DeclineReason::InternedHandle { .. }),
        "{decline}"
    );
    let report = interpreted("cardinality_fault");
    assert!(matches!(
        report.verdict,
        Verdict::NextError {
            cause: NextCause::Module,
            ..
        }
    ));
    let stats = report.stats;
    assert_eq!((stats.distinct, stats.generated, stats.depth), (20, 20, 1));

    // Both errors are standard-module faults. The division case needs only packed integers.
    for d in [Dialect::Cuda, Dialect::Msl] {
        let (tu, _) = sim_tu("host_module_fault", d, false, 1, 2, 1);
        let flags: &[&str] = match d {
            Dialect::Cuda => &[],
            Dialect::Msl => &["-fsigned-char"],
        };
        let out = build_run(&format!("module_fault.{d:?}.sim"), &tu, flags).unwrap();
        let v: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(v["err"], 4, "{d:?}: {v}");
        // A fault building Next hands off before the simulator commits successor counts.
        assert_eq!(v["generated"], 0, "{d:?}: {v}");
        assert_eq!(v["failing_steps"], 0, "{d:?}: {v}");
    }
}

#[test]
fn swapped_record_values_search_to_tlc_counts() {
    let report = interpreted("swap_keys");
    assert_eq!(report.verdict, Verdict::Passed);
    let stats = report.stats;
    assert_eq!((stats.distinct, stats.generated, stats.depth), (7, 33, 5));

    for (name, (distinct, generated, depth)) in
        [("swap_keys", (7, 33, 5)), ("host_swap_record", (2, 3, 2))]
    {
        let module = gpu_module(name).unwrap();
        for d in [Dialect::Cuda, Dialect::Msl] {
            assert_eq!(
                host_search(name, &module, d).unwrap(),
                line(distinct, generated, depth, "none", 0),
                "{name} {d:?}"
            );
        }
    }
}

#[test]
fn cuda_searches_to_tlc_counts_on_the_host() {
    // These exact counts are recorded in results/tlc/ewd998-n3-w8.log,
    // ewd998big-n2-w8.log and lm-c6-w24.log.
    for (name, (d, g, depth)) in [
        ("ewd998big_n2", (16354, 83308, 35)),
        ("lm_c6", (724274, 2729079, 61)),
        ("ewd998_n3", (1520618, 11238019, 59)),
        ("lm_n4c3", (955798, 7302151, 33)),
        ("pc_r2", (1321761, 16959159, 28)),
    ] {
        let got = cuda_search(name).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(got, line(d, g, depth, "none", 0), "{name}");
    }
}

#[test]
fn cuda_stops_where_tlc_does_on_the_host() {
    // TraceDeadlock.cfg is a deadlock failure and TraceValues.cfg a violation of Inv in
    // specs/regress/manifest.json, which records no counts for either; the deadlock's counts
    // are the MSL host build's
    assert_eq!(
        cuda_search("trace_deadlock").unwrap(),
        line(7, 8, 3, "deadlock", 0)
    );
    let low = gpu("trace_values", Dialect::Cuda).unwrap();
    // invariants_hold numbers the cfg's invariants from 1
    let code = 1 + low
        .meta()
        .invariant_names
        .iter()
        .position(|n| n == "Inv")
        .unwrap();
    let got = cuda_search("trace_values").unwrap();
    assert!(
        got.ends_with(&format!("\"stop\":\"invariant\",\"code\":{code}}}")),
        "{got}"
    );
}

/// Both dialects' builds of a model that checks the states its CONSTRAINT prunes stop where
/// TLC does: on Inv at the pruned x = 4 of TracePruned (results/tlc/regress/trace_pruned-w1.log,
/// 7 states generated, the 5 kept of its 6 distinct), and on Low at the pruned initial state x = 3 of TracePrunedInit
#[test]
fn pruned_states_fail_their_checks_on_the_host() {
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        let search = |name: &str| {
            let low = gpu(name, dialect).unwrap_or_else(|b| panic!("{b}"));
            assert!(low.meta().checks.pruned_codes().is_some(), "{name}");
            let (tu, flags): (String, &[&str]) = match dialect {
                Dialect::Cuda => (cuda_tu(low.code(), low.meta()), &[]),
                Dialect::Msl => (msl_tu(low.code(), low.meta()), &["-fsigned-char"]),
            };
            build_run(&format!("{name}.{dialect:?}.pruned"), &tu, flags)
                .unwrap_or_else(|e| panic!("{e}"))
        };
        assert_eq!(
            search("trace_pruned"),
            line(5, 7, 3, "invariant", 1),
            "{dialect:?}"
        );
        // Init's three kept states and the pruned x = 3, which fails Low (code 1)
        assert_eq!(
            search("trace_pruned_init"),
            line(3, 4, 1, "invariant", 1),
            "{dialect:?}"
        );
        // the same models with those checks left out pass
        let low = gpu_probe("trace_pruned", dialect).expect("lowers");
        assert_eq!(
            low.meta().checks,
            CheckCoverage::Incomplete(MissingChecks::Pruned)
        );
        assert_eq!(low.capabilities().pruned, PrunedCoverage::Skipped);
    }
}

/// cuda/cu/sim.cuh walks the behaviors the CPU walks from a seed: the counts are
/// host/src/simulate.rs `seeded_counts_are_fixed`'s and metal/tests/sim.rs's, built with the
/// undefined behavior and address sanitizers
#[test]
fn cuda_simulates_the_cpu_s_behaviors_on_the_host() {
    let sanitize = ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"];
    let walk = |name: &str, generate, traces, depth, seed| {
        let (tu, meta) = sim_tu(name, Dialect::Cuda, generate, traces, depth, seed);
        let out = build_run(&format!("{name}.{generate}.sim"), &tu, &sanitize)
            .unwrap_or_else(|e| panic!("{e}"));
        let v: serde_json::Value =
            serde_json::from_str(&out).unwrap_or_else(|e| panic!("{out}: {e}"));
        (v, meta)
    };
    let run = |name: &str, traces, depth, seed| walk(name, false, traces, depth, seed);
    // the lowest failing behavior and the states the CPU counts up to it, under each mode
    for (generate, behavior, states) in [(false, 265, 7976), (true, 230, 6909)] {
        let (v, meta) = walk("trace_diehard", generate, 2000, 30, 7);
        assert_eq!(v["failing"], behavior, "{v}");
        assert_eq!(v["completed"], behavior, "{v}");
        assert_eq!(v["err"], 1, "{v}");
        assert_eq!(
            v["generated"].as_u64().unwrap() + meta.init_generated,
            states,
            "{v}"
        );

        let (v, _) = walk("trace_diehard", generate, 200, 30, 7);
        assert_eq!(v["failing"], serde_json::Value::Null, "{v}");
        assert_eq!(
            ["completed", "steps", "max_depth", "generated"].map(|k| v[k].as_u64()),
            [200, 6000, 30, 6000].map(Some),
            "{v}"
        );
    }

    // no behavior of EWD998 fails, and many end before the depth limit
    for (generate, states, steps) in [(false, 12_888, 9_688), (true, 25_945, 23_548)] {
        let (v, meta) = walk("ewd998_n3", generate, 500, 100, 1);
        assert_eq!(v["failing"], serde_json::Value::Null, "{v}");
        assert_eq!(
            ["completed", "steps", "max_depth"].map(|k| v[k].as_u64()),
            [500, steps, 100].map(Some),
            "{v}"
        );
        assert_eq!(
            v["generated"].as_u64().unwrap() + meta.init_generated,
            states,
            "{v}"
        );
    }

    // a deadlock (16) and an overflow computing a successor (4)
    assert_eq!(run("trace_widedead", 50, 100, 1).0["err"], 16);
    assert_eq!(run("trace_overflow", 50, 100, 3).0["err"], 4);
    let (v, _) = run("trace_initinv", 10, 10, 1);
    assert!(v["init_failure"].is_u64(), "{v}");

    // TLC's simulator stops on Inv at a successor x > 3 the CONSTRAINT prunes, and on Low at
    // the initial state x = 3 it prunes, whatever the seed (host/src/simulate.rs
    // `pruned_states_fail_as_under_tlc`)
    let (v, meta) = run("trace_pruned", 50, 10, 7);
    let inv = meta
        .invariant_names
        .iter()
        .position(|n| n == "Inv")
        .unwrap() as u64
        + 1;
    assert_eq!(
        (v["err"].as_u64(), v["code"].as_u64()),
        (Some(1), Some(inv)),
        "{v}"
    );
    let (v, _) = run("trace_pruned_init", 5, 5, 1);
    assert_eq!(
        (v["init_pruned"].as_u64(), v["code"].as_u64()),
        (Some(0), Some(1)),
        "{v}"
    );
}

/// Both dialects' walks stop where TLC's simulator does on the first of a pruned branch's
/// copies: SimPrunedCopies (ptx/fixtures) generates `x = 1` eight times from Init, the
/// CONSTRAINT prunes each and each fails Inv, and TLC -simulate stops on the first with 2
/// states generated, Init's included (tlc2 -simulate -depth 2 -seed 1). The MSL walks also
/// match the CUDA walks on the CPU's seeded counts
#[test]
fn simulation_stops_on_a_pruned_branch_s_first_copy_on_the_host() {
    for d in [Dialect::Cuda, Dialect::Msl] {
        let (tu, meta) = sim_tu("sim_pruned_copies", d, false, 1, 2, 1);
        let flags: &[&str] = match d {
            Dialect::Cuda => &[],
            Dialect::Msl => &["-fsigned-char"],
        };
        let out = build_run(&format!("sim_pruned_copies.{d:?}.sim"), &tu, flags)
            .unwrap_or_else(|e| panic!("{e}"));
        let v: serde_json::Value =
            serde_json::from_str(&out).unwrap_or_else(|e| panic!("{out}: {e}"));
        assert_eq!(
            (
                v["err"].as_u64(),
                v["code"].as_u64(),
                v["failing_steps"].as_u64()
            ),
            (Some(1), Some(1), Some(0)),
            "{d:?}: {v}"
        );
        assert_eq!(
            v["generated"].as_u64().unwrap() + meta.init_generated,
            2,
            "{d:?}: {v}"
        );
    }
    for (name, traces, depth, seed) in [("trace_diehard", 2000, 30, 7), ("trace_pruned", 50, 10, 7)]
    {
        let walk = |d, generate| {
            let (tu, _) = sim_tu(name, d, generate, traces, depth, seed);
            let flags: &[&str] = if d == Dialect::Msl {
                &["-fsigned-char"]
            } else {
                &[]
            };
            build_run(&format!("{name}.{d:?}.sim"), &tu, flags).unwrap_or_else(|e| panic!("{e}"))
        };
        for generate in [false, true] {
            assert_eq!(
                walk(Dialect::Cuda, generate),
                walk(Dialect::Msl, generate),
                "{name} {generate}"
            );
        }
    }
}

/// Checked-in models whose search takes more than about two seconds on the host (most for
/// minutes, from millions to over a billion states); the test above covers the CUDA build of
/// ewd998_n3, and these are left out of the differential test to keep it quick
const TOO_LARGE: [&str; 16] = [
    "ewd998_n3",
    "ewd998_n4",
    "ewd998big_n4",
    "ewd998p5_n4",
    "kvs_large",
    "kvs_medium",
    "kvs_medium_nosym",
    "kvs_small",
    "lm_c7",
    "lm_c8",
    "lm_c9",
    "lm_c10",
    "lm_n4c4",
    "lm_n4c5",
    "pc_a4",
    "pc_r3",
];

#[test]
fn cuda_and_msl_host_builds_agree() {
    let mut names: Vec<String> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .filter_map(|e| Some(e.ok()?.path().file_stem()?.to_string_lossy().into_owned()))
        .filter(|n| !TOO_LARGE.contains(&n.as_str()))
        .collect();
    names.sort();
    assert!(names.len() >= 20, "{names:?}");

    let next = AtomicUsize::new(0);
    let failed = Mutex::new(Vec::new());
    let declined = Mutex::new(Vec::new());
    let compared = AtomicUsize::new(0);
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get().min(2));
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| {
                while let Some(name) = names.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let module = match gpu_module(name) {
                        Ok(module) => module,
                        Err(reason) => {
                            declined.lock().unwrap().push((name.as_str(), reason));
                            continue;
                        }
                    };
                    let res = match (
                        host_search(name, &module, Dialect::Cuda),
                        host_search(name, &module, Dialect::Msl),
                    ) {
                        (Ok(c), Ok(m)) if c == m => Ok(()),
                        (Ok(c), Ok(m)) => Err(format!("{name}: CUDA {c}, MSL {m}")),
                        (Err(e), _) | (_, Err(e)) => Err(e),
                    };
                    match res {
                        Ok(()) => {
                            compared.fetch_add(1, Ordering::Relaxed);
                        }
                        Err(e) => failed.lock().unwrap().push(e),
                    }
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    let mut declined = declined.into_inner().unwrap();
    declined.sort_by_key(|(name, _)| *name);
    assert_eq!(
        declined.iter().map(|(name, _)| *name).collect::<Vec<_>>(),
        [
            "init_prop_error_pruned",
            "live_ewd998_atd",
            "live_init_prune_div",
            "pruned_seq_guard_elem",
            "pruned_seq_guard_fold",
            "pruned_seq_guard_fork",
            "pruned_seq_prop"
        ]
    );
    for (name, reason) in declined.iter() {
        assert!(
            matches!(
                reason,
                DeclineReason::DeviceLiveness(warpspec_lir::meta::ChecksRefusal::PrunedLiveness)
            ),
            "{name}: {reason}"
        );
        // a probe leaves the checks on pruned states out, and searches alike in both languages
        let probe = |d| {
            let low = gpu_probe(name, d).unwrap_or_else(|e| panic!("{name} {d:?}: {e}"));
            assert_eq!(
                low.meta().checks,
                CheckCoverage::Incomplete(MissingChecks::Pruned),
                "{name}"
            );
            let (tu, flags): (String, &[&str]) = match d {
                Dialect::Cuda => (cuda_tu(low.code(), low.meta()), &[]),
                Dialect::Msl => (msl_tu(low.code(), low.meta()), &["-fsigned-char"]),
            };
            build_run(&format!("{name}.{d:?}.probe"), &tu, flags).unwrap_or_else(|e| panic!("{e}"))
        };
        let cuda = probe(Dialect::Cuda);
        assert!(cuda.starts_with("{\"distinct\":"), "{name}: {cuda}");
        assert_eq!(cuda, probe(Dialect::Msl), "{name}");
    }
    let compared = compared.into_inner();
    assert!(compared >= 20);
    assert_eq!(compared + declined.len(), names.len());
}

#[test]
fn host_compilers_instantiate_both_verified_trace_walks() {
    let driver = r#"
#undef thread
#undef device
#undef constant
#include <cstdio>
struct Sink {
    unsigned kept = 0, ordered = 0;
    bool trace_kept(unsigned, unsigned copies, const State&) {
        kept += copies;
        return false;
    }
    template<class C> bool trace_overflow(unsigned, unsigned long long, bool, const C&) {
        return true;
    }
    template<class C> bool trace_pruned(unsigned, unsigned, const C&) {
        return true;
    }
    template<class C> bool trace_build(unsigned, unsigned copies, unsigned outcome, unsigned,
                                      unsigned long long, const C&, const State& t) {
        if (outcome == TRACED_KEPT && invariants_hold(t) == 0) ordered += copies;
        return false;
    }
};
int main() {
    Sink sink;
    State s{};
    for (unsigned i = 0; i < WS_W; ++i) s[i] = initial[i];
    auto counted = traced_successors(s, sink);
    auto emitted = traced_ordered(s, sink);
    printf("%u %u %u %u", counted, sink.kept, emitted, sink.ordered);
}
"#;
    for d in [Dialect::Cuda, Dialect::Msl] {
        let run = gpu("trace_pruned", d).unwrap().into_runnable();
        assert_eq!(run.capabilities().pruned, PrunedCoverage::Checked);
        for entry in [EntryPoint::Trace, EntryPoint::Ordered] {
            assert!(run.capabilities().entries.contains(&entry));
        }
        let meta = run.meta();
        assert_eq!(meta.init_states(), 1);
        let initial = meta
            .init
            .iter()
            .map(|word| format!("{word}ull"))
            .collect::<Vec<_>>()
            .join(", ");
        let head = match d {
            Dialect::Cuda => format!(
                "#define WS_HOST\n{}#include \"{}\"\n{}\n",
                program_head(meta.words, Dialect::Cuda),
                root().join("crates/cuda/cu/prelude.cuh").display(),
                run.code()
            ),
            Dialect::Msl => msl_head(run.code(), meta),
        };
        let source =
            format!("{head}\nstatic const unsigned long long initial[] = {{{initial}}};\n{driver}");
        assert_eq!(
            build_run("walks", &source, &["-fsigned-char"]).unwrap(),
            "2 2 2 2"
        );
    }
}
