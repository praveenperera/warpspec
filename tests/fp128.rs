//! `warpspec check --fp128` end to end: on every CPU backend a check keyed on 128-bit
//! fingerprints gives the 64-bit check's verdict, counts and trace, the modes that keep 64-bit
//! keys refuse it, and a checkpoint resumes only at the width it was saved with

#[path = "support/harness.rs"]
mod harness;

use std::path::PathBuf;

use serde_json::Value;

use harness::{AUTO_COLD, counts, json, run, target, warpspec};

/// The compiled backends run the 128-bit table; a cold check runs tier 0 too, which compares
/// whole states, so its answer must not move either
const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["jit", "rustc", AUTO_COLD],
    fast: &["jit", AUTO_COLD],
};

/// What must not move between the 64-bit and the 128-bit check
fn answer(v: &Value) -> Vec<Value> {
    let mut stats = v["stats"].clone();
    // the time and rates are the run's own, and only tier 0 measures the widest level, which
    // either engine of a cold check may beat the other to
    if let Some(m) = stats.as_object_mut() {
        m.retain(|k, _| {
            !matches!(
                k.as_str(),
                "seconds" | "distinct_per_s" | "generated_per_s" | "widest_level"
            )
        });
    }
    let mut a: Vec<Value> = [
        "result",
        "exit_code",
        "violation",
        "trace",
        "lasso_trace",
        "compiled_bfs",
    ]
    .iter()
    .map(|&k| v[k].clone())
    .collect();
    a.push(stats);
    a
}

/// A check's spec and cfg, its exit code, and TLC's distinct, generated and depth when the
/// test pins them
struct Case {
    spec: &'static [&'static str],
    exit: i32,
    tlc: Option<(u64, u64, u64)>,
}

#[test]
fn wide_keys_answer_as_64_bit_ones_on_every_cpu_backend() {
    // a violation's trace, a liveness lasso, SYMMETRY, VIEW, and a pass with TLC's counts
    let cases = [
        Case {
            spec: &["tests/specs/Jugs.tla"],
            exit: 12,
            tlc: None,
        },
        Case {
            spec: &[
                "specs/regress/LiveCounter.tla",
                "specs/regress/LiveCounterUnfair.cfg",
            ],
            exit: 13,
            tlc: None,
        },
        Case {
            spec: &["specs/regress/SymFactor.tla", "specs/regress/SymFactor.cfg"],
            exit: 0,
            tlc: None,
        },
        Case {
            spec: &[
                "specs/regress/ViewHistory.tla",
                "specs/regress/ViewHistory.cfg",
            ],
            exit: 0,
            tlc: None,
        },
        Case {
            spec: &[
                "specs/ewd998/EWD998.tla",
                "specs/ewd998/EWD998_N3_safety.cfg",
            ],
            exit: 0,
            tlc: Some((1_520_618, 11_238_019, 59)),
        },
    ];
    for backend in BACKENDS {
        for &Case { spec, exit, tlc } in &cases {
            let base = [
                &["check"],
                spec,
                &["--cpu", "--json", "--cpu-backend", backend],
            ]
            .concat();
            let plain = run(&base);
            let wide = run(&[&base[..], &["--fp128"]].concat());
            let what = format!("{spec:?} on {backend}");
            let (p, w) = (json(&plain), json(&wide));
            assert_eq!(plain.status.code(), Some(exit), "{what}: {p}");
            assert_eq!(wide.status.code(), Some(exit), "{what}: {w}");
            assert_eq!(answer(&w), answer(&p), "{what}");
            if let Some(tlc) = tlc {
                assert_eq!(counts(&w), tlc, "{what}: {w}");
            }
        }
    }
}

#[test]
fn modes_that_keep_64_bit_keys_refuse_wide_keys() {
    for extra in [&["--compact", "1024"][..], &["--simulate"], &["--generate"]] {
        let out = run(&[&["check", "tests/specs/Jugs.tla", "--fp128"], extra].concat());
        let err = String::from_utf8_lossy(&out.stderr);
        // a usage error, not Jugs's own violation (exit 12)
        assert_eq!(out.status.code(), Some(1), "{extra:?}: {err}");
        assert!(
            err.contains("the argument '--fp128' cannot be used with"),
            "{extra:?}: {err}"
        );
    }
}

fn fresh_dir(name: &str) -> PathBuf {
    let d = target().join(name);
    let _ = std::fs::remove_dir_all(&d);
    d
}

#[test]
fn a_checkpoint_resumes_only_at_the_width_it_was_saved_with() {
    // each compiled backend must hand --fp128 to its runner, or it saves 64-bit keys
    for (backend, save, resume, how) in crate::harness::active_backends(&["jit", "rustc"])
        .into_iter()
        .flat_map(|b| {
            // the hint names the flag that makes this run match the checkpoint
            [(b, true, false, "with"), (b, false, true, "without")]
        })
    {
        let spec = [
            "check",
            "tests/specs/Jugs.tla",
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
        ];
        let dir = fresh_dir(&format!("checkpoint-fp128-{backend}-{save}"));
        let d = dir.to_str().expect("utf-8");
        let wide: &[&str] = if save { &["--fp128"] } else { &[] };
        let paused = warpspec(
            &[
                &spec[..],
                wide,
                &["--checkpoint", d, "--checkpoint-interval", "0"],
            ]
            .concat(),
        )
        .env("TLAGPU_PAUSE_AT_DEPTH", "2")
        .output()
        .expect("run warpspec");
        let v = json(&paused);
        assert_eq!(paused.status.code(), Some(3), "{backend}: {v}");

        let flip: &[&str] = if resume { &["--fp128"] } else { &[] };
        let out = run(&[&spec[..], flip, &["--recover", d]].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        let (n, m) = if save { (128, 64) } else { (64, 128) };
        let want = format!(
            "the checkpoint keys its visited set on {n}-bit fingerprints and this run on {m}; resume {how} --fp128"
        );
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|s| s.contains(&want)),
            "{backend}: {want}: {v}"
        );

        // at its own width it resumes to the uninterrupted check's violation and trace
        let done = run(&[&spec[..], wide, &["--recover", d]].concat());
        let v = json(&done);
        assert_eq!(done.status.code(), Some(12), "{backend}: {v}");
        let whole = json(&run(&[&spec[..], wide].concat()));
        assert_eq!(v["violation"], whole["violation"], "{v}");
        assert_eq!(v["trace"], whole["trace"], "{v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(7), "{v}");
    }
}

#[path = "support/pipeline.rs"]
mod pipeline;
#[path = "../src/runner.rs"]
pub mod runner;

#[test]
fn ordered_runner_keeps_counts_and_capacity_stops_across_storage_modes() {
    use runner::{
        jit::JitRun,
        storage::{Storage, Table, search},
    };
    use warpspec_abi::{
        CapacityKind,
        search_counts::ClosingTotals,
        wire::claim::{Request, Search, SearchExit, Stop},
    };
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};
    use warpspec_host::Memory;

    let fixture = pipeline::Fixture::load(
        "Ring",
        "---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
====",
        "INIT Init\nNEXT Next",
    )
    .unwrap();
    let package = fixture
        .compile(
            CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime)),
            Default::default(),
        )
        .unwrap();
    let request = Request {
        startup: package.startup_id(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: package.encoding(),
        model: "Ring".to_owned().try_into().unwrap(),
        words: package.lir().unwrap().meta.words.try_into().unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    };
    let run = JitRun::new(&package, &request).unwrap();
    let dir = tempfile::tempdir().unwrap();
    for table in [
        Table::Automatic,
        Table::Exact,
        Table::Wide,
        Table::Compact(16.try_into().unwrap()),
    ] {
        for memory in [
            Memory::Automatic,
            Memory::Spill {
                dir: dir.path().to_owned(),
                ram: Some(0),
            },
            Memory::Spill {
                dir: dir.path().to_owned(),
                ram: Some(32),
            },
        ] {
            let policy = Storage {
                table,
                memory,
                workers: std::num::NonZeroUsize::new(2),
                ..Default::default()
            };
            let exit = search(&run, &policy).unwrap();
            let ClosingTotals::Bfs(t) = exit.claim().unverified_totals() else {
                panic!("{exit:?}")
            };
            assert_eq!((t.generated, t.distinct, t.diameter), (4, 3, 3));
            assert_eq!(dir.path().read_dir().unwrap().count(), 0);
        }
    }
    let small = Storage {
        slots: std::num::NonZeroU64::new(2),
        ..Default::default()
    };
    let stopped = search(&run, &small).unwrap();
    assert!(
        matches!(stopped.claim().outcome(),SearchExit::Stopped(e) if e.reason == Stop::Capacity {limit:CapacityKind::TableFull})
    );
    assert_eq!(
        stopped.claim().unverified_totals(),
        ClosingTotals::Unavailable
    );
}

#[test]
fn ordered_runner_keeps_the_first_parent_when_workers_find_two_failures() {
    use runner::{
        jit::JitRun,
        storage::{Storage, Table, search},
    };
    use warpspec_abi::{
        search_counts::ClosingTotals,
        wire::claim::{BfsExit, ExpansionFault, Request, Search, SearchExit},
    };
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};
    use warpspec_host::Memory;
    let fixture = pipeline::Fixture::load(
        "Branch",
        r"---- MODULE Branch ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' \in 1..2 ELSE x' = x + 2
Inv == x < 3
====",
        "INIT Init\nNEXT Next\nINVARIANT Inv",
    )
    .unwrap();
    let package = fixture
        .compile(
            CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime)),
            Default::default(),
        )
        .unwrap();
    let request = Request {
        startup: package.startup_id(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: package.encoding(),
        model: "Branch".to_owned().try_into().unwrap(),
        words: package.lir().unwrap().meta.words.try_into().unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    };
    let run = JitRun::new(&package, &request).unwrap();
    let dir = tempfile::tempdir().unwrap();
    for (table, memory) in [
        (Table::Exact, Memory::Automatic),
        (Table::Wide, Memory::AutoRam(32)),
        (
            Table::Compact(16.try_into().unwrap()),
            Memory::Spill {
                dir: dir.path().to_owned(),
                ram: Some(0),
            },
        ),
    ] {
<<<<<<< HEAD
        let storage = policy(
            Storage {
                table,
                workers: std::num::NonZeroUsize::new(2),
                ..Default::default()
            },
||||||| 3e86a7b80
        let mut storage = policy(
            Storage {
                table,
                workers: std::num::NonZeroUsize::new(2),
                ..Default::default()
            },
=======
        let mut storage = Storage {
            table,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            memory,
            workers: std::num::NonZeroUsize::new(2),
            ..Default::default()
        };
        let exit = search(&run, &storage).unwrap();
        let ClosingTotals::Bfs(t) = exit.claim().unverified_totals() else {
            panic!("{exit:?}")
        };
        assert_eq!((t.generated, t.distinct, t.queue), (4, 4, 1));
        let SearchExit::Bfs(BfsExit::ExpansionStop(e)) = exit.claim().outcome() else {
            panic!("{exit:?}")
        };
        assert!(matches!(e.failure, ExpansionFault::Check(_)));
        assert_eq!(e.path.steps.len(), 1);
        assert_eq!(e.path.last.parent, 1);
        assert_eq!(e.path.last.emissions[0].candidate.state, [3]);
    }
}
