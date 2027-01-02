//! Metal integration tests. Run the prebuilt test binary in the GPU queue with `--ignored`.
//! The expected exits, counts and state sequences come from single-worker TLC
//!
//! Every test that needs the GPU is ignored, so a plain `cargo test` on a host without Metal
//! passes, and fails rather than skips when run with `--ignored` where Metal is missing or
//! `WARPSPEC_NO_GPU` is set. Each one checks that Metal ran it: the device boundary's claim
//! names this process's Metal device, and a CLI check reports the `metal` backend on it

use serde_json::{Value, json};
use std::{fs, path::Path, path::PathBuf, process::Command};

const RING: &str = "---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Safe == x < 2
Keep == x < 2
====
";
const CFG: &str = "INIT Init\nNEXT Next\n";
#[cfg(all(target_os = "macos", feature = "metal"))]
const PRUNED: &str = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Safe\n";

fn cli(spec: &Path, cache: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("check")
        .arg(spec)
        .args(["--gpu", "--json", "--cache-dir"])
        .arg(cache)
        .env_remove("WARPSPEC_NO_GPU")
        .env_remove("WARPSPEC_ARCH")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env_remove("WARPSPEC_CACHE_MAX");
    cmd
}

fn json_of(cmd: &mut Command, expected: i32) -> Value {
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(expected), "{cmd:?}: {out:?}");
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["exit_code"], expected, "{v}");
    v
}

/// The CPU's report of a check whose GPU search met a failure it cannot settle
#[cfg(all(target_os = "macos", feature = "metal"))]
fn settled_on_cpu(cmd: &mut Command, expected: i32, blocker: &str) -> Value {
    let v = json_of(cmd, expected);
    assert_eq!(v["backend"], "cpu", "{v}");
    let gpu = &v["gpu_ineligible"];
    assert_eq!(
        json!([gpu["backend"], gpu["outcome"], gpu["blockers"][0]["kind"]]),
        json!(["metal", "cpu_settled", blocker]),
        "{v}"
    );
    v
}

fn write(dir: &Path, name: &str, tla: &str, cfg: &str) -> PathBuf {
    let spec = dir.join(format!("{name}.tla"));
    fs::write(&spec, tla).unwrap();
    fs::write(spec.with_extension("cfg"), cfg).unwrap();
    spec
}

/// A forced GPU check with `WARPSPEC_NO_GPU` set declines before it looks for any device,
/// with no answer
#[test]
fn no_gpu_declines_a_forced_check_before_any_device() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(dir.path(), "Ring", RING, CFG);
    let v = json_of(cli(&spec, dir.path()).env("WARPSPEC_NO_GPU", "1"), 1);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");
    let blockers = &v["gpu_ineligible"]["blockers"];
    assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
    assert_eq!(
        blockers,
        &json!([{
            "kind": "device",
            "subject": {"kind": "env", "name": "WARPSPEC_NO_GPU"},
            "location": null,
            "reason": "WARPSPEC_NO_GPU is set",
            "hint": "unset WARPSPEC_NO_GPU (it keeps every check off the GPU)",
        }]),
        "{v}"
    );
    for field in ["backend", "device", "stats", "violation", "trace", "cache"] {
        assert!(v[field].is_null(), "{field}: {v}");
    }
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
#[test]
#[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
fn the_metal_matrix_needs_a_macos_build_with_metal() {
    panic!("the Metal matrix runs only in a macOS build with the metal feature");
}

#[cfg(all(target_os = "macos", feature = "metal"))]
#[path = "metal_matrix/fixture.rs"]
pub mod fixture;

#[cfg(all(target_os = "macos", feature = "metal"))]
mod metal {
    use std::time::{Duration, Instant};

    use super::fixture::{
        self, OrbitCheck, compact_options, device, gpu, growing, options, package, settle,
    };
    use super::*;
    use warpspec_abi::check_order::Fate;
    use warpspec_abi::search_counts::WorkerStop;
    use warpspec_abi::wire::claim::{
        Admission, BfsExit, Candidate, EngineStop, ExitClaim, InitFault, InitialCheck, SearchExit,
        Stop as ClaimStop,
    };
    use warpspec_abi::{CapacityKind, InvFailure};
    use warpspec_gen::pipeline::CompiledPackage;
    use warpspec_gpu::LevelStop;
    use warpspec_lir::admission::{Admitted, Compact, Refusal, Simulate};
    use warpspec_lir::{
        Dialect, RunnableGpu,
        meta::{InitCutoff, ViewMode},
    };
    use warpspec_metal::{
        CacheDir, Model,
        bfs::{self, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL},
        compact,
        runtime::ArchiveUse,
        trace::Tracer,
    };
    use warpspec_trace::{Failure, InvKind, Val, pruned_init, reconstruct_first_invariant, render};

    /// Two counters, each stepping from 0 to `n`. TLC: for `n = 255`, 130,561 states
    /// generated, 65,536 distinct, depth 511
    fn grid(n: u32) -> String {
        format!(
            "---- MODULE Grid ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < {n} /\\ x' = x + 1 /\\ y' = y
        \\/ y < {n} /\\ y' = y + 1 /\\ x' = x
====
"
        )
    }
    const GRID_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    /// TLC's (generated, distinct, depth) for `grid(255)`
    const GRID_COUNTS: (u64, u64, u64) = (130_561, 65_536, 511);

    /// One step from `x = 0` to a hundred states. TLC fails `Inv` at `x = 50`, the 51st new
    /// state: 52 states generated, 51 distinct, depth 2, 49 left on the queue
    const FAN: &str = "---- MODULE Fan ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \\in 0..99
Inv == x < 50
====
";
    const FAN_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    /// Two counters and the action that moved last, fingerprinted by the counters alone. TLC:
    /// 25 states generated, 16 distinct, depth 7 (37 and 25 without the VIEW)
    const STEPS: &str = "---- MODULE Steps ----
EXTENDS Naturals
VARIABLES x, y, h
Init == x = 0 /\\ y = 0 /\\ h = 0
Next == \\/ x < 3 /\\ x' = x + 1 /\\ y' = y /\\ h' = 0
        \\/ y < 3 /\\ y' = y + 1 /\\ x' = x /\\ h' = 1
Pos == <<x, y>>
====
";
    const STEPS_CFG: &str = "INIT Init\nNEXT Next\nVIEW Pos\nCHECK_DEADLOCK FALSE\n";

    /// Two distinct depth-1 frontier states `(1,0), h=0` and `(2,0), h=0` both transition to
    /// depth-2 states in the same `VIEW` + `SYMMETRY` equivalence class (`(2,1), h=0` vs
    /// `(1,2), h=1`). Single-worker TLC keeps `(2,1), h=0`, so `Inv` holds in A (exit 0) and
    /// fails at `(2,2), h=0` in B (exit 12), both with 6 generated, 5 distinct, depth 4
    const VIEW_SYM_ASYM_A: &str = "---- MODULE ViewSymAsymA ----
EXTENDS Naturals, TLC
CONSTANTS P1, P2
VARIABLES f, h
Proc == {P1, P2}
Swap == Permutations(Proc)
Init == f = [p \\in Proc |-> 0] /\\ h = 0
Next ==
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 1] /\\ h' = 0)
  \\/ (f[P1] = 2 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 2] /\\ h' = 1)
  \\/ (f[P1] = 2 /\\ f[P2] = 1 /\\ h = 0 /\\ f' = [p \\in Proc |-> 2] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 2 /\\ h = 1 /\\ f' = f /\\ h' = h)
View == f
Inv == f[P1] >= f[P2] /\\ h = 0
====
";
    const VIEW_SYM_ASYM_B: &str = "---- MODULE ViewSymAsymB ----
EXTENDS Naturals, TLC
CONSTANTS P1, P2
VARIABLES f, h
Proc == {P1, P2}
Swap == Permutations(Proc)
Init == f = [p \\in Proc |-> 0] /\\ h = 0
Next ==
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 1] /\\ h' = 0)
  \\/ (f[P1] = 2 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 2] /\\ h' = 1)
  \\/ (f[P1] = 2 /\\ f[P2] = 1 /\\ h = 0 /\\ f' = [p \\in Proc |-> 2] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 2 /\\ h = 1 /\\ f' = f /\\ h' = h)
View == f
Inv == ~(f[P1] = 2 /\\ f[P2] = 2)
====
";
    const VIEW_SYM_CFG: &str = "CONSTANTS P1 = P1 P2 = P2
INIT Init
NEXT Next
SYMMETRY Swap
VIEW View
INVARIANT Inv
CHECK_DEADLOCK FALSE
";

    /// VIEW succeeds on Init (`x = 0`) and on successors `x = 1..3`, then raises an evaluation
    /// error applying `Weight[4]`. Single-worker TLC: exit 75, 5 generated, 4 distinct, depth 4,
    /// trace `(x, steps) = (0,0), (1,1), (2,2), (3,3)`
    const VIEW_EVAL_ERROR_SUCC: &str = "---- MODULE ViewEvalErrorSucc ----
EXTENDS Naturals
VARIABLES x, steps
Init == x = 0 /\\ steps = 0
Next == x < 5 /\\ x' = x + 1 /\\ steps' = steps + 1
Weight == [i \\in 0..3 |-> i * 10]
View == Weight[x]
====
";
    const VIEW_EVAL_ERROR_SUCC_CFG: &str =
        "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n";

    fn runnable(name: &str, tla: &str, cfg: &str, int_bits: Option<u32>) -> RunnableGpu {
        package(name, tla, cfg, int_bits)
            .runnable_gpu(Dialect::Msl)
            .unwrap_or_else(|e| panic!("{name}: {e}"))
    }

    fn finished(generated: u64, distinct: u64, diameter: u64) -> SearchExit {
        SearchExit::Bfs(BfsExit::Finished {
            totals: WorkerStop {
                initial: 1,
                generated,
                distinct,
                queue: 0,
                diameter,
            },
            roots: 1,
        })
    }

    fn capacity(claim: &ExitClaim) -> CapacityKind {
        match claim.outcome() {
            SearchExit::Stopped(EngineStop {
                reason: ClaimStop::Capacity { limit },
                ..
            }) => *limit,
            other => panic!("expected a capacity stop, got {other:?}"),
        }
    }

    fn totals(t: &warpspec_gpu::Totals) -> (u64, u64, u64) {
        (t.gen_all, t.distinct, t.depth)
    }

    /// The CLI's report of a check Metal ran, on this process's Metal device
    fn report(cmd: &mut Command, expected: i32) -> Value {
        let v = json_of(cmd, expected);
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["device"], gpu().name(), "{v}");
        assert!(v["gpu_ineligible"].is_null(), "{v}");
        v
    }

    /// The totals of a finished search, or those where a failure stopped it
    fn counts(v: &Value) -> Value {
        let s = match &v["stats"] {
            Value::Null => match &v["compiled_bfs"] {
                Value::Null => &v["stopped_bfs"],
                bfs => bfs,
            },
            stats => stats,
        };
        json!([s["generated"], s["distinct"], s["depth"], s["queue"]])
    }

    /// The first invariant failure the ordered trace walk finds, as its kept states
    fn first_failure(model: &Model) -> (u32, Vec<Vec<u64>>) {
        let mut tracer = Tracer::new(Admitted::check(model).unwrap()).unwrap();
        let first = reconstruct_first_invariant(&mut tracer, &|code| code == 1, 10_000).unwrap();
        (first.code, first.path.states)
    }

    /// The kept orbit member of each packed state of Orbit, as `(f[P1], f[P2])`
    fn orbit_members(package: &CompiledPackage, states: &[Vec<u64>]) -> Vec<(i64, i64)> {
        let counter = |f: &Val, p: &str| {
            let Val::Fun(entries) = f else {
                panic!("f is a function: {f:?}")
            };
            match entries.iter().find(|(k, _)| *k == Val::Model(p.into())) {
                Some((_, Val::Int(n))) => *n,
                other => panic!("f[{p}] is a counter: {other:?} in {entries:?}"),
            }
        };
        states
            .iter()
            .map(|s| {
                let vars = package.layout().try_decode(s).unwrap();
                let [("f", f)] = &vars[..] else {
                    panic!("Orbit has the one variable f: {vars:?}")
                };
                (counter(f, "P1"), counter(f, "P2"))
            })
            .collect()
    }

    /// Every fixture compiles, verifies and seals as an MSL artifact without a device, with
    /// the layout and reductions the GPU tests rely on
    #[test]
    fn fixtures_seal_without_a_device() {
        let shape = |art: &RunnableGpu| {
            let m = art.meta();
            (m.words, m.symmetry, m.view, m.init_generated)
        };
        assert_eq!(
            shape(&runnable("Grid", &grid(1023), GRID_CFG, Some(32))),
            (1, false, false, 1)
        );
        assert_eq!(
            shape(&runnable("Fan", FAN, FAN_CFG, None)),
            (1, false, false, 1)
        );
        assert_eq!(
            shape(&runnable("Steps", STEPS, STEPS_CFG, None)),
            (1, false, true, 1)
        );
        assert_eq!(
            shape(&runnable(
                "ViewSymAsymA",
                VIEW_SYM_ASYM_A,
                VIEW_SYM_CFG,
                None
            )),
            (1, true, true, 1)
        );
        assert_eq!(
            shape(&runnable(
                "ViewSymAsymB",
                VIEW_SYM_ASYM_B,
                VIEW_SYM_CFG,
                None
            )),
            (1, true, true, 1)
        );
        let view_err = runnable(
            "ViewEvalErrorSucc",
            VIEW_EVAL_ERROR_SUCC,
            VIEW_EVAL_ERROR_SUCC_CFG,
            None,
        );
        assert_eq!(shape(&view_err), (1, false, true, 1));
        assert!(!view_err.meta().view_init_error);
        for check in [OrbitCheck::Lead, OrbitCheck::Low] {
            let (package, art) = fixture::orbit(check);
            assert_eq!(shape(&art), (1, true, false, 1));
            // f[P1] in the low six bits and f[P2] in the six above
            assert_eq!(
                orbit_members(
                    &package,
                    &[vec![1], vec![2], vec![1 << 6], vec![(1 << 6) | 2]]
                ),
                [(1, 0), (2, 0), (0, 1), (2, 1)]
            );
            assert_eq!(art.meta().invariant_names, [format!("{check:?}")]);
            assert_eq!(art.meta().tlc_action_ids, [0, 1]);
            assert!(!art.meta().check_deadlock);
        }
        let (_, art, x) = fixture::all_pruned();
        assert_eq!(
            (x, art.meta().init.len(), art.meta().init_generated),
            (1, 0, 1)
        );
        for art in [fixture::orbit(OrbitCheck::Lead).1, art] {
            fixture::request(&art, &[]);
            fixture::model(&art);
        }
    }

    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn ring_settles_and_reuses_its_binary_archive() {
        let art = runnable("Ring", RING, CFG, None);
        let dir = tempfile::tempdir().unwrap();
        let mut model = fixture::model(&art);
        model.set_pipeline_cache(Some(CacheDir::root(dir.path())));
        let request = fixture::request(&art, &[]);
        let run = || device::metal::run_reporting(&request, &model, &growing(64));
        let cold = run();
        let exit = cold.exit.unwrap();
        assert_eq!(exit.claim().outcome(), &finished(4, 3, 3));
        assert_eq!(exit.device, Some(gpu().name()));
        assert!(
            matches!(
                cold.archive,
                Some(ArchiveUse::On {
                    loaded: false,
                    stored: true,
                    ..
                })
            ),
            "{:?}",
            cold.archive
        );
        let warm = run();
        assert_eq!(warm.archive.map(ArchiveUse::as_str), Some("warm"));
        assert_eq!(warm.exit.unwrap().claim().outcome(), &finished(4, 3, 3));

        // the CLI runs the same search on Metal and builds no runner
        let v = report(
            &mut cli(&write(dir.path(), "Ring", RING, CFG), dir.path()),
            0,
        );
        assert_eq!(counts(&v), json!([4, 3, 3, 0]));
        assert!(v["trace"].is_null() && v["cache"].is_null(), "{v}");
    }

    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn dense_compact_and_spill() {
        let pkg = package("Ring", RING, CFG, None);
        let mut ir = pkg.lir().unwrap().clone().into_module();
        // exercise the bitmap with the verified width of this one-word state
        ir.meta.dense_key_bits = pkg.plan().schema.total_bits.bits();
        let art = fixture::seal(ir, "Ring");
        let model = fixture::model(&art);
        let mut opts = growing(64);
        opts.dense = true;
        let dense = bfs::search(Admitted::check(&model).unwrap(), &opts).unwrap();
        assert!(dense.dense.is_some());
        assert_eq!(dense.plain.stop, None);
        assert_eq!(totals(&dense.plain.totals), (4, 3, 3));
        let exit = settle(&art, &[], &opts).unwrap();
        assert_eq!(exit.claim().outcome(), &finished(4, 3, 3));
        let dir = tempfile::tempdir().unwrap();
        for spill in [None, Some((dir.path(), 1))] {
            let out = compact::run(
                Admitted::check(&model).unwrap(),
                &compact_options(1024, spill),
            )
            .unwrap();
            assert_eq!(out.geo.nb, 1024);
            assert_eq!(out.spill.is_some(), spill.is_some());
            assert_eq!(out.stop, None);
            assert_eq!(totals(&out.totals), (4, 3, 3));
            assert_eq!(out.device, gpu().name());
        }
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    }

    /// A fixed table too small for the model stops on its full table, quickly, as a capacity
    /// stop with no answer
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn a_fixed_table_fills_and_stops_without_an_answer() {
        let art = runnable("Grid", &grid(1023), GRID_CFG, Some(32));
        let model = fixture::model(&art);
        let opts = options(1 << 16, 1 << 16);
        let start = Instant::now();
        let out = bfs::search(Admitted::check(&model).unwrap(), &opts).unwrap();
        assert!(start.elapsed() < Duration::from_secs(15));
        let stop = out
            .plain
            .stop
            .expect("a million states cannot fit 2^18 slots");
        assert_eq!(stop.err, ERR_TABLE_FULL);
        assert_eq!(
            LevelStop::try_from(stop).unwrap(),
            LevelStop::Capacity(CapacityKind::TableFull)
        );
        assert!((1..=1 << bfs::MIN_SLOTS_LOG2).contains(&out.plain.totals.distinct));
        let exit = settle(&art, &[], &opts).unwrap();
        assert_eq!(capacity(exit.claim()), CapacityKind::TableFull);
    }

    /// Frontiers that start too small grow in place to TLC's counts, as CUDA's do; fixed ones
    /// stop on the full frontier with no answer
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn frontiers_grow_to_tlc_counts() {
        let art = runnable("Grid", &grid(255), GRID_CFG, Some(32));
        let model = fixture::model(&art);
        let grown = bfs::search(Admitted::check(&model).unwrap(), &growing(1))
            .unwrap()
            .plain;
        assert_eq!(grown.stop, None);
        assert_eq!(totals(&grown.totals), GRID_COUNTS);
        // each level is at most one state wider than the last, so growing at a quarter full
        // always keeps ahead and the search never starts over
        assert!(grown.frontier_restarts.is_empty(), "{grown:?}");
        assert!(!grown.frontier_grows.is_empty(), "{grown:?}");
        assert!(grown.frontier >= 256, "{grown:?}");
        let exit = settle(&art, &[], &growing(1)).unwrap();
        let (generated, distinct, depth) = GRID_COUNTS;
        assert_eq!(
            exit.claim().outcome(),
            &finished(generated, distinct, depth)
        );
        let fixed = settle(&art, &[], &options(64, 64)).unwrap();
        assert_eq!(capacity(fixed.claim()), CapacityKind::FrontierFull);
    }

    /// A level that overflowed its frontier and broke an invariant starts over with a larger
    /// frontier before the violation settles; with no room to grow, the ordered walk settles the
    /// violation beside the full frontier the same way
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn an_overflowed_level_restarts_before_its_violation_settles() {
        let art = runnable("Fan", FAN, FAN_CFG, None);
        let model = fixture::model(&art);
        let searched = bfs::search(Admitted::check(&model).unwrap(), &growing(64))
            .unwrap()
            .plain;
        assert!(!searched.frontier_restarts.is_empty(), "{searched:?}");
        assert_eq!(searched.stop.map(|s| s.err), Some(ERR_INVARIANT));
        let fixed = bfs::search(&model, &options(64, 64)).unwrap().plain;
        assert_eq!(
            fixed.stop.map(|s| LevelStop::try_from(s).unwrap()),
            Some(LevelStop::Capacity(CapacityKind::FrontierFull))
        );
        for sizes in [growing(64), options(64, 64)] {
            let exit = settle(&art, &[], &sizes).unwrap();
            assert!(
                matches!(
                    exit.claim().outcome(),
                    SearchExit::Bfs(BfsExit::ExpansionFailure(_))
                ),
                "{:?}",
                exit.claim()
            );
        }
        assert_eq!(first_failure(&model), (1, vec![vec![0], vec![50]]));

        let dir = tempfile::tempdir().unwrap();
        let v = report(
            &mut cli(&write(dir.path(), "Fan", FAN, FAN_CFG), dir.path()),
            12,
        );
        assert_eq!(v["violation"]["property"], "Inv");
        assert_eq!(counts(&v), json!([52, 51, 2, 49]));
        let xs: Vec<&Value> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| &s["vars"]["x"])
            .collect();
        assert_eq!(xs, [0, 50]);
    }

    /// Init's only state is one the CONSTRAINT prunes, and TLC fails `Inv` on it: the exact,
    /// compact and spilled searches, the simulation's Init and the trace walk all report it
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn initial_endpoint() {
        let (pkg, art, x) = fixture::all_pruned();
        assert_eq!(x, 1);
        let model = fixture::model(&art);
        assert_eq!(
            Admitted::<Simulate, _>::check(&model).unwrap_err(),
            Refusal::NoInitialState
        );
        let initial = model.meta().first_init_failure(&[], &[]).unwrap().unwrap();
        assert_eq!(
            initial.stop.init,
            Some(InitCutoff {
                generated: 1,
                distinct: 0
            })
        );
        assert_eq!(initial.stop.err, ERR_INVARIANT);
        let plain = bfs::search(Admitted::check(&model).unwrap(), &growing(64)).unwrap();
        assert_eq!(plain.plain.stop, Some(initial.stop));
        let dir = tempfile::tempdir().unwrap();
        for spill in [None, Some((dir.path(), 1))] {
            let out = compact::run(
                Admitted::check(&model).unwrap(),
                &compact_options(1024, spill),
            )
            .unwrap();
            assert_eq!(out.stop, Some(initial.stop));
        }
        let mut tracer = Tracer::new(Admitted::check(&model).unwrap()).unwrap();
        let first = reconstruct_first_invariant(&mut tracer, &|code| code == 1, 10).unwrap();
        assert_eq!(first.code, initial.stop.inv);
        assert_eq!(first.path, pruned_init(0));
        let Some(InvFailure::Violated(name)) = model.meta().inv_failure(first.code) else {
            panic!("expected a false invariant")
        };
        assert_eq!(name, "Inv");
        let failure = Failure::Invariant {
            code: first.code,
            name,
            kind: InvKind::Violated,
        };
        let rendered = render(pkg.layout(), &first.path, &failure, Some(&[Val::Int(x)]))
            .unwrap()
            .json;
        assert_eq!(rendered["violation"]["name"], "Inv");
        assert_eq!(
            rendered["trace"],
            json!([{"action":"Initial predicate","pruned":true,"state":1,"tla":{"x":"1"},"vars":{"x":1}}])
        );
        let claim = settle(&art, &["Keep"], &growing(64)).unwrap().into_claim();
        let SearchExit::Bfs(BfsExit::InitFailure(exit)) = claim.outcome() else {
            panic!("{:?}", claim.outcome())
        };
        assert!(
            matches!(
                &exit.failure,
                InitFault::Check(InitialCheck::Invariant {
                    which,
                    fate: Fate::Pruned,
                    ..
                }) if which.name.as_str() == "Inv"
            ),
            "{exit:?}"
        );
        assert_eq!(
            exit.checked,
            [Candidate {
                state: vec![1],
                admission: Admission::Pruned,
            }]
        );
    }

    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn successor_endpoint() {
        let dir = tempfile::tempdir().unwrap();
        let spec = write(dir.path(), "Ring", RING, PRUNED);
        let v = report(&mut cli(&spec, dir.path()), 12);
        assert_eq!(v["violation"]["property"], "Safe");
        assert_eq!(counts(&v), json!([3, 2, 2, 0]));
        let trace = v["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 3);
        for (i, step) in trace.iter().enumerate() {
            assert_eq!(step["vars"]["x"], i);
            assert_eq!(step.get("pruned"), (i == 2).then_some(&Value::Bool(true)));
        }
    }

    /// A state of two words: the search and the trace walk read and write both
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn wide_trace() {
        const WIDE: &str = r"---- MODULE Wide ----
EXTENDS Naturals
VARIABLES a, b, c, d
Init == /\ a = 0 /\ b = 0 /\ c = 0 /\ d = 0
Next == /\ a' = a + 1 /\ b' = b + 2 /\ c' = c + 3 /\ d' = d + 4
Safe == d < 12
====
";
        const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT Safe\n";
        assert_eq!(package("Wide", WIDE, CONFIG, Some(32)).layout().words(), 2);
        let dir = tempfile::tempdir().unwrap();
        let spec = write(dir.path(), "Wide", WIDE, CONFIG);
        let v = report(cli(&spec, dir.path()).args(["--int-bits", "32"]), 12);
        assert_eq!(v["violation"]["property"], "Safe");
        assert_eq!(counts(&v), json!([4, 4, 4, 0]));
        let trace = v["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 4);
        for (i, step) in trace.iter().enumerate() {
            assert_eq!(step["vars"], json!({"a": i, "b": i*2, "c": i*3, "d": i*4}));
        }
    }

    /// A VIEW fingerprints the projection, so states with one view are one; plain GPU BFS
    /// runs it deterministically through Metal, while `--compact` and GPU liveness stay refused
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn view_projection() {
        let art = runnable("Steps", STEPS, STEPS_CFG, None);
        assert!(art.meta().view);
        let model = fixture::model(&art);
        let out = bfs::search(Admitted::check(&model).unwrap(), &growing(64))
            .unwrap()
            .plain;
        assert_eq!(out.stop, None);
        assert_eq!(totals(&out.totals), (25, 16, 7));
        assert_eq!(out.device, gpu().name());
        assert_eq!(
            Admitted::<Compact, _>::check(&model).unwrap_err(),
            Refusal::View(ViewMode::Compact)
        );

        let dir = tempfile::tempdir().unwrap();
        let spec = write(dir.path(), "Steps", STEPS, STEPS_CFG);
        let v = report(&mut cli(&spec, dir.path()), 0);
        assert_eq!(counts(&v), json!([25, 16, 7, 0]), "{v}");
        assert!(v["trace"].is_null(), "{v}");

        // Liveness under VIEW remains refused on GPU
        let live_tla = "---- MODULE StepsLive ----
EXTENDS Naturals
VARIABLES x, y, h
Init == x = 0 /\\ y = 0 /\\ h = 0
Next == \\/ x < 3 /\\ x' = x + 1 /\\ y' = y /\\ h' = 0
        \\/ y < 3 /\\ y' = y + 1 /\\ x' = x /\\ h' = 1
Pos == <<x, y>>
Ends == <>(x = 3)
====
";
        let live_cfg = "INIT Init\nNEXT Next\nVIEW Pos\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n";
        let live_spec = write(dir.path(), "StepsLive", live_tla, live_cfg);
        let v = json_of(&mut cli(&live_spec, dir.path()), 1);
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
        assert_eq!(
            v["gpu_ineligible"]["blockers"][0]["kind"], "liveness",
            "{v}"
        );
        assert!(v["stats"].is_null(), "{v}");
    }

    /// Duplicate VIEW keys in Init: Metal must seed Init in exact Init order so state 0
    /// `(x = 0, h = 0)` wins `VIEW = 0` deterministically, matching 1-worker TLC
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn view_dup_init_matches_tlc() {
        let dir = tempfile::tempdir().unwrap();
        let cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

        // Case A: Init state 0 violates at x = 2 while states 1..7 stop at x = 1.
        // TLC: exit=12, 10 generated, 3 distinct, depth 3, trace (0,0)->(1,0)->(2,0).
        let tla_a = "---- MODULE ViewDupInitA ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h \\in 0..7
Next == IF h = 0 THEN x < 2 /\\ x' = x + 1 /\\ h' = 0 ELSE x < 1 /\\ x' = x + 1 /\\ h' = h
View == x
Inv == x < 2
====
";
        let spec_a = write(dir.path(), "ViewDupInitA", tla_a, cfg);
        let v = report(&mut cli(&spec_a, dir.path()), 12);
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(counts(&v), json!([10, 3, 3, 0]), "{v}");
        let trace_a: Vec<Value> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"].clone())
            .collect();
        assert_eq!(
            trace_a,
            [
                json!({"h": 0, "x": 0}),
                json!({"h": 0, "x": 1}),
                json!({"h": 0, "x": 2}),
            ],
            "{v}"
        );

        // Case B: Init state 0 passes Inv while states 1..7 would violate Inv.
        // TLC: exit=0, 10 generated, 3 distinct, depth 3.
        let tla_b = "---- MODULE ViewDupInitB ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h \\in 0..7
Next == IF h = 0 THEN x < 2 /\\ x' = x + 1 /\\ h' = 0 ELSE x < 1 /\\ x' = x + 1 /\\ h' = h
View == x
Inv == h = 0
====
";
        let spec_b = write(dir.path(), "ViewDupInitB", tla_b, cfg);
        let v = report(&mut cli(&spec_b, dir.path()), 0);
        assert!(v["violation"].is_null(), "{v}");
        assert_eq!(counts(&v), json!([10, 3, 3, 0]), "{v}");

        // Depth-0 Init fail: Init state 0 violates Inv while states 1..7 pass.
        // TLC: exit=12, violated by initial state (h = 0, x = 0).
        let tla_f0 = "---- MODULE ViewDupInitFail0 ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h \\in 0..7
Next == x' = x /\\ h' = h
View == x
Inv == h # 0
====
";
        let spec_f0 = write(dir.path(), "ViewDupInitFail0", tla_f0, cfg);
        let v = report(&mut cli(&spec_f0, dir.path()), 12);
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        let trace_f0: Vec<Value> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"].clone())
            .collect();
        assert_eq!(trace_f0, [json!({"h": 0, "x": 0})], "{v}");
    }

    /// Asymmetric VIEW collisions at depth >= 1: Metal must pick the earliest
    /// `(parent_idx, succ_ord)` representative deterministically, matching 1-worker TLC
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn view_asym_matches_tlc() {
        let dir = tempfile::tempdir().unwrap();
        let cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

        // Case A: Earliest winner (parent=0, succ_ord=0) -> (2,0,0) reaches (3,0,0) and
        // violates Inv == x < 3; all 15 later colliding candidates stutter and do not violate.
        // TLC: exit=12, 26 generated, 11 distinct, depth 4.
        let tla_a = "---- MODULE ViewAsymA ----
EXTENDS Integers
VARIABLES x, y, h
Init == x = 0 /\\ y = 0 /\\ h = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in 0..7 /\\ h' = 0)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y + 8)
  \\/ (x = 2 /\\ h = 0 /\\ x' = 3 /\\ y' = 0 /\\ h' = 0)
  \\/ (x = 2 /\\ h > 0 /\\ x' = 2 /\\ y' = 0 /\\ h' = h)
View == <<x, y>>
Inv == x < 3
====
";
        let spec_a = write(dir.path(), "ViewAsymA", tla_a, cfg);
        let v = report(&mut cli(&spec_a, dir.path()), 12);
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(counts(&v), json!([26, 11, 4, 0]), "{v}");
        let trace_a: Vec<Value> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"].clone())
            .collect();
        assert_eq!(
            trace_a,
            [
                json!({"h": 0, "x": 0, "y": 0}),
                json!({"h": 0, "x": 1, "y": 0}),
                json!({"h": 0, "x": 2, "y": 0}),
                json!({"h": 0, "x": 3, "y": 0}),
            ],
            "{v}"
        );

        // Case B: Earliest winner (2,0,0) satisfies Inv == h = 0 while all 15 later colliding
        // candidates have h > 0 and would violate Inv.
        // TLC: exit=0, 26 generated, 11 distinct, depth 4.
        let tla_b = "---- MODULE ViewAsymB ----
EXTENDS Integers
VARIABLES x, y, h
Init == x = 0 /\\ y = 0 /\\ h = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in 0..7 /\\ h' = 0)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y + 8)
  \\/ (x = 2 /\\ h = 0 /\\ x' = 3 /\\ y' = 0 /\\ h' = 0)
  \\/ (x = 2 /\\ h > 0 /\\ x' = 2 /\\ y' = 0 /\\ h' = h)
View == <<x, y>>
Inv == h = 0
====
";
        let spec_b = write(dir.path(), "ViewAsymB", tla_b, cfg);
        let v = report(&mut cli(&spec_b, dir.path()), 0);
        assert!(v["violation"].is_null(), "{v}");
        assert_eq!(counts(&v), json!([26, 11, 4, 0]), "{v}");
    }

    /// Asymmetric `VIEW` + `SYMMETRY` combined: two distinct depth-1 frontier states collide
    /// into one view/symmetry class at depth 2, so Metal must pick the earliest representative
    /// deterministically, matching 1-worker TLC
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn view_symmetry_asym_matches_tlc() {
        let dir = tempfile::tempdir().unwrap();

        // Case A: earliest winner `(2,1), h=0` satisfies `f[P1] >= f[P2] /\ h = 0`; colliding
        // `(1,2), h=1` from the second depth-1 frontier state would fail both conjuncts.
        // TLC: exit=0, 6 generated, 5 distinct, depth 4.
        let spec_a = write(dir.path(), "ViewSymAsymA", VIEW_SYM_ASYM_A, VIEW_SYM_CFG);
        let v = report(&mut cli(&spec_a, dir.path()), 0);
        assert!(v["violation"].is_null(), "{v}");
        assert_eq!(counts(&v), json!([6, 5, 4, 0]), "{v}");

        // Case B: only earliest winner `(2,1), h=0` steps to `(2,2), h=0` and violates Inv;
        // colliding `(1,2), h=1` stutters and would falsely pass.
        // TLC: exit=12, 6 generated, 5 distinct, depth 4, exact 4-state trace.
        let spec_b = write(dir.path(), "ViewSymAsymB", VIEW_SYM_ASYM_B, VIEW_SYM_CFG);
        let v = report(&mut cli(&spec_b, dir.path()), 12);
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(counts(&v), json!([6, 5, 4, 0]), "{v}");
        let trace_b: Vec<Value> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"].clone())
            .collect();
        assert_eq!(
            trace_b,
            [
                json!({"f": {"P1": 0, "P2": 0}, "h": 0}),
                json!({"f": {"P1": 1, "P2": 0}, "h": 0}),
                json!({"f": {"P1": 2, "P2": 1}, "h": 0}),
                json!({"f": {"P1": 2, "P2": 2}, "h": 0}),
            ],
            "{v}"
        );
    }

    /// Successor `ViewEvalError`: `VIEW` succeeds on `Init` and depths 1..3, then raises on
    /// successor `x = 4`. Metal's search stops at the erroring level, its ordered trace walk
    /// cannot name the error, and the CPU settles the check on TLC's exit 75, counts and trace
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn view_successor_eval_error_matches_tlc() {
        let art = runnable(
            "ViewEvalErrorSucc",
            VIEW_EVAL_ERROR_SUCC,
            VIEW_EVAL_ERROR_SUCC_CFG,
            None,
        );
        let model = fixture::model(&art);
        let searched = bfs::search(Admitted::check(&model).unwrap(), &growing(64))
            .unwrap()
            .plain;
        assert_eq!(searched.stop.map(|s| s.err), Some(ERR_ENCODING));
        assert_eq!(searched.totals.distinct, 4);

        let stop = settle(&art, &[], &growing(64)).unwrap_err();
        let device::DeviceStop::Unsettled(left) = stop else {
            panic!("{stop:?}")
        };
        // the record has the trap's bit for an error or for a value past the encoding
        assert_eq!(left.sighting, device::Sighting::Possible);
        assert_eq!(left.why.kind, warpspec_lir::gpu::Kind::UnsupportedConstruct);

        let dir = tempfile::tempdir().unwrap();
        let spec = write(
            dir.path(),
            "ViewEvalErrorSucc",
            VIEW_EVAL_ERROR_SUCC,
            VIEW_EVAL_ERROR_SUCC_CFG,
        );
        // --gpu and the default backend (tier 0 off, so the GPU goes first) both settle on TLC's
        // exit 75, counts and trace
        let mut auto = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        auto.arg("check")
            .arg(&spec)
            .args(["--json", "--cache-dir"])
            .arg(dir.path())
            .env("WARPSPEC_TIER0", "off")
            .env_remove("WARPSPEC_NO_GPU")
            .env_remove("WARPSPEC_ARCH")
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CUDA_BACKEND");
        for cmd in [&mut cli(&spec, dir.path()), &mut auto] {
            let v = settled_on_cpu(cmd, 75, "unsupported_construct");
            assert_eq!(v["result"], "error", "{v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{v}");
            assert_eq!(v["error"]["action"], "Next", "{v}");
            assert_eq!(counts(&v), json!([5, 4, 4, 0]), "{v}");
            let trace: Vec<Value> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["vars"].clone())
                .collect();
            assert_eq!(
                trace,
                [
                    json!({"steps": 0, "x": 0}),
                    json!({"steps": 1, "x": 1}),
                    json!({"steps": 2, "x": 2}),
                    json!({"steps": 3, "x": 3}),
                ],
                "{v}"
            );
        }
    }

    /// The orbit member a search keeps decides what its asymmetric invariant sees: TLC keeps
    /// the first one it meets, and so must the exact, compact and spilled Metal searches
    #[test]
    #[ignore = "needs a Metal GPU: run through the GPU queue with --ignored"]
    fn symmetry_keeps_tlc_orbit_members() {
        let dir = tempfile::tempdir().unwrap();
        let (_, lead) = fixture::orbit(OrbitCheck::Lead);
        let model = fixture::model(&lead);
        let exit = settle(&lead, &[], &growing(64)).unwrap();
        assert_eq!(exit.claim().outcome(), &finished(9, 6, 5));
        for spill in [None, Some((dir.path(), 1))] {
            let out = compact::run(
                Admitted::check(&model).unwrap(),
                &compact_options(1024, spill),
            )
            .unwrap();
            assert_eq!(out.stop, None, "{spill:?}");
            assert_eq!(totals(&out.totals), (9, 6, 5), "{spill:?}");
        }

        let (package, low) = fixture::orbit(OrbitCheck::Low);
        let model = fixture::model(&low);
        let exit = settle(&low, &[], &growing(64)).unwrap();
        assert!(
            matches!(
                exit.claim().outcome(),
                SearchExit::Bfs(BfsExit::ExpansionFailure(_))
            ),
            "{:?}",
            exit.claim()
        );
        let (code, path) = first_failure(&model);
        assert_eq!(code, 1);
        assert_eq!(
            orbit_members(&package, &path),
            [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)]
        );
        for spill in [None, Some((dir.path(), 1))] {
            let out = compact::run(
                Admitted::check(&model).unwrap(),
                &compact_options(1024, spill),
            )
            .unwrap();
            assert_eq!(out.stop.map(|s| (s.err, s.inv)), Some((ERR_INVARIANT, 1)));
        }
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    }
}
