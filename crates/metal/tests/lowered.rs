//! The generator's MSL lowering of the checked-in models in model/gen, run on Metal against
//! TLC's counts, lowered as the CLI lowers them, with the checks on the states a constraint
//! prunes (`warpspec_lir::lower_module`)
#![cfg(target_os = "macos")]

use std::path::Path;

use warpspec_lir::Dialect;
use warpspec_lir::admission::Admitted;
use warpspec_lir::gpu::Kind;
use warpspec_metal::Model;
use warpspec_metal::bfs::{self, Options};
use warpspec_metal::runtime::Gpu;
use warpspec_metal::trace::{MAX_RUN, Tracer};
use warpspec_trace::Target;

#[path = "support/model.rs"]
mod model;
use model::lowered;

fn check(name: &str, slots_log2: u32, frontier: u64, want: (u64, u64, u64)) {
    let model = lowered(name);
    let opts = Options::fixed(slots_log2, frontier);
    let out = bfs::run(Admitted::check(&model).unwrap(), &opts)
        .unwrap_or_else(|e| panic!("{name}: {e:?}"));
    eprintln!(
        "{name}: {:?} search {:.3} s gpu {:.3} s compile {:.3} s",
        out.totals, out.seconds, out.gpu_s, out.compile_s
    );
    assert_eq!(out.stop, None, "{name}");
    assert_eq!(
        (out.totals.distinct, out.totals.gen_all, out.totals.depth),
        want,
        "{name}"
    );
}

/// Every checked-in model lowers, and its MSL compiles
#[test]
fn every_model_lowers_and_compiles() {
    let gpu = Gpu::new().expect("a Metal device");
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../model/gen");
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .expect("model/gen")
        .filter_map(|e| {
            e.ok()?
                .path()
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
        })
        .collect();
    names.sort();
    let mut failed = Vec::new();
    for name in &names {
        // a model the Metal liveness pass cannot check with its pruned states still compiles
        // without those checks, which is the MSL it would otherwise run
        let module = model::source::compile(name);
        let res = warpspec_lir::lower_module(module.clone(), name, Dialect::Msl)
            .map(Into::into)
            .or_else(|b| match b.kind {
                Kind::PrunedChecks => warpspec_lir::lower_module_skipping_pruned_checks(
                    module.into(),
                    name,
                    Dialect::Msl,
                ),
                _ => Err(b),
            })
            .map_err(|b| b.to_string())
            .and_then(|low| {
                let src = warpspec_metal::format_program_source(
                    low.meta().words,
                    low.code(),
                    warpspec_metal::KERNELS,
                );
                gpu.compile(&src).map(|_| ()).map_err(|e| format!("{e}"))
            });
        if let Err(e) = res {
            failed.push(format!("{name}: {e}"));
        }
    }
    assert!(
        failed.is_empty(),
        "{} of {} failed:\n{}",
        failed.len(),
        names.len(),
        failed.join("\n\n")
    );
}

#[test]
fn ewd998_n3_matches_tlc() {
    check("ewd998_n3", 22, 1 << 20, (1_520_618, 11_238_019, 59));
}

#[test]
fn lm_c8_matches_tlc() {
    check("lm_c8", 23, 1 << 21, (2_763_329, 10_216_216, 72));
}

#[test]
fn kvs_small_matches_tlc() {
    check("kvs_small", 23, 1 << 22, (3_409_605, 56_349_379, 23));
}

#[test]
fn pc_a4_matches_tlc() {
    check("pc_a4", 26, 1 << 23, (21_180_165, 299_056_063, 34));
}

#[test]
fn kvs_medium_matches_tlc() {
    check("kvs_medium", 26, 1 << 23, (17_220_672, 365_609_473, 22));
}

/// From a 2^18-slot table that may grow, ahead of a fill or (with the load trigger off)
/// after one, the counts are the fixed table's
#[test]
fn growing_tables_keep_tlc_counts() {
    for (name, want) in [
        ("kvs_small", (3_409_605, 56_349_379, 23)),
        ("lm_c8", (2_763_329, 10_216_216, 72)),
    ] {
        let model = lowered(name);
        for grow_load in [0.5, 2.0] {
            let opts = Options {
                max_slots_log2: 26,
                grow_load,
                ..Options::fixed(18, 1 << 22)
            };
            let out = bfs::run(Admitted::check(&model).unwrap(), &opts)
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            eprintln!("{name} grow_load {grow_load}: {:?}", out.grows);
            assert_eq!(out.stop, None, "{name}");
            assert_eq!(
                (out.totals.distinct, out.totals.gen_all, out.totals.depth),
                want,
                "{name} grow_load {grow_load}"
            );
            assert!(!out.grows.is_empty(), "{name}");
        }
    }
}

/// Every checked-in model whose one word is its own key searches its plain BFS on a dense
/// bitmap, with the stop and the counts of the same search on a fingerprint table: the
/// bitmap sets one bit per state where the table probes for its fingerprint
#[test]
fn dense_bitmaps_keep_the_tables_counts_and_stops() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../model/gen");
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .expect("model/gen")
        .filter_map(|e| {
            e.ok()?
                .path()
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
        })
        .collect();
    names.sort();
    // a fixed table is the caller's capacity, which a bitmap would quietly replace
    assert!(!Options::fixed(18, 1 << 20).dense);
    let mut failed = Vec::new();
    let mut compared = 0;
    for name in names {
        // a liveness model with pruned states never reaches the Metal search, and liveness
        // keeps the table anyway
        let low =
            match warpspec_lir::lower_module(model::source::compile(&name), &name, Dialect::Msl) {
                Ok(low) => low,
                Err(b) if matches!(b.kind, Kind::PrunedChecks) => continue,
                Err(b) => panic!("{name}: {b}"),
            };
        let model = Model::from_runnable(&low.into_runnable()).unwrap();
        let m = model.meta();
        if !(1..=28).contains(&m.dense_key_bits) || m.words != 1 || m.live() {
            continue;
        }
        let run = |dense: bool| {
            let opts = Options {
                max_slots_log2: 24,
                dense,
                ..Options::fixed(18, 1 << 20)
            };
            bfs::run(Admitted::check(&model).unwrap(), &opts)
                .unwrap_or_else(|e| panic!("{name} dense {dense}: {e:?}"))
        };
        let (bitmap, table) = (run(true), run(false));
        if bitmap.dense.is_none() || table.dense.is_some() {
            failed.push(format!(
                "{name}: dense {:?} and {:?}",
                bitmap.dense, table.dense
            ));
            continue;
        }
        if (bitmap.stop, bitmap.totals) != (table.stop, table.totals) {
            failed.push(format!(
                "{name}: bitmap {:?} {:?}, table {:?} {:?}",
                bitmap.stop, bitmap.totals, table.stop, table.totals
            ));
            continue;
        }
        compared += 1;
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(compared >= 10, "{compared} dense models");
}

/// The shortest counterexample `model` reaches, found on the GPU expanding at most `run`
/// states at once
fn gpu_trace(model: &Model, target: Target, run: usize) -> warpspec_trace::Path {
    let mut t =
        Tracer::with_run(Admitted::check(model).unwrap(), run).expect("compile the trace kernels");
    warpspec_trace::reconstruct(&mut t, target, 1 << 20).expect("a trace")
}

/// The invariant code of `name` in `model`
fn code_of(model: &Model, name: &str) -> u32 {
    1 + model
        .meta()
        .invariant_names
        .iter()
        .position(|n| n == name)
        .expect("the invariant") as u32
}

/// The GPU traces of the CPU runner's trace fixtures (host/src/trace.rs `tests`) have TLC's
/// lengths, end in the reported failure, and do not depend on how many states an expansion
/// takes
#[test]
fn gpu_traces_have_tlc_lengths() {
    for (name, inv, len) in [
        ("trace_diehard", Some("NotSolved"), 7),
        ("trace_mcdieharder", Some("NotSolved"), 7),
        // a family slot model
        ("trace_missionaries", Some("Solution"), 12),
        ("trace_hanoi", Some("NotSolved"), 32),
        ("trace_rich", Some("Safe"), 6),
        ("trace_values", Some("Inv"), 2),
        ("trace_twoinv", Some("B"), 2),
        ("trace_deadlock", None, 3),
    ] {
        let model = lowered(name);
        let target = inv.map_or(Target::Deadlock, |n| Target::Invariant(code_of(&model, n)));
        let path = gpu_trace(&model, target, MAX_RUN);
        assert_eq!(path.states.len(), len, "{name}");
        assert_eq!(path.slots.len(), len - 1, "{name}");
        assert!(
            path.states.iter().all(|s| s.len() == model.meta().words),
            "{name}"
        );
        // the first state is an initial one
        let w = model.meta().words;
        assert!(
            model.meta().init.chunks(w).any(|s| s == path.states[0]),
            "{name}"
        );
        for run in [1, 3] {
            assert_eq!(gpu_trace(&model, target, run), path, "{name} run {run}");
        }
    }
}

/// DieHard's trace takes TLC's actions, slot by slot
#[test]
fn gpu_trace_takes_tlc_actions() {
    // FillSmallJug, FillBigJug, EmptySmallJug, EmptyBigJug, SmallToBig, BigToSmall
    let model = lowered("trace_diehard");
    let path = gpu_trace(
        &model,
        Target::Invariant(code_of(&model, "NotSolved")),
        MAX_RUN,
    );
    assert_eq!(path.slots, vec![1, 5, 2, 5, 1, 5]);
    // A fails at x = 2 too, but the run reported B, which fails first at x = 1
    let model = lowered("trace_twoinv");
    let b = gpu_trace(&model, Target::Invariant(code_of(&model, "B")), MAX_RUN);
    let a = gpu_trace(&model, Target::Invariant(code_of(&model, "A")), MAX_RUN);
    assert_ne!(a.states[1], b.states[1]);
}

/// Under `INIT_ERROR` the search checks Init's level and stops with the VIEW's error, even
/// where Init's states outgrow the table, whose growth would otherwise run the next level:
/// ViewInitGrow's Next breaks Inv at depth 1, which TLC never reaches
#[test]
fn init_error_stops_after_inits_level_through_a_growth() {
    let model = lowered("view_init_grow");
    assert!(model.meta().view && model.meta().view_init_error);
    // 2^18 slots at a load of 1e-4 grow past 26 states, so Init's 41 pause the step to grow
    for (slots_log2, max, grow_load) in [(18, 20, 1e-4), (18, 18, 0.5)] {
        let opts = Options {
            max_slots_log2: max,
            grow_load,
            ..Options::fixed(slots_log2, 1024)
        };
        let out = bfs::run(Admitted::check(&model).unwrap(), &opts).expect("the search runs");
        // TLC stops inside Init with its 42 states generated and the 41 distinct on the queue
        let cut = warpspec_lir::meta::InitCutoff {
            generated: 42,
            distinct: 41,
        };
        assert_eq!(
            out.stop,
            Some(warpspec_metal::Stop::init_view(cut)),
            "2^{slots_log2} slots"
        );
        assert_eq!(
            model.meta().init_totals(&out.stop.expect("a stop")),
            Some(cut),
            "2^{slots_log2} slots"
        );
        assert_eq!(
            (out.totals.distinct, out.totals.depth),
            // the step after the seed counts Init's level as depth 1, as TLC does
            (41, 1),
            "2^{slots_log2} slots"
        );
        assert_eq!(
            model.meta().stop_message(&out.stop.expect("a stop")),
            "checker error: error evaluating the cfg's VIEW on an initial state"
        );
    }
}

/// Nested expression blocks and labeled blocks exiting from inner loops/switches (the shape
/// generated for witness searches and recursive operators such as `AtomicLog.tla`) must lower
/// to structured MSL without C++ lambdas or GNU statement expressions and execute on Metal
#[test]
fn nested_expression_blocks_compile_and_run_on_metal() {
    #[path = "support/nested.rs"]
    mod nested;
    let (m, _) = nested::nested_blocks(6)
        .finish_with_meta("nested_blocks_metal")
        .unwrap();
    let runnable = warpspec_lir::lower_module(m, "nested_blocks_metal", Dialect::Msl)
        .expect("lower MSL")
        .into_runnable();
    let msl = runnable.code();
    assert!(!msl.contains("[&]"), "MSL must not contain lambdas:\n{msl}");
    assert!(
        !msl.contains("({"),
        "MSL must not contain GNU statement expressions:\n{msl}"
    );

    let model = Model::from_runnable(&runnable).expect("sealed Metal model");
    let out = bfs::run(Admitted::check(&model).unwrap(), &Options::fixed(18, 64))
        .expect("Metal BFS runs");
    assert_eq!(out.stop, None);
    // States 0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 (7 distinct, 7 generated: 1 init + 6 steps, depth 7)
    assert_eq!(
        (out.totals.distinct, out.totals.gen_all, out.totals.depth),
        (7, 7, 7)
    );
}
