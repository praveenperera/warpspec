//! The compact search on Metal (`--compact`, `--spill`) against TLC's counts, with the spill
//! tier forced through every path: a tiny compact set flushes into runs many times a level,
//! small candidate buffers split chunks into spans that overflow and run again, and a host
//! memory budget of 0 puts every run and frontier chunk in a file
#![cfg(target_os = "macos")]

use std::path::{Path, PathBuf};

use warpspec_metal::Model;
use warpspec_metal::bfs::{self, Options as Plain};
use warpspec_metal::compact::{self, Options, Outcome, SpillOptions};

fn lowered(name: &str) -> Model {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../model/gen/{name}.rs"));
    let src = std::fs::read_to_string(&path).expect("read the model");
    let low = warpspec_lir::lower_model(&src, name, warpspec_lir::Dialect::Msl)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    }
}

fn spill_dir(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("metal-spill")
        .join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn opts(buckets: u64, cands: u64, spill: Option<(PathBuf, u64)>) -> Options {
    Options {
        buckets,
        level_slots_log2: 18,
        chunk: (cands / 8).max(1),
        cands,
        group: 256,
        levels: false,
        spill: spill.map(|(dir, ram)| SpillOptions {
            dir,
            ram: Some(ram),
        }),
    }
}

fn run(model: &Model, o: &Options) -> Outcome {
    let name = &model.meta.name;
    let out = compact::run(model, o).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    eprintln!(
        "{name} buckets {} cands {}: {:?} search {:.3} s gpu {:.3} s spill {}",
        o.buckets,
        o.cands,
        out.totals,
        out.seconds,
        out.gpu_s,
        out.spill.as_ref().map_or("-".into(), |s| s.to_string())
    );
    out
}

fn counts(out: &Outcome) -> (u64, u64, u64) {
    (out.totals.distinct, out.totals.gen_all, out.totals.depth)
}

#[test]
fn forced_spills_keep_tlc_counts() {
    // TLC v1.8.0, as host/tests/spill.rs and metal/tests/lowered.rs; KeyValueStore's states
    // have about 16 successors, so its spans overflow 256 candidates
    /// The model, its compact set's buckets and candidate buffer, the host memory budgets to
    /// run it under and TLC's distinct, generated and depth
    type Case = (&'static str, u64, u64, &'static [u64], (u64, u64, u64));
    let cases: [Case; 5] = [
        (
            "ewd998big_n2",
            16,
            64,
            &[0, 64 << 10, 1 << 30],
            (16_354, 83_308, 35),
        ),
        ("lm_c6", 16, 64, &[0, 1 << 30], (724_274, 2_729_079, 61)),
        ("kvs_small", 256, 256, &[0], (3_409_605, 56_349_379, 23)),
        (
            "ewd998_n3",
            1024,
            4096,
            &[64 << 10],
            (1_520_618, 11_238_019, 59),
        ),
        (
            "kvs_medium",
            1 << 16,
            1 << 14,
            &[1 << 30],
            (17_220_672, 365_609_473, 22),
        ),
    ];
    for (name, buckets, cands, rams, want) in cases {
        let model = lowered(name);
        for &ram in rams {
            let dir = spill_dir(&format!("{name}-{ram}"));
            let out = run(&model, &opts(buckets, cands, Some((dir.clone(), ram))));
            assert_eq!(out.stop, None, "{name} ram {ram}");
            assert_eq!(counts(&out), want, "{name} ram {ram}");
            let s = out.spill.as_ref().expect("a spill report");
            let n = |k: &str| s[k].as_u64().unwrap_or_else(|| panic!("{k} in {s}"));
            assert!(n("flushes") > 10, "{name}: {s}");
            assert!(n("found_in_runs") > 0, "{name}: {s}");
            if name == "kvs_small" {
                assert!(n("reruns") > 0, "{name}: {s}");
            }
            if ram == 0 {
                assert!(n("file_runs") > 0 && n("file_chunks") > 0, "{name}: {s}");
                // only the file runs' fence indexes stay in memory
                assert_eq!(n("run_keys_ram"), 0, "{name}: {s}");
                assert!(n("peak_ram") * 64 <= n("bytes_written"), "{name}: {s}");
            }
            if ram == 1 << 30 {
                assert_eq!(n("file_runs"), 0, "{name}: {s}");
            }
            // the run's directory goes when it ends
            assert_eq!(
                std::fs::read_dir(&dir).unwrap().count(),
                0,
                "{name}: files left in {}",
                dir.display()
            );
        }
    }
}

/// Without `--spill` the compact set holds the whole visited set, and a set too small for it
/// stops the search where it filled
#[test]
fn compact_without_spill_keeps_tlc_counts_or_stops_full() {
    for (name, buckets, want) in [
        ("ewd998_n3", 1 << 18, (1_520_618, 11_238_019, 59)),
        ("lm_c8", 1 << 19, (2_763_329, 10_216_216, 72)),
        ("pc_a4", 1 << 22, (21_180_165, 299_056_063, 34)),
    ] {
        let model = lowered(name);
        let out = run(&model, &opts(buckets, 1 << 20, None));
        assert_eq!(out.stop, None, "{name}");
        assert_eq!(counts(&out), want, "{name}");
        assert!(out.spill.is_none());
    }

    let model = lowered("ewd998_n3");
    let err = compact::run(&model, &opts(1 << 14, 1 << 16, None)).expect_err("a full set");
    assert!(
        format!("{err}").starts_with("checker error: compact set full at depth "),
        "{err}"
    );
}

#[test]
fn forced_spills_stop_where_the_plain_search_stops() {
    for (name, want) in [
        ("trace_diehard", "invariant violated: NotSolved"),
        ("trace_deadlock", "deadlock"),
        ("trace_twoinv", "invariant violated: "),
    ] {
        let model = lowered(name);
        let plain = bfs::run(&model, &Plain::fixed(18, 1 << 16)).expect("plain search");
        let out = run(&model, &opts(16, 64, Some((spill_dir(name), 0))));
        let (a, b) = (
            plain.stop.expect("plain stops"),
            out.stop.expect("spill stops"),
        );
        assert_eq!(
            model.meta.stop_message(&b),
            model.meta.stop_message(&a),
            "{name}"
        );
        assert!(model.meta.stop_message(&b).contains(want), "{name}");
    }
}

/// The compact search, spilling or not, and the simulator refuse a model with a VIEW
/// themselves, in the CPU runner's words, whoever calls them
#[test]
fn a_view_model_is_refused_by_the_compact_search_and_the_simulator() {
    let src = include_str!("fixtures/view_init_grow.rs");
    let low = warpspec_lir::lower_model(src, "view_init_grow", warpspec_lir::Dialect::Msl)
        .expect("lowers");
    let model = Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    };
    let dir = std::env::temp_dir();
    for spill in [None, Some((dir, 0))] {
        let err = compact::run(&model, &opts(1 << 14, 1 << 16, spill)).expect_err("refused");
        assert!(
            err.to_string()
                .starts_with("--compact under the cfg's VIEW is not supported"),
            "{err}"
        );
    }
    let err = warpspec_metal::sim::Simulator::new(&model)
        .err()
        .expect("refused");
    assert!(
        err.to_string()
            .starts_with("--simulate under the cfg's VIEW is not supported"),
        "{err}"
    );
}
