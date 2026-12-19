//! The checked-in models (model/gen) compiled with Cranelift: every one compiles, and those
//! that fit in memory search to TLC's counts through the in-crate BFS

#[path = "support/images.rs"]
mod images;

#[path = "support/source.rs"]
pub mod source;

use std::path::{Path, PathBuf};

use warpspec_cranelift::bfs::{self, ProbeCounts, ProbeEnd, Stop};
use warpspec_cranelift::{CompiledModel, CompiledProbe, StateBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

use source::module as model;

fn compile(name: &str) -> CompiledProbe {
    CompiledProbe::compile(&source::probe(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn check(name: &str, want: (u64, u64, u64)) {
    let m = compile(name);
    let start = std::time::Instant::now();
    let got = bfs::count(&m);
    eprintln!(
        "{name}: compile {:.1} ms, search {:.3} s, {got:?}",
        m.compile_time().as_secs_f64() * 1e3,
        start.elapsed().as_secs_f64()
    );
    let (distinct, generated, depth) = want;
    assert_eq!(
        got,
        ProbeCounts {
            distinct,
            generated,
            depth,
            end: ProbeEnd::Exhausted
        },
        "{name}"
    );
}

#[test]
fn every_model_compiles() {
    let mut names: Vec<String> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .map(|entry| {
            entry
                .unwrap()
                .path()
                .file_stem()
                .unwrap()
                .to_str()
                .unwrap()
                .to_owned()
        })
        .collect();
    names.sort();
    assert!(names.len() >= 38, "{names:?}");
    let mut failed = Vec::new();
    for name in &names {
        let module = match source::try_probe(name) {
            Ok(module) => module,
            Err(e) => {
                failed.push(format!("{name}: {e}"));
                continue;
            }
        };
        match CompiledProbe::compile(&module) {
            Ok(m) => eprintln!("{name}: {:.1} ms", m.compile_time().as_secs_f64() * 1e3),
            Err(e) => failed.push(format!("{name}: {e}")),
        }
    }
    assert!(
        failed.is_empty(),
        "{} of {} failed:\n{}",
        failed.len(),
        names.len(),
        failed.join("\n")
    );
}

#[test]
fn ewd998big_n2_matches_tlc() {
    let (distinct, generated, depth) = (16_354, 83_308, 35);
    check("ewd998big_n2", (distinct, generated, depth));
    images::verdict(
        model("ewd998big_n2"),
        bfs::Counts {
            distinct,
            generated,
            depth,
            stop: None,
        },
    );
    images::probe(
        source::probe("ewd998big_n2"),
        ProbeCounts {
            distinct,
            generated,
            depth,
            end: ProbeEnd::Exhausted,
        },
    );
}

#[test]
fn lm_c6_matches_tlc() {
    check("lm_c6", (724_274, 2_729_079, 61));
}

#[test]
fn ewd998_n3_matches_tlc() {
    check("ewd998_n3", (1_520_618, 11_238_019, 59));
}

#[test]
fn lm_n4c3_matches_tlc() {
    check("lm_n4c3", (955_798, 7_302_151, 33));
}

#[test]
fn lm_c7_matches_tlc() {
    check("lm_c7", (1_528_797, 5_694_623, 67));
}

#[test]
fn pc_r2_matches_tlc() {
    check("pc_r2", (1_321_761, 16_959_159, 28));
}

#[test]
fn lm_c8_matches_tlc() {
    check("lm_c8", (2_763_329, 10_216_216, 72));
}

#[test]
fn kvs_small_matches_tlc() {
    check("kvs_small", (3_409_605, 56_349_379, 23));
}

#[test]
#[ignore = "4.5M states; run with --release -- --ignored"]
fn lm_c9_matches_tlc() {
    check("lm_c9", (4_508_936, 16_590_792, 80));
}

#[test]
#[ignore = "6.9M states; run with --release -- --ignored"]
fn lm_c10_matches_tlc() {
    check("lm_c10", (6_859_761, 25_165_148, 89));
}

#[test]
#[ignore = "21M states; run with --release -- --ignored"]
fn pc_a4_matches_tlc() {
    check("pc_a4", (21_180_165, 299_056_063, 34));
}

#[test]
#[ignore = "17M states; run with --release -- --ignored"]
fn kvs_medium_matches_tlc() {
    check("kvs_medium", (17_220_672, 365_609_473, 22));
}

#[rustfmt::skip]
#[path = "../../../model/gen/trace_deadlock.rs"]
mod trace_deadlock;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_diehard.rs"]
mod trace_diehard;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_twoinv.rs"]
mod trace_twoinv;

/// The same model file compiled by rustc, behind the BFS's `Model`
macro_rules! rustc_model {
    ($m:ident) => {{
        struct R;

        impl bfs::Model for R {
            fn words(&self) -> usize {
                $m::W
            }

            fn init(&self) -> &[u64] {
                $m::INIT.as_flattened()
            }

            fn init_generated(&self) -> u64 {
                $m::INIT_GENERATED
            }

            fn check_deadlock(&self) -> bool {
                $m::CHECK_DEADLOCK
            }

            fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
                struct K<'a>(&'a mut StateBuf);
                impl $m::Sink for K<'_> {
                    fn generated(&mut self) {
                        self.0.generated();
                    }
                    fn emit(&mut self, s: &$m::State) {
                        self.0.push(s);
                    }
                    fn overflow(&mut self) {
                        self.0.overflow();
                    }
                    // the JIT build has no pruned event, as a model library has none, so the rustc
                    // build it is compared with skips those checks too
                    const PRUNED: bool = false;
                    fn pruned(&mut self, _: u32) {}
                }
                $m::successors(s.try_into().expect("a state"), &$m::Params, &mut K(out))
            }

            fn invariants_hold(&self, s: &[u64]) -> u32 {
                $m::invariants_hold(s.try_into().expect("a state"), &$m::Params)
            }

            fn fingerprint(&self, s: &[u64]) -> u64 {
                $m::fingerprint(s.try_into().expect("a state"))
            }
        }
        R
    }};
}

/// Searches the Cranelift verdict build of `name` to a stop, which must be `want` and reached at
/// the counts the rustc build stops at
fn check_verdict(name: &str, rustc: &dyn bfs::Model, want: Stop) {
    let m = CompiledModel::compile(&model(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let got = bfs::search(&m);
    eprintln!("{name}: {got:?}");
    assert_eq!(got.stop, Some(want), "{name}");
    assert_eq!(got, bfs::search(rustc), "{name}");
}

#[test]
fn deadlock_is_found() {
    check_verdict(
        "trace_deadlock",
        &rustc_model!(trace_deadlock),
        Stop::Deadlock,
    );
}

#[test]
fn violated_invariant_is_found() {
    // the 1-based index into INVARIANT_NAMES of the first invariant that fails
    let not_solved = 1 + trace_diehard::INVARIANT_NAMES
        .iter()
        .position(|&n| n == "NotSolved")
        .expect("NotSolved") as u32;
    check_verdict(
        "trace_diehard",
        &rustc_model!(trace_diehard),
        Stop::Invariant(not_solved),
    );
    let first = bfs::search(&rustc_model!(trace_twoinv)).stop;
    assert!(
        matches!(first, Some(Stop::Invariant(c)) if c != 0),
        "{first:?}"
    );
    check_verdict(
        "trace_twoinv",
        &rustc_model!(trace_twoinv),
        first.expect("a stop"),
    );
}

#[rustfmt::skip]
#[path = "../../../model/gen/trace_pruned.rs"]
mod trace_pruned;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_pruned_init.rs"]
mod trace_pruned_init;
#[rustfmt::skip]
#[path = "../../../model/gen/pruned_seq_prop.rs"]
mod pruned_seq_prop;
#[rustfmt::skip]
#[path = "../../../model/gen/pruned_seq_guard_elem.rs"]
mod pruned_seq_guard_elem;
#[rustfmt::skip]
#[path = "../../../model/gen/spill_all_pruned.rs"]
mod spill_all_pruned;

/// What one `successors` call reports: the kept states' words, the successors generated, the
/// overflows and the failed checks on pruned successors, in order
type Step = (Vec<u64>, u64, u64, Vec<u32>);

/// The rustc build's `successors`, Init's states and `INIT_PRUNED`
type RustcBuild = (fn(&[u64]) -> Step, &'static [u64], &'static [u32]);

/// `successors` of the rustc build of a model, with a sink that asks for the pruned checks
macro_rules! rustc_step {
    ($m:ident) => {{
        fn step(s: &[u64]) -> Step {
            struct K(Step);
            impl $m::Sink for K {
                fn generated(&mut self) {
                    self.0.1 += 1;
                }
                fn emit(&mut self, s: &$m::State) {
                    self.0.0.extend_from_slice(s);
                }
                fn overflow(&mut self) {
                    self.0.2 += 1;
                }
                const PRUNED: bool = true;
                fn pruned(&mut self, code: u32) {
                    self.0.3.push(code);
                }
            }
            let mut k = K(Default::default());
            $m::successors(s.try_into().expect("a state"), &$m::Params, &mut k);
            k.0
        }
        (
            step as fn(&[u64]) -> Step,
            $m::INIT.as_flattened(),
            $m::INIT_PRUNED,
        )
    }};
}

/// The Cranelift build of `name`, lowered with its checks on pruned states, reports the same
/// successors, overflows and failed pruned checks as the rustc build from every reachable state,
/// and the same `INIT_PRUNED`
fn pruned_checks_match(name: &str, (rustc, init, init_pruned): RustcBuild) {
    let m = CompiledModel::compile(&model(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert!(m.meta().pruned_checks && m.meta().pruned_lowered, "{name}");
    assert_eq!(m.meta().init_pruned, init_pruned, "{name}");
    let w = m.words();
    let mut seen: std::collections::HashSet<Vec<u64>> =
        init.chunks(w).map(<[u64]>::to_vec).collect();
    let mut todo: Vec<Vec<u64>> = seen.iter().cloned().collect();
    let mut buf = StateBuf::new(w);
    let mut failures = 0;
    while let Some(s) = todo.pop() {
        buf.clear();
        m.successors(&s, &mut buf);
        let jit: Step = (
            buf.words().to_vec(),
            buf.generated_count(),
            buf.overflow_count(),
            buf.pruned().iter().map(|p| p.code).collect(),
        );
        let want = rustc(&s);
        assert_eq!(jit, want, "{name}: successors of {s:?}");
        failures += want.3.len();
        for t in want.0.chunks(w) {
            if seen.insert(t.to_vec()) {
                todo.push(t.to_vec());
            }
        }
    }
    assert!(
        failures > 0 || !init_pruned.is_empty(),
        "{name}: no pruned check failed"
    );
}

/// A model that checks the states its CONSTRAINT prunes compiles with those checks: TLC's
/// violation on pruned x = 4 shows up as the rustc build reports it. The skipping lowering
/// leaves them out, so compiling it as the checked model is refused
#[test]
fn pruned_state_checks_match_rustc() {
    pruned_checks_match("trace_pruned", rustc_step!(trace_pruned));
    pruned_checks_match("trace_pruned_init", rustc_step!(trace_pruned_init));
    pruned_checks_match("pruned_seq_prop", rustc_step!(pruned_seq_prop));
    pruned_checks_match("pruned_seq_guard_elem", rustc_step!(pruned_seq_guard_elem));
    pruned_checks_match("spill_all_pruned", rustc_step!(spill_all_pruned));
    // the search stops on Inv at pruned x = 4, and at the pruned initial state x = 3
    let m = CompiledModel::compile(&model("trace_pruned")).expect("compiles");
    assert_eq!(bfs::search(&m).stop, Some(Stop::Pruned(1)));
    let m = CompiledModel::compile(&model("trace_pruned_init")).expect("compiles");
    assert_eq!(bfs::search(&m).stop, Some(Stop::Pruned(1)));
    check_probe_rejection("trace_pruned");
    assert!(CompiledModel::compile(&model("trace_diehard")).is_ok());
}

fn check_probe_rejection(name: &str) {
    let module = source::probe(name);
    assert_eq!(
        warpspec_lir::verify(module.clone().into_module()).unwrap_err(),
        warpspec_lir::VerifyError::DroppedPrunedChecks
    );
    assert!(CompiledProbe::compile(&module).is_ok());
}

#[test]
fn packed_probe_cannot_drop_checks_in_a_verdict() {
    check_probe_rejection("init_order_pruned");
    let verdict = CompiledModel::compile(&model("init_order_pruned")).unwrap();
    assert_eq!(bfs::search(&verdict).stop, Some(Stop::Pruned(2)));
}

/// `invariant_failed` checks one invariant alone: ContinueAll's initial state fails both of
/// its invariants, which `invariants_hold` reports only the first of
#[test]
fn each_invariant_is_checked_alone() {
    let m = compile("continue_all");
    let init = m.meta().init.clone();
    assert_eq!(init.len(), m.words(), "one initial state");
    assert_eq!(m.invariants_hold(&init), 1);
    let codes: Vec<Option<u32>> = (1..=2).map(|k| m.invariant_failed(&init, k)).collect();
    assert_eq!(codes, [Some(1), Some(2)]);
}

/// Cranelift's library BFS checks initial states (kept and pruned) in Init's generation order
/// (`init_at`), reporting invariant B (code 2) at x = 0 before invariant A (code 1) at x = 1
#[test]
fn bfs_search_respects_init_at_order() {
    let fixture = |name: &str| CompiledModel::compile(&model(name)).expect("compile fixture");
    let kept = fixture("init_order_gpu");
    assert_eq!(bfs::search(&kept).stop, Some(Stop::Invariant(2)));

    let pruned = fixture("init_order_pruned");
    assert_eq!(bfs::search(&pruned).stop, Some(Stop::Pruned(2)));
}

#[test]
fn discarded_successor_visits_match_the_rust_runner() {
    use trace_pruned::trace::{self, Kind, Visit};
    use warpspec_abi as abi;
    use warpspec_lir::{ir::VisitOp, opt::optimize, pruned::Decoder};

    struct Visits(Vec<VisitOp>);
    impl Visit for Visits {
        fn int(&mut self, v: i64) {
            self.0.push(VisitOp::Int(v));
        }
        fn boolean(&mut self, v: bool) {
            self.0.push(VisitOp::Bool(v));
        }
        fn string(&mut self, v: &'static str) {
            self.0.push(VisitOp::String(v.into()));
        }
        fn model_value(&mut self, v: &'static str) {
            self.0.push(VisitOp::ModelValue(v.into()));
        }
        fn open(&mut self, k: Kind) {
            self.0.push(VisitOp::Open(match k {
                Kind::Set => abi::KIND_SET,
                Kind::Seq => abi::KIND_SEQ,
                Kind::Rec => abi::KIND_REC,
                Kind::Fun => abi::KIND_FUN,
            }));
        }
        fn field(&mut self, name: &'static str) {
            self.0.push(VisitOp::Field(name.into()));
        }
        fn close(&mut self) {
            self.0.push(VisitOp::Close);
        }
    }

    let raw = model("trace_pruned");
    for module in [&raw, &optimize(&raw)] {
        let decoder = Decoder::new(module).unwrap();
        let mut compared = Vec::new();
        trace::successors(&trace_pruned::INIT[0], |_, parent| {
            trace::pruned(parent, |slot, _, cursor| {
                for (i, name) in trace_pruned::VAR_NAMES.iter().enumerate() {
                    let mut rust = Visits(Vec::new());
                    trace::pruned_var(parent, slot, cursor, i, &mut rust);
                    let direct = decoder.successor_var(parent, slot, cursor, i).unwrap();
                    assert_eq!(direct, rust.0, "{name}");
                    assert!(!direct.is_empty());
                    compared.push(*name);
                }
            });
        });
        assert_eq!(compared, ["x", "pair", "r"]);
    }
}
