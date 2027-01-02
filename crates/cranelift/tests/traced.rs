//! The faults Cranelift's `first_failure` finds, by the code and site a trace names, and
//! Cranelift's ordered walk against the LIR interpreter's: the same builds, outcomes, cursors
//! and successors, in the same order. The differential tests compare its `traced_successors`
//! and `first_failure` with rustc's build of the same module

#[path = "support/ir.rs"]
pub mod ir;

#[path = "support/source.rs"]
pub mod source;

use std::collections::{HashSet, VecDeque};
use std::ops::ControlFlow;

use warpspec_abi::{
    FAULT_ACTION_CONSTRAINT, FAULT_ASSERT, FAULT_CONSTRAINT, FAULT_EVAL, FAULT_MODULE,
    FAULT_PRUNING,
};
use warpspec_cranelift::{FirstFailure, TracedModel};
use warpspec_lir::interp::{Error as InterpError, Interp, Sink, Value};
use warpspec_lir::ir::Int;
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_lir::verify::VerifiedModule;

/// The site a model names for an error TLC raises on a successor it has already counted as
/// generated, such as one a CONSTRAINT raises; the generator's and the host's `GENERATED_SITE`
const GENERATED_SITE: u64 = u64::MAX - 5;

/// TraceOverflow's Div divides by zero once x = 2, the overflow whose action the trace names
#[test]
fn a_raising_slot_is_named_and_leaves_no_site() {
    let package = source::package("trace_overflow", source::VERDICT)
        .unwrap_or_else(|e| panic!("trace_overflow: {e}"));
    let traced = TracedModel::compile(package.lir().expect("verdict")).expect("compile");
    let names = package.layout().slot_names();
    let at = |x: u64| {
        traced
            .first_failure(&[x], None)
            .map(|f| names[f.slot() as usize].as_str())
    };
    assert_eq!((at(0), at(1), at(2)), (None, None, Some("Div")));
    // a division by zero is an error the Integers module raises, not a value outside the
    // encoding, and `build` leaves it as site 0
    let Some(FirstFailure::Overflow { fault, site, .. }) = traced.first_failure(&[2], None) else {
        panic!("Div fails from x = 2");
    };
    assert_eq!((fault.to_code(), site), (FAULT_EVAL | FAULT_MODULE, 0));
}

enum SlotResult {
    Unknown,
    Saturated,
}

fn trace_slot(result: SlotResult) -> TracedModel {
    TracedModel::compile(&slot_module(result)).unwrap()
}

/// One slot over a one-word state whose build fails with an unknown error, or succeeds with
/// a count past `MULT_MAX`
fn slot_module(result: SlotResult) -> VerifiedModule {
    use warpspec_lir::{
        build::StagedVal as V,
        ir::{Int, Pass, Ty},
    };
    let mut b = ir::slot();
    for name in ["build", "fault"] {
        b.func(name, Ty::Int(Int::U32), false, |f| {
            let state = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
            f.param("s", state.clone(), Pass::Ref)?;
            let t = f.param("t", state, Pass::RefMut)?;
            f.param("k", Ty::Int(Int::U32), Pass::Value)?;
            let mut body = f.body();
            body.assign(t.place(), V::fill(V::u64(0), 1))?;
            let (build, fault) = match result {
                SlotResult::Unknown => (
                    warpspec_abi::OVERFLOW,
                    warpspec_abi::FaultKind::UnknownError.to_code(),
                ),
                // zero copies in a successful build encode a count past MULT_MAX
                SlotResult::Saturated => (warpspec_abi::BUILT, 0),
            };
            body.ret(V::u32(if name == "build" { build } else { fault }))
        })
        .unwrap();
    }
    warpspec_lir::verify(b.finish().unwrap()).unwrap()
}

#[test]
fn unknown_fault_round_trips() {
    let unk_traced = trace_slot(SlotResult::Unknown);
    let Some(FirstFailure::Overflow { fault, site, .. }) = unk_traced.first_failure(&[3], None)
    else {
        panic!("slot fails from x = 3");
    };
    assert_eq!(
        (Some(fault.to_code()), site),
        (
            Some(warpspec_abi::FAULT_EVAL | warpspec_abi::FAULT_UNKNOWN),
            0
        )
    );
}

/// Pruning faults carry FAULT_CONSTRAINT / FAULT_ACTION_CONSTRAINT and GENERATED_SITE in
/// `first_failure`, and `first_failure_skipping(..., FAULT_PRUNING)` skips them so trace
/// rebuild ignores pruning checks
#[test]
fn a_pruning_fault_names_its_check() {
    let m = source::module("pruning_fault");
    let traced = TracedModel::compile(&m).expect("compile");
    let Some(FirstFailure::Overflow { fault, site, .. }) = traced.first_failure(&[0], None) else {
        panic!("state constraint fails from x = 0");
    };
    assert_eq!(
        (fault.to_code(), site),
        (FAULT_ASSERT | FAULT_CONSTRAINT, GENERATED_SITE)
    );
    assert_eq!(
        traced.first_failure_skipping(&[0], None, FAULT_PRUNING),
        None
    );
    let Some(FirstFailure::Overflow { fault, site, .. }) = traced.first_failure(&[1], None) else {
        panic!("action constraint fails from x = 1");
    };
    assert_eq!(
        (fault.to_code(), site),
        (
            FAULT_EVAL | FAULT_ACTION_CONSTRAINT | FAULT_MODULE,
            GENERATED_SITE
        )
    );
    assert_eq!(
        traced.first_failure_skipping(&[1], None, FAULT_PRUNING),
        None
    );
}

/// A value past its encoding stops its slot with a Next fault, no pruning flag, before the
/// CONSTRAINT and ACTION_CONSTRAINT that prune it run: a rebuilt trace that skips the pruning
/// checks still stops on it
#[test]
fn a_value_past_its_encoding_stops_before_pruning() {
    let m = source::module("pruned_wrap");
    let traced = TracedModel::compile(&m).expect("compile");
    let mut state = m.meta.init.clone();
    let (found, steps) = (0..)
        .find_map(|steps| {
            let found = traced.first_failure(&state, None);
            if found.is_none() {
                let mut kept = Vec::new();
                traced.traced_successors(&state, &mut |_, t| kept.push(t.to_vec()));
                assert_eq!(kept.len(), 1, "only Even is kept");
                state = kept.remove(0);
            }
            found.map(|f| (f, steps))
        })
        .expect("x leaves its encoding");
    assert!(steps > 0, "the first state fails");
    let FirstFailure::Overflow {
        slot, fault, site, ..
    } = &found
    else {
        panic!("{found:?}");
    };
    // Odd is the first slot, and only its successors are pruned
    assert_eq!(*slot, 0);
    assert_eq!(*fault, warpspec_abi::FaultKind::EncodingLimit);
    assert_ne!(*site, GENERATED_SITE);
    assert_eq!(
        traced.first_failure_skipping(&state, None, FAULT_PRUNING),
        Some(found)
    );
}

/// A build that stops on a value too large for its variable names it and the limit it is past
#[test]
fn a_value_past_its_encoding_leaves_its_number() {
    use warpspec_lir::ir::MisfitKind;

    let m = source::module("numbered_misfit");
    let traced = TracedModel::compile(&m).expect("compile");
    let values = [
        (0, "x", MisfitKind::Int),
        (1, "y", MisfitKind::Int),
        (2, "z", MisfitKind::Int),
        (3, "z", MisfitKind::SeqLen),
        (4, "w", MisfitKind::Int),
    ];
    for (slot, at, kind) in values {
        let mut state = m.meta.init.clone();
        let found = loop {
            if let Some(found) = traced.first_failure(&state, None) {
                break found;
            }
            let mut next = None;
            traced.traced_successors(&state, &mut |k, t| {
                if k == slot {
                    next = Some(t.to_vec());
                }
            });
            state = next.expect("the slot has a successor");
        };
        let FirstFailure::Overflow {
            slot: stopped,
            fault,
            site,
            ..
        } = found
        else {
            panic!("{found:?}");
        };
        assert_eq!(stopped, slot);
        assert_eq!(fault, warpspec_abi::FaultKind::EncodingLimit);
        let misfit = m.meta.misfit(warpspec_abi::classify_site(site));
        let named = misfit.map(|v| (v.at.as_str(), v.kind));
        assert_eq!(named, Some((at, kind)), "{site}");
    }
}

/// The pure fault function returns zero for a successful build even if its count saturated
#[test]
fn a_wide_fork_has_a_nonzero_next_fault() {
    let m = source::module("fork_violation");
    let traced = TracedModel::compile(&m).expect("compile");
    assert_eq!(
        traced.first_failure_skipping(&[0], None, FAULT_PRUNING),
        Some(FirstFailure::Overflow {
            slot: 0,
            fault: warpspec_abi::FaultKind::EncodingLimit,
            site: warpspec_abi::FORK_SITE,
            it: vec![0],
        })
    );
    let mut seen = Outcomes::default();
    assert_eq!(compare_ordered("fork", &m, vec![vec![0]], 1, &mut seen), 1);
    assert_eq!(seen.fork, 1);

    assert_stream(&m, 0, 1, true);

    // a saturated prefix must still respect an empty last factor
    let prefix = ('a'..='e')
        .map(|i| format!(r"(\E {i} \in 1..1024 : {i} > x) /\ "))
        .collect::<String>();
    let huge = family(&format!(r"{prefix}(\E f \in 1..1024 : f > x) /\ x' = 1"));
    assert_stream(&huge, 0, 1, true);
    let empty = family(&format!(r"{prefix}(\E f \in 1..1024 : f < x) /\ x' = 1"));
    assert_stream(&empty, 0, 0, false);
}

/// The search must see the first candidate before the stop, never the other way around
fn assert_stream(m: &VerifiedModule, x: u64, copies: u32, overflow: bool) {
    #[derive(Debug, PartialEq, Eq)]
    enum Item {
        Generated,
        Kept,
        Overflow,
    }
    #[derive(Default)]
    struct Stream(Vec<Item>);
    impl Sink for Stream {
        fn generated(&mut self) {
            self.0.push(Item::Generated);
        }
        fn emit(&mut self, state: Value) {
            assert_eq!(state, Value::Array(vec![Value::int(Int::U64, 1)]));
            self.0.push(Item::Kept);
        }
        fn overflow(&mut self) {
            self.0.push(Item::Overflow);
        }
        fn pruned(&mut self, code: u32) {
            panic!("unexpected pruned successor: {code}")
        }
    }
    let mut stream = Stream::default();
    let mut args = [Value::Array(vec![Value::int(Int::U64, x.into())])];
    let it = Interp::new(m).unwrap().with_fuel(1_000_000);
    assert_eq!(
        it.call("successors", &mut args, Some(&mut stream)),
        Ok(Value::int(Int::U32, copies.into()))
    );
    let mut expected = Vec::new();
    for _ in 0..copies {
        expected.extend([Item::Generated, Item::Kept]);
    }
    if overflow {
        expected.push(Item::Overflow);
    }
    assert_eq!(stream.0, expected);
}

/// A saturated slot ABI fixture still reports a nonzero encoding-limit fault on `FORK_SITE`
#[test]
fn saturated_slot_has_a_nonzero_next_fault() {
    let traced = trace_slot(SlotResult::Saturated);
    assert_eq!(
        traced.first_failure_skipping(&[0], None, FAULT_PRUNING),
        Some(FirstFailure::Overflow {
            slot: 0,
            fault: warpspec_abi::FaultKind::EncodingLimit,
            site: warpspec_abi::FORK_SITE,
            it: Vec::new(),
        })
    );
}

/// One build the ordered walk reports: slot, copies, outcome, cursor and successor
type Built = (u32, u32, Outcome, Vec<u64>, Vec<u64>);

/// The builds the ordered walk hands the interpreter's sink, in order
#[derive(Default)]
struct Builds(Vec<Built>);

impl Sink for Builds {
    fn generated(&mut self) {}
    fn overflow(&mut self) {}
    fn emit(&mut self, _: Value) {}
    fn pruned(&mut self, _: u32) {}

    fn trace(&mut self, ev: Event<'_>) -> Result<bool, InterpError> {
        let Event::Build {
            slot,
            copies,
            outcome,
            cursor,
            state,
        } = ev
        else {
            panic!("{ev:?}: an event the ordered walk does not report");
        };
        self.0
            .push((slot, copies, outcome, cursor.to_vec(), state.to_vec()));
        Ok(false)
    }
}

/// How many builds of each outcome a comparison met
#[derive(Debug, Default)]
struct Outcomes {
    intermediate: usize,
    kept: usize,
    passing_pruned: usize,
    failing_pruned: usize,
    failed: usize,
    fork: usize,
    cursors: usize,
}

/// Walks the states `m` reaches from `init` (up to `limit`), comparing the ordered walk's
/// every build, and what it returns, under Cranelift and the LIR interpreter
fn compare_ordered(
    name: &str,
    m: &VerifiedModule,
    init: Vec<Vec<u64>>,
    limit: usize,
    seen: &mut Outcomes,
) -> usize {
    let traced = TracedModel::compile(m).unwrap_or_else(|e| panic!("{name}: {e}"));
    let it = Interp::new(m).expect("the module's constants evaluate");
    let mut visited: HashSet<Vec<u64>> = init.iter().cloned().collect();
    let mut queue: VecDeque<Vec<u64>> = init.into_iter().collect();
    let mut compared = 0;
    while let Some(s) = queue.pop_front() {
        let mut want = Builds::default();
        let arg = Value::Array(
            s.iter()
                .map(|&w| Value::Int(Int::U64, i128::from(w)))
                .collect(),
        );
        let n = it
            .call(TraceWalk::Ordered.name(), &mut [arg], Some(&mut want))
            .unwrap_or_else(|e| panic!("{name}: state {s:x?}: {e}"))
            .bits()
            .expect("a count") as u32;
        let mut got = Vec::<Built>::new();
        let m = traced.walk(TraceWalk::Ordered, &s, &mut |ev| {
            let Event::Build {
                slot,
                copies,
                outcome,
                cursor,
                state,
            } = ev
            else {
                panic!("{name}: {ev:?}: an event the ordered walk does not report");
            };
            got.push((slot, copies, outcome, cursor.to_vec(), state.to_vec()));
            ControlFlow::Continue(())
        });
        assert_eq!(got, want.0, "{name}: state {s:x?}");
        assert_eq!(m, n, "{name}: state {s:x?}");
        compared += 1;
        for (_, _, outcome, cursor, t) in want.0 {
            seen.cursors += usize::from(cursor.iter().any(|&w| w != 0));
            match outcome {
                Outcome::Intermediate => seen.intermediate += 1,
                Outcome::Kept => {
                    seen.kept += 1;
                    if visited.len() < limit && visited.insert(t.clone()) {
                        queue.push_back(t);
                    }
                }
                Outcome::Pruned { code: 0 } => seen.passing_pruned += 1,
                Outcome::Pruned { .. } => seen.failing_pruned += 1,
                Outcome::Failed { .. } => seen.failed += 1,
                Outcome::Fork => seen.fork += 1,
            }
        }
    }
    compared
}

fn family(next: &str) -> VerifiedModule {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("Family.tla");
    std::fs::write(&path, format!("---- MODULE Family ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0 \\/ x = 1024\nNext == {next}\n====\n")).unwrap();
    std::fs::write(
        path.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    source::compile(
        path.to_str().unwrap(),
        None,
        source::VERDICT,
        Default::default(),
    )
    .unwrap()
    .lir()
    .unwrap()
    .clone()
}

#[test]
fn composition_counts_only_the_outer_intermediate() {
    let m = family(r"x = 0 /\ ((x' = 1) \cdot (x' = x + 1))");
    let mut seen = Outcomes::default();
    assert_eq!(
        compare_ordered("composition", &m, vec![vec![0]], 3, &mut seen),
        2
    );
    assert_eq!(
        (seen.intermediate, seen.kept, seen.passing_pruned),
        (1, 1, 0)
    );
}

fn families() {
    // only three members pass on each axis. no successful binding changes the state
    let m = family(r"(\E a \in 1..1024 : a > x) /\ (\E b \in 1..1024 : b > x) /\ x' = 1");
    let traced = TracedModel::compile(&m).unwrap();
    let mut all = Vec::new();
    traced.traced_successors(&[1021], &mut |slot, t| all.push((slot, t.to_vec())));
    assert_eq!(all, vec![(0, vec![1]); 9]);
    assert_stream(&m, 1021, 9, false);
    assert_stream(&m, 1024, 0, false);
    // sample the first draws of a million-way family, without collecting the tail
    let mut prefix = Vec::new();
    let count = traced.walk(TraceWalk::Ordered, &[0], &mut |event| {
        let Event::Build {
            slot: 0,
            copies: 1,
            outcome: Outcome::Kept,
            cursor: [ordinal],
            state: [1],
        } = event
        else {
            panic!("{event:?}")
        };
        prefix.push(*ordinal);
        if prefix.len() == 32 {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    });
    assert_eq!(count, 32);
    assert_eq!(prefix, (0..32).collect::<Vec<_>>());

    let mut seen = Outcomes::default();
    assert_eq!(
        compare_ordered("family", &m, vec![vec![1021], vec![1024]], 2, &mut seen),
        2
    );
    assert_eq!(seen.kept, 9);
    assert_eq!(seen.cursors, 8);

    // a bound variable used by the successor prevents collapsing this product
    let m = family(r"\E a \in 1..1024 : a > x /\ x' = a");
    let traced = TracedModel::compile(&m).unwrap();
    let mut states = Vec::new();
    traced.traced_successors(&[1021], &mut |_, state| states.push(state[0]));
    assert_eq!(states, [1022, 1023, 1024]);

    // identical outputs alone are not enough: the inner count depends on the outer binding
    let m = family(r"\E a \in 1..8 : a > x /\ (\E b \in 1..8 : b > a) /\ x' = 1");
    let traced = TracedModel::compile(&m).unwrap();
    let mut states = Vec::new();
    traced.traced_successors(&[5], &mut |_, state| states.push(state[0]));
    assert_eq!(states, [1, 1, 1]);
}

/// The ordered walk Cranelift compiles reports the interpreter's builds, in its order, on
/// every reachable state: kept successors and their copies, pruned ones passing and failing
/// their checks, a raising build, a fork past `MULT_MAX`, and family cursors
#[test]
fn ordered_walk_matches_the_interpreter() {
    families();
    let mut seen = Outcomes::default();
    let mut states = 0;
    for name in ["ordered_trace", "trace_constraint_fault"] {
        let m = source::module(name);
        let words = m.meta.words as usize;
        let init = m.meta.init.chunks(words).map(<[u64]>::to_vec).collect();
        states += compare_ordered(name, &m, init, 1000, &mut seen);
    }
    for (name, result) in [
        ("unknown", SlotResult::Unknown),
        ("saturated", SlotResult::Saturated),
    ] {
        states += compare_ordered(name, &slot_module(result), vec![vec![0]], 1, &mut seen);
    }
    assert!(states >= 10, "{states} states, {seen:?}");
    assert!(
        seen.kept > 0
            && seen.passing_pruned > 0
            && seen.failing_pruned > 0
            && seen.failed > 0
            && seen.fork > 0
            && seen.cursors > 0,
        "{seen:?}"
    );
}
