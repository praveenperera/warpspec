//! Cranelift's `traced_successors` and `first_failure` against the generated Rust model's
//! `trace::successors` and `trace::overflows` on every reachable state: the same slots and
//! successors, in the same order, and the same first failing build, its fault and its site

#[path = "support/ir.rs"]
pub mod ir;

#[path = "support/source.rs"]
pub mod source;

use std::collections::{HashSet, VecDeque};

use warpspec_cranelift::{FirstFailure, TracedModel};

#[rustfmt::skip]
#[path = "../../../model/gen/ewd998_n3.rs"]
mod ewd998_n3;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_missionaries.rs"]
mod trace_missionaries;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_hanoi.rs"]
mod trace_hanoi;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_overflow.rs"]
mod trace_overflow;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_constraint_fault.rs"]
mod trace_constraint_fault;
#[rustfmt::skip]
#[path = "../../ptx/fixtures/pruning_fault.rs"]
mod pruning_fault;
#[rustfmt::skip]
#[path = "../../ptx/fixtures/pruned_wrap.rs"]
mod pruned_wrap;

type Edges = Vec<(u32, Vec<u64>)>;

/// The site a model names for an error TLC raises on a successor it has already counted as
/// generated, such as one a CONSTRAINT raises; the generator's and the host's `GENERATED_SITE`
const GENERATED_SITE: u64 = u64::MAX - 5;

/// Walks the states `rust` reaches from `init` (up to `limit`), comparing each state's
/// traced successors and first overflowing slot under both builds; returns the states
/// compared
fn compare(
    name: &str,
    init: &[Vec<u64>],
    limit: usize,
    rust: impl Fn(&[u64]) -> (Edges, Option<(u32, u32, u64, Vec<u64>)>),
) -> usize {
    let m = source::module(name);
    let traced = TracedModel::compile(&m).unwrap_or_else(|e| panic!("{name}: {e}"));
    let mut seen: HashSet<Vec<u64>> = init.iter().cloned().collect();
    let mut queue: VecDeque<Vec<u64>> = init.iter().cloned().collect();
    let mut compared = 0;
    while let Some(s) = queue.pop_front() {
        let (want, overflow) = rust(&s);
        let mut got = Edges::new();
        traced.traced_successors(&s, &mut |k, t| got.push((k, t.to_vec())));
        assert_eq!(got, want, "{name}: state {s:x?}");
        // these models check no pruned state, so only a build that overflows fails
        let first = traced.first_failure(&s, None).map(|f| match f {
            FirstFailure::Overflow {
                slot,
                fault,
                site,
                it,
            } => (slot, Some(fault.to_code()), site, it),
            FirstFailure::Pruned { .. } => panic!("{name}: asked for no pruned code"),
        });
        assert_eq!(
            first,
            overflow.map(|(k, f, site, it)| (k, Some(f), site, it)),
            "{name}: state {s:x?}"
        );
        compared += 1;
        for (_, t) in want {
            if seen.len() < limit && seen.insert(t.clone()) {
                queue.push_back(t);
            }
        }
    }
    compared
}

macro_rules! rust_edges {
    ($m:ident) => {
        |s: &[u64]| -> (Edges, Option<(u32, u32, u64, Vec<u64>)>) {
            let st: $m::State = s.try_into().expect("a state");
            let mut out = Edges::new();
            $m::trace::successors(&st, |k, t| out.push((k, t.to_vec())));
            let mut first = None;
            $m::trace::overflows(&st, false, |k, f, site, it| {
                first.get_or_insert_with(|| (k, f, site, it.to_vec()));
            });
            (out, first)
        }
    };
}

#[test]
fn plain_slots_match_rustc() {
    let init: Vec<Vec<u64>> = ewd998_n3::INIT.iter().map(|s| s.to_vec()).collect();
    let n = compare("ewd998_n3", &init, 5000, rust_edges!(ewd998_n3));
    assert!(n >= 5000, "compared {n} states");
    let init: Vec<Vec<u64>> = trace_hanoi::INIT.iter().map(|s| s.to_vec()).collect();
    let n = compare("trace_hanoi", &init, 5000, rust_edges!(trace_hanoi));
    assert!(n > 10, "compared {n} states");
}

#[test]
fn cursor_slots_match_rustc() {
    let init: Vec<Vec<u64>> = trace_missionaries::INIT
        .iter()
        .map(|s| s.to_vec())
        .collect();
    let n = compare(
        "trace_missionaries",
        &init,
        5000,
        rust_edges!(trace_missionaries),
    );
    assert!(n > 10, "compared {n} states");
}

/// TraceOverflow's Div divides by zero once x = 2, the overflow whose action the trace names
#[test]
fn overflow_slot_matches_rustc() {
    let init: Vec<Vec<u64>> = trace_overflow::INIT.iter().map(|s| s.to_vec()).collect();
    let n = compare("trace_overflow", &init, 100, rust_edges!(trace_overflow));
    assert_eq!(n, 4, "x = 0 to 3");
    let m = source::module("trace_overflow");
    let traced = TracedModel::compile(&m).expect("compile");
    let names = trace_overflow::SLOT_NAMES;
    let at = |x: u64| {
        traced
            .first_failure(&[x], None)
            .map(|f| names[f.slot() as usize])
    };
    assert_eq!((at(0), at(1), at(2)), (None, None, Some("Div")));
    // a division by zero is an error the Integers module raises, not a value outside the
    // encoding, and `build` leaves it as site 0
    let Some(FirstFailure::Overflow { fault, site, .. }) = traced.first_failure(&[2], None) else {
        panic!("Div fails from x = 2");
    };
    assert_eq!(
        (Some(fault.to_code()), site),
        (
            Some(trace_overflow::FAULT_EVAL | trace_overflow::FAULT_MODULE),
            0
        )
    );
}

enum SlotResult {
    Unknown,
    Saturated,
}

fn trace_slot(result: SlotResult) -> TracedModel {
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
    TracedModel::compile(&warpspec_lir::verify(b.finish().unwrap()).unwrap()).unwrap()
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
fn pruning_fault_matches_rustc() {
    let init: Vec<Vec<u64>> = trace_constraint_fault::INIT
        .iter()
        .map(|s| s.to_vec())
        .collect();
    let n = compare(
        "trace_constraint_fault",
        &init,
        100,
        rust_edges!(trace_constraint_fault),
    );
    assert!(n >= 4, "compared {n} states");
    let m = source::module("pruning_fault");
    let traced = TracedModel::compile(&m).expect("compile");
    let Some(FirstFailure::Overflow { fault, site, .. }) = traced.first_failure(&[0], None) else {
        panic!("state constraint fails from x = 0");
    };
    assert_eq!(
        (Some(fault.to_code()), site),
        (
            Some(pruning_fault::FAULT_ASSERT | pruning_fault::FAULT_CONSTRAINT),
            GENERATED_SITE
        )
    );
    assert_eq!(
        traced.first_failure_skipping(&[0], None, pruning_fault::FAULT_PRUNING),
        None
    );
    let Some(FirstFailure::Overflow { fault, site, .. }) = traced.first_failure(&[1], None) else {
        panic!("action constraint fails from x = 1");
    };
    assert_eq!(
        (Some(fault.to_code()), site),
        (
            Some(
                pruning_fault::FAULT_EVAL
                    | pruning_fault::FAULT_ACTION_CONSTRAINT
                    | pruning_fault::FAULT_MODULE
            ),
            GENERATED_SITE
        )
    );
    assert_eq!(
        traced.first_failure_skipping(&[1], None, pruning_fault::FAULT_PRUNING),
        None
    );
}

/// A value Next appends past its element range stops its slot with a Next fault, no pruning
/// flag, before the CONSTRAINT reading it in slot 0 or the ACTION_CONSTRAINT pruning it in
/// slot 1 runs, in Cranelift's build as in the generated Rust's: a rebuilt trace that skips
/// the pruning checks still stops on it
#[test]
fn a_value_past_its_encoding_stops_before_pruning() {
    let init: Vec<Vec<u64>> = pruned_wrap::INIT.iter().map(|s| s.to_vec()).collect();
    let m = source::module("pruned_wrap");
    let traced = TracedModel::compile(&m).expect("compile");
    let want = FirstFailure::Overflow {
        slot: 0,
        fault: warpspec_abi::FaultKind::EncodingLimit,
        site: 2,
        it: Vec::new(),
    };
    assert_eq!(traced.first_failure(&init[0], None), Some(want.clone()));
    assert_eq!(
        traced.first_failure_skipping(&init[0], None, pruned_wrap::FAULT_PRUNING),
        Some(want)
    );
    let mut first = Vec::new();
    let st: pruned_wrap::State = init[0].as_slice().try_into().expect("a state");
    pruned_wrap::trace::overflows(&st, true, |k, f, site, _| first.push((k, f, site)));
    assert_eq!(
        first,
        [
            (0, pruned_wrap::FAULT_OVERFLOW, 2),
            (1, pruned_wrap::FAULT_OVERFLOW, 2)
        ]
    );
}

/// The pure fault function returns zero for a successful build even if its count saturated
#[test]
fn a_wide_fork_has_a_nonzero_next_fault() {
    let m = source::module("fork_violation");
    let traced = TracedModel::compile(&m).expect("compile");
    assert_eq!(
        traced.first_failure_skipping(&[0], None, warpspec_abi::FAULT_PRUNING),
        Some(FirstFailure::Overflow {
            slot: 0,
            fault: warpspec_abi::FaultKind::EncodingLimit,
            site: warpspec_abi::FORK_SITE,
            it: Vec::new(),
        })
    );
}

/// A saturated slot ABI fixture still reports a nonzero encoding-limit fault on `FORK_SITE`
#[test]
fn saturated_slot_has_a_nonzero_next_fault() {
    let traced = trace_slot(SlotResult::Saturated);
    assert_eq!(
        traced.first_failure_skipping(&[0], None, warpspec_abi::FAULT_PRUNING),
        Some(FirstFailure::Overflow {
            slot: 0,
            fault: warpspec_abi::FaultKind::EncodingLimit,
            site: warpspec_abi::FORK_SITE,
            it: Vec::new(),
        })
    );
}
