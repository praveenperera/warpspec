//! Lazy unions preserve TLC's initial repeats and successor order. Check the
//! interpreter's verdicts and first witness, the packed build and trap codes, and
//! the corresponding metadata emitted for both GPU dialects.

#[path = "support/pipeline_fixtures.rs"]
pub mod fixtures;

use warpspec_abi::{FaultKind, INV_OVERFLOW, NO_SITE, TrapReason};
use warpspec_interp::Verdict;
use warpspec_lir::Dialect;
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{HostFn, Int};
use warpspec_lir::traced::{Event, Outcome, TraceWalk};

struct Capture {
    generated: u64,
    kept: Vec<u64>,
    overflowed: bool,
    builds: Vec<(u32, u32, Outcome)>,
}

impl Sink for Capture {
    fn generated(&mut self) {
        self.generated += 1;
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }

    fn emit(&mut self, s: Value) {
        let Value::Array(ws) = s else {
            panic!("expected state array, got {s:?}");
        };
        let word = u64::try_from(ws[0].bits().expect("u64 state word")).expect("u64");
        self.kept.push(word);
    }

    fn pruned(&mut self, _: u32) {}

    fn trace(&mut self, event: Event<'_>) -> Result<bool, Error> {
        let Event::Build {
            slot,
            copies,
            outcome,
            state,
            ..
        } = event
        else {
            panic!("unexpected ordered trace event {event:?}");
        };
        self.builds.push((slot, copies, outcome));
        if outcome == Outcome::Kept {
            assert_eq!(state.len(), 1);
            self.kept.push(state[0]);
        }
        Ok(false)
    }

    fn visit(&mut self, f: HostFn, _: &[Value]) -> Result<(), Error> {
        panic!("unexpected visit {f:?}");
    }
}

#[test]
fn lir_interpreter_and_gpu_dialects_preserve_lazy_union_repeats_and_witness() {
    let m = fixtures::gpu_module("lazy_union").unwrap();

    let report = fixtures::interpreted("lazy_union");
    assert_eq!(
        report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let stats = report.stats;
    assert_eq!((stats.generated, stats.distinct, stats.depth), (4, 3, 2));
    let init = stats.init.unwrap();
    assert_eq!((init.generated, init.distinct), (3, 2));
    let trace = report.trace.unwrap().json;
    let rows = trace["trace"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0]["vars"]["x"], serde_json::json!([0, 0]));
    assert_eq!(rows[1]["vars"]["x"], serde_json::json!([1, 1]));

    // Init: {<<0,0>>, <<2,2>>} \cup ((0..0) \X (0..0)) generates 3 initial states, 2 distinct
    assert_eq!(m.meta.init_generated, 3);
    assert_eq!(m.meta.init, [2, 74, 2]);

    let it = Interp::new(&m).expect("interpreter");
    let state = |w: u64| Value::Array(vec![Value::int(Int::U64, i128::from(w))]);

    // The interpreter short-circuits the lazy ENABLED filter. The compiled invariant
    // hands off this operation with the exact Unsupported trap and invariant index.
    let enabled_trap = INV_OVERFLOW | TrapReason::Unsupported.to_inv_bits() | 1;
    for init_word in [2u64, 74] {
        let code = it
            .call("invariants_hold", &mut [state(init_word)], None)
            .expect("invariants_hold")
            .bits()
            .expect("u32");
        assert_eq!(code, u128::from(enabled_trap), "initial state {init_word}");
    }

    // Next from <<0,0>>: built {<<1,1>>, <<5,5>>} precedes lazy (5..5) \X (5..5), so <<1,1>>
    // (word 38) comes first and fails Inv (code 1), and <<5,5>> (word 182) repeats twice
    let mut cap0 = Capture {
        generated: 0,
        kept: Vec::new(),
        overflowed: false,
        builds: Vec::new(),
    };
    let n0 = it
        .call("successors", &mut [state(2)], Some(&mut cap0))
        .expect("successors from <<0,0>>")
        .bits()
        .expect("u32");
    assert!(!cap0.overflowed);
    assert_eq!(n0, 3);
    assert_eq!(cap0.generated, 3);
    assert_eq!(cap0.kept, [38, 182, 182]);
    let fail_code = it
        .call("invariants_hold", &mut [state(cap0.kept[0])], None)
        .expect("invariants_hold on <<1,1>>")
        .bits()
        .expect("u32");
    assert_eq!(fail_code, 1, "first successor <<1,1>> must fail Inv");
    let ok_code = it
        .call("invariants_hold", &mut [state(cap0.kept[1])], None)
        .expect("invariants_hold on <<5,5>>")
        .bits()
        .expect("u32");
    assert_eq!(
        ok_code,
        u128::from(enabled_trap),
        "successor <<5,5>> reaches ENABLED"
    );

    // Next from <<2,2>>: {<<2,2>>} \cup ((2..2) \X (2..2)) generates <<2,2>> (word 74) twice
    let mut cap2 = Capture {
        generated: 0,
        kept: Vec::new(),
        overflowed: false,
        builds: Vec::new(),
    };
    let n2 = it
        .call("successors", &mut [state(74)], Some(&mut cap2))
        .expect("successors from <<2,2>>")
        .bits()
        .expect("u32");
    assert!(!cap2.overflowed);
    assert_eq!(n2, 2);
    assert_eq!(cap2.generated, 2);
    assert_eq!(cap2.kept, [74, 74]);

    // Both GPU dialects (MSL for Metal, CUDA C++ for NVRTC) lower and keep init_generated = 3
    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let low = warpspec_lir::lower_module(m.clone(), "LazyUnion", dialect)
            .unwrap_or_else(|e| panic!("{dialect:?}: {}", e.reason));
        assert_eq!(low.meta().init_generated, 3, "{dialect:?}");
        assert_eq!(low.meta().init, [2, 74, 2], "{dialect:?}");
    }
}

#[test]
fn lir_interpreter_and_gpu_dialects_prune_a_lazy_union_before_forcing_it() {
    let m = fixtures::gpu_module("pruned_cup").unwrap();
    assert_eq!(m.meta.init_generated, 1);
    assert_eq!(m.meta.init, [0]);

    let report = fixtures::interpreted("pruned_cup");
    assert_eq!(report.verdict, Verdict::Passed);
    let stats = report.stats;
    assert_eq!((stats.generated, stats.distinct, stats.depth), (4, 2, 2));

    // The search must hand off rather than force TLC's lazy intersection.
    let it = Interp::new(&m).expect("interpreter");
    let mut cap = Capture {
        generated: 0,
        kept: Vec::new(),
        overflowed: false,
        builds: Vec::new(),
    };
    let n = it
        .call(
            "successors",
            &mut [Value::Array(vec![Value::int(Int::U64, 0)])],
            Some(&mut cap),
        )
        .expect("successors from x = 0")
        .bits()
        .expect("u32");
    assert!(cap.overflowed);
    assert_eq!(n, 0);
    assert_eq!(cap.generated, 0);
    assert!(cap.kept.is_empty());

    let n = it
        .call(
            TraceWalk::Ordered.name(),
            &mut [Value::Array(vec![Value::int(Int::U64, 0)])],
            Some(&mut cap),
        )
        .expect("ordered builds from x = 0")
        .bits()
        .expect("u32");
    assert_eq!(n, 3);
    let mixed_kinds = Outcome::Failed {
        fault: FaultKind::Trap(TrapReason::MixedKinds).to_code(),
        site: NO_SITE,
    };
    assert_eq!(
        cap.builds,
        [
            (0, 1, mixed_kinds),
            (1, 1, mixed_kinds),
            (2, 1, Outcome::Kept)
        ]
    );
    assert_eq!(cap.kept, [2]);

    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let low = warpspec_lir::lower_module(m.clone(), "PrunedCup", dialect)
            .unwrap_or_else(|e| panic!("{dialect:?}: {}", e.reason));
        assert_eq!(low.meta().init_generated, 1, "{dialect:?}");
        assert_eq!(low.meta().init, [0], "{dialect:?}");
    }
}
