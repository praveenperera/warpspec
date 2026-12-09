//! Sibling backend parity for lazy unions and lazy filters: the LIR interpreter, MSL
//! emitter, and CUDA emitter preserve TLC's initial generation count, repeated successors,
//! operand-swap first failing successor, and lazy-filter `ENABLED` witness

use std::path::Path;
use warpspec_lir::Dialect;
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{HostFn, Int};

struct Capture {
    generated: u64,
    kept: Vec<u64>,
    overflowed: bool,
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

    fn visit(&mut self, f: HostFn, _: &[Value]) -> Result<(), Error> {
        panic!("unexpected visit {f:?}");
    }
}

fn lazy_union_src() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ptx/fixtures/lazy_union.rs");
    std::fs::read_to_string(&path).expect("read ptx/fixtures/lazy_union.rs")
}

#[test]
fn lir_interpreter_and_gpu_dialects_preserve_lazy_union_repeats_and_witness() {
    let src = lazy_union_src();
    let m = warpspec_lir::lower(&src).expect("lowers to LIR");

    // Init: {<<0,0>>, <<2,2>>} \cup ((0..0) \X (0..0)) generates 3 initial states, 2 distinct
    assert_eq!(m.meta.init_generated, 3);
    assert_eq!(m.meta.init, [0, 66]);

    let it = Interp::new(&m).expect("interpreter");
    let state = |w: u64| Value::Array(vec![Value::int(Int::U64, i128::from(w))]);

    // Inv includes ENABLED over a lazy filter whose second member evaluates <<TRUE>>[5]:
    // both initial states pass Inv (code 0) because the lazy filter stops at <<0,0>>
    for init_word in [0u64, 66u64] {
        let code = it
            .call("invariants_hold", &mut [state(init_word)], None)
            .expect("invariants_hold")
            .bits()
            .expect("u32");
        assert_eq!(code, 0, "initial state {init_word} must satisfy Inv");
    }

    // Next from <<0,0>>: built {<<1,1>>, <<5,5>>} precedes lazy (5..5) \X (5..5), so <<1,1>>
    // (word 33) comes first and fails Inv (code 1), and <<5,5>> (word 165) repeats twice
    let mut cap0 = Capture {
        generated: 0,
        kept: Vec::new(),
        overflowed: false,
    };
    let n0 = it
        .call("successors", &mut [state(0)], Some(&mut cap0))
        .expect("successors from <<0,0>>")
        .bits()
        .expect("u32");
    assert!(!cap0.overflowed);
    assert_eq!(n0, 3);
    assert_eq!(cap0.generated, 3);
    assert_eq!(cap0.kept, [33, 165, 165]);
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
    assert_eq!(ok_code, 0, "successor <<5,5>> must satisfy Inv");

    // Next from <<2,2>>: {<<2,2>>} \cup ((2..2) \X (2..2)) generates <<2,2>> (word 66) twice
    let mut cap2 = Capture {
        generated: 0,
        kept: Vec::new(),
        overflowed: false,
    };
    let n2 = it
        .call("successors", &mut [state(66)], Some(&mut cap2))
        .expect("successors from <<2,2>>")
        .bits()
        .expect("u32");
    assert!(!cap2.overflowed);
    assert_eq!(n2, 2);
    assert_eq!(cap2.generated, 2);
    assert_eq!(cap2.kept, [66, 66]);

    // Both GPU dialects (MSL for Metal, CUDA C++ for NVRTC) lower and keep init_generated = 3
    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let low = warpspec_lir::lower_model(&src, "LazyUnion", dialect)
            .unwrap_or_else(|e| panic!("{dialect:?}: {}", e.reason));
        assert_eq!(low.meta.init_generated, 3, "{dialect:?}");
        assert_eq!(low.meta.init, [0, 66], "{dialect:?}");
    }
}

fn pruned_cup_src() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ptx/fixtures/pruned_cup.rs");
    std::fs::read_to_string(&path).expect("read ptx/fixtures/pruned_cup.rs")
}

/// TLC 2026.11.28 on ptx/fixtures/PrunedCup.tla: 4 generated, 2 distinct, depth 2, exit 0.
/// The CONSTRAINT prunes `Lazy \cup {}` and `{} \cup Lazy` before their fingerprints would
/// list the lazy intersection, so neither raises its error, and only `Kept`'s x = 2 is kept
#[test]
fn lir_interpreter_and_gpu_dialects_prune_a_lazy_union_before_forcing_it() {
    let src = pruned_cup_src();
    let m = warpspec_lir::lower(&src).expect("lowers to LIR");
    assert_eq!(m.meta.init_generated, 1);
    assert_eq!(m.meta.init, [0]);

    let it = Interp::new(&m).expect("interpreter");
    let mut cap = Capture {
        generated: 0,
        kept: Vec::new(),
        overflowed: false,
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
    assert!(
        !cap.overflowed,
        "a pruned lazy union must not raise its error"
    );
    assert_eq!(n, 3);
    assert_eq!(cap.generated, 3);
    assert_eq!(cap.kept, [2]);

    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let low = warpspec_lir::lower_model(&src, "PrunedCup", dialect)
            .unwrap_or_else(|e| panic!("{dialect:?}: {}", e.reason));
        assert_eq!(low.meta.init_generated, 1, "{dialect:?}");
        assert_eq!(low.meta.init, [0], "{dialect:?}");
    }
}
