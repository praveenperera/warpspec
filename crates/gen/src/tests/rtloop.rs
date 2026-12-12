//! Quantifiers and filters over runtime sets wider than `LOOP_ELEMS` members stage their body
//! once inside a runtime loop, which the LIR interpreter runs to TLC's counts and verdicts, and
//! which lowers for Metal and CUDA

use super::{compile_model, emit};
use std::collections::BTreeSet;
use warpspec_lir::interp::{Interp, Sink, Value};

/// The successors one `successors` call emits, and how many it generated
#[derive(Default)]
struct Collector {
    emitted: Vec<Vec<u64>>,
    generated: u64,
    overflows: u64,
}

impl Sink for Collector {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn overflow(&mut self) {
        self.overflows += 1;
    }
    fn pruned(&mut self, _: u32) {}
    fn emit(&mut self, state: Value) {
        if let Value::Array(ws) = state {
            self.emitted.push(
                ws.iter()
                    .map(|v| v.bits().expect("a word") as u64)
                    .collect(),
            );
        }
    }
}

fn to_val(s: &[u64]) -> Value {
    Value::Array(
        s.iter()
            .map(|&w| Value::Int(warpspec_lir::ir::Int::U64, i128::from(w)))
            .collect(),
    )
}

/// How a breadth-first search of a generated model in the LIR interpreter ended: the distinct
/// states, generated states and depth it reached, and the first nonzero `invariants_hold` code
#[derive(Debug, PartialEq, Eq)]
struct Bfs {
    distinct: u64,
    generated: u64,
    depth: u64,
    invariant: u32,
}

/// The source the generator emits for `main` and `cfg`, with the model's initial states
fn generated(case: &str, main: &str, cfg: &str) -> (String, Vec<Vec<u64>>, u64) {
    let (m, r) =
        compile_model(case, &[("Main", main)], cfg).unwrap_or_else(|e| panic!("{case}: {e:?}"));
    let src = emit::file(&m, &r);
    (src, m.init.clone(), m.init_generated as u64)
}

/// The search TLC's breadth-first search makes, run on the generated model in the LIR
/// interpreter, stopping at the first state whose invariants fail
fn bfs(src: &str, init: &[Vec<u64>], init_generated: u64) -> Bfs {
    let lir = warpspec_lir::lower(src).expect("the model lowers to LIR");
    let it = Interp::new(&lir).expect("an interpreter");
    let fp = |s: &[u64]| {
        it.call("fingerprint", &mut [to_val(s)], None)
            .expect("fingerprint")
            .bits()
            .expect("u64") as u64
    };
    let inv = |s: &[u64]| {
        it.call("invariants_hold", &mut [to_val(s)], None)
            .expect("invariants")
            .bits()
            .expect("u32") as u32
    };
    let mut seen = BTreeSet::new();
    let mut frontier = Vec::new();
    let mut generated = init_generated;
    for s in init {
        if seen.insert(fp(s)) {
            let code = inv(s);
            if code != 0 {
                return Bfs {
                    distinct: seen.len() as u64,
                    generated,
                    depth: 1,
                    invariant: code,
                };
            }
            frontier.push(s.clone());
        }
    }
    let mut depth = 1;
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for s in &frontier {
            let mut col = Collector::default();
            it.call("successors", &mut [to_val(s)], Some(&mut col))
                .expect("successors");
            assert_eq!(col.overflows, 0, "an overflow");
            generated += col.generated;
            for t in col.emitted {
                if seen.insert(fp(&t)) {
                    let code = inv(&t);
                    if code != 0 {
                        return Bfs {
                            distinct: seen.len() as u64,
                            generated,
                            depth: depth + 1,
                            invariant: code,
                        };
                    }
                    next.push(t);
                }
            }
        }
        if !next.is_empty() {
            depth += 1;
        }
        frontier = next;
    }
    Bfs {
        distinct: seen.len() as u64,
        generated,
        depth,
        invariant: 0,
    }
}

/// How many runtime loops the source walks bitsets in, and how many sparse sets
fn loops(src: &str) -> (usize, usize) {
    (
        src.matches("loop { while qb").count(),
        src.matches("{ break; } let qkey").count(),
    )
}

/// Every model's loops lower for Metal and CUDA
fn lowers_for_gpus(src: &str, case: &str) {
    for d in [crate::Dialect::Msl, crate::Dialect::Cuda] {
        warpspec_lir::lower_model(src, case, d)
            .unwrap_or_else(|e| panic!("{case} {d:?}: {}", e.reason));
    }
}

/// Every body reads `k`, so no member's body folds to a constant test of the set's bits
const SET300: &str = r"
EXTENDS Naturals, FiniteSets
VARIABLES s, k
TypeOK == s \subseteq 1..300 /\ k \in 0..1
Init == s = {1} /\ k = 0
Next == /\ k' = 1 - k
        /\ \E i \in {7, 150, 299, 300} : i \notin s /\ s' = s \cup {i}
AllSmall == \A x \in s : x + k <= 301
SomeOdd == \E x \in s : (x + k) % 2 = (1 + k) % 2
Evens == {x \in s : (x + k) % 2 = k}
EvenOk == Cardinality(Evens) <= 2
NoBig == \A x \in s : x + k < 300
";

/// TLC 2.19: 16 distinct states, 33 generated, depth 5
#[test]
fn bitset_quantifiers_past_the_unroll_limit_loop_to_tlcs_counts() {
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT TypeOK SomeOdd EvenOk AllSmall\nCHECK_DEADLOCK FALSE\n";
    let (src, init, g0) = generated("rtloop-bitset", SET300, cfg);
    let (bits, _) = loops(&src);
    assert!(
        bits >= 3,
        "the quantifiers and the filter loop: {bits} loops"
    );
    assert_eq!(
        bfs(&src, &init, g0),
        Bfs {
            distinct: 16,
            generated: 33,
            depth: 5,
            invariant: 0
        }
    );
    lowers_for_gpus(&src, "rtloop-bitset");
}

/// TLC 2.19 stops on NoBig, the fourth invariant, at depth 2 after 5 distinct states
#[test]
fn a_bitset_forall_loop_fails_where_tlc_does() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK SomeOdd EvenOk NoBig\nCHECK_DEADLOCK FALSE\n";
    let (src, init, g0) = generated("rtloop-bitset-fail", SET300, cfg);
    assert!(loops(&src).0 >= 3);
    let r = bfs(&src, &init, g0);
    assert_eq!((r.invariant, r.depth), (4, 2), "{r:?}");
}

const SPARSE40: &str = r"
EXTENDS Naturals, FiniteSets
VARIABLE s
TypeOK == s \subseteq 0..100000 /\ Cardinality(s) <= 40
Init == s = {5}
Next == \E i \in {7, 150, 299, 99999} : i \notin s /\ s' = s \cup {i}
SomeOdd == \E x \in s : x % 2 = 1
AllSmall == \A x \in s : x <= 99999
NoHuge == \A x \in s : x < 99999
";

/// TLC 2.19: 16 distinct states, 33 generated, depth 5
#[test]
fn sparse_quantifiers_past_the_unroll_limit_loop_to_tlcs_counts() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK SomeOdd AllSmall\nCHECK_DEADLOCK FALSE\n";
    let (src, init, g0) = generated("rtloop-sparse", SPARSE40, cfg);
    let (_, sparse) = loops(&src);
    assert!(
        sparse >= 2,
        "the quantifiers loop over the slots: {sparse} loops"
    );
    assert_eq!(
        bfs(&src, &init, g0),
        Bfs {
            distinct: 16,
            generated: 33,
            depth: 5,
            invariant: 0
        }
    );
    lowers_for_gpus(&src, "rtloop-sparse");
}

/// TLC 2.19 stops on NoHuge, the fourth invariant, at depth 2 after 5 distinct states
#[test]
fn a_sparse_forall_loop_fails_where_tlc_does() {
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT TypeOK SomeOdd AllSmall NoHuge\nCHECK_DEADLOCK FALSE\n";
    let (src, init, g0) = generated("rtloop-sparse-fail", SPARSE40, cfg);
    assert!(loops(&src).1 >= 3);
    let r = bfs(&src, &init, g0);
    assert_eq!((r.invariant, r.depth), (4, 2), "{r:?}");
}

/// A body that folds to a constant on each member stays unrolled, where it compiles to a test
/// of the set's bits rather than a walk of its members
///
/// TLC 2.19 stops on Small, the third invariant, at depth 2
#[test]
fn a_body_constant_per_member_stays_a_mask_test() {
    let main = "EXTENDS Naturals\nVARIABLE s\nInit == s = {1}\nNext == \\E i \\in {7, 300} : i \\notin s /\\ s' = s \\cup {i}\nOdd == \\E x \\in s : x % 2 = 1\nSmall == \\A x \\in s : x < 300\nInRange == s \\subseteq 1..300\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT InRange Odd Small\nCHECK_DEADLOCK FALSE\n";
    let (src, init, g0) = generated("rtloop-folds", main, cfg);
    assert_eq!(loops(&src), (0, 0));
    let r = bfs(&src, &init, g0);
    assert_eq!((r.invariant, r.depth), (3, 2), "{r:?}");
}

/// Checks inside a runtime loop keep TLC's evaluation order: two checks of the same Assert
/// across an intervening domain error never merge into the earlier slot and beat the error.
///
/// TLC 2.19 raises the function-domain error at key 2 (`FAULT_EVAL`, exit 75), not Assert (76)
#[test]
fn a_runtime_loop_preserves_check_order_across_intervening_errors() {
    let main = r#"
EXTENDS Naturals, TLC
VARIABLES s, k
TypeOK == s \subseteq 1..300 /\ k \in 0..1
Init == s = {2} /\ k = 0
Next == UNCHANGED <<s, k>> /\
  \A x \in s :
    (x = 1 => Assert(k = 1, "first")) /\
    ([i \in {1} |-> TRUE][x]) /\
    Assert(k = 1, "last")
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let (src, init, _) = generated("rtloop-check-order", main, cfg);
    assert!(loops(&src).0 >= 1, "expected a runtime bitset loop");
    lowers_for_gpus(&src, "rtloop-check-order");
    let lir = warpspec_lir::lower(&src).expect("the model lowers to LIR");
    let it = Interp::new(&lir).expect("an interpreter");
    let mut col = Collector::default();
    it.call("successors", &mut [to_val(&init[0])], Some(&mut col))
        .expect("successors");
    assert_eq!(
        col.overflows, 1,
        "expected the domain error to stop the step"
    );
    let fault = it
        .call(
            "fault",
            &mut [
                to_val(&init[0]),
                to_val(&init[0]),
                Value::Int(warpspec_lir::ir::Int::U32, 0),
            ],
            None,
        )
        .expect("fault")
        .bits()
        .expect("u32") as u32;
    assert_eq!(
        fault & warpspec_abi::FAULT_KIND_MASK,
        warpspec_abi::FAULT_EVAL,
        "expected FAULT_EVAL, got fault code {fault:#x}"
    );
}

/// A helper previously memoized under `no_merge = false` must restage inside a runtime loop
/// with `no_merge = true` so its reordered check logs cannot beat an earlier domain error.
///
/// TLC 2.19 raises the function-domain error (`FAULT_EVAL`, exit 75), not Assert (76)
#[test]
fn a_runtime_loop_restages_memoized_helpers_with_ordered_checks() {
    let main = r#"
EXTENDS Naturals, TLC
VARIABLES s, k, j
TypeOK == s \subseteq 1..300 /\ k \in 0..1 /\ j \in 1..2
Init == s = {2} /\ k = 0 /\ j = 2
P == (j = 1 => Assert(k = 1, "first")) /\
     ([i \in {1} |-> TRUE][j]) /\
     Assert(k = 1, "last")
Next == UNCHANGED <<s, k, j>> /\
        (k = 1 => P) /\
        \A x \in s : x + k < 500 /\ P
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let (src, init, _) = generated("rtloop-memo-order", main, cfg);
    assert!(loops(&src).0 >= 1, "expected a runtime bitset loop");
    lowers_for_gpus(&src, "rtloop-memo-order");
    let lir = warpspec_lir::lower(&src).expect("the model lowers to LIR");
    let it = Interp::new(&lir).expect("an interpreter");
    let mut col = Collector::default();
    it.call("successors", &mut [to_val(&init[0])], Some(&mut col))
        .expect("successors");
    assert_eq!(
        col.overflows, 1,
        "expected the domain error to stop the step"
    );
    let fault = it
        .call(
            "fault",
            &mut [
                to_val(&init[0]),
                to_val(&init[0]),
                Value::Int(warpspec_lir::ir::Int::U32, 0),
            ],
            None,
        )
        .expect("fault")
        .bits()
        .expect("u32") as u32;
    assert_eq!(
        fault & warpspec_abi::FAULT_KIND_MASK,
        warpspec_abi::FAULT_EVAL,
        "expected FAULT_EVAL, got fault code {fault:#x}"
    );
}

/// When a runtime loop attempt is rejected and falls back to member-by-member unrolling, the
/// global function-normalization state from the discarded attempt is restored so later uses of
/// a lazy constant function are not falsely refused.
///
/// TLC 2.19: 1 distinct state, 2 generated, depth 1
#[test]
fn a_rejected_runtime_loop_restores_function_normalization_state() {
    let main = r#"
EXTENDS Naturals, TLC
VARIABLES s, k
TypeOK == s \subseteq 1..300 /\ k \in 0..1
Init == s = {2} /\ k = 0
Next == UNCHANGED <<s, k>>
F == [i \in SUBSET {1}, j \in {1} |-> 0]
Inv ==
  (\A x \in s :
    IF x + x # 2 * x THEN F = F ELSE x + k < 500)
  /\ F[<<{}, 1, 2>>] = 0
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    let (src, init, g0) = generated("rtloop-fn-norm-restore", main, cfg);
    assert_eq!(
        bfs(&src, &init, g0),
        Bfs {
            distinct: 1,
            generated: 2,
            depth: 1,
            invariant: 0,
        }
    );
}
