//! Compare packed values directly, and release arena scratch on failed coercions.

#[path = "support/parity.rs"]
mod parity;

use std::collections::BTreeSet;

use parity::{Case, End, on_checker_stack, words};
use warpspec_abi::{InvFailureKind, decode_inv_code};
use warpspec_cranelift::Arena;
use warpspec_gen::pipeline::VarRepr;
use warpspec_intern::gm::FAILED;
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{ArenaFn, Int, Module};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

const PACKED: &str = r#"EXTENDS Naturals, Sequences, TLC
CONSTANT Keys
Sym == Permutations(Keys)
VARIABLES n, k, flag, row, q, set
Init == /\ n = 0 /\ k \in Keys /\ flag = FALSE
        /\ row = [key |-> k, tag |-> "zero"] /\ q = <<FALSE>> /\ set = {FALSE}
Next == /\ n < 2 /\ n' = n + 1 /\ k' = k /\ flag' = ~flag
        /\ row' = [key |-> k, tag |-> IF flag THEN "zero" ELSE "one"]
        /\ q' = IF flag THEN <<FALSE>> ELSE <<FALSE, TRUE>>
        /\ set' = IF flag THEN {FALSE} ELSE {TRUE}
Inv == /\ flag = (n = 1)
       /\ <<k, flag, n>> = <<row.key, n = 1, Len(q) - 1 + (IF n = 2 THEN 2 ELSE 0)>>
       /\ row = [key |-> k, tag |-> IF flag THEN "one" ELSE "zero"]
       /\ q = (IF flag THEN <<FALSE, TRUE>> ELSE <<FALSE>>)
       /\ set = (IF flag THEN {TRUE} ELSE {FALSE})"#;

const VARYING: &str = r#"EXTENDS Naturals, Sequences
VARIABLES n, x
Init == n = 0 /\ x = <<0>>
Next == /\ n < 3
        /\ n' = n + 1
        /\ x' = IF n = 0 THEN [label |-> "start"] ELSE Append(<<n>>, n + 1)
Inv == IF n = 0 THEN x = <<0>>
       ELSE IF n = 1 THEN x = [label |-> "start"]
       ELSE x = <<n - 1, n>>"#;

const SMALL_SET: &str = r#"EXTENDS Naturals
VARIABLES n, flag, x
Init == n = 0 /\ flag = FALSE /\ x = {FALSE}
Next == /\ n < 2 /\ n' = n + 1 /\ flag' = ~flag
        /\ x' = IF n = 0 THEN [val |-> flag] ELSE {~flag}
Inv == IF n = 1 THEN x = [val |-> FALSE] ELSE x = {flag}"#;

const INCOMPARABLE_SET: &str = r#"EXTENDS Naturals
VARIABLES n, x
Init == n = 0 /\ x = {0}
Next == /\ n < 2 /\ n' = n + 1
        /\ x' = IF n = 0 THEN {n + 1} ELSE [rank |-> n]
Inv == n # 1 \/ x = {"bad"}"#;

const MIXED: &str = r#"EXTENDS Naturals
CONSTANT Nil
VARIABLES n, box
Init == n = 0 /\ box = [slot |-> [i \in 0..1 |-> Nil], seen |-> {}]
Next == /\ n < 2 /\ n' = n + 1
        /\ box' = [slot |-> [box.slot EXCEPT ![n] = n], seen |-> box.seen \cup {n}]
Inv == /\ (n = 0) = (box = [box EXCEPT !.slot[0] = Nil, !.seen = {}])
       /\ box = [box EXCEPT !.slot[1] = IF n = 2 THEN 1 ELSE Nil]
Moves == [][box' # box]_<<n, box>>"#;

const MIXED_CLASH: &str = r#"EXTENDS Naturals
VARIABLES n, box
Init == n = 0 /\ box = [slot |-> "start"]
Next == n < 2 /\ n' = n + 1 /\ box' = [slot |-> IF n = 0 THEN "start" ELSE n]
Inv == box = [box EXCEPT !.slot = IF n = 0 THEN "start" ELSE IF n = 1 THEN "start" ELSE "end"]"#;

struct ArenaWalk {
    arena: Option<std::sync::Arc<Arena>>,
    calls: Vec<ArenaFn>,
    active: BTreeSet<u64>,
    tokens: BTreeSet<u64>,
    fail_int: Option<u128>,
    emitted: Vec<Value>,
    overflows: usize,
}

impl ArenaWalk {
    fn new(m: &Module) -> Self {
        Self {
            arena: m.intern.as_ref().map(Arena::new),
            calls: vec![],
            active: BTreeSet::new(),
            tokens: BTreeSet::new(),
            fail_int: None,
            emitted: vec![],
            overflows: 0,
        }
    }
}

impl Sink for ArenaWalk {
    fn generated(&mut self) {}
    fn overflow(&mut self) {
        self.overflows += 1;
    }
    fn emit(&mut self, state: Value) {
        self.emitted.push(state);
    }
    fn pruned(&mut self, _: u32) {}

    fn arena(&mut self, op: ArenaFn, args: &[Value]) -> Result<Value, Error> {
        self.calls.push(op);
        if op == ArenaFn::Int && self.fail_int.is_some_and(|n| args[0].bits() == Some(n)) {
            return Ok(Value::Tuple(vec![
                Value::int(Int::U32, i128::from(FAILED)),
                Value::Bool(false),
            ]));
        }
        let result = self
            .arena
            .as_ref()
            .expect("arena descriptor")
            .eval(op, args)
            .map_err(Error::Malformed)?;
        match op {
            ArenaFn::VecNew => {
                let token = result.bits().expect("new buffer token") as u64;
                assert!(self.active.insert(token), "allocated an active buffer");
                self.tokens.insert(token);
            }
            ArenaFn::SeqOfVec | ArenaFn::SetOfVec | ArenaFn::RecOfVec | ArenaFn::FunOfVec => {
                let token = args[0].bits().expect("consumed buffer token") as u64;
                assert!(self.active.remove(&token), "consumed an inactive buffer");
            }
            _ => {}
        }
        Ok(result)
    }
}

fn initial(m: &Module) -> Value {
    words(&m.meta.init[..m.meta.words as usize])
}

fn step(interp: &Interp<'_>, state: Value, sink: &mut ArenaWalk) {
    interp
        .call("successors", &mut [state], Some(sink))
        .expect("successors");
}

#[test]
fn packed_comparisons_have_no_arena_calls() {
    on_checker_stack(|| {
        let case = Case::new(
            "PackedCompare",
            PACKED,
            &format!("CONSTANT Keys = {{m1, m2}}\n{CFG}"),
        );
        let model = case.compiles(End::Pass, (6, 6, 3));
        let schema = &model.package.plan().schema;
        assert!(!schema.uses_intern);
        assert!(matches!(schema.vars[1].repr, VarRepr::Enum { .. }));
        assert!(matches!(schema.vars[2].repr, VarRepr::Bool));
        assert!(matches!(schema.vars[3].repr, VarRepr::Record(_)));
        assert!(matches!(schema.vars[4].repr, VarRepr::Seq { .. }));
        assert!(matches!(schema.vars[5].repr, VarRepr::BitSet { .. }));
        for verified in model.modules() {
            let m = verified.module();
            assert!(m.intern.is_none());
            let interp = Interp::new(m).expect("LIR interpreter");
            let mut sink = ArenaWalk::new(m);
            let mut state = initial(m);
            for _ in 0..3 {
                assert_eq!(
                    interp
                        .call("invariants_hold", &mut [state.clone()], Some(&mut sink))
                        .expect("invariants")
                        .bits(),
                    Some(0),
                );
                step(&interp, state, &mut sink);
                state = sink.emitted.pop().unwrap_or_else(|| initial(m));
            }
            assert!(sink.calls.is_empty());
        }
    });
}

#[test]
fn small_sets_of_tagged_values_use_seeded_handles() {
    on_checker_stack(|| {
        let case = Case::new("SmallTaggedSet", SMALL_SET, CFG);
        let model = case.compiles(End::Pass, (3, 3, 3));
        for verified in model.modules() {
            let m = verified.module();
            let interp = Interp::new(m).expect("LIR interpreter");
            let mut sink = ArenaWalk::new(m);
            step(&interp, initial(m), &mut sink);
            let state = sink.emitted.pop().expect("record successor");
            sink.calls.clear();
            step(&interp, state, &mut sink);
            let state = sink.emitted.pop().expect("set successor");
            assert_eq!(
                interp
                    .call("invariants_hold", &mut [state], Some(&mut sink))
                    .expect("invariants")
                    .bits(),
                Some(0),
            );
            assert!(sink.calls.is_empty(), "arena calls: {:?}", sink.calls);
        }
    });
}

#[test]
fn varying_composite_conversion_releases_scratch_on_failure() {
    on_checker_stack(|| {
        let case = Case::new("VaryingCompare", VARYING, CFG);
        let model = case.compiles(End::Pass, (4, 4, 4));
        for verified in model.modules() {
            let m = verified.module();
            let interp = Interp::new(m).expect("LIR interpreter");
            let mut sink = ArenaWalk::new(m);
            step(&interp, initial(m), &mut sink);
            let state = sink.emitted.pop().expect("record successor");
            for _ in 0..4 {
                sink.calls.clear();
                sink.fail_int = Some(2);
                step(&interp, state.clone(), &mut sink);
                assert_eq!(
                    sink.calls.iter().filter(|&&op| op == ArenaFn::Int).count(),
                    2
                );
                assert!(sink.calls.contains(&ArenaFn::VecNew));
                assert!(sink.emitted.is_empty());
                assert!(sink.active.is_empty(), "buffer leaked at an integer fault");
            }
            assert_eq!(sink.overflows, 4);
            sink.fail_int = None;
            step(&interp, state, &mut sink);
            assert_eq!(sink.emitted.len(), 1);
            assert!(sink.active.is_empty());
            assert_eq!(
                sink.tokens.len(),
                1,
                "reuse the same buffer after each exit"
            );
        }
    });
}

#[test]
fn mixed_comparisons_keep_the_checked_fault() {
    on_checker_stack(|| {
        let case = Case::new("IncomparableSet", INCOMPARABLE_SET, CFG);
        let model = case.compiles(parity::invariant_error("Inv"), (2, 2, 2));
        for verified in model.modules() {
            let m = verified.module();
            let interp = Interp::new(m).expect("LIR interpreter");
            let mut sink = ArenaWalk::new(m);
            step(&interp, initial(m), &mut sink);
            let state = sink.emitted.pop().expect("incomparable set successor");
            sink.calls.clear();
            let code = interp
                .call("invariants_hold", &mut [state], Some(&mut sink))
                .expect("invariants")
                .bits()
                .expect("failure code");
            let fail = decode_inv_code(u32::try_from(code).expect("u32 failure code"))
                .expect("typed invariant failure");
            assert_eq!(fail.kind, InvFailureKind::EvalError);
            assert_eq!(m.meta.invariant_names[fail.index], "Inv");
            assert_eq!(sink.calls, [ArenaFn::Eq]);
        }
    });
}

#[test]
fn packed_comparisons_agree_after_symmetry() {
    on_checker_stack(|| {
        let case = Case::new(
            "SymmetricCompare",
            PACKED,
            &format!(
                "CONSTANT Keys = {{m1, m2}}
SYMMETRY Sym
{CFG}"
            ),
        );
        case.compiles(End::Pass, (3, 4, 3));
    });
}

/// Model values and integers share a slot, which TLC compares without an error, so no record
/// of them enters the arena to be compared
#[test]
fn records_of_comparable_mixed_values_compare_in_registers() {
    on_checker_stack(|| {
        let cfg = format!("CONSTANT Nil = Nil\n{CFG}PROPERTY Moves\n");
        let case = Case::new("MixedRecord", MIXED, &cfg);
        let model = case.compiles(End::Pass, (3, 3, 3));
        for verified in model.modules() {
            let m = verified.module();
            let interp = Interp::new(m).expect("LIR interpreter");
            let mut sink = ArenaWalk::new(m);
            let mut state = initial(m);
            for _ in 0..3 {
                sink.calls.clear();
                assert_eq!(
                    interp
                        .call("invariants_hold", &mut [state.clone()], Some(&mut sink))
                        .expect("invariants")
                        .bits(),
                    Some(0),
                );
                assert!(sink.calls.is_empty(), "arena calls: {:?}", sink.calls);
                step(&interp, state, &mut sink);
                state = sink.emitted.pop().unwrap_or_else(|| initial(m));
            }
        }
    });
}

/// A string and an integer in the same slot are an error to compare, so the record keeps
/// TLC's checked comparison
#[test]
fn records_of_clashing_values_keep_the_checked_fault() {
    on_checker_stack(|| {
        let case = Case::new("MixedClash", MIXED_CLASH, CFG);
        case.compiles(parity::invariant_error("Inv"), (3, 3, 3));
    });
}

/// A map of model values takes a value the compiler knows no form of, so the update converts the
/// map to one of handles and the state converts it back
#[test]
fn a_map_changes_form_entry_by_entry() {
    const NAMES: &str = "CONSTANTS NIL = NIL\n x = x\n y = y\n";
    const FIXED: &str = r"EXTENDS Naturals
CONSTANTS NIL, x, y
VARIABLES f, args
N == 1..2
Init == f = [n \in N, j \in N |-> NIL] /\ args = NIL
Ask == /\ args = NIL /\ UNCHANGED f
       /\ \/ \E n \in N, v \in {x, y} : args' = <<n, v>>
          \/ \E n \in N : args' = <<n>>
Put == /\ args # NIL /\ args' = NIL
       /\ f' = IF args \in N \X {x, y}
               THEN [f EXCEPT ![args[1], 1] = args[2]]
               ELSE [f EXCEPT ![args[1], 1] = NIL]
Next == Ask \/ Put
Inv == \A n \in N : f[n, 2] = NIL /\ f[n, 1] \in {x, y, NIL}";
    const GROWS: &str = r"EXTENDS Naturals, TLC
CONSTANTS NIL, x, y
VARIABLES f, args
Init == f = (<<1, 1>> :> NIL) /\ args = NIL
Ask == /\ args = NIL /\ UNCHANGED f
       /\ \/ \E v \in {x, y} : args' = <<1, v>>
          \/ args' = <<1>>
Put == /\ args # NIL /\ args' = NIL
       /\ f' = IF args \in {1} \X {x, y}
               THEN [f EXCEPT ![args[1], 1] = args[2]]
               ELSE f @@ (<<2, 2>> :> NIL)
Next == Ask \/ Put
Inv == /\ <<1, 1>> \in DOMAIN f /\ f[1, 1] \in {x, y, NIL}
       /\ <<2, 2>> \in DOMAIN f => f[2, 2] = NIL";

    on_checker_stack(|| {
        let cfg = format!("{NAMES}{CFG}");
        let fixed = Case::new("MapForm", FIXED, &cfg).compiles(End::Pass, (63, 109, 6));
        Case::new("GrowingMapForm", GROWS, &cfg).compiles(End::Pass, (24, 37, 6));
        for verified in fixed.modules() {
            let m = verified.module();
            let interp = Interp::new(m).expect("LIR interpreter");
            let mut sink = ArenaWalk::new(m);
            step(&interp, initial(m), &mut sink);
            let asked = std::mem::take(&mut sink.emitted);
            assert_eq!(asked.len(), 6);
            sink.calls.clear();
            for state in asked {
                step(&interp, state, &mut sink);
            }
            assert_eq!(sink.emitted.len(), 6);
            assert_eq!(sink.overflows, 0);
            assert!(
                !sink.calls.contains(&ArenaFn::FunOfVec),
                "arena calls: {:?}",
                sink.calls
            );
        }
    });
}
