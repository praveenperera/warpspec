//! Packed projections must preserve TLC's order of reads, updates and action checks

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Compiled, End, rustc_agrees, words};
use warpspec_abi::FaultCause;
use warpspec_cranelift::{CompiledModel, FirstFailure, LiveModel, StateBuf, TracedModel};
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::{Liveness, Module};

const MAP: &str = "CONSTANTS a = a\n b = b\n c = c\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn writes_keep_the_other_cells_and_read_the_latest_row() {
    let nested = |name, second, other, expected| {
        let body = format!(
            r"EXTENDS Naturals
CONSTANTS a, b, c, d
VARIABLES f, ids
Init == /\ f = [i \in {{a,c}} |-> [j \in {{b,d}} |-> 0]]
        /\ ids = {{a,c}}
Next == \E i \in ids :
    /\ f' = [f EXCEPT ![i][b] = 1, {second}]
    /\ ids' = ids \ {{i}}
Inv == \A i \in {{a,c}} : f[i][d] = {other} /\ f[i][b] = (IF i \in ids THEN 0 ELSE {expected})"
        );
        let cfg = "CONSTANTS a = a\n b = b\n c = c\n d = d\nCHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        Case::new(name, &body, cfg).compiles(End::Pass, (4, 5, 3))
    };
    let rows = nested("Rows", "![i][d] = 1", "f[i][b]", 1);
    let cell = nested("Cell", "![i][b] = @ + 1", "0", 2);
    let missing = Case::new(
        "Missing",
        r"EXTENDS Naturals
CONSTANTS a, b, c
VARIABLES f, i
Init == /\ f = [k \in {a,c} |-> {a}]
        /\ i = b
Next == /\ f' = [f EXCEPT ![i] = IF i = b THEN f[i] ELSE {a}]
        /\ i' = IF i = b THEN c ELSE b
Inv == f[a] = {a} /\ f[c] = {a}",
        MAP,
    )
    .compiles(End::Pass, (2, 3, 2));
    rustc_agrees(&[
        rows.runs_on_gpus(),
        cell.runs_on_gpus(),
        missing.runs_on_gpus(),
    ]);
}

fn first_fault(model: &Compiled, cause: FaultCause) {
    for m in model.modules() {
        let traced = TracedModel::compile(m).unwrap();
        let Some(FirstFailure::Overflow { fault, .. }) = traced.first_failure(&m.meta.init, None)
        else {
            panic!("expected a successor fault")
        };
        assert_eq!(fault.cause(), cause);
    }
}

#[test]
fn bad_read_or_key_precedes_the_rhs_and_present_keys_evaluate_it() {
    for (name, initial, next, action) in [
        ("BadRead", "b", "c", r"a \in f[i] /\ UNCHANGED <<f,i>>"),
        (
            "BadKey",
            "c",
            "b",
            r"f' = [f EXCEPT ![IF a \in f[b] THEN i ELSE a] = IF 1 \div 0 = 1 THEN {a} ELSE {c}] /\ UNCHANGED i",
        ),
        (
            "BadRhs",
            "c",
            "b",
            r"f' = [f EXCEPT ![i] = f[b]] /\ UNCHANGED i",
        ),
    ] {
        let spec = format!(
            r"EXTENDS Naturals
CONSTANTS a, b, c
VARIABLES f, i
Init == /\ f = [k \in {{a,c}} |-> {{a}}]
        /\ i = {initial}
Next == \/ /\ i' = {next} /\ UNCHANGED f
        \/ {action}
Inv == f[a] = {{a}} /\ f[c] = {{a}}"
        );
        let model = Case::new(name, &spec, MAP).compiles(End::NextError, (2, 2, 2));
        first_fault(&model, FaultCause::EvalError);
    }
}

#[test]
fn only_a_leading_tag_test_can_skip_a_message() {
    let case = |name, prefix| {
        Case::new(
            name,
            &format!(
                r#"EXTENDS Naturals, FiniteSets
VARIABLES msgs, x
Init == /\ msgs = {{[tag |-> "drop", n |-> 0], [tag |-> "take", n |-> 1], [tag |-> "take", n |-> 2]}}
        /\ x = 0
Next == \E m \in msgs :
    {prefix}/\ m.tag = "take"
    /\ x' = 2 \div m.n
    /\ msgs' = msgs \ {{m}}
Inv == /\ (\E m \in msgs : m.tag = "take" /\ 2 \div m.n > 0) = (Cardinality(msgs) > 1)
       /\ \E m \in msgs : m.tag = "take" \/ m.n = 0"#
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
        )
    };
    let pass = case("Tag", "").compiles(End::Pass, (5, 5, 3));
    let fault = case("BadTag", r"/\ 2 \div m.n > 0 ").compiles(End::NextError, (1, 1, 1));
    first_fault(&fault, FaultCause::ModuleError);
    let wide = Case::new(
        "WideTag",
        r#"EXTENDS Naturals
VARIABLE msgs
Init == msgs = {[tag |-> "drop", n |-> j] : j \in 0..64} \cup {[tag |-> "take", n |-> 1]}
Next == \E m \in msgs :
    /\ m.tag = "take"
    /\ 1 \div m.n = 1
    /\ msgs' = {}"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (2, 2, 2));
    rustc_agrees(&[pass.runs_on_gpus(), wide.runs_on_gpus(), &fault]);
}

const SEQUENCE: &str = r"EXTENDS Naturals
VARIABLE q
Init == q = <<0, 0, 0, 0>>
A == /\ q[1] < 1
     /\ q' = [q EXCEPT ![1] = @ + 1]";
const LIVE: &str = "SPECIFICATION Spec\nPROPERTY Goal\n";

fn live_module(m: &Module) -> Module {
    let Liveness::Lowered(atoms) = &m.live else {
        panic!("missing atoms")
    };
    let mut module = m.clone();
    module.funcs.extend(atoms.funcs.iter().cloned());
    module.live = Liveness::Off;
    module
}

#[test]
fn fairness_recognizes_the_update_but_not_stuttering() {
    let fair = Case::new(
        "Fair",
        &format!(
            r"{SEQUENCE}
Next == A \/ UNCHANGED q
Spec == Init /\ [][Next]_q /\ WF_q(A)
Goal == <>(q[1] = 1)"
        ),
        LIVE,
    )
    .compiles(End::Pass, (2, 4, 2));
    for m in fair.modules() {
        let s = &m.meta.init;
        let model = CompiledModel::compile(m).unwrap();
        let mut out = StateBuf::new(model.words());
        assert_eq!(model.successors(s, &mut out), 2);
        let live = LiveModel::compile(m).unwrap().unwrap();
        let module = live_module(m);
        let lir = Interp::new(&module).unwrap();
        assert_eq!(out.states().len(), 2);
        for (t, want) in out.states().zip([1, 0]) {
            let mut bits = [0];
            assert_eq!(live.live_step(s, t, true, &mut bits), 0);
            assert_eq!(bits, [want]);
            let mut args = [words(s), words(t), Value::Bool(true), words(&[0])];
            assert_eq!(
                lir.call("live_step", &mut args, None).unwrap().bits(),
                Some(0)
            );
            assert_eq!(args[3], words(&[want]));
        }
    }
}

#[test]
fn the_enabled_check_faults_before_a_fairness_edge_is_tested() {
    let fair = Case::new(
        "FairFault",
        &format!(
            r"{SEQUENCE}
Next == A \/ UNCHANGED q
B == A /\ 1 \div q[1] > 0
Spec == Init /\ [][Next]_q /\ WF_q(B)
Goal == <>(q[1] = 1)"
        ),
        LIVE,
    )
    .compiles(End::LivenessError, (2, 3, 2));
    for m in fair.modules() {
        let live = LiveModel::compile(m).unwrap().unwrap();
        let s = &m.meta.init;
        let jit = CompiledModel::compile(m).unwrap();
        let mut out = StateBuf::new(jit.words());
        assert_eq!(jit.successors(s, &mut out), 2);
        let t = out.states().next().unwrap();
        let Liveness::Lowered(atoms) = &m.live else {
            panic!("missing atoms")
        };
        assert_eq!(atoms.step_atoms, 1);
        let k = u32::try_from(atoms.state_atoms).unwrap();
        assert_eq!(
            FaultCause::from_code(live.atom_fault(s, t, k)),
            Some(FaultCause::ModuleError)
        );
        // the ENABLED guard runs even on a stutter from the initial state
        assert_eq!(
            FaultCause::from_code(live.atom_fault(s, s, k)),
            Some(FaultCause::ModuleError)
        );
        assert_eq!(live.atom_fault(t, t, k), 0);
    }
}

#[test]
fn a_different_cell_or_tuple_member_short_circuits_the_fault() {
    let case = Case::new(
        "EdgeFault",
        r"EXTENDS Naturals
VARIABLES q, x, y, z
vars == <<q,x,y,z>>
Init == /\ q = <<0,0,0,0>> /\ x = 0 /\ y = 0 /\ z = 0
A == /\ q[1] < 1
     /\ q' = [q EXCEPT ![1] = @ + 1]
     /\ UNCHANGED <<x,y,z>>
Next == \/ /\ q' = <<1,1,0,0>> /\ UNCHANGED <<x,y,z>>
        \/ /\ q' = <<1,0,0,0>> /\ UNCHANGED <<x,y>> /\ z' = 1
        \/ A
        \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
Goal == [][A => (1 \div q[1] = 1)]_vars",
        LIVE,
    );
    let model = case.compile_only().unwrap();
    for m in model.modules() {
        let s = &m.meta.init;
        let jit = CompiledModel::compile(m).unwrap();
        let mut out = StateBuf::new(jit.words());
        assert_eq!(jit.successors(s, &mut out), 4);
        let live = LiveModel::compile(m).unwrap().unwrap();
        let module = live_module(m);
        let lir = Interp::new(&module).unwrap();
        assert_eq!(out.states().len(), 4);
        for (i, t) in out.states().enumerate() {
            let fault = live.step_fault(s, t);
            if i == 2 {
                assert_eq!(FaultCause::from_code(fault), Some(FaultCause::ModuleError));
            } else {
                assert_eq!(fault, 0);
            }
            let mut args = [words(s), words(t)];
            assert_eq!(
                lir.call("live_step_fault", &mut args, None).unwrap().bits(),
                Some(u128::from(fault))
            );
        }
    }
}
