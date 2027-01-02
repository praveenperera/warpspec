//! A successor starts as a copy of its state, so what the walks write for an action depends on
//! the variables it changes, not on how many it leaves alone

#[path = "support/parity.rs"]
mod parity;

use std::fmt::Write;

use parity::{Case, End, on_checker_stack};
use warpspec_cranelift::{CompiledModel, bfs};
use warpspec_lir::opt::node_counts;

/// Five actions that each change one counter, beside `idle` variables none of them changes
fn beside(idle: usize) -> Case {
    let names: Vec<String> = (0..idle).map(|i| format!("idle{i}")).collect();
    let mut body = format!("EXTENDS Naturals\nVARIABLES c, {}\n", names.join(", "));
    writeln!(body, "rest == <<{}>>", names.join(", ")).unwrap();
    body.push_str("Init == /\\ c = [k \\in 1..5 |-> 0]\n        /\\ \\E v \\in {0, 1} :\n");
    for name in &names {
        // more than one value, so each variable has bits of the state
        writeln!(body, "             /\\ {name} = v * 1000000").unwrap();
    }
    for k in 1..=5 {
        writeln!(
            body,
            "Step{k} == c[{k}] < 1 /\\ c' = [c EXCEPT ![{k}] = @ + 1] /\\ UNCHANGED rest"
        )
        .unwrap();
    }
    body.push_str("Next == Step1 \\/ Step2 \\/ Step3 \\/ Step4 \\/ Step5\n");
    Case::new(
        "Beside",
        &body,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
}

/// The nodes of a model whose five counters are searched whole
fn nodes(case: &Case) -> usize {
    let pkg = case.compile_under(&warpspec_gen::pipeline::control::Unbounded);
    let pkg = pkg.unwrap();
    let lir = pkg.lir().unwrap();
    let found = bfs::search(&CompiledModel::compile(lir).unwrap());
    assert_eq!(
        found,
        bfs::Counts {
            generated: 162,
            distinct: 64,
            depth: 6,
            stop: None
        }
    );
    let (exprs, stmts) = node_counts(lir.module());
    exprs + stmts
}

#[test]
fn an_unchanged_variable_adds_no_code_to_an_action() {
    on_checker_stack(|| {
        let (few, many) = (nodes(&beside(4)), nodes(&beside(36)));
        // what the fingerprints read of each state grows with its words
        assert!(many < few + 32 * 40, "{few} and {many} nodes");
    });
}

/// Values that move between variables, entries replaced at known and unknown keys, and sets
/// and sequences that shrink, so a successor must drop what its copy held
#[test]
fn a_successor_keeps_nothing_it_replaced() {
    on_checker_stack(|| {
        Case::new(
            "Moves",
            r#"EXTENDS Naturals, Sequences
VARIABLES x, y, f, s, q, still
Init == x = 0 /\ y = 1 /\ f = [k \in {"a", "b", "c"} |-> 0] /\ s = {1, 2, 3} /\ q = <<1, 2>> /\ still = 7
Swap == x' = y /\ y' = x /\ UNCHANGED <<f, s, q, still>>
Entry == \E k \in {"a", "b", "c"} : f[k] = 0 /\ f' = [f EXCEPT ![k] = x] /\ UNCHANGED <<x, y, s, q, still>>
Two == f["a"] = 1 /\ f' = [f EXCEPT !["a"] = 0, !["c"] = 1] /\ UNCHANGED <<x, y, s, q, still>>
Drop == \E i \in s : s' = s \ {i} /\ UNCHANGED <<x, y, f, q, still>>
Pop == q # <<>> /\ q' = Tail(q) /\ UNCHANGED <<x, y, f, s, still>>
Reset == q = <<>> /\ q' = <<2>> /\ s' = {} /\ f' = [k \in {"a", "b", "c"} |-> 0] /\ UNCHANGED <<x, y, still>>
Next == Swap \/ Entry \/ Two \/ Drop \/ Pop \/ Reset
Inv == still = 7 /\ x + y = 1 /\ Len(q) <= 2"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .compiles(End::Pass, (384, 2113, 10));
    });
}
