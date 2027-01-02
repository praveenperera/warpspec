//! A step that reads and replaces entries such as `net[p][q]` holds no row of `net` in a
//! register. The counts are TLC 2026.11.28's

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Counts, End, rustc_agrees};
use warpspec_lir::ir::Ty;

/// The queues of a row, a number nothing else in the model has
const QUEUES: u64 = 5;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Whether `ty` holds a row of queues
fn has_row(ty: &Ty) -> bool {
    match ty {
        Ty::Array(elem, n) => *n == QUEUES || has_row(elem),
        Ty::Tuple(xs) => xs.len() as u64 == QUEUES || xs.iter().any(has_row),
        Ty::Bool | Ty::Int(_) | Ty::Unit => false,
    }
}

/// Whether a function of the model whose `Take` makes `taken` of `net` puts a row in a
/// register, rather than takes one it compares
fn holds_rows(name: &str, taken: &str, counts: Counts) -> bool {
    let spec = format!(
        r"EXTENDS Integers, Sequences
VARIABLES net, turn
P == 1..2
Q == 1..{QUEUES}
Init == net = [p \in P |-> [q \in Q |-> <<>>]] /\ turn = 0
Send(p, q) == net[p][q] = <<>> /\ net' = [net EXCEPT ![p][q] = Append(@, turn % 2)]
Take(p, q) == net[p][q] # <<>> /\ Len(net[p][q]) < 2 /\ net' = {taken}
Next == turn < 3 /\ turn' = turn + 1 /\ \E p \in P, q \in Q : Send(p, q) \/ Take(p, q)
Inv == \A p \in P, q \in Q : Len(net[p][q]) <= 2"
    );
    let model = Case::new(name, &spec, CFG).compiles(End::Pass, counts);
    rustc_agrees(&[&model]);
    let module = model.package.lir().expect("verdict LIR");
    (module.funcs.iter())
        .filter(|f| {
            !f.params
                .iter()
                .any(|p| has_row(&f.locals[p.local.0 as usize].ty))
        })
        .flat_map(|f| &f.locals)
        .any(|local| has_row(&local.ty))
}

#[test]
fn a_nested_entry_is_replaced_without_its_row() {
    assert!(!holds_rows(
        "OneEntry",
        "[net EXCEPT ![p][q] = Append(@, 1)]",
        (741, 1101, 4),
    ));
    assert!(!holds_rows(
        "TwoEntries",
        "[net EXCEPT ![p][q] = <<>>, ![3 - p][q] = Tail(net[p][q])]",
        (483, 1021, 4),
    ));
}

#[test]
fn a_row_built_whole_is_held_in_a_register() {
    assert!(holds_rows(
        "WholeRow",
        r"[net EXCEPT ![p] = [i \in Q |-> IF i = q THEN <<0, 1>> ELSE net[p][i]]]",
        (651, 1101, 4),
    ));
}
