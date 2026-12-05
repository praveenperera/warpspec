//! `-view` guessed how TLC prints a VIEW's value from its syntax and, where it could not
//! print it, printed the raw state instead: it named a VIEW's constants in their declared
//! order where TLC's choice follows SANY's internal ids, read a variable holding a sequence
//! as a tuple TLC may hold as a function, and sorted a record a helper builds. A record now
//! prints in the order the operator that builds it gives, and a value whose printing warpspec
//! cannot match stops the check with no counterexample rather than print another one

use crate::support::{BACKENDS, between, tlc, write_module};

/// The exit code and output of `-view` on `name`, whose cfg is `cfg`, after writing `body`
fn view(
    dir: &std::path::Path,
    b: &str,
    name: &str,
    body: &str,
    cfg: &str,
) -> (Option<i32>, String) {
    write_module(dir, name, body);
    std::fs::write(
        dir.join(format!("{name}.cfg")),
        format!("INIT Init\nNEXT Next\nINVARIANT I\nVIEW V\n{cfg}"),
    )
    .unwrap();
    tlc(dir, b, &["-view", name])
}

/// TLC (2026.12.04), exit 12: `ViewExternalRec` prints `[b |-> 0, a |-> 0]` then
/// `[b |-> 1, a |-> 0]`; `ViewTupleVar` prints `/\ x = 0` then `/\ x = 1`, as `<<0>>` is a
/// tuple there; `ViewOrder` names `D` on its first line, not the first constant declared
#[test]
fn a_view_prints_as_tlc_or_stops() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_module(d, "Ops", "Rec(x) == [b |-> x, a |-> 0]");
    for b in BACKENDS {
        let rec = view(
            d,
            b,
            "ViewExternalRec",
            "EXTENDS Naturals, Ops\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nI == x = 0\nV == Rec(x)",
            "",
        );
        let tuple = view(
            d,
            b,
            "ViewTupleVar",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = <<0>>\nNext == x' = <<1>>\nI == x = <<0>>\nV == x",
            "",
        );
        let order = view(
            d,
            b,
            "ViewOrder",
            "EXTENDS Naturals\nVARIABLE a, b\nCONSTANT C, D, E, F\nInit == a = 0 /\\ b = 0\n\
             Next == a' = 1 /\\ b' = 1\nI == a = 0\nV == <<a, b, C, D, E, F>>",
            "CONSTANTS C = 2 D = 3 E = 4 F = 5\n",
        );
        if b == "jit" {
            // the JIT lowers no VIEW, so it stops before the search
            for (name, (code, text)) in [("rec", rec), ("tuple", tuple), ("order", order)] {
                assert_eq!(code, Some(1), "{b} {name}: {text}");
                assert!(
                    text.contains("cannot lower this model: the cfg's VIEW V"),
                    "{b} {name}: {text}"
                );
            }
            continue;
        }
        let (code, text) = rec;
        assert_eq!(code, Some(12), "{b} rec: {text}");
        assert_eq!(
            between(&text, "State 1: <Initial predicate>", "states generated"),
            "State 1: <Initial predicate>\n[b |-> 0, a |-> 0]\nState 2: <Next>\n[b |-> 1, a |-> 0]",
            "{b} rec: {text}"
        );
        let (code, text) = tuple;
        assert_eq!(code, Some(1), "{b} tuple: {text}");
        assert!(
            text.contains("-view: VIEW V evaluates to a sequence of 1 elements")
                && text.contains("the counterexample is not printed")
                && !text.contains("<Initial predicate>"),
            "{b} tuple: {text}"
        );
        let (code, text) = order;
        assert_eq!(code, Some(1), "{b} order: {text}");
        assert!(
            text.contains("-view: VIEW V reads the constants C, D, E, F")
                && !text.contains("<Initial predicate>"),
            "{b} order: {text}"
        );
    }
}
