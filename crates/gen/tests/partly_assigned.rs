//! A conjunct that assigns a variable on some paths of an action and tests it on the others. The
//! range a layout is chosen by holds the values of both

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, End, on_checker_stack};

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

fn spec(name: &str, next: &str) -> Case {
    Case::new(
        name,
        &format!(
            "EXTENDS Integers, FiniteSets\nVARIABLES c, x, y\nvars == <<c, x, y>>\n\
             Init == c = 0 /\\ x = 0 /\\ y = 0\n\
             Put(v) == y' = v\n\
             Next == c < 9 /\\ c' = c + 1 /\\ {next}"
        ),
        CFG,
    )
}

/// The branch taken leaves `y` to the last conjunct every other step
#[test]
fn a_variable_some_branches_assign_gets_a_value_from_what_follows() {
    on_checker_stack(|| {
        let some = "IF c % 2 = 0 THEN x' = 1 /\\ y' = 2 * c ELSE x' = 3";
        spec("AfterIf", &format!("({some}) /\\ y' = 30 + c")).compiles(End::Pass, (1, 1, 1));
        spec(
            "AfterIfTested",
            &format!("({some}) /\\ y' = 2 * c + 40 * (c % 2)"),
        )
        .compiles(End::Pass, (10, 10, 10));
        spec(
            "AfterCase",
            "(CASE c % 3 = 0 -> x' = 1 /\\ y' = 5 [] c % 3 = 1 -> x' = 2 [] OTHER -> x' = 3) \
             /\\ y' \\in {5, 40 + c}",
        )
        .compiles(End::Pass, (16, 24, 10));
        spec(
            "AfterOr",
            "((x' = 1 /\\ y' = 2) \\/ x' = 3) /\\ y' \\in {2, 50}",
        )
        .compiles(End::Pass, (28, 76, 10));
        spec("ByCall", &format!("({some}) /\\ Put(2 * c + 40 * (c % 2))"))
            .compiles(End::Pass, (10, 10, 10));
        spec(
            "ByUnchanged",
            "((x' = 1 /\\ y' = 70 + c) \\/ x' = 3) /\\ UNCHANGED y",
        )
        .compiles(End::Pass, (10, 10, 10));
        spec(
            "Twice",
            "((x' = 1 /\\ y' = 2) \\/ x' = 3) /\\ (c % 2 = 0 \\/ y' = 60) /\\ y' \\in {2, 60, 90}",
        )
        .compiles(End::Pass, (25, 42, 10));
        // every path assigns `y`, so what follows only tests it
        spec(
            "Whole",
            "((x' = 1 /\\ y' = 2) \\/ (x' = 3 /\\ y' = 4)) /\\ y' \\in {4, 1000}",
        )
        .compiles(End::Pass, (10, 10, 10));
        // a path that reads `y'` before anything assigned it fails as it does in TLC
        spec(
            "ReadFirst",
            "((x' = 1 /\\ y' = 2) \\/ x' = 3) /\\ y' > 1 /\\ y' = 2",
        )
        .compiles(End::NextError, (2, 2, 2));
    });
}

/// `Init` assigns in the same way
#[test]
fn an_initial_state_is_finished_by_a_later_conjunct() {
    on_checker_stack(|| {
        Case::new(
            "InitAfterOr",
            "EXTENDS Integers\nVARIABLES c, y\n\
             Init == c \\in 0..3 /\\ ((c = 0 /\\ y = 1) \\/ c > 0) /\\ y \\in {1, 30 * c}\n\
             Next == UNCHANGED <<c, y>>",
            CFG,
        )
        .compiles(End::Pass, (7, 14, 1));
    });
}
