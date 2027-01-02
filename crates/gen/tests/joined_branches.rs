//! Conditional conjuncts in a row: the rest of an action is written once after the branches that
//! assign the same variables, where a copy for each way through them would outgrow the compiler

#[path = "support/parity.rs"]
mod parity;

use std::fmt::Write;

use parity::{Case, End, on_checker_stack, violated};

/// How many conditionals an action has in a row. A copy of the rest for each way through them
/// is `2^ROW` copies, far more than the compiler has room for
const ROW: usize = 16;

/// An action of [`ROW`] conjuncts, the `i`th one `conjunct(i)`, that leave every `x{i}` assigned
fn row(name: &str, conjunct: impl Fn(usize) -> String, more: &str, cfg: &str) -> Case {
    let xs: Vec<String> = (1..=ROW).map(|i| format!("x{i}")).collect();
    let mut body = format!(
        "EXTENDS Naturals, Sequences, TLC\nVARIABLES c, {}\nvars == <<c, {0}>>\n",
        xs.join(", ")
    );
    writeln!(body, "Init == c = 0 /\\ {} = 0", xs.join(" = 0 /\\ ")).unwrap();
    body.push_str("Step(b) ==\n  /\\ c < 6\n  /\\ c' = c + b\n");
    for i in 1..=ROW {
        writeln!(body, "  /\\ {}", conjunct(i)).unwrap();
    }
    writeln!(body, "Next == \\E b \\in 1..2 : Step(b)\n{more}").unwrap();
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}");
    Case::new(name, &body, &cfg).int_bits(32)
}

/// `x{i}` takes the value of `c` at every third step and is left alone elsewhere
fn plain(i: usize) -> String {
    format!("IF (c + {i}) % 3 = 0 THEN x{i}' = c ELSE UNCHANGED x{i}")
}

fn except(at: usize, other: &str) -> impl Fn(usize) -> String {
    move |i| match i == at {
        true => other.to_owned(),
        false => plain(i),
    }
}

#[test]
fn branches_that_assign_the_same_variables_join() {
    on_checker_stack(|| {
        row("Plain", plain, "", "").compiles(End::Pass, (29, 37, 6));
        row(
            "Cases",
            |i| {
                format!(
                    "CASE (c + {i}) % 3 = 0 -> x{i}' = c [] (c + {i}) % 3 = 1 -> x{i}' = x{i} + 1 \
                     [] OTHER -> UNCHANGED x{i}"
                )
            },
            "",
            "",
        )
        .compiles(End::Pass, (33, 39, 6));
    });
}

/// A guard that fails in the branch taken leaves no successor, whatever the later conjuncts say
#[test]
fn a_guard_in_a_branch_still_disables_the_action() {
    on_checker_stack(|| {
        row(
            "Guards",
            |i| match i % 4 {
                0 => {
                    format!("IF (c + {i}) % 3 = 0 THEN x{i}' = c ELSE UNCHANGED x{i} /\\ x{i} < 4")
                }
                1 => format!("IF x{i} > 2 THEN c > 3 /\\ x{i}' = 0 ELSE x{i}' = x{i} + 1"),
                _ => plain(i),
            },
            "",
            "",
        )
        .compiles(End::Pass, (25, 25, 5));
        row(
            "GuardBeforeError",
            except(
                9,
                "IF c = 4 THEN FALSE /\\ x9' = 1 \\div (c - 4) ELSE x9' = 1 \\div (4 - c)",
            ),
            "",
            "",
        )
        .compiles(End::Pass, (19, 21, 5));
    });
}

#[test]
fn a_joined_branch_names_the_state_it_leads_to() {
    on_checker_stack(|| {
        row("Reached", plain, "Inv == x8 + x9 < 7", "INVARIANT Inv\n")
            .compiles(violated("Inv"), (18, 20, 5));
        row(
            "Witness",
            except(9, "IF c = 5 THEN FALSE /\\ UNCHANGED x9 ELSE x9' = c"),
            "Inv == c < 5 => ENABLED Next\nLast == c = 5 => ENABLED Next",
            "INVARIANTS Inv Last\n",
        )
        .compiles(violated("Last"), (11, 11, 4));
    });
}

/// The conjunct that fails first in the order of the action is the one reported
#[test]
fn an_error_in_a_branch_comes_before_the_conjuncts_after_it() {
    on_checker_stack(|| {
        for (name, first, second) in [("ErrorFirst", 7, 12), ("ErrorSecond", 12, 7)] {
            let conjunct = |i: usize| {
                if i == first {
                    format!(
                        "IF c = 3 THEN Assert(FALSE, \"assert\") /\\ x{i}' = 1 ELSE UNCHANGED x{i}"
                    )
                } else if i == second {
                    format!("IF c > 2 THEN x{i}' = <<1>>[c] ELSE UNCHANGED x{i}")
                } else {
                    plain(i)
                }
            };
            row(name, conjunct, "", "").compiles(End::NextError, (9, 9, 4));
        }
    });
}

/// A branch with several successors, or that assigns other variables, is followed by a copy of
/// its own, beside the conditionals that join
#[test]
fn branches_that_go_on_apart_are_copied() {
    on_checker_stack(|| {
        row(
            "Several",
            except(
                9,
                "IF c % 2 = 0 THEN x9' \\in {1, 2, 2} ELSE (x9' = 3 \\/ x9' = 3)",
            ),
            "",
            "",
        )
        .compiles(End::Pass, (41, 109, 6));
        row(
            "OtherVariables",
            |i| match i {
                9 => "IF c % 2 = 0 THEN x9' = 1 /\\ x10' = c + 2 ELSE x9' = 3".to_owned(),
                10 => "x10' = c + 2 - (c % 2)".to_owned(),
                _ => plain(i),
            },
            "",
            "",
        )
        .compiles(End::Pass, (29, 37, 6));
    });
}

/// A later conjunct that reads what a joined branch assigned
#[test]
fn later_conjuncts_read_the_joined_value() {
    on_checker_stack(|| {
        row(
            "Reads",
            |i| match i {
                1 => "IF c % 2 = 0 THEN x1' = <<c>> ELSE x1' = <<c, c>>".to_owned(),
                _ if i % 5 == 0 => format!(
                    "IF Len(x1') = 2 THEN x{i}' = x{}' + 1 ELSE x{i}' = Head(x1')",
                    i - 1
                ),
                _ => plain(i),
            },
            "",
            "",
        )
        .compiles(End::Pass, (29, 37, 6));
    });
}
