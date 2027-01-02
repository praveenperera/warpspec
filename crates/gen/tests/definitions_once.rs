//! A definition without parameters has one value on a path, and one in every state if it reads no
//! variable, so a program holds its body once however often the specification names it

#[path = "support/parity.rs"]
mod parity;

use std::fmt::Write;

use parity::{Case, End, on_checker_stack};

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// A specification whose instance `D` of the module `data` is no part of what TLC computes at
/// startup
fn instance(name: &str, data: &str, body: &str) -> Case {
    let data = format!("EXTENDS Integers, FiniteSets, Sequences\n{data}");
    let body = format!("EXTENDS Integers, FiniteSets, Sequences\n{body}");
    Case::with_modules(name, &[("Data", &data), (name, &body)], CFG)
}

/// Definitions that each name the one before three times, as the target of an application, as
/// its argument and alone
fn chain(depth: usize, first: &str) -> String {
    let mut out = format!("F0 == {first}\n");
    for i in 1..=depth {
        let f = format!("F{}", i - 1);
        writeln!(out, "F{i} == <<{f}[2], {f}[1] + 1, Len({f})>>").unwrap();
    }
    out
}

#[test]
fn a_definition_named_many_times_is_evaluated_once_on_a_path() {
    on_checker_stack(|| {
        let body = format!(
            "EXTENDS Naturals, Sequences\nVARIABLES x, y\n{}Init == x = 0 /\\ y = 0\n\
             Next == x < 4 /\\ x' = x + 1 /\\ y' = F10[1] + F10[2]",
            chain(10, "<<x, x + 1, 3>>")
        );
        Case::new("Chain", &body, CFG).compiles(End::Pass, (5, 5, 5));
    });
}

#[test]
fn a_definition_that_reads_no_variable_is_evaluated_once_in_a_program() {
    on_checker_stack(|| {
        let uses: Vec<String> = (1..=60)
            .map(|i| format!("(c = {i} /\\ D!Pairs > c)"))
            .collect();
        instance(
            "Constant",
            "Pairs == Cardinality({p \\in (1..40) \\X (1..40) : (p[1] * p[2]) % 7 = 3})",
            &format!(
                "VARIABLE c\nD == INSTANCE Data\nInit == c = 1\n\
                 Next == c' = c + 1 /\\ ({})",
                uses.join(" \\/ ")
            ),
        )
        .int_bits(8)
        .compiles(End::Pass, (61, 61, 61));
    });
}

/// The same name read in the state, in its successor and after the variable it reads was given
/// its next value
#[test]
fn a_definition_is_read_again_where_its_variables_differ() {
    on_checker_stack(|| {
        instance(
            "Primed",
            "VARIABLE v\nTwice == <<v, v + v>>",
            "VARIABLES x, y, z\nD == INSTANCE Data WITH v <- x\nE == INSTANCE Data WITH v <- y\n\
             Init == x = 0 /\\ y = 1 /\\ z = <<>>\n\
             Next == /\\ x < 5 /\\ D!Twice[2] < 9\n\
             /\\ x' = D!Twice[1] + 1 /\\ y' = E!Twice[2] - D!Twice'[1]\n\
             /\\ z' = <<D!Twice, D!Twice', E!Twice, E!Twice'[1]>>\n\
             /\\ (D!Twice' # D!Twice /\\ E!Twice'[1] = D!Twice[1] => z # z')",
        )
        .compiles(End::Pass, (6, 6, 6));
    });
}

/// A set names a member once for each way it is written, and each gives a successor
#[test]
fn a_definition_an_assignment_walks_keeps_its_repeated_members() {
    on_checker_stack(|| {
        instance(
            "Members",
            "Small == {1, 2} \\cup {2, 3}\nList == {c \\in {1, 1, 2} : c > 0}",
            "VARIABLES x, c\nD == INSTANCE Data\nInit == x \\in D!Small /\\ c = 0\n\
             Next == c < 3 /\\ c' = c + 1 /\\ x \\in D!Small /\\ x' \\in D!Small \
             /\\ (x = 1 \\/ \\E k \\in D!List : k = x)",
        )
        .compiles(End::Pass, (12, 21, 4));
    });
}

/// An entry of a function no use has built fails only where it is read. The whole function fails
/// where a use needs all of it, whether an entry was read before or after
#[test]
fn a_definition_applied_to_a_key_leaves_its_other_entries_alone() {
    on_checker_stack(|| {
        let spec = |name: &str, last: &str| {
            Case::new(
                name,
                &format!(
                    "EXTENDS Integers\nVARIABLES x, y\n\
                     F == [i \\in 1..4 |-> 12 \\div (i - x)]\n\
                     Init == x = 0 /\\ y = 0\n\
                     Next == x < 4 /\\ F[x + 1] = 12 /\\ {last}"
                ),
                CFG,
            )
        };
        spec("Entry", "x' = x + 1 /\\ y' = F[x + 1] + x").compiles(End::Pass, (5, 5, 5));
        spec(
            "Whole",
            "x' = x + 1 /\\ y' = (IF F = <<>> THEN 1 ELSE F[x + 1])",
        )
        .compiles(End::NextError, (2, 2, 2));
        spec("WholeFirst", "x' = x + 1 /\\ F # <<>> /\\ y' = F[x + 1]")
            .compiles(End::NextError, (2, 2, 2));
    });
}

/// A definition that fails does so at the use a run reaches, with the class that use gives it
#[test]
fn a_definition_that_fails_does_so_where_it_is_reached() {
    on_checker_stack(|| {
        for (name, test) in [
            ("FailsAlone", "D!Bad > 0"),
            ("FailsInside", "{1} = {i \\in 1..2 : D!Bad > i}"),
            (
                "FailsAfter",
                "((x = 2 \\/ {1} # {i \\in 1..2 : D!Some > i}) /\\ D!Some > 0)",
            ),
        ] {
            instance(
                name,
                "VARIABLE v\nBad == 1 \\div 0\nSome == 4 \\div (2 - v)",
                &format!(
                    "VARIABLE x\nD == INSTANCE Data WITH v <- x\nInit == x = 0\n\
                     Next == x < 4 /\\ x' = x + 1 /\\ (x < 2 \\/ {test})"
                ),
            )
            .compiles(End::NextError, (3, 3, 3));
        }
    });
}
