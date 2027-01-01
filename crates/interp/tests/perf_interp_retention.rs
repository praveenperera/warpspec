//! The closures the interpreter's search holds from one state to the next, as its states need

use warpspec_interp::Limits;

#[path = "support/retention.rs"]
mod retention;
use retention::{assert_passed, run_spec};

fn run(next: &str, invariant: &str, limit: u32, workers: u32, counts: (u64, u64, u64)) {
    let report = run_spec(
        &format!(
            r"EXTENDS Integers
VARIABLE x
Wrap(f) == <<f>>
Inv == {invariant}
Init == x = 0
Next == {next}"
        ),
        "",
        workers,
        Limits {
            max_distinct: Some(u64::from(limit)),
            ..Limits::default()
        },
    );
    assert_passed(&report, counts);
}

#[test]
fn a_suspended_next_walk_can_reuse_its_function_after_an_invariant() {
    for workers in [1, 4] {
        run(
            r"LET f == Wrap([j \in {1} |-> x]) IN \E n \in 1..64 :
                   x' = (f[1][1] + n) % 64",
            r"Wrap([j \in {1} |-> x])[1][1] = x",
            64,
            workers,
            (4097, 64, 2),
        );
    }
}

#[test]
fn wrapped_and_inline_functions_agree_over_a_chain() {
    for invariant in [
        r"Wrap([j \in {1} |-> x])[1][1] = x",
        r"<<[j \in {1} |-> x]>>[1][1] = x",
    ] {
        run(
            "x' = IF x < 999 THEN x + 1 ELSE x",
            invariant,
            1000,
            1,
            (1001, 1000, 1000),
        );
    }
}

/// Functions the cfg's VIEW leaves unfingerprinted stay unbuilt in the states that hold them,
/// each needed when its state is expanded a level of 300 states later
#[test]
fn kept_states_keep_the_functions_they_hold() {
    for workers in [1, 4] {
        let report = run_spec(
            r"EXTENDS Integers
VARIABLES x, f
Init == x \in 0..299 /\ f = [i \in 1..3 |-> x + i]
Next == /\ x < 900 /\ f[1] = x + 1
        /\ x' = x + 300
        /\ f' = <<[i \in 1..3 |-> x + 300 + i]>>[1]
View == x
Inv == f[3] = x + 3",
            "VIEW View\nCHECK_DEADLOCK FALSE\n",
            workers,
            Limits::default(),
        );
        assert_passed(&report, (1200, 1200, 4));
    }
}
