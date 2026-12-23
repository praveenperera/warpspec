//! Temporal PROPERTIES and fairness through the pipeline, compared with the interpreter
//!
//! Every count and verdict here is TLC's

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Decline, End, rustc_agrees};

fn case(name: &str, body: &str, checks: &str) -> Case {
    let cfg = format!("CHECK_DEADLOCK FALSE\n{checks}");
    Case::new(name, body, &cfg)
}

/// Two actions of which only `Flip` stays enabled, so weak fairness never forces `Go`
const FAIRNESS: &str = r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Flip == x' = 1 - x /\ y' = y
Go == x = 1 /\ y = 0 /\ y' = 1 /\ x' = x
Next == Flip \/ Go
Weak == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Flip) /\ WF_<<x, y>>(Go)
Strong == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Flip) /\ SF_<<x, y>>(Go)
Done == <>(y = 1)";

#[test]
fn strong_fairness_holds_where_weak_fairness_does_not() {
    let strong = case("Strong", FAIRNESS, "SPECIFICATION Strong\nPROPERTY Done")
        .compiles(End::Pass, (4, 6, 4));
    let weak = case("Weak", FAIRNESS, "SPECIFICATION Weak\nPROPERTY Done")
        .compiles(End::LivenessViolated("Done".into()), (4, 6, 4));
    rustc_agrees(&[&strong, &weak]);
}

#[test]
fn an_atom_quantifies_over_an_interval_the_state_bounds() {
    let spec = |body: &str| {
        format!(
            r"EXTENDS Integers
VARIABLES x, n
Init == x = 0 /\ n = 3
Next == x < n /\ x' = x + 1 /\ n' = n
Spec == Init /\ [][Next]_<<x, n>> /\ WF_<<x, n>>(Next)
{body}"
        )
    };
    let checks = "SPECIFICATION Spec\nPROPERTY Reached Hit";
    let body = spec(
        r"Reached == <>(\A i \in 0..n : i <= x)
Hit == [](x < 3 => <>(\E i \in x..n : i = n /\ x = n))",
    );
    case("RangeAtom", &body, checks).compiles(End::Pass, (4, 4, 4));
    // used as a set, the interval is chosen from the span its bounds lie in
    let body = spec("Alone == <>(x..n = {n})");
    case("RangeValue", &body, "SPECIFICATION Spec\nPROPERTY Alone").compiles(End::Pass, (4, 4, 4));
}

/// The walk stops at the member that raises, after the ones that decide nothing
#[test]
fn an_error_inside_an_interval_walk_is_the_atoms() {
    case(
        "RangeError",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Bad == <>(\E i \in 0..x : 6 \div (i - 1) = 7)",
        "SPECIFICATION Spec\nPROPERTY Bad",
    )
    .compiles(End::LivenessError, (2, 2, 2));
}

/// `Half` leaves `y` unassigned, which its own `ENABLED` never reads and `WF_y(Half)` does
#[test]
fn enabled_reads_only_the_primes_its_action_assigned() {
    let body = r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Half == x = 0 /\ x' = 1
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Can == []<>(ENABLED Half)
Fair == WF_y(Half)";
    case("EnabledHalf", body, "SPECIFICATION Spec\nPROPERTY Can").compiles(End::Pass, (2, 3, 2));
    case(
        "EnabledSubscript",
        body,
        "SPECIFICATION Spec\nPROPERTY Fair",
    )
    .compiles(End::LivenessError, (2, 2, 2));
}

/// A VIEW and a SYMMETRY each compile beside a temporal PROPERTY, and together they decline
#[test]
fn a_view_with_a_symmetry_leaves_temporal_checks_uncompiled() {
    let body = r"EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES p
Init == p \in {a, b}
Next == p' \in {a, b}
Key == p
Sym == Permutations({a, b})
Moves == []<>(p = a \/ p = b)";
    let cfg = |extra: &str| {
        format!("CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nPROPERTY Moves\n{extra}")
    };
    case("Viewed", body, &cfg("VIEW Key")).compiles(End::Pass, (2, 6, 1));
    case("Orbits", body, &cfg("SYMMETRY Sym")).compiles(End::Pass, (1, 4, 1));
    case("ViewedOrbits", body, &cfg("VIEW Key\nSYMMETRY Sym"))
        .refused(Decline::Uncompiled("Moves".into()));
}
