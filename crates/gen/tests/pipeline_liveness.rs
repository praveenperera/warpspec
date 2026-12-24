//! Temporal PROPERTIES and fairness through the pipeline, compared with the interpreter
//!
//! Every count and verdict here is TLC's

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Compiled, Decline, End, rustc_agrees, words};
use warpspec_abi::FaultCause;
use warpspec_lir::VerifiedModule;
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::{Int, Liveness};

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

/// The fault the first state atom of `m` that raises on the initial state gives there
fn initial_atom_fault(m: &VerifiedModule) -> Option<FaultCause> {
    let Liveness::Lowered(live) = &m.live else {
        panic!("liveness atoms");
    };
    let mut with = (**m).clone();
    with.funcs.extend(live.funcs.iter().cloned());
    with.live = Liveness::Off;
    let it = Interp::new(&with).expect("an interpreter");
    let call = |f: &str, args: &mut [Value]| match it.call(f, args, None) {
        Ok(v) => v.bits().expect("a code") as u32,
        Err(e) => panic!("{f}: {e}"),
    };
    let s = words(&m.meta.init);
    let bits = words(&vec![0; live.state_words() as usize]);
    // atoms are numbered from 1, as 0 raises nothing
    let atom = call("live_state", &mut [s.clone(), Value::Bool(true), bits]).checked_sub(1)?;
    let k = Value::int(Int::U32, atom.into());
    let code = call("live_atom_fault", &mut [s.clone(), s, k]);
    Some(FaultCause::from_code(code).expect("a fault code"))
}

/// TLC evaluates all of a subscript in the state before any of it in the successor, so the
/// division by zero in its second member comes before x, which `Drop` leaves unassigned
#[test]
fn a_subscript_raises_in_its_state_before_it_reads_the_successor() {
    let body = r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Drop == y' = 0
Same == y' = 0 /\ x' = x
v == <<x, 1 \div (x - x)>>
Spec == Init /\ [][Next]_<<x, y>>
Tuple == WF_<<x, 1 \div (x - x)>>(Drop)
Nested == WF_<<<<x, y>>, <<y, 1 \div (x - x)>>>>(Drop)
Named == WF_v(Drop)
Assigned == WF_v(Same)
Missing == WF_<<x, y>>(Drop)
Plain == WF_<<x, y>>(Same)";
    let compile = |prop: &str, end: End, counts| {
        let checks = format!("SPECIFICATION Spec\nPROPERTY {prop}");
        case(prop, body, &checks).compiles(end, counts)
    };
    let cause = |c: &Compiled| c.modules().map(initial_atom_fault);
    let raises = [
        ("Tuple", FaultCause::ModuleError),
        ("Nested", FaultCause::ModuleError),
        ("Named", FaultCause::ModuleError),
        ("Assigned", FaultCause::ModuleError),
        // with nothing to raise before it, the variable `Drop` leaves unassigned is the error
        ("Missing", FaultCause::EvalError),
    ];
    for (prop, want) in raises {
        let c = compile(prop, End::LivenessError, (2, 2, 2));
        assert_eq!(cause(&c), [Some(want); 2], "{prop}");
    }
    let plain = compile("Plain", End::Pass, (2, 3, 2));
    assert_eq!(cause(&plain), [None; 2]);
}
