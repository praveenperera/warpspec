//! An ENABLED, WF or SF stated in a module that a parameterized INSTANCE copies, as in
//! `P(k) == INSTANCE D WITH c <- k, d <- k`, primes D's own `c` and `d` as it does through an
//! instance with no parameters: apart from each other, from the argument and from what the
//! argument reads. WarpSpec primed the argument itself, so `P(x)!CanGo` for
//! `CanGo == ENABLED (c' = 1 /\ d' = 2)` was false and passed a violated invariant.
//!
//! TLC evaluates an operator argument, and a LET operator with parameters, where it is used.
//! One written outside an ENABLED and used inside it is primed apart there too, while a value
//! argument keeps the context it was written in. A LET definition without parameters does so
//! where TLC evaluates the LET, and is read where it is used where TLC enumerates it.
//!
//! Each case runs on the interpreter, a cold default check, the JIT and the rustc runner, and
//! on the compiled ones under `--compact` and `--spill`, with TLC's exit code, counts and trace
//! (TLC 2026.11.28), except where a case says TLC is wrong

use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::harness::{AUTO_COLD, counts};
use crate::support::{check, modes, write_spec};

const ALL: &[&str] = &["interp", AUTO_COLD, "jit", "rustc"];
/// Without the rustc runner, which compiles the JIT's program again for each storage mode
const JIT: &[&str] = &["interp", AUTO_COLD, "jit"];
/// The engines that evaluate a composition under an ENABLED. A compiled engine stops there
const INTERPRETED: &[&str] = &["interp", AUTO_COLD];

/// What a check must answer
#[derive(Clone, Copy, Debug)]
enum Want {
    /// Exit 0 with distinct and generated states and the depth
    Passes(u64, u64, u64),
    /// Exit 12 for the invariant, in the state `x` holds this value in, the last of the trace
    /// that counts up to it from 0
    Breaks(&'static str, i64),
    /// Exit 13 for the action PROPERTY, in the step whose second state `x` holds this value in,
    /// the last of the trace that counts up to it from 0; without liveness exit 0 with distinct
    /// and generated states
    Steps(&'static str, i64, u64, u64),
    /// Exit 13 for the temporal PROPERTY, by the behavior that takes `x` through these values
    /// and then repeats from the state of this number, from 1, or stutters there where it is the
    /// last; without liveness exit 0 with distinct and generated states
    Live(&'static str, &'static [i64], usize, u64, u64),
}

/// Writes module M, whose body is `main`, and its `cfg` beside the modules `others`
fn spec(dir: &Path, main: &str, cfg: &str, others: &[(&str, &str)]) -> (PathBuf, PathBuf) {
    for (name, body) in others {
        let text = format!("---- MODULE {name} ----\nEXTENDS Naturals\n{body}\n====\n");
        std::fs::write(dir.join(format!("{name}.tla")), text).expect("write a module");
    }
    let text = format!("---- MODULE M ----\nEXTENDS Naturals\n{main}\n====\n");
    write_spec(dir, "M", &text, cfg)
}

/// Checks module M, whose body is `main`, with `cfg` beside the modules `others`, on each of
/// `backends` and in every storage mode it has
fn assert_answer(
    what: &str,
    main: &str,
    cfg: &str,
    others: &[(&str, &str)],
    backends: &[&str],
    want: Want,
) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = spec(dir.path(), main, cfg, others);
    for &backend in backends {
        let runs = match backend {
            "jit" | "rustc" => modes(dir.path(), backend).to_vec(),
            // tier 0 runs no compact or spilled search
            _ => vec![Vec::new()],
        };
        for extra in runs {
            let skipped = extra.iter().any(|a| a == "--skip-liveness");
            let (code, v) = check(&tla, &cfg, backend, &extra);
            let at = format!("{what} on {backend} {extra:?}: {v}");
            match want {
                Want::Passes(distinct, generated, depth) => {
                    assert_eq!((code, &v["result"]), (Some(0), &"ok".into()), "{at}");
                    assert_eq!(counts(&v), (distinct, generated, depth), "{at}");
                }
                Want::Live(.., distinct, generated) | Want::Steps(.., distinct, generated)
                    if skipped =>
                {
                    assert_eq!(code, Some(0), "{at}");
                    let (d, g, _) = counts(&v);
                    assert_eq!((d, g), (distinct, generated), "{at}");
                }
                Want::Breaks(violated, last) | Want::Steps(violated, last, ..) => {
                    let exit = if matches!(want, Want::Steps(..)) {
                        13
                    } else {
                        12
                    };
                    assert_eq!(code, Some(exit), "{at}");
                    assert_eq!(v["violation"]["property"], violated, "{at}");
                    let counting: Vec<Value> = (0..=last).map(|n| n.to_string().into()).collect();
                    let trace = v["trace"].as_array().expect("a trace");
                    let held: Vec<Value> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                    assert_eq!(held, counting, "{at}");
                }
                Want::Live(property, held, back, ..) => {
                    assert_eq!(code, Some(13), "{at}");
                    assert_eq!(v["violation"]["property"], property, "{at}");
                    let lasso = &v["lasso_trace"];
                    let part = |of: &str| lasso[of].as_array().expect("a lasso").clone();
                    let states = [part("stem"), part("cycle")].concat();
                    let shown: Vec<Value> = states.iter().map(|s| s["tla"]["x"].clone()).collect();
                    let held: Vec<Value> = held.iter().map(|n| n.to_string().into()).collect();
                    assert_eq!(shown, held, "{at}");
                    assert_eq!(lasso["back_to"]["state"], back, "{at}");
                    if back == held.len() {
                        assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}");
                    }
                }
            }
        }
    }
}

const STEPS: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
/// `x` counts from 0 to 2
const COUNT: &str = "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n";

/// A module with an ENABLED over its own variables of each form
const D: &str = r"VARIABLES c, d
vars == <<c, d>>
Step == c' = 1 /\ d' = 2
CanGo == ENABLED Step
Low == ENABLED (c' = c /\ d' = c + 1 /\ c < 2)
Weak == WF_c(Step)
Strong == SF_vars(Step)
Square == ENABLED [Step]_c
Angle == ENABLED <<c' = c + 1 /\ d' = c>>_vars
Keep == ENABLED (UNCHANGED vars /\ d' = d)
Change == ENABLED (UNCHANGED c /\ d' = d + 1)
Again == ENABLED (c' = 1 /\ ENABLED (c' = 2 /\ d' = 3) /\ d' = 2)
Bound == ENABLED (\E i \in 0..1 : c' = i /\ d' = i + 1)
Both(v, w) == ENABLED (v' = 1 /\ w' = 2)
Own == Both(c, d)
Clash == ENABLED (c' = 1 /\ c' = 2)";

/// TLC: `c'` and `d'` are two variables in D's ENABLED, whatever `P` substitutes for them (exit 13
/// for the fairness, 12 for the negated invariant and 0 for the rest). WarpSpec primed the
/// argument, which made every one of these ENABLEDs false
#[test]
fn a_parameter_primes_apart_as_a_plain_instance_does() {
    let d = "VARIABLES c, d
Step == c' = 1 /\\ d' = 2
CanGo == ENABLED Step
Fair == WF_c(Step)";
    let count = "Next == x < 2 /\\ x' = x + 1";
    let (one, all) = (Want::Passes(1, 2, 1), Want::Passes(3, 3, 3));
    for (with, next, check, want) in [
        (
            "c <- k, d <- k",
            count,
            "PROPERTY L",
            Want::Live("L", &[0], 1, 3, 3),
        ),
        (
            "c <- k, d <- k",
            "Next == P(x)!CanGo /\\ x < 2 /\\ x' = x + 1",
            "",
            all,
        ),
        (
            "c <- k, d <- k",
            "Next == UNCHANGED x",
            "INVARIANT Inv",
            one,
        ),
        (
            "c <- k, d <- x",
            "Next == UNCHANGED x",
            "INVARIANT Const",
            one,
        ),
        (
            "c <- k, d <- x",
            "Next == UNCHANGED x",
            "INVARIANT Neg",
            Want::Breaks("Neg", 0),
        ),
        (
            "c <- k + 1, d <- k",
            "Next == UNCHANGED x",
            "INVARIANT Inv",
            one,
        ),
    ] {
        let main = format!(
            "VARIABLE x\nP(k) == INSTANCE D WITH {with}\nInit == x = 0\n{next}
L == P(x)!Fair\nInv == P(x)!CanGo\nConst == P(5)!CanGo\nNeg == ~P(5)!CanGo"
        );
        let cfg = format!("{STEPS}{check}\n");
        let what = format!("{with} with {next} and {check}");
        assert_answer(&what, &main, &cfg, &[("D", d)], JIT, want);
    }
}

/// TLC: through each parameterized form D's `c` and `d` are its own, so every ENABLED over them
/// but `Clash` holds on all three states and `Low` tells the arguments apart; an ENABLED stated
/// outside D primes the argument, and is false
#[test]
fn every_form_of_enabled_primes_apart_from_the_argument() {
    let instances = [
        // both the argument, a constant, an expression, two parameters, an operator parameter,
        // parameters named like the variables and a definition substituted implicitly
        ("A(k) == INSTANCE D WITH c <- k, d <- k", "A(x)"),
        ("B(k) == INSTANCE D WITH c <- k, d <- x", "B(1)"),
        ("C(k) == INSTANCE D WITH c <- k + 1, d <- k", "C(x * 2)"),
        ("E(j, k) == INSTANCE D WITH c <- j, d <- k + j", "E(x, x)"),
        (
            "F(Op(_)) == INSTANCE D WITH c <- Op(x), d <- Op(0)",
            "F(LAMBDA v : v + 1)",
        ),
        ("G(c, d) == INSTANCE D", "G(x, x)"),
        ("d == x + 1\nH(c) == INSTANCE D", "H(x)"),
    ];
    let definitions = instances.map(|(instance, _)| instance).join("\n");
    let holds = instances.map(|(_, p)| {
        format!(
            "/\\ {p}!CanGo /\\ {p}!Square /\\ {p}!Angle /\\ {p}!Keep /\\ {p}!Change
       /\\ {p}!Again /\\ {p}!Bound /\\ ~{p}!Clash"
        )
    });
    let main = format!("{COUNT}{definitions}\nInv == {}", holds.join("\n       "));
    let cfg = format!("{STEPS}INVARIANT Inv\n");
    let want = Want::Passes(3, 3, 3);
    assert_answer("every form", &main, &cfg, &[("D", D)], ALL, want);
}

const PARAM: &str = "P(k) == INSTANCE D WITH c <- k, d <- k\n";

/// TLC: a value argument keeps the context it was written in, so `Both(c, d)` primes the one `x`
/// that `c` and `d` stand for there, and is false. One instance applied to different arguments in one formula keeps them apart, an unprimed
/// `c` under the ENABLED reads the argument, and an ENABLED that Main states primes `x`
#[test]
fn each_argument_of_one_instance_is_read_in_its_own_enabled() {
    let main = format!(
        "{COUNT}{PARAM}
Inv == /\\ P(x)!CanGo /\\ P(1)!CanGo /\\ P(0)!Low /\\ ~P(3)!Low
       /\\ P(x)!Low <=> x < 2
       /\\ \\A q \\in 0..3 : P(q)!Low <=> q < 2
       /\\ LET low(z) == P(z)!Low  now == P(x)!Low IN low(0) /\\ ~low(3) /\\ (now <=> x < 2)
       /\\ P(x)!Both(x, 2) /\\ ~P(x)!Both(x, x) /\\ ~P(x)!Own /\\ ~ENABLED P(x)!Step
       /\\ ENABLED (P(x)!CanGo /\\ x' = 3)"
    );
    let cfg = format!("{STEPS}INVARIANT Inv\n");
    assert_answer(
        "several arguments",
        &main,
        &cfg,
        &[("D", D)],
        ALL,
        Want::Passes(3, 3, 3),
    );
}

/// TLC reports each negated invariant in the first state it is false in, after the steps that
/// reach it, and counts the steps an ENABLED guards
#[test]
fn a_violated_invariant_and_a_guard_read_the_instance_enabled() {
    for (what, inv, last) in [
        ("in the initial state", "~P(5)!CanGo", 0),
        ("after two steps", "x < 2 \\/ ~P(x)!CanGo", 2),
        ("where the argument ends it", "P(x)!Low", 2),
    ] {
        let main = format!("{COUNT}{PARAM}Inv == {inv}");
        let cfg = format!("{STEPS}INVARIANT Inv\n");
        assert_answer(
            what,
            &main,
            &cfg,
            &[("D", D)],
            JIT,
            Want::Breaks("Inv", last),
        );
    }
    let main = format!(
        "VARIABLE x\n{PARAM}Init == x = 0
Next == \\/ P(x)!CanGo /\\ x < 2 /\\ x' = x + 1
        \\/ ~P(x)!CanGo /\\ x' = 10
        \\/ ~P(x)!Low /\\ x' = 3"
    );
    assert_answer(
        "a guard",
        &main,
        STEPS,
        &[("D", D)],
        JIT,
        Want::Passes(4, 5, 4),
    );
}

/// TLC: D's fairness implies an ENABLED over its own variables, while no step of `x` is D's step,
/// so as a PROPERTY it fails by stuttering. As an assumption `SF_vars(Step)`, always enabled,
/// leaves no behavior, and `WF_c(Step)` those that stop at 1; `[A]_v` and `<<A>>_v` of a step read both states through the argument
#[test]
fn fairness_and_actions_read_the_argument_only_in_states() {
    let others = [("D", D)];
    for (fair, stops, never) in [
        // no step changes `c` where the argument is 1, so WF lets the behavior stop there
        ("Weak", &[0][..], Want::Live("Never", &[0, 1], 2, 3, 3)),
        ("Strong", &[0, 1, 2][..], Want::Passes(3, 3, 3)),
    ] {
        let main = format!(
            "{COUNT}{PARAM}L == P(x)!{fair}
Spec == Init /\\ [][Next]_x /\\ P(x)!{fair}
Never == <>(x = 7)"
        );
        let cfg = format!("{STEPS}PROPERTY L\n");
        assert_answer(
            fair,
            &main,
            &cfg,
            &others,
            JIT,
            Want::Live("L", stops, stops.len(), 3, 3),
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY Never\nCHECK_DEADLOCK FALSE\n";
        assert_answer(fair, &main, cfg, &others, JIT, never);
    }
    let main = format!(
        "{COUNT}{PARAM}Up == [][P(x)!CanGo /\\ P(x)!Low /\\ x' = x + 1]_x
Ends == [](P(x)!Low => <>(~P(x)!Low \\/ P(x)!CanGo))"
    );
    let cfg = format!("{STEPS}PROPERTY Up Ends\n");
    assert_answer(
        "properties",
        &main,
        &cfg,
        &others,
        JIT,
        Want::Passes(3, 3, 3),
    );
}

/// A fair action whose own ENABLEDs are passed D's variables
const FAIR: &str = r"VARIABLES c, d
Two(v, w) == ENABLED (v' = 1 /\ w' = 2)
Can(a) == ENABLED a
One(v) == ENABLED (v' = 1)
J(j) == INSTANCE E WITH e <- j
Both == Two(c, d) /\ c' \in 0..1
Values == SF_c(Both)
Action == SF_c(Can(c' = 1 /\ d' = 2) /\ c' \in 0..1)
Let == LET B == Two(c, d) /\ c' \in 0..1 IN SF_c(B)
Within == SF_c(LET B == Two(c, d) /\ c' \in 0..1 IN B)
Apply(A(_)) == SF_c(A(1))
Passed == Apply(LAMBDA q : Two(c, d) /\ c' \in 0..q)
Nested == SF_c(J(c)!Two(c, d) /\ c' \in 0..1)
Own == SF_c(ENABLED (c' = 1 /\ d' = 2) /\ c' \in 0..1)
Sum == WF_c(One(c) /\ c' = c + 1)";

/// TLC reads a fair action twice: under the fairness's own ENABLED, where `c` and `d` are D's, and
/// in a step of the behavior, where they are the arguments. So `Two(c, d)`, whose value arguments
/// keep the context they are written in, makes the action enabled and lets no step take it, and
/// the strong fairness fails though `x` changes for ever (exit 13). Every engine read the step's
/// arguments as the fairness's ENABLED does and passed the property. An ENABLED the action states
/// itself primes D's variables in both, and holds
#[test]
fn a_fair_action_reads_its_arguments_apart_only_under_the_fairness_enabled() {
    let inner = "VARIABLE e\nTwo(v, w) == ENABLED (v' = 1 /\\ w' = 2)";
    let others = [("D", FAIR), ("E", inner)];
    for (instance, name) in [
        (PARAM.trim_end(), "P(x)"),
        ("I == INSTANCE D WITH c <- x, d <- x", "I"),
    ] {
        for fair in [
            "Values", "Action", "Let", "Within", "Passed", "Nested", "Own",
        ] {
            let main = format!(
                "VARIABLE x\n{instance}\nInit == x = 0\nNext == x' = 1 - x
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nL == {name}!{fair}"
            );
            let cfg = "SPECIFICATION Spec\nPROPERTY L\nCHECK_DEADLOCK FALSE\n";
            let want = match fair {
                "Own" => Want::Passes(2, 3, 2),
                _ => Want::Live("L", &[0, 1], 1, 2, 3),
            };
            let what = format!("{fair} through {instance}");
            assert_answer(&what, &main, cfg, &others, JIT, want);
        }
    }
}

/// The same where the INSTANCE substitutes an expression: in a step `c'` is `(x + 1)'`, which
/// the ENABLED the action calls cannot assign. TLC raises (exit 255), and v0.4.0 did too for the
/// parameterized instance. Every engine passed
#[test]
fn a_fair_actions_step_reads_a_substituted_expression() {
    for (instance, name) in [
        ("P(k) == INSTANCE D WITH c <- k + 1, d <- k", "P(x)"),
        ("I == INSTANCE D WITH c <- x + 1, d <- x", "I"),
    ] {
        let main = format!(
            "{COUNT}{instance}\nSpec == Init /\\ [][Next]_x /\\ {name}!Sum\nL == <>(x = 2)"
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY L\nCHECK_DEADLOCK FALSE\n";
        let inner = "VARIABLE e\nTwo(v, w) == TRUE";
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = spec(dir.path(), &main, cfg, &[("D", FAIR), ("E", inner)]);
        for &backend in JIT {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{instance} on {backend}: {v}");
            assert_eq!((code, &v["result"]), (Some(255), &"error".into()), "{at}");
            assert!(v["violation"].is_null(), "{at}");
        }
    }
}

const NESTED: &str = r"VARIABLES c, d
J == INSTANCE E WITH e <- c, f <- c
Q(j) == INSTANCE E WITH e <- j, f <- c
R(j) == INSTANCE E WITH e <- j, f <- d
Deep == J!CanGo /\ Q(c)!CanGo /\ Q(3)!CanGo /\ R(d)!CanGo /\ Q(c)!Of(c)
One == ENABLED J!Step \/ ENABLED Q(c)!Step
Two == ENABLED R(c)!Step /\ ENABLED (R(c)!CanGo /\ R(c)!Step)
Fair == Q(c)!Weak";

/// TLC: an ENABLED primes apart the variables of every instance around the module that states it
/// and no others, whichever of the nested instances takes the parameter
#[test]
fn nested_instances_prime_apart_what_encloses_the_enabled() {
    let inner = r"VARIABLES e, f
Step == e' = 1 /\ f' = 2
CanGo == ENABLED Step
Of(v) == ENABLED (v' = 1 /\ e' = 2)
Weak == WF_<<e, f>>(Step)";
    let others = [("D", NESTED), ("E", inner)];
    for (what, instance, p) in [
        ("both parameterized", PARAM, "P(x)"),
        (
            "the inner one parameterized",
            "I == INSTANCE D WITH c <- x, d <- x\n",
            "I",
        ),
    ] {
        let main = format!(
            "{COUNT}{instance}Inv == {p}!Deep /\\ ~{p}!One /\\ {p}!Two /\\ {p}!Q(x)!CanGo\nL == {p}!Fair"
        );
        let cfg = format!("{STEPS}INVARIANT Inv\n");
        assert_answer(what, &main, &cfg, &others, JIT, Want::Passes(3, 3, 3));
        let cfg = format!("{STEPS}PROPERTY L\n");
        assert_answer(
            what,
            &main,
            &cfg,
            &others,
            JIT,
            Want::Live("L", &[0, 1, 2], 3, 3, 3),
        );
    }
}

/// Operators passed into an ENABLED and LET operators applied in one
const OPERATORS: &str = r"VARIABLES c, d
One(v) == v' = 1
SetC(v) == c' = v
SetD(v) == d' = v
With(A(_)) == ENABLED (A(c) /\ d' = 2)
Apart(A(_)) == ENABLED (A(1) /\ c' = 2)
Pass(B(_)) == Apart(B)
Wrap(B(_)) == Apart(LAMBDA v : B(v))
Twice(A(_)) == ENABLED (c' = 1 /\ Apart(A) /\ d' = 2)
InLet(B(_)) == LET T(v) == B(v) IN ENABLED (T(1) /\ c' = 2)
LetTakes(B(_)) == LET F(A(_)) == ENABLED (A(1) /\ c' = 2) IN F(B)
Passed == /\ With(One) /\ With(LAMBDA v : c' = 1)
          /\ ~Apart(SetC) /\ Apart(SetD) /\ ~Pass(SetC) /\ Pass(SetD)
          /\ ~Wrap(SetC) /\ Wrap(SetD) /\ ~Twice(SetC) /\ Twice(SetD)
          /\ ~InLet(SetC) /\ InLet(SetD) /\ ~LetTakes(SetC) /\ LetTakes(SetD)
Lets == /\ LET S(v, n) == v' = n IN ENABLED (S(c, 1) /\ S(d, 2))
        /\ LET S(v) == c' = v  T(w) == S(w) IN ~ENABLED (T(1) /\ c' = 2)
        /\ LET S(v) == c' = v IN ~Apart(S)
        /\ LET S(v) == c' = v IN ENABLED (S(1) /\ d' = 2)
        /\ LET S == c' = 1 IN ENABLED (S /\ d' = 2)
        /\ ENABLED (LET S(n) == c' = n IN S(1) /\ d' = 2)
Early == LET S == c' = 1 IN ENABLED (S /\ c' = 2)
Fair(A(_)) == WF_c(A(1))
FairC == Fair(SetC)
FairLet == LET F(A(_)) == WF_c(A(1)) IN F(SetC)";

/// TLC: an operator argument is evaluated where the ENABLED uses it, through any number of
/// operators, LAMBDAs and LETs, and so is a LET operator with parameters; a LET definition
/// without any keeps its own context, where `c'` is the argument's `x'` (`Early` holds)
#[test]
fn operators_an_enabled_uses_are_read_where_it_uses_them() {
    let others = [("D", OPERATORS)];
    for (what, instance, p) in [
        ("parameterized", PARAM, "P(x)"),
        ("plain", "I == INSTANCE D WITH c <- x, d <- x\n", "I"),
    ] {
        let main = format!(
            "{COUNT}{instance}Mine(v) == v' = 1
Spec == Init /\\ [][Next]_x /\\ {p}!FairC
SpecLet == Init /\\ [][Next]_x /\\ {p}!FairLet
End == <>(x = 2)
Inv == {p}!Passed /\\ {p}!Early /\\ {p}!With(Mine) /\\ {p}!Apart(Mine)"
        );
        let cfg = format!("{STEPS}INVARIANT Inv\n");
        assert_answer(what, &main, &cfg, &others, JIT, Want::Passes(3, 3, 3));
        for spec in ["Spec", "SpecLet"] {
            let cfg = format!("SPECIFICATION {spec}\nPROPERTY End\nCHECK_DEADLOCK FALSE\n");
            assert_answer(
                what,
                &main,
                &cfg,
                &others,
                JIT,
                Want::Live("End", &[0, 1], 2, 3, 3),
            );
        }
        let main = format!("{COUNT}{instance}Inv == {p}!Lets");
        let cfg = format!("{STEPS}INVARIANT Inv\n");
        assert_answer(what, &main, &cfg, &others, JIT, Want::Passes(3, 3, 3));
    }
}

/// TLC: the instance's ENABLED holds in Init, in a CONSTRAINT and under a prime, in an action, an
/// ACTION_CONSTRAINT and `[A]_v`. A CONSTRAINT whose ENABLED hides the action a LET defines is a
/// state predicate to SANY
#[test]
fn constraints_init_and_primes_read_the_instance_enabled() {
    let hides = format!("{D}\nHides == LET S == c' = 1 IN ENABLED (S /\\ d' = 2)");
    let others = [("D", hides.as_str())];
    for (what, body, cfg, want) in [
        (
            "Init",
            "Init == x \\in 0..3 /\\ P(x)!CanGo /\\ P(x)!Low\nNext == x' = x",
            "INIT Init\nNEXT Next\n",
            Want::Passes(2, 4, 1),
        ),
        (
            "a constraint",
            "Init == x = 0\nNext == x < 5 /\\ x' = x + 1\nCon == P(x)!CanGo /\\ P(x)!Low",
            "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
            Want::Passes(2, 3, 2),
        ),
        (
            "a constraint over a LET action",
            "Init == x = 0\nNext == x < 5 /\\ x' = x + 1
Con == x < 2 /\\ P(x)!Hides /\\ (LET A == x' = 1 IN ENABLED A)",
            "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
            Want::Passes(2, 3, 2),
        ),
        (
            "a primed use in an action",
            "Init == x = 0\nNext == x < 5 /\\ x' = x + 1 /\\ (P(x)!CanGo /\\ P(x)!Low)'",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            Want::Passes(2, 2, 2),
        ),
        (
            "an action constraint",
            "Init == x = 0\nNext == x < 5 /\\ x' = x + 1\nAct == P(x)!Low'",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Act\nCHECK_DEADLOCK FALSE\n",
            Want::Passes(2, 3, 2),
        ),
        (
            "a primed use in a property",
            "Init == x = 0\nNext == x < 5 /\\ x' = x + 1\nL == [][P(x)!Low => P(x)!Low']_x",
            "INIT Init\nNEXT Next\nPROPERTY L\nCHECK_DEADLOCK FALSE\n",
            Want::Steps("L", 2, 6, 6),
        ),
    ] {
        let main = format!("VARIABLE x\n{PARAM}{body}");
        assert_answer(what, &main, cfg, &others, JIT, want);
    }
}

/// TLC: the instance's ENABLED beside and inside `\cdot` reads the state between the two actions.
/// The interpreter stopped on one in an action composed under another ENABLED, plain or
/// parameterized, with "ENABLED outside a state"
#[test]
fn compositions_read_the_instance_enabled_between_their_actions() {
    let others = [("D", D)];
    for (instance, p) in [
        (PARAM, "P(x)"),
        ("I == INSTANCE D WITH c <- x, d <- x\n", "I"),
    ] {
        let main = format!(
            "VARIABLE x\n{instance}Init == x = 0
Next == x < 2 /\\ ((x' = x + 1 /\\ {p}!CanGo) \\cdot ({p}!Low /\\ x' = x + 1))"
        );
        assert_answer(
            "a composed Next",
            &main,
            STEPS,
            &others,
            JIT,
            Want::Passes(2, 3, 2),
        );
        let main = format!(
            "{COUNT}{instance}
Inv == /\\ ENABLED ((x' = 1 /\\ {p}!CanGo) \\cdot (x' = x + 1 /\\ {p}!Low))
       /\\ ~ENABLED ((x' = 2) \\cdot (x' = x + 1 /\\ {p}!Low))
       /\\ ENABLED (x' = 1 /\\ {p}!Low') /\\ ~ENABLED (x' = 2 /\\ {p}!Low')"
        );
        let cfg = format!("{STEPS}INVARIANT Inv\n");
        assert_answer(
            "a composed ENABLED",
            &main,
            &cfg,
            &others,
            INTERPRETED,
            Want::Passes(3, 3, 3),
        );
    }
}

/// Between two actions composed under D's ENABLED, one that has assigned D's own `c` leaves the
/// argument's `x` unassigned. An ENABLED there, which reads an unprimed `c` as the argument, is
/// refused on every engine, as v0.4.0 refused it, and answered before that assignment
#[test]
fn an_enabled_after_an_instance_variable_is_assigned_is_refused() {
    let composed = r"VARIABLES c, d
Step == c' = 1 /\ d' = 2
CanGo == ENABLED Step
Before == ENABLED ((CanGo /\ c' = 1) \cdot (c' = 1 /\ d' = 1))
After == ENABLED (Step \cdot (CanGo /\ c' = 2 /\ d' = d))";
    let main = format!("{COUNT}{PARAM}Before == P(x)!Before\nAfter == P(x)!After");
    let others = [("D", composed)];
    let cfg = format!("{STEPS}INVARIANT Before\n");
    let want = Want::Passes(3, 3, 3);
    assert_answer("before", &main, &cfg, &others, INTERPRETED, want);
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = spec(
        dir.path(),
        &main,
        &format!("{STEPS}INVARIANT After\n"),
        &others,
    );
    for &backend in JIT {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(
            (code, &v["result"]),
            (Some(1), &"stopped".into()),
            "{backend}: {v}"
        );
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        assert!(
            v["violation"].is_null() && v["stats"].is_null(),
            "{backend}: {v}"
        );
    }
}

/// D's `Step \cdot Step` can be taken, by the state `c = 1, d = 2` between the two, and D's
/// ENABLED primes `c` and `d` apart. TLC looks for the steps of the left action with its search
/// for successors, which follows the substitution past the ENABLED and primes `x` twice, so it
/// finds none and reports the invariant violated (exit 12). `docs/tlc-compatibility.md` records
/// the bug
#[test]
fn a_composition_an_instance_states_keeps_its_variables_apart() {
    let composed = r"VARIABLES c, d
Step == c' = 1 /\ d' = 2
Twice == ENABLED (Step \cdot Step)
Reads == ENABLED (Step \cdot (c' = c + d /\ c' = 3))
Wrong == ENABLED (Step \cdot (c' = c + d /\ c' = 2))";
    for (instance, p) in [
        (PARAM, "P(x)"),
        ("I == INSTANCE D WITH c <- x, d <- x\n", "I"),
    ] {
        let main = format!("{COUNT}{instance}Inv == {p}!Twice /\\ {p}!Reads /\\ ~{p}!Wrong");
        let cfg = format!("{STEPS}INVARIANT Inv\n");
        let others = [("D", composed)];
        assert_answer(
            "TLC is wrong",
            &main,
            &cfg,
            &others,
            INTERPRETED,
            Want::Passes(3, 3, 3),
        );
    }
}

/// `v' = 1 /\ c' = 2` can be taken where `v` is Main's variable `c` and `c` is D's, which are two
/// variables. TLC's witness of an ENABLED names its variables by their spelling alone, takes both
/// for one and reports the invariant violated (exit 12); with Main's `c` renamed it passes.
/// `docs/tlc-compatibility.md` records the bug
#[test]
fn a_variable_passed_in_is_not_the_instance_variable_of_its_name() {
    let other = "VARIABLES c, d\nOf(v) == ENABLED (v' = 1 /\\ c' = 2 /\\ d' = 3)";
    for name in ["c", "b"] {
        for (instance, p) in [
            ("P(k) == INSTANCE D WITH c <- x, d <- k", "P(x)"),
            ("I == INSTANCE D WITH c <- x, d <- x", "I"),
        ] {
            let main = format!(
                "VARIABLES x, {name}\n{instance}\nInit == x = 0 /\\ {name} = 0
Next == x < 2 /\\ x' = x + 1 /\\ UNCHANGED {name}\nInv == {p}!Of({name})"
            );
            let cfg = format!("{STEPS}INVARIANT Inv\n");
            assert_answer(
                name,
                &main,
                &cfg,
                &[("D", other)],
                JIT,
                Want::Passes(3, 3, 3),
            );
        }
    }
}

/// TLC: a fairness D states through an operator it is passed, conjoined into the SPECIFICATION of
/// the module that instantiates D, primes D's `c` and `d` apart as it does in a PROPERTY (exit 13
/// for both). `A(1) /\ d' = 2` changes `c` and so is enabled except where `c` is 1, and no step of
/// Next takes it: a fair behavior stops at 1. `c` and `d` substituted implicitly share their names
/// with the module around them, where WarpSpec read the operator's `c'` as `x'` and stopped with
/// TLC's error for a subscript the action leaves unprimed (exit 255)
#[test]
fn a_specification_reads_the_operators_an_instance_passes_to_its_fairness() {
    let d = r"VARIABLES c, d
Set(v) == c' = v
Fair(A(_)) == WF_c(A(1) /\ d' = 2)
Named == Fair(Set)
Written == Fair(LAMBDA v : c' = v)
InLet == LET G(A(_)) == SF_c(A(1) /\ d' = 2) IN G(Set)";
    for (instance, name) in [
        ("c == x\nd == x\nI == INSTANCE D", "I"),
        ("c == x\nI == INSTANCE D WITH d <- x", "I"),
        ("P(c, d) == INSTANCE D", "P(x, x)"),
        ("P(k) == INSTANCE D WITH c <- k, d <- k", "P(x)"),
    ] {
        for fair in ["Named", "Written", "InLet"] {
            let main = format!(
                "{COUNT}{instance}\nL == {name}!{fair}\nEnds == <>(x = 2)
Plain == Init /\\ [][Next]_x\nSpec == Plain /\\ {name}!{fair}"
            );
            let what = format!("{instance}: {fair}");
            let stops: &[i64] = if fair == "InLet" { &[0, 1, 2] } else { &[0] };
            for (spec, property, held) in [("Plain", "L", stops), ("Spec", "Ends", &[0, 1])] {
                let cfg =
                    format!("SPECIFICATION {spec}\nPROPERTY {property}\nCHECK_DEADLOCK FALSE\n");
                let want = Want::Live(property, held, held.len(), 3, 3);
                assert_answer(&what, &main, &cfg, &[("D", d)], JIT, want);
            }
        }
    }
}

/// TLC: the SPECIFICATION's parts are found through an instance a parameterized one encloses, whose
/// definitions TLC names with no arguments though the loader passes them the parameter, and not
/// through one applied to an argument there, which leaves no initial predicate (exit 151).
/// WarpSpec kept both whole, and read a conjunct FALSE there as an Init with no state (exit 0)
#[test]
fn a_specification_is_split_through_an_instance_in_a_parameterized_one() {
    let d = r"VARIABLE c
Start == c = 0
False == FALSE
Whole == Start /\ [][c < 2 /\ c' = c + 1]_c
Never == False /\ Whole";
    let passes = Want::Passes(3, 3, 3);
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let inner = "VARIABLE c\nJ == INSTANCE D\nWhole == J!Whole\nNever == J!Never";
    let applied = "VARIABLE c\nJ(k) == INSTANCE D WITH c <- k\nWhole == J(c)!Whole";
    for outer in ["Q(c) == INSTANCE Mid", "Q(k) == INSTANCE Mid WITH c <- k"] {
        let main = |part: &str| format!("VARIABLE x\n{outer}\nSpec == Q(x)!{part}");
        for part in ["Whole", "J!Whole"] {
            let others = [("D", d), ("Mid", inner)];
            assert_answer(part, &main(part), cfg, &others, JIT, passes);
        }
        for (middle, part, why) in [
            (inner, "Never", "trivially false because FALSE is false"),
            (
                applied,
                "Whole",
                "did not specify the initial state predicate",
            ),
        ] {
            let dir = tempfile::tempdir().expect("temp dir");
            let others = [("D", d), ("Mid", middle)];
            let (tla, cfg) = spec(dir.path(), &main(part), cfg, &others);
            for &backend in JIT {
                let (code, v) = check(&tla, &cfg, backend, &[]);
                assert_eq!((code, &v["result"]), (Some(151), &"stopped".into()), "{v}");
                let message = v["error"]["message"].as_str().expect("a message");
                assert!(message.contains(why), "{part} on {backend}: {v}");
            }
        }
    }
}

/// TLC's answer to a model of [`stateful_instances_and_scoped_values_answer_as_tlc_does`]
#[derive(Clone, Copy, Debug)]
enum FromTlc {
    /// This exit code, with counts where the search ends
    Answer(i32),
    /// Exit 150, with a message SANY's error names too
    Refused(&'static str),
}

/// A name, the modules, the cfg and TLC's answer
type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, FromTlc);

/// Parameterized instances with variables, substitutions SANY refuses and `X = [M]v` cfg values.
/// v0.4.0 refused the ones marked `Answer`, except `local`
#[test]
fn stateful_instances_and_scoped_values_answer_as_tlc_does() {
    use FromTlc::{Answer, Refused};

    let behavior = "INIT Init\nNEXT Next\n";
    let c = (
        "C",
        "EXTENDS Naturals\nVARIABLE ctr\nInit == ctr = 0\nInc == ctr < 2 /\\ ctr' = ctr + 1\nFair == WF_ctr(Inc)",
    );
    let cases: &[Case] = &[
        // the parameter stands for C's variable, which C's ENABLED primes as C's own; the
        // deadlock at 2 comes before the property
        (
            "paramvar",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\nVARIABLE x\nP(ctr) == INSTANCE C\nInit == x = 0\nNext == P(x)!Inc\nSpec == Init /\\ [][Next]_x\nLive == P(x)!Fair",
                ),
                c,
            ],
            "SPECIFICATION Spec\nPROPERTY Live\n",
            Answer(11),
        ),
        // a variable stands for a state function, never x'
        (
            "primedsub",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- x'\nInit == x = 0\nNext == P(1)!Inc",
                ),
                c,
            ],
            behavior,
            Refused("Level error in instantiating module 'C'"),
        ),
        // TLC primes ctr under C's ENABLED as a variable of its own
        (
            "enabled",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\nVARIABLE x\nP(k) == INSTANCE C WITH ctr <- k\nInit == x = 0\nNext == P(x)!Inc\nSpec == Init /\\ [][Next]_x\nLive == P(x)!Fair",
                ),
                c,
            ],
            "SPECIFICATION Spec\nPROPERTY Live\n",
            Answer(11),
        ),
        (
            "nodef",
            &[
                (
                    "Main",
                    "VARIABLE x\nI == INSTANCE N\nInit == x = I!Get\nNext == UNCHANGED x",
                ),
                ("N", "Get == 1"),
            ],
            "CONSTANT Nope = [N]v\nINIT Init\nNEXT Next\n",
            Answer(0),
        ),
        (
            "args",
            &[
                (
                    "Main",
                    "VARIABLE x\nI == INSTANCE N\nInit == x = I!Get(1)\nNext == UNCHANGED x",
                ),
                ("N", "Get(a) == a"),
            ],
            "CONSTANT Get = [N]v\nINIT Init\nNEXT Next\n",
            Answer(0),
        ),
        // TLC primes C's variables under C's ENABLED as variables of their own, where
        // substituting both by x' would make CanGo false
        (
            "enabledinv",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE D WITH c <- k, d <- k\nInit == x = 0\nNext == UNCHANGED x\nInv == P(x)!CanGo",
                ),
                (
                    "D",
                    "VARIABLES c, d\nStep == c' = 1 /\\ d' = 2\nCanGo == ENABLED Step",
                ),
            ],
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            Answer(0),
        ),
        // TLC: semantic error, x' is action-level
        (
            "viadef",
            &[
                (
                    "Main",
                    "VARIABLE x\nBad == x'\nP(k) == INSTANCE C WITH ctr <- Bad\nInit == x = 0\nNext == x' = 0 /\\ P(1)!Inc",
                ),
                c,
            ],
            behavior,
            Refused("Level error in instantiating module 'C'"),
        ),
        // TLC: semantic error, nothing substitutes C's v
        (
            "implicitvar",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE E WITH c <- k\nInit == x = P(1)!Read\nNext == UNCHANGED x",
                ),
                ("E", "VARIABLES c, v\nRead == c"),
            ],
            behavior,
            Refused("Substitution missing for symbol v"),
        ),
        // TLC: semantic error, the parameter redeclares Main's x
        (
            "shadow",
            &[
                (
                    "Main",
                    "VARIABLES x, y\nP(y) == INSTANCE C WITH ctr <- y\nInit == x = 0 /\\ y = 0\nNext == P(x)!Inc /\\ UNCHANGED y",
                ),
                c,
            ],
            behavior,
            Refused("Multiply-defined symbol 'y'"),
        ),
        // the value replaces A's LOCAL Val and not B's
        (
            "local",
            &[
                (
                    "Main",
                    "EXTENDS A, B\nVARIABLE x\nInit == x = Read\nNext == UNCHANGED x",
                ),
                ("A", "LOCAL Val == 0\nRead == Val"),
                ("B", "Val == 0"),
            ],
            "CONSTANT Val = [A]1\nINIT Init\nNEXT Next\n",
            Answer(0),
        ),
        // TLC: semantic errors even though nothing uses P
        (
            "unusedlevel",
            &[
                (
                    "Main",
                    "VARIABLE x\nBad == x'\nP(k) == INSTANCE C WITH ctr <- Bad\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Level error in instantiating module 'C'"),
        ),
        (
            "implicitlevel",
            &[
                (
                    "Main",
                    "VARIABLE x\nctr == x'\nP(k) == INSTANCE C\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Level error in instantiating module 'C'"),
        ),
        (
            "unusedmissing",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE E WITH c <- k\nInit == x = 0\nNext == UNCHANGED x",
                ),
                ("E", "VARIABLES c, v\nRead == c"),
            ],
            behavior,
            Refused("Substitution missing for symbol v"),
        ),
        (
            "dupparam",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k, k) == INSTANCE C WITH ctr <- k\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Multiply-defined symbol 'k'"),
        ),
        (
            "dupinst",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- k\nP(k, q) == INSTANCE C WITH ctr <- k\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Multiply-defined symbol 'P"),
        ),
        (
            "dupwith",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- 0, ctr <- 1\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Multiple substitutions for symbol 'ctr'"),
        ),
        (
            "badtarget",
            &[
                (
                    "Main",
                    "VARIABLE x\nI == INSTANCE C WITH nope <- x, ctr <- x\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Identifier 'nope' is not a legal target of a substitution"),
        ),
        (
            "cdot",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- (TRUE \\cdot TRUE)\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Level error in instantiating module 'C'"),
        ),
        (
            "plainparam",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- k\nP == INSTANCE C WITH ctr <- 0\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Multiply-defined symbol 'P"),
        ),
        // TLC rejects N, though Main never uses its instance of it
        (
            "nestedmissing",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE N\nInit == x = 0\nNext == UNCHANGED x",
                ),
                ("N", "INSTANCE C"),
                c,
            ],
            behavior,
            Refused(
                "module N at line 2, col 1 to line 2, col 10: Substitution missing for symbol ctr",
            ),
        ),
        (
            "arity",
            &[
                (
                    "Main",
                    "VARIABLE x\nctr(k) == k\nP(k) == INSTANCE C\nInit == x = 0\nNext == UNCHANGED x",
                ),
                c,
            ],
            behavior,
            Refused("Wrong number of arguments (0) given to operator 'ctr'"),
        ),
        // B's INSTANCE sees only B's names, not those of A, which Main also extends
        (
            "sibling",
            &[
                (
                    "Main",
                    "EXTENDS A, B\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
                ),
                ("A", "ctr == 0"),
                ("B", "I == INSTANCE C"),
                c,
            ],
            behavior,
            Refused(
                "module B at line 2, col 1 to line 2, col 15: Substitution missing for symbol ctr",
            ),
        ),
    ];
    for &(case, files, cfg, want) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        for (name, body) in files {
            let text = format!("---- MODULE {name} ----\n{body}\n====\n");
            std::fs::write(dir.path().join(format!("{name}.tla")), text).expect("write a module");
        }
        let tla = dir.path().join("Main.tla");
        let conf = dir.path().join("Main.cfg");
        std::fs::write(&conf, cfg).expect("write the cfg");
        for &backend in JIT {
            let (code, v) = check(&tla, &conf, backend, &[]);
            let at = format!("{case} on {backend}: {v}");
            match want {
                Answer(0) => {
                    assert_eq!((code, &v["result"]), (Some(0), &"ok".into()), "{at}");
                    assert_eq!(counts(&v), (1, 2, 1), "{at}");
                }
                Answer(exit) => {
                    assert_eq!(
                        (code, &v["result"]),
                        (Some(exit), &"deadlock".into()),
                        "{at}"
                    );
                    let trace = v["trace"].as_array().expect("a trace");
                    let held: Vec<&Value> = trace.iter().map(|s| &s["tla"]["x"]).collect();
                    assert_eq!(held, ["0", "1", "2"], "{at}");
                }
                Refused(why) => {
                    assert_eq!(code, Some(150), "{at}");
                    assert_eq!(v["error"]["kind"], "spec", "{at}");
                    let message = v["error"]["message"].as_str().expect("a message");
                    assert!(message.contains(why), "{at}");
                }
            }
        }
    }
}

/// Definitions without parameters read inside an ENABLED. `Pair` and its kin need two variables
/// apart, and `Clash` and its kin need two values of one
const LETS: &str = r"VARIABLES c, d
Pair == LET S == c' = 1 /\ d' = 2 IN ENABLED S
Named == LET S == c' = 1 /\ d' = 2  T == S IN ENABLED T
Deeper == LET S == c' = 1 /\ d' = 2 IN LET T == S IN ENABLED T
Twice == LET S == c' = 1 /\ d' = 2 IN ENABLED S /\ ENABLED (S /\ c = c)
Chosen == c >= 0 /\ LET S == c' = 1 /\ d' = 2 IN ENABLED S
Clash == LET S == c' = 1 IN ENABLED (S /\ c' = 2)
Taken == LET S == c' = 1  F(v) == ENABLED (S /\ c' = v) IN F(2)
Within == LET S == c' = 1  F(v) == S /\ c' = v IN ENABLED F(2)
PairAlways == LET S == c' = 1 /\ d' = 2  T == S IN []ENABLED T
ClashAlways == LET S == c' = 1 IN []ENABLED (S /\ c' = 2)";

/// TLC evaluates a LET with its definitions in the context of the LET, so an invariant's reads
/// `c'` as the substituted `x'`. It enumerates a LET of Next or of a temporal formula without
/// binding them, so each is read where it is used, apart. WarpSpec read them as an
/// invariant does everywhere, which made `Pair` false and `Clash` true in a guard of Next
#[test]
fn a_let_definition_is_read_apart_where_its_let_is_enumerated() {
    let others = [("D", LETS)];
    for (instance, name) in [
        ("I == INSTANCE D WITH c <- x, d <- x", "I"),
        (PARAM.trim_end(), "P(x)"),
    ] {
        let assert = |used: &str, next: &str, check: &str, want| {
            let main = format!("VARIABLE x\n{instance}\nInit == x = 0\nNext == {next}\n{used}");
            let what = format!("{used} with {next} through {name}");
            assert_answer(&what, &main, &format!("{STEPS}{check}"), &others, JIT, want);
        };
        let count = "x < 2 /\\ x' = x + 1";
        for (apart, enumerated, evaluated) in [
            ("Pair", true, false),
            ("Named", true, false),
            ("Deeper", true, false),
            ("Twice", true, false),
            ("Chosen", true, false),
            ("Clash", false, true),
            ("Taken", false, true),
            ("Within", false, true),
        ] {
            let guard = format!("{name}!{apart} /\\ {count}");
            let steps = if enumerated { 3 } else { 1 };
            assert("", &guard, "", Want::Passes(steps, steps, steps));
            // once the step is assigned, TLC evaluates the rest
            let after = format!("{count} /\\ {name}!{apart}");
            let steps = if evaluated { 3 } else { 1 };
            assert("", &after, "", Want::Passes(steps, steps, steps));
            let want = match evaluated {
                true => Want::Passes(3, 3, 3),
                false => Want::Breaks("Inv", 0),
            };
            let inv = format!("Inv == {name}!{apart}");
            assert(&inv, count, "INVARIANT Inv\n", want);
        }
        let always = format!("Always == {name}!PairAlways");
        let property = "PROPERTY Always\n";
        assert(&always, count, property, Want::Passes(3, 3, 3));
    }
}

/// The same definitions where the INSTANCE substitutes an expression, which TLC cannot assign:
/// in Next it reads them apart and answers, and in an invariant it raises (exit 75).
/// WarpSpec raised in both
#[test]
fn a_let_definition_over_a_substituted_expression_is_read_apart() {
    let with = "P(k) == INSTANCE D WITH c <- k + 1, d <- k";
    let others = [("D", LETS)];
    let main = format!(
        "VARIABLE x\n{with}\nInit == x = 0\nNext == P(x)!Pair /\\ x < 2 /\\ x' = x + 1
Inv == P(x)!Pair"
    );
    assert_answer("Next", &main, STEPS, &others, ALL, Want::Passes(3, 3, 3));
    for &backend in JIT {
        let dir = tempfile::tempdir().expect("temp dir");
        let cfg = format!("{STEPS}INVARIANT Inv\n");
        let (tla, cfg) = spec(dir.path(), &main, &cfg, &others);
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(75), "{backend}: {v}");
    }
}

/// TLC names a box of a PROPERTY by the operator it unfolded to reach it: the instance's own
/// name for the operator the property uses (`I!T`), and the name as written inside the instance for
/// one reached from there (`Q`). WarpSpec cut the first to `T`, and did not unfold the
/// second through an instance with parameters, nor name it where the instance takes an operator
/// that the second reads in an ENABLED. Each fails in the initial state (exit 12)
#[test]
fn a_property_an_instance_states_is_named_as_tlc_names_it() {
    let d = r"VARIABLES c, d
Box == [](c = 7)
Within == LET v == 7 IN [](c = v)
Q == c = 7
Uses == []Q
Passes == Box
Takes(a) == [](c = a)
Literal == []FALSE
Seven(v) == v = 7
Given == [](Seven(c))
Can == ENABLED (c' = 7 /\ c = 7)
Goes == []Can
Local == LET S == ENABLED (c' = 7 /\ c = 7) IN []S";
    for (instance, name, outer) in [
        ("I == INSTANCE D WITH c <- x, d <- x", "I", "I"),
        (PARAM.trim_end(), "P(x)", "P"),
        (
            "P(F(_)) == INSTANCE D WITH c <- F(x), d <- x",
            "P(LAMBDA v : v)",
            "P",
        ),
    ] {
        for (used, reported) in [
            ("Box", format!("{outer}!Box")),
            ("Within", format!("{outer}!Within")),
            ("Takes(7)", format!("{outer}!Takes")),
            ("Uses", "Q".to_owned()),
            ("Passes", "Box".to_owned()),
            ("Literal", "FALSE".to_owned()),
            ("Given", format!("{outer}!Given")),
            ("Goes", "Can".to_owned()),
            ("Local", "S".to_owned()),
        ] {
            let main = format!("{COUNT}{instance}\nProp == {name}!{used}");
            let dir = tempfile::tempdir().expect("temp dir");
            let cfg = format!("{STEPS}PROPERTY Prop\n");
            let (tla, cfg) = spec(dir.path(), &main, &cfg, &[("D", d)]);
            for &backend in JIT {
                let (code, v) = check(&tla, &cfg, backend, &[]);
                assert_eq!(code, Some(12), "{name}!{used} on {backend}: {v}");
                let at = format!("{name}!{used} on {backend}: {v}");
                assert_eq!(v["violation"]["property"], reported, "{at}");
                let trace = v["trace"].as_array().expect("a trace");
                assert_eq!(trace.len(), 1, "{at}");
                assert_eq!(trace[0]["tla"]["x"], "0", "{at}");
            }
        }
    }
}

/// TLC answers an ENABLED, WF or SF through an INSTANCE in a LET. WarpSpec refuses it on every
/// engine, as v0.4.0 did, and answers the instance's other definitions and the same ENABLED
/// through an INSTANCE the module states
#[test]
fn an_enabled_of_a_let_instance_is_refused() {
    for (global, stated, local, name, with) in [
        ("Q(k)", "Q(x)", "P(k)", "P(x)", "k"),
        ("J", "J", "I", "I", "x"),
    ] {
        let of = format!("INSTANCE D WITH c <- {with}, d <- {with}");
        let main = format!(
            "{COUNT}{global} == {of}\nInv == {stated}!CanGo
Inner == LET {local} == {of} IN {name}!CanGo
Other == LET {local} == {of} IN {name}!vars = <<x, x>>"
        );
        for supported in ["Inv", "Other"] {
            let cfg = format!("{STEPS}INVARIANT {supported}\n");
            let want = Want::Passes(3, 3, 3);
            assert_answer(local, &main, &cfg, &[("D", D)], JIT, want);
        }
        let dir = tempfile::tempdir().expect("temp dir");
        let cfg = format!("{STEPS}INVARIANT Inner\n");
        let (tla, cfg) = spec(dir.path(), &main, &cfg, &[("D", D)]);
        for &backend in JIT {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{local} on {backend}: {v}");
            assert_eq!((code, &v["result"]), (Some(1), &"stopped".into()), "{at}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}");
            assert!(v["violation"].is_null() && v["stats"].is_null(), "{at}");
        }
    }
}
