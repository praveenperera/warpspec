//! An ENABLED stated in an instantiated module, or implied there by a WF or SF, primes that
//! module's own variables, apart from what the INSTANCE substitutes for them: TLC finds
//! `ENABLED (a' = 1 /\ b' = 2)` true through `INSTANCE C WITH a <- x, b <- x`, and
//! `ENABLED (UNCHANGED a)` true through `a <- x + 1`, while an unprimed `a` still reads the
//! substitution in the current state. Tier 0 refused every such instance, and accepted one
//! that substitutes a constant for a variable implicitly, where it primed the constant and
//! found `ENABLED (e' = 1)` false. Each case is checked on the interpreter, a cold default
//! check, the JIT and the rustc runner, and the compiled ones under `--compact` and
//! `--spill` too, with TLC's verdict (TLC 2026.11.28)

use serde_json::Value;

use crate::harness::{AUTO_COLD, counts};
use crate::support::{self, check, modes, write_spec};

/// An instantiated module whose ENABLEDs TLC takes over `a` and `b`, with `y` left to the
/// instantiating module's `y`
const C: &str = "---- MODULE C ----
EXTENDS Naturals
VARIABLES a, b, y
Step == a' = 1 /\\ b' = 2
Stay == UNCHANGED a /\\ b' = b + 1
CanStep == ENABLED Step
CanStay == ENABLED Stay
LetGo == ENABLED (LET s == a' = a /\\ b' = b + 1 IN s)
Mixed == ENABLED (y' = 1 /\\ a' = 2 /\\ b' = 3)
====
";

/// The innermost of two nested instances
const INNER: &str = "---- MODULE Inner ----
VARIABLES c, d
Step == c' = 1 /\\ d' = 2
CanGo == ENABLED Step
====
";

/// An instance that makes Inner's two variables its one `w`: its own ENABLED primes `w` and
/// `z` apart, but not Inner's, which J substitutes by `w`
const MID: &str = "---- MODULE Mid ----
VARIABLES w, z
J == INSTANCE Inner WITH c <- w, d <- w
NestedGo == ENABLED J!Step
DeepGo == J!CanGo
OwnGo == ENABLED (w' = 1 /\\ z' = 2)
KeepGo == ENABLED (UNCHANGED <<w, z>> /\\ J!Step)
====
";

/// A module stating fairness over its own variables
const FAIR: &str = "---- MODULE Fair ----
EXTENDS Naturals
VARIABLES a, b
vars == <<a, b>>
Step == a' = a + 1 /\\ b' = b
Weak == WF_vars(Step)
Strong == SF_vars(Step)
====
";

/// A module whose variable `e` an instance substitutes implicitly by the constant `e`
const K: &str = "---- MODULE K ----
CONSTANT Nat
VARIABLE e
KGo == ENABLED (e' = 1)
KNat == e \\in Nat
====
";

/// What TLC answers
#[derive(Clone, Copy, Debug)]
enum Tlc {
    /// Exit 0 with distinct, generated states and depth
    Passes(u64, u64, u64),
    /// [`Tlc::Passes`] by the interpreter, where compiled search refuses the spec
    Interpreted(u64, u64, u64),
    /// Exit 13 for the named temporal PROPERTY, and with liveness skipped exit 0 with
    /// distinct and generated states
    Live(&'static str, u64, u64),
}

/// Checks module `M`, `tla` with `cfg` beside `others`, on every backend and storage mode
fn assert_tlc(what: &str, tla: &str, cfg: &str, others: &[(&str, &str)], want: Tlc) {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, text) in others {
        std::fs::write(dir.path().join(format!("{name}.tla")), text).expect("write a module");
    }
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let runs = match backend {
            "jit" | "rustc" => modes(dir.path(), backend).to_vec(),
            // tier 0 runs no compact or spilled search
            _ => vec![Vec::new()],
        };
        for extra in runs {
            let skipped = extra.iter().any(|a| a == "--skip-liveness");
            let (code, v) = check(&spec, &conf, backend, &extra);
            let at = format!("{what} on {backend} {extra:?}");
            if matches!((want, backend), (Tlc::Interpreted(..), "jit" | "rustc")) {
                support::assert_report(&at, code, v, &support::Tlc::Unsupported);
                continue;
            }
            assert_report(&at, code, &v, want, skipped);
        }
    }
}

fn assert_report(at: &str, code: Option<i32>, v: &Value, want: Tlc, skipped: bool) {
    match want {
        Tlc::Passes(distinct, generated, depth) | Tlc::Interpreted(distinct, generated, depth) => {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (distinct, generated, depth), "{at}: {v}");
        }
        Tlc::Live(_, distinct, generated) if skipped => {
            assert_eq!(code, Some(0), "{at}: {v}");
            let (d, g, _) = counts(v);
            assert_eq!((d, g), (distinct, generated), "{at}: {v}");
        }
        Tlc::Live(property, ..) => {
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], property, "{at}: {v}");
        }
    }
}

/// TLC: through `a <- x, b <- x` and `a <- x + 1, b <- x * 2` alike, `Step`, `Stay`, the
/// LET in `LetGo` and `Mixed`, which assigns the instantiating module's `y` beside them, are
/// enabled in C's ENABLED, while `ENABLED Merge!Step`, stated outside C, primes `x` and
/// is not (exit 0, 3 distinct, 4 generated, depth 3)
#[test]
fn an_instance_primes_its_own_variables_apart_from_their_substitutions() {
    let tla = "---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
Merge == INSTANCE C WITH a <- x, b <- x
Expr == INSTANCE C WITH a <- x + 1, b <- x * 2
Init == x = 0 /\\ y = 0
Next == x' = (x + 1) % 3 /\\ y' = y
Inv == /\\ Merge!CanStep
       /\\ Merge!CanStay
       /\\ Merge!LetGo
       /\\ Merge!Mixed
       /\\ Expr!CanStep
       /\\ Expr!CanStay
       /\\ Expr!LetGo
       /\\ Expr!Mixed
       /\\ ~ENABLED Merge!Step
       /\\ ~ENABLED Merge!Stay
====
";
    assert_tlc(
        "merging and expression substitutions",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[("C", C)],
        Tlc::Passes(3, 4, 3),
    );
}

/// TLC: `I!CanStay` guards Next and holds on every state, as `UNCHANGED a` assigns C's own
/// `a` the value of `x % 2`, so Next counts 0 to 3 and never takes the step to 10 (exit 0,
/// 4 distinct, 5 generated, depth 4). Compiled search has no such guard as an action's entry
#[test]
fn an_instance_enabled_guarding_next_counts_its_states() {
    let tla = "---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE C WITH a <- x % 2, b <- x \\div 2
Init == x = 0 /\\ y = 0
Next == /\\ y' = y
        /\\ \\/ I!CanStay /\\ x' = (x + 1) % 4
           \\/ ~I!CanStay /\\ x' = 10
====
";
    assert_tlc(
        "an ENABLED guard",
        tla,
        "INIT Init\nNEXT Next\n",
        &[("C", C)],
        Tlc::Interpreted(4, 5, 4),
    );
}

/// TLC: through `K == INSTANCE Mid WITH w <- x + 1, z <- x + 1`, Mid's own ENABLED primes
/// `w` and `z` apart, but J's `c` and `d`, which J makes `w`, it primes as one, so
/// `NestedGo` and `KeepGo` are false; Inner's ENABLED, reached as `J!CanGo`, primes `c` and
/// `d` apart, so `DeepGo` is true (exit 0, 2 distinct, 3 generated, depth 2)
#[test]
fn nested_instances_prime_apart_the_variables_of_the_module_stating_the_enabled() {
    let tla = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
K == INSTANCE Mid WITH w <- x + 1, z <- x + 1
Init == x = 0
Next == x' = 1 - x
Inv == /\\ ~K!NestedGo
       /\\ K!DeepGo
       /\\ K!OwnGo
       /\\ ~K!KeepGo
====
";
    assert_tlc(
        "nested instances",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[("Mid", MID), ("Inner", INNER)],
        Tlc::Passes(2, 3, 2),
    );
}

/// TLC: a variable substituted implicitly by a constant (`e`) or a definition (`a == x + 1`)
/// of the same name, and those of a bare INSTANCE, are primed apart too, beside a variable
/// substituted implicitly by the variable `y`, which stays the instantiating module's (exit
/// 0, 2 distinct, 3 generated, depth 2)
#[test]
fn implicit_and_bare_substitutions_are_primed_apart() {
    let tla = "---- MODULE M ----
EXTENDS Naturals
CONSTANT e
VARIABLES x, y
a == x + 1
E == INSTANCE K
I == INSTANCE C WITH b <- x
INSTANCE C WITH a <- y, b <- y
Init == x = 0 /\\ y = 0
Next == x' = 1 - x /\\ y' = y
Inv == /\\ E!KGo
       /\\ E!KNat
       /\\ I!CanStep
       /\\ I!CanStay
       /\\ CanStep
       /\\ Mixed
====
";
    assert_tlc(
        "implicit and bare substitutions",
        tla,
        "CONSTANT e = 0\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[("C", C), ("K", K)],
        Tlc::Passes(2, 3, 2),
    );
}

/// With no WITH, an instance's variable `e` stands for the caller's own `e`: its variable, or
/// its constant, which an ENABLED primes apart. An `e` the cfg replaces in a module beside them
/// changes neither (TLC: exit 0, 2 distinct, 3 generated, depth 2)
#[test]
fn an_implicitly_substituted_variable_reads_the_callers_own() {
    let copy = "---- MODULE K ----
EXTENDS Naturals
VARIABLES x, e
Go == ENABLED (x' = 5 /\\ e' = 7)
See == x < 2 /\\ e = 0
Step == x' = 1 - x /\\ e' = e
====
";
    let beside = "---- MODULE L ----
e == 3
Three == e
====
";
    let constant = "CONSTANT e
VARIABLE x
Init == x = 0
Next == x' = 1 - x";
    let variable = "VARIABLES x, e
O == INSTANCE L
Four == 4
Init == x = 0 /\\ e = 0
Next == x' = 1 - x /\\ e' = e
ASSUME O!Three \\in 3..4";
    for (what, caller, bound) in [
        ("a constant", constant, "CONSTANT e = 0\n"),
        ("a variable", variable, ""),
        (
            "a variable beside a replaced definition",
            variable,
            "CONSTANT e <- [L]Four\n",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----
EXTENDS Naturals
{caller}
E == INSTANCE K
Inv == E!Go /\\ E!See
Steps == [][E!Step]_x
====
"
        );
        let cfg = format!("{bound}INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Steps\n");
        let others = [("K", copy), ("L", beside)];
        assert_tlc(what, &tla, &cfg, &others, Tlc::Passes(2, 3, 2));
    }
}

const FAIRNESS: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE Fair WITH a <- x * 2, b <- x * 2
Init == x = 0
Next == UNCHANGED x
Spec == Init /\\ [][Next]_x
WeakSpec == Spec /\\ I!Weak
StrongSpec == Spec /\\ I!Strong
Weak == I!Weak
Strong == I!Strong
Never == <>(x = 1)
====
";

/// TLC: Fair's WF and SF imply an ENABLED over its own `a` and `b`, where `Step` is always
/// enabled, though no step of x takes it, so as a PROPERTY each is violated by stuttering
/// (exit 13), and as the SPECIFICATION's fairness each excludes every behavior, so
/// `<>(x = 1)` holds (exit 0); 1 distinct, 2 generated either way
#[test]
fn fairness_an_instance_states_primes_its_own_variables_apart() {
    let cases = [
        ("WF as a PROPERTY", "Spec", "Weak", Tlc::Live("Weak", 1, 2)),
        (
            "SF as a PROPERTY",
            "Spec",
            "Strong",
            Tlc::Live("Strong", 1, 2),
        ),
        ("WF as fairness", "WeakSpec", "Never", Tlc::Passes(1, 2, 1)),
        (
            "SF as fairness",
            "StrongSpec",
            "Never",
            Tlc::Passes(1, 2, 1),
        ),
    ];
    for (what, spec, property, want) in cases {
        let cfg = format!("SPECIFICATION {spec}\nPROPERTY {property}\n");
        assert_tlc(what, FAIRNESS, &cfg, &[("Fair", FAIR)], want);
    }
}

/// TLC: an ENABLED inside an action whose own ENABLED weak fairness asks starts from no
/// assigned variable, so `Shut` may assign `x` again though `Move` has assigned it. `Done`
/// holds where both actions are fair (exit 0, 6 distinct, 6 generated, depth 6), and fails
/// where `Move` is not (exit 13)
#[test]
fn an_enabled_inside_a_fair_action_forgets_what_the_action_assigned() {
    let tla = "---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
Open == y = 0 /\\ y' = 1 /\\ x' = x
Shut == ENABLED (y = 0 /\\ x' = 9 /\\ y' = 7)
Move == x < 2 /\\ x' = x + 1 /\\ ~Shut /\\ ~ENABLED Open /\\ y' = 0
Next == Open \\/ Move
Fair == Init /\\ [][Next]_vars /\\ WF_vars(Open) /\\ WF_vars(Move)
Half == Init /\\ [][Next]_vars /\\ WF_vars(Open)
Done == <>(x = 2)
====
";
    for (spec, want) in [
        ("Fair", Tlc::Passes(6, 6, 6)),
        ("Half", Tlc::Live("Done", 6, 6)),
    ] {
        assert_tlc(
            &format!("a nested ENABLED under {spec}"),
            tla,
            &format!("SPECIFICATION {spec}\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n"),
            &[],
            want,
        );
    }
}
