//! `TLCEval(e)` where TLC takes `e` for a constant: SANY levels a call by the operator's TLA+
//! definition, and `Naturals` defines `a*b` as `TRUE`, so `2*x` is a constant to it. Where
//! TLC's context binds no name either, it computes `e` once for the run and without a state,
//! so it fails to find `x`. Everywhere else it computes `e` in each state

use crate::harness::AUTO_COLD;
use crate::startup_checks::assert_unsupported;
use crate::support::{Ends, check, every_run_ends, tlc, write_module, write_spec};

const UNDEFINED: &str = "In evaluation, the identifier x is either undefined or not an operator.";
const DECLINE: &str = "TLC computes a TLCEval of the check once and without a state, as SANY takes \
     its argument for a constant although it reads the state or the run";
const HIDDEN: &str = "unsupported feature: a TLCEval override that can hide a state read from SANY";

/// A module over `x` alternating between 1 and 2, whose Inv is `inv` after the definitions
/// `defs`
fn alternating(defs: &str, inv: &str) -> String {
    format!(
        "EXTENDS Naturals, Sequences, TLC, TLCExt\nVARIABLE x\nInit == x \\in {{1, 2}}\nNext == x' = 3 - x\n{defs}\nInv == {inv}"
    )
}

const INV: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// What TLC answers: it passes having printed `prints`, or fails to find `x`
#[derive(Clone, Copy, Debug)]
enum Answer<'a> {
    Passes(&'a [&'a str]),
    Undefined,
}

/// Which compiled backends answer: TLC evaluates each `TLCEval` of the check in its state, or
/// one the compiler cannot tell apart from a constant's
#[derive(Clone, Copy, Debug)]
enum Compiled<'a> {
    Answers,
    /// Declines, having shown what startup printed
    Declines(&'a [&'a str]),
    /// Declines a call the compilers lower only where no definition holds it
    Hidden,
}

fn assert_answer(what: &str, module: &str, cfg: &str, want: Answer<'_>, compiled: Compiled<'_>) {
    let dir = tempfile::tempdir().expect("temp dir");
    write_module(dir.path(), "M", module);
    write_module(
        dir.path(),
        "Other",
        "EXTENDS Naturals, TLC\nVARIABLE x\nD == TLCEval(2*x) = 2*x",
    );
    std::fs::write(dir.path().join("M.cfg"), cfg).expect("write the config");
    let forced: &[&str] = match compiled {
        Compiled::Answers => &["jit", "rustc"],
        Compiled::Declines(_) | Compiled::Hidden => &[],
    };
    for backend in ["interp", AUTO_COLD]
        .into_iter()
        .chain(crate::harness::active_backends(forced))
    {
        let (code, text) = tlc(dir.path(), backend, &["-deadlock", "M"]);
        let at = format!("{what} on {backend}: {text}");
        match want {
            Answer::Passes(prints) => {
                assert_eq!(code, Some(0), "{at}");
                let printed: Vec<_> = text
                    .lines()
                    .filter(|l| l.starts_with('"') || l.parse::<u64>().is_ok())
                    .collect();
                assert_eq!(printed, prints, "{at}");
                assert!(text.contains("2 distinct states found"), "{at}");
            }
            Answer::Undefined => {
                assert_eq!(code, Some(75), "{at}");
                assert!(text.contains(UNDEFINED), "{at}");
            }
        }
    }
    let (reason, startup): (_, &[&str]) = match compiled {
        Compiled::Answers => return,
        Compiled::Declines(startup) => (DECLINE, startup),
        Compiled::Hidden => (HIDDEN, &[]),
    };
    let module = format!("---- MODULE M ----\n{module}\n====\n");
    let (p, c) = write_spec(dir.path(), "M", &module, cfg);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &[]);
        assert_unsupported(code, &v, reason, startup);
    }
}

/// TLC evaluates the argument with an empty state wherever its context binds nothing: in an
/// invariant, through definitions, through the first definition of a LET, under a LET
/// of operators with parameters alone, and in the operand of `/\` in Init and Next
#[test]
fn a_constant_to_sany_that_reads_the_state_has_no_state() {
    let d = "D == TLCEval(2*x)\nE == D";
    for (what, defs, inv) in [
        ("an invariant", "", "TLCEval(2*x) = 2*x"),
        ("a tuple", "", "TLCEval(<<2*x>>) = <<2*x>>"),
        (
            "bound within the argument",
            "",
            r"TLCEval({i \in 1..3 : i*x = 2}) # {}",
        ),
        ("Print's first argument", "", "TLCEval(Print(x, 1)) = 1"),
        ("a factor on the left", "", "TLCEval(x * 2) = 2*x"),
        ("an IF's guard", "", "TLCEval(IF x*2 = 2 THEN 1 ELSE 2) > 0"),
        ("PrintT", "", "TLCEval(PrintT(x))"),
        ("Assert's message", "", "TLCEval(Assert(TRUE, x))"),
        ("TLCSet's value", "", "TLCEval(TLCSet(1, x))"),
        ("TLCGet's index", "", "TLCEval(TLCGet(x)) = 0"),
        ("TLCFP", "", "TLCEval(TLCFP(x)) = TLCFP(x)"),
        ("definitions", d, "E = 2*x"),
        (
            "an operator's argument",
            "D == TLCEval(2*x)\nF(a) == a",
            "F(D) = 2*x",
        ),
        (
            "a LET's first definition",
            "",
            "LET z == TLCEval(2*x) IN z = 2*x",
        ),
        (
            "a LET's operator",
            "",
            "LET F(q) == 2*q IN TLCEval(F(x)) = 2*x",
        ),
        (
            "a LET's operator over the state",
            "",
            "LET F(q) == 2*x IN TLCEval(F(1)) = 2*x",
        ),
        (
            "a set of a LET's operator",
            "",
            "LET F(q) == q*q IN TLCEval({F(x)}) # {}",
        ),
        (
            "nested LETs of operators",
            "",
            "LET F(q) == 2*q IN LET G(r) == F(r) IN TLCEval(G(x)) = 2*x",
        ),
        (
            "a LET in a LET's operator",
            "",
            "LET F(q) == LET h == 2*q IN h IN TLCEval(F(x)) = 2*x",
        ),
        (
            "a LET's first value after an operator",
            "",
            "LET F(q) == 2*q z == TLCEval(F(x)) IN z = 2*x",
        ),
        (
            "a LET's operator in an ENABLED",
            "",
            "ENABLED (LET F(q) == 2*q IN x' = TLCEval(F(x)))",
        ),
        ("an ENABLED", "", "ENABLED (x' = TLCEval(2*x))"),
    ] {
        let module = alternating(defs, inv);
        assert_answer(
            what,
            &module,
            INV,
            Answer::Undefined,
            Compiled::Declines(&[]),
        );
    }
    let steps = "INIT Init\nNEXT Next\n";
    for (what, init, next) in [
        ("Init", r"x = 1 /\ TLCEval(2*x) = 2", "x' = x"),
        ("Next", "x = 1", "x' = TLCEval(2*x) - 1"),
        (
            "a LET Next walks",
            "x = 1",
            r"LET y == 1 IN x' = y /\ TLCEval(2*x) = 2",
        ),
        (
            "Assert's message in Next",
            "x = 1",
            r"TLCEval(Assert(TRUE, x)) /\ x' = x",
        ),
        (
            "an assigned Next",
            "x = 1",
            r"x' = x /\ LET F(q) == 2*q IN TLCEval(F(x)) = 2",
        ),
    ] {
        let module = format!("EXTENDS Naturals, TLC\nVARIABLE x\nInit == {init}\nNext == {next}");
        assert_answer(
            what,
            &module,
            steps,
            Answer::Undefined,
            Compiled::Declines(&[]),
        );
    }
    let base = |formula: &str| format!("{}\nP == {formula}", alternating(d, "TRUE"));
    for (what, cfg, formula) in [
        ("a constraint", "CONSTRAINT P\n", "TLCEval(2*x) > 0"),
        ("a VIEW", "VIEW P\n", "TLCEval(2*x)"),
        ("[]P", "PROPERTY P\n", "[](D > 0)"),
        ("<>P", "PROPERTY P\n", "<>(TLCEval(2*x) = 2)"),
        (
            "a LET of a property",
            "PROPERTY P\n",
            "LET y == 1 IN <>(D > 0)",
        ),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\n{cfg}");
        let module = base(formula);
        assert_answer(
            what,
            &module,
            &cfg,
            Answer::Undefined,
            Compiled::Declines(&[]),
        );
    }
}

/// A bound name, a parameter, an INSTANCE's substitution or an earlier definition of a LET in
/// TLC's context, also around the definition that holds the call, has TLC evaluate the
/// argument in the state. So does an argument SANY levels above constant
#[test]
fn a_bound_name_in_context_keeps_the_state() {
    for (what, defs, inv) in [
        ("a state-level argument", "", "TLCEval(x + 2) = x + 2"),
        ("a sum with one", "", "TLCEval(2*x + x) = 3*x"),
        ("a constant", "", "TLCEval(2*3) = 6"),
        ("a remainder", "", "TLCEval(x % 2) = x % 2"),
        ("a sequence", "", "TLCEval(Append(<<>>, x)) = <<x>>"),
        (
            "a LET's operator above constant",
            "",
            "LET F(q) == q + q IN TLCEval(F(x)) = 2*x",
        ),
        ("a quantifier", "", r"\A i \in {1} : TLCEval(2*x) = 2*x"),
        (
            "a function's entry",
            "",
            r"[i \in {1} |-> TLCEval(2*x)][1] = 2*x",
        ),
    ] {
        let module = alternating(defs, inv);
        assert_answer(what, &module, INV, Answer::Passes(&[]), Compiled::Answers);
    }
    // the compilers do not tell a LET an expression evaluates from one an action walks
    for (what, inv) in [
        ("a LET around it", "LET z == 1 IN TLCEval(2*x) = 2*x"),
        (
            "a LET's value as a factor",
            "LET a == 2 IN TLCEval(a*x) = 2*x",
        ),
        (
            "a LET of an operator and a value",
            "LET F(q) == 2*q z == 1 IN TLCEval(F(x)) = 2*x",
        ),
        (
            "a LET's second definition",
            "LET y == 1 z == TLCEval(2*x) IN z = 2*x",
        ),
    ] {
        let module = alternating("", inv);
        assert_answer(
            what,
            &module,
            INV,
            Answer::Passes(&[]),
            Compiled::Declines(&[]),
        );
    }
    let d = "D == TLCEval(2*x) = 2*x\nF(a) == D";
    for (what, defs, inv) in [
        (
            "within a LET's operator",
            "",
            "LET F(q) == TLCEval(2*x) IN F(1) = 2*x",
        ),
        ("a definition a quantifier calls", d, r"\A i \in {1} : D"),
        ("a definition an operator calls", d, "F(1)"),
        ("an instance", "I == INSTANCE Other", "I!D"),
    ] {
        let module = alternating(defs, inv);
        assert_answer(what, &module, INV, Answer::Passes(&[]), Compiled::Hidden);
    }
}

/// Definitions that call each other reach the same `TLCEval`, whichever comes first: a bound
/// name around any of them keeps the state, and with none TLC computes it without one
#[test]
fn definitions_that_call_each_other_reach_the_same_tlc_eval() {
    let pair = [
        "A == IF x = 0 THEN B ELSE TLCEval(2*x) = 2*x",
        "B == IF x = 0 THEN TRUE ELSE A",
    ];
    let three = [
        "A == IF x = 0 THEN B ELSE TRUE",
        "B == IF x = 0 THEN C ELSE A",
        "C == IF x > 0 THEN TLCEval(2*x) = 2*x ELSE A",
    ];
    let [a, b] = pair;
    let [c, d, e] = three;
    for (names, defs, calls) in [
        ("A, B", vec![a, b], &["A", "B"][..]),
        ("B, A", vec![b, a], &["A", "B"]),
        ("A, B, C", vec![c, d, e], &["C"]),
        ("C, B, A", vec![e, d, c], &["C"]),
        ("B, C, A", vec![d, e, c], &["C"]),
    ] {
        let defs = format!("RECURSIVE {names}\n{}", defs.join("\n"));
        for call in calls {
            let what = format!("{call} of {names}");
            let bound = alternating(&defs, &format!(r"\A q \in {{1}} : {call}"));
            assert_answer(
                &format!("{what} under a quantifier"),
                &bound,
                INV,
                Answer::Passes(&[]),
                Compiled::Hidden,
            );
            let unbound = alternating(&defs, call);
            assert_answer(
                &what,
                &unbound,
                INV,
                Answer::Undefined,
                Compiled::Declines(&[]),
            );
        }
    }
}

/// TLC keeps the value it computed for the rest of the run, so the argument's effects happen
/// once and a register is read once, but evaluates one in a bound context anew
#[test]
fn a_constant_to_sany_is_computed_once() {
    let twice = |e: &str| format!(r"PrintT({e}) /\ \A i \in {{1}} : PrintT({e})");
    for (what, inv, prints, startup) in [
        (
            "a print",
            r#"TLCEval(PrintT("p"))"#.to_owned(),
            &["\"p\""][..],
            &["\"p\""][..],
        ),
        (
            "a counter",
            twice(r#"TLCEval(TLCGet("distinct"))"#),
            &["1", "1", "1", "2"][..],
            &[][..],
        ),
        (
            "writes",
            r"TLCEval(TLCSet(1, 5)) /\ TLCSet(1, 7) /\ TLCEval(TLCSet(1, 9)) /\ PrintT(TLCGet(1))"
                .to_owned(),
            &["9", "7"][..],
            &[][..],
        ),
    ] {
        let module = alternating("", &inv);
        assert_answer(
            what,
            &module,
            INV,
            Answer::Passes(prints),
            Compiled::Declines(startup),
        );
    }
}

/// `TLCEval` lists a powerset, and a union of two listed sets gives a member of both once,
/// while a union with a set TLC keeps lazily gives each side's members
#[test]
fn a_union_of_sets_it_lists_gives_each_member_once() {
    let (lazy, listed) = ("(SUBSET {1,2})", "TLCEval(SUBSET {1,2})");
    let ends = |generated| Ends::Passes(4, generated, 2);
    for (what, set, want, refused) in [
        ("two listed", [listed, listed], ends(17), None),
        ("one listed", [lazy, listed], ends(33), None),
        ("none listed", [lazy, lazy], ends(33), None),
    ] {
        let [a, b] = set;
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = {{}}\n\
             Next == x' \\in ({a} \\cup {b})\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        every_run_ends(what, (&tla, cfg, &[]), want, refused);
    }
}

/// TLC builds every entry of a function over the sets `TLCEval` lists when `DOMAIN` asks for
/// it, and none of one over a powerset it keeps lazily
#[test]
fn a_function_over_sets_it_lists_fails_where_an_entry_fails() {
    for (set, listed) in [
        ("TLCEval(SUBSET {x})", true),
        (r"TLCEval({w \in SUBSET {x} : TRUE})", true),
        ("SUBSET {x}", false),
        (r"{w \in SUBSET {x} : TRUE}", false),
    ] {
        let domain = format!(r"DOMAIN [z \in {set} |-> 1 \div Cardinality(z)] # {{}}");
        let head =
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\n";
        for (what, kind, defs, cfg) in [
            (
                "an invariant",
                "evaluation",
                format!("Next == x = 0 /\\ x' = 1\nInv == {domain}"),
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            ),
            (
                "a guard",
                "next_evaluation",
                format!("Next == x = 0 /\\ {domain} /\\ x' = 1"),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            ),
        ] {
            let what = format!("{set} in {what}");
            let tla = format!("{head}{defs}\n====\n");
            let raised = Ends::Fails {
                code: 75,
                kind,
                counts: (1, 1, 1),
            };
            let (want, refused) = match (listed, kind) {
                // a forced backend traps here, and the interpreter then finds TLC's error in
                // the initial states
                (true, "evaluation") => (raised, None),
                (true, _) => (raised, Some("runner")),
                (false, _) => (Ends::Passes(2, 2, 2), None),
            };
            every_run_ends(&what, (&tla, cfg, &[]), want, refused);
        }
    }
}
