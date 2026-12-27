//! When TLC checks constant-level invariants and properties: after the constant definitions
//! and before the ASSUMEs and Init, so a false one stops the check whatever Init does, while
//! one whose evaluation fails waits for the states. Every expected answer comes from
//! tla2tools.jar.

use std::path::PathBuf;

use warpspec_interp::{ConfigError, Limits, Options, PrintPhase, Report, Stop, Verdict, check};

/// A directory under the system temp dir, removed when dropped
struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Checks the module `M` with the cfg `cfg`
fn check_spec(name: &str, body: &str, cfg: &str) -> Result<Report, Stop> {
    let dir = Scratch(std::env::temp_dir().join(format!(
        "warpspec_startup_schedule_{name}_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    )));
    let _ = std::fs::remove_dir_all(&dir.0);
    std::fs::create_dir_all(&dir.0).expect("temp dir");
    let spec = dir.0.join("M.tla");
    let cfg_path = dir.0.join("M.cfg");
    std::fs::write(&spec, format!("---- MODULE M ----\n{body}====\n")).expect("write tla");
    std::fs::write(&cfg_path, cfg).expect("write cfg");
    check(&spec, &cfg_path, &Options::default(), Limits::default())
}

const INV_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
const PROP_CFG: &str = "INIT Init\nNEXT Next\nPROPERTY Prop\n";

fn counts(r: &Report) -> (u64, u64, u64) {
    (r.stats.distinct, r.stats.generated, r.stats.depth)
}

fn startup_refusal(r: Result<Report, Stop>) -> String {
    match r {
        Err(Stop::Config(ConfigError { message, .. }) | Stop::ConstantCheck { message }) => message,
        other => panic!("a startup refusal, not {other:?}"),
    }
}

#[test]
fn a_failing_constant_invariant_waits_for_a_state() {
    let body = |init: &str| {
        format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == {init}\nNext == x' = x\n\
             Inv == CHOOSE n \\in {{}} : TRUE\n"
        )
    };
    // tla2tools.jar exits 0 with no states: with no initial state, the invariant whose
    // evaluation fails is never evaluated
    let r = check_spec("empty_init", &body("x \\in {}"), INV_CFG).expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (0, 0, 0));

    // tla2tools.jar exits 75 on the one initial state, with 1 generated and 1 distinct
    let r = check_spec("one_state", &body("x = 0"), INV_CFG).expect("checks");
    match &r.verdict {
        Verdict::InvariantError {
            invariant, message, ..
        } => {
            assert_eq!(invariant, "Inv");
            assert!(message.contains("no element of S satisfied P"), "{message}");
        }
        other => panic!("an invariant error, not {other:?}"),
    }
    assert_eq!(counts(&r), (1, 1, 1));
}

#[test]
fn a_false_constant_function_set_check_stops_before_init() {
    // tla2tools.jar exits 151 with "The invariant of Inv is equal to FALSE" for each,
    // even when Init would fail with a division by zero
    for (name, extends, init, inv) in [
        ("fn_ctor", "Naturals", "x = 0", "{[i \\in {1} |-> 1]} = {}"),
        ("fn_colon", "Naturals, TLC", "x = 0", "{(1 :> 1)} = {}"),
        (
            "bad_init",
            "Naturals",
            "x = 1 \\div 0",
            "{[i \\in {1} |-> 1]} = {}",
        ),
    ] {
        let body = format!(
            "EXTENDS {extends}\nVARIABLE x\nInit == {init}\nNext == x' = x\nInv == {inv}\n"
        );
        assert_eq!(
            startup_refusal(check_spec(name, &body, INV_CFG)),
            "The invariant of Inv is equal to FALSE",
            "{name}"
        );
    }
    // the control: a true constant check lets the search run (tla2tools.jar: exit 0, 1/2)
    let body = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n\
                Inv == {[i \\in {1} |-> 1]} # {}\n";
    let r = check_spec("fn_true", body, INV_CFG).expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
}

#[test]
fn an_unused_operator_argument_adds_no_level() {
    let body = |op: &str, prop: &str| {
        format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
             Op(P(_)) == {op}\nL(v) == x = v\nProp == {prop}\n"
        )
    };
    // tla2tools.jar exits 0 with 2 distinct and 3 generated states: Op(L) is constant, as
    // Op ignores P, so the leads-to is a temporal property TLC checks
    for (name, prop) in [
        ("unused_arg", "Op(L) ~> []<><<x' # x>>_x"),
        ("inlined", "FALSE ~> []<><<x' # x>>_x"),
    ] {
        let r = check_spec(name, &body("FALSE", prop), PROP_CFG).expect("checks");
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(counts(&r), (2, 3, 2), "{name}");
    }

    // tla2tools.jar exits 151: Op(L) alone is a constant FALSE property
    assert_eq!(
        startup_refusal(check_spec("constant", &body("FALSE", "Op(L)"), PROP_CFG)),
        "The property of Prop is equal to FALSE"
    );

    // the control: an operator that applies P takes P's level, so tla2tools.jar exits 255
    // with "Temporal formulas containing actions must be of forms <>[]A or []<>A."
    match check_spec(
        "used_arg",
        &body("P(1)", "Op(L) ~> []<><<x' # x>>_x"),
        PROP_CFG,
    ) {
        Ok(Report {
            verdict: Verdict::TemporalError { property, .. },
            ..
        }) => assert_eq!(property, "Prop"),
        other => panic!("a temporal formula error, not {other:?}"),
    }
}

#[test]
fn a_constant_property_is_judged_after_operator_expansion() {
    let body = |prop: &str| {
        format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n\
             Never(v) == FALSE\nProp == {prop}\n"
        )
    };
    // tla2tools.jar exits 151 for both: Never(x) expands to the constant FALSE, which TLC
    // reports as a trivially false spec, while a written FALSE is a false property
    assert_eq!(
        startup_refusal(check_spec("expanded", &body("Never(x)"), PROP_CFG)),
        "The spec is trivially false because FALSE is false."
    );
    assert_eq!(
        startup_refusal(check_spec("written", &body("FALSE"), PROP_CFG)),
        "The property of Prop is equal to FALSE"
    );
    // the control: a state-level property holds on the one state (tla2tools.jar: exit 0)
    let r = check_spec("state_level", &body("x = 0"), PROP_CFG).expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
}

#[test]
fn startup_runs_definitions_then_checks_then_assumes() {
    // tla2tools.jar prints "def", "inv", "def2", "assume" and exits 0 with 2/3: the
    // constant definitions run in module order, the constant invariant among them, and
    // the ASSUMEs after
    let body = "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
                D == PrintT(\"def\")\nASSUME PrintT(\"assume\")\nInv == PrintT(\"inv\")\n\
                E == PrintT(\"def2\")\n";
    let r = check_spec("print_order", body, INV_CFG).expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (2, 3, 2));
    assert_eq!(
        r.prints.in_phase(PrintPhase::Constants),
        [["\"def\""], ["\"inv\""], ["\"def2\""]]
    );
    assert_eq!(r.prints.in_phase(PrintPhase::Assumptions), [["\"assume\""]]);
    assert_eq!(r.prints.len(), 4);

    // tla2tools.jar exits 151 on the false invariant before it reaches the false ASSUME
    let body = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
                ASSUME FALSE\nInv == FALSE\n";
    assert_eq!(
        startup_refusal(check_spec("assume_after", body, INV_CFG)),
        "The invariant of Inv is equal to FALSE"
    );
    // the control: with no constant check, the false ASSUME stops it (tla2tools.jar: exit 10)
    let r = check_spec("assume_only", body, "INIT Init\nNEXT Next\n").expect("checks");
    assert!(
        matches!(r.verdict, Verdict::Assumption { .. }),
        "{:?}",
        r.verdict
    );
}
