//! How the liveness pass stages its atoms: an error TLC raises evaluating a fairness
//! condition's subscript is an error wherever the guards and checks before it hold, never a
//! false ENABLED; `ENABLED <<A>>_v` compares v after each witness of A, one a loop over an
//! interned set finds included, and a variable of v the witness leaves unassigned is TLC's
//! error; and an operator called within its own argument is no
//! recursion, so its level is the level of what it returns

use crate::harness::{AUTO_COLD, SelectCpu, counts, json, repo, run};
use crate::support::{
    BACKENDS, Run, arg, assert_refused, check_every_run, left_to_interpreter, stop_totals,
    write_spec,
};

/// The first action of the composition leaves y unassigned, so comparing the subscript
/// <<x, y>> in the state between the two actions reads an undefined y
const MISSING: &str = r"---- MODULE FairMissing ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = 0
A == x' = x + 1
B == x' = 1
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(A \cdot B)
Holds == <>(x = 0)
Fails == <>(x = 1)
====
";

/// TLC stops with its error evaluating the fairness condition on the initial state (exit
/// 255), whether the PROPERTY holds or not, and so does warpspec, where `x + 1`, which
/// --tlc-ints checks for overflow, once let it drop the branch and pass or report a violation
#[test]
fn an_error_in_a_fairness_subscript_stops_the_run() {
    use super::temporal_shape::{Expected, check_temporal_case};
    for (condition, expected) in [("x > 5", Expected::Pass), ("x < 2", Expected::WitnessError)] {
        check_temporal_case(
            &format!(r"[]<>(x >= 0) /\ WF_(<<10, 20>>[x + 3])({condition})"),
            "",
            expected,
        );
    }
    check_temporal_case(r"WF_(<<10, 20>>[x + 3])(FALSE)", "", Expected::Pass);
    check_temporal_case(r"WF_(<<10, 20>>[x + 3])(x > 5)", "", Expected::Pass);
    check_temporal_case(r"WF_(Head(<<>>))(FALSE)", "", Expected::LaterInvariant);
    check_temporal_case(
        r"<>(x = 2)",
        r"/\ WF_(<<10, 20>>[x + 3])(FALSE)",
        Expected::LateStutter,
    );
    check_temporal_case(r"WF_(<<10, 20>>[x + 3])(x < 2)", "", Expected::WitnessError);
    check_temporal_case(r"WF_x(FALSE)", "", Expected::Pass);
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for property in ["Holds", "Fails"] {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let cfg = format!("SPECIFICATION Spec\nPROPERTY {property}\n");
                let (spec, conf) = write_spec(dir.path(), "FairMissing", MISSING, &cfg);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--tlc-ints",
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{property} {b} {extra:?}: {v}");
                if left_to_interpreter(&at, (b, extra), true, out.status.code(), &v) {
                    continue;
                }
                assert_eq!(out.status.code(), Some(255), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert!(v["violation"].is_null(), "{at}");
            }
        }
    }
}

/// TLC's ENABLED takes each conjunct as an action: `x' = 0` leaves x unchanged, so the walk
/// moves on to the disjunction, and its second branch divides by zero, TLC's error evaluating
/// the fairness condition on the initial state (exit 255) whichever PROPERTY the cfg checks.
/// warpspec stops with the same error, and TLC's totals (2 generated, 1 distinct, none on the
/// queue, depth 1), where it once took `x' = 0` as the witness and passed `Stay` or reported
/// `Reach` violated
#[test]
fn a_fairness_witness_walks_on_past_an_unchanged_subscript() {
    let regress = crate::harness::repo().join("specs/regress");
    let spec = regress.join("LiveFairWalk.tla");
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for cfg in ["LiveFairWalk.cfg", "LiveFairWalkPass.cfg"] {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let cfg_path = regress.join(cfg);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&cfg_path),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{cfg} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(255), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert!(v["violation"].is_null(), "{at}");
                assert!(
                    v["error"]["atom"]
                        .as_str()
                        .is_some_and(|atom| atom.contains("ENABLED <<A>>_v")),
                    "{at}"
                );
            }
        }
    }
}

/// An error TLC raises evaluating a temporal PROPERTY's or fairness condition's atom as it
/// adds a state or step to the liveness graph is its general error (exit 255), with its
/// totals where the search stopped, on an initial state too: TLC 2.19's (generated, distinct,
/// queue, depth) with one worker, in memory and spilled, with and without a trace. On an
/// initial state TLC then computes Init again, and `LiveInitPruneDiv`'s second pass meets the
/// pruned x = 1 failing Inv, which TLC prints after the atom's error (`temporal_evaluation`,
/// the atom in `invariant`)
#[test]
fn a_liveness_atom_error_exits_255_with_tlcs_totals() {
    let regress = crate::harness::repo().join("specs/regress");
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    // the spec, the error's kind and the field naming the atom, and TLC's totals
    let cases = [
        (
            "LiveFairWalk",
            ("liveness_evaluation", "atom"),
            (2, 1, 0, 1),
        ),
        (
            "LiveInitPruneDiv",
            ("temporal_evaluation", "invariant"),
            (2, 1, 1, 1),
        ),
        (
            "LiveSourceAtom",
            ("liveness_evaluation", "atom"),
            (5, 4, 1, 2),
        ),
        (
            "LiveSquareOrder",
            ("liveness_evaluation", "atom"),
            (2, 2, 1, 2),
        ),
    ];
    let modes: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--spill", spill, "--spill-ram", "0"],
        &["--spill", spill, "--spill-ram", "0", "--no-trace"],
    ];
    for b in BACKENDS {
        for (name, (kind, atom), totals) in cases {
            let spec = regress.join(format!("{name}.tla"));
            let cfg = regress.join(format!("{name}.cfg"));
            for extra in modes {
                let _ = std::fs::remove_dir_all(spill);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&cfg),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(*extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{name} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(255), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(v["error"]["kind"], kind, "{at}");
                assert!(v["error"][atom].is_string(), "{at}");
                let s = crate::support::stop_totals(&v);
                let got = ["generated", "distinct", "queue", "depth"]
                    .map(|k| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {at}")));
                assert_eq!(got, <[u64; 4]>::from(totals), "{at}");
            }
        }
    }
}

/// `K` is called within its own first argument, and returns that argument, a state predicate
const NESTED: &str = r"---- MODULE NestedLevel ----
VARIABLE x
Init == x = 0
Next == x' = 1
K(a, b) == a
Goal == K(K(x = 0, x' = 1), x' = 1)
====
";

/// TLC: `Goal` is a state predicate, true of the initial state, so the check passes (3 states
/// generated, 2 distinct)
#[test]
fn a_call_within_its_own_argument_has_the_level_it_returns() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "NestedLevel",
        NESTED,
        "INIT Init\nNEXT Next\nPROPERTY Goal\n",
    );
    for b in BACKENDS {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{b}: {v}");
        assert_eq!((counts(&v).0, counts(&v).1), (2, 3), "{b}: {v}");
    }
}

/// S holds records too wide to pack, so the search for a witness of `Take` and `Stay` loops
/// over its handles; `Take` changes the subscript and `Stay` never does
const FOLD: &str = r"---- MODULE FairFold ----
EXTENDS Naturals
VARIABLES S, n
vars == <<S, n>>
Init == S = {[a |-> 1, b |-> 0, c |-> 0]} /\ n = 0
Grow == n < 2 /\ n' = n + 1 /\ S' = S \cup {[a |-> n + 2, b |-> 2^30 + n, c |-> 2^29 - n]}
Take == \E r \in S : r.a = 1 /\ n < 3 /\ n' = 3 /\ S' = S \ {r}
Stay == \E r \in S : r.a = 1 /\ UNCHANGED vars
Spec == Init /\ [][Grow \/ Take \/ Stay]_vars /\ WF_vars(Take)
SpecStay == Init /\ [][Grow \/ Take \/ Stay]_vars /\ WF_vars(Stay)
Done == <>(n = 3)
====
";

/// TLC: under `WF_vars(Take)` the property holds (exit 0), and under `WF_vars(Stay)`, never
/// enabled as `<<Stay>>_vars`, a run that stutters violates it (exit 13), both with 9 states
/// generated and 6 distinct. The loop once dropped v's comparison as an error, so `ENABLED`
/// was false and `WF_vars(Take)` let the run stutter: a violation TLC does not report
#[test]
fn a_fairness_witness_over_an_interned_set_compares_the_subscript() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for (spec_name, code) in [("Spec", 0), ("SpecStay", 13)] {
        let cfg = format!("SPECIFICATION {spec_name}\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n");
        let (spec, conf) = write_spec(dir.path(), "FairFold", FOLD, &cfg);
        for b in BACKENDS {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    // Each record can hold 2^30 + 1 in b
                    "--int-bits",
                    "32",
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{spec_name} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(code), "{at}");
                assert_eq!((counts(&v).0, counts(&v).1), (6, 9), "{at}");
                if code == 13 {
                    assert_eq!(v["violation"]["property"], "Done", "{at}");
                }
            }
        }
    }
}

/// `[A]_y` with A failing to evaluate on the step x = 0 -> 1, which leaves y unchanged: as a
/// composition's second action, and alone, where A's IF reads the stutter step
/// TLC's answer for one cfg of the `ENABLED <<A>>_v` regression specs
enum Enabled {
    /// No error, with TLC's (distinct, generated, depth)
    Ok(u64, u64, u64),
    /// The PROPERTY violated (exit 13), with TLC's (distinct, generated), the lasso's cycle
    /// as (x, y) in each state from the initial one, and how it returns to its first state
    Violated(
        &'static str,
        u64,
        u64,
        &'static [(&'static str, &'static str)],
        &'static str,
    ),
    /// TLC's error (exit 255) with its (distinct, generated, left on queue) and x in each
    /// state of the behavior up to the error, where y is 0
    Error(u64, u64, u64, &'static [&'static str]),
}

/// A state of an `ENABLED <<A>>_v` regression behavior as TLC prints it: x and y as given, and
/// the variables none of `module`'s behaviors change at their initial values
fn enabled_state(module: &str, x: &str, y: &str) -> serde_json::Value {
    let mut vars = serde_json::json!({ "x": x, "y": y });
    let fixed: &[(&str, &str)] = match module {
        "InternEnabled" => &[("q", "<<<<1>>, <<2, 2>>>>")],
        "EnabledUnassigned" => &[("q", "0"), ("s", "{1, 2}")],
        _ => panic!("no fixed variables for {module}"),
    };
    for (k, val) in fixed {
        vars[*k] = (*val).into();
    }
    vars
}

/// `specs/regress/InternEnabled.tla` and `EnabledUnassigned.tla`, with TLC's answers
/// (`-workers 1`, `results/tlc/regress/intern_enabled_*` and `enabled_unassigned_*`)
const ENABLED_SPECS: [(&str, &str, Enabled); 16] = [
    ("InternEnabled", "InternEnabledSome", Enabled::Ok(2, 5, 2)),
    (
        "InternEnabled",
        "InternEnabledNone",
        Enabled::Violated("Flips", 2, 5, &[("0", "0")], "Stuttering"),
    ),
    ("InternEnabled", "InternEnabledOr", Enabled::Ok(2, 5, 2)),
    ("InternEnabled", "InternEnabledStay", Enabled::Ok(2, 7, 2)),
    ("InternEnabled", "InternEnabledStrong", Enabled::Ok(3, 5, 3)),
    (
        "InternEnabled",
        "InternEnabledWeak",
        Enabled::Violated("Touched", 3, 5, &[("0", "0"), ("0", "1")], "Toggle"),
    ),
    ("InternEnabled", "InternEnabledMerge", Enabled::Ok(2, 5, 2)),
    (
        "InternEnabled",
        "InternEnabledMergeSF",
        Enabled::Ok(2, 5, 2),
    ),
    (
        "InternEnabled",
        "InternEnabledBad",
        Enabled::Error(1, 3, 0, &["0"]),
    ),
    (
        "InternEnabled",
        "InternEnabledUnassigned",
        Enabled::Error(2, 3, 1, &["0"]),
    ),
    (
        "InternEnabled",
        "InternEnabledUnassignedPlain",
        Enabled::Error(2, 3, 1, &["0"]),
    ),
    (
        "InternEnabled",
        "InternEnabledUnassignedFirst",
        Enabled::Error(2, 3, 1, &["0"]),
    ),
    (
        "EnabledUnassigned",
        "EnabledUnassignedPlain",
        Enabled::Error(2, 2, 1, &["0"]),
    ),
    (
        "EnabledUnassigned",
        "EnabledUnassignedDom",
        Enabled::Error(2, 2, 1, &["0"]),
    ),
    (
        "EnabledUnassigned",
        "EnabledUnassignedLoop",
        Enabled::Error(2, 3, 1, &["0"]),
    ),
    (
        "EnabledUnassigned",
        "EnabledUnassignedCase",
        Enabled::Error(2, 3, 0, &["0", "1"]),
    ),
];

/// `ENABLED <<A>>_v` compares v once a branch of A has assigned, as TLC does: inside the loop
/// that searches an `\E` over an interned set, so a member that stutters witnesses nothing and
/// the search goes on to the next, and where a branch leaves a variable of v unassigned, as
/// TLC's error ("does not specify the primed value of the variable"), never a false ENABLED
/// that lets WF or SF hold vacuously. Every CPU backend, in memory and spilled, and tier 0 on a
/// cold default check give TLC's exit, counts and behavior
#[test]
fn enabled_regress_specs_follow_tlc_on_every_backend() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for (module, cfg, want) in &ENABLED_SPECS {
        let spec = repo().join(format!("specs/regress/{module}.tla"));
        let conf = repo().join(format!("specs/regress/{cfg}.cfg"));
        for b in BACKENDS {
            let spilled = ["--spill", spill, "--spill-ram", "0"];
            // tier 0 runs no spilled search, so a cold spilled check is the JIT's
            let modes: &[&[&str]] = match b == AUTO_COLD {
                true => &[&[]],
                false => &[&[], &spilled],
            };
            for extra in modes {
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(*extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{cfg} {b} {extra:?}: {v}");
                // the interpreter answers the passing and violated cfgs of a cold check itself
                if b == AUTO_COLD && !matches!(want, Enabled::Error(..)) {
                    assert_eq!(v["tier0"]["outcome"], "checked", "{at}");
                }
                match want {
                    Enabled::Ok(d, g, depth) => {
                        assert_eq!(out.status.code(), Some(0), "{at}");
                        assert_eq!(v["result"], "ok", "{at}");
                        assert_eq!(counts(&v), (*d, *g, *depth), "{at}");
                    }
                    Enabled::Violated(property, d, g, cycle, back) => {
                        assert_eq!(out.status.code(), Some(13), "{at}");
                        assert_eq!(v["violation"]["property"], *property, "{at}");
                        assert_eq!((counts(&v).0, counts(&v).1), (*d, *g), "{at}");
                        // TLC's behavior loops from the initial state with no stem
                        let lasso = &v["lasso_trace"];
                        assert_eq!(lasso["stem"].as_array().map(Vec::len), Some(0), "{at}");
                        let states: Vec<_> = lasso["cycle"]
                            .as_array()
                            .expect("a cycle")
                            .iter()
                            .map(|s| s["tla"].clone())
                            .collect();
                        let want: Vec<_> = cycle
                            .iter()
                            .map(|(x, y)| enabled_state(module, x, y))
                            .collect();
                        assert_eq!(states, want, "{at}");
                        assert_eq!(lasso["back_to"]["state"], 1, "{at}");
                        assert_eq!(lasso["back_to"]["action"], *back, "{at}");
                    }
                    Enabled::Error(d, g, queue, xs) => {
                        assert_eq!(out.status.code(), Some(255), "{at}");
                        assert_eq!(v["result"], "error", "{at}");
                        let stop = stop_totals(&v);
                        let totals: Vec<_> = ["distinct", "generated", "queue"]
                            .iter()
                            .map(|k| stop[*k].as_u64())
                            .collect();
                        assert_eq!(totals, [Some(*d), Some(*g), Some(*queue)], "{at}");
                        let trace: Vec<_> = v["trace"]
                            .as_array()
                            .expect("a trace")
                            .iter()
                            .map(|s| s["tla"].clone())
                            .collect();
                        let want: Vec<_> =
                            xs.iter().map(|x| enabled_state(module, x, "0")).collect();
                        assert_eq!(trace, want, "{at}");
                    }
                }
            }
        }
    }
}

const SQUARE_COMPOSED: &str = r"---- MODULE CdotMaskedError ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = 0
A == x' = 1 /\ UNCHANGED y
B == x' = 1 /\ 1 \div (y' - y) = 1
Goal == <>[][A \cdot B]_y
====
";

const SQUARE_STUTTER: &str = r"---- MODULE EarlierStutterStepAtom ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = 0
A == IF x' = x THEN 1 \div (x' - x) = 1 ELSE x' = 2
Goal == <>[][A]_y
====
";

/// `<<A>>_y` compares y first, so the step that leaves y unchanged never evaluates A
const ANGLE_STUTTER: &str = r"---- MODULE AngleAtomOrder ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = 0
A == IF x' = x THEN 1 \div (x' - x) = 1 ELSE x' = 2
Goal == []<><<A>>_y
====
";

/// TLC evaluates `[A]_v`'s A before it compares v, so A's division by zero stops both runs
/// (exit 255, 2 generated, 2 distinct, 1 on queue), where comparing y first once let the
/// unchanged y hide it and report the property satisfied; `<<A>>_v` compares v first, so
/// TLC never evaluates A there and reports Goal violated (exit 13)
#[test]
fn a_square_action_evaluates_its_action_before_its_subscript() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Goal\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            for (name, tla) in [
                ("CdotMaskedError", SQUARE_COMPOSED),
                ("EarlierStutterStepAtom", SQUARE_STUTTER),
            ] {
                let (spec, conf) = write_spec(dir.path(), name, tla, cfg);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{name} {b} {extra:?}: {v}");
                let composed = name == "CdotMaskedError";
                if left_to_interpreter(&at, (b, extra), composed, out.status.code(), &v) {
                    continue;
                }
                assert_eq!(out.status.code(), Some(255), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}");
                assert!(v["violation"].is_null(), "{at}");
                let stopped = crate::support::stop_totals(&v);
                assert_eq!(stopped["generated"], 2, "{at}");
                assert_eq!(stopped["distinct"], 2, "{at}");
                assert_eq!(stopped["queue"], 1, "{at}");
            }
            let (spec, conf) = write_spec(dir.path(), "AngleAtomOrder", ANGLE_STUTTER, cfg);
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("AngleAtomOrder {b} {extra:?}: {v}");
            assert_eq!(out.status.code(), Some(13), "{at}");
            assert_eq!(v["violation"]["property"], "Goal", "{at}");
            assert_eq!((counts(&v).0, counts(&v).1), (2, 3), "{at}");
        }
    }
}

/// `ENABLED [A]_v` searches `A` first and only evaluates `UNCHANGED v` if `A` has no witness
/// (`Tool.java` `enabled` `OPCODE_sa`), so a witness `x' = 1` masks the failing subscript
/// `1 \div x`, while a failing `A` reaches the subscript and stops the run
const SQUARE_WITNESS: &str = r"---- MODULE SquareWitness ----
EXTENDS Integers
VARIABLE x
Init == x = 0
NextWitness == (ENABLED [x' = 1]_(1 \div x)) /\ x' = 1
NextNoWitness == (ENABLED [x = 1 /\ x' = 1]_(1 \div x)) /\ x' = 1
====
";

/// TLC passes `NextWitness` (exit 0, 3 generated, 2 distinct) and stops with an evaluation
/// error on `NextNoWitness` (`next_evaluation`, exit 255, 1 generated, 1 distinct) where `A`
/// has no witness at `x = 0`
#[test]
fn enabled_square_action_masks_failing_subscript_when_action_has_witness() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let modes: &[&[&str]] = &[
        &[],
        &["--compact", "128"],
        &["--compact", "128", "--spill", spill, "--spill-ram", "0"],
    ];
    for b in BACKENDS {
        for extra in modes {
            let (spec, conf) = write_spec(
                dir.path(),
                "SquareWitness",
                SQUARE_WITNESS,
                "INIT Init\nNEXT NextWitness\n",
            );
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(*extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("NextWitness {b} {extra:?}: {v}");
            assert_eq!(out.status.code(), Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            assert_eq!((counts(&v).0, counts(&v).1), (2, 3), "{at}");

            let (spec, conf) = write_spec(
                dir.path(),
                "SquareWitness",
                SQUARE_WITNESS,
                "INIT Init\nNEXT NextNoWitness\n",
            );
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(*extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("NextNoWitness {b} {extra:?}: {v}");
            // `1 \div 0` is TLC's standard-module error, its exit 255 (TLC 2026.11.28)
            assert_eq!(out.status.code(), Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
            let stopped = stop_totals(&v);
            assert_eq!(
                (&stopped["distinct"], &stopped["generated"]),
                (&1.into(), &1.into()),
                "{at}"
            );
        }
    }
}

/// An atom failing on the first initial state, the states TLC counts and whether the compiled
/// backends take it
struct InitAtomCase {
    atom: &'static str,
    generated: u64,
    compiled: bool,
}

const fn init_atom(atom: &'static str, generated: u64) -> InitAtomCase {
    InitAtomCase {
        atom,
        generated,
        compiled: true,
    }
}

fn check_init_atom(case: InitAtomCase) {
    let InitAtomCase {
        atom,
        generated,
        compiled,
    } = case;
    let text = format!(
        r"---- MODULE InitAtom ----
EXTENDS Integers, FiniteSets
VARIABLES x, y
Init == x \in 0..4 /\ y = 0
Next == UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>>
F == {{k \in Nat : 1 \div y = k}}
L == <>({atom})
====
"
    );
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = write_spec(
        dir.path(),
        "InitAtom",
        &text,
        "SPECIFICATION Spec\nPROPERTY L\n",
    );
    for b in BACKENDS.iter().copied().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = json(&out);
        let at = format!("{atom} {b}: {v}");
        if left_to_interpreter(&at, (b, &[]), !compiled, out.status.code(), &v) {
            continue;
        }
        assert_eq!(out.status.code(), Some(75), "{at}");
        assert_eq!(v["error"]["kind"], "property_evaluation", "{at}");
        let s = stop_totals(&v);
        let got = ["generated", "distinct", "queue", "depth"]
            .map(|k| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {at}")));
        assert_eq!(got, [generated, 2, 2, 1], "{at}");
    }
}

crate::support::case_tests! {
    /// An atom that fails on the first initial state fails again on the second, in TLC's second
    /// pass over Init. That pass goes past the error, counting all five initial states, only
    /// where the operation that failed was on a value holding a source, which a lazy filter
    /// never does
    an_initial_atom_error_counts_the_states_its_source_decides, check_init_atom;
    member => init_atom(r"1 \in F", 2),
    not_member => init_atom(r"1 \notin F", 2),
    member_in_exists => init_atom(r"\E i \in {1} : i \in F", 2),
    // no compiler lists an infinite set
    cardinality => InitAtomCase { compiled: false, ..init_atom(r"Cardinality(F) = 1", 2) },
    division => init_atom(r"1 \div y = 1", 2),
    enabled_member => init_atom(r"ENABLED (x' = 1 /\ 1 \in F)", 2),
    intersection => init_atom(r"1 \in (F \cap {1})", 5),
    difference => init_atom(r"1 \in (F \ {2})", 5),
    difference_from_listed => init_atom(r"1 \in ({1} \ F)", 5),
    union => init_atom(r"1 \in UNION {F}", 5),
    subset => init_atom(r"{1} \subseteq F", 5),
    listed_strings => init_atom(r#"x \in {"a", "b"}"#, 5),
    enabled_intersection => init_atom(r"ENABLED (x' = 1 /\ 1 \in (F \cap {1}))", 5),
    // the error the second pass meets decides, not the one before it
    sourced_on_the_second_state => init_atom(r"IF x = 1 THEN 1 \in (F \cap {1}) ELSE 1 \in F", 5),
    unsourced_on_the_second_state => init_atom(r"IF x = 1 THEN 1 \in F ELSE 1 \in (F \cap {1})", 2),
}

/// Initial-state liveness atom errors replay `Init` as TLC does and report TLC's exact
/// `(generated, distinct, queue, depth)` totals at the stop, with the initial state the replay
/// finds failing an invariant as TLC prints it, and initial-state property / invariant
/// evaluation errors populate those totals and omit the trace (matching TLC `[]`). Confirmed
/// with TLC 2026.11.28
#[test]
fn initial_liveness_atom_and_property_errors_match_tlc() {
    struct InitCase {
        name: &'static str,
        tla: &'static str,
        cfg: &'static str,
        exit: i32,
        kind: &'static str,
        totals: (u64, u64, u64, u64),
        safety_only: bool,
        /// The initial state TLC's replay of Init finds failing Inv after a temporal atom's
        /// error, which it prints as the counterexample
        inv_at: Option<i64>,
    }

    let cases = [
        InitCase {
            name: "LiveInitAtomBare",
            tla: r#"---- MODULE LiveInitAtomBare ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..4
Next == UNCHANGED x
Bad == x # 2 \/ x \div (x - 2) = 1
Prop == <> Bad
====
"#,
            cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            exit: 255,
            kind: "temporal_evaluation",
            totals: (5, 5, 5, 1),
            safety_only: false,
            inv_at: None,
        },
        InitCase {
            name: "LiveInitAtomAndFirstCount",
            tla: r#"---- MODULE LiveInitAtomAndFirstCount ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..4
Next == UNCHANGED x
Bad == x # 2 \/ x \div (x - 2) = 1
Prop == <> Bad
Inv == x < 4
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            exit: 255,
            kind: "temporal_evaluation",
            totals: (5, 5, 5, 1),
            safety_only: false,
            inv_at: Some(4),
        },
        InitCase {
            name: "LiveFuzz09",
            tla: r#"---- MODULE LiveFuzz09 ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 2}
Advance == x < 3 /\ x' = x + 1
Next == IF x = 0 THEN x' \in {1, 2, 3} ELSE UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Advance)
Inv == x # 2
Prop == <>((<>([]((x = 0))) /\ <>(<>((x # 0 \/ x \div x = 1)))))
====
"#,
            cfg: "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n",
            exit: 255,
            kind: "temporal_evaluation",
            totals: (2, 2, 2, 1),
            safety_only: false,
            inv_at: Some(2),
        },
        InitCase {
            name: "LiveInitAtomInvAt3",
            tla: r#"---- MODULE LiveInitAtomInvAt3 ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..4
Next == UNCHANGED x
Bad == x # 2 \/ x \div (x - 2) = 1
Prop == <> Bad
Inv == x < 3
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            exit: 255,
            kind: "temporal_evaluation",
            totals: (4, 4, 4, 1),
            safety_only: false,
            inv_at: Some(3),
        },
        InitCase {
            name: "LiveInitAtomNestedErr",
            tla: r#"---- MODULE LiveInitAtomNestedErr ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..4
Next == UNCHANGED x
Bad == (x # 2 \/ x \div (x - 2) = 1) /\ (x # 3 \/ x \div (x - 3) = 1)
Prop == <> Bad
====
"#,
            cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            exit: 75,
            kind: "property_evaluation",
            totals: (4, 4, 4, 1),
            safety_only: false,
            inv_at: None,
        },
        InitCase {
            name: "InitialConjOrderRev",
            tla: r#"---- MODULE InitialConjOrderRev ----
EXTENDS Integers
VARIABLE x
Init == (x = 0) \/ (x = 1)
Next == x' = x
Bad == x \div x = 1
Prop == Bad /\ (x = 1)
Inv == x # 1
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            exit: 75,
            kind: "property_evaluation",
            totals: (1, 1, 1, 1),
            safety_only: false,
            inv_at: None,
        },
        InitCase {
            name: "LiveTautologyError",
            tla: r#"---- MODULE LiveTautologyError ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Bad == x \div x = 1
Prop == [] (Bad \/ ~Bad)
====
"#,
            cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            exit: 75,
            kind: "evaluation",
            totals: (1, 1, 1, 1),
            safety_only: true,
            inv_at: None,
        },
        InitCase {
            name: "InitInvErrSecond",
            tla: r#"---- MODULE InitInvErrSecond ----
EXTENDS Integers
VARIABLE x
Init == x = 1 \/ x = 0 \/ x = 2
Next == UNCHANGED x
Inv == x \div x = 1
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 75,
            kind: "evaluation",
            totals: (2, 2, 2, 1),
            safety_only: true,
            inv_at: None,
        },
    ];

    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let live_modes: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--spill", spill, "--spill-ram", "0"],
        &["--spill", spill, "--spill-ram", "0", "--no-trace"],
    ];
    let safety_modes: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--compact", "64"],
        &["--compact", "64", "--no-trace"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
        &[
            "--compact",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
            "--no-trace",
        ],
    ];
    for b in BACKENDS {
        for c in &cases {
            let (spec, conf) = write_spec(dir.path(), c.name, c.tla, c.cfg);
            let modes = if c.safety_only {
                safety_modes
            } else {
                live_modes
            };
            for extra in modes {
                let _ = std::fs::remove_dir_all(spill);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(*extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{} {b} {extra:?}: {v}", c.name);
                assert_eq!(out.status.code(), Some(c.exit), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(v["error"]["kind"], c.kind, "{at}");
                match c.inv_at {
                    Some(x) if !extra.contains(&"--no-trace") => {
                        assert_eq!(v["violation"]["property"], "Inv", "{at}");
                        let xs: Vec<_> = v["trace"]
                            .as_array()
                            .unwrap_or_else(|| panic!("a trace: {at}"))
                            .iter()
                            .map(|s| s["vars"]["x"].clone())
                            .collect();
                        assert_eq!(xs, [serde_json::json!(x)], "{at}");
                    }
                    _ if !c.safety_only || extra.contains(&"--no-trace") => {
                        assert!(v["trace"].is_null(), "expected empty trace: {at}");
                    }
                    _ => {}
                }
                let s = crate::support::stop_totals(&v);
                let got = ["generated", "distinct", "queue", "depth"]
                    .map(|k| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {at}")));
                assert_eq!(got, <[u64; 4]>::from(c.totals), "{at}");
            }
        }
    }
    // `warpspec tlc` prints TLC's (1, 1, 1, 1) closing totals and no behavior trace on
    // initial-state property evaluation errors, on both CPU backends
    for b in BACKENDS {
        for c in cases
            .iter()
            .filter(|c| matches!(c.name, "InitialConjOrderRev" | "LiveTautologyError"))
        {
            let (spec, conf) = write_spec(dir.path(), c.name, c.tla, c.cfg);
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-workers", "1", "-config", arg(&conf), arg(&spec)])
                .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
                .cpu_backend_env(b)
                .env("WARPSPEC_NO_GPU", "1")
                .output()
                .expect("run warpspec tlc");
            let text = crate::harness::stdout(&out);
            assert_eq!(out.status.code(), Some(75), "{} {b}: {text}", c.name);
            assert!(
                text.contains(
                    "1 states generated, 1 distinct states found, 1 states left on queue."
                ),
                "{} {b}: {text}",
                c.name
            );
            assert!(
                text.contains("The depth of the complete state graph search is 1."),
                "{} {b}: {text}",
                c.name
            );
            assert!(!text.contains("State 1:"), "{} {b}: {text}", c.name);
        }
    }
}

/// A spec whose temporal PROPERTY `P` raises in a state atom, and TLC's answer
struct AtomRaise {
    name: &'static str,
    next: &'static str,
    prop: &'static str,
    exit: i32,
    /// TLC's generated, distinct, queue and depth totals
    totals: [u64; 4],
    /// The x of each state of TLC's behavior
    xs: &'static [i64],
}

/// A temporal PROPERTY whose state atom calls `Assert`, false on x = 0 (`TemporalAssert`) or
/// x = 2 (`TemporalAssert2`), and one whose atom applies a sequence outside its domain
/// (`EvalTemporalAtom`)
const ATOM_RAISES: [AtomRaise; 3] = [
    AtomRaise {
        name: "TemporalAssert",
        next: "x' = 1",
        prop: r#"<>Assert(x = 0, "temporal failure")"#,
        exit: 14,
        totals: [2, 2, 1, 2],
        xs: &[0],
    },
    AtomRaise {
        name: "TemporalAssert2",
        next: "x' = (x + 1) % 3",
        prop: r#"<>Assert(x # 2, "temporal failure")"#,
        exit: 14,
        totals: [3, 3, 1, 3],
        xs: &[0, 1],
    },
    AtomRaise {
        name: "EvalTemporalAtom",
        next: "x' = 1",
        prop: "<>(<<7>>[x + 1] = 0)",
        exit: 255,
        totals: [2, 2, 1, 2],
        xs: &[0],
    },
];

/// TLC stops on a false `Assert` in a liveness atom as it adds the state to the liveness
/// graph with its assertion failure (exit 14, message 2132) and the behavior to the state it
/// was expanding, and on any other error in the atom with its general error (exit 255) and the
/// same behavior. warpspec once reported both as its general error with no trace. TLC's
/// exit, (generated, distinct, queue, depth) and trace with one worker, in memory and spilled,
/// with and without a trace, and as `warpspec tlc -tool`
#[test]
fn a_raising_liveness_atom_stops_with_tlcs_error_and_trace() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let modes: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--spill", spill, "--spill-ram", "0"],
    ];
    for b in BACKENDS {
        for AtomRaise {
            name,
            next,
            prop,
            exit,
            totals,
            xs,
        } in ATOM_RAISES
        {
            let tla = format!(
                "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n\
                 Next == {next}\nP == {prop}\n====\n"
            );
            let (spec, conf) =
                write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\nPROPERTY P\n");
            for extra in modes {
                let _ = std::fs::remove_dir_all(spill);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(*extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{name} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(exit), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                let kind = if exit == 14 {
                    "liveness_assert"
                } else {
                    "liveness_evaluation"
                };
                assert_eq!(v["error"]["kind"], kind, "{at}");
                assert_eq!(v["error"]["atom"], "P: state predicate 0", "{at}");
                let s = crate::support::stop_totals(&v);
                let got = ["generated", "distinct", "queue", "depth"]
                    .map(|k| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {at}")));
                assert_eq!(got, totals, "{at}");
                if extra.contains(&"--no-trace") {
                    assert!(v["trace"].is_null(), "{at}");
                } else {
                    let trace: Vec<i64> = v["trace"]
                        .as_array()
                        .unwrap_or_else(|| panic!("a trace: {at}"))
                        .iter()
                        .map(|s| s["vars"]["x"].as_i64().expect("x"))
                        .collect();
                    assert_eq!(trace, xs, "{at}");
                }
            }
            if exit != 14 {
                continue;
            }
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-tool", "-workers", "1", name])
                .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
                .cpu_backend_env(b)
                .env("WARPSPEC_NO_GPU", "1")
                .current_dir(dir.path())
                .output()
                .expect("run warpspec tlc -tool");
            let text = crate::harness::stdout(&out);
            let at = format!("{name} tlc -tool {b}: {text}");
            assert_eq!(out.status.code(), Some(14), "{at}");
            assert!(
                text.contains(
                    "@!@!@STARTMSG 2132:1 @!@!@\nThe first argument of Assert evaluated to FALSE."
                ),
                "{at}"
            );
            assert!(text.contains("1: <Initial predicate>\nx = 0\n"), "{at}");
            let [generated, distinct, queue, depth] = totals;
            assert!(
                text.contains(&format!(
                    "{generated} states generated, {distinct} distinct states found, {queue} states left on queue."
                )),
                "{at}"
            );
            assert!(
                text.contains(&format!(
                    "The depth of the complete state graph search is {depth}."
                )),
                "{at}"
            );
        }
    }
}

/// One TLC-confirmed run of a shared-predicate spec
#[derive(Clone, Copy)]
struct SharedCase {
    name: &'static str,
    text: &'static str,
    /// The cfg's PROPERTIES
    props: &'static str,
    exit: i32,
    /// TLC's (generated, distinct, queue)
    totals: [u64; 3],
    /// x in each state of TLC's trace
    trace: &'static [i64],
    /// The property whose copy of the predicate TLC's error points at
    owner: &'static str,
}

/// Two PROPERTIES share the state predicate `Q`, whose evaluation fails on the state named;
/// the first property's `<>P` holds on the initial state, so its tableau never evaluates its
/// copy of `Q`
const SHARED: &str = r#"---- MODULE SharedError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 0
Q == 1 \div x = 0
R == Assert(x # 0, "bad")
First == <>P \/ <>Q
Second == []<>Q
Combined == First /\ Second
Eventually == <>Q
Leads == P ~> Q
Asserted == <>P \/ <>R
AlwaysAsserted == []<>R
====
"#;

/// `Q` fails only on the successor x = 1, which `P ~> Q`'s tableau reaches first
const SHARED_SUCCESSOR: &str = r"---- MODULE PropOrder5 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
P == x = 2
Q == 1 \div (1 - x) = 0
Prop == []<>Q
PropB == P ~> Q
====
";

/// A state predicate two liveness atoms share carries its evaluation's checks into each atom
/// that reads it, so a tableau that skips the first copy still stops at the second with TLC's
/// error, never passing on the value a failed check leaves. TLC 2.19's exit, (generated,
/// distinct, queue) and trace with one worker, in memory and spilled, where warpspec once
/// passed (exit 0) or, for `PropOrder5`, stopped a state late (3 generated, trace 0, 1)
#[test]
fn a_shared_predicate_keeps_its_checks_in_every_atom() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cases = [
        SharedCase {
            name: "SharedError",
            text: SHARED,
            props: "First Second",
            exit: 255,
            totals: [2, 1, 0],
            trace: &[0],
            owner: "Second",
        },
        SharedCase {
            name: "SharedError",
            text: SHARED,
            props: "Combined",
            exit: 255,
            totals: [2, 1, 0],
            trace: &[0],
            owner: "Combined",
        },
        SharedCase {
            name: "SharedError",
            text: SHARED,
            props: "First Eventually",
            exit: 255,
            totals: [1, 1, 1],
            trace: &[],
            owner: "Eventually",
        },
        SharedCase {
            name: "SharedError",
            text: SHARED,
            props: "First Leads",
            exit: 255,
            totals: [1, 1, 1],
            trace: &[],
            owner: "Leads",
        },
        SharedCase {
            name: "SharedError",
            text: SHARED,
            props: "Asserted AlwaysAsserted",
            exit: 14,
            totals: [2, 1, 0],
            trace: &[0],
            owner: "AlwaysAsserted",
        },
        SharedCase {
            name: "PropOrder5",
            text: SHARED_SUCCESSOR,
            props: "Prop PropB",
            exit: 255,
            totals: [2, 2, 1],
            trace: &[0],
            owner: "PropB",
        },
        SharedCase {
            name: "PropOrder5",
            text: SHARED_SUCCESSOR,
            props: "PropB Prop",
            exit: 255,
            totals: [2, 2, 1],
            trace: &[0],
            owner: "PropB",
        },
    ];
    for b in BACKENDS {
        for SharedCase {
            name,
            text,
            props,
            exit,
            totals,
            trace,
            owner,
        } in cases
        {
            let cfg = format!("INIT Init\nNEXT Next\nPROPERTIES {props}\n");
            let (spec, conf) = write_spec(dir.path(), name, text, &cfg);
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let _ = std::fs::remove_dir_all(spill);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{name} {props} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(exit), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert!(v["violation"].is_null(), "{at}");
                assert!(
                    v["error"]["atom"]
                        .as_str()
                        .or(v["error"]["invariant"].as_str())
                        .is_some_and(|atom| atom.contains(&format!("{owner}: state predicate"))),
                    "{at}"
                );
                let s = crate::support::stop_totals(&v);
                let got = ["generated", "distinct", "queue"]
                    .map(|k| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {at}")));
                assert_eq!(got, totals, "{at}");
                let xs: Vec<i64> = v["trace"]
                    .as_array()
                    .map(|t| {
                        t.iter()
                            .map(|st| st["vars"]["x"].as_i64().unwrap())
                            .collect()
                    })
                    .unwrap_or_default();
                assert_eq!(xs, trace, "{at}");
            }
        }
    }
}

/// TLC stops on a failed bound or an error before a later witness
#[test]
fn range_faults_precede_the_answer() {
    let dir = tempfile::tempdir().unwrap();
    for (name, action) in [
        ("RangeFault", r"\E i \in 0..(n' + 300) : 1 \div i = 1"),
        ("BoundFault", r"\A i \in (1 \div n)..(n' + 300) : FALSE"),
        ("BoundOverflow", r"\E i \in 0..(2147483647 + n') : TRUE"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----
EXTENDS Integers
VARIABLE n
Init == n = 0
Next == n' = 1 - n
P == [][{action}]_n
====
"
        );
        let (spec, cfg) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\nPROPERTY P\n");
        for b in BACKENDS {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--tlc-ints",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(255), "{name} {b}: {v}");
            assert_eq!(v["error"]["kind"], "action_property_evaluation", "{v}");
            assert_eq!(crate::support::stopped_counts(&v), (2, 2, 2), "{v}");
            let trace: Vec<_> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["vars"]["n"].as_i64().unwrap())
                .collect();
            assert_eq!(trace, [0, 1], "{v}");
        }
    }
}

/// Liveness step atoms (`<<A>>_v`, `[A]_v`, `[][A]_v`) evaluate `A` as one Boolean
/// left-to-right, matching TLC (`LNAction.eval`, `Tool.isValid`): short-circuiting past
/// errors in unreachable disjuncts and `\E` witnesses (including runtime ranges > 256),
/// guarding interned Boolean reads under their disjuncts, keeping `\cdot` intermediate-state
/// guards on evaluation errors, checking non-Boolean operands before folding `\/ TRUE`, and
/// never moving a check across disjuncts or repeated operator calls past a check of another
/// kind; a reused definition's repeated checks merge only where nothing of another kind lies
/// between them. Verified against TLC 2026.11.28 (`-workers 1`, with
/// `-Dtlc2.tool.impl.Tool.cdot=true` for `\cdot`); the `StepMemo` cases against TLC 2026.12.06.
#[test]
fn step_atoms_preserve_tlc_left_to_right_error_order() {
    struct Case {
        name: &'static str,
        tla: &'static str,
        cfg: &'static str,
        exit: i32,
        pass_counts: Option<(u64, u64, u64)>,
    }
    let cases = [
        Case {
            name: "LiveRange",
            tla: include_str!("../../crates/ptx/fixtures/LiveRange.tla"),
            cfg: include_str!("../../crates/ptx/fixtures/LiveRange.cfg"),
            exit: 0,
            pass_counts: Some((2, 3, 2)),
        },
        Case {
            name: "StepRangeDisjunct",
            tla: "---- MODULE StepRangeDisjunct ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
B == x = 0 \\/ 1 \\div x = 1
A == B \\/ (\\E m \\in 1..(x + 300) : x' = m)
P == [][A]_x
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\n",
            exit: 0,
            pass_counts: Some((2, 3, 2)),
        },
        Case {
            name: "StepInternedBoolGuard",
            tla: "---- MODULE StepInternedBoolGuard ----
EXTENDS Naturals, Sequences
VARIABLES x, b
vars == <<x, b>>
TypeOK == x \\in 0..2 /\\ b \\in Seq(Seq(BOOLEAN))
Init == x = 0 /\\ b = <<<<TRUE>>>>
Next == x < 2 /\\ x' = x + 1 /\\ UNCHANGED b
Spec == Init /\\ [][Next]_vars
P == [][((x' # x \\/ (1 \\div 0 = 0)) /\\ FALSE) \\/ (x' # x) \\/ b']_vars
====
",
            cfg: "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 0,
            pass_counts: Some((3, 3, 3)),
        },
        Case {
            name: "StepCdotLetGuard",
            tla: "---- MODULE StepCdotLetGuard ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x' = 1 - x /\\ y' = 1 - y
A == x # y /\\ x' = 0 /\\ y' = 0
B == x' = (1 \\div x) /\\ UNCHANGED y
v == x - y
Check(ActionArg) == [][ActionArg]_v
Indirect == LET Comp == A \\cdot B IN Check(Comp)
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY Indirect\nCHECK_DEADLOCK FALSE\n",
            exit: 0,
            pass_counts: Some((2, 3, 2)),
        },
        Case {
            name: "StepRepeatedCallOrder",
            tla: "---- MODULE StepRepeatedCallOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Bad == (1 \\div x >= 0) /\\ Assert(FALSE, \"later\")
P == [][(x' = x /\\ Bad) \\/ Bad]_x
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 255,
            pass_counts: None,
        },
        Case {
            name: "StepNonBoolBeforeTrue",
            tla: "---- MODULE StepNonBoolBeforeTrue ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
P == [][x' \\/ TRUE]_x
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 75,
            pass_counts: None,
        },
        Case {
            name: "StepNonBoolAfterFalse",
            tla: "---- MODULE StepNonBoolAfterFalse ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
P == [][((x' # x \\/ (1 \\div 0 = 0)) /\\ FALSE) \\/ x' \\/ TRUE]_x
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 75,
            pass_counts: None,
        },
        Case {
            name: "StepNoMergeAcrossAssert",
            tla: "---- MODULE StepNoMergeAcrossAssert ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
P == [][\\/ (x' = x /\\ 1 \\div x > 0) \\/ (Assert(FALSE, \"first\") /\\ FALSE) \\/ 1 \\div x > 0]_x
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 14,
            pass_counts: None,
        },
        // a reused definition replays the checks it logged: the two `1 \div x` checks of Body
        // may not merge across the Assert between them, which TLC raises first (exit 14)
        Case {
            name: "StepMemoAssertBetween",
            tla: "---- MODULE StepMemoAssertBetween ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
D == 1 \\div x > 0
Body == \\/ (x = 1 /\\ D) \\/ (Assert(FALSE, \"first\") /\\ FALSE) \\/ D
P == [][(x' = x /\\ Body) \\/ Body]_x
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 14,
            pass_counts: None,
        },
        // only a division check of the same kind lies between the two `1 \div x` checks, so
        // they merge, under either one's conds, and the division by zero before the Assert is
        // still TLC's error (exit 255)
        Case {
            name: "StepMemoSameKind",
            tla: "---- MODULE StepMemoSameKind ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x' = 1 - x /\\ y' = 1 - y
D == 1 \\div x > 0
F == 1 \\div y > 0
Body == \\/ (x = 1 /\\ D) \\/ (x = 1 /\\ F) \\/ D \\/ Assert(FALSE, \"late\")
P == [][(x' = x /\\ Body) \\/ Body]_<<x, y>>
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 255,
            pass_counts: None,
        },
        Case {
            name: "StepMemoSameKindPass",
            tla: "---- MODULE StepMemoSameKindPass ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x' = 3 - x
D == 2 \\div x > 0
B1 == IF x = 1 THEN D ELSE D /\\ x > 0
B2 == IF x = 2 THEN B1 ELSE B1 /\\ D
P == [][(x' = x /\\ B2) \\/ (B2 /\\ (B1 \\/ D))]_x
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 0,
            pass_counts: Some((2, 3, 2)),
        },
        // a reused definition folds the run of its two division checks into one check where
        // the run stood, never past the Assert after it, which TLC does not reach (exit 255)
        Case {
            name: "StepMemoFoldRun",
            tla: "---- MODULE StepMemoFoldRun ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x' = 1 - x /\\ y' = 1 - y
Body == \\/ (x = 1 /\\ 1 \\div y > 0)
        \\/ 1 \\div x > 0
        \\/ Assert(FALSE, \"late\")
P == [][(x' = x /\\ Body) \\/ Body]_<<x, y>>
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 255,
            pass_counts: None,
        },
        Case {
            name: "StepIfCdotGuard",
            tla: "---- MODULE StepIfCdotGuard ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x' = 1 - x /\\ y' = 1 - y
A == x # y /\\ x' = 0 /\\ y' = 0
B == x' = (1 \\div x) /\\ UNCHANGED y
v == x - y
P == [][IF x' # x THEN (A \\cdot B) ELSE FALSE]_v
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 0,
            pass_counts: Some((2, 3, 2)),
        },
        Case {
            name: "StepPrimedRangeQuant",
            tla: "---- MODULE StepPrimedRangeQuant ----
EXTENDS Naturals
VARIABLE n
TypeOK == n \\in 0..300
Init == n = 0
Next == n = 0 /\\ n' = 1
Q == \\E i \\in 1..n : i = n
P == [][Q']_n
====
",
            cfg: "INIT Init\nNEXT Next\nINVARIANT TypeOK\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 0,
            pass_counts: Some((2, 2, 2)),
        },
        Case {
            name: "StepGuardedRangeQuantMemo",
            tla: "---- MODULE StepGuardedRangeQuantMemo ----
EXTENDS Naturals
VARIABLE n
Init == n \\in 0..300
Next == n = 1 /\\ n' = 2
Q == \\E i \\in 1..n : i = 1
P == [][IF n = 0 THEN Q ELSE ~Q]_n
====
",
            cfg: "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            exit: 13,
            pass_counts: None,
        },
    ];
    let dir = tempfile::tempdir().expect("temp dir");
    for c in cases {
        let (spec, conf) = write_spec(dir.path(), c.name, c.tla, c.cfg);
        for b in BACKENDS {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("{} {b}: {v}", c.name);
            let composed = c.name.contains("Cdot");
            if left_to_interpreter(&at, (b, &[]), composed, out.status.code(), &v) {
                continue;
            }
            assert_eq!(out.status.code(), Some(c.exit), "{at}");
            if let Some(want) = c.pass_counts {
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(counts(&v), want, "{at}");
            } else if c.exit == 13 {
                assert_eq!(v["result"], "violation", "{at}");
                let ns: Vec<i64> = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("trace: {at}"))
                    .iter()
                    .map(|s| s["vars"]["n"].as_i64().expect("n"))
                    .collect();
                assert_eq!(ns, [1, 2], "{at}");
            } else {
                assert_eq!(v["result"], "error", "{at}");
            }
        }
    }
}

/// A variable over a sparse set (`> 4096` universe members) quantified inside a fairness /
/// liveness atom (`ENABLED <<Step>>_s` and `<<Step>>_s`) matches TLC across tier 0, JIT,
/// rustc, and `--spill`. Verified against TLC 2026.11.28 (`-workers 1`): `Done` passes with
/// (3 distinct, 6 generated, depth 3), and `Fails` violates liveness (exit 13, 3/6/3).
#[test]
fn sparse_sets_in_liveness_atoms_match_tlc() {
    const TLA: &str = "---- MODULE SparseLive ----
EXTENDS Naturals
VARIABLE s
TypeOK == s \\subseteq (1..5000)
Init == s = {1}
Step == \\E x \\in s : x < 3 /\\ s' = s \\cup {x + 1}
Next == Step
Spec == Init /\\ [][Next]_s /\\ WF_s(Step)
Done == <>(3 \\in s)
Fails == <>(4 \\in s)
====
";
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for (prop, exit, result) in [("Done", 0, "ok"), ("Fails", 13, "violation")] {
        let cfg = format!(
            "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY {prop}\nCHECK_DEADLOCK FALSE\n"
        );
        let (spec, conf) = write_spec(dir.path(), "SparseLive", TLA, &cfg);
        for b in BACKENDS {
            let extras: &[&[&str]] = if b == AUTO_COLD {
                &[&[][..]]
            } else {
                &[&[][..], &["--spill", spill, "--spill-ram", "0"][..]]
            };
            for extra in extras {
                let _ = std::fs::remove_dir_all(spill);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend_from_slice(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{prop} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(exit), "{at}");
                assert_eq!(v["result"], result, "{at}");
                assert_eq!(counts(&v), (3, 6, 3), "{at}");
            }
        }
    }
}

/// A step atom reading a recursive function whose IF reads the level below in both arms
/// stages each level once, and still reports the kind of the first check TLC fails: `f[i]`
/// reads `f[i - 1]` in either arm, then raises on `h[q[i]]` outside h's domain (exit 75)
/// before `6 \div q[i]` (exit 255), so the first level that raises decides the exit. Staged
/// as twice the checks of the level below, `StepRecBothArms` once grew past 25 GB before its
/// model compiled. Verified against TLC 2026.11.28 (`-workers 1`): `StepRecBothArms` passes
/// (7 distinct, 7 generated, depth 3), and each other case stops on its second state (2
/// generated, 2 distinct, depth 2)
#[test]
fn step_atoms_stage_a_recursion_read_in_both_arms_once_per_level() {
    let module = |name: &str, next: &str, n: u32| {
        format!(
            "---- MODULE {name} ----
EXTENDS Naturals, Sequences
VARIABLE q
h == [k \\in 0..2 |-> k]
Init == q = <<>>
{next}
f[i \\in 0..{n}] == IF i = 0 THEN 0
                 ELSE IF i > Len(q) \\/ q[i] = 1 THEN f[i - 1]
                 ELSE (f[i - 1] + h[q[i]] + 6 \\div q[i]) % 7
P == [][f[{n}]' \\in 0..6]_q
====
"
        )
    };
    let grow = "Next == /\\ Len(q) < 2\n        /\\ \\E v \\in 1..2 : q' = Append(q, v)";
    let once = |q: &str| format!("Next == q = <<>> /\\ q' = <<{q}>>");
    let cases = [
        ("StepRecBothArms", grow.to_string(), 24, 0),
        ("StepRecModuleFirst", once("0, 3"), 2, 255),
        ("StepRecCoreFirst", once("3, 0"), 2, 75),
        ("StepRecDeepModuleFirst", once("0, 3, 2"), 3, 255),
        ("StepRecDeepCoreFirst", once("3, 0, 2"), 3, 75),
    ];
    let cfg = "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, next, n, exit) in cases {
        let (spec, conf) = write_spec(dir.path(), name, &module(name, &next, n), cfg);
        for b in BACKENDS {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("{name} {b}: {v}");
            assert_eq!(out.status.code(), Some(exit), "{at}");
            if exit == 0 {
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(counts(&v), (7, 7, 3), "{at}");
            } else {
                assert_eq!(v["result"], "error", "{at}");
                let t = stop_totals(&v);
                assert_eq!(v["error"]["kind"], "action_property_evaluation", "{at}");
                let got = ["generated", "distinct", "queue", "depth"].map(|k| t[k].as_u64());
                assert_eq!(got, [Some(2), Some(2), Some(0), Some(2)], "{at}");
            }
        }
    }
}

/// TLC's primed witness-comparison error can occur while initializing the tableau or while
/// expanding the behavior graph. The other atoms distinguish those checks from the invariant
/// and action-property paths that SpecProcessor selects for the direct forms of `[]`
#[test]
fn witness_comparison_errors_follow_the_liveness_check_order() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("L.tla"),
        "---- MODULE L ----\nVARIABLE v\nvars == <<v>>\n====\n",
    )
    .unwrap();
    let cases = [
        (
            r"[](ENABLED (UNCHANGED (x + y)) ~> x = 1)",
            "temporal_evaluation",
            255,
            [1, 1, 1, 1],
        ),
        (
            r"[](ENABLED (UNCHANGED I!vars) ~> x = 1)",
            "temporal_evaluation",
            255,
            [1, 1, 1, 1],
        ),
        (
            r"[](ENABLED (x' = 1 \div 0) ~> x = 1)",
            "temporal_evaluation",
            255,
            [1, 1, 1, 1],
        ),
        (
            r"[]((x = 1 \div 0) ~> x = 1)",
            "temporal_evaluation",
            255,
            [1, 1, 1, 1],
        ),
        (
            r"<>(x = 1 \div 0)",
            "temporal_evaluation",
            255,
            [1, 1, 1, 1],
        ),
        (r"[](x = 1 \div 0)", "evaluation", 75, [1, 1, 1, 1]),
        (
            r"[][x' = 1 \div 0]_x",
            "action_property_evaluation",
            255,
            [2, 2, 0, 2],
        ),
        (
            r"<>[][x' = 1 \div 0]_x",
            "liveness_evaluation",
            255,
            [2, 2, 1, 2],
        ),
        (
            "WF_x(UNCHANGED (x + y))",
            "liveness_evaluation",
            255,
            [2, 2, 1, 2],
        ),
        (
            "SF_x(UNCHANGED (x + y))",
            "liveness_evaluation",
            255,
            [2, 2, 1, 2],
        ),
        (
            "[]<>(ENABLED (UNCHANGED (x + y)))",
            "liveness_evaluation",
            255,
            [2, 2, 1, 2],
        ),
    ];
    for (property, kind, exit, totals) in cases {
        let tla = format!(
            r"---- MODULE WitnessComparison ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE L WITH v <- x
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Prop == {property}
====
"
        );
        let (spec, cfg) = write_spec(
            dir.path(),
            "WitnessComparison",
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        );
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let (code, v) =
                crate::support::check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
            let at = format!("{property} on {backend}: {v}");
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], kind, "{at}");
            assert!(v["violation"].is_null(), "{at}");
            let t = stop_totals(&v);
            let got = ["generated", "distinct", "queue", "depth"].map(|k| t[k].as_u64());
            assert_eq!(got, totals.map(Some), "{at}");
        }
    }
}

/// TLC classifies the missing primed slot of an instantiated variable like a missing
/// state variable in a witness comparison (exit 255, one initial state still queued)
#[test]
fn instantiated_enabled_reports_unassigned_witness_slot() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Leaf.tla"),
        r"---- MODULE Leaf ----
EXTENDS Integers
VARIABLE v
Can == ENABLED (UNCHANGED (v + 1))
====
",
    )
    .unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "InstanceEnabled",
        r"---- MODULE InstanceEnabled ----
EXTENDS Integers
VARIABLE x
I == INSTANCE Leaf WITH v <- x
Init == x = 0
Next == x' = 1 - x
Prop == [](I!Can ~> x = 1)
====
",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) =
            crate::support::check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
        let at = format!("{backend}: {v}");
        assert_eq!(code, Some(255), "{at}");
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
        assert!(v["violation"].is_null(), "{at}");
        let totals = stop_totals(&v);
        let got = ["generated", "distinct", "queue", "depth"].map(|k| totals[k].as_u64());
        assert_eq!(got, [Some(1); 4], "{at}");
        let trace = v["trace"].as_array().unwrap_or_else(|| panic!("{at}"));
        assert_eq!(trace.len(), 1, "{at}");
        assert_eq!(trace[0]["vars"], serde_json::json!({"x": 0}), "{at}");
    }
}

/// An initial liveness atom whose `ENABLED` body reads an unassigned primed variable
/// (`<>~ENABLED (x' > x)`) raises `EC.TLC_EVAL_ID_UNDEFINED` (exit 151) in TLC with
/// 1 state generated, 1 distinct, 1 left on queue, depth 1. Both the interpreter and the
/// compiled backends agree on exit 151 so cold auto checks report 151 rather than disputing
#[test]
fn init_liveness_undefined_prime_exits_151() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "InitLiveUndef",
        "---- MODULE InitLiveUndef ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == (x = 0 /\\ x' = 1) \\/ UNCHANGED x\nSpec == Init /\\ [][Next]_x\nInv == x = 0\nProp == <>~ENABLED (x' > x)\n====\n",
        "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n",
    );
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&spec, &conf, b, &[]);
        let at = format!("InitLiveUndef on {b}: {v}");
        assert_eq!(code, Some(151), "{at}");
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
        let t = stop_totals(&v);
        let got = ["generated", "distinct", "queue", "depth"].map(|k| t[k].as_u64());
        assert_eq!(got, [Some(1); 4], "{at}");
    }
}

/// TLC 2026.11.28 finds the last of 257 candidates (exit 13, 2 generated, 2 distinct, s = {}
/// then {257}), as each compiled check does whatever its staging budget
#[test]
fn a_raised_staging_budget_checks_the_last_step_candidate() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, conf) = write_spec(
        dir.path(),
        "Step",
        r"---- MODULE Step ----
EXTENDS Naturals
VARIABLE s
Init == s = {}
Next == s' = {257}
TypeOK == s \subseteq 1..257
Check == [][\A i \in s' : i # 257]_s
====
",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nPROPERTY Check\n",
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let args = [
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ];
        for budget in [&[][..], &["--max-temps", "8000000"], &["--max-temps", "0"]] {
            let out = run(&[&args[..], budget].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(13), "{backend} {budget:?}: {v}");
            assert_eq!(v["violation"]["property"], "Check", "{v}");
            assert_eq!(crate::support::stopped_counts(&v), (2, 2, 2), "{v}");
            let trace: Vec<_> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| &s["tla"]["s"])
                .collect();
            assert_eq!(trace, ["{}", "{257}"], "{v}");
        }
    }
}

/// A subscript over two states of a step: the steps the behaviors take, the subscript and the
/// action of a weak fairness PROPERTY
struct Subscript {
    name: &'static str,
    step: &'static str,
    prop: &'static str,
}

/// TLC evaluates all of a fairness subscript in the first state, then all of it in the second,
/// and only then compares the two. `Drop` leaves x unassigned and `1 \div (x - x)` divides by
/// zero, so an error that names x would be one TLC never reaches
const SUBSCRIPT_ERRORS: [Subscript; 5] = [
    Subscript {
        name: "SubscriptTuple",
        step: "Next",
        prop: r"WF_<<x, 1 \div (x - x)>>(Drop)",
    },
    Subscript {
        name: "SubscriptAssigned",
        step: "Next",
        prop: r"WF_<<x, 1 \div (x - x)>>(Drop /\ x' = x)",
    },
    Subscript {
        name: "SubscriptNested",
        step: "Next",
        prop: r"WF_<<<<x, y>>, <<y, 1 \div (x - x)>>>>(Drop)",
    },
    Subscript {
        name: "SubscriptNamed",
        step: "Next",
        prop: "WF_v(Drop)",
    },
    Subscript {
        name: "SubscriptLet",
        step: "Next",
        prop: r"WF_(LET w == <<x, 1 \div (x - x)>> IN w)(Drop)",
    },
];

/// `Mix` turns y from 0 to a string, which TLC cannot compare. It compares tuples member by
/// member and stops at the first difference, so x before y hides that error
const SUBSCRIPT_CYCLES: [Subscript; 3] = [
    Subscript {
        name: "SubscriptPlain",
        step: "Next",
        prop: "WF_<<x, y>>(Next)",
    },
    Subscript {
        name: "SubscriptHides",
        step: "Mix",
        prop: "WF_<<x, y>>(Mix)",
    },
    Subscript {
        name: "SubscriptHidesNested",
        step: "Mix",
        prop: "WF_<<<<x, 1>>, <<y>>>>(Mix)",
    },
];

/// The exit and report of the subscript `case` on the interpreter and on each backend in every
/// storage mode
fn subscript_runs(case: &Subscript) -> Vec<(String, Option<i32>, serde_json::Value)> {
    let Subscript { name, step, prop } = case;
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!(
        r#"---- MODULE {name} ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Mix == x' = 1 - x /\ y' = IF x = 0 THEN "s" ELSE 0
Drop == y' = 0
v == <<x, 1 \div (x - x)>>
Spec == Init /\ [][{step}]_<<x, y>>
Prop == {prop}
====
"#
    );
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
    let spill = dir.path().join("spill");
    let modes: [&[&str]; 3] = [
        &["--threads", "1"],
        &["--threads", "1", "--spill", arg(&spill), "--spill-ram", "0"],
        &["--threads", "1", "--compact", "16"],
    ];
    let mut out = Vec::new();
    for b in BACKENDS {
        for extra in modes {
            let _ = std::fs::remove_dir_all(&spill);
            let args: Vec<String> = extra.iter().map(|s| s.to_string()).collect();
            let (code, v) = crate::support::check(&spec, &conf, b, &args);
            let at = format!("{name} {b} {extra:?}: {v}");
            out.push((at, code, v));
        }
    }
    let (code, v) = crate::support::check(&spec, &conf, "interp", &[]);
    out.push((format!("{name} interp: {v}"), code, v));
    out
}

/// The error in the subscript, read in the state itself, comes before the successor's missing
/// variable on every backend: TLC 2026.12.06 (`-workers 1`) stops at exit 255 with 2 states
/// generated, 2 distinct, 1 on the queue, depth 2 and the initial state as its trace
#[test]
fn a_tuple_subscript_is_evaluated_whole_in_each_state() {
    for case in &SUBSCRIPT_ERRORS {
        for (at, code, v) in subscript_runs(case) {
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}");
            let s = stop_totals(&v);
            let got = ["generated", "distinct", "queue", "depth"].map(|k| s[k].as_u64());
            assert_eq!(got, [2, 2, 1, 2].map(Some), "{at}");
            let vars: Vec<_> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {at}"))
                .iter()
                .map(|s| s["vars"].clone())
                .collect();
            assert_eq!(vars, [serde_json::json!({"x": 0, "y": 0})], "{at}");
        }
    }
}

/// A subscript that evaluates in both states is compared as before, and a difference hides the
/// members after it that TLC could not compare: TLC reports the behavior that stutters forever
/// (exit 13, 3 generated, 2 distinct)
#[test]
fn a_tuple_subscript_is_compared_up_to_its_first_difference() {
    for case in &SUBSCRIPT_CYCLES {
        for (at, code, v) in subscript_runs(case) {
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["result"], "violation", "{at}");
            assert_eq!(v["violation"]["kind"], "temporal", "{at}");
            assert_eq!(v["violation"]["property"], "Prop", "{at}");
            assert_eq!(counts(&v), (2, 3, 2), "{at}");
        }
    }
}

/// A deferred filter uses the control of the operand that captured it. Nested ENABLED
/// starts a fresh witness search, even when a filter evaluated earlier tried a different
/// unassigned variable. TLC stops in Init for each case
#[test]
fn lazy_witness_comparisons_preserve_evaluation_control() {
    let dir = tempfile::tempdir().unwrap();
    let lazy = r"{k \in SUBSET {1} : k = {x}}";
    let nested = r"IF x = 0 THEN <<{}, FALSE>>
        ELSE <<{a \in {k \in SUBSET {1} : k = {y}} : TRUE}, ENABLED (z' > z)>>";
    let cases = [
        (format!("UNCHANGED ({lazy})"), 255, None),
        (format!("<<TRUE>>_({lazy})"), 255, None),
        (format!("[FALSE]_({lazy})"), 255, None),
        (
            r"x' = 1 /\ UNCHANGED (IF x = 0 THEN 0 ELSE
                ENABLED (y' = 0 /\ UNCHANGED ({k \in SUBSET {1} : k = {y}})))"
                .into(),
            151,
            Some("y"),
        ),
        (format!(r"x' = 1 /\ UNCHANGED ({nested})"), 151, Some("z")),
        (format!("<<x' = 1>>_({nested})"), 151, Some("z")),
    ];
    for (action, exit, undefined) in cases {
        let tla = format!(
            r"---- MODULE LazyWitnessControl ----
EXTENDS Integers
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == x' = 1 - x /\ y' = y /\ z' = z
Prop == [](ENABLED ({action}) ~> x = 1)
====
"
        );
        let (spec, cfg) = write_spec(
            dir.path(),
            "LazyWitnessControl",
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) =
                crate::support::check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
            let at = format!("{action} on {backend}: {v}");
            // Compiled checks decline filters with uncertain fault order and ENABLED
            // on a partially assigned witness. Cold auto must answer either case
            if left_to_interpreter(&at, (backend, &[]), true, code, &v) {
                continue;
            }
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
            assert!(v["violation"].is_null(), "{at}");
            let totals = stop_totals(&v);
            let got = ["generated", "distinct", "queue", "depth"].map(|k| totals[k].as_u64());
            assert_eq!(got, [Some(1); 4], "{at}");
            if let Some(name) = undefined {
                let message = v["error"]["message"].as_str().unwrap();
                assert_eq!(
                    message.lines().next().unwrap(),
                    format!(
                        "In evaluation, the identifier {name} is either undefined or not an operator."
                    ),
                    "{at}"
                );
            }
        }
    }
}

/// TLC reports the initial state on a runtime error, but omits it for a module error
#[derive(Clone, Copy)]
enum DeferredAtom {
    Undefined,
    Incomplete,
    Membership,
    Runtime,
    Module,
    Successor,
    Pass,
}

fn check_deferred_atom(init: &str, next: &str, action: &str, goal: &str, want: DeferredAtom) {
    check_witness_atom(init, next, action, goal, want, AtomSupport::Interpreter);
}

#[derive(Clone, Copy)]
enum AtomSupport {
    Interpreter,
    All,
}

fn check_witness_atom(
    init: &str,
    next: &str,
    action: &str,
    goal: &str,
    want: DeferredAtom,
    support: AtomSupport,
) {
    let dir = tempfile::tempdir().unwrap();
    let (update, guard, kind, totals) = match want {
        DeferredAtom::Successor => ("1 - y", r"y = 1 /\ ", "liveness_evaluation", [2, 2, 1, 2]),
        _ => ("y", "", "temporal_evaluation", [1; 4]),
    };
    let tla = format!(
        r"---- MODULE DeferredWitness ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, y
Init == x = {init} /\ y = 0
Next == x' = {next} /\ y' = {update}
Prop == [](({guard}ENABLED ({action})) ~> {goal})
====
"
    );
    let (spec, cfg) = write_spec(
        dir.path(),
        "DeferredWitness",
        &tla,
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) =
            crate::support::check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
        let at = format!("{action} on {backend}: {v}");
        let deferred = matches!(support, AtomSupport::Interpreter);
        if left_to_interpreter(&at, (backend, &[]), deferred, code, &v) {
            continue;
        }
        assert!(v["violation"].is_null(), "{at}");
        let (exit, first_line) = match want {
            DeferredAtom::Pass => {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(counts(&v), (1, 2, 1), "{at}");
                continue;
            }
            DeferredAtom::Undefined => (
                151,
                Some("In evaluation, the identifier y is either undefined or not an operator."),
            ),
            DeferredAtom::Incomplete => (
                255,
                Some(
                    "The action formula A appearing in a WF_v(A) or SF_v(A) operator does not \
                     specify the primed value of the variable y occurring in the state formula v.",
                ),
            ),
            DeferredAtom::Membership => (255, Some("Cannot decide if element:")),
            DeferredAtom::Module | DeferredAtom::Runtime | DeferredAtom::Successor => (255, None),
        };
        assert_eq!(code, Some(exit), "{at}");
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], kind, "{at}");
        let t = stop_totals(&v);
        let got = ["generated", "distinct", "queue", "depth"].map(|k| t[k].as_u64());
        assert_eq!(got, totals.map(Some), "{at}");
        if matches!(want, DeferredAtom::Module) {
            assert!(v["trace"].is_null(), "{at}");
            continue;
        }
        if let Some(line) = first_line {
            let message = v["error"]["message"].as_str().unwrap();
            assert_eq!(message.lines().next(), Some(line), "{at}");
        }
        let trace = v["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 1, "{at}");
        let x = if init == FUNCTION { "<<0>>" } else { init };
        assert_eq!(
            trace[0]["tla"],
            serde_json::json!({"x": x, "y": "0"}),
            "{at}"
        );
    }
}

const FUNCTION: &str = r"[k \in {1} |-> 0]";

/// UNION passes through module errors, while filter membership raises a runtime error
#[test]
fn deferred_filter_errors_depend_on_the_operation() {
    let filters = r"{{k \in SUBSET {1} : 1 \div 0 = 1}}";
    for set in [r"{s \in SUBSET {1} : 1 \div 0 = 1}", filters] {
        let action = format!(r"[{{1}} -> UNION {set}] = {{}}");
        check_deferred_atom("0", "1 - x", &action, "x = 1", DeferredAtom::Module);
    }
    for body in [r"1 \div 0 = 1", r#"Assert(FALSE, "boom")"#] {
        let action = format!(r"\E s \in {filters} : {{j \in SUBSET {{1}} : {body}}} \in s");
        check_deferred_atom("0", "1 - x", &action, "x = 1", DeferredAtom::Runtime);
    }
}

/// The initial check keeps FastTool's exception since replay skips a known state
/// A later check reports the predecessor for both runtime and module errors
#[test]
fn deferred_values_in_the_initial_state_and_successor() {
    use AtomSupport::{All, Interpreter};
    use DeferredAtom::{Module, Successor, Undefined};

    let check = |init, action: &str, initial, support| {
        check_witness_atom(init, "x", action, "y = 1", initial, support);
        check_witness_atom(init, "x", action, "y = 0", Successor, support);
    };
    for (init, read) in [
        (FUNCTION, r"UNCHANGED (x = [k \in {1} |-> 0])"),
        ("<<0>>", "UNCHANGED (Head(x))"),
        (FUNCTION, r"x' = [k \in {1} |-> 0]"),
    ] {
        check(
            init,
            &format!(r"x' = [k \in {{1}} |-> y'] /\ {read}"),
            Undefined,
            All,
        );
    }
    check(
        "0",
        r"\E f \in {[k \in {1, 2} |-> 1 \div 0]} : f[1] = 0",
        Module,
        All,
    );

    // the outer set can be built before the witness is read or inside UNCHANGED
    let filter = r"{k \in Nat : k = y'}";
    for (key, outer) in [
        ("1", r"$ \ {2}"),
        ("1", r"$ \cap Nat"),
        ("1", r"$ \cup {2}"),
        ("1", "UNION {$}"),
        ("{1}", "SUBSET ($)"),
        ("<<1,1>>", r"($) \X Nat"),
        ("[a |-> 1]", "[a : $]"),
        ("<<1>>", "[{1} -> $]"),
    ] {
        let stored = outer.replace('$', filter);
        let inline = outer.replace('$', "x");
        check(
            "{}",
            &format!(r"x' = ({stored}) /\ UNCHANGED ({key} \in x)"),
            Undefined,
            Interpreter,
        );
        check(
            "{}",
            &format!(r"x' = {filter} /\ UNCHANGED ({key} \in ({inline}))"),
            Undefined,
            Interpreter,
        );
    }
}

/// Application takes the caller's control, while EXCEPT and filter membership keep
/// the captured control. The witness has no y even when the caller's state has one
#[test]
fn deferred_witness_reads_use_the_control_of_the_operation() {
    use DeferredAtom::{Incomplete, Undefined};

    check_deferred_atom(
        "0",
        "1 - x",
        r"x' = 1 /\ UNCHANGED (IF x = 0 THEN FALSE ELSE
            \E f \in {[k \in Nat |-> y]} : ENABLED (f[1] = 0))",
        "x = 1",
        Undefined,
    );
    for (read, want) in [
        ("UNCHANGED (x[1])", Incomplete),
        ("UNCHANGED ([x EXCEPT ![1] = @ + 1][1])", Undefined),
        ("x'[1] = 0", Undefined),
    ] {
        let action = format!(r"x' = [k \in Nat |-> y'] /\ {read}");
        check_deferred_atom(FUNCTION, "x", &action, "y = 1", want);
    }
    check_deferred_atom(
        "{}",
        "x",
        r"x' = {k \in Nat : k = y'} /\ UNCHANGED (1 \in x)",
        "y = 1",
        Undefined,
    );
    check_deferred_atom(
        "0",
        "x",
        r"\E s \in {{k \in Nat : k = y'}} : 1 \in {i \in s : TRUE}",
        "y = 0",
        Undefined,
    );
}

#[test]
fn deferred_witness_module_errors_keep_their_source() {
    use DeferredAtom::{Membership, Module, Pass, Runtime};

    // a composite set passes through the module error from Nat under FastTool
    for action in [
        r#""a" \in (Nat \ {2})"#,
        r#""a" \in (Nat \cap Nat)"#,
        r#""a" \in UNION {Nat}"#,
    ] {
        check_witness_atom("{}", "x", action, "y = 1", Module, AtomSupport::All);
    }
    // SetPredValue catches errors from either test, including nested composite sets
    for action in [
        r"1 \in {k \in Nat : 1 \div 0 = k}",
        r#"1 \in {k \in Nat : "a" \in (Nat \ {2})}"#,
        r#""a" \in {k \in Nat : TRUE}"#,
    ] {
        check_witness_atom("{}", "x", action, "y = 1", Membership, AtomSupport::All);
    }
    check_witness_atom(
        "{}",
        "x",
        r#""a" \in {k \in (Nat \ {2}) : TRUE}"#,
        "y = 1",
        Runtime,
        AtomSupport::All,
    );
    for action in [
        r#"x' = (Nat \ {2}) /\ UNCHANGED ("a" \in x)"#,
        r#"x' = SUBSET Nat /\ UNCHANGED ({"a"} \in x)"#,
    ] {
        check_deferred_atom("{}", "x", action, "y = 1", Module);
    }

    for (body, application, membership) in [
        (r"1 \div 0 = k", Module, Membership),
        (r#"1 < "a""#, Module, Membership),
        (r"1 \div k = 1", Pass, Pass),
    ] {
        let apply = format!(r"\E f \in {{[k \in Nat |-> {body}]}} : f[1] = TRUE");
        let member = format!(r"\E s \in {{{{k \in Nat : {body}}}}} : 1 \in s");
        check_deferred_atom("0", "x", &apply, "y = 0", application);
        check_deferred_atom("0", "x", &member, "y = 0", membership);
    }
}

/// A module's Java calls its operator argument under `EvalControl.Clear`, so a variable an
/// ENABLED witness leaves unassigned is an undefined identifier there even inside UNCHANGED,
/// and `MethodValue.eval` raises its own error for it, which exits 255 where the bare error
/// exits 151
#[test]
fn java_callbacks_in_a_witness_read_unassigned_variables_as_undefined() {
    let undefined = "In evaluation, the identifier y is either undefined or not an operator";
    let subscript = "does not specify the primed value of the variable y";
    for (action, want) in [
        (
            r"UNCHANGED (SelectSeq(<<1, 2>>, LAMBDA q : q = y))",
            Some(undefined),
        ),
        (
            r"UNCHANGED (SortSeq(<<1, 2>>, LAMBDA a, b : a < b + y))",
            Some(undefined),
        ),
        (
            r"SelectSeq(<<1, 2>>, LAMBDA q : q = y') = <<>>",
            Some(undefined),
        ),
        (
            r"SortSeq(<<1, 2>>, LAMBDA a, b : a < y') = <<>>",
            Some(undefined),
        ),
        // the same read outside the callback is TLC's error for an unassigned subscript
        (r"UNCHANGED {k \in {1} : k = y}", Some(subscript)),
        (r"UNCHANGED (SelectSeq(<<1, 2>>, LAMBDA q : q = 1))", None),
        (r"UNCHANGED (SortSeq(<<2, 1>>, LAMBDA a, b : a < b))", None),
    ] {
        let tla = format!(
            r"---- MODULE Callback ----
EXTENDS Integers, Sequences, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
P == [](ENABLED (x' = 1 /\ {action}) ~> x = 1)
====
"
        );
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, cfg) = write_spec(
            dir.path(),
            "Callback",
            &tla,
            "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) =
                crate::support::check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
            let at = format!("{action} on {backend}: {v}");
            // explicit compiled backends have no operand plan for this Java method
            if left_to_interpreter(&at, (backend, &[]), action.contains("SortSeq"), code, &v) {
                continue;
            }
            let Some(message) = want else {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(counts(&v), (2, 3, 2), "{at}");
                continue;
            };
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            let said = v["error"]["message"].as_str().unwrap_or_default();
            assert!(said.contains(message), "{at}");
            let t = stop_totals(&v);
            let got = ["generated", "distinct"].map(|k| t[k].as_u64());
            assert_eq!(got, [1, 1].map(Some), "{at}");
        }
    }
}

/// TLC takes an action with no subscript where the formula it stands in simplifies away, and
/// evaluates it as it stands on each step of the lasso that violates another property. The
/// replay once gave it its own body for a subscript, so a step it is false on, the cycle's
/// stutter included, evaluated that body again on each side. A compiled search
/// refuses to replay a lasso whose formulas print, and the default check answers where its
/// interpreter finishes first
#[test]
fn an_action_with_no_subscript_is_evaluated_alone_on_a_lasso() {
    for (stated, property, prints) in [
        (
            r"([]Below(2)) \/ TRUE",
            "Late",
            &["<<0>>", "<<1>>", "<<2>>"][..],
        ),
        (
            r"([]Below(3)) \/ TRUE",
            "Late",
            &["<<0>>", "<<1>>", "<<2>>", "<<3>>"],
        ),
        (
            r"([]<>Below(9)) \/ TRUE",
            "Late",
            &["<<0>>", "<<1>>", "<<2>>", "<<3>>"],
        ),
        (
            r"([]Below(3) /\ FALSE) \/ <>(x = 0)",
            "Late",
            &["<<0>>", "<<1>>", "<<2>>", "<<3>>"],
        ),
        (
            r"([]Below(3) /\ FALSE) \/ <>(x = 8)",
            "Stated",
            &["<<0>>", "<<1>>", "<<2>>", "<<3>>"],
        ),
        (r"TRUE \/ []Below(2)", "Late", &[]),
    ] {
        for (print, prints) in [(r"PrintT(<<x>>) /\ ", prints), ("", &[])] {
            let tla = format!(
                r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Ignore(a) == TRUE
Below(n) == {print}x < n /\ Ignore(x')
Stated == {stated}
Late == <>(x = 9)
====
"
            );
            let cfg = "INIT Init\nNEXT Next\nPROPERTIES Stated Late\nCHECK_DEADLOCK FALSE\n";
            for (run, code, v) in check_every_run(&tla, cfg, &[], &[]) {
                let at = format!("{run:?} {print}{stated}");
                if code == Some(1) && !print.is_empty() && !matches!(run, Run::Interp) {
                    assert_refused(&at, code, &v, "runner");
                    continue;
                }
                assert_eq!(code, Some(13), "{at}: {v}");
                assert_eq!(counts(&v), (4, 4, 4), "{at}: {v}");
                assert_eq!(v["violation"]["kind"], "temporal", "{at}: {v}");
                assert_eq!(v["violation"]["property"], property, "{at}: {v}");
                assert_eq!(v["prints"], serde_json::json!(prints), "{at}: {v}");
            }
        }
    }
}
