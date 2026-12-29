//! TLC's successor walk once every variable is assigned: it tests the conjuncts still to come,
//! the instances of an action-level `\A` among them, as Booleans, so a disjunct after one that
//! holds is never evaluated (Tool.java `getNextStatesAllAssigned`), in Next and in the first
//! action of a composition, a fairness condition's included. It takes that shortcut only where
//! it warns, so `warpspec tlc -nowarning` walks them as actions, as TLC does

use std::path::Path;
use std::process::{Command, Output};

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{EVERY_BACKEND, forced};
use crate::harness::{SelectCpu, cache_dir, counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The second instance of the `\A` comes once x' is assigned, and its first disjunct holds
const FORALL: &str = r"---- MODULE CdotForall ----
EXTENDS Integers
VARIABLE x
Init == x = 0
A == \A i \in {1, 2}: IF i = 1 THEN x' = x ELSE (x' = x \/ 1 \div 0 = x')
B == x' = x + 1
C == A \cdot B
Next == x = 0 /\ C
Plain == x = 0 /\ A
Step == x = 0 /\ x' = 1
Prop == [][C]_x
====
";

/// TLC: no error with `NEXT Plain` (1 distinct, 2 generated, depth 1), with `NEXT Next`,
/// where the `\A` is a composition's first action (2, 3, 2), and with the composition as a
/// PROPERTY over `NEXT Step` (2, 2, 2)
#[test]
fn the_instances_of_a_forall_after_every_assignment_are_booleans() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, _) = write_spec(dir.path(), "CdotForall", FORALL, "");
    let cases = [
        ("NEXT Plain\n", (1, 2, 1), None),
        (
            "NEXT Next\n",
            (2, 3, 2),
            Some(Decline::Generation("an unsupported action entry")),
        ),
        (
            "NEXT Step\nPROPERTY Prop\n",
            (2, 2, 2),
            Some(Decline::Generation(
                "an action-level or temporal form as a value",
            )),
        ),
    ];
    for b in EVERY_BACKEND {
        for (next, want, decline) in cases {
            let cfg = dir.path().join("CdotForall.cfg");
            std::fs::write(&cfg, format!("INIT Init\n{next}CHECK_DEADLOCK FALSE\n"))
                .expect("write the config");
            let out = run(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            if forced(b)
                && let Some(why) = decline
            {
                assert_declined(b, out.status.code(), &v, why);
                continue;
            }
            assert_eq!(out.status.code(), Some(0), "{next:?} {b}: {v}");
            assert_eq!(counts(&v), want, "{next:?} {b}: {v}");
        }
    }
}

/// `warpspec tlc` on `name`'s spec and cfg under `dir` with `flags`, on `backend`
fn tlc(dir: &Path, name: &str, backend: &str, flags: &[&str]) -> Output {
    let spec = dir.join(format!("{name}.tla"));
    let cfg = dir.join(format!("{name}.cfg"));
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("tlc")
        .args(flags)
        .args(["-workers", "1", "-config", arg(&cfg), arg(&spec)])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .cpu_backend_env(backend)
        .output()
        .expect("run warpspec tlc")
}

/// TLC's closing count line, as `(generated, distinct)`
fn totals(out: &Output) -> Option<(u64, u64)> {
    let text = String::from_utf8_lossy(&out.stdout);
    text.lines().find_map(|l| {
        let (generated, rest) = l.split_once(" states generated, ")?;
        let (distinct, _) = rest.split_once(" distinct states found")?;
        Some((generated.parse().ok()?, distinct.parse().ok()?))
    })
}

/// TLC generates the successor of each state once (3 states generated, 2 distinct), and under
/// -nowarning walks the second conjunct's disjunction as actions, generating it twice (5, 2)
#[test]
fn nowarning_walks_assigned_conjuncts_as_actions() {
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(
        dir.path(),
        "WarnCount",
        "---- MODULE WarnCount ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x /\\ (x' = 1 - x \\/ x' # x)\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for b in BACKENDS {
        for (flags, want) in [(&[][..], (3, 2)), (&["-nowarning"][..], (5, 2))] {
            let out = tlc(dir.path(), "WarnCount", b, flags);
            let at = format!("{b} {flags:?}: {}", String::from_utf8_lossy(&out.stderr));
            assert_eq!(out.status.code(), Some(0), "{at}");
            assert_eq!(totals(&out), Some(want), "{at}");
        }
    }
}

/// TLC passes (3 states generated, 2 distinct), and under -nowarning reaches `1 \div 0` on
/// the first state and stops (exit 255, 2 generated, 2 distinct). Every backend matches TLC's
/// exit and counts under -nowarning
#[test]
fn nowarning_reaches_an_error_the_shortcut_skips() {
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(
        dir.path(),
        "WarnAssigned",
        "---- MODULE WarnAssigned ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 /\\ (x' = 1 \\/ 1 \\div 0 = x')\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for b in BACKENDS {
        let out = tlc(dir.path(), "WarnAssigned", b, &[]);
        assert_eq!(out.status.code(), Some(0), "{b}");
        assert_eq!(totals(&out), Some((3, 2)), "{b}");
        let out = tlc(dir.path(), "WarnAssigned", b, &["-nowarning"]);
        let err = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(255), "{b}: {err}");
        assert_eq!(totals(&out), Some((2, 2)), "{b}: {err}");
        assert!(
            err.contains(r"The second argument of \div is 0") || err.contains(r"1 \div 0"),
            "{b}: {err}"
        );
    }
}

/// A composition in a fairness condition whose first action assigns x and then has a
/// disjunction whose second branch divides by zero
const FAIR: &str = r"---- MODULE FairAssigned ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 2 \/ UNCHANGED x
NextOne == x' = 1 \/ UNCHANGED x
A == x' = 1 /\ (TRUE \/ (x' = 1 \div x))
B == x' = x + 1
BOne == x' = 1
Spec == Init /\ [][Next]_x /\ WF_x(A \cdot B)
SpecOne == Init /\ [][NextOne]_x /\ WF_x(A \cdot BOne)
Goal == <>(x = 2)
GoalOne == <>(x = 1)
====
";

/// TLC tests the disjunction as a Boolean and never divides: `Spec` passes (5 states
/// generated, 2 distinct), and `SpecOne` violates `GoalOne` on a behavior that stutters at
/// x = 0, as `A \cdot BOne` is never enabled there (exit 13)
#[test]
fn a_composition_in_a_fairness_condition_takes_the_shortcut() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cases = [
        ("SPECIFICATION Spec\nPROPERTY Goal\n", 0),
        ("SPECIFICATION SpecOne\nPROPERTY GoalOne\n", 13),
    ];
    for b in EVERY_BACKEND {
        for (cfg, exit) in cases {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                if b == "interp" && !extra.is_empty() {
                    continue;
                }
                let (spec, conf) = write_spec(dir.path(), "FairAssigned", FAIR, cfg);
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
                let at = format!("{cfg:?} {b} {extra:?}: {v}");
                if forced(b) || !extra.is_empty() {
                    assert_declined(
                        &at,
                        out.status.code(),
                        &v,
                        Decline::Generation("an unsupported action entry"),
                    );
                    continue;
                }
                assert_eq!(out.status.code(), Some(exit), "{at}");
                if exit == 0 {
                    assert_eq!(counts(&v), (2, 5, 2), "{at}");
                } else {
                    assert_eq!(v["violation"]["property"], "GoalOne", "{at}");
                    let lasso = &v["lasso_trace"];
                    assert!(lasso.is_object(), "{at}");
                }
            }
        }
    }
}
