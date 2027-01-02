//! INSTANCE, EXTENDS and LOCAL scoping end to end, on the small models in
//! `tests/specs/instance`: named, parameterized and nested instances called as `M!Op`,
//! `P(k)!Op` and `N!O!Op`, WITH substitutions of constants, variables and infix, prefix and
//! postfix operator constants, the standard modules through a named instance (`Q!Len`, `R!+`,
//! `I!-.`, `T!:>`) whatever the spec defines, binds or substitutes under those names, infix,
//! prefix and postfix operators that LOCAL keeps apart across EXTENDS, bare INSTANCEs and an
//! instance's own EXTENDS, and operator symbols a module, a parameter or WITH binds, actions
//! among them
//!
//! Each model's ASSUMEs pin the values TLC computes, so a wrong reading of an operator stops
//! the check, and its counts are TLC's (2026.12.01, rev faafd17). With TLC's jar at hand
//! (`TLA2TOOLS_JAR`, or `tools/tla2tools.jar`) and `java` on the PATH, `the_counts_are_tlcs`
//! runs TLC on every model and checks them; TLC is a dev-time oracle only

#[path = "support/harness.rs"]
mod harness;

use std::path::PathBuf;
use std::process::Command;

use harness::{counts, json, repo, run, stdout};

const DIR: &str = "tests/specs/instance";

/// Each model with TLC's distinct and generated states and the depth of its search
const CASES: &[(&str, (u64, u64, u64))] = &[
    // M!++, M!-., M!^+, P(k)!++, N!O!++ and M!+ through the Naturals M extends
    ("NamedSymbolic", (49, 148, 7)),
    // Q == INSTANCE Sequences and the other standard modules, LOCAL L among them
    ("StdInstance", (8, 9, 8)),
    // two extended modules' LOCAL ++ and -., beside Integers' -. and Sequences' Len
    ("LocalSymbolic", (4, 5, 4)),
    // WITH ** <- *, -. <- LAMBDA a : 50 - a, ^# <- Twice, and the like
    ("SubstSymbolic", (2, 3, 2)),
    // a bare INSTANCE's ++, -. and ^+ under their symbols
    ("BareSymbolic", (7, 8, 7)),
    // a LOCAL H and ** of GroupA, which GroupM, extending it, defines again, under a named and a
    // bare INSTANCE of GroupM and an EXTENDS of GroupA, and GroupL's LOCAL INSTANCE's %%
    ("GroupLocal", (3, 4, 3)),
    // N!Nat and Q!Len beside this module's Nat and a parameter Len(_), and a parameter -. _
    // that -i applies in a quantifier's body
    ("StdCapture", (2, 3, 2)),
    // the cfg's Len <- Over, which Q!Len keeps out of
    ("StdOverride", (2, 3, 2)),
    // an instance's -2 under Integers, beside this module's LOCAL -.
    ("NegScope", (3, 4, 3)),
    // -x and x ++ 0 whose definitions are actions
    ("SymbolAction", (3, 7, 3)),
    // an extended module's LOCAL + and Len, which neither its instance's copies of 1 + 2 and
    // Len nor this module's own + (passed on by WITH ** <- +) read
    ("CopiedSymbols", (2, 3, 2)),
    // an extended module's LOCAL Len that WITH F <- Len and an implicit Len <- Len pass on,
    // beside named, nested and parameterized copies that read Sequences' Len
    ("CopiedLocal", (2, 3, 2)),
    // the cfg's Applied <- Len, which reads Sequences' Java over this module's own Len
    ("StdReplaced", (2, 3, 2)),
    // a LET INSTANCE whose body nests another of a module with a fairness condition neither
    // reads, with the cfg's F <- Replacement
    ("NestLet", (2, 3, 2)),
];

#[test]
fn instances_check_as_tlc_does() {
    std::thread::scope(|s| {
        let runs: Vec<_> = CASES
            .iter()
            .map(|(spec, want)| {
                s.spawn(move || {
                    let path = format!("{DIR}/{spec}.tla");
                    (spec, want, run(&["check", &path, "--cpu", "--json"]))
                })
            })
            .collect();
        for r in runs {
            let (spec, want, out) = r.join().expect("the check finished");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{spec}: {v}");
            assert_eq!(v["result"], "ok", "{spec}: {v}");
            assert_eq!(counts(&v), *want, "{spec}: {v}");
        }
    });
}

#[test]
fn a_cfg_field_names_the_java_method_an_instance_loads() {
    let out = run(&[
        "check",
        &format!("{DIR}/StdInvariant.tla"),
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(151), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "config", "{v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(
        message.starts_with("The invariant of Nat is equal to <Java Method: "),
        "{message}"
    );
}

/// The interpreter does not expand the fairness condition of a LET INSTANCE, so a property
/// that reads one through a nested LET is refused. TLC reports each violated (exit 13)
#[test]
fn a_fairness_condition_a_nested_let_instance_reads_is_refused() {
    for cfg in ["NestFairInner", "NestFairOuter"] {
        for backend in ["interp", "jit"] {
            let out = run(&[
                "check",
                &format!("{DIR}/NestFair.tla"),
                &format!("{DIR}/{cfg}.cfg"),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{cfg} on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{cfg} on {backend}: {v}");
            assert_eq!(
                v["error"]["reason"], "unsupported",
                "{cfg} on {backend}: {v}"
            );
            assert!(
                v["stats"].is_null() && v["violation"].is_null(),
                "{cfg} on {backend}: {v}"
            );
        }
    }
}

/// TLC's jar, when it is at hand
fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

/// The number before `label` in TLC's output, such as `49 distinct states found`
fn tlc_count(out: &str, label: &str) -> Option<u64> {
    out.lines().find_map(|l| {
        let at = l.find(label)?;
        l[..at].split_whitespace().last()?.parse().ok()
    })
}

#[test]
fn the_counts_are_tlcs() {
    let Some(jar) = tlc_jar() else {
        eprintln!("skipped: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java");
        return;
    };
    let meta = tempfile::tempdir().expect("a temporary directory");
    std::thread::scope(|s| {
        let runs: Vec<_> = CASES
            .iter()
            .map(|(spec, want)| {
                let (jar, meta) = (&jar, meta.path());
                s.spawn(move || {
                    let out = Command::new("java")
                        .arg("-cp")
                        .arg(jar)
                        // without -noGenerateSpecTE TLC writes trace specs beside the models
                        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-metadir"])
                        .arg(meta.join(spec))
                        .arg(spec)
                        .current_dir(repo().join(DIR))
                        .output()
                        .expect("run TLC");
                    (spec, want, out)
                })
            })
            .collect();
        for r in runs {
            let (spec, want, out) = r.join().expect("TLC finished");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "TLC {spec}: {text}");
            let got = (
                tlc_count(&text, "distinct states found"),
                tlc_count(&text, "states generated"),
                text.lines().find_map(|l| {
                    l.strip_prefix("The depth of the complete state graph search is ")?
                        .trim_end_matches('.')
                        .parse()
                        .ok()
                }),
            );
            assert_eq!(
                got,
                (Some(want.0), Some(want.1), Some(want.2)),
                "TLC {spec}: {text}"
            );
        }
    });
}
