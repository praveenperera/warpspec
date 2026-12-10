//! `warpspec tlc -lncheck`: `final` checks the temporal PROPERTIES once the state graph is
//! complete, `off` never reports a violation of one, and `default`, TLC's periodic strategy,
//! also checks the graph as it grows, where a level ends once the distinct states reach a
//! checkpoint (65,536 * 4^k), over the states expanded so far, skipping the rest as TLC's
//! periodic check does. Every CPU backend, and the liveness pass with its graph in files,
//! stops at the same checkpoint with the same counterexample and counts
//!
//! TLC's own periodic check runs on a timer, so its counts depend on when it fires; with
//! TLC's jar at hand (`TLA2TOOLS_JAR`, or `tools/tla2tools.jar`) and `java` on the PATH, the
//! verdicts, exit codes and counterexamples are compared with TLC's, and the counts where
//! TLC's do not depend on its timer

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use harness::{cache_dir, repo, stdout};

/// The CPU backends `warpspec tlc` checks liveness on
const BACKENDS: [&str; 3] = ["interp", "jit", "rustc"];

/// Two counters that never stop growing, and a third that cycles only while both are 0: a
/// fair behavior can stay at the first states forever, so `Leaves` is violated by a lasso
/// the first levels hold, while the complete graph is infinite
const GROW: &str = "---- MODULE Grow ----
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\\ y = 0 /\\ z = 0
Next == \\/ x' = x + 1 /\\ UNCHANGED <<y, z>>
        \\/ z' = z + 1 /\\ UNCHANGED <<x, y>>
        \\/ x = 0 /\\ z = 0 /\\ y' = (y + 1) % 3 /\\ UNCHANGED <<x, z>>
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Leaves == <>(x + z > 0)
====
";

/// `GROW` with both counters bounded, so the graph is complete after 189,003 states
const BOUNDED: &str = "---- MODULE Bounded ----
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\\ y = 0 /\\ z = 0
Next == \\/ x < 250 /\\ x' = x + 1 /\\ UNCHANGED <<y, z>>
        \\/ z < 250 /\\ z' = z + 1 /\\ UNCHANGED <<x, y>>
        \\/ x = 0 /\\ z = 0 /\\ y' = (y + 1) % 3 /\\ UNCHANGED <<x, z>>
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Leaves == <>(x + z > 0)
====
";

/// Two bounded counters that fairness drives to their bounds, so `Done` holds. At the first
/// checkpoint the states on the frontier have steps the graph does not hold yet; a check that
/// took them for states with none, where fairness asks for nothing, would find a violation
const REACH: &str = "---- MODULE Reach ----
EXTENDS Naturals
VARIABLES x, z
vars == <<x, z>>
Init == x = 0 /\\ z = 0
IncX == x < 300 /\\ x' = x + 1 /\\ z' = z
IncZ == z < 300 /\\ z' = z + 1 /\\ x' = x
Spec == Init /\\ [][IncX \\/ IncZ]_vars /\\ WF_vars(IncX \\/ IncZ)
Done == <>(x = 300 /\\ z = 300)
====
";

/// The counts `-lncheck default` stops `GROW` and `BOUNDED` with: the level ending past
/// 65,536 distinct states, the next one queued, as TLC counts them when it pauses there
const AT_CHECKPOINT: &str =
    "130422 states generated, 65836 distinct states found, 627 states left on queue.";
const AT_CHECKPOINT_DEPTH: &str = "The depth of the complete state graph search is 210.";

/// The CPU only, for the checks a GPU backend would answer the same
const NO_GPU: &[(&str, &str)] = &[("WARPSPEC_NO_GPU", "1")];

/// A directory holding `specs`, each a module and its cfg
fn specs(specs: &[(&str, &str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("a temporary directory");
    for (name, tla, cfg) in specs {
        std::fs::write(dir.path().join(format!("{name}.tla")), tla).expect("write the spec");
        std::fs::write(dir.path().join(format!("{name}.cfg")), cfg).expect("write the cfg");
    }
    dir
}

/// `warpspec tlc args` in `dir` on the CPU backend `backend`, with `env` set; a GPU backend
/// may run unless `env` sets `WARPSPEC_NO_GPU`
fn tlc_on(backend: &str, dir: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("tlc")
        .args(args)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_CPU_BACKEND", backend)
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .current_dir(dir);
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("run warpspec tlc")
}

/// TLC's jar, when it and `java` are at hand
fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

/// `java tlc2.TLC args` in `dir`, one worker, writing no trace spec beside the models
fn java_tlc(jar: &Path, dir: &Path, args: &[&str]) -> Output {
    Command::new("java")
        .arg("-cp")
        .arg(jar)
        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-metadir"])
        .arg(dir.join("states"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run TLC")
}

/// A counterexample's states, each its `/\ var = value` lines, and the state its cycle goes
/// back to; the steps' action names are left out, as TLC names a step of an anonymous
/// disjunct by its place in the module
fn lasso(text: &str) -> (Vec<Vec<&str>>, Option<&str>) {
    let mut states: Vec<Vec<&str>> = Vec::new();
    let mut back = None;
    for line in text.lines() {
        if line.starts_with("State ") {
            states.push(Vec::new());
        } else if let Some(rest) = line.strip_prefix("Back to state ") {
            back = rest.split(':').next();
        } else if line.starts_with("/\\ ")
            && let Some(s) = states.last_mut()
        {
            s.push(line);
        }
    }
    (states, back)
}

/// The summary lines a run ends with: its counts and depth, not its progress reports
fn summary(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|l| {
            let counts =
                l.starts_with(|c: char| c.is_ascii_digit()) && l.contains("distinct states found");
            counts || l.starts_with("The depth of")
        })
        .collect()
}

/// The lasso TLC and warpspec report for `Leaves`: the first state, then around the cycle
/// of the counter that only cycles there
fn first_states_cycle() -> (Vec<Vec<&'static str>>, Option<&'static str>) {
    let state = |y| match y {
        0 => vec!["/\\ x = 0", "/\\ y = 0", "/\\ z = 0"],
        1 => vec!["/\\ x = 0", "/\\ y = 1", "/\\ z = 0"],
        _ => vec!["/\\ x = 0", "/\\ y = 2", "/\\ z = 0"],
    };
    (vec![state(0), state(1), state(2)], Some("1"))
}

#[test]
fn default_stops_on_a_violation_mid_search_at_the_first_checkpoint() {
    let dir = specs(&[("Grow", GROW, "SPECIFICATION Spec\nPROPERTY Leaves\n")]);
    std::thread::scope(|s| {
        let runs: Vec<_> = BACKENDS
            .iter()
            .map(|&b| (b, &[][..]))
            // the liveness pass with every array it can spill in files
            .chain([("jit", &[("WARPSPEC_LIVE_SPILL_RAM", "0")][..])])
            .chain([("rustc", &[("WARPSPEC_LIVE_SPILL_RAM", "0")][..])])
            .map(|(backend, env)| {
                let dir = dir.path();
                s.spawn(move || {
                    // the order several workers expand a level in changes nothing
                    let out = tlc_on(
                        backend,
                        dir,
                        &["-workers", "4", "-lncheck", "default", "Grow"],
                        env,
                    );
                    (backend, env, out)
                })
            })
            .collect();
        for r in runs {
            let (backend, env, out) = r.join().expect("the check finished");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(13), "{backend} {env:?}: {text}");
            assert!(
                text.contains("Error: Temporal property Leaves was violated."),
                "{backend} {env:?}: {text}"
            );
            assert_eq!(
                lasso(&text),
                first_states_cycle(),
                "{backend} {env:?}: {text}"
            );
            assert_eq!(
                summary(&text),
                [AT_CHECKPOINT, AT_CHECKPOINT_DEPTH],
                "{backend} {env:?}: {text}"
            );
            // the warning that warpspec ignores the strategy is gone
            assert!(!text.contains("-lncheck"), "{backend} {env:?}: {text}");
            // a periodic check runs on the CPU, never on a GPU backend's final-only pass
            assert!(text.contains("on the CPU"), "{backend} {env:?}: {text}");
        }
    });

    // TLC's timer stops it on the same violation, with the same counterexample, though at
    // counts of its own
    let Some(jar) = tlc_jar() else {
        eprintln!(
            "skipped TLC: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java"
        );
        return;
    };
    let out = java_tlc(&jar, dir.path(), &["-lncheck", "default", "Grow"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(13), "TLC: {text}");
    assert!(
        text.contains("Checking temporal properties for the current state space"),
        "TLC: {text}"
    );
    assert!(
        text.contains("Error: Temporal property Leaves was violated."),
        "TLC: {text}"
    );
    assert_eq!(lasso(&text), first_states_cycle(), "TLC: {text}");
}

#[test]
fn final_off_and_default_on_a_complete_graph_with_a_violation() {
    let dir = specs(&[(
        "Bounded",
        BOUNDED,
        "SPECIFICATION Spec\nPROPERTY Leaves\nCHECK_DEADLOCK FALSE\n",
    )]);
    let complete = [
        "376504 states generated, 189003 distinct states found, 0 states left on queue.",
        "The depth of the complete state graph search is 503.",
    ];
    for backend in BACKENDS {
        // once the graph is complete: TLC's counts and counterexample
        let out = tlc_on(
            backend,
            dir.path(),
            &["-workers", "1", "-lncheck", "final", "Bounded"],
            NO_GPU,
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {text}");
        assert_eq!(lasso(&text), first_states_cycle(), "{backend}: {text}");
        assert_eq!(summary(&text), complete, "{backend}: {text}");

        // never: the search runs to its end and passes
        let out = tlc_on(
            backend,
            dir.path(),
            &["-workers", "1", "-lncheck", "off", "Bounded"],
            NO_GPU,
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {text}");
        assert!(
            text.contains("No error has been found"),
            "{backend}: {text}"
        );
        assert_eq!(summary(&text), complete, "{backend}: {text}");

        // as the graph grows: the violation the first checkpoint's graph holds
        let out = tlc_on(
            backend,
            dir.path(),
            &["-workers", "1", "-lncheck", "default", "Bounded"],
            NO_GPU,
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {text}");
        assert_eq!(lasso(&text), first_states_cycle(), "{backend}: {text}");
        assert_eq!(
            summary(&text),
            [AT_CHECKPOINT, AT_CHECKPOINT_DEPTH],
            "{backend}: {text}"
        );

        // without -lncheck, as with `final`, which TLC's default answers the same as when
        // its search ends before its first periodic check
        let out = tlc_on(backend, dir.path(), &["-workers", "1", "Bounded"], NO_GPU);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {text}");
        assert_eq!(summary(&text), complete, "{backend}: {text}");
    }

    let Some(jar) = tlc_jar() else {
        eprintln!(
            "skipped TLC: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java"
        );
        return;
    };
    let out = java_tlc(&jar, dir.path(), &["-lncheck", "final", "Bounded"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(13), "TLC: {text}");
    assert_eq!(lasso(&text), first_states_cycle(), "TLC: {text}");
    assert_eq!(summary(&text), complete, "TLC: {text}");
    let out = java_tlc(&jar, dir.path(), &["-lncheck", "off", "Bounded"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "TLC: {text}");
    assert_eq!(summary(&text), complete, "TLC: {text}");
}

#[test]
fn default_finds_no_violation_where_the_frontier_has_steps_yet_to_come() {
    let dir = specs(&[(
        "Reach",
        REACH,
        "SPECIFICATION Spec\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n",
    )]);
    let complete = [
        "180601 states generated, 90601 distinct states found, 0 states left on queue.",
        "The depth of the complete state graph search is 601.",
    ];
    for backend in BACKENDS {
        for lncheck in ["default", "final", "off"] {
            let out = tlc_on(
                backend,
                dir.path(),
                &["-workers", "1", "-lncheck", lncheck, "Reach"],
                NO_GPU,
            );
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {lncheck}: {text}");
            assert!(
                text.contains("No error has been found"),
                "{backend} {lncheck}: {text}"
            );
            assert_eq!(summary(&text), complete, "{backend} {lncheck}: {text}");
        }
    }
    // with the graph in files, the checkpoint's check reads the arrays the search goes on
    // appending to
    for backend in ["jit", "rustc"] {
        let out = tlc_on(
            backend,
            dir.path(),
            &["-workers", "4", "-lncheck", "default", "Reach"],
            &[("WARPSPEC_LIVE_SPILL_RAM", "0"), NO_GPU[0]],
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{backend} spilled: {text}");
        assert_eq!(summary(&text), complete, "{backend} spilled: {text}");
    }

    // a pass's counts are TLC's whenever its periodic checks run
    let Some(jar) = tlc_jar() else {
        eprintln!(
            "skipped TLC: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java"
        );
        return;
    };
    for lncheck in ["default", "final"] {
        let out = java_tlc(&jar, dir.path(), &["-lncheck", lncheck, "Reach"]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "TLC {lncheck}: {text}");
        assert_eq!(summary(&text), complete, "TLC {lncheck}: {text}");
    }
}

/// A counter whose behaviors may stop anywhere, as no fairness drives it, checked by a VIEW
const VIEWED: &str = "---- MODULE Viewed ----
EXTENDS Naturals
VARIABLES x
Next == x < 100 /\\ x' = x + 1
Spec == x = 0 /\\ [][Next]_x
V == x
Done == <>(x = 100)
====
";

/// A set filled one model value at a time, under the symmetry of its values
const SYMMETRIC: &str = "---- MODULE Symmetric ----
EXTENDS TLC
CONSTANT P
VARIABLES s
Next == \\E p \\in P \\ s : s' = s \\cup {p}
Spec == s = {} /\\ [][Next]_s
Perms == Permutations(P)
Done == <>(s = P)
====
";

#[test]
fn default_is_refused_under_a_view_or_symmetry_and_final_still_checks() {
    let dir = specs(&[
        (
            "Viewed",
            VIEWED,
            "SPECIFICATION Spec\nPROPERTY Done\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "Symmetric",
            SYMMETRIC,
            "CONSTANT P = {p1, p2}\nSYMMETRY Perms\nSPECIFICATION Spec\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n",
        ),
    ]);
    for backend in BACKENDS {
        for spec in ["Viewed", "Symmetric"] {
            // their graphs are checked once complete, which would stop where TLC's periodic
            // check does not
            let out = tlc_on(
                backend,
                dir.path(),
                &["-workers", "1", "-lncheck", "default", spec],
                NO_GPU,
            );
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(1), "{backend} {spec}: {text}");
            assert!(
                text.contains("periodic liveness checking"),
                "{backend} {spec}: {text}"
            );
            assert!(text.contains("-lncheck final"), "{backend} {spec}: {text}");

            // a stuttering behavior that never fills them violates Done
            let out = tlc_on(
                backend,
                dir.path(),
                &["-workers", "1", "-lncheck", "final", spec],
                NO_GPU,
            );
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(13), "{backend} {spec}: {text}");
            assert!(
                text.contains("Error: Temporal property Done was violated."),
                "{backend} {spec}: {text}"
            );
        }
    }
}
