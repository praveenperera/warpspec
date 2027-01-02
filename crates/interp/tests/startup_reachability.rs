//! What startup computes, which of it a check reads, and which repeated definitions are one.
//! Every accepted count is TLC 2026.11's

#[path = "support/effects.rs"]
mod effects;

use std::path::{Path, PathBuf};

use warpspec_interp::{
    CompileRequest, Limits, Options, ProbePlatform, Recorded, Report, RunConfig, StartupOutcome,
    Stop, Verdict, check_with, startup,
};
use warpspec_value::canon::{AdmissionError, Decline, LazyState};

/// A directory of its own for one spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Dir {
    /// The `modules`, each its name and text, whose root is `M`, under `cfg`
    fn new(test: &str, modules: &[(&str, &str)], cfg: &str) -> Self {
        let dir = Self(std::env::temp_dir().join(format!(
            "warpspec_interp_reachability_{}_{test}",
            std::process::id()
        )));
        std::fs::create_dir_all(&dir.0).expect("a spec directory");
        let at = dir.0.display().to_string();
        for (name, text) in modules {
            let text = format!("---- MODULE {name} ----\n{text}\n====\n").replace("DIR", &at);
            std::fs::write(dir.0.join(format!("{name}.tla")), text).expect("write a module");
        }
        std::fs::write(dir.0.join("M.cfg"), cfg).expect("write the cfg");
        dir
    }

    fn check(&self) -> Result<Report, Stop> {
        check_with(
            &self.0.join("M.tla"),
            &self.0.join("M.cfg"),
            RunConfig {
                grant: effects::startup(),
                limits: Limits::default(),
                options: Options::default(),
            },
        )
    }

    /// The definitions whose functions a compiler finds as startup's machine held them, once the
    /// interpreter passed the check with `distinct` states
    fn held(&self, distinct: u64) -> Vec<(String, LazyState)> {
        startup(
            &self.0.join("M.tla"),
            &self.0.join("M.cfg"),
            RunConfig {
                grant: Recorded::default(),
                limits: Limits::default(),
                options: Options::default(),
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("startup settled the check");
                };
                let snapshot = ready.snapshot().expect("a snapshot");
                let input = snapshot
                    .compiler_input(CompileRequest::probe(ProbePlatform::Cpu))
                    .expect("a compiler input");
                let held = (input.program.ops.iter())
                    .filter_map(|(id, op)| match input.startup.memos.get(id.index())? {
                        Some(Err(AdmissionError::Decline(Decline::Lazy(state)))) => {
                            Some((op.name.clone(), *state))
                        }
                        Some(Ok(_) | Err(_)) | None => None,
                    })
                    .collect();
                drop(input);
                let (searched, exit) = ready.search()?;
                let report = searched.finish(exit)?.report;
                assert_eq!(report.verdict, Verdict::Passed);
                assert_eq!(report.stats.distinct, distinct);
                Ok(held)
            },
        )
        .expect("a run")
    }
}

/// The states, distinct and generated, of a check that passed
fn counts(report: Result<Report, Stop>) -> (u64, u64) {
    let report = report.expect("a report");
    assert_eq!(report.verdict, Verdict::Passed);
    (report.stats.distinct, report.stats.generated)
}

/// The file name and text of each write a check that passed with these `states` holds
fn wrote(report: Result<Report, Stop>, states: (u64, u64)) -> Vec<String> {
    let mut report = report.expect("a report");
    let writes = std::mem::take(&mut report.pending_writes);
    assert_eq!(counts(Ok(report)), states);
    let shown = |(path, data, _): (&Path, &[u8], bool)| {
        let name = path.file_name().expect("a file name").display();
        format!("{name} {}", String::from_utf8_lossy(data).trim())
    };
    writes.entries().map(shown).collect()
}

/// Why a check stopped with no answer
fn refusal(report: Result<Report, Stop>) -> String {
    match report {
        Err(Stop::Startup { stop, .. }) => refusal(Err(*stop)),
        Err(Stop::Unsupported(why)) => why,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

/// A compiler learns from startup whether TLC has built a function yet, whatever definitions
/// read it later. Startup keeps none that is only applied to keys, which each use reads from its
/// text
#[test]
fn a_compiler_is_told_what_startup_built_of_a_function() {
    for (name, reader, shared, unbuilt) in [
        ("none", "", "G[0, 0, 0] = 1 + 0 * n", None),
        (
            "parameters",
            "K(y) == [G EXCEPT ![<<0, 0, 0>>] = y]",
            "K(1)[0, 0, 0] = 1 + 0 * n",
            Some(LazyState::Unbuilt),
        ),
        (
            "recursive",
            "RECURSIVE R(_)\nR(y) == IF y = 0 THEN G ELSE R(y - 1)",
            "R(1)[0, 0, 0] = 1 + 0 * n",
            Some(LazyState::Unbuilt),
        ),
        (
            "function",
            "F[y \\in 0..n] == IF y = 0 THEN G ELSE F[y - 1]",
            "F[0][0, 0, 0] = 1 + 0 * n",
            Some(LazyState::Unbuilt),
        ),
    ] {
        let text = format!(
            "EXTENDS Naturals\nVARIABLE n\nD == {{0, 1}} \\X {{0, 1}} \\X {{0, 1}}\n\
             G == [k \\in D |-> k[1] + 1]\n{reader}\nInit == n = 0\nNext == n' = (n + 1) % 2\n\
             Applied == G[n % 2, 1, 1] = n + 1\nShared == {shared}"
        );
        let held = |tag: &str, assume: &str| {
            let text = format!("{text}\n{assume}");
            let cfg = "INIT Init\nNEXT Next\nINVARIANT Applied Shared\n";
            Dir::new(&format!("{name}_{tag}"), &[("M", &text)], cfg).held(2)
        };
        let g = |state: Option<LazyState>| Vec::from_iter(state.map(|s| ("G".to_string(), s)));
        assert_eq!(held("unbuilt", ""), g(unbuilt), "{name}");
        assert_eq!(
            held("built", "ASSUME G = G"),
            g(Some(LazyState::Built)),
            "{name}"
        );
    }
}

/// A function nothing reads is not built, and a check answers as TLC does whether it reads one
/// or not
#[test]
fn an_unread_function_changes_no_answer() {
    let text = r"EXTENDS Naturals, Bags, TLC
VARIABLE n
K == {2, 1}
Kept == [k \in DOMAIN SetToBag(K) |-> k]
Unread == {[k \in DOMAIN f |-> k] : f \in {<<3>>, <<4>>}}
ReadsKept == {[k \in DOMAIN f |-> k] : f \in {Kept}}
ReadsUnread == {[k \in DOMAIN f |-> 1] : f \in Unread}
Init == n = 0
Next == n' = (n + 1) % 3
Inv == Kept[1] = 1 /\ n < 3
Uses == Unread = {<<1>>}";
    for (tag, invariants) in [("apart", "Inv"), ("used", "Inv Uses")] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANTS {invariants}\n");
        let dir = Dir::new(&format!("unread_{tag}"), &[("M", text)], &cfg);
        assert_eq!(counts(dir.check()), (3, 4), "{tag}");
    }
}

/// A replacement runs at startup in the replaced definition's place only where startup computes
/// it, so a writer that reads the state writes as the search uses it
#[test]
fn a_scoped_replacement_that_writes_is_refused_only_where_startup_computes_it() {
    let state = Dir::new(
        "writer_state",
        &[
            (
                "M",
                "EXTENDS TLC, Json, Z\nP == x = 1 /\\ JsonSerialize(\"DIR/out.json\", <<x>>)\n\
                 Next == UNCHANGED x",
            ),
            (
                "Z",
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 5\nStart == Init",
            ),
        ],
        "INIT Start\nNEXT Next\nCONSTANT Init <- [Z] P\n",
    );
    assert_eq!(wrote(state.check(), (1, 2)), ["out.json [1]"]);

    let parameters = Dir::new(
        "writer_parameters",
        &[
            (
                "M",
                "EXTENDS Naturals, TLC, Json, Z\n\
                 W(y) == x' = y /\\ JsonSerialize(\"DIR/out.json\", <<y>>)",
            ),
            (
                "Z",
                "EXTENDS Naturals\nVARIABLE x\nAct(y) == x' = y + 5\nInit == x = 0\n\
                 Next == x < 1 /\\ Act(1)",
            ),
        ],
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT Act <- [Z] W\n",
    );
    assert_eq!(wrote(parameters.check(), (2, 2)), ["out.json [1]"]);

    let constant = Dir::new(
        "writer_constant",
        &[
            (
                "M",
                "EXTENDS Naturals, TLC, Json, Z\nVARIABLE x\n\
                 P == JsonSerialize(\"DIR/out.json\", <<1>>)\nInit == x = 1\nNext == UNCHANGED x",
            ),
            ("Z", "Foo == 1"),
        ],
        "INIT Init\nNEXT Next\nCONSTANT Foo <- [Z] P\n",
    );
    let why = refusal(constant.check());
    assert!(why.contains("writes a file"), "{why}");
    assert!(!constant.0.join("out.json").exists());
}

/// A replacement that reads a file gives one value each time startup computes it unless
/// something that runs may write the file
#[test]
fn an_unused_writer_does_not_make_a_file_reading_replacement_show() {
    let run = |name: &str, next: &str| {
        let root = format!(
            "EXTENDS Naturals, TLC, Json, Z\nVARIABLE x\n\
             P == JsonDeserialize(\"DIR/in.json\") = <<1>>\n\
             W == x = 1 /\\ JsonSerialize(\"DIR/in.json\", <<1>>)\n\
             Init == x = 1 /\\ Foo\nNext == {next}"
        );
        let dir = Dir::new(
            name,
            &[("M", &root), ("Z", "Foo == 1")],
            "INIT Init\nNEXT Next\nCONSTANT Foo <- P\n",
        );
        std::fs::write(dir.0.join("in.json"), "[1]").expect("write the input");
        dir.check()
    };
    assert_eq!(counts(run("reads_unused_writer", "UNCHANGED x")), (1, 2));
    let why = refusal(run("reads_used_writer", "W /\\ UNCHANGED x"));
    assert!(why.contains("reads one the spec may change"), "{why}");
}

/// SANY keeps one of two definitions whose texts and everything they read are alike, and warns.
/// TLC passes each accepted spec (exit 0, 5 states generated, 4 distinct, depth 4)
#[test]
fn a_repeated_operator_is_one_through_what_it_reads() {
    let run = |name: &str, root: &str, instance: &str, inner: &str| {
        let head = "EXTENDS Naturals, TLC\nCONSTANT Most\nVARIABLE x";
        let root = format!("{head}\n{root}\n{instance}");
        let inner = format!(
            "{head}\n{inner}\nInit == x = 0\n\
             Next == x' = IF x < 3 THEN Step(x) ELSE x\nInv == x \\in 0..3"
        );
        Dir::new(
            &format!("repeat_{name}"),
            &[("M", &root), ("Z", &inner)],
            "CONSTANT Most = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .check()
    };
    let bound = "Step(n) == IF n < Most THEN n + 1 ELSE n";
    for (name, text) in [
        ("calls", "Inc(n) == n + 1\nStep(n) == Inc(n)"),
        (
            "chain",
            "One(n) == n + 1\nInc(n) == One(n)\nStep(n) == Inc(n)",
        ),
        ("state", "Cur == x\nUp == Cur + 1\nStep(n) == Up"),
        (
            "recursive",
            "RECURSIVE Step(_)\nStep(n) == IF n = 0 THEN 1 ELSE Step(n - 1) + 1",
        ),
        (
            "mutual",
            "RECURSIVE Step(_), Other(_)\nOther(n) == IF n = 0 THEN 1 ELSE Step(n - 1) + 1\n\
             Step(n) == IF n = 0 THEN 1 ELSE Other(n - 1) + 1",
        ),
        ("constant", "K == 1 + 0\nStep(n) == n + K"),
        ("bound", bound),
        ("bound_constant", "K == Most - 2\nStep(n) == n + K"),
        ("unused", "Other(n) == n < Most\nStep(n) == n + 1"),
    ] {
        assert_eq!(
            counts(run(name, text, "INSTANCE Z", text)),
            (4, 5),
            "{name}"
        );
    }
    let itself = run("itself", bound, "INSTANCE Z WITH Most <- Most", bound);
    assert_eq!(counts(itself), (4, 5));

    let prints = "K == PrintT(1)\nStep(n) == n + 1";
    for (name, root, instance, inner, why) in [
        (
            "read_apart",
            "Inc(n) == n + 2\nStep(n) == Inc(n)",
            "INSTANCE Z",
            "Inc(n) == n + 1\nStep(n) == Inc(n)",
            "Step in the loaded modules, which read the distinct ones of Inc",
        ),
        (
            "substituted",
            bound,
            "INSTANCE Z WITH Most <- 2",
            bound,
            "Step in the loaded modules",
        ),
        (
            "startup_shows",
            prints,
            "INSTANCE Z",
            prints,
            "K in the loaded modules, one of which may show what startup computes of it",
        ),
    ] {
        let want = format!("distinct declarations of {why}");
        assert_eq!(refusal(run(name, root, instance, inner)), want, "{name}");
    }
}
