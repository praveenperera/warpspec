//! Prints and register writes of a compiled search: each line once, where TLC prints it,
//! whatever backend and storage ran the search, whatever it fell back from or explored again, and
//! however often it was paused, killed and recovered. TLC 2026.12.01's answers with one worker are
//! in `specs/effects/tlc.json`

use std::collections::BTreeMap;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use serde::Deserialize;
use serde_json::{Value, json as value};

use crate::gen_error_class::{Answer, Decline, forced};
use crate::harness::{AUTO_COLD, json, repo, tier0, warpspec};
use crate::support::{arg, write_spec};

/// What TLC answered for one spec of `specs/effects`
#[derive(Deserialize)]
struct Recorded {
    exit: i32,
    /// Distinct and generated states and depth
    counts: (u64, u64, u64),
    trace: Vec<String>,
    prints: Vec<String>,
    /// Its answer with -continue, where it has one worth a second run
    continued: Option<Continued>,
}

/// What TLC answered with -continue, which also prints as it recovers each trace it goes on from
#[derive(Deserialize)]
struct Continued {
    counts: (u64, u64, u64),
    violated: bool,
    prints: Vec<String>,
}

impl Recorded {
    fn assert(&self, at: &str, code: Option<i32>, v: &Value) {
        let prints: Vec<&str> = self.prints.iter().map(String::as_str).collect();
        let trace: Vec<&str> = self.trace.iter().map(String::as_str).collect();
        Answer::new(self.exit, self.counts)
            .prints(&prints)
            .trace(&trace)
            .assert(at, code, v);
    }
}

fn recorded() -> BTreeMap<String, Recorded> {
    let text = std::fs::read_to_string(repo().join("specs/effects/tlc.json"));
    serde_json::from_str(&text.expect("TLC's answers")).expect("TLC's answers")
}

/// The arguments of a check of `name` in `specs/effects`
fn arguments<'a>(files: &'a [String; 2], args: &[&'a str]) -> Vec<&'a str> {
    let files = ["check", &files[0], &files[1], "--cpu", "--json"];
    [&files[..], args].concat()
}

fn files(name: &str) -> [String; 2] {
    ["tla", "cfg"].map(|e| format!("specs/effects/{name}.{e}"))
}

fn report(cmd: &mut Command) -> (Option<i32>, Value) {
    let out = cmd.output().expect("run warpspec");
    (out.status.code(), json(&out))
}

/// What a check by a search asked for by name gives instead of TLC's one-worker answer
enum Instead {
    Declines(Decline),
    /// A POSTCONDITION reads a total no search by several workers has where it stopped
    NoTotals,
    /// These lines, where TLC adds up the counts each worker started from
    Prints(&'static [&'static str]),
}

fn instead(name: &str, workers: u32, compact: bool) -> Option<Instead> {
    match name {
        "PrintEveryPlace" if compact => Some(Instead::Declines(Decline::CompactView)),
        "PrintInEnabled" | "PrintInFairness" | "PrintEveryPlace" => {
            Some(Instead::Declines(Decline::EffectInCheck))
        }
        "PrintInUniversalAction" => Some(Instead::Declines(Decline::EffectInForAll)),
        "RegisterCountsEveryCheck" => Some(Instead::Declines(Decline::InitReadsCheck)),
        "PrintOnDeadlock" if workers > 1 => Some(Instead::NoTotals),
        "PossibleCounts" if workers == 8 => Some(Instead::Prints(&POSSIBLE_COUNTS_OF_8)),
        _ => None,
    }
}

const POSSIBLE_COUNTS_OF_8: [&str; 3] = [
    "<<\"four\", 4>>",
    "<<\"four\", 4>>",
    "[Small |-> 28, Wraps |-> 1, Big |-> 2]",
];

/// `lines` without what VIEW prints once the search is over. TLC also evaluates a VIEW to hash a
/// state as it prints a trace, which shows no effect of the model
fn without_trace_views(lines: &[String]) -> Vec<String> {
    let checks = ["<<\"invariant\"", "<<\"constraint\"", "<<\"step\""];
    let searched = lines
        .iter()
        .rposition(|line| checks.iter().any(|check| line.starts_with(check)));
    let (search, trace) = lines.split_at(searched.map_or(0, |last| last + 1));
    let shown = trace.iter().filter(|line| !line.starts_with("<<\"view\""));
    search.iter().chain(shown).cloned().collect()
}

/// Asserts a check with `args` of every spec answers as TLC does
fn answers_as_tlc(args: &[&str]) {
    let named = args.iter().any(|arg| forced(arg));
    let workers = match args {
        [.., "--threads", n] => n.parse().expect("a number of threads"),
        _ => 1,
    };
    let compact = args.contains(&"--compact");
    for (name, mut tlc) in recorded() {
        let (code, mut v) = report(&mut tier0(&arguments(&files(&name), args)));
        let at = format!("{name} {args:?}");
        if name == "PrintEveryPlace" && v["prints"] != value!([]) {
            let prints: Vec<String> = Vec::deserialize(&v["prints"]).expect("printed lines");
            v["prints"] = value!(without_trace_views(&prints));
            tlc.prints = without_trace_views(&tlc.prints);
        }
        match instead(&name, workers, compact).filter(|_| named) {
            Some(Instead::Declines(why)) => why.assert(&at, code, &v),
            Some(Instead::NoTotals) => {
                assert_eq!(
                    (code, &v["result"]),
                    (Some(1), &value!("stopped")),
                    "{at}: {v}"
                );
                let message = v["error"]["message"].as_str().unwrap_or_default();
                let why = "TLCGet(distinct) in a POSTCONDITION after a search without TLC's totals";
                assert!(message.contains(why), "{at}: {v}");
            }
            Some(Instead::Prints(lines)) => {
                tlc.prints = lines.iter().map(|line| line.to_string()).collect();
                tlc.assert(&at, code, &v);
            }
            None => tlc.assert(&at, code, &v),
        }
    }
}

#[test]
fn the_interpreter_prints_as_tlc_does() {
    answers_as_tlc(&["--cpu-backend", "interp"]);
}

/// Tier 0's probe gives up at the first print, so the check prints that line itself
#[test]
fn the_default_check_prints_as_tlc_does() {
    answers_as_tlc(&["--cpu-backend", AUTO_COLD]);
}

#[test]
fn the_jit_prints_as_tlc_does_on_any_number_of_threads() {
    for threads in ["1", "8"] {
        answers_as_tlc(&["--cpu-backend", "jit", "--threads", threads]);
    }
}

#[test]
fn prints_as_tlc_does_on_rustc() {
    for backend in crate::harness::active_backends(&["rustc"]) {
        answers_as_tlc(&["--cpu-backend", backend]);
    }
}

#[test]
fn compact_and_spill_storage_print_as_tlc_does() {
    let dir = tempfile::tempdir().expect("a temp dir");
    answers_as_tlc(&["--cpu-backend", "jit", "--compact", "1024"]);
    answers_as_tlc(&[
        "--cpu-backend",
        "jit",
        "--compact",
        "1024",
        "--spill",
        arg(dir.path()),
    ]);
}

/// Each initial state counts itself in a register and holds the count, so Init gives other states
/// when TLC runs it again to recover the trace: TLC 2026.12.01 exits 12 with 9 generated and 9
/// distinct and raises a NullPointerException before it prints a state. The search's own path is
/// the counterexample
#[test]
fn a_trace_init_does_not_give_again_is_the_search_s_own() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = write_spec(
        dir.path(),
        "InitCounts",
        "---- MODULE InitCounts ----\nEXTENDS Integers, TLC\nVARIABLE s\nASSUME TLCSet(1, 0)\n\
         Init == \\E n \\in 1..3 : TLCSet(1, TLCGet(1) + 1) /\\ s = n * 10 + TLCGet(1)\n\
         Next == s' = s + 1 /\\ s < 36\nSmall == s < 35\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Small\n",
    );
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
        Answer::new(12, (9, 9, 3))
            .trace(&["s = 33", "s = 34", "s = 35"])
            .assert(backend, code, &v);
        assert_eq!(v["trace_rebuild"], "no_initial_state", "{backend}: {v}");
    }
}

/// A chain of states whose every step prints
const CHAIN: &str = r#"---- MODULE Chain ----
EXTENDS Naturals, TLC
CONSTANT Last
VARIABLE x
Init == x = 0 /\ PrintT("init")
Next ==
  /\ x < Last
  /\ PrintT(<<"step", x, TLCGet("level")>>)
  /\ x' = x + 1
Inv == x <= Last
====
"#;

/// The spec and cfg of a [`CHAIN`] of `last` steps in `dir`
fn chain(dir: &Path, last: u64) -> [String; 2] {
    let cfg = format!(
        "CONSTANT Last = {last}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
    );
    let (tla, cfg) = write_spec(dir, "Chain", CHAIN, &cfg);
    [tla, cfg].map(|p| arg(&p).to_owned())
}

/// The line of each of a [`chain`]'s `steps`
fn step_lines(steps: std::ops::Range<u64>) -> Vec<String> {
    steps
        .map(|x| format!("<<\"step\", {x}, {}>>", x + 1))
        .collect()
}

/// What a [`chain`] prints as far as its first `steps` steps
fn chain_lines(steps: u64) -> Vec<String> {
    [vec!["\"init\"".to_owned()], step_lines(0..steps)].concat()
}

/// Asserts `v` is the answer to a [`chain`] of `last` steps that printed `lines`
fn assert_chain(at: &str, last: u64, lines: &[String], code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(0), "{at}: {v}");
    assert_eq!(v["prints"], value!(lines), "{at}");
    let counts = ["distinct", "generated", "depth"].map(|k| v["stats"][k].as_u64());
    assert_eq!(counts, [Some(last + 1); 3], "{at}: {v}");
}

/// The cold default check first tries the interpreter on a probe that may not print. The probe
/// ends at the first line, before any state or after 300 of them, and the compiled search shows
/// each line once. TLC 2026.12.27 prints these lines
#[test]
fn a_probe_that_meets_a_print_leaves_every_line_to_the_search() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for first in [0, 300] {
        let module = format!(
            "---- MODULE Late ----\nEXTENDS Naturals, TLC\nVARIABLE n\nInit == n = 0\n\
             Next == n < 320 /\\ n' = n + 1 /\\ (n >= {first} => PrintT(<<\"step\", n>>))\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let (tla, cfg) = write_spec(dir.path(), "Late", &module, cfg);
        let files = [arg(&tla).to_owned(), arg(&cfg).to_owned()];
        let lines: Vec<String> = (first..320).map(|n| format!("<<\"step\", {n}>>")).collect();
        let lines: Vec<&str> = lines.iter().map(String::as_str).collect();
        let (code, v) = report(&mut tier0(&arguments(
            &files,
            &["--cpu-backend", AUTO_COLD],
        )));
        let at = format!("first line at step {first}");
        Answer::new(0, (321, 321, 321))
            .prints(&lines)
            .assert(&at, code, &v);
        assert_eq!(v["tier0"]["outcome"], "declined", "{at}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
    }
}

/// A search paused at a checkpoint shows its lines, and every one that recovers it shows only the
/// rest, as TLC does
#[test]
fn a_recovered_search_prints_what_follows_the_paused_one() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let files = chain(dir.path(), 20);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for depth in [1, 2, 11, 21] {
            let saved = dir.path().join(format!("{backend}-{depth}"));
            let backend = ["--cpu-backend", backend];
            let save = ["--checkpoint", arg(&saved), "--checkpoint-interval", "0"];
            let at = format!("{backend:?} paused at depth {depth}");
            let (code, v) = report(
                warpspec(&arguments(&files, &[&backend[..], &save].concat()))
                    .env("TLAGPU_PAUSE_AT_DEPTH", depth.to_string()),
            );
            assert_eq!(
                (code, v["result"].as_str()),
                (Some(3), Some("paused")),
                "{at}: {v}"
            );
            assert_eq!(v["prints"], value!(chain_lines(depth - 1)), "{at}: {v}");
            assert_eq!(v["checkpoint"]["resumable"], true, "{at}: {v}");
            assert_eq!(lost_registers(&v), 0, "{at}: {v}");

            let recover = [&backend[..], &["--recover", arg(&saved)]].concat();
            for time in ["once", "again"] {
                let (code, v) = report(&mut warpspec(&arguments(&files, &recover)));
                let at = format!("{at}, recovered {time}");
                assert_chain(&at, 20, &step_lines(depth - 1..20), code, &v);
            }
        }
    }
}

/// How many of the report's notes say its checkpoint cannot be resumed
fn lost_registers(v: &Value) -> usize {
    let notes = v["notes"].as_array().expect("the report's notes");
    let says = |n: &&Value| {
        n.as_str()
            .is_some_and(|n| n.starts_with("No check can resume from the checkpoint in "))
    };
    notes.iter().filter(says).count()
}

/// A checkpoint holds no registers, so the check that resumes a model that writes one stops, as
/// TLC stops with an error at the first read of it
#[test]
fn a_model_that_writes_a_register_does_not_resume() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, init, next) in [
        ("SetsInInit", "TLCSet(1, 7)", "TLCGet(1) = 7"),
        ("SetsInNext", "TRUE", "TLCSet(1, x)"),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             Init == x = 0 /\\ {init}\nNext == x < 20 /\\ {next} /\\ x' = x + 1\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let (tla, cfg) = write_spec(dir.path(), name, &spec, cfg);
        let files = [arg(&tla).to_owned(), arg(&cfg).to_owned()];
        for backend in ["auto", "jit"] {
            let saved = dir.path().join(format!("{name}-{backend}"));
            let backend = ["--cpu-backend", backend];
            let save = ["--checkpoint", arg(&saved), "--checkpoint-interval", "0"];
            let (code, v) = report(
                warpspec(&arguments(&files, &[&backend[..], &save].concat()))
                    .env("TLAGPU_PAUSE_AT_DEPTH", "5"),
            );
            assert_eq!(code, Some(3), "{name} {backend:?}: {v}");
            assert_eq!(v["checkpoint"]["resumable"], false, "{name}: {v}");
            assert_eq!(lost_registers(&v), 1, "{name}: {v}");

            let recover = [&backend[..], &["--recover", arg(&saved)]].concat();
            let (code, v) = report(&mut warpspec(&arguments(&files, &recover)));
            let at = format!("{name} {backend:?}: {v}");
            assert_eq!(
                (code, v["result"].as_str()),
                (Some(1), Some("stopped")),
                "{at}"
            );
            assert!(v["error"]["message"].as_str().is_some_and(|m| m.contains(
                "a checkpoint does not save TLC's registers, so a model that calls TLCSet cannot resume from one"
            )), "{at}");
        }
    }
}

/// Runs a check of `files` that saves to `saved`, going on from what it holds, and kills it once
/// `until` holds. Gives whether it was still running
fn killed(files: &[String; 2], saved: &Path, until: impl Fn() -> bool) -> bool {
    let mut args = vec!["--cpu-backend", "jit", "--checkpoint-interval", "0"];
    args.extend(["--checkpoint", arg(saved)]);
    if saved_depth(saved).is_some() {
        args.extend(["--recover", arg(saved)]);
    }
    let mut child = warpspec(&arguments(files, &args))
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("run warpspec");
    let start = Instant::now();
    while !until() {
        assert!(
            start.elapsed() < Duration::from_secs(300),
            "the check made no progress"
        );
        std::thread::sleep(Duration::from_millis(1));
    }
    let running = child.try_wait().expect("the check's status").is_none();
    child.kill().expect("kill the check");
    child.wait().expect("the check's end");
    running
}

/// The depth of the checkpoint in `saved`, if it holds one
fn saved_depth(saved: &Path) -> Option<u64> {
    let manifest = std::fs::read(saved.join("manifest.json")).ok()?;
    let manifest: Value = serde_json::from_slice(&manifest).ok()?;
    manifest["totals"]["depth"].as_u64()
}

/// A search killed at any time loses only the lines since its last checkpoint, which the one
/// that recovers it prints
#[test]
fn a_killed_search_loses_and_repeats_no_line() {
    const LAST: u64 = 3000;
    let dir = tempfile::tempdir().expect("a temp dir");
    let files = chain(dir.path(), LAST);
    let recover = |saved: &Path| {
        let args = ["--cpu-backend", "jit", "--recover", arg(saved)];
        report(&mut warpspec(&arguments(&files, &args)))
    };

    let early = dir.path().join("early");
    assert!(killed(&files, &early, || true));
    assert_eq!(saved_depth(&early), None);
    let (code, v) = recover(&early);
    assert_eq!(
        (code, v["result"].as_str()),
        (Some(1), Some("stopped")),
        "{v}"
    );
    assert_eq!(v["prints"], value!([]), "{v}");

    let saved = dir.path().join("between");
    for depth in [2, 300, 900] {
        let running = killed(&files, &saved, || {
            saved_depth(&saved).is_some_and(|d| d >= depth)
        });
        assert!(running, "the check ended before depth {depth}");
    }
    let (code, v) = recover(&saved);
    assert_chain(
        "killed between two checkpoints",
        LAST,
        &chain_lines(LAST),
        code,
        &v,
    );

    // the lines up to the last checkpoint were shown with the rest
    let depth = saved_depth(&saved).expect("a checkpoint");
    let (code, v) = recover(&saved);
    assert_chain(
        "recovered again",
        LAST,
        &step_lines(depth - 1..LAST),
        code,
        &v,
    );
}

/// Init prints each state before its checks, and the one that fails ends the check. TLC
/// 2026.12.27 exits 12 after these four lines and runs nothing again, as the trace is that state
#[test]
fn a_failing_initial_state_prints_no_line_of_a_later_one() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "FailingInit",
        "---- MODULE FailingInit ----\nEXTENDS Integers, TLC\nVARIABLE s\n\
         Init == s \\in 1..3 /\\ PrintT(<<\"init\", s>>)\n\
         Next == s' = s + 1 /\\ s < 6 /\\ PrintT(<<\"next\", s>>)\n\
         Inv == PrintT(<<\"inv\", s>>) /\\ s # 2\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let files = [arg(&tla).to_owned(), arg(&cfg).to_owned()];
    let compact = ["--cpu-backend", "jit", "--compact", "1024"];
    for args in crate::harness::active_rows(
        [
            &["--cpu-backend", "interp"][..],
            &["--cpu-backend", AUTO_COLD],
            &["--cpu-backend", "jit", "--threads", "1"],
            &["--cpu-backend", "jit", "--threads", "8"],
            &["--cpu-backend", "rustc"],
            &compact,
        ],
        |args| args[1],
    ) {
        let (code, v) = report(&mut tier0(&arguments(&files, args)));
        Answer::initial(12, &["s = 2"])
            .prints(&[
                "<<\"init\", 1>>",
                "<<\"inv\", 1>>",
                "<<\"init\", 2>>",
                "<<\"inv\", 2>>",
            ])
            .assert(&format!("{args:?}"), code, &v);
    }
}

/// The sequence outgrows its slots after several printed steps. A compiled search asked for by
/// name stops and shows none of its lines, and the default check shows each once, from the
/// interpreter. TLC 2026.12.27 gives 91 distinct and generated states, depth 91 and these lines
#[test]
fn a_search_that_leaves_its_encoding_drops_its_lines() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "Overflow",
        "---- MODULE Overflow ----\nEXTENDS Naturals, Sequences, TLC\nVARIABLES n, q\n\
         Init == n = 0 /\\ q = <<>>\n\
         Next == n < 90 /\\ PrintT(<<\"step\", n>>) /\\ n' = n + 1 /\\ q' = q \\o <<n % 2, 0, 1>>\n\
         Inv == n < 100\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let files = [arg(&tla).to_owned(), arg(&cfg).to_owned()];
    let lines: Vec<String> = (0..90).map(|n| format!("<<\"step\", {n}>>")).collect();
    let lines: Vec<&str> = lines.iter().map(String::as_str).collect();
    for backend in ["interp", AUTO_COLD] {
        let (code, v) = report(&mut tier0(&arguments(&files, &["--cpu-backend", backend])));
        Answer::new(0, (91, 91, 91))
            .prints(&lines)
            .assert(backend, code, &v);
    }
    let (code, v) = report(&mut warpspec(&arguments(&files, &["--cpu-backend", "jit"])));
    assert_eq!(
        (code, v["result"].as_str()),
        (Some(1), Some("stopped")),
        "{v}"
    );
    assert_eq!(v["prints"], value!([]), "{v}");
}

/// TLC writes a record under `ToString` in the order it holds it, which an earlier comparison may
/// have changed, a set as `1..2` where it holds an interval, and a large powerset as an
/// expression. A compiled search keeps none of that, so it declines what the spec does not show.
/// `specs/effects/PrintHeldText` has the forms it prints. TLC 2026.12.27 prints these lines
#[test]
fn text_that_depends_on_how_tlc_holds_a_value_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, shown, lines) in [
        (
            "Named",
            "ToString(LET v == [b |-> x, a |-> 1] IN v)",
            [r#""[b |-> 0, a |-> 1]""#, r#""[b |-> 1, a |-> 1]""#],
        ),
        (
            "Compared",
            "ToString(LET v == [b |-> x, a |-> 1] IN IF v = r THEN v ELSE v)",
            [r#""[a |-> 1, b |-> 0]""#, r#""[a |-> 1, b |-> 1]""#],
        ),
        ("Domain", "DOMAIN <<x, 1>>", ["1..2"; 2]),
        ("EmptyUnion", "{} \\cup (1..2)", ["1..2"; 2]),
        (
            "Powerset",
            "SUBSET {1, 2, 3, 4, 5, 6, 7}",
            ["SUBSET {1, 2, 3, 4, 5, 6, 7}"; 2],
        ),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nNames == [a |-> 0, b |-> 0]\n\
                 VARIABLES x, r\nInit == x = 0 /\\ r = [b |-> 1, a |-> 2]\n\
                 Next == x < 2 /\\ x' = x + 1 /\\ r' = r /\\ PrintT({shown})\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let files = [arg(&tla).to_owned(), arg(&cfg).to_owned()];
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = report(&mut tier0(&arguments(&files, &["--cpu-backend", backend])));
            Answer::new(0, (3, 3, 3))
                .prints(&lines)
                .assert(&format!("{name} {backend}"), code, &v);
        }
        let (code, v) = report(&mut warpspec(&arguments(&files, &["--cpu-backend", "jit"])));
        assert_eq!(code, Some(1), "{name}: {v}");
        assert_eq!(v["result"], "stopped", "{name}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{name}: {v}");
        assert_eq!(v["prints"], value!([]), "{name}: {v}");
    }
}

/// TLC sorts a definition's record when it computes the definition at startup, and lists a union
/// whatever its size. TLC 2026.12.27 prints these lines
#[test]
fn text_that_tlc_s_startup_or_a_union_settles_is_printed() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, shown, line) in [
        ("Startup", "ToString(Two)", r#""[a |-> 2, b |-> 1]""#),
        (
            "Joined",
            r#"ToString((S \X S \X S) \cup {<<0>>}) # "x""#,
            "TRUE",
        ),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nNames == [a |-> 0, b |-> 0]\n\
                 Two == [b |-> 1, a |-> 2]\nS == 1..13\nVARIABLE x\nInit == x = 0\n\
                 Next == x < 2 /\\ x' = x + 1 /\\ PrintT({shown})\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let files = [arg(&tla).to_owned(), arg(&cfg).to_owned()];
        for backend in ["interp", "jit", AUTO_COLD] {
            let (code, v) = report(&mut tier0(&arguments(&files, &["--cpu-backend", backend])));
            Answer::new(0, (3, 3, 3)).prints(&[line; 2]).assert(
                &format!("{name} {backend}"),
                code,
                &v,
            );
        }
    }
}

/// A check stopped by a signal without a checkpoint gives no part of an answer
#[cfg(unix)]
#[test]
fn an_interrupted_search_prints_nothing() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let files = chain(dir.path(), 50_000_000);
    let child = warpspec(&arguments(&files, &["--cpu-backend", "jit"]))
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("run warpspec");
    std::thread::sleep(Duration::from_secs(3));
    // SAFETY: a plain system call on a child not yet waited for
    let sent = unsafe { libc::kill(child.id().cast_signed(), libc::SIGTERM) };
    assert_eq!(sent, 0);
    let out = child.wait_with_output().expect("wait for warpspec");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success());
    assert!(!text.contains("step"), "{text}");
}

/// TLC goes on from a false invariant once it has printed the trace, and what it evaluates again
/// to recover that trace prints between the search's own lines. It exits 0 where the check, which
/// says so in its report, exits 12
#[test]
fn a_continued_search_prints_between_its_traces_as_tlc_does() {
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        for (name, tlc) in recorded() {
            let Some(continued) = tlc.continued else {
                continue;
            };
            let args = ["--cpu-backend", backend, "--continue"];
            let (code, v) = report(&mut tier0(&arguments(&files(&name), &args)));
            let at = format!("{name} {args:?}: {v}");
            assert_eq!(code, Some(if continued.violated { 12 } else { 0 }), "{at}");
            assert_eq!(v["prints"], value!(continued.prints), "{at}");
            let (distinct, generated, depth) = continued.counts;
            let counts = ["distinct", "generated", "depth"].map(|k| v["stats"][k].as_u64());
            assert_eq!(counts, [distinct, generated, depth].map(Some), "{at}");
        }
    }
}

/// Recovering a trace runs Next's writes again, and a continued search goes on from the registers
/// that leaves. TLC 2026.12.27 -continue gives 13 generated and 8 distinct
#[test]
fn a_continued_search_reads_what_recovering_a_trace_wrote() {
    let files = ["tla", "cfg"].map(|e| format!("specs/regress/RuntimeRegisterTrace.{e}"));
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let args = ["--cpu-backend", backend, "--continue"];
        let (code, v) = report(&mut tier0(&arguments(&files, &args)));
        assert_eq!(code, Some(12), "{backend}: {v}");
        let counts = ["distinct", "generated"].map(|k| v["stats"][k].as_u64());
        assert_eq!(counts, [Some(8), Some(13)], "{backend}: {v}");
    }
}

/// Under -dfid TLC builds one action's successors, then checks each, before the next action has
/// any effect, and stops in the failing action: TLC 2026.12.01 -dfid 6 exits 12 with 3 generated
/// and 3 distinct and never prints `Other`'s line
#[test]
fn a_depth_first_search_prints_one_action_at_a_time() {
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let args = ["--cpu-backend", backend, "--dfid", "6"];
        let files = files("PrintAroundViolation");
        let (code, v) = report(&mut tier0(&arguments(&files, &args)));
        Answer::new(12, (3, 3, 2))
            .depth_first()
            .trace(&["x = 0", "x = 2"])
            .prints(&[
                "<<\"inv\", 0>>",
                "<<\"put\", 0, 1>>",
                "<<\"inv\", 1>>",
                "<<\"put\", 0, 2>>",
                "<<\"inv\", 2>>",
            ])
            .assert(backend, code, &v);
    }
}

/// Under -dfid TLC judges an action's successors once it has built them all: both of Put's lines
/// come before the first of its CONSTRAINT's, while the one successor of One is judged at once.
/// TLC 2026.12.27 -dfid 4 exits 0 with 8 generated and 4 distinct
#[test]
fn a_depth_first_constraint_prints_after_its_whole_action() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = write_spec(
        dir.path(),
        "ChecksAfterAction",
        r#"---- MODULE ChecksAfterAction ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
One == x = 0 /\ PrintT(<<"one", x>>) /\ x' = 1 /\ PrintT(<<"built", x>>)
Put == x = 1 /\ \E v \in {2, 3} : PrintT(<<"put", v>>) /\ x' = v
Next == One \/ Put
Con == PrintT(<<"con", x>>)
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
    );
    let one = ["<<\"one\", 0>>", "<<\"built\", 0>>", "<<\"con\", 1>>"];
    let put = [
        "<<\"put\", 2>>",
        "<<\"put\", 3>>",
        "<<\"con\", 2>>",
        "<<\"con\", 3>>",
    ];
    let prints = [&["<<\"con\", 0>>"][..], &one, &one, &put, &one, &put].concat();
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let args = ["--dfid", "4"].map(String::from);
        let (code, v) = crate::support::check(&spec, &cfg, backend, &args);
        Answer::new(0, (4, 8, 3))
            .depth_first()
            .prints(&prints)
            .assert(backend, code, &v);
    }
}

/// Under -dfid an error of a CONSTRAINT, or a variable left unassigned, waits until TLC has built
/// every successor of the action. What the action does after it shows, and an error of Next there
/// comes first. TLC 2026.12.27 -dfid 3 gives each answer
#[test]
fn a_depth_first_action_runs_to_its_end_past_a_check_that_raises() {
    const KEEP: &str = "Keep == x # 2 \\/ 1 \\div 0 = 0";
    const SAID: &str = "Keep == PrintT(<<\"keep\", x>>) /\\ (x # 2 \\/ 1 \\div 0 = 0)";
    const BOOM: &str = "(IF k < 3 THEN TRUE ELSE Assert(FALSE, \"boom\"))";
    // TLC splits an action over a constant set into one for each member
    let any = "\\E k \\in (IF x = 0 THEN {1, 2, 3} ELSE {1, 2}) :";
    let raising = format!("{any} PrintT(<<\"made\", k>>) /\\ {BOOM} /\\ x' = k /\\ y' = k");
    let made = ["<<\"made\", 1>>", "<<\"made\", 2>>", "<<\"made\", 3>>"];
    let with = |first: &[&'static str]| [first, &made[..]].concat();
    let twice = |lines: &[&'static str]| [lines, lines].concat();
    let cases = [
        (
            "CutRegisters",
            format!(
                "Mark(k) == TLCSet(1, k) /\\ PrintT(<<\"made\", TLCGet(1)>>)\n\
                 First == x = 0 /\\ Mark(5) /\\ x' = 5 /\\ y' = 0\n\
                 Next == First \\/ {any} x = 0 /\\ Mark(k) /\\ x' = k /\\ y' = k\n{KEEP}"
            ),
            "CONSTRAINT Keep\n",
            Answer::new(255, (3, 9, 2)),
            twice(&with(&["<<\"made\", 5>>"])),
        ),
        (
            "CutInvariantFirst",
            format!(
                "Next == {any} PrintT(<<\"made\", k>>) /\\ x' = k /\\ y' = k\n{KEEP}\nInv == x # 1"
            ),
            "CONSTRAINT Keep\nINVARIANT Inv\n",
            Answer::new(12, (2, 4, 2)),
            made.to_vec(),
        ),
        (
            "CutDeeper",
            "Next == \\/ x = 0 /\\ x' = 1 /\\ y' = 1\n\
             \x20       \\/ x = 1 /\\ \\E k \\in {1, 2, 3} : PrintT(<<\"made\", k>>) /\\ x' = k + 1\n\
             \x20           /\\ (k # 2 \\/ y' = k) /\\ (k = 2 \\/ y' = 2)\n\
             Keep == x # 3 \\/ 1 \\div 0 = 0"
                .to_string(),
            "CONSTRAINT Keep\n",
            Answer::new(255, (3, 6, 3)),
            made.to_vec(),
        ),
        (
            "CutUnassigned",
            format!("Next == {any} PrintT(<<\"made\", k>>) /\\ x' = k /\\ (k = 2 \\/ y' = k)"),
            "",
            Answer::new(75, (2, 5, 2)),
            made.to_vec(),
        ),
        (
            "CutRaises",
            format!("Next == {raising}\n{SAID}"),
            "CONSTRAINT Keep\n",
            Answer::new(255, (1, 1, 1)),
            [&["<<\"keep\", 0>>"][..], &twice(&made)].concat(),
        ),
        (
            "CutRaisesSecond",
            format!(
                "First == PrintT(\"first\") /\\ x' = 7 /\\ y' = 7\nSecond == {raising}\n\
                 Next == First \\/ Second\n{SAID}"
            ),
            "CONSTRAINT Keep\n",
            Answer::new(255, (2, 3, 2)),
            [
                &["<<\"keep\", 0>>"][..],
                &twice(&with(&["\"first\"", "<<\"keep\", 7>>"])),
            ]
            .concat(),
        ),
    ];
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, body, cfg, answer, prints) in cases {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n\
                 Init == x = 0 /\\ y = 0\n{body}\n====\n"
            ),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}"),
        );
        let answer = answer.depth_first().prints(&prints);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let args = ["--dfid", "3"].map(String::from);
            let (code, v) = crate::support::check(&spec, &cfg, backend, &args);
            answer.assert(&format!("{name} {backend}"), code, &v);
        }
    }
}

/// TLC's -dfid creates the worker that holds the registers only once it has checked the initial
/// states, so a register Init, the CONSTRAINT or an invariant uses by then raises a
/// NullPointerException. One no initial state uses answers: TLC 2026.12.01 -dfid 10 exits 0 on
/// `AfterInit`, with 6 generated and 3 distinct
#[test]
fn a_register_used_before_the_depth_first_worker_starts_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, init, next, checks) in [
        (
            "InInit",
            "TLCSet(1, 5)",
            "TRUE",
            "Inv == x < 9\nCon == TRUE",
        ),
        (
            "InConstraint",
            "TRUE",
            "TRUE",
            "Inv == x < 9\nCon == TLCSet(1, x)",
        ),
        (
            "InInvariant",
            "TRUE",
            "TRUE",
            "Inv == TLCSet(1, x)\nCon == TRUE",
        ),
        (
            "AfterInit",
            "TRUE",
            "TLCSet(1, x)",
            "Inv == x = 0 \\/ TLCGet(1) < 9\nCon == TRUE",
        ),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             Init == x = 0 /\\ {init}\nNext == x < 2 /\\ {next} /\\ x' = x + 1\n{checks}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n";
        let (spec, cfg) = write_spec(dir.path(), name, &spec, cfg);
        for backend in
            crate::harness::active_backends(&["interp", "auto", AUTO_COLD, "jit", "rustc"])
        {
            let args = ["--dfid", "10"].map(String::from);
            let (code, v) = crate::support::check(&spec, &cfg, backend, &args);
            let at = format!("{name} {backend}");
            if name == "AfterInit" {
                Answer::new(0, (3, 6, 3))
                    .depth_first()
                    .assert(&at, code, &v);
                continue;
            }
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            let why = "TLC cannot access worker registers before the DFID worker starts";
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains(why)),
                "{at}: {v}"
            );
        }
    }
}

/// A temporal PROPERTY checked beside a Next that prints: Next raises on a later state, the
/// PROPERTY raises on one, or a behavior breaks it. TLC prints again as it builds the behavior
/// again, and as it looks for the cycle
#[test]
fn a_temporal_check_that_fails_later_prints_as_tlc_does() {
    for (name, exit, counts, shown, from) in [
        (
            "PrintBeforeNextError",
            255,
            [4, 4, 4],
            &["0", "1", "2", "3"][..],
            &[0, 1, 2, 3, 0, 1, 2, 0, 1, 2, 3][..],
        ),
        (
            "PrintBeforeAtomError",
            76,
            [4, 4, 4],
            &["0", "1", "2", "3"],
            &[0, 1, 2, 0, 1, 2, 2],
        ),
        (
            "PrintBeforeLasso",
            13,
            [5, 6, 5],
            &[],
            &[0, 0, 1, 2, 3, 3, 4, 0, 1, 2],
        ),
    ] {
        let lines: Vec<String> = from.iter().map(|x| format!("<<\"from\", {x}>>")).collect();
        for backend in ["interp", AUTO_COLD, "jit"] {
            let args = ["--cpu-backend", backend];
            let (code, v) = report(&mut tier0(&arguments(&files(name), &args)));
            let at = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["prints"], value!(lines), "{at}");
            let trace: Vec<&str> = (v["trace"].as_array().into_iter().flatten())
                .filter_map(|state| state["tla"]["x"].as_str())
                .collect();
            assert_eq!(trace, shown, "{at}");
            let totals = (["stats", "stopped_bfs", "compiled_bfs"].iter())
                .map(|field| &v[field])
                .find(|totals| !totals.is_null())
                .expect("the search's totals");
            let given = ["distinct", "generated", "depth"].map(|k| totals[k].as_u64());
            assert_eq!(given, counts.map(Some), "{at}");
        }
    }
}

/// A random walk counts its steps in a register that its second behavior goes on with, and prints
/// between each step and its checks, the invariant's before the CONSTRAINT's even on a state that
/// one prunes. TLC 2026.12.27 -simulate and -generate both generate 7 states in two behaviors of a
/// model that passes and stop one that fails at x = 3, whatever the seed
#[test]
fn a_random_walk_prints_as_tlc_does() {
    let walk = |from: u64| {
        let step = move |x: u64| {
            let (n, next) = (from + x + 1, x + 1);
            [
                format!("<<\"step\", {x}, {n}>>"),
                format!("<<\"inv\", {next}, {n}>>"),
                format!("<<\"con\", {next}>>"),
            ]
        };
        (0..3).flat_map(step)
    };
    let start = ["\"init\"", "<<\"inv\", 0, 0>>", "<<\"con\", 0>>"].map(String::from);
    let whole: Vec<String> = start.into_iter().chain(walk(0)).chain(walk(3)).collect();
    // the failing state's CONSTRAINT is never reached
    let cut = &whole[..11];
    let dir = tempfile::tempdir().expect("temp dir");
    for (holds, keeps, traces, exit, generated, prints) in [
        ("TRUE", "TRUE", "2", 0, 7, &whole[..]),
        ("TRUE", "x < 3", "2", 0, 7, &whole[..]),
        ("x < 3", "TRUE", "1", 12, 4, cut),
        ("x < 3", "x < 3", "1", 12, 4, cut),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            "Walk",
            &format!(
                r#"---- MODULE Walk ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0) /\ PrintT("init")
Next == x < 3 /\ TLCSet(1, TLCGet(1) + 1) /\ PrintT(<<"step", x, TLCGet(1)>>) /\ x' = x + 1
Con == PrintT(<<"con", x>>) /\ {keeps}
Inv == PrintT(<<"inv", x, TLCGet(1)>>) /\ {holds}
====
"#
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            for (walk, threads) in [
                ("--simulate", "1"),
                ("--simulate", "8"),
                ("--generate", "1"),
            ] {
                let args = [walk, "--num-traces", traces, "--threads", threads].map(String::from);
                let (code, v) = crate::support::check(&spec, &cfg, backend, &args);
                let at = format!("{holds} {keeps} {backend} {args:?}: {v}");
                assert_eq!(code, Some(exit), "{at}");
                assert_eq!(v["prints"], value!(prints), "{at}");
                let walked = v["simulation"]["states_generated"].as_u64();
                assert_eq!(walked, Some(generated), "{at}");
                let shown: Vec<u64> = (v["trace"].as_array().into_iter().flatten())
                    .filter_map(|state| state["vars"]["x"].as_u64())
                    .collect();
                let trace: &[u64] = if exit == 0 { &[] } else { &[0, 1, 2, 3] };
                assert_eq!(shown, trace, "{at}");
            }
        }
    }
}

/// TLC keeps the value of an argument read before a composition for the state its first action
/// leads to, where that state has the same values, though `TLCGet("level")` reads one more in it.
/// TLC 2026.12.01 with `-Dtlc2.tool.impl.Tool.cdot=true` gives each verdict here
#[test]
fn a_level_kept_through_a_composition_is_not_read_again() {
    let dir = tempfile::tempdir().expect("temp dir");
    let one = r#"TLCGet("level") = 1"#;
    for (name, before, level, exit, generated) in [
        ("KeptLevel", "l = TRUE /\\ ", one, 12, 3),
        ("LaterLevel", "", one, 0, 2),
        ("NextLevel", "", r#"TLCGet("level") = 2"#, 12, 3),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
                 P(l) == {before}((x' = x) \\cdot (l /\\ x' = 1))\nInit == x = 0\n\
                 Next == x = 0 /\\ P({level})\nInv == x < 1\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["jit", AUTO_COLD, "interp"] {
            let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            if name == "KeptLevel" && backend == "jit" {
                assert_eq!((code, &v["result"]), (Some(1), &value!("stopped")), "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null(), "{at}");
                continue;
            }
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["stats"]["generated"], generated, "{at}");
        }
    }
}
