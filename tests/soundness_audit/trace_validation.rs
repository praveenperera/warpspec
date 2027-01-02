//! A trace-validation spec, as `EWD998ChanTrace` is, reads its log once at startup, sorts it
//! with VectorClocks' CausalOrder and judges the run in a POSTCONDITION over
//! `TLCGet("stats")`. Tier 0 checks a POSTCONDITION, which the generator evaluates over its
//! run; a cfg substitution that only reads files the spec never changes is computed once, as
//! TLC computes it to the same value for each module extending its constant's; and CausalOrder
//! is TLC's order only where TLC's `-fp` fixes the hash map order its Java visits the hosts
//! in, or every polynomial's agrees. A substitution that prints, writes or reads a file the
//! spec may write stays refused, as does CausalOrder of concurrent lines without `-fp`

use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;
use tempfile::tempdir;

use crate::harness::{cache_dir, counts, json, repo, stdout, tier0, warpspec};
use crate::support::{BACKENDS, arg, write_spec};

/// `warpspec check --json` of `name` in `dir` on `backend`, run there as TLC runs in its
/// working directory, with tier 0 on where the backend runs it
fn check_in(dir: &Path, name: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    let (p, c) = (
        dir.join(format!("{name}.tla")),
        dir.join(format!("{cfg}.cfg")),
    );
    let args = [
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    let mut cmd = if backend == "interp" {
        tier0(&args)
    } else {
        warpspec(&args)
    };
    let out = cmd.current_dir(dir).output().expect("run warpspec");
    (out.status.code(), json(&out))
}

/// The CPU backends, and the interpreter alone
fn backends() -> impl Iterator<Item = &'static str> {
    BACKENDS.into_iter().chain(["interp"])
}

/// Whether tier 0 gave the verdict: always under `--cpu-backend interp`, and on a cold check
/// where it checked the spec
fn tier0_checked(v: &Value) -> bool {
    v["tier0"]["outcome"] == "checked"
}

const POST_STATS: &str = "---- MODULE PostStats ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\\ x' = x + 1
Post == LET s == TLCGet(\"stats\") IN s.diameter = 4 /\\ s.distinct = 4 /\\ s.generated = 4
Wrong == TLCGet(\"stats\").distinct = 5
====
";

/// TLC 2026-11-28: Post holds over 4 states generated, 4 distinct, depth 4 (exit 0); Wrong is
/// false (exit 10)
#[test]
fn a_postcondition_reads_the_finished_runs_stats_on_every_backend() {
    let dir = tempdir().unwrap();
    write_spec(
        dir.path(),
        "PostStats",
        POST_STATS,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n",
    );
    std::fs::write(
        dir.path().join("PostWrong.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Wrong\n",
    )
    .unwrap();
    for b in backends() {
        let (code, v) = check_in(dir.path(), "PostStats", "PostStats", b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (4, 4, 4), "{b}: {v}");
        let (code, v) = check_in(dir.path(), "PostStats", "PostWrong", b);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Wrong", "{b}: {v}");
        assert_eq!(counts(&v), (4, 4, 4), "{b}: {v}");
        if b == "interp" || b == crate::harness::AUTO_COLD {
            assert!(tier0_checked(&v), "{b}: {v}");
        }
    }
}

const BASE: &str = "---- MODULE Base ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < N /\\ x' = x + 1
====
";

/// The root modules substituting `ReadN` for `Base`'s `N`, which TLC computes once for `Base`
/// and once for the root: reading a file the spec never changes, reading one beside a write,
/// and printing
const SUBSTITUTIONS: [(&str, &str); 3] = [
    (
        "ReadSub",
        "---- MODULE ReadSub ----
EXTENDS Base, Json, TLC
ReadN == JsonDeserialize(\"n.json\").n
Post == TLCGet(\"stats\").distinct = N + 1
====
",
    ),
    (
        "WriteSub",
        "---- MODULE WriteSub ----
EXTENDS Base, Json, TLC
ReadN == JsonDeserialize(\"n.json\").n
W == JsonSerialize(\"out.json\", <<1>>)
====
",
    ),
    (
        "PrintSub",
        "---- MODULE PrintSub ----
EXTENDS Base, TLC
ReadN == IF PrintT(\"computed\") THEN 3 ELSE 0
====
",
    ),
];

/// TLC 2026-11-28 passes all three, 4 states generated, 4 distinct, depth 4, printing
/// "computed" six times for PrintSub: twice at startup and once for each use of N. The read
/// alone gives the same value each time, so warpspec checks ReadSub; it refuses WriteSub,
/// whose write could change what a later computation reads, and PrintSub, whose prints it
/// does not repeat
#[test]
fn a_substitution_for_an_extended_constant_is_computed_once_only_when_it_only_reads() {
    for b in backends() {
        let dir = tempdir().unwrap();
        std::fs::write(dir.path().join("Base.tla"), BASE).unwrap();
        std::fs::write(dir.path().join("n.json"), "{\"n\": 3}\n").unwrap();
        for (name, tla) in SUBSTITUTIONS {
            let post = if name == "ReadSub" {
                "POSTCONDITION Post\n"
            } else {
                ""
            };
            write_spec(
                dir.path(),
                name,
                tla,
                &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT N <- ReadN\n{post}"),
            );
            let (code, v) = check_in(dir.path(), name, name, b);
            if name == "ReadSub" && crate::gen_error_class::forced(b) {
                crate::gen_error_class::Decline::JavaMethod("Json!JsonDeserialize")
                    .assert(b, code, &v);
            } else if name == "ReadSub" {
                assert_eq!(code, Some(0), "{b} {name}: {v}");
                assert_eq!(counts(&v), (4, 4, 4), "{b} {name}: {v}");
                assert_eq!(v["cpu_backend"], "interp", "{b} {name}: {v}");
                assert_eq!(v["prints"], serde_json::json!([]), "{b} {name}: {v}");
                assert!(v["trace"].is_null(), "{b} {name}: {v}");
                assert_eq!(
                    v["postcondition"]["checked"][0]["outcome"], "true",
                    "{b} {name}: {v}"
                );
                if b == crate::harness::AUTO_COLD {
                    assert_eq!(v["tier0"]["outcome"], "fallback", "{b} {name}: {v}");
                } else {
                    assert!(tier0_checked(&v), "{b} {name}: {v}");
                }
            } else {
                assert_eq!(code, Some(1), "{b} {name}: {v}");
                assert_eq!(v["result"], "stopped", "{b} {name}: {v}");
                let m = v["error"]["message"].as_str().unwrap_or_default();
                assert!(
                    m.contains("which TLC computes again for each module extending it"),
                    "{b} {name}: {v}"
                );
            }
            // nothing was written, as the refusal comes before the startup computes W
            assert!(!dir.path().join("out.json").exists(), "{b} {name}");
        }
    }
}

const INNER: &str = "---- MODULE Inner ----
EXTENDS Naturals
VARIABLE y
INext == y' = y + 1
ISpec == y = 0 /\\ [][INext]_y /\\ WF_y(INext)
====
";

const OUTER: &str = "---- MODULE Outer ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE Inner WITH y <- x * 1
Refines == I!ISpec
Init == x = 0
Next == x < 2 /\\ x' = x + 1
====
";

/// TLC 2026-11-28: 3 states generated, 3 distinct, depth 3 (exit 0). Tier 0 does not expand
/// the instance, whose fairness a substitution by an expression primes apart, but `Refines`
/// names its temporal formula, so TLC never computes it at startup, and neither is it refused
/// there
#[test]
fn a_temporal_definition_of_an_unexpanded_instance_is_not_computed_at_startup() {
    let dir = tempdir().unwrap();
    std::fs::write(dir.path().join("Inner.tla"), INNER).unwrap();
    write_spec(
        dir.path(),
        "Outer",
        OUTER,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for b in backends() {
        let (code, v) = check_in(dir.path(), "Outer", "Outer", b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{b}: {v}");
        if b == "interp" || b == crate::harness::AUTO_COLD {
            assert!(tier0_checked(&v), "{b}: {v}");
        }
    }
}

const CAUSAL: &str = "---- MODULE Causal ----
EXTENDS Naturals, Sequences, TLC, VectorClocks
Log == << [node |-> \"0\", vc |-> (\"0\" :> 1)],
          [node |-> \"1\", vc |-> (\"1\" :> 1)],
          [node |-> \"1\", vc |-> (\"0\" :> 1 @@ \"1\" :> 2)] >>
Sorted == CausalOrder(Log, LAMBDA l : l.vc, LAMBDA l : l.node, LAMBDA vc : DOMAIN vc)
VARIABLE i
Init == i = 1
Next == i < 3 /\\ i' = i + 1
Inv == Sorted[1].node = \"0\" /\\ Sorted[3] = Log[3]
====
";

/// `warpspec tlc` of TLC's command line `args` in `dir`, on the CPU backend `backend`
/// (`interp`, or a compiled one with tier 0 off), sharing the tests' cache, with no `JSON`
/// environment variable but `json_log`, which a trace spec reads its log's path from
fn tlc_in(dir: &Path, backend: &str, args: &[&str], json_log: Option<&Path>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("tlc")
        .args(args)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CPU_BACKEND", backend)
        .env_remove("JSON")
        .current_dir(dir);
    if backend != "interp" {
        cmd.env("WARPSPEC_TIER0", "off");
    }
    if let Some(p) = json_log {
        cmd.env("JSON", p);
    }
    cmd.output().expect("run warpspec tlc")
}

/// TLC 2026-11-28 under `-fp 0` to `-fp 12`: the first two lines are concurrent, and the
/// polynomial decides which host its hash map visits first, so Inv holds (exit 0, 3 states
/// generated, 3 distinct) under 0, 2, 3, 8, 10 and 11, and is a constant FALSE under the
/// others (exit 151). Without `-fp`, TLC's answer is either, so warpspec refuses
#[test]
fn causal_order_follows_tlcs_hash_order_under_the_polynomial_given() {
    let dir = tempdir().unwrap();
    write_spec(
        dir.path(),
        "Causal",
        CAUSAL,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    for b in ["interp", "jit"] {
        for fp in 0..=12 {
            let fp_s = fp.to_string();
            let out = tlc_in(
                dir.path(),
                b,
                &[
                    "-fp",
                    &fp_s,
                    "-workers",
                    "1",
                    "-config",
                    "Causal.cfg",
                    "Causal.tla",
                ],
                None,
            );
            let text = stdout(&out);
            if [0, 2, 3, 8, 10, 11].contains(&fp) {
                assert_eq!(out.status.code(), Some(0), "{b} -fp {fp}: {text}");
                assert!(
                    text.contains("3 states generated, 3 distinct states found"),
                    "{b} -fp {fp}: {text}"
                );
            } else {
                assert_eq!(out.status.code(), Some(151), "{b} -fp {fp}: {text}");
                assert!(
                    text.contains("The invariant of Inv is equal to FALSE"),
                    "{b} -fp {fp}: {text}"
                );
            }
        }
    }
    for b in backends() {
        let (code, v) = check_in(dir.path(), "Causal", "Causal", b);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert!(v.to_string().contains("-fp N fixes it"), "{b}: {v}");
    }
}

/// The corpus's trace spec, run from the examples' root as its log path expects
const EXAMPLES: &str = "corpus/examples";
const CHAN_TRACE: [&str; 4] = [
    "-config",
    "specifications/ewd998/EWD998ChanTrace.cfg",
    "specifications/ewd998/EWD998ChanTrace.tla",
    "-workers",
];

/// TLC 2026-11-28 accepts the log under `-fp 0` with 11169 states generated, 659 distinct and
/// a depth of 655, and under `-fp 7` with 11202 generated; with a `failure` field on its 300th
/// line, TraceAccepted is false (exit 10) after 9823 generated, 543 distinct, depth 539.
/// Without `-fp` the generated count follows the polynomial TLC picks, so warpspec refuses
#[test]
fn ewd998_chan_trace_matches_tlc_under_the_polynomial_given() {
    let root = repo().join(EXAMPLES);
    if !root.join(CHAN_TRACE[2]).exists() {
        eprintln!("skipped: no corpus/examples checkout");
        return;
    }
    let run = |fp: &str, json_log: Option<&Path>| {
        let mut args = vec!["-fp", fp];
        args.extend_from_slice(&CHAN_TRACE);
        args.push("1");
        tlc_in(&root, "interp", &args, json_log)
    };
    for (fp, generated) in [("0", 11169), ("7", 11202)] {
        let out = run(fp, None);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "-fp {fp}: {text}");
        assert!(
            text.contains(&format!(
                "{generated} states generated, 659 distinct states found, 0 states left on queue."
            )),
            "-fp {fp}: {text}"
        );
        assert!(
            text.contains("The depth of the complete state graph search is 655."),
            "-fp {fp}: {text}"
        );
    }
    let dir = tempdir().unwrap();
    let log = std::fs::read_to_string(root.join("specifications/ewd998/EWD998ChanTrace.ndjson"))
        .expect("the trace log");
    let failing: Vec<String> = log
        .lines()
        .enumerate()
        .map(|(i, l)| match i {
            // the line's object gains a last field
            300 => format!("{},\"failure\":1}}", &l[..l.len() - 1]),
            _ => l.to_string(),
        })
        .collect();
    let bad = dir.path().join("bad.ndjson");
    std::fs::write(&bad, failing.join("\n") + "\n").unwrap();
    let out = run("0", Some(&bad));
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(10), "{text}");
    assert!(
        text.contains("Postcondition TraceAccepted at line 193, col 5 to line 196, col 84 of module EWD998ChanTrace is false."),
        "{text}"
    );
    assert!(
        text.contains("9823 states generated, 543 distinct states found, 0 states left on queue."),
        "{text}"
    );
    assert!(
        text.contains("The depth of the complete state graph search is 539."),
        "{text}"
    );
    let spec = root.join(CHAN_TRACE[2]);
    let cfg = root.join(CHAN_TRACE[1]);
    let out = tier0(&["check", arg(&spec), arg(&cfg), "--cpu", "--json"])
        .current_dir(&root)
        .env_remove("JSON")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert!(v.to_string().contains("-fp N fixes it"), "{v}");
}

/// TLC exits 151 before Init if evaluating the replacement reads unassigned state
#[test]
fn trace_n_reading_state_fails_during_configuration() {
    let dir = tempdir().unwrap();
    write_spec(
        dir.path(),
        "TraceFail",
        "---- MODULE TraceFail ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
TraceN == x
Init == x = N
Next == UNCHANGED x
====
",
        "CONSTANT N <- TraceN\nINIT Init\nNEXT Next\n",
    );
    for backend in backends() {
        let (code, report) = check_in(dir.path(), "TraceFail", "TraceFail", backend);
        assert_eq!(code, Some(151), "{backend}: {report}");
        assert_eq!(report["error"]["kind"], "config");
        assert_eq!(
            report["error"]["message"],
            concat!(
                "The configuration file substitutes constant N with non-constant TraceN - specifically: ",
                "In evaluation, the identifier x is either undefined or not an operator.\n",
                "line 5, col 11 to line 5, col 11 of module TraceFail"
            )
        );
        assert!(report["stats"].is_null());
        assert!(report["trace"].is_null());
    }
}
