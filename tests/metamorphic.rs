//! Metamorphic equivalence for `warpspec check` on the CPU: integer widths, visited-set
//! modes and thread counts that must not change what a check finds. Every run of a spec
//! must give the same distinct, generated and depth counts, or the same verdict with a
//! shortest counterexample of the same length that replays under the spec's actions
//!
//! `cargo xtask verify stress` reruns this file with `WARPSPEC_STRESS_DEEP=1` (EWD998 and
//! LamportMutex through the same modes), `WARPSPEC_STRESS_REPS` (repeats of every run) and
//! `WARPSPEC_STRESS_THREADS` (a comma-separated thread list)

#[path = "support/harness.rs"]
mod harness;

use std::num::NonZeroUsize;

use serde_json::Value;

use harness::{AUTO_COLD, counts, json, run, target, warpspec};

/// How a check ended, parsed once from its JSON report and exit code
#[derive(Clone, Debug, PartialEq, Eq)]
struct Checked {
    outcome: Outcome,
    /// The process's exit code, which the report's `exit_code` must equal
    exit: i32,
}

impl Checked {
    fn parse(v: &Value, code: Option<i32>) -> Result<Self, String> {
        let exit = code.ok_or("killed by a signal")?;
        if v["exit_code"].as_i64() != Some(i64::from(exit)) {
            return Err(format!("exited {exit} but reported {}", v["exit_code"]));
        }
        Ok(Self {
            outcome: Outcome::parse(v)?,
            exit,
        })
    }

    /// The outcome's class with the TLC exit code it ended with
    fn class(&self) -> String {
        format!("{} (exit {})", self.outcome.class(), self.exit)
    }
}

/// What a check found
#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    Pass {
        distinct: u64,
        generated: u64,
        depth: u64,
    },
    /// An invariant failed; `trace` holds each state's variables, the initial state first
    Invariant {
        name: String,
        trace: Vec<Value>,
    },
    Deadlock {
        trace: Vec<Value>,
    },
    /// The check stopped with this error kind, such as `capacity` or `encoding_overflow`
    Stopped {
        kind: String,
    },
}

impl Outcome {
    fn parse(v: &Value) -> Result<Self, String> {
        let trace = || -> Result<Vec<Value>, String> {
            let steps = v["trace"]
                .as_array()
                .ok_or_else(|| format!("no trace in {v}"))?;
            Ok(steps.iter().map(|s| s["vars"].clone()).collect())
        };
        match v["result"].as_str() {
            Some("ok") => {
                let (distinct, generated, depth) = counts(v);
                Ok(Self::Pass {
                    distinct,
                    generated,
                    depth,
                })
            }
            Some("violation") => {
                let name = v["violation"]["property"]
                    .as_str()
                    .ok_or_else(|| format!("no property in {v}"))?;
                Ok(Self::Invariant {
                    name: name.to_string(),
                    trace: trace()?,
                })
            }
            Some("deadlock") => Ok(Self::Deadlock { trace: trace()? }),
            Some("error" | "stopped") => {
                let kind = v["error"]["kind"]
                    .as_str()
                    .ok_or_else(|| format!("no error kind in {v}"))?;
                Ok(Self::Stopped {
                    kind: kind.to_string(),
                })
            }
            other => Err(format!("unknown result {other:?} in {v}")),
        }
    }

    /// What every run of a spec must agree on; traces of one length may pass through
    /// different states
    fn class(&self) -> String {
        match self {
            Self::Pass {
                distinct,
                generated,
                depth,
            } => format!("pass {distinct}/{generated}/{depth}"),
            Self::Invariant { name, trace } => format!("invariant {name} at {}", trace.len()),
            Self::Deadlock { trace } => format!("deadlock at {}", trace.len()),
            Self::Stopped { kind } => format!("stopped: {kind}"),
        }
    }

    fn trace(&self) -> Option<&[Value]> {
        match self {
            Self::Invariant { trace, .. } | Self::Deadlock { trace } => Some(trace),
            _ => None,
        }
    }
}

/// How the visited set is kept
#[derive(Clone, Copy, Debug)]
enum Mode {
    /// 8-byte fingerprint slots, the default table
    Full,
    /// 8-byte slots at about 97% load
    Tight(u64),
    /// The compact set at about 70% load
    Compact(u64),
    /// A compact set of 16 buckets and a 64-slot level table, spilling to host memory of
    /// this budget and then to files
    Spill(&'static str),
}

impl Mode {
    /// Every mode, sized for a spec of `distinct` states
    fn all(distinct: u64) -> Vec<Self> {
        vec![
            Self::Full,
            Self::Tight(distinct + distinct / 32),
            Self::Compact((distinct / 5).max(16)),
            Self::Spill("0"),
            Self::Spill("1M"),
            Self::Spill("4M"),
        ]
    }

    fn args(self, dir: &str) -> Vec<String> {
        let s = |a: &[&str]| a.iter().map(|x| x.to_string()).collect();
        match self {
            Self::Full => vec![],
            Self::Tight(n) => s(&["--slots", &n.to_string()]),
            Self::Compact(nb) => s(&["--compact", &nb.to_string()]),
            Self::Spill(ram) => s(&[
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                dir,
                "--spill-ram",
                ram,
            ]),
        }
    }
}

/// The matrix's knobs, from the environment `cargo xtask verify stress` sets
struct Stress {
    deep: bool,
    reps: usize,
    threads: Vec<usize>,
}

/// A count of at least 1, so a stray 0 can never empty the matrix and pass it vacuously
fn nonzero(var: &str, text: &str) -> usize {
    text.trim()
        .parse::<NonZeroUsize>()
        .unwrap_or_else(|e| panic!("{var} takes counts of at least 1, not {text:?}: {e}"))
        .get()
}

fn stress() -> Stress {
    let cpus = std::thread::available_parallelism().map_or(8, NonZeroUsize::get);
    let threads = match std::env::var("WARPSPEC_STRESS_THREADS") {
        Ok(list) => list
            .split(',')
            .map(|t| nonzero("WARPSPEC_STRESS_THREADS", t))
            .collect(),
        Err(_) => vec![1, 4, cpus.max(8)],
    };
    Stress {
        deep: std::env::var_os("WARPSPEC_STRESS_DEEP").is_some_and(|v| v == "1"),
        reps: std::env::var("WARPSPEC_STRESS_REPS")
            .map_or(1, |r| nonzero("WARPSPEC_STRESS_REPS", &r)),
        threads,
    }
}

/// One check of `spec` with `cfg`; `bits` is `--int-bits`, the generator's default when None
fn check(spec: &str, cfg: &str, bits: Option<u32>, mode: Mode, threads: usize) -> Checked {
    // a fresh directory per run, removed even when an assertion below unwinds
    let base = target().join("metamorphic-spill");
    std::fs::create_dir_all(&base).expect("spill base");
    let spill = tempfile::tempdir_in(&base).expect("spill dir");
    let dir = spill.path();
    let threads_arg = threads.to_string();
    let bits_arg = bits.map(|b| b.to_string());
    // --compact needs --skip-liveness, and every mode shares one runner per width with it
    let mut args = vec![
        "check",
        spec,
        cfg,
        "--cpu",
        "--json",
        "--skip-liveness",
        "--threads",
        &threads_arg,
    ];
    if let Some(b) = &bits_arg {
        args.extend(["--int-bits", b]);
    }
    let mode_args = mode.args(dir.to_str().expect("utf-8"));
    args.extend(mode_args.iter().map(String::as_str));
    let what = format!("{cfg} --int-bits {bits:?} {mode:?} {threads} threads");
    let out = run(&args);
    let checked =
        Checked::parse(&json(&out), out.status.code()).unwrap_or_else(|e| panic!("{what}: {e}"));

    // a run's spill files go when it ends, whatever stopped it
    let left = std::fs::read_dir(dir).expect("spill dir").count();
    assert_eq!(left, 0, "{what}: {left} files left in {}", dir.display());
    checked
}

/// Checks `cfg` at every width, mode, thread count and repeat; every outcome's class must
/// be `want`, and each counterexample must pass `valid`
fn agree(
    spec: &str,
    cfg: &str,
    widths: &[Option<u32>],
    modes: &[Mode],
    want: &str,
    valid: fn(&[Value]) -> Result<(), String>,
) {
    let s = stress();
    for &bits in widths {
        for &mode in modes {
            for &threads in &s.threads {
                for rep in 0..s.reps {
                    let got = check(spec, cfg, bits, mode, threads);
                    let what =
                        format!("{cfg} --int-bits {bits:?} {mode:?} {threads} threads rep {rep}");
                    assert_eq!(got.class(), want, "{what}");
                    if let Some(trace) = got.outcome.trace()
                        && let Err(e) = valid(trace)
                    {
                        panic!("{what}: invalid counterexample: {e}\n{got:?}");
                    }
                }
            }
        }
    }
}

const LADDER: &str = "tests/specs/Ladder.tla";

/// Every value Ladder's integers reach fits in 8 signed bits, so the widths must agree
const WIDTHS: &[Option<u32>] = &[Some(8), Some(16), Some(32)];

/// Ladder's successors of (x, y), with or without its Down action
fn ladder_next((x, y): (i64, i64), down: bool) -> Vec<(i64, i64)> {
    let mut v = Vec::new();
    if x < 100 {
        v.push((x + 3, y));
    }
    if y < 60 {
        v.push((x, y + 5));
    }
    if down && x > 20 {
        v.push((x - 7, (y * 2) % 61));
    }
    v
}

/// The trace starts at Init and every step is one of Ladder's actions
fn ladder_replays(trace: &[Value], down: bool) -> Result<Vec<(i64, i64)>, String> {
    let xy = |s: &Value| -> Result<(i64, i64), String> {
        Ok((
            s["x"].as_i64().ok_or(format!("no x in {s}"))?,
            s["y"].as_i64().ok_or(format!("no y in {s}"))?,
        ))
    };
    let states = trace.iter().map(xy).collect::<Result<Vec<_>, _>>()?;
    if states.first() != Some(&(0, 0)) {
        return Err(format!("starts at {:?}", states.first()));
    }
    for w in states.windows(2) {
        if !ladder_next(w[0], down).contains(&w[1]) {
            return Err(format!("{:?} -> {:?} is no Ladder step", w[0], w[1]));
        }
    }
    Ok(states)
}

fn no_trace(_: &[Value]) -> Result<(), String> {
    Ok(())
}

#[test]
fn ladder_counts_agree_across_widths_modes_and_threads() {
    // TLC: 16386 states generated, 5850 distinct states found, depth 60
    agree(
        LADDER,
        "tests/specs/Ladder.cfg",
        WIDTHS,
        &Mode::all(5850),
        "pass 5850/16386/60 (exit 0)",
        no_trace,
    );
}

#[test]
fn ladder_violation_agrees_across_widths_modes_and_threads() {
    // TLC: Small fails in State 41
    agree(
        LADDER,
        "tests/specs/LadderBad.cfg",
        WIDTHS,
        &Mode::all(5850),
        "invariant Small at 41 (exit 12)",
        |trace| {
            let states = ladder_replays(trace, true)?;
            let (x, y) = *states.last().expect("a trace");
            if x + y < 150 {
                Err(format!("ends at ({x}, {y}), which satisfies Small"))
            } else {
                Ok(())
            }
        },
    );
}

#[test]
fn ladder_deadlock_agrees_across_widths_modes_and_threads() {
    // TLC: deadlock in State 47; Stuck has no Down, so the climb ends at x = 102, y = 60
    agree(
        LADDER,
        "tests/specs/LadderStuck.cfg",
        WIDTHS,
        &Mode::all(455),
        "deadlock at 47 (exit 11)",
        |trace| {
            let states = ladder_replays(trace, false)?;
            let last = *states.last().expect("a trace");
            if ladder_next(last, false).is_empty() {
                Ok(())
            } else {
                Err(format!("{last:?} has successors"))
            }
        },
    );
}

#[test]
fn ladder_widens_from_the_default_width_to_tlcs_counts_in_every_mode() {
    // the default 5-bit integers cannot hold every value x and y reach, so each mode and
    // thread count overflows, widens and checks again from scratch, keeping no state of the
    // narrow run, and must reach TLC's 5850/16386/60
    agree(
        LADDER,
        "tests/specs/Ladder.cfg",
        &[None],
        &Mode::all(5850),
        "pass 5850/16386/60 (exit 0)",
        no_trace,
    );
}

const GRID: &str = "tests/specs/Grid.tla";

#[test]
fn grid_counts_agree_with_threads_inserting_at_once() {
    // TLC: 673217 states generated, 197136 distinct states found, depth 236. Ladder's levels
    // fit in one CPU work chunk, so one thread inserts each; Grid's widest level of 1,712
    // states spans two, so the table and the compact set take concurrent inserts
    let want = "pass 197136/673217/236 (exit 0)";
    let all = Mode::all(197_136);
    let deep = stress().deep;
    // the 16-bucket spill modes are slow on 197,136 states at many threads, so the fast
    // matrix spills at one width and budget; deep runs every mode at every width
    let (fast, spill): (Vec<Mode>, Vec<Mode>) =
        all.iter().partition(|m| !matches!(m, Mode::Spill(_)));
    let (widths, spill_widths): (&[Option<u32>], &[Option<u32>]) = if deep {
        (WIDTHS, WIDTHS)
    } else {
        (&[Some(8), Some(32)], &[Some(8)])
    };
    agree(GRID, "tests/specs/Grid.cfg", widths, &fast, want, no_trace);
    let spill = if deep { spill } else { vec![Mode::Spill("1M")] };
    agree(
        GRID,
        "tests/specs/Grid.cfg",
        spill_widths,
        &spill,
        want,
        no_trace,
    );
}

#[test]
fn larger_specs_agree_across_modes_and_threads_when_deep() {
    if !stress().deep {
        return;
    }
    // TLC v1.8.0: results/tlc/ewd998-n3-w8.log and lm-c6-w24.log
    agree(
        "specs/ewd998/EWD998.tla",
        "specs/ewd998/EWD998_N3_safety.cfg",
        &[None],
        &Mode::all(1_520_618),
        "pass 1520618/11238019/59 (exit 0)",
        no_trace,
    );
    agree(
        "specs/lamport_mutex/MCLamportMutex.tla",
        "specs/lamport_mutex/MCLamportMutex.cfg",
        &[None],
        &Mode::all(724_274),
        "pass 724274/2729079/61 (exit 0)",
        no_trace,
    );
}

/// A resumed search whose saved states pass `--slots` stops on capacity like a search that
/// meets the limit as it runs, and the same checkpoint resumes in a table that holds them
#[test]
fn a_checkpoint_past_the_slots_stops_on_capacity() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("Pair.tla");
    std::fs::write(
        &spec,
        "---- MODULE Pair ----\nEXTENDS Naturals\nVARIABLES x, y\n\
         Init == x = 0 /\\ y = 0\n\
         Next == \\/ x < 3 /\\ x' = x + 1 /\\ y' = y\n        \\/ y < 3 /\\ y' = y + 1 /\\ x' = x\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    let spec = spec.to_str().expect("utf-8");
    for backend in ["jit", "rustc"] {
        let saved = dir.path().join(backend);
        let saved = saved.to_str().expect("utf-8");
        let base = ["check", spec, "--cpu", "--json", "--cpu-backend", backend];
        let paused = warpspec(&[&base[..], &["--checkpoint", saved]].concat())
            .env("TLAGPU_PAUSE_AT_DEPTH", "3")
            .output()
            .expect("run warpspec");
        assert_eq!(json(&paused)["result"], "paused", "{backend}");

        let full = run(&[&base[..], &["--recover", saved, "--slots", "2"]].concat());
        let v = json(&full);
        assert_eq!(full.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "{backend}: {v}");
        assert!(
            v["stats"].is_null() && v["trace"].is_null(),
            "{backend}: {v}"
        );

        let done = run(&[&base[..], &["--recover", saved, "--slots", "64"]].concat());
        let v = json(&done);
        assert_eq!(done.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (16, 25, 7), "{backend}: {v}");
    }
}

/// Two paths build the same set in different orders, so a trace that meets it again compares
/// the state as the search keeps it. The third model meets repeats after the step its
/// invariant raises on, which only TLC's call-stack replay generates
#[test]
fn a_set_built_in_another_order_is_the_same_state() {
    let small = "Cardinality(s) < 2";
    let raises = "Cardinality(s) < 3 \\/ Assert(FALSE, \"three\")";
    let both = "\\/ \\E a \\in 1..3 : s' = s \\cup {<<a>>}\n        \
                \\/ \\E a \\in 1..3 : s' = {<<a>>} \\cup s";
    // TLC's exit, generated and distinct states, and the length of its trace
    for (name, next, invariant, exit, generated, distinct, states) in [
        (
            "Tuples",
            "\\E a \\in 1..2 : s' = s \\cup {<<a>>}",
            small,
            12,
            5,
            4,
            3,
        ),
        (
            "Records",
            "\\E a \\in 1..2 : s' = s \\cup {[n |-> a]}",
            small,
            12,
            5,
            4,
            3,
        ),
        ("Raises", both, raises, 76, 28, 8, 4),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let spec = dir.path().join(format!("{name}.tla"));
        std::fs::write(
            &spec,
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLES s\n\
                 Init == s = {{}}\nNext == {next}\nInv == {invariant}\n====\n"
            ),
        )
        .expect("write the spec");
        std::fs::write(
            spec.with_extension("cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write the cfg");
        let spec = spec.to_str().expect("utf-8");
        // a cold default check can be answered before any compiled search runs, which the
        // other `auto` always reaches
        for backend in ["interp", AUTO_COLD, "auto", "jit", "rustc"] {
            let out = run(&["check", spec, "--cpu", "--json", "--cpu-backend", backend]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{name} {backend}: {v}");
            assert_eq!(
                (
                    v["stats"]["generated"].as_u64(),
                    v["stats"]["distinct"].as_u64()
                ),
                (Some(generated), Some(distinct)),
                "{name} {backend}: {v}"
            );
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(states),
                "{name} {backend}: {v}"
            );
        }
    }
}
