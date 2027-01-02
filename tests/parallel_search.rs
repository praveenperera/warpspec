//! A check on any number of threads gives the report a check on one thread gives, for every
//! storage mode, over levels wide enough that the threads share them
//!
//! One thread's answer is itself checked against the interpreter's, a separate search

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};

use serde_json::{Value, json};
use tempfile::TempDir;

use harness::{counts, json, run};

/// The largest coordinate; odd, so the last corner has no `Swap` and deadlocks
const N: u64 = 9;

/// How many cubes one check walks beside each other, which makes levels wide enough for several
/// threads while the model stays quick to compile
const CUBES: u64 = 8;

/// Cubes of `(x, y, z)` with one of three model values `p` at each point. Every point but those
/// on the axes has several parents, so threads race for almost every state. `h` records the last
/// step where `Track` holds, which a VIEW hides: which `h` a point keeps depends on the parent
/// found first, as which `p` an orbit keeps does under SYMMETRY
const CUBE: &str = r#"---- MODULE Cube ----
EXTENDS Integers, Sequences, TLC
CONSTANTS P, a, b, c, N, Cubes, Track
VARIABLES x, y, z, p, h, r, q
vars == <<x, y, z, p, h, r, q>>
Mark(n) == h' = IF Track THEN n ELSE 0
Init == x = 0 /\ y = 0 /\ z = 0 /\ p \in P /\ h = 0 /\ r \in 1..Cubes /\ q = @INIT@
X == /\ x < N /\ x' = x + 1 /\ UNCHANGED <<y, z>> /\ Mark(1)
     /\ p' \in IF x = 4 THEN P \ {p} ELSE {p}
Y == y < N /\ y' = y + 1 /\ UNCHANGED <<x, z, p>> /\ Mark(2)
Z == z < N /\ z' = z + 1 /\ UNCHANGED <<x, y, p>> /\ Mark(3)
Swap == x % 2 = 0 /\ p' \in P \ {p} /\ UNCHANGED <<x, y, z, h>>
Fault == /\ x = 5 /\ y = 4 /\ z = 6 /\ p = b
         /\ Assert(FALSE, "boom") /\ UNCHANGED <<x, y, z, p, h>>
Moves == X \/ Y \/ Z \/ Swap
Next == Moves /\ r' = r /\ @NEXT@
Faulty == (Moves \/ Fault) /\ r' = r /\ @NEXT@
Spec == Init /\ [][Next]_vars /\ WF_vars(X /\ r' = r /\ @NEXT@)
TypeOK == x \in 0..N /\ y \in 0..N /\ z \in 0..N /\ p \in P /\ h \in 0..3 /\ r \in 1..Cubes
          /\ @TYPE@
Hole == ~(x = 4 /\ y = 7 /\ z = 5 /\ p = c)
Holes == x + y + z = 14 => (7 * x + 3 * y + z) % 50 # 0
Point == x = 5 /\ y = 4 /\ z = 3
KeptX == Point /\ p = a => h # 1
KeptY == Point /\ p = a => h # 2
KeptZ == Point /\ p = a => h # 3
KeptA == Point => p # a
KeptB == Point => p # b
KeptC == Point => p # c
Below == x + y + z <= 16
Climb == ~(x = 5 /\ x' = 6 /\ y > 3)
Jump == [][~(x = 6 /\ x' = 7 /\ y = 5 /\ z = 2)]_vars
Live == <>(x = N)
LiveBad == <>(y = 3)
View == <<x, y, z, p, r>>
Perms == Permutations(P)
====
"#;

/// How the module stores `q`, a function of the point
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Values {
    /// A constant
    Packed,
    /// A sequence of sequences, which the model interns
    Interned,
}

impl Values {
    fn module(self) -> String {
        let (init, next, typed) = match self {
            Self::Packed => ("0", "q' = 0", "q = 0"),
            Self::Interned => (
                "<<0>>",
                "((x' % 2 = 0 /\\ q' = <<0>>) \\/ (x' % 2 = 1 /\\ q' = [a |-> 0]))",
                "TRUE",
            ),
        };
        CUBE.replace("@INIT@", init)
            .replace("@NEXT@", next)
            .replace("@TYPE@", typed)
    }
}

/// How a check keeps the states it found
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Storage {
    Exact,
    Wide,
    Compact,
    Spilled,
    CompactSpilled,
}

impl Storage {
    const ALL: [Self; 5] = [
        Self::Exact,
        Self::Wide,
        Self::Compact,
        Self::Spilled,
        Self::CompactSpilled,
    ];

    fn args(self, spill: &str) -> Vec<&str> {
        match self {
            Self::Exact => vec![],
            Self::Wide => vec!["--fp128"],
            Self::Compact => vec!["--compact", "2^18"],
            Self::Spilled => vec!["--spill", spill, "--spill-ram", "0"],
            Self::CompactSpilled => {
                vec!["--compact", "1024", "--spill", spill, "--spill-ram", "0"]
            }
        }
    }

    fn compact(self) -> bool {
        matches!(self, Self::Compact | Self::CompactSpilled)
    }
}

/// A spec in a directory of its own
struct Model {
    dir: TempDir,
    values: Values,
}

impl Model {
    fn new(values: Values) -> Self {
        let dir = tempfile::tempdir().expect("a temporary directory");
        std::fs::write(dir.path().join("Cube.tla"), values.module()).expect("write the spec");
        Self { dir, values }
    }

    /// The report of the check `cfg` asks for
    fn check(&self, cfg: &str, backend: &str, threads: &str, storage: Storage) -> Value {
        let track = if cfg.contains("VIEW") {
            "TRUE"
        } else {
            "FALSE"
        };
        let text = format!(
            "CONSTANTS P = {{a, b, c}} a = a b = b c = c N = {N} Cubes = {CUBES} Track = {track}\n{cfg}\n"
        );
        let conf = self.dir.path().join("Cube.cfg");
        std::fs::write(&conf, text).expect("write the cfg");
        let spill = self.fresh_spill();
        let (spec, conf) = (self.dir.path().join("Cube.tla"), conf);
        let mut args = vec![
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            threads,
            "--json",
        ];
        args.extend(storage.args(arg(&spill)));
        json(&run(&args))
    }

    fn fresh_spill(&self) -> PathBuf {
        let spill = self.dir.path().join("spill");
        match std::fs::remove_dir_all(&spill) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("empty {spill:?}: {e}"),
            Ok(()) | Err(_) => spill,
        }
    }

    /// Checks `cfg` on one and eight threads under every storage mode that takes it, and on two
    /// under one of them, and gives the report they agree on
    fn agree(&self, backend: &str, cfg: &str) -> Value {
        let what = format!("{:?} {backend} {cfg:?}", self.values);
        let first = self.check(cfg, backend, "1", Storage::Exact);
        assert!(first["error"]["kind"] != "runner", "{what}: {first}");
        let oracle = self.check(cfg, "interp", "1", Storage::Exact);
        assert_eq!(
            outcome(&first),
            outcome(&oracle),
            "{what} beside the interpreter"
        );
        for storage in Storage::ALL {
            // --compact takes neither a VIEW nor a temporal property
            if storage.compact() && (cfg.contains("VIEW") || cfg.contains("PROPERTY")) {
                continue;
            }
            let (one, more): (_, &[&str]) = match storage {
                Storage::Exact => (first.clone(), &["2", "8"]),
                _ => (self.check(cfg, backend, "1", storage), &["8"]),
            };
            assert_eq!(outcome(&one), outcome(&first), "{what} {storage:?}");
            for threads in more.iter().copied() {
                let many = self.check(cfg, backend, threads, storage);
                assert_eq!(
                    many["threads"].to_string(),
                    threads,
                    "{what} {storage:?}: {many}"
                );
                assert_eq!(
                    whole(&many),
                    whole(&one),
                    "{what} {storage:?} on {threads} threads"
                );
            }
        }
        first
    }
}

fn arg(path: &Path) -> &str {
    path.to_str().expect("a UTF-8 path")
}

/// The answer every engine and storage mode gives
fn outcome(v: &Value) -> Value {
    let states = |trace: &Value| match trace.as_array() {
        Some(steps) => steps.iter().map(|s| s["vars"].clone()).collect(),
        None => Value::Null,
    };
    json!({
        "result": v["result"],
        "exit": v["exit_code"],
        "violation": v["violation"],
        "error": v["error"]["kind"],
        "trace": states(&v["trace"]),
        "counts": counts(v),
    })
}

/// A report without what tells one run from another of the same check: its times, thread count,
/// how the threads shared the work, cache and log
fn whole(v: &Value) -> Value {
    let mut v = v.clone();
    let report = v.as_object_mut().expect("a report");
    for key in [
        "threads",
        "workers_ran",
        "parallel_batches",
        "timings",
        "cache",
        "runner",
        "runner_log",
        "notes",
    ] {
        report.remove(key);
    }
    if let Some(stats) = report["stats"].as_object_mut() {
        stats
            .retain(|k, _| !matches!(k.as_str(), "seconds" | "distinct_per_s" | "generated_per_s"));
    }
    v
}

/// Points of the cubes, each with the three values of `p`
const POINTS: u64 = CUBES * (N + 1) * (N + 1) * (N + 1);

const PLAIN: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\n";

/// The counts of [`PLAIN`]'s whole graph
fn plain_counts() -> (u64, u64, u64) {
    // each axis steps from every point below its end, twice as often where X changes p, and
    // Swap goes two ways from the even half
    let side = CUBES * (N + 1) * (N + 1);
    let steps = 3 * N * side + side + 2 * POINTS / 2;
    (3 * POINTS, 3 * CUBES + 3 * steps, 3 * N + 1)
}

#[test]
fn a_whole_graph_has_one_set_of_counts() {
    let model = Model::new(Values::Packed);
    let v = model.agree("jit", PLAIN);
    assert_eq!(
        (&v["result"], counts(&v)),
        (&json!("ok"), plain_counts()),
        "{v}"
    );

    let v = model.agree("jit", &format!("{PLAIN}CONSTRAINT Below\n"));
    assert_eq!((&v["result"], counts(&v).2), (&json!("ok"), 17), "{v}");
    let v = model.agree("jit", &format!("{PLAIN}ACTION_CONSTRAINT Climb\n"));
    assert_eq!(
        (&v["result"], counts(&v).0),
        (&json!("ok"), 3 * POINTS),
        "{v}"
    );
}

/// Threads intern the values of the states they make at once
#[test]
fn interned_values_have_one_answer() {
    let model = Model::new(Values::Interned);
    let v = model.agree("jit", PLAIN);
    assert!(
        v["notes"]
            .to_string()
            .contains("Interned values are held as handles"),
        "{v}"
    );
    assert_eq!(
        (&v["result"], counts(&v)),
        (&json!("ok"), plain_counts()),
        "{v}"
    );
    let v = model.agree("jit", &format!("{PLAIN}INVARIANT Holes\n"));
    assert_eq!((&v["exit_code"], last(&v).1), (&json!(12), 15), "{v}");
    for (keys, invariants) in KEYS {
        let v = model.agree("jit", &format!("{PLAIN}{keys}\nINVARIANTS {invariants}\n"));
        assert_eq!(
            (&v["exit_code"], last(&v)),
            (&json!(12), ([5, 4, 3], 13)),
            "{v}"
        );
    }
}

/// x, y and z of a trace's last state, and how long the trace is
fn last(v: &Value) -> ([u64; 3], usize) {
    let trace = v["trace"].as_array().expect("a trace");
    let vars = &trace.last().expect("a last state")["vars"];
    let at = ["x", "y", "z"].map(|k| vars[k].as_u64().expect("a coordinate"));
    (at, trace.len())
}

#[test]
fn the_first_failure_in_order_is_the_one_reported() {
    let model = Model::new(Values::Packed);
    let v = model.agree("jit", &format!("{PLAIN}INVARIANT Hole\n"));
    assert_eq!(
        (&v["exit_code"], last(&v)),
        (&json!(12), ([4, 7, 5], 17)),
        "{v}"
    );

    // several states of one level break it
    let v = model.agree("jit", &format!("{PLAIN}INVARIANT Holes\n"));
    assert_eq!((&v["exit_code"], last(&v).1), (&json!(12), 15), "{v}");

    // the constraint drops the states past it, which are checked before they are dropped
    let v = model.agree(
        "jit",
        &format!("{PLAIN}CONSTRAINT Below\nINVARIANT Below\n"),
    );
    assert_eq!((&v["exit_code"], last(&v).1), (&json!(12), 18), "{v}");

    let v = model.agree("jit", "INIT Init\nNEXT Next\nINVARIANT TypeOK\n");
    assert_eq!(
        (&v["exit_code"], last(&v)),
        (&json!(11), ([N, N, N], 3 * N as usize + 1)),
        "{v}"
    );

    let v = model.agree("jit", &PLAIN.replace("NEXT Next", "NEXT Faulty"));
    assert_eq!(
        (&v["result"], last(&v)),
        (&json!("error"), ([5, 4, 6], 16)),
        "{v}"
    );

    let v = model.agree("jit", &format!("{PLAIN}PROPERTY Jump\n"));
    assert_eq!(
        (&v["exit_code"], last(&v)),
        (&json!(13), ([7, 5, 2], 15)),
        "{v}"
    );
}

/// Keys that each name several states, beside invariants over what the key leaves out, of which
/// exactly one fails at [`CUBE`]'s `Point`: the one that forbids the state found first
const KEYS: [(&str, &str); 2] = [
    ("VIEW View", "KeptX KeptY KeptZ"),
    ("SYMMETRY Perms", "KeptA KeptB KeptC"),
];

#[test]
fn a_key_of_several_states_keeps_the_first_found() {
    let model = Model::new(Values::Packed);
    for (keys, invariants) in KEYS {
        let v = model.agree("jit", &format!("{PLAIN}{keys}\n"));
        let states = if keys.starts_with("VIEW") { 3 } else { 1 };
        assert_eq!(
            (&v["result"], counts(&v).0),
            (&json!("ok"), states * POINTS),
            "{keys}: {v}"
        );
        let v = model.agree("jit", &format!("{PLAIN}{keys}\nINVARIANTS {invariants}\n"));
        assert_eq!(
            (&v["exit_code"], last(&v)),
            (&json!(12), ([5, 4, 3], 13)),
            "{keys}: {v}"
        );
    }
}

#[test]
fn a_temporal_property_has_one_answer() {
    let model = Model::new(Values::Packed);
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\n";
    let v = model.agree("jit", &format!("{cfg}PROPERTY Live\n"));
    assert_eq!(
        (&v["result"], counts(&v).0),
        (&json!("ok"), 3 * POINTS),
        "{v}"
    );
    let v = model.agree("jit", &format!("{cfg}PROPERTY LiveBad\n"));
    assert_eq!(v["exit_code"], 13, "{v}");
    assert!(v["lasso_trace"].is_object(), "{v}");
}

/// The rustc runner is a process of its own around the same search
#[test]
fn the_same_answer_on_any_threads_on_rustc() {
    let model = Model::new(Values::Packed);
    for backend in crate::harness::active_backends(&["rustc"]) {
        let v = model.agree(backend, &format!("{PLAIN}INVARIANT Hole\n"));
        assert_eq!(v["exit_code"], 12, "{v}");
    }
}

/// Checkpoint v2 save + resume under parallel BFS matches an uninterrupted run across plain,
/// SYMMETRY, VIEW + CONSTRAINT with pruned initial states, and `--spill`
#[test]
fn checkpoint_v2_resumes_parallel_plain_symmetry_view_constraint_and_spill() {
    let dir = tempfile::tempdir().expect("tempdir");
    let spec = dir.path().join("CkView.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE CkView ----
EXTENDS Integers, TLC
CONSTANTS P, a, b
VARIABLES x, y, p, h
Init == x \in 0..2 /\ y = 0 /\ p \in P /\ h = 0
Next == \/ (x < 4 /\ x' = x + 1 /\ y' = y /\ p' = p /\ h' = 1)
        \/ (y < 4 /\ y' = y + 1 /\ x' = x /\ p' = p /\ h' = 2)
        \/ (x' = x /\ y' = y /\ p' \in P \ {p} /\ h' = h)
View == <<x, y, p>>
Perms == Permutations(P)
InitPrune == x >= 1 /\ x + y <= 6
TypeOK == x \in 0..4 /\ y \in 0..4 /\ p \in P /\ h \in 0..2
Bad == ~(x = 4 /\ y = 2 /\ p = a)
====
"#,
    )
    .expect("write spec");

    let run_with_env = |args: &[&str], pause_at: Option<&str>| -> Value {
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(args).env_remove("TLAGPU_PAUSE_AT_DEPTH");
        if let Some(d) = pause_at {
            cmd.env("TLAGPU_PAUSE_AT_DEPTH", d);
        }
        let out = cmd.output().expect("run warpspec");
        json(&out)
    };

    let cases: &[(&str, &str, bool)] = &[
        (
            "plain",
            "CONSTANTS P = {a, b} a = a b = b\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\n",
            false,
        ),
        (
            "symmetry",
            "CONSTANTS P = {a, b} a = a b = b\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nSYMMETRY Perms\nINVARIANT TypeOK\n",
            false,
        ),
        (
            "view_constraint_pruned_init",
            "CONSTANTS P = {a, b} a = a b = b\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW View\nCONSTRAINT InitPrune\nINVARIANT Bad\n",
            false,
        ),
        (
            "spill",
            "CONSTANTS P = {a, b} a = a b = b\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW View\nCONSTRAINT InitPrune\nINVARIANT TypeOK\n",
            true,
        ),
    ];

    for (name, cfg_text, use_spill) in cases {
        let cfg = dir.path().join(format!("{name}.cfg"));
        std::fs::write(&cfg, cfg_text).expect("write cfg");
        let ck_dir = dir.path().join(format!("ck-{name}"));
        let spill_dir = dir.path().join(format!("spill-{name}"));
        let mut base = vec![
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "4",
            "--json",
        ];
        if *use_spill {
            base.extend(["--spill", arg(&spill_dir), "--spill-ram", "0"]);
        }

        let whole = run_with_env(&base, None);
        let mut save_args = base.clone();
        save_args.extend(["--checkpoint", arg(&ck_dir), "--checkpoint-interval", "0"]);
        let paused = run_with_env(&save_args, Some("3"));
        assert_eq!(paused["exit_code"], 3, "{name}: {paused}");

        let manifest = std::fs::read_to_string(ck_dir.join("manifest.json")).expect("manifest");
        assert!(
            manifest.contains("\"version\": 3"),
            "{name}: expected a version 3 manifest:\n{manifest}"
        );

        let mut resume_args = base.clone();
        resume_args.extend(["--recover", arg(&ck_dir)]);
        let resumed = run_with_env(&resume_args, None);
        assert_eq!(
            outcome(&resumed),
            outcome(&whole),
            "{name}: resumed differs from uninterrupted"
        );
    }
}
