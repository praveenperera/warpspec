//! The representation × storage × feature × backend cross-product: one spec per value
//! representation of its payload variable `v`, beside a sequence `s` and a function `f` over
//! model values, checked under every cfg feature and storage mode on each CPU backend, each
//! cell against TLC's exit code, counts, violation and trace
//!
//! TLC's answers live in `cross_product/tlc.json`. With TLC's jar at hand (`TLA2TOOLS_JAR`,
//! or `tools/tla2tools.jar`) and `java` on the PATH, `tlc_gives_the_recorded_answers` reruns
//! TLC on every spec and checks them; `CROSS_PRODUCT_BLESS=1` rewrites the file from TLC's
//! output instead. TLC is a dev-time oracle only, so CI checks warpspec against the file
//!
//! A cell warpspec refuses, such as `--compact` under a `VIEW`, must stop with that refusal
//! (exit 1, `stopped`) rather than answer: a refusal is never a wrong answer. A liveness
//! counterexample goes by the shortest stem into the first fair accepting component the search
//! completes, not by TLC's lasso (docs/architecture.md), so a lasso cell checks TLC's verdict
//! and counts, that the lasso is a fair behavior violating the property, and that every backend
//! and storage mode prints the same lasso. Separate worker, DFID and seeded simulation
//! cells check the reported engine and search against TLC faafd17

#[path = "support/harness.rs"]
mod harness;
#[path = "support/pipeline.rs"]
mod pipeline;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

use serde_json::{Value, json};

use harness::{AUTO_COLD, active_backends, json, repo, target, warpspec};
use pipeline::Fixture;
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant, VarRepr};

/// How a representation's payload `v` starts, steps and is measured, and how the compiled
/// layout must store it, which shows the model really holds `v` that way
struct Rep {
    name: &'static str,
    /// Extra `CONSTANTS`, each after a comma
    constants: &'static str,
    /// Extra cfg constant assignments
    cfg_constants: &'static str,
    init: &'static str,
    /// `v'` after pushing `x` onto `s`
    step: &'static str,
    /// An integer view of `v`, for `VIEW`
    size: &'static str,
    /// A `TypeOK` conjunct over `v`
    type_ok: &'static str,
    /// Whether the compiled layout stores `v` this way
    layout: fn(&VarRepr) -> bool,
    /// Why the compiler declines `VIEW View`, which the interpreter answers: `VSize` reads into
    /// a `v` held behind an arena handle, and a VIEW's key is computed without the arena
    view_decline: Option<&'static str>,
}

/// One word of packed record fields
const PACKED: Rep = Rep {
    name: "packed",
    constants: "",
    cfg_constants: "",
    init: "[a |-> 0, b |-> FALSE]",
    step: "[a |-> (v.a + x) % 4, b |-> ~v.b]",
    size: "v.a",
    type_ok: "v \\in [a : 0..3, b : BOOLEAN]",
    layout: |r| matches!(r, VarRepr::Record(fields) if fields.len() == 2),
    view_decline: None,
};

/// A sparse set of records whose `from` steps through 1..6002, a universe too wide for a bitset
const SPARSE: Rep = Rep {
    name: "sparse",
    constants: "",
    cfg_constants: "",
    init: "{}",
    step: "IF Cardinality(v) < 2 THEN v \\cup {[from |-> 3000 * x + Len(s) + 1, tag |-> \"t\"]} ELSE {}",
    size: "Cardinality(v)",
    type_ok: "v \\subseteq [from : 1..7000, tag : {\"t\", \"u\"}]",
    layout: |r| matches!(r, VarRepr::SparseSet { .. }),
    view_decline: None,
};

/// A record whose fields come and go, each a sequence. A packed layout holds a function on a
/// changing domain only where each of its values takes one leaf, so this one needs a handle
const INTERNED: Rep = Rep {
    name: "interned",
    constants: "",
    cfg_constants: "",
    init: "[a |-> <<>>]",
    step: "LET key == IF x = 1 THEN \"b\" ELSE \"c\" IN \
           IF Cardinality(DOMAIN v) < 2 \
           THEN [k \\in DOMAIN v \\cup {key} |-> IF k = key THEN s ELSE v[k]] \
           ELSE [a |-> s]",
    size: "Cardinality(DOMAIN v)",
    type_ok: "DOMAIN v \\subseteq {\"a\", \"b\", \"c\"} /\\ \\A k \\in DOMAIN v : v[k] \\in Seq(0..2)",
    layout: |r| matches!(r, VarRepr::Interned),
    view_decline: Some("DOMAIN of a value whose sort is no function"),
};

/// `NULL` or one of 70 records, a variant record with a model value
const NULLABLE: Rep = Rep {
    name: "nullable",
    constants: ", NULL",
    cfg_constants: " NULL = NULL",
    init: "NULL",
    step: "IF v = NULL THEN [a |-> x] ELSE IF v.a >= 66 THEN NULL ELSE [a |-> v.a + 1 + x]",
    size: "IF v = NULL THEN 0 ELSE (v.a % 3) + 1",
    type_ok: "v = NULL \\/ v.a \\in 0..70",
    layout: |r| matches!(r, VarRepr::Enum { .. } | VarRepr::Interned),
    view_decline: Some("an equality of a Dynamic with a Model"),
};

/// Every representation the matrix crosses; a wide (N-word) payload joins as one more entry
const REPS: &[&Rep] = &[&PACKED, &SPARSE, &INTERNED, &NULLABLE];

/// The CPU backends every cell runs on: the JIT, the rustc runner, and the default backend
/// on a cold check, which gives tier 0's verdict wherever tier 0 checks the spec; tier 0 runs
/// only the exact search with no diagnostics, so the cold default runs only those cells
const BACKENDS: &[&str] = &["jit", "rustc", AUTO_COLD];

/// The module of `rep`: the payload `v`, a sequence `s` mapped with `[j \in 1..Len(s) |-> ..]`
/// and filtered with `SelectSeq`, and a function `f` over model values updated by a nested,
/// multi-path `EXCEPT` and read through `DOMAIN`. `Flag`, a constant the cfg substitutes with
/// `<-`, gates the `Push(2)` branch
fn module(rep: &Rep) -> String {
    let Rep {
        constants,
        init,
        step,
        size,
        type_ok,
        ..
    } = rep;
    format!(
        r#"---- MODULE X ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS P1, P2, Flag{constants}
Procs == {{P1, P2}}
VARIABLES v, s, f
vars == <<v, s, f>>
VStep(x) == {step}
VSize == {size}
Zero == [p \in Procs |-> [c |-> 0, d |-> <<0, 0>>]]
Init == /\ v = {init}
        /\ s = <<>>
        /\ f = Zero
Push(x) == /\ Len(s) < 2
           /\ Flag \/ x # 2
           /\ s' = Append(s, x)
           /\ v' = VStep(x)
           /\ UNCHANGED f
Map == /\ s # <<>>
       /\ s' = [j \in 1..Len(s) |-> (s[j] + j) % 3]
       /\ UNCHANGED <<v, f>>
Filter == /\ SelectSeq(s, LAMBDA e : e # 0) # s
          /\ s' = SelectSeq(s, LAMBDA e : e # 0)
          /\ UNCHANGED <<v, f>>
Bump(p) == /\ f[p].c < 2
           /\ f' = [f EXCEPT ![p].c = @ + 1, ![p].d[1] = Len(s)]
           /\ UNCHANGED <<v, s>>
Next == \/ \E x \in 0..2 : Push(x)
        \/ Map
        \/ Filter
        \/ \E p \in Procs : Bump(p)
Spec == Init /\ [][Next]_vars /\ WF_vars(Bump(P1))
TypeOK == /\ Len(s) <= 2
          /\ \A j \in DOMAIN s : s[j] \in 0..2
          /\ DOMAIN f = Procs
          /\ \A p \in Procs : f[p].c \in 0..2 /\ f[p].d[1] \in 0..2 /\ f[p].d[2] = 0
          /\ {type_ok}
Bad == ~(f[P1].c = 2 /\ f[P2].c = 1 /\ s = <<1, 0>>)
Bound == Len(s) < 2 /\ f[P1].c < 2
BeyondBound == Len(s) < 2
AsymOK == ~(f[P1].c = 1 /\ f[P2].c = 0 /\ Len(s) = 1)
AsymHidden == ~(f[P2].c = 1 /\ f[P1].c = 0)
View == <<VSize, Len(s), f>>
Live == <>(f[P1].c = 2)
LiveBad == <>[](s = <<>>)
Perms == Permutations(Procs)
====
"#
    )
}

/// One cfg over a representation's module
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Model {
    /// No violation; `Flag <- TRUE`
    Pass,
    /// `Bad` fails; `Flag <- FALSE`
    Viol,
    /// `CONSTRAINT Bound` prunes the state space without violating `TypeOK`
    Constraint,
    /// `CONSTRAINT Bound` with `BeyondBound`, broken only on a constrained successor, which
    /// TLC checks before applying the constraint
    ConstraintViol,
    /// `SYMMETRY` with an asymmetric invariant only a symmetric copy breaks, which TLC never
    /// checks
    SymPass,
    /// `SYMMETRY` with an asymmetric invariant the kept orbit member breaks
    SymViol,
    View,
    /// A liveness `PROPERTY` that holds under `WF`
    Live,
    /// A liveness `PROPERTY` violated on a lasso
    LiveBad,
}

impl Model {
    const ALL: [Model; 9] = [
        Model::Pass,
        Model::Viol,
        Model::Constraint,
        Model::ConstraintViol,
        Model::SymPass,
        Model::SymViol,
        Model::View,
        Model::Live,
        Model::LiveBad,
    ];

    fn name(self) -> &'static str {
        match self {
            Model::Pass => "Pass",
            Model::Viol => "Viol",
            Model::Constraint => "Constraint",
            Model::ConstraintViol => "ConstraintViol",
            Model::SymPass => "SymPass",
            Model::SymViol => "SymViol",
            Model::View => "View",
            Model::Live => "Live",
            Model::LiveBad => "LiveBad",
        }
    }

    fn liveness(self) -> bool {
        matches!(self, Model::Live | Model::LiveBad)
    }

    fn cfg(self, rep: &Rep) -> String {
        let flag = if self == Model::Viol { "FALSE" } else { "TRUE" };
        let body = match self {
            Model::Pass => "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            Model::Viol => "INIT Init\nNEXT Next\nINVARIANT TypeOK Bad\n",
            Model::Constraint => "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT Bound\n",
            Model::ConstraintViol => {
                "INIT Init\nNEXT Next\nINVARIANT TypeOK BeyondBound\nCONSTRAINT Bound\n"
            }
            Model::SymPass => "INIT Init\nNEXT Next\nINVARIANT TypeOK AsymHidden\nSYMMETRY Perms\n",
            Model::SymViol => {
                "INIT Init\nNEXT Next\nINVARIANT TypeOK AsymHidden AsymOK\nSYMMETRY Perms\n"
            }
            Model::View => "INIT Init\nNEXT Next\nINVARIANT TypeOK\nVIEW View\n",
            Model::Live => "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Live\n",
            Model::LiveBad => "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY LiveBad\n",
        };
        format!(
            "CONSTANTS P1 = P1 P2 = P2{} Flag <- {flag}\n{body}CHECK_DEADLOCK FALSE\n",
            rep.cfg_constants
        )
    }
}

/// Where the search keeps its visited states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Storage {
    Exact,
    /// `--compact 2^14`
    Compact,
    /// A compact set of 64 buckets spilling to disk with no host memory (`--spill-ram 0`); for
    /// a liveness model, the liveness pass's own spill tier
    Spill,
    /// The plain table keyed on 128-bit fingerprints (`--fp128`), which must answer exactly
    /// as the 64-bit one does
    Fp128,
}

const STORAGES: [Storage; 4] = [
    Storage::Exact,
    Storage::Compact,
    Storage::Spill,
    Storage::Fp128,
];

impl Storage {
    fn args(self, model: Model, spill: &Path) -> Vec<String> {
        let spill = spill.to_str().expect("a UTF-8 path").to_string();
        let v: Vec<&str> = match (self, model.liveness()) {
            (Storage::Exact, _) => vec![],
            (Storage::Compact, _) => vec!["--compact", "2^14"],
            (Storage::Spill, false) => {
                vec!["--compact", "64", "--spill", &spill, "--spill-ram", "0"]
            }
            (Storage::Spill, true) => vec!["--spill", &spill, "--spill-ram", "0"],
            (Storage::Fp128, _) => vec!["--fp128"],
        };
        v.into_iter().map(String::from).collect()
    }
}

/// A flag a cell adds to the plain check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Extra {
    None,
    /// `--continue`, against TLC's `-continue`
    Continue,
    /// `--tlc-ints`, which must not change a model whose integers TLC's 32 bits hold
    TlcInts,
    /// `--coverage`, against TLC's `-coverage`
    Coverage,
    /// `--dump-dot`, against TLC's `-dump dot,actionlabels`
    DumpDot,
    /// `--checkpoint` paused at depth 4 by the testing hook, then `--recover`
    Checkpoint,
}

/// What a cell must give
enum Want<'a> {
    /// TLC's recorded answer
    Tlc(&'a Value),
    /// A refusal whose message holds this text
    Refused(&'static str),
}

/// Why the compiler declines a model, if it does: a forced backend then refuses the check and
/// the default one leaves it to the interpreter
fn decline(rep: &Rep, model: Model) -> Option<&'static str> {
    (model == Model::View).then_some(rep.view_decline).flatten()
}

/// Why warpspec refuses a cell on `backend`, if it does
fn refusal(rep: &Rep, model: Model, storage: Storage, backend: &str) -> Option<&'static str> {
    if model == Model::View && matches!(storage, Storage::Compact | Storage::Spill) {
        return Some("--compact under the cfg's VIEW is not supported");
    }
    if backend == AUTO_COLD {
        return None;
    }
    decline(rep, model)
}

/// The cells of one model: every storage mode, and the flags that model exercises
fn cells(model: Model) -> Vec<(Storage, Extra)> {
    let mut out: Vec<(Storage, Extra)> = STORAGES.iter().map(|&s| (s, Extra::None)).collect();
    let extras: &[Extra] = match model {
        Model::Pass => &[Extra::Coverage, Extra::DumpDot, Extra::Checkpoint],
        Model::Viol => &[Extra::Continue],
        Model::SymViol => &[Extra::Continue],
        _ => &[],
    };
    out.extend(extras.iter().map(|&e| (Storage::Exact, e)));
    // --fp128 keys every set on 128 bits, so the modes that read the table run under it too
    out.extend(
        extras
            .iter()
            .filter(|&&e| matches!(e, Extra::Continue | Extra::Checkpoint))
            .map(|&e| (Storage::Fp128, e)),
    );
    if matches!(model, Model::Pass | Model::Viol) {
        // --tlc-ints across every storage mode
        out.extend(STORAGES.iter().map(|&s| (s, Extra::TlcInts)));
    }
    if model == Model::SymViol {
        // --continue keeps its own visited set, so --compact and --spill must not change its answer
        out.push((Storage::Compact, Extra::Continue));
        out.push((Storage::Spill, Extra::Continue));
    }
    out
}

/// The key of TLC's answer for a model, and for its `-continue` run
fn key(rep: &Rep, model: Model, extra: Extra) -> String {
    match extra {
        Extra::Continue => format!("{}/{}/continue", rep.name, model.name()),
        _ => format!("{}/{}", rep.name, model.name()),
    }
}

/// TLC's recorded answers
fn recorded() -> &'static BTreeMap<String, Value> {
    static R: OnceLock<BTreeMap<String, Value>> = OnceLock::new();
    R.get_or_init(|| {
        let text = std::fs::read_to_string(answers_path()).expect("read cross_product/tlc.json");
        serde_json::from_str(&text).expect("cross_product/tlc.json is JSON")
    })
}

fn answers_path() -> PathBuf {
    repo().join("tests/cross_product/tlc.json")
}

/// Shared normalized expected lassos, checked across both CPU backends and storage modes
fn recorded_lassos() -> &'static BTreeMap<String, Value> {
    static L: OnceLock<BTreeMap<String, Value>> = OnceLock::new();
    L.get_or_init(|| {
        let text = std::fs::read_to_string(lassos_path()).expect("read cross_product/lassos.json");
        serde_json::from_str(&text).expect("cross_product/lassos.json is JSON")
    })
}

fn lassos_path() -> PathBuf {
    repo().join("tests/cross_product/lassos.json")
}

/// Writes `rep`'s module and every model's cfg into a fresh directory, returning it
fn write_rep(rep: &Rep, scratch: &Path) -> PathBuf {
    let dir = scratch.join(rep.name);
    std::fs::create_dir_all(&dir).expect("create the spec directory");
    std::fs::write(dir.join("X.tla"), module(rep)).expect("write the module");
    for m in Model::ALL {
        std::fs::write(dir.join(format!("{}.cfg", m.name())), m.cfg(rep)).expect("write a cfg");
    }
    dir
}

/// A directory under the target directory, emptied
fn fresh(name: &str) -> PathBuf {
    let d = target().join("cross-product").join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("create a scratch directory");
    d
}

/// The values of a trace's states, by variable, with whitespace runs collapsed
fn trace_of(states: &Value) -> Vec<Value> {
    states
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {states}"))
        .iter()
        .map(|st| {
            let action = st["call"]
                .as_str()
                .or_else(|| st["action"].as_str())
                .expect("a step's action");
            let vars: BTreeMap<String, Value> = st["tla"]
                .as_object()
                .expect("a step's values")
                .iter()
                .map(|(k, v)| (k.clone(), json!(squash(v.as_str().expect("a value")))))
                .collect();
            json!({ "action": action, "vars": vars })
        })
        .collect()
}

fn squash(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// distinct, generated and depth from a report or a recorded answer
fn stats(v: &Value) -> Value {
    let s = &v["stats"];
    json!({ "distinct": s["distinct"], "generated": s["generated"], "depth": s["depth"] })
}

/// A DOT graph as its node and edge counts and a digest of its edges, each as the labels of
/// its ends, with their lines sorted since TLC and warpspec print variables in different
/// orders, and its action, so the digest is the graph's up to its fingerprints
fn dot_summary(text: &str) -> Value {
    let mut labels: BTreeMap<&str, String> = BTreeMap::new();
    let mut edges: Vec<(&str, &str, &str)> = Vec::new();
    for line in text.lines() {
        let Some((head, rest)) = line.split_once(' ') else {
            continue;
        };
        if head.parse::<i64>().is_err() {
            continue;
        }
        if let Some(rest) = rest.strip_prefix("-> ") {
            let (to, attrs) = rest.split_once(' ').expect("an edge's attributes");
            edges.push((head, to, quoted(attrs)));
        } else if rest.starts_with("[label=") {
            let mut lines: Vec<&str> = quoted(rest).split("\\n").collect();
            lines.sort_unstable();
            labels.insert(head, lines.join("\\n"));
        }
    }
    let mut named: Vec<String> = edges
        .iter()
        .map(|(a, b, act)| format!("{}|{}|{act}", labels[a], labels[b]))
        .collect();
    named.sort_unstable();
    json!({
        "nodes": labels.len(),
        "edges": edges.len(),
        "digest": format!("{:016x}", fnv1a(named.join("\n").as_bytes())),
    })
}

/// The text of the first `label="..."` in DOT attributes
fn quoted(attrs: &str) -> &str {
    let start = attrs.find("label=\"").expect("a label") + 7;
    let bytes = attrs.as_bytes();
    let mut i = start;
    while bytes[i] != b'"' {
        i += if bytes[i] == b'\\' { 2 } else { 1 };
    }
    &attrs[start..i]
}

/// FNV-1a, a hash whose value never changes between toolchains
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// Runs warpspec on a cell, returning its exit code and report
fn check(
    dir: &Path,
    model: Model,
    backend: &str,
    args: &[String],
    env: &[(&str, &str)],
) -> (Option<i32>, Value) {
    check_with_threads(dir, model, backend, "1", args, env)
}

fn check_with_threads(
    dir: &Path,
    model: Model,
    backend: &str,
    threads: &str,
    args: &[String],
    env: &[(&str, &str)],
) -> (Option<i32>, Value) {
    let tla = dir.join("X.tla");
    let cfg = dir.join(format!("{}.cfg", model.name()));
    let mut all = vec![
        "check".to_string(),
        tla.to_str().expect("utf-8").into(),
        cfg.to_str().expect("utf-8").into(),
        "--cpu".into(),
        "--threads".into(),
        threads.into(),
        "--cpu-backend".into(),
        backend.into(),
        "--json".into(),
    ];
    all.extend(args.iter().cloned());
    let refs: Vec<&str> = all.iter().map(String::as_str).collect();
    let mut cmd = warpspec(&refs);
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run warpspec");
    (out.status.code(), json(&out))
}

/// Checks one report against TLC's recorded answer
fn agrees(what: &str, code: Option<i32>, v: &Value, tlc: &Value, extra: Extra) {
    let exit = tlc["exit"].as_i64().expect("an exit code") as i32;
    if extra == Extra::Continue {
        // TLC's -continue exits 0 past invariant violations; `warpspec check --continue` exits
        // with its highest-ranked failure's code (docs/cli.md), as `warpspec tlc` does not
        let found = tlc["violations"].as_object().expect("TLC's violations");
        let want = if found.is_empty() { exit } else { 12 };
        assert_eq!(code, Some(want), "{what}: {v}");
        assert_eq!(stats(v), stats(tlc), "{what}: {v}");
        let mut seen: BTreeMap<String, u64> = BTreeMap::new();
        for f in v["violations"].as_array().expect("violations") {
            let name = f["name"].as_str().expect("a violation's name").to_string();
            let depth = f["depth"].as_u64().expect("a violation's depth");
            let e = seen.entry(name).or_insert(depth);
            *e = (*e).min(depth);
        }
        assert_eq!(json!(seen), tlc["violations"], "{what}: {v}");
        assert_eq!(v["violation"]["property"], tlc["violation"], "{what}: {v}");
        return;
    }
    assert_eq!(code, Some(exit), "{what}: {v}");
    match exit {
        0 => assert_eq!(stats(v), stats(tlc), "{what}: {v}"),
        12 => {
            assert_eq!(v["violation"]["property"], tlc["violation"], "{what}: {v}");
            assert!(v["trace"].is_array(), "{what}: expected trace: {v}");
            assert_eq!(json!(trace_of(&v["trace"])), tlc["trace"], "{what}: {v}");
        }
        13 => {
            assert_eq!(stats(v), stats(tlc), "{what}: {v}");
            assert_eq!(v["violation"]["property"], tlc["violation"], "{what}: {v}");
        }
        _ => panic!("{what}: no rule for TLC's exit {exit}"),
    }
}

/// Every cell of one representation on one backend
fn matrix(rep: &Rep, backend: &str) {
    let scratch = fresh(&format!("{}-{backend}", rep.name));
    let dir = write_rep(rep, &scratch);
    let spill = scratch.join("spill");
    std::fs::create_dir_all(&spill).expect("create the spill directory");
    let answers = recorded();
    let expected_lasso = recorded_lassos()
        .get(rep.name)
        .unwrap_or_else(|| panic!("{}: no expected lasso recorded", rep.name));
    for model in Model::ALL {
        for (storage, extra) in cells(model) {
            if backend == AUTO_COLD
                && (storage != Storage::Exact || !matches!(extra, Extra::None | Extra::TlcInts))
            {
                continue;
            }
            let what = format!(
                "{} {} {storage:?} {extra:?} on {backend}",
                rep.name,
                model.name()
            );
            let want = match refusal(rep, model, storage, backend) {
                Some(r) => Want::Refused(r),
                None => Want::Tlc(
                    answers
                        .get(&key(rep, model, extra))
                        .unwrap_or_else(|| panic!("{what}: no answer recorded")),
                ),
            };
            let mut args = storage.args(model, &spill);
            match extra {
                Extra::None | Extra::Checkpoint => {}
                Extra::Continue => args.push("--continue".into()),
                Extra::TlcInts => args.push("--tlc-ints".into()),
                Extra::Coverage => args.push("--coverage".into()),
                Extra::DumpDot => {
                    args.push("--dump-dot".into());
                    args.push(scratch.join("graph.dot").to_str().expect("utf-8").into());
                }
            }
            if extra == Extra::Checkpoint {
                let ck = scratch.join("checkpoint");
                let _ = std::fs::remove_dir_all(&ck);
                let ck = ck.to_str().expect("utf-8").to_string();
                let mut save = args.clone();
                save.extend([
                    "--checkpoint".into(),
                    ck.clone(),
                    "--checkpoint-interval".into(),
                    "0".into(),
                ]);
                let (code, v) = check(
                    &dir,
                    model,
                    backend,
                    &save,
                    &[("TLAGPU_PAUSE_AT_DEPTH", "4")],
                );
                assert_eq!(code, Some(3), "{what}: {v}");
                assert_eq!(v["result"], "paused", "{what}: {v}");
                args.extend(["--recover".into(), ck]);
            }
            let (code, v) = check(&dir, model, backend, &args, &[]);
            match want {
                Want::Refused(text) => {
                    assert_eq!(code, Some(1), "{what}: {v}");
                    assert_eq!(v["result"], "stopped", "{what}: {v}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{what}: {v}");
                    assert!(v["stats"].is_null() && v["trace"].is_null(), "{what}: {v}");
                    let msg = v["error"]["message"].as_str().unwrap_or_default();
                    assert!(msg.contains(text), "{what}: {v}");
                }
                Want::Tlc(tlc) => {
                    agrees(&what, code, &v, tlc, extra);
                    if backend == AUTO_COLD {
                        // tier 0 reports where it checks the spec, and the compiled model the
                        // default backend picks where tier 0 promotes or declines it. Where the
                        // compiler declines the spec only the interpreter answers, as a fallback
                        // when the decline comes before tier 0's probe finishes
                        let by = v["cpu_backend"].as_str().unwrap_or_default();
                        let tier0 = &v["tier0"];
                        match (tier0["outcome"].as_str(), decline(rep, model)) {
                            (Some("checked"), _) => assert_eq!(by, "interp", "{what}: {v}"),
                            (Some("fallback"), Some(why)) => {
                                assert_eq!(by, "interp", "{what}: {v}");
                                let reason = tier0["reason"].as_str().unwrap_or_default();
                                assert!(reason.contains(why), "{what}: {v}");
                            }
                            (_, None) => {
                                assert!(matches!(by, "jit" | "rustc"), "{what}: {v}");
                            }
                            (_, Some(_)) => panic!("{what}: no answer to a decline: {v}"),
                        }
                    } else {
                        assert_eq!(v["cpu_backend"], backend, "{what}: {v}");
                    }
                    // a cold check keeps no model to read; the other backends check the layout
                    if backend != AUTO_COLD
                        && model == Model::Pass
                        && storage == Storage::Exact
                        && extra == Extra::None
                    {
                        assert_layout(rep, &what);
                    }
                    match extra {
                        Extra::Coverage => {
                            let got: Vec<Value> = v["coverage"]
                                .as_array()
                                .expect("coverage")
                                .iter()
                                .map(|c| json!([c["action"], c["distinct"], c["generated"]]))
                                .collect();
                            assert_eq!(json!(got), tlc["coverage"], "{what}: {v}");
                        }
                        Extra::DumpDot => {
                            let text = std::fs::read_to_string(scratch.join("graph.dot"))
                                .expect("read the DOT dump");
                            assert_eq!(dot_summary(&text), tlc["dot"], "{what}");
                            assert_eq!(v["dump_dot"]["nodes"], tlc["dot"]["nodes"], "{what}: {v}");
                            assert_eq!(v["dump_dot"]["edges"], tlc["dot"]["edges"], "{what}: {v}");
                        }
                        Extra::Checkpoint => {
                            assert_eq!(v["checkpoint"]["recovered_depth"], 4, "{what}: {v}");
                        }
                        _ => {}
                    }
                    if model == Model::LiveBad {
                        let l = &v["lasso_trace"];
                        assert_lasso_breaks_live_bad(rep, l, &what);
                        assert_eq!(
                            normalize_lasso(l),
                            *expected_lasso,
                            "{what}: lasso differs from the shared cross-backend reference"
                        );
                    }
                }
            }
            if storage == Storage::Spill {
                let left = std::fs::read_dir(&spill)
                    .expect("the spill directory")
                    .count();
                assert_eq!(left, 0, "{what}: spill files left behind");
            }
        }
    }
}

/// The compiled layout stores `v` the way `rep` says
fn assert_layout(rep: &Rep, what: &str) {
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let package = Fixture::load("X", &module(rep), &Model::Pass.cfg(rep))
        .unwrap_or_else(|e| panic!("{what}: {e}"))
        .compile(request, CompileOptions::default())
        .unwrap_or_else(|e| panic!("{what}: {e}"));
    let v = package
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "v")
        .unwrap_or_else(|| panic!("{what}: no variable v"));
    assert!((rep.layout)(&v.repr), "{what}: {:?}", v.repr);
}

/// A parsed payload `v` value for one of the four matrix representations
#[derive(Clone, Debug, PartialEq, Eq)]
enum VVal {
    Packed { a: i64, b: bool },
    Sparse(BTreeSet<(i64, String)>),
    Interned(BTreeMap<String, Vec<i64>>),
    Nullable(Option<i64>),
}

/// One process's record in `f[p]`
#[derive(Clone, Debug, PartialEq, Eq)]
struct ProcState {
    c: i64,
    d: [i64; 2],
}

/// A fully parsed state of module `X`
#[derive(Clone, Debug, PartialEq, Eq)]
struct XState {
    v: VVal,
    s: Vec<i64>,
    f_p1: ProcState,
    f_p2: ProcState,
}

/// The closing step of a lasso cycle
#[derive(Clone, Debug, PartialEq, Eq)]
enum LassoClosing {
    Stutter,
    Named(String),
}

/// One parsed step in a lasso
#[derive(Clone, Debug, PartialEq, Eq)]
struct ParsedStep {
    action: String,
    state: XState,
}

/// A parsed `lasso_trace`
#[derive(Clone, Debug, PartialEq, Eq)]
struct ParsedLasso {
    stem: Vec<ParsedStep>,
    cycle: Vec<ParsedStep>,
    closing: LassoClosing,
}

fn split_top_level<'a>(s: &'a str, sep: &str) -> Result<Vec<&'a str>, String> {
    let bytes = s.as_bytes();
    let sep_bytes = sep.as_bytes();
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && &bytes[i..i + 2] == b"<<" {
            depth += 1;
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && &bytes[i..i + 2] == b">>" {
            if depth == 0 {
                return Err(format!("unbalanced `>>` in `{s}`"));
            }
            depth -= 1;
            i += 2;
            continue;
        }
        match bytes[i] {
            b'[' | b'{' | b'(' => {
                depth += 1;
                i += 1;
                continue;
            }
            b']' | b'}' | b')' => {
                if depth == 0 {
                    return Err(format!("unbalanced closing delimiter in `{s}`"));
                }
                depth -= 1;
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth == 0 && bytes[i..].starts_with(sep_bytes) {
            out.push(s[start..i].trim());
            i += sep_bytes.len();
            start = i;
            continue;
        }
        i += 1;
    }
    if in_str {
        return Err(format!("unterminated string in `{s}`"));
    }
    if depth != 0 {
        return Err(format!("unbalanced delimiter in `{s}`"));
    }
    out.push(s[start..].trim());
    Ok(out)
}

fn parse_int(s: &str) -> Result<i64, String> {
    s.trim()
        .parse::<i64>()
        .map_err(|_| format!("invalid integer `{s}`"))
}

fn parse_bool(s: &str) -> Result<bool, String> {
    match s.trim() {
        "TRUE" => Ok(true),
        "FALSE" => Ok(false),
        other => Err(format!("invalid boolean `{other}`")),
    }
}

fn parse_quoted_str(s: &str) -> Result<String, String> {
    let t = s.trim();
    let inner = t
        .strip_prefix('"')
        .and_then(|r| r.strip_suffix('"'))
        .ok_or_else(|| format!("expected quoted string, got `{t}`"))?;
    Ok(inner.to_string())
}

fn parse_int_seq(s: &str) -> Result<Vec<i64>, String> {
    let t = s.trim();
    let inner = t
        .strip_prefix("<<")
        .and_then(|r| r.strip_suffix(">>"))
        .ok_or_else(|| format!("expected sequence `<<...>>`, got `{t}`"))?
        .trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    split_top_level(inner, ",")?
        .into_iter()
        .map(parse_int)
        .collect()
}

fn parse_record(s: &str) -> Result<BTreeMap<String, String>, String> {
    let t = s.trim();
    let inner = t
        .strip_prefix('[')
        .and_then(|r| r.strip_suffix(']'))
        .ok_or_else(|| format!("expected record `[...]`, got `{t}`"))?
        .trim();
    if inner.is_empty() {
        return Err(format!("empty record `{t}`"));
    }
    let mut map = BTreeMap::new();
    for entry in split_top_level(inner, ",")? {
        let parts = split_top_level(entry, "|->")?;
        if parts.len() != 2 {
            return Err(format!("malformed record entry `{entry}`"));
        }
        let k = parts[0].trim().to_string();
        let v = parts[1].trim().to_string();
        if map.insert(k.clone(), v).is_some() {
            return Err(format!("duplicate record field `{k}` in `{t}`"));
        }
    }
    Ok(map)
}

fn parse_proc_state(s: &str) -> Result<ProcState, String> {
    let rec = parse_record(s)?;
    if rec.len() != 2 || !rec.contains_key("c") || !rec.contains_key("d") {
        return Err(format!("expected record with fields c, d; got `{s}`"));
    }
    let c = parse_int(&rec["c"])?;
    let d_vec = parse_int_seq(&rec["d"])?;
    if d_vec.len() != 2 {
        return Err(format!(
            "expected 2-element sequence for d, got `{}`",
            rec["d"]
        ));
    }
    Ok(ProcState {
        c,
        d: [d_vec[0], d_vec[1]],
    })
}

fn parse_f(s: &str) -> Result<(ProcState, ProcState), String> {
    let t = s.trim();
    let mut map = BTreeMap::new();
    if let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        for entry in split_top_level(inner.trim(), "@@")? {
            let parts = split_top_level(entry, ":>")?;
            if parts.len() != 2 {
                return Err(format!("malformed function pair `{entry}`"));
            }
            let k = parts[0].trim().to_string();
            let v = parts[1].trim().to_string();
            if map.insert(k.clone(), v).is_some() {
                return Err(format!("duplicate function key `{k}` in `{t}`"));
            }
        }
    } else if t.starts_with('[') && t.ends_with(']') {
        map = parse_record(t)?;
    } else {
        return Err(format!(
            "expected function `(P1 :> ... @@ P2 :> ...)`, got `{t}`"
        ));
    }
    if map.len() != 2 || !map.contains_key("P1") || !map.contains_key("P2") {
        return Err(format!("expected domain {{P1, P2}}, got `{t}`"));
    }
    Ok((parse_proc_state(&map["P1"])?, parse_proc_state(&map["P2"])?))
}

fn parse_v(rep: &Rep, s: &str) -> Result<VVal, String> {
    let t = s.trim();
    match rep.name {
        "packed" => {
            let rec = parse_record(t)?;
            if rec.len() != 2 || !rec.contains_key("a") || !rec.contains_key("b") {
                return Err(format!("expected packed record [a, b], got `{t}`"));
            }
            Ok(VVal::Packed {
                a: parse_int(&rec["a"])?,
                b: parse_bool(&rec["b"])?,
            })
        }
        "sparse" => {
            let inner = t
                .strip_prefix('{')
                .and_then(|r| r.strip_suffix('}'))
                .ok_or_else(|| format!("expected sparse set `{{...}}`, got `{t}`"))?
                .trim();
            let mut out = BTreeSet::new();
            if !inner.is_empty() {
                for elem in split_top_level(inner, ",")? {
                    let rec = parse_record(elem)?;
                    if rec.len() != 2 || !rec.contains_key("from") || !rec.contains_key("tag") {
                        return Err(format!("expected sparse element [from, tag], got `{elem}`"));
                    }
                    out.insert((parse_int(&rec["from"])?, parse_quoted_str(&rec["tag"])?));
                }
            }
            Ok(VVal::Sparse(out))
        }
        "interned" => Ok(VVal::Interned(
            parse_record(t)?
                .into_iter()
                .map(|(k, seq)| Ok((k, parse_int_seq(&seq)?)))
                .collect::<Result<_, String>>()?,
        )),
        "nullable" => {
            if t == "NULL" {
                Ok(VVal::Nullable(None))
            } else {
                let rec = parse_record(t)?;
                if rec.len() != 1 || !rec.contains_key("a") {
                    return Err(format!("expected NULL or [a |-> ...], got `{t}`"));
                }
                Ok(VVal::Nullable(Some(parse_int(&rec["a"])?)))
            }
        }
        other => Err(format!("unknown representation `{other}`")),
    }
}

fn step_action_label(step: &Value, at: usize) -> Result<String, String> {
    let action = step.get("action").and_then(Value::as_str);
    let call = match step.get("call") {
        None | Some(Value::Null) => None,
        Some(Value::String(c)) => Some(c.as_str()),
        Some(other) => return Err(format!("state {at} has non-string `call`: {other}")),
    };
    match (call, action) {
        (Some(c), Some(a)) if c.split_once('(').map(|(op, _)| op) == Some(a) => Ok(c.to_string()),
        (Some(c), a) => Err(format!(
            "state {at} call `{c}` does not match action {:?}",
            a
        )),
        (None, Some(a)) => Ok(a.to_string()),
        (None, None) => Err(format!("state {at} has no action")),
    }
}

fn parse_x_state(rep: &Rep, step: &Value, at: usize) -> Result<XState, String> {
    let tla = step
        .get("tla")
        .and_then(Value::as_object)
        .ok_or_else(|| format!("state {at} has no `tla` object"))?;
    if tla.len() != 3 || !tla.contains_key("v") || !tla.contains_key("s") || !tla.contains_key("f")
    {
        return Err(format!(
            "state {at} must contain exactly variables v, s, f; got {:?}",
            tla.keys().collect::<Vec<_>>()
        ));
    }
    let str_var = |name: &str| -> Result<String, String> {
        tla.get(name)
            .and_then(Value::as_str)
            .map(squash)
            .ok_or_else(|| format!("state {at} variable `{name}` is missing or not a string"))
    };
    let v = parse_v(rep, &str_var("v")?)?;
    let s = parse_int_seq(&str_var("s")?)?;
    let (f_p1, f_p2) = parse_f(&str_var("f")?)?;
    Ok(XState { v, s, f_p1, f_p2 })
}

fn parse_lasso(rep: &Rep, l: &Value) -> Result<ParsedLasso, String> {
    let stem_raw = l
        .get("stem")
        .and_then(Value::as_array)
        .ok_or_else(|| "lasso has no `stem` array".to_string())?;
    let cycle_raw = l
        .get("cycle")
        .and_then(Value::as_array)
        .ok_or_else(|| "lasso has no `cycle` array".to_string())?;
    if cycle_raw.is_empty() {
        return Err("lasso `cycle` is empty".into());
    }
    let mut all = Vec::with_capacity(stem_raw.len() + cycle_raw.len());
    for (idx, step) in stem_raw.iter().chain(cycle_raw.iter()).enumerate() {
        let at = idx + 1;
        if let Some(n) = step.get("state").filter(|v| !v.is_null())
            && n.as_u64() != Some(at as u64)
        {
            return Err(format!("state {at} is numbered {n}"));
        }
        let action = step_action_label(step, at)?;
        if at == 1 && action != "Initial predicate" {
            return Err(format!(
                "state 1 must have action `Initial predicate`, got `{action}`"
            ));
        }
        if at > 1 && action == "Initial predicate" {
            return Err(format!("state {at} cannot have action `Initial predicate`"));
        }
        all.push(ParsedStep {
            action,
            state: parse_x_state(rep, step, at)?,
        });
    }
    let cycle = all.split_off(stem_raw.len());
    let stem = all;
    let back = l
        .get("back_to")
        .and_then(Value::as_object)
        .ok_or_else(|| "lasso has no `back_to` object".to_string())?;
    let target = back
        .get("state")
        .and_then(Value::as_u64)
        .ok_or_else(|| "lasso `back_to` has no integer `state`".to_string())?;
    let expected_target = (stem.len() + 1) as u64;
    if target != expected_target {
        return Err(format!(
            "`back_to.state` is {target}, expected {expected_target}"
        ));
    }
    let closing_label = step_action_label(&Value::Object(back.clone()), target as usize)?;
    let closing = match closing_label.as_str() {
        "Stuttering" => {
            if cycle.len() != 1 {
                return Err(format!(
                    "stuttering lasso cycle has {} states, expected 1",
                    cycle.len()
                ));
            }
            LassoClosing::Stutter
        }
        other if cycle.len() == 1 => {
            return Err(format!(
                "one-state cycle closes with `{other}`, not `Stuttering`"
            ));
        }
        "Initial predicate" => {
            return Err("`back_to` cannot close with `Initial predicate`".into());
        }
        other => LassoClosing::Named(other.to_string()),
    };
    Ok(ParsedLasso {
        stem,
        cycle,
        closing,
    })
}

fn init_state(rep: &Rep) -> XState {
    let v = match rep.name {
        "packed" => VVal::Packed { a: 0, b: false },
        "sparse" => VVal::Sparse(BTreeSet::new()),
        "interned" => VVal::Interned(BTreeMap::from([("a".to_string(), Vec::new())])),
        "nullable" => VVal::Nullable(None),
        other => panic!("unknown representation `{other}`"),
    };
    let zero = ProcState { c: 0, d: [0, 0] };
    XState {
        v,
        s: Vec::new(),
        f_p1: zero.clone(),
        f_p2: zero,
    }
}

fn v_step(v: &VVal, s: &[i64], x: i64) -> VVal {
    match v {
        VVal::Packed { a, b } => VVal::Packed {
            a: (a + x).rem_euclid(4),
            b: !b,
        },
        VVal::Sparse(set) => {
            if set.len() < 2 {
                let mut next = set.clone();
                next.insert((3000 * x + s.len() as i64 + 1, "t".to_string()));
                VVal::Sparse(next)
            } else {
                VVal::Sparse(BTreeSet::new())
            }
        }
        VVal::Interned(fields) => {
            if fields.len() < 2 {
                let key = if x == 1 { "b" } else { "c" };
                let mut next = fields.clone();
                next.insert(key.to_string(), s.to_vec());
                VVal::Interned(next)
            } else {
                VVal::Interned(BTreeMap::from([("a".to_string(), s.to_vec())]))
            }
        }
        VVal::Nullable(opt) => VVal::Nullable(match opt {
            None => Some(x),
            Some(a) if *a >= 66 => None,
            Some(a) => Some(a + 1 + x),
        }),
    }
}

fn is_push(cur: &XState, next: &XState, x: i64) -> bool {
    if !(0..=2).contains(&x) || cur.s.len() >= 2 {
        return false;
    }
    let mut expected_s = cur.s.clone();
    expected_s.push(x);
    next.s == expected_s
        && next.v == v_step(&cur.v, &cur.s, x)
        && next.f_p1 == cur.f_p1
        && next.f_p2 == cur.f_p2
}

fn is_map(cur: &XState, next: &XState) -> bool {
    if cur.s.is_empty() {
        return false;
    }
    let expected_s: Vec<i64> = cur
        .s
        .iter()
        .enumerate()
        .map(|(i, &val)| (val + i as i64 + 1).rem_euclid(3))
        .collect();
    next.s == expected_s && next.v == cur.v && next.f_p1 == cur.f_p1 && next.f_p2 == cur.f_p2
}

fn is_filter(cur: &XState, next: &XState) -> bool {
    let filtered: Vec<i64> = cur.s.iter().copied().filter(|&e| e != 0).collect();
    filtered != cur.s
        && next.s == filtered
        && next.v == cur.v
        && next.f_p1 == cur.f_p1
        && next.f_p2 == cur.f_p2
}

fn is_bump_p1(cur: &XState, next: &XState) -> bool {
    cur.f_p1.c < 2
        && next.f_p1
            == ProcState {
                c: cur.f_p1.c + 1,
                d: [cur.s.len() as i64, cur.f_p1.d[1]],
            }
        && next.f_p2 == cur.f_p2
        && next.v == cur.v
        && next.s == cur.s
}

fn is_bump_p2(cur: &XState, next: &XState) -> bool {
    cur.f_p2.c < 2
        && next.f_p2
            == ProcState {
                c: cur.f_p2.c + 1,
                d: [cur.s.len() as i64, cur.f_p2.d[1]],
            }
        && next.f_p1 == cur.f_p1
        && next.v == cur.v
        && next.s == cur.s
}

fn is_next_or_stutter(cur: &XState, next: &XState) -> bool {
    cur == next
        || (0..=2).any(|x| is_push(cur, next, x))
        || is_map(cur, next)
        || is_filter(cur, next)
        || is_bump_p1(cur, next)
        || is_bump_p2(cur, next)
}

fn step_matches_action(cur: &XState, next: &XState, action: &str) -> bool {
    match action {
        "Stuttering" => cur == next,
        "Push(0)" => is_push(cur, next, 0),
        "Push(1)" => is_push(cur, next, 1),
        "Push(2)" => is_push(cur, next, 2),
        "Push" => (0..=2).any(|x| is_push(cur, next, x)),
        "Map" => is_map(cur, next),
        "Filter" => is_filter(cur, next),
        "Bump(P1)" => is_bump_p1(cur, next),
        "Bump(P2)" => is_bump_p2(cur, next),
        "Bump" => is_bump_p1(cur, next) || is_bump_p2(cur, next),
        "Next" => is_next_or_stutter(cur, next),
        _ => false,
    }
}

/// Validates that `l` is a complete, fair behavior of `Spec` (`Init /\ [][Next]_vars /\
/// WF_vars(Bump(P1))`) that violates `LiveBad == <>[](s = <<>>)`
fn validate_live_bad_lasso(rep: &Rep, l: &Value) -> Result<(), String> {
    let parsed = parse_lasso(rep, l)?;
    let all: Vec<&ParsedStep> = parsed.stem.iter().chain(&parsed.cycle).collect();
    let first = all
        .first()
        .ok_or_else(|| "lasso has no states".to_string())?;
    let expected_init = init_state(rep);
    if first.state != expected_init {
        return Err(format!(
            "state 1 does not satisfy Init: got {:?}, expected {:?}",
            first.state, expected_init
        ));
    }
    for (idx, pair) in all.windows(2).enumerate() {
        let (cur, next) = (pair[0], pair[1]);
        if !step_matches_action(&cur.state, &next.state, &next.action) {
            return Err(format!(
                "invalid step {} -> {} by `{}`: {:?} -> {:?}",
                idx + 1,
                idx + 2,
                next.action,
                cur.state,
                next.state
            ));
        }
    }
    let cycle_last = &parsed.cycle.last().expect("non-empty cycle").state;
    let cycle_first = &parsed.cycle[0].state;
    let closing_action = match &parsed.closing {
        LassoClosing::Stutter => "Stuttering",
        LassoClosing::Named(name) => name.as_str(),
    };
    if !step_matches_action(cycle_last, cycle_first, closing_action) {
        return Err(format!(
            "invalid cycle closing step by `{closing_action}`: {:?} -> {:?}",
            cycle_last, cycle_first
        ));
    }
    // WF_vars(Bump(P1)): if ENABLED <<Bump(P1)>>_vars holds at every cycle state, some
    // cycle transition (including the closing step) must be a non-stuttering Bump(P1)
    let all_bump_p1_enabled = parsed.cycle.iter().all(|st| st.state.f_p1.c < 2);
    let mut any_bump_p1_taken = false;
    for pair in parsed.cycle.windows(2) {
        if is_bump_p1(&pair[0].state, &pair[1].state) && pair[0].state != pair[1].state {
            any_bump_p1_taken = true;
        }
    }
    if is_bump_p1(cycle_last, cycle_first) && cycle_last != cycle_first {
        any_bump_p1_taken = true;
    }
    if all_bump_p1_enabled && !any_bump_p1_taken {
        return Err(
            "cycle violates WF_vars(Bump(P1)): Bump(P1) is continuously enabled and never taken"
                .into(),
        );
    }
    // LiveBad == <>[](s = <<>>) is violated iff s # <<>> in at least one cycle state
    if !parsed.cycle.iter().any(|st| !st.state.s.is_empty()) {
        return Err("cycle satisfies LiveBad: s is <<>> in every cycle state".into());
    }
    Ok(())
}

/// Normalizes a `lasso_trace` for cross-backend and cross-storage equality comparison
fn normalize_lasso(l: &Value) -> Value {
    let back = &l["back_to"];
    let back_action = back["call"]
        .as_str()
        .or_else(|| back["action"].as_str())
        .expect("back_to action");
    json!({
        "stem": trace_of(&l["stem"]),
        "cycle": trace_of(&l["cycle"]),
        "back_to": {
            "state": back["state"],
            "action": back_action,
        }
    })
}

/// A lasso for `<>[](s = <<>>)` is a fair behavior of `Spec` that loops through `s # <<>>`
fn assert_lasso_breaks_live_bad(rep: &Rep, l: &Value, what: &str) {
    validate_live_bad_lasso(rep, l)
        .unwrap_or_else(|e| panic!("{what}: invalid LiveBad lasso ({e}): {l}"));
}

#[test]
fn lasso_validator_rejects_malformed_and_unfair_lassos() {
    // malformed object with missing state values and missing back_to
    let malformed = json!({
        "stem": [{"action": "Initial predicate"}],
        "cycle": [{}]
    });
    assert!(
        validate_live_bad_lasso(&PACKED, &malformed).is_err(),
        "malformed lasso must be rejected"
    );

    // syntactically complete, valid-transitions lasso that violates WF_vars(Bump(P1)):
    // Init -> Push(1) -> stutter forever with f[P1].c = 0 < 2
    let unfair = json!({
        "stem": [
            {
                "state": 1,
                "action": "Initial predicate",
                "tla": {
                    "v": "[a |-> 0, b |-> FALSE]",
                    "s": "<<>>",
                    "f": "(P1 :> [c |-> 0, d |-> <<0, 0>>] @@ P2 :> [c |-> 0, d |-> <<0, 0>>])"
                }
            }
        ],
        "cycle": [
            {
                "state": 2,
                "action": "Push",
                "call": "Push(1)",
                "tla": {
                    "v": "[a |-> 1, b |-> TRUE]",
                    "s": "<<1>>",
                    "f": "(P1 :> [c |-> 0, d |-> <<0, 0>>] @@ P2 :> [c |-> 0, d |-> <<0, 0>>])"
                }
            }
        ],
        "back_to": {
            "state": 2,
            "action": "Stuttering"
        }
    });
    let err = validate_live_bad_lasso(&PACKED, &unfair)
        .expect_err("unfair lasso leaving Bump(P1) enabled must be rejected");
    assert!(err.contains("WF_vars(Bump(P1))"), "{err}");

    // valid fair lasso (Init -> Push(1) -> Bump(P1) -> Bump(P1) -> stutter) must be accepted
    let valid = json!({
        "stem": [
            {
                "state": 1,
                "action": "Initial predicate",
                "tla": {
                    "v": "[a |-> 0, b |-> FALSE]",
                    "s": "<<>>",
                    "f": "(P1 :> [c |-> 0, d |-> <<0, 0>>] @@ P2 :> [c |-> 0, d |-> <<0, 0>>])"
                }
            },
            {
                "state": 2,
                "action": "Push",
                "call": "Push(1)",
                "tla": {
                    "v": "[a |-> 1, b |-> TRUE]",
                    "s": "<<1>>",
                    "f": "(P1 :> [c |-> 0, d |-> <<0, 0>>] @@ P2 :> [c |-> 0, d |-> <<0, 0>>])"
                }
            },
            {
                "state": 3,
                "action": "Bump",
                "call": "Bump(P1)",
                "tla": {
                    "v": "[a |-> 1, b |-> TRUE]",
                    "s": "<<1>>",
                    "f": "(P1 :> [c |-> 1, d |-> <<1, 0>>] @@ P2 :> [c |-> 0, d |-> <<0, 0>>])"
                }
            }
        ],
        "cycle": [
            {
                "state": 4,
                "action": "Bump",
                "call": "Bump(P1)",
                "tla": {
                    "v": "[a |-> 1, b |-> TRUE]",
                    "s": "<<1>>",
                    "f": "(P1 :> [c |-> 2, d |-> <<1, 0>>] @@ P2 :> [c |-> 0, d |-> <<0, 0>>])"
                }
            }
        ],
        "back_to": {
            "state": 4,
            "action": "Stuttering"
        }
    });
    validate_live_bad_lasso(&PACKED, &valid).expect("valid fair lasso should pass");

    // broken cycle-closing transition (2-state cycle claiming Map when s does not match)
    let bad_close = json!({
        "stem": valid["stem"],
        "cycle": [
            valid["cycle"][0],
            {
                "state": 5,
                "action": "Map",
                "tla": {
                    "v": "[a |-> 1, b |-> TRUE]",
                    "s": "<<2>>",
                    "f": "(P1 :> [c |-> 2, d |-> <<1, 0>>] @@ P2 :> [c |-> 0, d |-> <<0, 0>>])"
                }
            }
        ],
        "back_to": {
            "state": 4,
            "action": "Map"
        }
    });
    assert!(
        validate_live_bad_lasso(&PACKED, &bad_close).is_err(),
        "invalid cycle closing transition must be rejected"
    );
}

macro_rules! cell_tests {
    ($($name:ident: $rep:expr, $backend:expr;)*) => {$(
        #[test]
        fn $name() {
            for backend in active_backends(&[$backend]) {
                matrix($rep, backend);
            }
        }
    )*};
}

cell_tests! {
    packed_on_jit: &PACKED, "jit";
    packed_on_rustc: &PACKED, "rustc";
    sparse_on_jit: &SPARSE, "jit";
    sparse_on_rustc: &SPARSE, "rustc";
    interned_on_jit: &INTERNED, "jit";
    interned_on_rustc: &INTERNED, "rustc";
    nullable_on_jit: &NULLABLE, "jit";
    nullable_on_rustc: &NULLABLE, "rustc";
    packed_on_auto_cold: &PACKED, AUTO_COLD;
    sparse_on_auto_cold: &SPARSE, AUTO_COLD;
    interned_on_auto_cold: &INTERNED, AUTO_COLD;
    nullable_on_auto_cold: &NULLABLE, AUTO_COLD;
}

/// Every representation and backend has a test above
#[test]
fn every_rep_and_backend_has_a_cell_test() {
    assert_eq!(REPS.len() * BACKENDS.len(), 12);
}

/// Every representation has a shared normalized lasso in `cross_product/lassos.json`; with
/// `CROSS_PRODUCT_BLESS_LASSOS=1`, regenerates the file from validated JIT `LiveBad` runs
#[test]
fn recorded_lassos_cover_every_rep() {
    if std::env::var_os("CROSS_PRODUCT_BLESS_LASSOS").is_some() {
        let scratch = fresh("bless-lassos");
        let mut out: BTreeMap<String, Value> = BTreeMap::new();
        for rep in REPS {
            let dir = write_rep(rep, &scratch);
            let (code, v) = check(&dir, Model::LiveBad, "jit", &[], &[]);
            assert_eq!(code, Some(13), "{}: {v}", rep.name);
            let l = &v["lasso_trace"];
            assert_lasso_breaks_live_bad(rep, l, rep.name);
            out.insert(rep.name.to_string(), normalize_lasso(l));
        }
        let text = serde_json::to_string_pretty(&out).expect("serialize") + "\n";
        std::fs::write(lassos_path(), text).expect("write cross_product/lassos.json");
        return;
    }
    let lassos = recorded_lassos();
    for rep in REPS {
        assert!(
            lassos.contains_key(rep.name),
            "cross_product/lassos.json is missing {}",
            rep.name
        );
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

/// Runs TLC on a model with one worker, with `flags`
fn tlc(jar: &Path, dir: &Path, model: Model, flags: &[&str]) -> Output {
    let meta = dir.join(format!("meta-{}-{}", model.name(), flags.len()));
    // a large trace can fill a pipe before the timeout check observes process exit
    let log = tempfile::NamedTempFile::new().unwrap();
    let mut child = Command::new("java")
        .args(["-XX:+UseSerialGC", "-Xmx1g", "-cp"])
        .arg(jar)
        .args(["tlc2.TLC", "-lncheck", "final"])
        .args(["-workers", "1", "-cleanup", "-noGenerateSpecTE", "-metadir"])
        .arg(&meta)
        .args(flags)
        .args(["-config", &format!("{}.cfg", model.name()), "X"])
        .current_dir(dir)
        .stdout(log.reopen().unwrap())
        .spawn()
        .expect("run TLC");
    harness::wait_for_exit(&mut child, std::time::Duration::from_secs(60));
    let mut out = child.wait_with_output().unwrap();
    out.stdout = std::fs::read(log.path()).unwrap();
    assert!(
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .any(|line| line.starts_with("TLC2 Version ") && line.ends_with("(rev: faafd17)")),
        "expected TLC faafd17: {out:?}"
    );
    out
}

/// Parses TLC's output into the recorded answer's form
fn parse_tlc(out: &Output, dir: &Path, model: Model, flags: &[&str]) -> Value {
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let exit = out.status.code().expect("TLC's exit code");
    assert!(
        matches!(exit, 0 | 12 | 13),
        "TLC on {} {flags:?} exited {exit}: {text}",
        model.name()
    );
    let mut answer = json!({ "exit": exit });
    let last_stats = text
        .lines()
        .rev()
        .filter_map(|l| {
            let (g, rest) = l.split_once(" states generated, ")?;
            let (d, _) = rest.split_once(" distinct states found")?;
            Some((g.parse::<u64>().ok()?, d.parse::<u64>().ok()?))
        })
        .next();
    let depth = text.lines().find_map(|l| {
        l.strip_prefix("The depth of the complete state graph search is ")
            .and_then(|d| d.trim_end_matches('.').parse::<u64>().ok())
    });
    // a safety violation's counts are where TLC happened to stop, which warpspec does not report
    let finished = exit == 0 || exit == 13 || flags.contains(&"-continue");
    if let (true, Some((g, d))) = (finished, last_stats) {
        answer["stats"] = json!({ "distinct": d, "generated": g, "depth": depth });
    }
    let names: Vec<String> = text
        .lines()
        .filter_map(|l| {
            l.strip_prefix("Error: Invariant ")
                .and_then(|r| r.split_once(" is violated"))
                .or_else(|| {
                    l.strip_prefix("Error: Temporal property ")
                        .and_then(|r| r.split_once(" was violated"))
                })
                .map(|(n, _)| n.to_string())
        })
        .collect();
    if let Some(first) = names.first() {
        answer["violation"] = json!(first);
    }
    let traces = tlc_traces(&text);
    if flags.contains(&"-continue") {
        let mut found: BTreeMap<String, u64> = BTreeMap::new();
        for (name, t) in names.iter().zip(&traces) {
            let e = found.entry(name.clone()).or_insert(t.len() as u64);
            *e = (*e).min(t.len() as u64);
        }
        answer["violations"] = json!(found);
    } else if exit == 12 {
        answer["trace"] = json!(traces.first().expect("a trace"));
    }
    if flags.contains(&"-coverage") {
        let cov: Vec<Value> = text
            .lines()
            .filter_map(|l| {
                let rest = l.strip_prefix('<')?;
                let (name, rest) = rest.split_once(" line ")?;
                let (_, counts) = rest.split_once(">: ")?;
                let (d, g) = counts.split_once(':')?;
                Some(json!([
                    name,
                    d.parse::<u64>().ok()?,
                    g.parse::<u64>().ok()?
                ]))
            })
            .collect();
        answer["coverage"] = json!(cov);
        let dot = std::fs::read_to_string(dir.join(format!("{}.dot", model.name())))
            .expect("TLC's DOT dump");
        answer["dot"] = dot_summary(&dot);
    }
    answer
}

/// Each counterexample TLC prints, as its states' actions and values
fn tlc_traces(text: &str) -> Vec<Vec<Value>> {
    let mut traces: Vec<Vec<Value>> = Vec::new();
    let mut cur: Option<(String, BTreeMap<String, String>, Option<String>)> = None;
    let flush = |cur: &mut Option<(String, BTreeMap<String, String>, Option<String>)>,
                 traces: &mut Vec<Vec<Value>>| {
        if let Some((action, vars, _)) = cur.take() {
            let vars: BTreeMap<String, Value> = vars
                .into_iter()
                .map(|(k, v)| (k, json!(squash(&v))))
                .collect();
            traces
                .last_mut()
                .expect("a trace")
                .push(json!({ "action": action, "vars": vars }));
        }
    };
    for line in text.lines() {
        if line.starts_with("Error: The behavior up to this point is:")
            || line.starts_with("Error: The following behavior constitutes a counter-example:")
        {
            flush(&mut cur, &mut traces);
            traces.push(Vec::new());
            continue;
        }
        if let Some(rest) = line.strip_prefix("State ")
            && let Some((n, header)) = rest.split_once(": <")
            && n.parse::<u64>().is_ok()
        {
            flush(&mut cur, &mut traces);
            let action = header
                .split_once(" line ")
                .map_or(header.trim_end_matches('>'), |(a, _)| a)
                .to_string();
            cur = Some((action, BTreeMap::new(), None));
            continue;
        }
        let Some((_, vars, last)) = cur.as_mut() else {
            continue;
        };
        if line.trim().is_empty() {
            flush(&mut cur, &mut traces);
        } else if let Some(rest) = line.strip_prefix("/\\ ")
            && let Some((name, value)) = rest.split_once(" = ")
        {
            vars.insert(name.to_string(), value.to_string());
            *last = Some(name.to_string());
        } else if let Some(name) = last.clone() {
            // a value TLC wrapped onto the next line
            let v = vars.get_mut(&name).expect("the wrapped variable");
            v.push(' ');
            v.push_str(line.trim());
        }
    }
    flush(&mut cur, &mut traces);
    traces
}

#[test]
fn four_workers_keep_the_recorded_first_failure() {
    for rep in REPS {
        let scratch = tempfile::tempdir().unwrap();
        let dir = write_rep(rep, scratch.path());
        for backend in active_backends(&["jit", "rustc", "interp"]) {
            let (code, v) = check_with_threads(&dir, Model::Viol, backend, "4", &[], &[]);
            assert_execution(&v, backend, 4, "exhaustive");
            let what = format!("{} on four {backend} workers", rep.name);
            agrees(
                &what,
                code,
                &v,
                &recorded()[&key(rep, Model::Viol, Extra::None)],
                Extra::None,
            );
        }
    }
}

fn assert_execution(v: &Value, backend: &str, threads: u32, mode: &str) {
    assert_eq!(v["backend"], "cpu", "{v}");
    assert_eq!(v["cpu_backend"], backend, "{v}");
    assert_eq!(v["threads"], threads, "{v}");
    assert_eq!(v["mode"], mode, "{v}");
}

fn mode_model(body: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let module = format!("---- MODULE X ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{body}\n====\n");
    std::fs::write(dir.path().join("X.tla"), module).unwrap();
    std::fs::write(
        dir.path().join("Pass.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    dir
}

#[test]
fn interpreter_workers_check_the_level_in_each_init_window() {
    // an unbounded search and two full windows force fresh claims after the first member
    let dir = mode_model(
        r#"L == TLCGet("level")
Init == x \in 1..2048 /\ ENABLED (x' = x /\ L' = 1)
Next == UNCHANGED x
Inv == x > 0"#,
    );
    let expected = json!({"exit":0,"stats":{"generated":4096,"distinct":2048,"depth":1}});
    if let Some(jar) = tlc_jar() {
        let out = tlc(&jar, dir.path(), Model::Pass, &[]);
        assert_eq!(parse_tlc(&out, dir.path(), Model::Pass, &[]), expected);
    }
    for n in [1, 4] {
        let (code, v) =
            check_with_threads(dir.path(), Model::Pass, "interp", &n.to_string(), &[], &[]);
        assert_execution(&v, "interp", n, "exhaustive");
        assert_eq!(v["result"], "ok", "{v}");
        agrees("parallel Init", code, &v, &expected, Extra::None);
    }
}

#[test]
fn dfid_and_seeded_simulation_reach_the_recorded_violation() {
    // a single initial state and successor make the path independent of the random stream
    let dir = mode_model("Init == x = 0\nNext == x' = x + 1\nInv == x < 2");
    let trace = [0, 1, 2];
    for (mode, flags, args) in [
        ("dfid", &["-dfid", "5"][..], &["--dfid", "5"][..]),
        (
            "simulate",
            &["-simulate", "num=1", "-seed", "7", "-depth", "6"],
            &[
                "--simulate",
                "--num-traces",
                "1",
                "--seed",
                "7",
                "--depth",
                "6",
            ],
        ),
    ] {
        if let Some(jar) = tlc_jar() {
            let out = tlc(&jar, dir.path(), Model::Pass, flags);
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(12), "{text}");
            assert!(
                text.lines()
                    .any(|l| l == "Error: Invariant Inv is violated."),
                "{text}"
            );
            let states: Vec<i64> = text
                .lines()
                .filter_map(|l| l.strip_prefix("x = "))
                .map(|value| value.parse().unwrap())
                .collect();
            assert_eq!(states, trace, "{text}");
            let counts = if mode == "dfid" {
                "4 states generated, 3 distinct states found."
            } else {
                "The number of states generated: 3"
            };
            assert!(text.lines().any(|l| l == counts), "{text}");
        }
        let args: Vec<_> = args.iter().map(|s| s.to_string()).collect();
        for backend in active_backends(&["jit", "rustc", "interp"]) {
            let (code, v) = check(dir.path(), Model::Pass, backend, &args, &[]);
            assert_execution(&v, backend, 1, mode);
            assert_eq!(code, Some(12), "{v}");
            assert_eq!(v["result"], "violation", "{v}");
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            let states: Vec<_> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["vars"]["x"].as_i64().unwrap())
                .collect();
            assert_eq!(states, trace, "{v}");
            if mode == "dfid" {
                assert_eq!(v["stats"]["dfid"]["max_depth"], 5, "{v}");
                assert_eq!(v["stats"]["generated"], 4, "{v}");
                assert_eq!(v["stats"]["distinct"], 3, "{v}");
            } else {
                let sim = &v["simulation"];
                assert_eq!(sim["seed"], 7, "{v}");
                assert_eq!(sim["depth"], 6, "{v}");
                assert_eq!(sim["traces"], 1, "{v}");
                assert_eq!(sim["failing_trace"], 0, "{v}");
                assert_eq!(sim["states_generated"], 3, "{v}");
            }
        }
    }
}

/// The TLC runs behind the recorded answers: each model plain, `Pass` with coverage and a DOT
/// dump, and the violating models with `-continue`
fn tlc_runs() -> Vec<(Model, Vec<&'static str>, Extra)> {
    let mut runs = Vec::new();
    for m in Model::ALL {
        let flags: Vec<&str> = if m == Model::Pass {
            vec!["-coverage", "1", "-dump", "dot,actionlabels", "Pass"]
        } else {
            vec![]
        };
        runs.push((m, flags, Extra::None));
    }
    for m in [Model::Viol, Model::SymViol] {
        runs.push((m, vec!["-continue"], Extra::Continue));
    }
    runs
}

#[test]
fn tlc_gives_the_recorded_answers() {
    let Some(jar) = tlc_jar() else {
        eprintln!("skipped: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java");
        return;
    };
    let scratch = tempfile::tempdir().expect("a temporary directory");
    let mut got: BTreeMap<String, Value> = BTreeMap::new();
    std::thread::scope(|s| {
        let handles: Vec<_> = REPS
            .iter()
            .map(|rep| {
                let (jar, scratch) = (&jar, scratch.path());
                s.spawn(move || {
                    let dir = write_rep(rep, scratch);
                    tlc_runs()
                        .into_iter()
                        .map(|(m, flags, extra)| {
                            let out = tlc(jar, &dir, m, &flags);
                            (key(rep, m, extra), parse_tlc(&out, &dir, m, &flags))
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        for h in handles {
            got.extend(h.join().expect("TLC finished"));
        }
    });
    if std::env::var_os("CROSS_PRODUCT_BLESS").is_some() {
        let text = serde_json::to_string_pretty(&got).expect("serialize") + "\n";
        std::fs::write(answers_path(), text).expect("write cross_product/tlc.json");
        return;
    }
    assert_eq!(
        &got,
        recorded(),
        "TLC's answers differ from cross_product/tlc.json"
    );
}

/// TLC orders strings, model values and record fields by when it interned them (the cfg's
/// model values first, then the spec's names as they appear), not by their text. TLC keeps
/// the first member of a SYMMETRY orbit it generates, so an asymmetric invariant's verdict
/// depends on it; of two invariants broken at one depth TLC names the one its order reaches
/// first; and a trace prints sets and records in that order. Each case holds TLC
/// 2026.11.28's answer
mod tlc_value_order {
    use std::path::Path;

    use serde_json::Value;

    use crate::harness::{json, run};
    use crate::{BACKENDS, active_backends};

    /// Two model values whose cfg order, `zb` then `ya`, is not their text order
    const SPEC: &str = "---- MODULE SymOrd ----\nEXTENDS TLC\nCONSTANTS zb, ya, None\nProcs == {zb, ya}\nVARIABLE x\nInit == x = None\nNext == x = None /\\ \\E p \\in Procs : x' = p\nPerms == Permutations(Procs)\nNotYa == x # ya\nNotZb == x # zb\n====\n";

    fn check(dir: &Path, name: &str, tla: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
        let (t, c) = (
            dir.join(format!("{name}.tla")),
            dir.join(format!("{name}.cfg")),
        );
        std::fs::write(&t, tla).expect("write the spec");
        std::fs::write(&c, cfg).expect("write the cfg");
        let out = run(&[
            "check",
            t.to_str().expect("utf-8"),
            c.to_str().expect("utf-8"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        (out.status.code(), json(&out))
    }

    fn xs(v: &Value) -> Vec<String> {
        v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {v}"))
            .iter()
            .map(|s| s["tla"]["x"].as_str().expect("x").to_string())
            .collect()
    }

    fn cfg(invariants: &str, symmetry: bool) -> String {
        format!(
            "CONSTANTS zb = zb ya = ya None = None\nINIT Init\nNEXT Next\nINVARIANT {invariants}\n{}CHECK_DEADLOCK FALSE\n",
            if symmetry { "SYMMETRY Perms\n" } else { "" }
        )
    }

    /// TLC generates `x = zb` first and drops `x = ya` as its copy: NotYa holds (2 distinct
    /// of 3 generated states, depth 2) and NotZb fails on `<<None, zb>>`
    #[test]
    fn symmetry_keeps_the_orbit_member_tlc_generates_first() {
        let dir = tempfile::tempdir().expect("a temp dir");
        for b in active_backends(BACKENDS) {
            let (code, v) = check(dir.path(), "SymOrd", SPEC, &cfg("NotYa", true), b);
            assert_eq!(code, Some(0), "{b}: {v}");
            assert_eq!(
                crate::stats(&v),
                serde_json::json!({"distinct": 2, "generated": 3, "depth": 2}),
                "{b}: {v}"
            );
            let (code, v) = check(dir.path(), "SymOrd", SPEC, &cfg("NotZb", true), b);
            assert_eq!(code, Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "NotZb", "{b}: {v}");
            assert_eq!(xs(&v), ["None", "zb"], "{b}: {v}");
        }
    }

    /// Without SYMMETRY both invariants break at depth 2; TLC meets `x = zb` first and names
    /// NotZb, for model values and for strings alike
    #[test]
    fn invariants_broken_at_one_depth_are_named_in_tlc_order() {
        let dir = tempfile::tempdir().expect("a temp dir");
        let strings = SPEC
            .replace("MODULE SymOrd", "MODULE StrOrd")
            .replace("CONSTANTS zb, ya, None", "CONSTANT None")
            .replace("{zb, ya}", "{\"zb\", \"ya\"}")
            .replace("x # ya", "x # \"ya\"")
            .replace("x # zb", "x # \"zb\"");
        for b in active_backends(BACKENDS) {
            let (code, v) = check(dir.path(), "SymOrd", SPEC, &cfg("NotYa NotZb", false), b);
            assert_eq!(code, Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "NotZb", "{b}: {v}");
            let (code, v) = check(
                dir.path(),
                "StrOrd",
                &strings,
                "CONSTANT None = None\nINIT Init\nNEXT Next\nINVARIANT NotYa NotZb\nCHECK_DEADLOCK FALSE\n",
                b,
            );
            assert_eq!(code, Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "NotZb", "{b}: {v}");
            assert_eq!(xs(&v), ["None", "\"zb\""], "{b}: {v}");
        }
    }

    /// TLC prints `{"zz1", "aa1"}`, `[zed |-> 0, abc |-> 1]`, a set of records and a function
    /// on strings in the order it interned their strings and field names, the spec's as
    /// they appear; `"m"` and `"q"` it interned earlier, as names in the standard modules it
    /// loads with every spec, so `{"q", "zz", "m"}` prints as `{"m", "q", "zz"}`
    #[test]
    fn trace_values_print_in_tlc_order() {
        let dir = tempfile::tempdir().expect("a temp dir");
        let tla = "---- MODULE Print ----\nVARIABLES x, r, y, f, m\nInit == x = {\"zz1\", \"aa1\"} /\\ r = [zed |-> 0, abc |-> 1] /\\ y = {[zed |-> \"zz1\"], [zed |-> \"aa1\"]} /\\ f = [s \\in {\"zz1\", \"aa1\"} |-> s] /\\ m = {\"q\", \"zz\", \"m\"}\nNext == UNCHANGED <<x, r, y, f, m>>\nInv == x = {}\n====\n";
        for b in active_backends(BACKENDS) {
            let (code, v) = check(
                dir.path(),
                "Print",
                tla,
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                b,
            );
            assert_eq!(code, Some(12), "{b}: {v}");
            let tla = &v["trace"][0]["tla"];
            assert_eq!(tla["x"], "{\"zz1\", \"aa1\"}", "{b}: {v}");
            assert_eq!(tla["r"], "[zed |-> 0, abc |-> 1]", "{b}: {v}");
            assert_eq!(
                tla["y"], "{[zed |-> \"zz1\"], [zed |-> \"aa1\"]}",
                "{b}: {v}"
            );
            assert_eq!(tla["f"], "[zz1 |-> \"zz1\", aa1 |-> \"aa1\"]", "{b}: {v}");
            assert_eq!(tla["m"], "{\"m\", \"q\", \"zz\"}", "{b}: {v}");
        }
    }
}
