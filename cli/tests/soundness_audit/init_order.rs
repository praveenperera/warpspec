//! Init's states in the order TLC's `DoInitFunctor` meets them. TLC counts every state Init
//! generates, pruned and repeated ones included, so a stop among the initial states counts
//! those before it too. After an error in an initial state's liveness atom TLC computes Init
//! again with every check forced: a pruned or already found state's invariants and initial
//! predicates can end that replay, with an error there being the run's (exit 75) and a false
//! check ending it on the atom's error (exit 255). A successor whose invariant raises an error
//! makes TLC expand its parent again, finding the level's other new states. A pruned successor
//! that fails before a kept one ends the trace

use serde_json::{Value, json};

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// A spec and TLC's answer with one worker: exit code, (generated, distinct, queue, depth) and
/// the trace's x, which a stop on a liveness atom's error leaves empty
struct Case {
    name: &'static str,
    body: &'static str,
    cfg: &'static str,
    /// Whether the cfg has a PROPERTY the liveness pass checks, which runs in memory or spilled
    /// rather than in the compact set
    live: bool,
    exit: i32,
    totals: (u64, u64, u64, u64),
    trace: &'static [i64],
}

const CASES: [Case; 10] = [
    // Bad raises on x = 0; the replay forces Start on x = 0, which raises too
    Case {
        name: "InitReplaySame",
        body: r"Init == x \in 0..2
Next == UNCHANGED x
Bad == x # 0 \/ 1 \div x = 1
Live == <> Bad
Start == x # 0 \/ 2 \div x = x",
        cfg: "PROPERTIES Live Start\n",
        live: true,
        exit: 75,
        totals: (1, 1, 1, 1),
        trace: &[],
    },
    // Bad raises on x = 0; the replay checks the pruned x = 1, whose invariant raises
    Case {
        name: "InitReplayPruned",
        body: r"Init == x \in 0..4
Next == UNCHANGED x
Keep == x # 1
Bad == x # 0 \/ 1 \div x = 1
Live == <> Bad
Inv == x # 1 \/ x \div (x - 1) = 1",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\nPROPERTY Live\n",
        live: true,
        exit: 75,
        totals: (2, 1, 1, 1),
        trace: &[],
    },
    // Bad raises on x = 0, then again on x = 1 in the replay
    Case {
        name: "InitReplayRepeat",
        body: r"Init == x \in 0..1
Next == UNCHANGED x
Bad == 1 \div (x - x) = x
Live == <> Bad",
        cfg: "PROPERTY Live\n",
        live: true,
        exit: 75,
        totals: (2, 2, 2, 1),
        trace: &[],
    },
    // Bad raises on x = 0; the replay finds x = 1 false for Inv, which ends it on Bad's error
    Case {
        name: "InitReplayFalse",
        body: r"Init == x \in 0..2
Next == UNCHANGED x
Bad == x # 0 \/ 1 \div x = 1
Live == <> Bad
Inv == x # 1",
        cfg: "INVARIANT Inv\nPROPERTY Live\n",
        live: true,
        exit: 255,
        totals: (2, 2, 2, 1),
        trace: &[],
    },
    // the pruned x = 0 counts as generated before x = 2 raises
    Case {
        name: "InitCountPruned",
        body: r"Init == x \in 0..4
Next == UNCHANGED x
Keep == x # 0
Inv == x # 2 \/ x \div (x - 2) = 1",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\n",
        live: false,
        exit: 75,
        totals: (3, 2, 2, 1),
        trace: &[2],
    },
    Case {
        name: "InitCountPrunedLive",
        body: r"Init == x \in 0..4
Next == UNCHANGED x
Keep == x # 0
Inv == x # 2 \/ x \div (x - 2) = 1
Live == <> (x > 100)",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\nPROPERTY Live\n",
        live: true,
        exit: 75,
        totals: (3, 2, 2, 1),
        trace: &[2],
    },
    // the second x = 0 counts as generated before x = 1 raises
    Case {
        name: "InitCountDuplicate",
        body: r"Init == (x = 0) \/ (x = 0) \/ (x = 1) \/ (x = 2)
Next == UNCHANGED x
Inv == x # 1 \/ x \div (x - 1) = 1",
        cfg: "INVARIANT Inv\n",
        live: false,
        exit: 75,
        totals: (3, 2, 2, 1),
        trace: &[1],
    },
    // the pruned x = 1 fails before the kept x = 2
    Case {
        name: "PrunedFirst",
        body: r"Init == x = 0
Next == IF x = 0 THEN (x' = 1 \/ x' = 2) ELSE UNCHANGED x
Keep == x # 1
Inv == x = 0",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\n",
        live: false,
        exit: 12,
        totals: (2, 1, 0, 1),
        trace: &[0, 1],
    },
    // P raises on x = 1, so TLC expands x = 0 again and finds x = 2 too
    Case {
        name: "Atom021",
        body: r"Init == x = 0
Next == IF x = 0 THEN x' \in {1, 2} ELSE UNCHANGED x
Bad == x # 1 \/ 1 \div (x - 1) = x
Good == x = 0
P == [](Bad \/ Good)",
        cfg: "PROPERTY P\n",
        live: false,
        exit: 76,
        totals: (2, 3, 1, 2),
        trace: &[0, 1],
    },
    // P is false on x = 1, which stops TLC there
    Case {
        name: "Atom021False",
        body: r"Init == x = 0
Next == IF x = 0 THEN x' \in {1, 2} ELSE UNCHANGED x
Bad == x # 1
Good == x = 0
P == [](Bad \/ Good)",
        cfg: "PROPERTY P\n",
        live: false,
        exit: 12,
        totals: (2, 2, 0, 2),
        trace: &[0, 1],
    },
];

/// The x of each state of the report's trace, none where it has no trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["x"].clone()).collect())
        .unwrap_or_default()
}

/// TLC's totals, where `check --json` reports where the search stopped
fn stopped(v: &Value) -> (u64, u64, u64, u64) {
    let s = &v["runner"]["stopped_bfs"];
    let n = |k: &str| {
        s[k].as_u64()
            .unwrap_or_else(|| panic!("stopped_bfs.{k}: {v}"))
    };
    (n("generated"), n("distinct"), n("queue"), n("depth"))
}

/// TLC's exit code, totals and trace for each case, on both CPU backends, in memory, in the
/// compact set and spilled, or beside the liveness pass in memory and spilled
#[test]
fn init_and_replays_follow_tlcs_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    for b in BACKENDS {
        for c in &CASES {
            let tla = format!(
                "---- MODULE {} ----\nEXTENDS Integers\nVARIABLE x\n{}\n====\n",
                c.name, c.body
            );
            let cfg = format!("INIT Init\nNEXT Next\n{}", c.cfg);
            let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
            for extra in if c.live { liveness } else { safety } {
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&f),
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
                assert_eq!(stopped(&v), c.totals, "{at}");
                let want: Vec<Value> = c.trace.iter().map(|x| json!(x)).collect();
                assert_eq!(trace(&v), want, "{at}");
            }
        }
    }
}
