//! The labels TLC gives the nodes of `-dump dot,actionlabels` under the cfg's ALIAS, for
//! `tests/specs/DotAlias.tla`. TLC evaluates the ALIAS once for each state it finds, as it
//! writes the state's node. Its files are `results/tlc/dump/dotalias-*.dot`, from
//! `-workers 1 -fp 0`

#[path = "support/harness.rs"]
mod harness;

use std::collections::HashMap;
use std::path::Path;
use std::process::Output;

use harness::{counts, json, repo, run, warpspec};
use serde_json::{Value, json};

const SPEC: &str = "tests/specs/DotAlias.tla";

/// A DOT file with its nodes numbered in the order it writes them, since TLC and warpspec
/// fingerprint a state differently, and its rank groups last, each in that order: TLC writes
/// them after the graph, in the order of a hash set, and warpspec each as its level ends
fn numbered(text: &str) -> Vec<String> {
    let mut nodes = HashMap::new();
    for line in text.lines() {
        if let Some((id, _)) = line.split_once(" [label=\"")
            && !id.contains(" -> ")
        {
            let n = nodes.len();
            nodes.entry(id).or_insert(n);
        }
    }
    let node = |id: &str| format!("#{}", nodes[id]);
    let line = |line: &str| {
        if let Some(group) = line.strip_prefix("{rank = same; ") {
            let group = group.strip_suffix(";}").expect("a closed rank group");
            let mut group: Vec<String> = group.split(';').map(node).collect();
            group.sort();
            return format!("rank {}", group.join(" "));
        }
        match line.split_once(" [label=\"") {
            Some((head, rest)) => {
                let head: Vec<String> = head.split(" -> ").map(node).collect();
                format!("{} [label=\"{rest}", head.join(" -> "))
            }
            None => line.to_string(),
        }
    };
    let (ranks, rest): (Vec<String>, Vec<String>) =
        (text.trim_end().lines().map(line)).partition(|line| line.starts_with("rank "));
    rest.into_iter().chain(ranks).collect()
}

fn tlc(name: &str) -> Vec<String> {
    let path = repo().join(format!("results/tlc/dump/dotalias-{name}.dot"));
    numbered(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path:?}: {e}")))
}

/// The check of `alias` and the graph it wrote, if any
fn graph(
    dir: &Path,
    init: &str,
    lines: &str,
    alias: &str,
    args: &[&str],
) -> (Output, Option<String>) {
    let cfg = dir.join("DotAlias.cfg");
    let text = format!("INIT {init}\nNEXT Next\nCHECK_DEADLOCK FALSE\n{lines}ALIAS {alias}\n");
    std::fs::write(&cfg, text).expect("write the cfg");
    let dot = dir.join("graph.dot");
    let _ = std::fs::remove_file(&dot);
    let mut all = vec!["check", SPEC, cfg.to_str().unwrap(), "--json", "--cpu"];
    all.extend(["--dump-dot", dot.to_str().unwrap()]);
    all.extend(args);
    (run(&all), std::fs::read_to_string(&dot).ok())
}

struct Case {
    /// TLC's file
    name: &'static str,
    init: &'static str,
    cfg: &'static str,
    alias: &'static str,
    exit: i32,
    distinct: u64,
    generated: u64,
    prints: &'static [&'static str],
    /// Whether the label depends on the state and its level alone, so that a compiled search
    /// gives it too
    of_state: bool,
}

impl Case {
    const fn plain(name: &'static str, alias: &'static str) -> Self {
        Self {
            name,
            init: "Init",
            cfg: "",
            alias,
            exit: 0,
            distinct: 5,
            generated: 9,
            prints: &[],
            of_state: true,
        }
    }
}

const CASES: [Case; 16] = [
    Case::plain("plain", "Plain"),
    Case::plain("single", "Single"),
    // no record, so TLC shows the variables
    Case::plain("pair", "Pair"),
    Case::plain("level", "Level"),
    Case::plain("format", "Format"),
    // the error takes the ALIAS's place beside the variables of the state it fails on
    Case::plain("fails", "Fails"),
    Case::plain("casts", "Casts"),
    Case::plain("missing", "Missing"),
    Case {
        exit: 12,
        generated: 8,
        cfg: "INVARIANT NotFour\n",
        ..Case::plain("violated", "Plain")
    },
    // the invariant raises on the second initial state, which has its node
    Case {
        exit: 75,
        distinct: 2,
        generated: 2,
        cfg: "INVARIANT NoOne\n",
        ..Case::plain("raised", "Level")
    },
    // TLC reads the action of no state here, whatever step found it
    Case {
        of_state: false,
        ..Case::plain("unnamed", "Unnamed")
    },
    Case {
        prints: &[
            "<<\"alias\", 0>>",
            "<<\"alias\", 1>>",
            "<<\"alias\", 2>>",
            "<<\"alias\", 3>>",
            "<<\"alias\", 4>>",
        ],
        of_state: false,
        ..Case::plain("prints", "Prints")
    },
    // the invariant sees what the label of the same state did to the register
    Case {
        init: "CountedInit",
        cfg: "INVARIANT Shown\n",
        prints: &[
            "<<\"init\", 0>>",
            "<<\"invariant\", 0, 1>>",
            "<<\"invariant\", 1, 2>>",
            "<<\"invariant\", 2, 3>>",
            "<<\"invariant\", 3, 4>>",
            "<<\"invariant\", 4, 5>>",
        ],
        of_state: false,
        ..Case::plain("counts", "Counts")
    },
    Case {
        of_state: false,
        ..Case::plain("running", "Running")
    },
    // TLC labels no state the CONSTRAINT prunes, and ranks none that only leads to such states
    Case {
        cfg: "CONSTRAINT Below\n",
        distinct: 3,
        generated: 8,
        ..Case::plain("constrained", "Level")
    },
    Case {
        cfg: "CONSTRAINT Below\n",
        distinct: 3,
        generated: 8,
        prints: &["<<\"alias\", 0>>", "<<\"alias\", 1>>", "<<\"alias\", 2>>"],
        of_state: false,
        ..Case::plain("pruned", "Prints")
    },
];

fn refused(v: &Value, why: &str, at: &str) {
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains(why), "{at}: {message}");
}

#[test]
fn nodes_have_the_labels_tlc_gives_them() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = ["--cpu-backend", "jit", "--spill", spill.to_str().unwrap()];
    let engines: [(&[&str], bool); 5] = [
        (&["--cpu-backend", "interp"], false),
        (&["--cpu-backend", "auto"], false),
        // one search takes the states in TLC's order, whatever the threads
        (&["--cpu-backend", "auto", "--threads", "4"], false),
        (&["--cpu-backend", "jit"], true),
        (&spill, true),
    ];
    for c in &CASES {
        for (args, compiled) in engines {
            let at = format!("{} {args:?}", c.name);
            let (out, dot) = graph(dir.path(), c.init, c.cfg, c.alias, args);
            let v = json(&out);
            if compiled && !c.of_state {
                assert_eq!(out.status.code(), Some(1), "{at}: {v}");
                refused(&v, "the cfg's ALIAS labels each node", &at);
                assert!(dot.is_none(), "{at}: a refused check wrote its graph");
                continue;
            }
            assert_eq!(out.status.code(), Some(c.exit), "{at}: {v}");
            let (distinct, generated, _) = counts(&v);
            assert_eq!(
                (distinct, generated),
                (c.distinct, c.generated),
                "{at}: {v}"
            );
            assert_eq!(
                v["cpu_backend"],
                if compiled { "jit" } else { "interp" },
                "{at}"
            );
            let prints = match &v["prints"] {
                Value::Null => json!([]),
                prints => prints.clone(),
            };
            assert_eq!(prints, json!(c.prints), "{at}: {v}");
            assert_eq!(
                numbered(&dot.expect("the graph")),
                tlc(c.name),
                "{at}: not TLC's graph"
            );
        }
    }
}

/// The interpreter gives the label where automatic selection would otherwise compile, and says
/// so as any other check routed to it does
#[test]
fn a_labeled_graph_names_why_the_interpreter_drew_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (out, _) = graph(dir.path(), "Init", "", "Plain", &[]);
    let v = json(&out);
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    assert_eq!(v["tier0"]["fallback_kind"], "declined", "{v}");
}

/// A list of states shows their variables, and neither evaluates the ALIAS nor leaves the JIT
#[test]
fn a_list_of_states_has_no_label() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = dir.path().join("DotAlias.cfg");
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nALIAS Prints\n",
    )
    .unwrap();
    let dump = dir.path().join("states");
    let out = run(&[
        "check",
        SPEC,
        cfg.to_str().unwrap(),
        "--json",
        "--cpu",
        "--dump-states",
        dump.to_str().unwrap(),
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert!(
        v["prints"]
            .as_array()
            .is_none_or(|prints| prints.is_empty()),
        "{v}"
    );
    let text = std::fs::read_to_string(&dump).unwrap();
    assert!(text.contains("/\\ x = 4\n/\\ y = \"a\\\"b\""), "{text}");
}

/// TLC fails on the first state of both: a `_format` of a string directive Java cannot apply
/// (exit 75), and a `Trace` that reads a successor TLC has not put in its trace yet
#[test]
fn a_label_tlc_cannot_give_stops_the_check() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (alias, why) in [
        ("BadFormat", r#"whose _format "%d\n" Java rejects"#),
        ("Behavior", "TLCExt!Trace in the ALIAS that labels"),
    ] {
        for backend in ["interp", "auto"] {
            let at = format!("{alias} {backend}");
            let args = ["--cpu-backend", backend];
            let (out, dot) = graph(dir.path(), "Init", "", alias, &args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{at}: {v}");
            refused(&v, why, &at);
            assert!(dot.is_none(), "{at}: a stopped check wrote its graph");
        }
        // without a graph nothing evaluates it, as no state of the passing check is shown
        let cfg = dir.path().join("DotAlias.cfg");
        let out = run(&["check", SPEC, cfg.to_str().unwrap(), "--json", "--cpu"]);
        assert_eq!(out.status.code(), Some(0), "{alias}: {}", json(&out));
    }
}

/// `warpspec tlc -dump dot` labels the nodes as `check` does
#[test]
fn the_tlc_command_labels_the_nodes_too() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = dir.path().join("DotAlias.cfg");
    std::fs::write(
        &cfg,
        "INIT CountedInit\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Shown\nALIAS Counts\n",
    )
    .unwrap();
    let dot = dir.path().join("graph.dot");
    let out = warpspec(&[
        "tlc",
        "-dump",
        "dot,actionlabels",
        dot.to_str().unwrap(),
        "-config",
        cfg.to_str().unwrap(),
        SPEC,
    ])
    .output()
    .expect("run warpspec");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(
        numbered(&std::fs::read_to_string(&dot).unwrap()),
        tlc("counts")
    );
}
