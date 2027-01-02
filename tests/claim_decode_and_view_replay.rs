//! A compiled search hands its history over as text. Reading it back holds a bounded number of
//! bytes for each state, and coverage and dumps follow it to a VIEW that raises, where TLC stops
#[path = "support/harness.rs"]
mod harness;
#[path = "../crates/abi/tests/support/heap.rs"]
mod heap;
#[path = "../src/runner.rs"]
pub mod runner;

use harness::{AUTO_COLD, json, repo, run, stdout};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::process::Command;
use warpspec_abi::wire::claim::{
    Admission, Candidate, ContinueExit, Emission, Encoding, ExecutionId, ExitClaim, Expansion,
    FinishedCounts, History, Occurrence, Request, Search, SearchExit, StartupId, Visit,
};
use warpspec_host::{HostExit, Registers, SeenStates};

/// `auto` skips tier 0 here, so it answers with a compiled backend; [`AUTO_COLD`] starts with
/// the interpreter
const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "auto", "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "auto", "jit"],
};

/// The state `x`, `y`
type State = (i64, i64);

/// A model whose search TLC 2026.12.27 (rev faafd17, one worker, `-fp 0`) ends as given here
struct Case {
    name: &'static str,
    /// The definitions besides `Init == x = 0 /\ y = 0` and `Next == A \/ B`
    defs: &'static str,
    cfg: &'static str,
    exit: i32,
    /// The error, empty where the search passes
    message: &'static str,
    /// Generated, distinct, depth and queue
    counts: [u64; 4],
    trace: &'static [State],
    /// Generated and distinct states of `Init`, `A` and `B`. TLC's own table adds what
    /// its diagnostic passes after an error generate, for any check that raises
    coverage: [(u64, u64); 3],
    /// The states in the order TLC writes them
    states: &'static [State],
    edges: &'static [(State, &'static str, State)],
    /// The levels of the states that kept a successor or were expanded in full
    ranks: &'static [&'static [State]],
}

const CASES: [Case; 4] = [
    Case {
        name: "RaisingView",
        defs: r"A == x < 3 /\ x' = x + 1 /\ y' = 1 - y
B == x < 3 /\ x' = x + 1 /\ y' = y
V == <<x, y, 6 \div (2 - x)>>",
        cfg: "VIEW V",
        exit: 255,
        message: r"The second argument of \div is 0.",
        counts: [4, 3, 2, 1],
        trace: &[(0, 0), (1, 1)],
        coverage: [(1, 1), (1, 1), (1, 1)],
        states: &[(0, 0), (1, 1), (1, 0)],
        edges: &[((0, 0), "A", (1, 1)), ((0, 0), "B", (1, 0))],
        ranks: &[&[(0, 0)]],
    },
    // the failing row keeps a successor before the VIEW raises, and the row before it lost one
    // to the constraint
    Case {
        name: "RaisingViewLate",
        defs: r"A == x < 3 /\ x' = x + 1 /\ y' = 0
B == x < 3 /\ x' = x + 1 /\ y' = 1
S == <<10, 20>>
V == <<x, IF x = 0 THEN 0 ELSE S[x + y]>>
Keep == ~(x = 1 /\ y = 1)",
        cfg: "VIEW V\nCONSTRAINT Keep",
        exit: 75,
        message: "Attempted to access index 3 of tuple\n<<10, 20>>\nwhich is out of bounds.",
        counts: [5, 3, 3, 1],
        trace: &[(0, 0), (1, 0)],
        coverage: [(1, 1), (2, 2), (1, 0)],
        states: &[(0, 0), (1, 0), (2, 0)],
        edges: &[((0, 0), "A", (1, 0)), ((1, 0), "A", (2, 0))],
        ranks: &[&[(0, 0)], &[(1, 0)]],
    },
    Case {
        name: "RaisingConstraint",
        defs: r"A == x < 3 /\ x' = x + 1 /\ y' = 1 - y
B == x < 3 /\ x' = x + 1 /\ y' = y
C == 6 \div (2 - x) > 0",
        cfg: "CONSTRAINT C",
        exit: 255,
        message: r"The second argument of \div is 0.",
        counts: [4, 3, 2, 1],
        trace: &[(0, 0), (1, 1), (2, 0)],
        coverage: [(1, 1), (1, 1), (1, 1)],
        states: &[(0, 0), (1, 1), (1, 0)],
        edges: &[((0, 0), "A", (1, 1)), ((0, 0), "B", (1, 0))],
        ranks: &[&[(0, 0)]],
    },
    Case {
        name: "PassingView",
        defs: r"A == x < 3 /\ x' = x + 1 /\ y' = 1 - y
B == x < 3 /\ x' = x + 1 /\ y' = y
V == x",
        cfg: "VIEW V\nCHECK_DEADLOCK FALSE",
        exit: 0,
        message: "",
        counts: [7, 4, 4, 0],
        trace: &[],
        coverage: [(1, 1), (3, 3), (3, 0)],
        states: &[(0, 0), (1, 1), (2, 0), (3, 1)],
        edges: &[
            ((0, 0), "A", (1, 1)),
            ((0, 0), "B", (1, 1)),
            ((1, 1), "A", (2, 0)),
            ((1, 1), "B", (2, 0)),
            ((2, 0), "A", (3, 1)),
            ((2, 0), "B", (3, 1)),
        ],
        ranks: &[&[(0, 0)], &[(1, 1)], &[(2, 0)]],
    },
];

impl Case {
    fn write(&self, dir: &Path) -> PathBuf {
        let spec = dir.join(self.name).with_extension("tla");
        let Self {
            name, defs, cfg, ..
        } = self;
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences\nVARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\n{defs}\nNext == A \\/ B\n====\n"
        );
        std::fs::write(&spec, text).expect("write the spec");
        std::fs::write(
            spec.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\n{cfg}\n"),
        )
        .expect("write the config");
        spec
    }

    /// The text of TLC's `-dump`
    fn dump(&self) -> String {
        let state = |(i, (x, y)): (usize, &State)| {
            format!("State {}:\n/\\ x = {x}\n/\\ y = {y}\n\n", i + 1)
        };
        self.states.iter().enumerate().map(state).collect()
    }

    fn assert_dot(&self, graph: &Dot, text: &str, at: &str) {
        assert_eq!(graph.states, self.states, "{at}: {text}");
        let edges: Vec<_> = graph
            .edges
            .iter()
            .map(|(from, act, to)| (*from, act.as_str(), *to))
            .collect();
        assert_eq!(edges, self.edges, "{at}: {text}");
        assert_eq!(graph.ranks, self.ranks, "{at}: {text}");
    }
}

/// What a DOT dump draws, its fingerprints resolved to the states they name
struct Dot {
    states: Vec<State>,
    edges: Vec<(State, String, State)>,
    ranks: Vec<Vec<State>>,
}

impl Dot {
    fn parse(text: &str) -> Self {
        let label = |line: &str| {
            let rest = line.split_once("[label=\"").expect("a label").1;
            rest.split_once('"').expect("a closed label").0.to_owned()
        };
        let mut ids = HashMap::new();
        let mut states = Vec::new();
        for line in text.lines() {
            if let Some((id, _)) = line.split_once(" [label=\"/\\\\ x = ") {
                let value = |name: &str| -> i64 {
                    let rest = label(line);
                    let rest = rest
                        .split_once(&format!("{name} = "))
                        .expect("a variable")
                        .1;
                    rest.split('\\')
                        .next()
                        .unwrap()
                        .parse()
                        .expect("an integer")
                };
                let state = (value("x"), value("y"));
                ids.insert(id.to_owned(), state);
                states.push(state);
            }
        }
        let edges = text
            .lines()
            .filter_map(|line| {
                let (from, rest) = line.split_once(" -> ")?;
                let to = rest.split(' ').next()?;
                Some((ids[from], label(line), ids[to]))
            })
            .collect();
        let ranks = text
            .lines()
            .filter_map(|line| line.strip_prefix("{rank = same; "))
            .map(|line| {
                let nodes = line.trim_end_matches('}').split(';').map(str::trim);
                nodes
                    .filter(|id| !id.is_empty())
                    .map(|id| ids[id])
                    .collect()
            })
            .collect();
        Self {
            states,
            edges,
            ranks,
        }
    }

    /// Drops the steps TLC draws a second time when it expands `failing` again to print where
    /// the error came from
    fn without_repeats_from(mut self, failing: State) -> Self {
        let mut seen = HashSet::new();
        self.edges
            .retain(|edge| seen.insert(edge.clone()) || edge.0 != failing);
        self
    }
}

fn check(case: &Case, spec: &Path, backend: &str, extra: &[&str]) -> Value {
    let mut args = vec!["check", spec.to_str().unwrap(), "--json", "--cpu"];
    args.extend(["--cpu-backend", backend]);
    args.extend(extra);
    let out = run(&args);
    let report = json(&out);
    let at = format!("{} on {backend} {extra:?}: {report}", case.name);
    assert_eq!(out.status.code(), Some(case.exit), "{at}");
    if !matches!(backend, "auto" | AUTO_COLD) {
        assert_eq!(report["cpu_backend"], backend, "{at}");
    }
    if case.exit == 0 {
        assert_eq!(report["result"], "ok", "{at}");
        assert!(report["error"].is_null(), "{at}");
    } else {
        assert_eq!(report["result"], "error", "{at}");
        assert_eq!(report["error"]["kind"], "next_evaluation", "{at}");
        assert_eq!(report["error"]["message"], case.message, "{at}");
    }
    let counts = ["stats", "stopped_bfs", "compiled_bfs"]
        .into_iter()
        .map(|key| &report[key])
        .find(|counts| !counts.is_null())
        .unwrap_or_else(|| panic!("no counts: {at}"));
    let counts = ["generated", "distinct", "depth", "queue"].map(|key| counts[key].as_u64());
    assert_eq!(counts, case.counts.map(Some), "{at}");
    let trace: Vec<State> = report["trace"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|step| {
            let var = |name: &str| {
                step["vars"][name]
                    .as_i64()
                    .unwrap_or_else(|| panic!("{at}"))
            };
            (var("x"), var("y"))
        })
        .collect();
    assert_eq!(trace, case.trace, "{at}");
    report
}

fn every_backend(run: impl Fn(&Case, &Path, &str, &str) + Sync) {
    let dir = tempfile::tempdir().expect("temp dir");
    for case in &CASES {
        let spec = case.write(dir.path());
        std::thread::scope(|scope| {
            for backend in BACKENDS {
                let (run, spec) = (&run, &spec);
                scope.spawn(move || {
                    run(case, spec, backend, &format!("{} on {backend}", case.name));
                });
            }
        });
    }
}

#[test]
fn coverage_counts_the_steps_before_a_view_raised() {
    every_backend(|case, spec, backend, at| {
        let report = check(case, spec, backend, &["--coverage"]);
        let rows: Vec<_> = report["coverage"]
            .as_array()
            .unwrap_or_else(|| panic!("{at}: {report}"))
            .iter()
            .map(|row| json!([row["action"], row["generated"], row["distinct"]]))
            .collect();
        let want: Vec<_> = ["Init", "A", "B"]
            .iter()
            .zip(case.coverage)
            .map(|(name, (generated, distinct))| json!([name, generated, distinct]))
            .collect();
        assert_eq!(rows, want, "{at}: {report}");
    });
}

#[test]
fn a_state_dump_holds_the_states_before_a_view_raised() {
    every_backend(|case, spec, backend, at| {
        let path = spec.with_extension(format!("{backend}.dump"));
        check(
            case,
            spec,
            backend,
            &["--dump-states", path.to_str().unwrap()],
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap(), case.dump(), "{at}");
    });
}

#[test]
fn a_graph_dump_holds_the_steps_before_a_view_raised() {
    every_backend(|case, spec, backend, at| {
        let path = spec.with_extension(format!("{backend}.dot"));
        check(case, spec, backend, &["--dump-dot", path.to_str().unwrap()]);
        let text = std::fs::read_to_string(&path).unwrap();
        case.assert_dot(&Dot::parse(&text), &text, at);
    });
}

/// TLC's jar, when it is at hand
fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

#[test]
fn the_answers_are_tlcs() {
    let Some(jar) = tlc_jar() else {
        eprintln!("skipped: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java");
        return;
    };
    let dir = tempfile::tempdir().expect("temp dir");
    std::thread::scope(|scope| {
        for case in &CASES {
            case.write(dir.path());
            for (kind, dump) in [
                ("dump", &["out"][..]),
                ("dot", &["dot,actionlabels", "out"]),
            ] {
                let (jar, dir) = (&jar, dir.path());
                scope.spawn(move || {
                    let own = dir.join(format!("{}-{kind}", case.name));
                    std::fs::create_dir(&own).unwrap();
                    case.write(&own);
                    let out = Command::new("java")
                        .arg("-cp")
                        .arg(jar)
                        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-fp", "0"])
                        .args(["-metadir", "meta", "-coverage", "1", "-dump"])
                        .args(dump)
                        .arg(case.name)
                        .current_dir(&own)
                        .output()
                        .expect("run TLC");
                    let text = stdout(&out);
                    let at = format!("TLC on {}: {text}", case.name);
                    assert_eq!(out.status.code(), Some(case.exit), "{at}");
                    let [generated, distinct, depth, queue] = case.counts;
                    for line in [
                        format!(
                            "{generated} states generated, {distinct} distinct states found, \
                             {queue} states left on queue."
                        ),
                        format!("The depth of the complete state graph search is {depth}."),
                        case.message.to_owned(),
                    ] {
                        assert!(text.contains(&line), "{line}: {at}");
                    }
                    let steps = |name: &str| {
                        text.lines()
                            .filter_map(|line| line.strip_prefix(name)?.strip_prefix(" = "))
                            .map(|value| value.parse::<i64>().unwrap())
                            .collect::<Vec<_>>()
                    };
                    let trace: Vec<State> =
                        steps("/\\ x").into_iter().zip(steps("/\\ y")).collect();
                    assert_eq!(trace, case.trace, "{at}");
                    let written = std::fs::read_to_string(own.join(format!("out.{kind}"))).unwrap();
                    if kind == "dump" {
                        assert_eq!(written, case.dump(), "{at}");
                    } else {
                        let graph = Dot::parse(&written);
                        let graph = match case.trace.last() {
                            Some(failing) => graph.without_repeats_from(*failing),
                            None => graph,
                        };
                        case.assert_dot(&graph, &written, &at);
                    }
                });
            }
        }
    });
}

const STATES: u64 = 50_000;

/// What a recorded search of a chain of `STATES` states hands over
fn recorded() -> HostExit {
    let request = Request {
        startup: StartupId::fresh(),
        execution: ExecutionId::fresh(),
        encoding: Encoding::Scalar,
        model: "Chain".to_owned().try_into().unwrap(),
        words: NonZeroU64::new(2).unwrap(),
        deadlock: false,
        liveness: false,
        seen_states: true,
        search: Search::Continue,
    };
    let state = |n: u64| vec![n, n % 7];
    let new = |n| Candidate {
        state: state(n),
        admission: Admission::New,
    };
    let rows = (0..STATES)
        .map(|parent| Expansion {
            intermediates: 0,
            parent,
            visit: Visit::Dequeue,
            emissions: (parent + 1 < STATES)
                .then(|| Emission {
                    occurrence: Occurrence {
                        action: 0,
                        emission: 0,
                        slot: 0,
                        cursor: vec![0],
                        copy: 0,
                    },
                    candidate: new(parent + 1),
                })
                .into_iter()
                .collect(),
        })
        .collect();
    let roots = vec![new(0)];
    let outcome = SearchExit::Continue(ContinueExit::Finished {
        violations: vec![],
        counts: FinishedCounts::Recorded(History { roots, rows }),
    });
    HostExit::admit(
        ExitClaim::new(request, outcome).unwrap(),
        Registers::Unchanged {},
        SeenStates::Recorded {
            states: (0..STATES).map(state).collect(),
        },
    )
    .unwrap()
}

/// Neither side of the runner protocol builds the message, or the claim inside it, as a tree
/// of JSON values
#[test]
fn a_recorded_search_crosses_the_runner_protocol_in_bounded_memory() {
    let exit = recorded();
    let per_state = |bytes: usize| bytes as u64 / STATES;
    let (bytes, encoding) = heap::peak(|| exit.encode().unwrap());
    let expected = exit.claim().request();
    let (received, decoding) = heap::peak(|| runner::receive(expected, &bytes).unwrap());
    assert_eq!(received, exit);
    drop(received);
    let (tree, one_tree) = heap::peak(|| {
        let claim = serde_json::from_slice::<Value>(&bytes).unwrap()["claim"].take();
        serde_json::from_str::<Value>(claim.as_str().unwrap()).unwrap()
    });
    let rows = tree["outcome"]["data"]["data"]["counts"]["data"]["rows"]
        .as_array()
        .unwrap();
    assert_eq!(rows.len() as u64, STATES);
    println!(
        "message {}, encode {}, receive {}, one tree {} bytes a state",
        per_state(bytes.len()),
        per_state(encoding),
        per_state(decoding),
        per_state(one_tree)
    );
    assert!(
        per_state(encoding) < ENCODE_BOUND,
        "{}",
        per_state(encoding)
    );
    assert!(
        per_state(decoding) < RECEIVE_BOUND,
        "{}",
        per_state(decoding)
    );
    assert!(
        per_state(one_tree) > RECEIVE_BOUND,
        "{}",
        per_state(one_tree)
    );
}

const ENCODE_BOUND: u64 = 1_200;
const RECEIVE_BOUND: u64 = 1_500;
