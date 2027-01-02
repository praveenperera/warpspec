//! What a run stops on, the same in every CPU search: the plain one on one thread and on
//! several, the compact set, and the compact set with every spill path forced. A run stops on
//! what TLC meets first with one worker, or with no answer where a table fills before that;
//! `--no-deadlock` drops deadlocks without a rebuild

#[path = "support/runner.rs"]
mod runner;

use std::path::PathBuf;

use runner::warpspec_host;
use serde_json::Value;

/// The host's exit, stdout and stderr for `args`
fn host(args: &[&str]) -> (bool, String, String) {
    let out = warpspec_host().args(args).output().expect("run warpspec-host");
    (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

fn spill_dir(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("stops").join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// The CPU searches' extra arguments, by name
fn modes(model: &str) -> Vec<(&'static str, Vec<String>)> {
    let dir = spill_dir(model).to_string_lossy().into_owned();
    let s = |a: &[&str]| a.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    vec![
        ("plain, 1 thread", s(&["--threads", "1"])),
        ("plain, 4 threads", s(&["--threads", "4"])),
        ("compact", s(&["--threads", "4", "--compact", "65536"])),
        ("spill", [s(&["--threads", "4", "--compact", "16", "--slots", "64", "--spill"]), vec![dir], s(&["--spill-ram", "0"])].concat()),
    ]
}

/// The storage of a claim search no flag places
fn default_storage() -> warpspec_host::ResolvedStorage {
    warpspec_host::Storage::default().resolve().unwrap()
}

/// `gen-cpu-bfs --model model` in `mode` with `extra`
fn run(model: &str, mode: &[String], extra: &[&str]) -> (bool, String, String) {
    let mut args = vec!["gen-cpu-bfs", "--model", model, "--skip-liveness"];
    args.extend(mode.iter().map(String::as_str));
    args.extend(extra);
    host(&args)
}

/// The `checker error:` line of a stopped run
fn error(stderr: &str) -> Option<String> {
    stderr.lines().find_map(|l| l.split_once("checker error: ")).map(|(_, e)| e.trim_end_matches("\u{1b}[0m").to_string())
}

/// The trace JSON a stopped run prints on stdout
fn trace(stdout: &str) -> Value {
    stdout.lines().rev().find_map(|l| serde_json::from_str::<Value>(l).ok()).unwrap_or(Value::Null)
}

#[test]
fn deadlock_outranks_a_deeper_invariant_in_every_search() {
    for (name, mode) in modes("trace_deadinv") {
        let (ok, stdout, stderr) = run("trace_deadinv", &mode, &[]);
        assert!(!ok, "{name}");
        assert_eq!(error(&stderr).as_deref(), Some("deadlock"), "{name}: {stderr}");
        let t = trace(&stdout);
        assert_eq!(t["violation"]["kind"], "deadlock", "{name}: {t}");
        assert_eq!(t["trace"].as_array().map(Vec::len), Some(2), "{name}: {t}");

        // without the deadlock the invariant one level deeper stops the run
        let (ok, stdout, stderr) = run("trace_deadinv", &mode, &["--no-deadlock"]);
        assert!(!ok, "{name}");
        assert_eq!(error(&stderr).as_deref(), Some("invariant violated: Inv"), "{name}: {stderr}");
        assert_eq!(trace(&stdout)["trace"].as_array().map(Vec::len), Some(3), "{name}");
    }
}

#[test]
fn invariant_outranks_an_error_in_next_whichever_worker_found_them() {
    // level 60 holds 1891 states, so several workers share it; repeat to vary which one
    // meets the error in Next first
    for (name, mode) in modes("trace_samelevel") {
        for _ in 0..4 {
            let (ok, stdout, stderr) = run("trace_samelevel", &mode, &[]);
            assert!(!ok, "{name}");
            // TLC meets a = 60's Inv before c = 60's
            // error in Next, so the run stops on Inv alone, as TLC does
            assert_eq!(error(&stderr).as_deref(), Some("invariant violated: Inv"), "{name}: {stderr}");
            let t = trace(&stdout);
            assert_eq!(t["violation"], serde_json::json!({"kind": "invariant", "name": "Inv"}), "{name}");
            assert_eq!(t["trace"].as_array().map(Vec::len), Some(62), "{name}");
        }
    }
}

#[test]
fn no_deadlock_runs_on_in_every_search() {
    // TraceDeadlock's processes deadlock after two steps; without the check the search ends
    // with TLC's counts for CHECK_DEADLOCK FALSE
    let mut counts = Vec::new();
    for (name, mode) in modes("trace_deadlock") {
        let (ok, _, stderr) = run("trace_deadlock", &mode, &[]);
        assert!(!ok && error(&stderr).as_deref() == Some("deadlock"), "{name}: {stderr}");
        let (ok, stdout, stderr) = run("trace_deadlock", &mode, &["--no-deadlock"]);
        assert!(ok, "{name}: {stderr}");
        let v: Value = serde_json::from_str(stdout.lines().last().unwrap()).unwrap();
        counts.push((name, v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap()));
    }

    // TLC v1.8.0 with CHECK_DEADLOCK FALSE: 15 states generated, 13 distinct, depth 7
    assert!(counts.iter().all(|c| (c.1, c.2, c.3) == (13, 15, 7)), "{counts:?}");

    // the depth-first search too; its distinct count matches TLC's -dfid
    let dfid = |extra: &[&str]| host(&[&["gen-cpu-dfid", "--model", "trace_deadlock", "--max-depth", "10", "--skip-liveness"], extra].concat());
    let (ok, _, stderr) = dfid(&[]);
    assert!(!ok && error(&stderr).as_deref() == Some("deadlock"), "{stderr}");
    let (ok, stdout, stderr) = dfid(&["--no-deadlock"]);
    assert!(ok, "{stderr}");
    let v: Value = serde_json::from_str(stdout.lines().last().unwrap()).unwrap();
    assert_eq!((v["distinct"].as_u64(), v["dfid"]["complete"].as_bool(), v["dfid"]["deadlock"].as_bool()), (Some(13), Some(true), Some(false)), "{v}");
}

#[test]
fn deadlock_outranks_a_full_table_in_the_same_level() {
    // x = 0 has five successors, more than four slots hold. x = 1, after it in the same level,
    // deadlocks. The search finishes the level it passed the slots in, so it reports that
    // deadlock, as TLC does, and no full table
    let dir = spill_dir("trace_widedead").to_string_lossy().into_owned();
    let exact = ["--slots", "4"];
    let compact = ["--compact", "16", "--slots", "4"];
    let spill = [&compact[..], &["--spill", &dir, "--spill-ram", "0"]].concat();
    for (name, sizes) in [("exact", &exact[..]), ("compact", &compact[..]), ("spill", &spill[..])] {
        for threads in ["1", "4"] {
            let mode = |sizes: &[&str]| [&["--threads", threads], sizes].concat().into_iter().map(String::from).collect::<Vec<_>>();
            // with room for them too
            let roomy: Vec<&str> = sizes.iter().map(|&a| if a == "4" { "64" } else { a }).collect();
            for sizes in [sizes, &roomy[..]] {
                let (ok, stdout, stderr) = run("trace_widedead", &mode(sizes), &[]);
                assert!(!ok, "{name}");
                assert_eq!(error(&stderr).as_deref(), Some("deadlock"), "{name} on {threads} threads: {stderr}");
                let t = trace(&stdout);
                assert_eq!(t["violation"]["kind"], "deadlock", "{name} on {threads} threads: {t}");
                assert_eq!(t["trace"].as_array().map(Vec::len), Some(1), "{name}: {t}");
                assert_eq!(t["trace"][0]["vars"]["x"], 1, "{name}: {t}");
            }

            // without the deadlock the full table stops the run, with no answer
            let (ok, stdout, stderr) = run("trace_widedead", &mode(sizes), &["--no-deadlock"]);
            assert!(!ok, "{name}");
            assert_eq!(error(&stderr).as_deref(), Some("table full"), "{name} on {threads} threads: {stderr}");
            let t = trace(&stdout);
            assert!(t["violation"].is_null() && t["trace"].is_null(), "{name} on {threads} threads: {t}");
        }
    }
}

#[test]
fn failed_initial_invariant_outranks_a_full_table() {
    // a level table of one slot has room for x = 0, the first initial state, which fails
    // NonZero, and not for x = 1; Init's walk checks the initial states in TLC's order before
    // the compact search seeds its table, so the run stops on NonZero before the table fills
    let (ok, stdout, stderr) = run("trace_initinv", &["--threads", "1", "--compact", "16", "--slots", "1"].map(String::from), &[]);
    assert!(!ok);
    assert_eq!(error(&stderr).as_deref(), Some("invariant violated: NonZero"), "{stderr}");
    let t = trace(&stdout);
    assert_eq!(t["violation"], serde_json::json!({"kind": "invariant", "name": "NonZero"}), "{t}");
    assert_eq!(t["trace"][0]["vars"]["x"], 0, "{t}");
}

#[test]
fn an_invariant_failed_before_the_table_fills_is_the_answer() {
    // x = 0 has five successors, all failing Small, and a table of four slots. The search
    // checks each as it finds it, so it stops at the first, as TLC does
    let dir = spill_dir("trace_widenext").to_string_lossy().into_owned();
    let compact = ["--threads", "1", "--compact", "16", "--slots", "4"];
    let spill = [&compact[..], &["--spill", &dir, "--spill-ram", "0"]].concat();
    for (name, mode) in [("compact", &compact[..]), ("spill", &spill[..])] {
        let (ok, stdout, stderr) = run("trace_widenext", &mode.iter().map(|s| s.to_string()).collect::<Vec<_>>(), &[]);
        assert!(!ok, "{name}");
        assert_eq!(error(&stderr).as_deref(), Some("invariant violated: Small"), "{name}: {stderr}");
        let t = trace(&stdout);
        assert_eq!(t["violation"], serde_json::json!({"kind": "invariant", "name": "Small"}), "{name}: {t}");
        // TLC v1.8.0: x = 0, then its first successor
        let xs: Vec<_> = t["trace"].as_array().unwrap().iter().map(|s| s["vars"]["x"].as_i64().unwrap()).collect();
        assert_eq!(xs, [0, 2], "{name}: {t}");
    }
}

/// The checked-in snapshot of a model lowered before the ordered walk says that an action
/// raised but not which build did, so a search that meets it stops with no answer. The
/// fixtures above and `an_error_in_next_prints_its_trace` have the walk
#[test]
fn a_snapshot_without_the_ordered_walk_gives_no_answer_at_an_error() {
    for (name, mode) in modes("trace_overflow") {
        let (ok, stdout, stderr) = run("trace_overflow", &mode, &[]);
        assert!(!ok, "{name}");
        assert_eq!(error(&stderr).as_deref(), Some("missing original build evidence"), "{name}: {stderr}");
        let t = trace(&stdout);
        assert!(t["violation"].is_null() && t["trace"].is_null() && t["distinct"].is_null(), "{name}: {t}");
    }
}

/// A model whose VIEW fails on an initial state (`INIT_ERROR`, specs/regress/ViewEvalError.tla)
/// stops once Init's states before it are checked, as TLC exits 75 with its totals there; an
/// invariant one of those states violates is reported first, with its trace
#[test]
fn an_initial_states_failing_view_stops_after_inits_level() {
    for threads in ["1", "4"] {
        let mode = ["--threads".to_string(), threads.to_string()];
        let (ok, stdout, stderr) = run("view_init_error", &mode, &[]);
        assert!(!ok, "{threads} threads");
        assert_eq!(error(&stderr).as_deref(), Some(warpspec_host::generated::INIT_VIEW_ERROR), "{threads} threads: {stderr}");
        // no trace, and TLC's totals inside Init (2026.12.05, -workers 1): 2 states generated,
        // 1 distinct, 1 left on the queue, depth 1
        let t = trace(&stdout);
        assert_eq!(t.get("trace"), None, "{threads} threads: {t}");
        assert_eq!(t["stopped_bfs"], serde_json::json!({"depth": 1, "distinct": 1, "generated": 2, "init": null, "queue": 1}), "{threads} threads: {t}");

        let (ok, stdout, stderr) = run("view_init_inv", &mode, &[]);
        assert!(!ok, "{threads} threads");
        assert_eq!(error(&stderr).as_deref(), Some("invariant violated: Inv"), "{threads} threads: {stderr}");
        let t = trace(&stdout);
        assert_eq!(t["violation"]["name"], "Inv", "{threads} threads: {t}");
        assert_eq!(t["trace"].as_array().map(|s| s.iter().map(|s| s["vars"]["x"].clone()).collect::<Vec<_>>()), Some(vec![Value::from(1)]), "{threads} threads: {t}");
    }
}

use warpspec_abi::search_counts::{ClosingTotals, DfidCounts, WorkerStop};
use warpspec_abi::wire::claim::{
    BfsExit, ContinueExit, DfidExit, ExitClaim, ExpansionFault, FatalEvent, Request, Search,
    SearchExit, WalkEnd, WalkInit, WalkRequest,
};

fn both(model: &str, search: Search) -> ExitClaim {
    claimed(model, search, false)
}

/// The encoded exit `bytes` without the one part that differs between two runs of a search: how
/// long it took, which every claim of a search has
fn untimed(bytes: &[u8]) -> String {
    const FIELD: &str = r#"\"nanoseconds\":"#;
    let text = std::str::from_utf8(bytes).unwrap();
    let (before, after) = text.split_once(FIELD).expect("the time of the search");
    let rest = after.trim_start_matches(|c: char| c.is_ascii_digit());
    assert!(rest.len() < after.len() && !rest.contains(FIELD));
    format!("{before}{FIELD}{rest}")
}

/// The claim the library and the runner binary both give for `model`, with temporal checks where
/// `liveness` says it has some
fn claimed(model: &str, search: Search, liveness: bool) -> ExitClaim {
    let request = Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: model.to_owned().try_into().unwrap(),
        words: 1.try_into().unwrap(),
        deadlock: true,
        liveness,
        seen_states: true,
        search,
    };
    let bytes = warpspec_host::generated_claim::<warpspec_host::generated::Models>(model, &request, &default_storage())
        .unwrap();
    let child = warpspec_host()
        .env(
            warpspec_host::EXIT_REQUEST_ENV,
            serde_json::to_string(&request).unwrap(),
        )
        .output()
        .unwrap();
    assert_eq!(child.status.code(), Some(0), "{:?}", child.stderr);
    assert!(child.stderr.is_empty());
    assert_eq!(untimed(&child.stdout), untimed(&bytes));
    let envelope: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(envelope["version"], warpspec_host::HOST_VERSION);
    assert_eq!(envelope.as_object().unwrap().len(), 10);
    // no request here asks for the state graph
    assert_eq!(envelope["graph"], Value::Null);
    assert_eq!(envelope["walk_fault"], Value::Null);
    assert!(envelope.get("index").is_some());
    assert!(envelope.get("arena").is_some());
    assert!(envelope.get("checkpoint").is_some());
    // no model here finishes a search with temporal checks
    assert_eq!(envelope["liveness"], Value::Null);
    let claim =
        ExitClaim::decode(envelope["claim"].as_str().unwrap().as_bytes(), &request).unwrap();
    if matches!(claim.outcome(), SearchExit::Stopped(_)) {
        assert_eq!(envelope["registers"]["kind"], "unavailable");
        assert_eq!(envelope["seen_states"]["kind"], "unavailable");
    } else {
        assert_eq!(envelope["registers"]["kind"], "unchanged");
        if matches!(claim.outcome(), SearchExit::Simulate(_)) {
            assert_eq!(envelope["seen_states"]["kind"], "not_tracked");
        } else {
            let states = if model == "trace_deadinv" {
                serde_json::json!([[0], [1], [2]])
            } else {
                serde_json::json!([[0]])
            };
            assert_eq!(envelope["seen_states"]["states"], states);
        }
    }
    claim
}

/// The installed label cannot redirect a request to another model
#[test]
fn a_named_installed_model_only_answers_its_own_requests() {
    let request = Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: "trace_initinv".to_owned().try_into().unwrap(),
        words: 1.try_into().unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    };
    let run = |model: &str, request: &Request| {
        warpspec_host()
            .env(
                warpspec_host::EXIT_REQUEST_ENV,
                serde_json::to_string(request).unwrap(),
            )
            .env(warpspec_host::EXIT_MODEL_ENV, model)
            .output()
            .unwrap()
    };
    let child = run("trace_initinv", &request);
    assert_eq!(child.status.code(), Some(0), "{:?}", child.stderr);
    let bytes = warpspec_host::generated_claim::<warpspec_host::generated::Models>(
        "trace_initinv",
        &request,
        &default_storage(),
    )
    .unwrap();
    assert_eq!(untimed(&child.stdout), untimed(&bytes));
    let envelope: Value = serde_json::from_slice(&bytes).unwrap();
    let claim =
        ExitClaim::decode(envelope["claim"].as_str().unwrap().as_bytes(), &request).unwrap();
    assert_eq!(claim.request().model.as_str(), "trace_initinv");
    let SearchExit::Bfs(BfsExit::InitFailure(init)) = claim.outcome() else {
        panic!("{claim:?}")
    };
    assert_eq!(init.checked[0].state, [0]);

    // neither a different installed model nor a partial name identifies this one
    for model in ["trace_hanoi", "trace_initin"] {
        let child = run(model, &request);
        assert_ne!(child.status.code(), Some(0), "{model}");
        assert!(child.stdout.is_empty(), "{model}");
    }
    let wide = Request {
        words: 2.try_into().unwrap(),
        ..request.clone()
    };
    let child = run("trace_initinv", &wide);
    assert_ne!(child.status.code(), Some(0));
    assert!(child.stdout.is_empty());
}

#[test]
fn original_init_stops_before_the_next_check() {
    let claim = both("trace_initinv", Search::Bfs);
    let SearchExit::Bfs(BfsExit::InitFailure(init)) = claim.outcome() else {
        panic!("{claim:?}")
    };
    assert_eq!(init.checked.len(), 1);
    assert_eq!(init.checked[0].state, [0]);
    assert_eq!(
        claim.unverified_totals(),
        ClosingTotals::Bfs(WorkerStop {
            initial: 1,
            generated: 1,
            distinct: 1,
            queue: 1,
            diameter: 1
        })
    );
    let dfid = both(
        "trace_initinv",
        Search::Dfid {
            bound: 3.try_into().unwrap(),
            max_set_size: 1_000_000.try_into().unwrap(),
        },
    );
    assert!(matches!(
        dfid.outcome(),
        SearchExit::Dfid(DfidExit::InitFailure(_))
    ));
    assert_eq!(
        dfid.unverified_totals(),
        ClosingTotals::Dfid(DfidCounts {
            generated: 2,
            distinct: 1
        })
    );
    let walks = WalkRequest {
        seed: 1,
        depth: std::num::NonZeroU64::MIN,
        workers: std::num::NonZeroU32::MIN,
        requested: 2.try_into().unwrap(),
        selected_walk: None,
        actions: 1,
    };
    for search in [Search::Simulate(walks.clone()), Search::Generate(walks)] {
        let claim = both("trace_initinv", search);
        let SearchExit::Simulate(sim) = claim.outcome() else {
            panic!("{claim:?}")
        };
        assert_eq!(sim.stats.initial, 2);
        assert!(
            matches!(&sim.end,WalkEnd::Init(WalkInit::Check{initial,..}) if initial.ordinal==0 && initial.state==[0])
        );
    }
}

#[test]
fn deadlock_ends_the_original_dequeue_even_under_continue() {
    for search in [Search::Bfs, Search::Continue] {
        let claim = both("trace_deadinv", search);
        match claim.outcome() {
            SearchExit::Bfs(BfsExit::ExpansionStop(stop)) => {
                assert_eq!(stop.failure, ExpansionFault::Deadlock);
                assert_eq!(stop.path.root, 0);
                assert_eq!(stop.path.root_state, [0]);
                assert_eq!(stop.path.steps.len(), 1);
                assert_eq!(stop.path.steps[0].state, [1]);
                assert_eq!(stop.path.last.parent, 1);
                assert!(stop.path.last.emissions.is_empty());
            }
            SearchExit::Continue(ContinueExit::Interrupted { earlier, terminal }) => {
                assert!(earlier.is_empty());
                let FatalEvent::Expansion(e) = terminal.as_ref() else {
                    panic!("{terminal:?}")
                };
                assert_eq!(e.failure, ExpansionFault::Deadlock);
                assert_eq!(e.history.rows.len(), 2);
                assert_eq!(e.history.rows[0].emissions[1].candidate.state, [2]);
            }
            _ => panic!("{claim:?}"),
        };
        assert_eq!(
            claim.unverified_totals(),
            ClosingTotals::Bfs(WorkerStop {
                initial: 1,
                generated: 3,
                distinct: 3,
                queue: 1,
                diameter: 2
            })
        );
    }
}

#[test]
fn continued_history_preserves_checks_and_seen_discovery() {
    use warpspec_abi::wire::claim::{Admission, Event, FinishedCounts, InitialCheck};
    let claim = both("continue_all", Search::Continue);
    let SearchExit::Continue(ContinueExit::Finished {
        violations,
        counts: FinishedCounts::Recorded(history),
    }) = claim.outcome()
    else {
        panic!("{claim:?}")
    };
    assert_eq!(violations.len(), 2);
    let prefix = ExitClaim::new(
        claim.request().clone(),
        SearchExit::Continue(ContinueExit::Finished {
            violations: violations.clone(),
            counts: FinishedCounts::Unavailable(history.clone()),
        }),
    ).unwrap();
    assert_eq!(prefix.unverified_totals(), ClosingTotals::Unavailable);
    for (state, accepted) in [(0, true), (1, false)] {
        let result = warpspec_host::HostExit::admit(
            prefix.clone(),
            warpspec_host::Registers::Unchanged {},
            warpspec_host::SeenStates::Recorded { states: vec![vec![state]] },
        );
        assert_eq!(result.is_ok(), accepted);
    }
    for (event, name) in violations.iter().zip(["Inv1", "Inv2"]) {
        assert!(
            matches!(event,Event::Initial{ordinal:0,failure:InitialCheck::Invariant{which,..}} if which.name.as_str()==name)
        );
    }
    assert_eq!(
        history.rows[0].emissions[0].candidate.admission,
        Admission::Seen { discovery: 0 }
    );
    assert_eq!(
        claim.unverified_totals(),
        ClosingTotals::Bfs(WorkerStop {
            initial: 1,
            generated: 2,
            distinct: 1,
            queue: 0,
            diameter: 1
        })
    );
}

#[test]
fn missing_pruned_words_stop_at_the_original_init_position() {
    use warpspec_abi::search_counts::{InitPrefix, Progress};
    let claim = claimed("init_prop_error_pruned", Search::Bfs, true);
    let SearchExit::Stopped(stop) = claim.outcome() else {
        panic!("{claim:?}")
    };
    assert_eq!(
        stop.progress,
        Progress::InitPrefix(InitPrefix {
            emitted: 1,
            inserted: 1
        })
    );
    assert_eq!(claim.unverified_totals(), ClosingTotals::Unavailable);
}

#[test]
fn recorded_registers_and_invalid_state_sets() {
    use warpspec_abi::wire::claim::BfsExit;
    use warpspec_host::{HostExit, Registers, SeenStates};
    let request = Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: "counter".to_owned().try_into().unwrap(),
        words: 1.try_into().unwrap(),
        deadlock: false,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    };
    let totals = WorkerStop {
        initial: 1,
        generated: 2,
        distinct: 2,
        queue: 0,
        diameter: 2,
    };
    let claim = ExitClaim::new(
        request,
        SearchExit::Bfs(BfsExit::Finished { totals, roots: 1 }),
    )
    .unwrap();
    let registers = || Registers::Recorded {
        entries: vec![(3, -8)],
    };
    for states in [
        vec![vec![1]],
        vec![vec![1], vec![1]],
        vec![vec![1], vec![2, 3]],
    ] {
        assert!(
            HostExit::admit(claim.clone(), registers(), SeenStates::Recorded { states }).is_err()
        );
    }
    let run = HostExit::admit(claim, registers(), SeenStates::Verify {}).unwrap();
    let wire: Value = serde_json::from_slice(&run.encode().unwrap()).unwrap();
    assert_eq!(wire["registers"]["entries"], serde_json::json!([[3, -8]]));
    assert_eq!(wire["seen_states"]["kind"], "verify");
}

warpspec_host::models!(register_model => "fixtures/register_model.rs" [runtime], missing_walk => "fixtures/missing_walk.rs");

fn search_model<M: warpspec_host::generated::Registry>(model: &str, words: u64) -> warpspec_host::HostExit {
    search_mode::<M>(model, words, Search::Bfs)
}

fn search_mode<M: warpspec_host::generated::Registry>(model: &str, words: u64, search: Search) -> warpspec_host::HostExit {
    let request = Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: model.to_owned().try_into().unwrap(),
        words: words.try_into().unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: true,
        search,
    };
    M::with(model, warpspec_host::generated::ClaimSearch { model, request: &request, storage: &default_storage() }).unwrap().unwrap()
}

#[test]
fn runtime_claim_records_startup_registers() {
    let (claim, registers, _) = search_model::<Models>("register_model", 1).into_parts();
    assert!(matches!(claim.outcome(), SearchExit::Bfs(BfsExit::InitFailure(_))));
    assert_eq!(registers, warpspec_host::Registers::Recorded { entries: vec![(3, -8)] });
}

#[test]
fn family_models_without_the_ordered_walk_fault() {
    // trace_familycut predates the ordered walk, and its full walk names no family cursor
    use warpspec_abi::wire::claim::Stop;
    let run = search_model::<warpspec_host::generated::Models>("trace_familycut", 3);
    let SearchExit::Stopped(stop) = run.claim().outcome() else { panic!("{run:?}") };
    assert!(matches!(&stop.reason, Stop::Internal { message } if message.as_str() == "missing original build evidence"), "{stop:?}");
}

#[test]
fn successor_failure_binds_discovery_order() {
    use warpspec_abi::wire::claim::SuccessorCheck;
    use warpspec_host::{HostExit, SeenStates};
    let (claim, registers, states) = search_model::<warpspec_host::generated::Models>("trace_invdepths", 1).into_parts();
    let SearchExit::Bfs(BfsExit::ExpansionStop(exit)) = claim.outcome() else { panic!("{claim:?}") };
    assert!(matches!(&exit.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, .. }) if which.name.as_str() == "Inv2"));
    assert_eq!(states, SeenStates::Recorded { states: vec![vec![0], vec![1]] });
    assert!(HostExit::admit(claim, registers, SeenStates::Recorded { states: vec![vec![1], vec![0]] }).is_err());
}

#[path = "fixtures/ordered.rs"]
mod ordered;

/// A BFS claim for the runner model `model` of `ordered::Models`
fn ordered_claim(model: &str) -> warpspec_host::HostExit {
    search_model::<ordered::Models>(model, 1)
}

/// One family build per emission in these fixtures
fn replayed(action: u32, n: u64) -> warpspec_abi::wire::claim::Occurrence {
    warpspec_abi::wire::claim::Occurrence { action, emission: n, slot: action, cursor: vec![n], copy: 0 }
}

/// The occurrence, state and admission of each emission of `row`
fn emissions(row: &warpspec_abi::wire::claim::Expansion) -> Vec<(warpspec_abi::wire::claim::Occurrence, Vec<u64>, warpspec_abi::wire::claim::Admission)> {
    row.emissions.iter().map(|e| (e.occurrence.clone(), e.candidate.state.clone(), e.candidate.admission.clone())).collect()
}

#[test]
fn a_string_named_model_binds_to_its_claim_name() {
    use warpspec_host::generated::{Registry, Spec};
    assert_eq!(<ordered::ordered_family::Params as Spec>::meta().name, "1:0123abcd");
    assert!(<ordered::Models as Registry>::NAMES.contains(&"1:0123abcd"));
    assert!(!<ordered::Models as Registry>::NAMES.contains(&"ordered_family"));
    assert!(<ordered::Models as Registry>::NAMES.contains(&"ordered_cut"));
    // the claim names the model by that string, and the run settles without rewriting it
    let run = ordered_claim("1:0123abcd");
    assert_eq!(run.claim().request().model.as_str(), "1:0123abcd");
    assert!(ordered::Models::with("ordered_family", warpspec_host::generated::ClaimSearch { model: run.claim().request().model.as_str(), request: run.claim().request(), storage: &default_storage() }).is_err());
}

#[test]
fn an_ordered_family_model_settles_a_pass() {
    // TLC v1.8.0: 6 states generated, 4 distinct, depth 3
    let run = ordered_claim("1:0123abcd");
    let SearchExit::Bfs(BfsExit::Finished { totals, roots }) = run.claim().outcome() else { panic!("{run:?}") };
    assert_eq!(*roots, 1);
    assert_eq!(*totals, WorkerStop { initial: 1, generated: 6, distinct: 4, queue: 0, diameter: 3 });
    assert_eq!(run.claim().unverified_totals(), ClosingTotals::Bfs(*totals));
    let (_, _, states) = run.into_parts();
    let warpspec_host::SeenStates::Recorded { states } = states else { panic!("{states:?}") };
    assert_eq!(states.len(), 4);
}

#[test]
fn an_ordered_family_model_settles_a_kept_violation_in_replay_coordinates() {
    use warpspec_abi::check_order::Fate;
    use warpspec_abi::wire::claim::{Admission, SuccessorCheck};
    // TLC v1.8.0: Inv fails at x = 2 after 3 generated and 3 distinct, one state left on the
    // queue, the trace x = 0, then Take's second successor x = 2
    let run = ordered_claim("ordered_family_inv");
    let SearchExit::Bfs(BfsExit::ExpansionStop(exit)) = run.claim().outcome() else { panic!("{run:?}") };
    assert!(matches!(&exit.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, fate: Fate::Kept, .. }) if which.name.as_str() == "Inv" && which.index == 0), "{exit:?}");
    assert!(exit.path.steps.is_empty());
    // Take emits from two successive family cursors
    let row = emissions(&exit.path.last);
    assert_eq!(row.iter().map(|(o, _, a)| (o.clone(), a.clone())).collect::<Vec<_>>(), [(replayed(0, 0), Admission::New), (replayed(0, 1), Admission::New)]);
    assert_ne!(row[0].1, row[1].1);
    assert_eq!(run.claim().unverified_totals(), ClosingTotals::Bfs(WorkerStop { initial: 1, generated: 3, distinct: 3, queue: 1, diameter: 2 }));
}

#[test]
fn continued_search_records_a_pruned_successor() {
    use warpspec_abi::check_order::Fate;
    use warpspec_abi::wire::claim::{Event, SuccessorCheck};
    let run = search_mode::<ordered::Models>("ordered_cut", 1, Search::Continue);
    let SearchExit::Continue(ContinueExit::Finished { violations, .. }) = run.claim().outcome() else { panic!("{run:?}") };
    assert!(matches!(violations.as_slice(), [
        Event::Successor { row: 1, emission: 0, failure: SuccessorCheck::Invariant { which, fate: Fate::Pruned, .. } }
    ] if which.name.as_str() == "Inv"));
    assert_eq!(run.claim().unverified_totals(), ClosingTotals::Bfs(WorkerStop { initial: 1, generated: 3, distinct: 2, queue: 0, diameter: 2 }));
}

#[test]
fn an_ordered_model_settles_a_pruned_violation() {
    use warpspec_abi::wire::claim::{Admission, PathStep, SuccessorCheck};
    use warpspec_abi::check_order::Fate;
    // TLC v1.8.0 on both: Inv fails on x = 2, which Keep prunes, exit 12, 3 generated and 2
    // distinct. OrderedCut's trace is 0, 1, 2 and OrderedFamilyCut's 0, 2
    for (model, want_steps, want_last) in [
        (
            "ordered_cut",
            vec![PathStep { occurrence: replayed(0, 0), state: vec![1] }],
            vec![(replayed(0, 0), vec![2], Admission::Pruned)],
        ),
        (
            "ordered_family_cut",
            vec![],
            vec![(replayed(0, 0), vec![1], Admission::New), (replayed(1, 0), vec![2], Admission::Pruned)],
        ),
    ] {
        let run = ordered_claim(model);
        let SearchExit::Bfs(BfsExit::ExpansionStop(exit)) = run.claim().outcome() else { panic!("{model}: {run:?}") };
        assert!(matches!(&exit.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, fate: Fate::Pruned, .. }) if which.name.as_str() == "Inv"), "{model}: {exit:?}");
        assert_eq!(exit.path.steps, want_steps, "{model}");
        assert_eq!(emissions(&exit.path.last), want_last, "{model}");
        let ClosingTotals::Bfs(totals) = run.claim().unverified_totals() else { panic!("{model}") };
        assert_eq!((totals.initial, totals.generated, totals.distinct), (1, 3, 2), "{model}");
        let (_, _, states) = run.into_parts();
        assert_eq!(states, warpspec_host::SeenStates::Recorded { states: vec![vec![0], vec![1]] }, "{model}");
    }
}

#[test]
fn an_error_in_next_settles_at_its_replay_occurrence() {
    use warpspec_abi::RaisedKind;
    // TLC v1.8.0: Up divides by zero from x = 1, exit 255, 2 generated and 2 distinct
    let run = ordered_claim("ordered_div");
    let SearchExit::Bfs(BfsExit::ExpansionStop(exit)) = run.claim().outcome() else { panic!("{run:?}") };
    let ExpansionFault::Next { occurrence, fault } = &exit.failure else { panic!("{exit:?}") };
    assert_eq!(*occurrence, replayed(0, 0));
    assert_eq!(fault.raised, RaisedKind::Module);
    // the failed build is no emission
    assert_eq!(exit.path.steps.len(), 1);
    assert!(exit.path.last.emissions.is_empty());
    let ClosingTotals::Bfs(totals) = run.claim().unverified_totals() else { panic!("{run:?}") };
    assert_eq!((totals.initial, totals.generated, totals.distinct), (1, 2, 2));
}

#[test]
fn an_encoding_limit_stops_without_an_answer() {
    use warpspec_abi::wire::claim::Stop;
    use warpspec_abi::{SiteRef, classify_site};
    // x = 277 leaves the 9-bit encoding (0..=276) where TLC keeps advancing without bound
    let run = ordered_claim("ordered_overflow");
    let SearchExit::Stopped(stop) = run.claim().outcome() else { panic!("{run:?}") };
    let Stop::Encoding { site, .. } = &stop.reason else { panic!("{stop:?}") };
    assert!(matches!(classify_site(site.get()), SiteRef::Table(_) | SiteRef::None), "{site}");
    assert_eq!(run.claim().unverified_totals(), ClosingTotals::Unavailable);
}

#[test]
fn a_raising_constraint_is_an_answer_on_the_successor_it_names() {
    use warpspec_abi::RaisedKind;
    use warpspec_abi::wire::claim::ConstraintKind;
    // TLC v1.8.0 stops on C's Assert at x = 2 with exit 14
    let run = ordered_claim("ordered_constraint_fault");
    let SearchExit::Bfs(BfsExit::ExpansionStop(exit)) = run.claim().outcome() else { panic!("{run:?}") };
    let ExpansionFault::Constraint { occurrence, constraint: ConstraintKind::State, fault } = &exit.failure else { panic!("{exit:?}") };
    assert_eq!(*occurrence, replayed(0, 0));
    assert_eq!(fault.raised, RaisedKind::Assert);
    // the successor is counted and listed by no emission
    assert_eq!((exit.path.last.parent, exit.path.last.emissions.len()), (1, 0));
    let ClosingTotals::Bfs(totals) = run.claim().unverified_totals() else { panic!("{run:?}") };
    assert_eq!((totals.generated, totals.distinct), (3, 2));
}


#[test]
fn parallel_parents_without_an_ordered_walk_report_missing_evidence() {
    use warpspec_abi::wire::claim::Stop;
    use warpspec_host::generated::{ClaimSearch, Registry};
    let request = Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: "missing_walk".to_owned().try_into().unwrap(),
        words: 1.try_into().unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    };
    let storage = warpspec_host::Storage { workers: Some(2.try_into().unwrap()), ..Default::default() }.resolve().unwrap();
    let run = Models::with("missing_walk", ClaimSearch { model: "missing_walk", request: &request, storage: &storage }).unwrap().unwrap();
    let SearchExit::Stopped(stop) = run.claim().outcome() else { panic!("{run:?}") };
    assert!(matches!(&stop.reason, Stop::Internal { message } if message.as_str() == "missing original build evidence"), "{stop:?}");
    assert_eq!(run.claim().unverified_totals(), ClosingTotals::Unavailable);
}

#[test]
fn depth_limits_on_branching_models_match_tlc() {
    use warpspec_abi::wire::claim::Completion;
    use warpspec_host::generated::{ClaimSearch, Models as Builtins, Registry};
    for (model, depth, generated, distinct) in [
        ("trace_hanoi", 6, 125, 15),
        ("ewd998_n3", 3, 6912, 3064),
    ] {
        let request = Request {
            startup: warpspec_abi::wire::claim::StartupId::fresh(),
            execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
            encoding: warpspec_abi::wire::claim::Encoding::Scalar,
            model: model.to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: true,
            liveness: false,
            seen_states: false,
            search: Search::Dfid {
                bound: depth.try_into().unwrap(),
                max_set_size: 1_000_000.try_into().unwrap(),
            },
        };
        let exit = Builtins::with(model, ClaimSearch { model, request: &request, storage: &default_storage() }).unwrap().unwrap();
        let claim = exit.claim();
        assert_eq!(claim.unverified_totals(), ClosingTotals::Dfid(DfidCounts { generated, distinct }), "{model}: {:?}", claim.outcome());
        assert!(matches!(claim.outcome(), SearchExit::Dfid(DfidExit::Finished { completion: Completion::BoundReached, .. })));
    }
}
