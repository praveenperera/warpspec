//! `TLCGet` counter and config semantics across BFS, `--dfid`, and `--simulate`, and
//! `TLCGet("stats").initial` counting generated (not deduplicated) initial states. A field of
//! `TLCGet("stats")` only TLC's simulator has, such as `traces`, once stopped a plain check,
//! where TLC raises its error for a field the record lacks

use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, check, check_every_run, totals, write_spec};

const ALL_BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

#[test]
fn tlcget_counters_in_assume_match_tlc_under_dfid_and_simulate() {
    let dir = tempfile::tempdir().expect("temp dir");
    let dfid_args = ["--dfid".to_string(), "3".to_string()];
    let sim_args = [
        "--simulate".to_string(),
        "--depth".to_string(),
        "2".to_string(),
        "--num-traces".to_string(),
        "1".to_string(),
    ];

    for key in ["distinct", "generated", "queue"] {
        let name = format!("AssumeGetZero_{key}");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCGet(\"{key}\") = 0\nInit == x = 1\nNext == x' = x\n====\n"
        );
        let (tla, cfg) = write_spec(dir.path(), &name, &tla, "INIT Init\nNEXT Next\n");

        // Under --dfid: AbstractChecker returns -1, so `= 0` fails ASSUME (exit 10)
        for backend in BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &dfid_args);
            let at = format!("{name} dfid {backend}: {v}");
            assert_eq!(code, Some(10), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "assumption", "{at}");
        }

        // Under --simulate: TLCGlobals.mainChecker is null -> undefined -> ASSUME fails (exit 10)
        for backend in ALL_BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &sim_args);
            let at = format!("{name} sim {backend}: {v}");
            assert_eq!(code, Some(10), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "assumption", "{at}");
        }
    }

    // Under --dfid: distinct/generated/queue/diameter are -1 and level is 0
    let (dfid_ok_tla, dfid_ok_cfg) = write_spec(
        dir.path(),
        "AssumeDfidNeg1",
        "---- MODULE AssumeDfidNeg1 ----\nEXTENDS Integers, TLC\nVARIABLE x\nASSUME TLCGet(\"distinct\") = -1 /\\ TLCGet(\"generated\") = -1 /\\ TLCGet(\"queue\") = -1 /\\ TLCGet(\"diameter\") = -1 /\\ TLCGet(\"level\") = 0\nInit == x = 1\nNext == x' = x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&dfid_ok_tla, &dfid_ok_cfg, backend, &dfid_args);
        let at = format!("AssumeDfidNeg1 {backend}: {v}");
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
    }

    // Under BFS: diameter starts at 1 (ConcurrentTLCTrace.getLevel()), counters at 0
    let (bfs_tla, bfs_cfg) = write_spec(
        dir.path(),
        "AssumeBfsCounters",
        "---- MODULE AssumeBfsCounters ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCGet(\"diameter\") = 1 /\\ TLCGet(\"distinct\") = 0 /\\ TLCGet(\"generated\") = 0 /\\ TLCGet(\"queue\") = 0 /\\ TLCGet(\"level\") = 0\nInit == x = 1\nNext == x' = x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&bfs_tla, &bfs_cfg, backend, &[]);
        let at = format!("AssumeBfsCounters {backend}: {v}");
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["distinct"], 1, "{at}");
        assert_eq!(v["stats"]["generated"], 2, "{at}");
    }

    // Under --simulate: config.aril is string "0", so comparing with integer 0 fails ASSUME
    // before Print runs (exit 10, no prints); diameter on main thread is 0 and aril = "0" passes
    let (aril_err_tla, aril_err_cfg) = write_spec(
        dir.path(),
        "AssumeSimArilErr",
        "---- MODULE AssumeSimArilErr ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME Print(TLCGet(\"config\").aril, TLCGet(\"config\").aril = 0)\nInit == x = 1\nNext == x' = x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&aril_err_tla, &aril_err_cfg, backend, &sim_args);
        let at = format!("AssumeSimArilErr {backend}: {v}");
        assert_eq!(code, Some(10), "{at}");
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], "assumption", "{at}");
        assert!(
            v["prints"].is_null() || v["prints"].as_array().is_some_and(Vec::is_empty),
            "Print must not fire when argument evaluation raises: {at}"
        );
    }

    let (sim_ok_tla, sim_ok_cfg) = write_spec(
        dir.path(),
        "AssumeSimArilOk",
        "---- MODULE AssumeSimArilOk ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCGet(\"diameter\") = 0 /\\ TLCGet(\"config\").aril = \"0\"\nInit == x = 1\nNext == x' = x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&sim_ok_tla, &sim_ok_cfg, backend, &sim_args);
        let at = format!("AssumeSimArilOk {backend}: {v}");
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
    }
}

#[test]
fn tlcget_stats_initial_counts_duplicate_init_emissions() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "StatsDupInit",
        "---- MODULE StatsDupInit ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 1 \\/ x = 1\nNext == x' = x\nPost == TLCGet(\"stats\").initial = 2\n====\n",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        let at = format!("StatsDupInit {backend}: {v}");
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["distinct"], 1, "{at}");
        assert_eq!(v["stats"]["generated"], 3, "{at}");
    }

    // ToString sees the fresh unnormalized record on one line. PrintT sorts by first use of each
    // name and wraps at TLC's 80-column Values.ppr width
    for (prior, expected_lines) in [
        (
            "",
            [
                "[ worker |-> 0,",
                "  duration |-> {},",
                "  generated |-> 2,",
                "  diameter |-> 1,",
                "  distinct |-> 1,",
                "  initial |-> 1,",
                "  queue |-> 0 ]",
            ],
        ),
        (
            r#"Prior == <<"queue", "distinct">>"#,
            [
                "[ queue |-> 0,",
                "  distinct |-> 1,",
                "  worker |-> 0,",
                "  duration |-> {},",
                "  generated |-> 2,",
                "  diameter |-> 1,",
                "  initial |-> 1 ]",
            ],
        ),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            "WholeStats",
            &format!(
                r#"---- MODULE WholeStats ----
EXTENDS TLC
VARIABLE x
Init == x = 1
Next == x' = x
Post == PrintT(ToString(TLCGet("stats"))) /\ PrintT(TLCGet("stats"))
{prior}
====
"#
            ),
            "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
        );
        for backend in ALL_BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(0), "{prior} {backend}: {v}");
            let prints = &v["postcondition"]["printed"];
            let seconds = prints[0]
                .as_str()
                .unwrap()
                .split_once("duration |-> ")
                .unwrap()
                .1
                .split_once(',')
                .unwrap()
                .0
                .parse::<u64>()
                .unwrap();
            let mut expected = vec![format!(
                r#""[queue |-> 0, distinct |-> 1, initial |-> 1, generated |-> 2, diameter |-> 1, duration |-> {seconds}, worker |-> 0]""#
            )];
            expected.extend(
                expected_lines
                    .iter()
                    .map(|line| line.replace("{}", &seconds.to_string())),
            );
            assert_eq!(
                prints,
                &serde_json::json!(expected),
                "{prior} {backend}: {v}"
            );
        }
    }
}

/// A plain check whose POSTCONDITION reads a statistic of TLC's simulator alone: TLC's exit
/// code, generated and distinct states, and the record its error shows
struct SimulatorOnly {
    tla: &'static str,
    cfg: &'static str,
    exit: i32,
    counts: (u64, u64),
    trace: &'static [i64],
    /// The record TLC prints, up to the seconds the run took
    record: &'static str,
}

const SIMULATOR_ONLY: [SimulatorOnly; 2] = [
    SimulatorOnly {
        tla: include_str!("../specs/tlc/SimWalkStats.tla"),
        cfg: include_str!("../specs/tlc/SimWalkStats.cfg"),
        exit: 11,
        counts: (3, 3),
        trace: &[0, 2],
        record: "[queue |-> 1, distinct |-> 3, initial |-> 1, generated |-> 3, diameter |-> 2, duration |-> ",
    },
    SimulatorOnly {
        tla: include_str!("../specs/tlc/SimWorkerActual.tla"),
        cfg: include_str!("../specs/tlc/SimWorkerActual.cfg"),
        exit: 10,
        counts: (2, 1),
        trace: &[],
        record: "[queue |-> 0, distinct |-> 1, initial |-> 1, generated |-> 2, diameter |-> 1, duration |-> ",
    },
];

#[test]
fn a_plain_check_has_no_simulator_statistics() {
    for case in &SIMULATOR_ONLY {
        let tla = case
            .tla
            .replace("MODULE SimWalkStats", "MODULE M")
            .replace("MODULE SimWorkerActual", "MODULE M");
        for (run, code, v) in check_every_run(&tla, case.cfg, &[], &["--threads", "1"]) {
            let at = format!("{run:?}: {v}");
            assert_eq!(code, Some(case.exit), "{at}");
            let totals = totals(&v);
            assert_eq!(totals["generated"], case.counts.0, "{at}");
            assert_eq!(totals["distinct"], case.counts.1, "{at}");
            let states: Vec<i64> = (v["trace"].as_array().into_iter().flatten())
                .filter_map(|s| s["vars"]["x"].as_i64())
                .collect();
            assert_eq!(states, case.trace, "{at}");
            assert_eq!(v["prints"], serde_json::json!([]), "{at}");
            let checked = &v["postcondition"]["checked"];
            assert_eq!(checked.as_array().map(Vec::len), Some(1), "{at}");
            assert_eq!(checked[0]["outcome"], "failed", "{at}");
            let message = checked[0]["message"].as_str().unwrap_or_default();
            let missing = "Attempted to select nonexistent field \"traces\" from the record";
            assert!(message.contains(missing), "{at}");
            let (_, rest) = message.split_once(case.record).expect(&at);
            let seconds = rest.trim_start_matches(|c: char| c.is_ascii_digit());
            assert!(
                seconds.len() < rest.len() && seconds.starts_with(", worker |-> 0]"),
                "{at}"
            );
        }
    }
}

/// Where a model reads the field, its definitions, the cfg lines for it, TLC's exit code and
/// its generated and distinct states
type Read = (
    &'static str,
    &'static str,
    &'static str,
    i32,
    Option<(u64, u64)>,
);

const READS: [Read; 6] = [
    ("an ASSUME", "ASSUME F", "", 10, None),
    (
        "Init",
        "Start == x = 0 /\\ F",
        "INIT Start\nNEXT Next\n",
        75,
        Some((0, 0)),
    ),
    (
        "Next",
        "Step == x < 2 /\\ x' = x + 1 /\\ (x < 1 \\/ F)",
        "INIT Init\nNEXT Step\n",
        75,
        Some((2, 2)),
    ),
    (
        "an INVARIANT",
        "Inv == x < 1 \\/ F",
        "INVARIANT Inv\n",
        76,
        Some((2, 2)),
    ),
    (
        "a CONSTRAINT",
        "Bound == x < 1 \\/ F",
        "CONSTRAINT Bound\n",
        75,
        Some((2, 1)),
    ),
    (
        "a POSTCONDITION",
        "Post == F",
        "POSTCONDITION Post\n",
        10,
        Some((3, 3)),
    ),
];

/// TLC's error for a field neither record has, or only the simulator's has, wherever it is
/// read. A forced JIT leaves the reads of the search itself to the interpreter
#[test]
fn a_field_tlcs_records_lack_is_its_error_everywhere() {
    let dir = tempfile::tempdir().expect("temp dir");
    for field in [
        "TLCGet(\"stats\").traces",
        "TLCGet(\"stats\").nope",
        "Stats.nope",
        "TLCGet(\"config\").depth",
        "Config.nope",
    ] {
        for (place, defs, cfg, exit, counts) in READS {
            let tla = format!(
                "---- MODULE Lacks ----\nEXTENDS Naturals, TLC\nVARIABLE x\nStats == TLCGet(\"stats\")\nConfig == TLCGet(\"config\")\nF == {field} = 0\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n{defs}\n====\n"
            );
            let steps = match cfg.contains("INIT") {
                true => "",
                false => "INIT Init\nNEXT Next\n",
            };
            let cfg = format!("{steps}{cfg}CHECK_DEADLOCK FALSE\n");
            let (tla, cfg) = write_spec(dir.path(), "Lacks", &tla, &cfg);
            for backend in ["interp", AUTO_COLD] {
                let (code, v) = check(&tla, &cfg, backend, &[]);
                let at = format!("{field} in {place} {backend}: {v}");
                assert_eq!(code, Some(exit), "{at}");
                let counted = (!totals(&v).is_null()).then(|| {
                    let totals = totals(&v);
                    (
                        totals["generated"].as_u64().unwrap_or_default(),
                        totals["distinct"].as_u64().unwrap_or_default(),
                    )
                });
                assert_eq!(counted, counts, "{at}");
                assert!(
                    v.to_string()
                        .contains("Attempted to select nonexistent field"),
                    "{at}"
                );
            }
        }
    }
}

/// A definition of `TLCGet("level")` is 0 while an ASSUME reads it and the state's own level
/// in the search, so startup's value is never kept for it
#[test]
fn a_definition_of_the_level_is_read_again_at_every_state() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "LevelDefinition",
        "---- MODULE LevelDefinition ----\nEXTENDS Naturals, TLC\nVARIABLE x\nLvl == TLCGet(\"level\")\nASSUME Lvl = 0\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == Lvl = x + 1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        let at = format!("{backend}: {v}");
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}");
            continue;
        }
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["stats"]["distinct"], 3, "{at}");
        assert_eq!(v["stats"]["generated"], 3, "{at}");
    }
}
