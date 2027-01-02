//! `TLCGet` counter and config semantics across BFS, `--dfid`, and `--simulate`, and
//! `TLCGet("stats").initial` counting generated (not deduplicated) initial states

use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, check, write_spec};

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
