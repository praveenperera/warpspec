//! A compiled search checks the first distinct state beyond `--slots` before stopping.
//! The bound applies to the whole search, to a level with `--compact`, and to one
//! parent's successors with both `--compact` and `--spill`

use serde_json::{Value, json};

use crate::gen_error_class::EVERY_BACKEND;
use crate::support::{
    BACKENDS, Expect, Tlc, arg, assert_every_run, assert_report, check, check_fixture_with,
    stopped_counts, write_spec,
};

fn assert_full(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
    for field in [
        "stats",
        "stopped_bfs",
        "compiled_bfs",
        "violation",
        "trace",
        "runner",
    ] {
        assert!(v[field].is_null(), "{at}: {field}: {v}");
    }
}

#[test]
fn slots_fill_on_every_backend_alike() {
    let climb: Vec<_> = (0..=5).map(|x| json!({ "x": x })).collect();
    let fails = Tlc::Violated("Inv", &climb);
    assert_every_run("SlotsFull", &["--slots", "5"], &Expect::everywhere(fails));
    for backend in EVERY_BACKEND {
        let run = |slots| {
            check_fixture_with(
                "SlotsFull",
                &["--cpu-backend", backend, "--slots", slots].map(String::from),
            )
        };
        // x = 5 has no slot, but TLC counts it and stops on Inv
        let (code, v) = run("5");
        let v = assert_report(backend, code, v, &fails);
        assert_eq!(stopped_counts(&v), (6, 6, 6), "{backend}: {v}");
        // x = 3 passes Inv, so the search stops without expanding it
        let (code, v) = run("3");
        assert_full(backend, code, &v);
    }
    assert_every_run("SlotsFull", &["--slots", "6"], &Expect::everywhere(fails));
    // each level needs just one slot with a compact set
    let want = Expect {
        compact: fails,
        ..Expect::everywhere(Tlc::Stopped("capacity"))
    };
    assert_every_run("SlotsFull", &["--slots", "3"], &want);
}

/// The last successor is the first without a slot. TLC counts it as distinct, but
/// never enqueues it. A continued violation cannot complete an incomplete search
#[test]
fn the_last_successor_is_checked_before_the_table_stops_the_row() {
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().join("spill");
    let (tla, cfg) = write_spec(
        dir.path(),
        "Level",
        "---- MODULE Level ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' \\in 1..3\nInv == x # 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let trace = [json!({"x":0}), json!({"x":3})];
    for backend in BACKENDS {
        for storage in [
            &["--slots", "3"][..],
            &["--compact", "16", "--slots", "2"],
            &[
                "--compact",
                "16",
                "--slots",
                "2",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
            ],
        ] {
            let at = format!("{backend} {storage:?}");
            let mut flags: Vec<_> = storage.iter().copied().map(String::from).collect();
            let (code, v) = check(&tla, &cfg, backend, &flags);
            let v = assert_report(&at, code, v, &Tlc::Violated("Inv", &trace));
            assert_eq!(stopped_counts(&v), (4, 4, 2), "{at}: {v}");
            flags.push("--continue".into());
            let (code, v) = check(&tla, &cfg, backend, &flags);
            assert_full(&at, code, &v);
        }
    }
}

/// Init checks its last distinct state before reporting a slot shortage
#[test]
fn the_initial_state_beyond_the_limit_can_fail() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitialSlots",
        "---- MODULE InitialSlots ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 1..3\nNext == UNCHANGED x\nInv == x # 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in EVERY_BACKEND {
        let (code, v) = check(&tla, &cfg, backend, &["--slots".into(), "2".into()]);
        assert_report(backend, code, v, &Tlc::Violated("Inv", &[json!({"x":3})]));
    }
}
