//! End-to-end backend parity for typed compiled `TrapReason` stops across JIT, rustc, and
//! automatic interpreter fallback

#[path = "support/harness.rs"]
mod harness;

use std::process::{Command, Output};
use tempfile::TempDir;
use warpspec_abi::TrapReason;

use harness::json;

fn write_case(dir: &TempDir, name: &str, body: &str, cfg: &str) -> (String, String) {
    let tla = dir.path().join(format!("{name}.tla"));
    let cfg_path = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&tla, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    std::fs::write(&cfg_path, cfg).unwrap();
    (tla.display().to_string(), cfg_path.display().to_string())
}

fn run_check(tla: &str, cfg: &str, cpu_backend: &str, extra: &[&str]) -> Output {
    Command::new(harness::program(cpu_backend))
        .args([
            "check",
            tla,
            cfg,
            "--json",
            "--no-cache",
            "--cpu-backend",
            cpu_backend,
        ])
        .args(extra)
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_TIER0", "off")
        .output()
        .expect("run warpspec check")
}

#[test]
fn encoding_trap_reports_encoding_overflow_on_jit_and_rustc_and_falls_back_in_auto() {
    let dir = TempDir::new().unwrap();
    let (tla, cfg) = write_case(
        &dir,
        "TrapCapacityNext",
        "EXTENDS Integers\n\
         VARIABLE x\n\
         Init == x = 1\n\
         Next == x' = IF x = 1 THEN x + 2147483647 ELSE 1",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );

    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run_check(&tla, &cfg, backend, &[]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{backend}: {v}");
        assert_eq!(v["error"]["cause"]["kind"], "limit", "{backend}: {v}");
        assert_eq!(v["error"]["cause"]["at"], "capacity", "{backend}: {v}");
        assert_eq!(
            v["error"]["cause"]["detail"],
            TrapReason::Capacity.description(),
            "{backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            msg.contains(TrapReason::Capacity.description()),
            "{backend}: {msg}"
        );
    }

    let auto = run_check(&tla, &cfg, "auto", &[]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 2, "{v}");
}

#[test]
fn non_encoding_traps_do_not_claim_encoding_overflow_on_jit_or_rustc() {
    let dir = TempDir::new().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // Unsupported trap inside Next
    let (unsup_tla, unsup_cfg) = write_case(
        &dir,
        "TrapUnsupportedNext",
        "EXTENDS Integers\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {1}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} /\\ (x < 5 \\/ \\E f \\in [s -> s] : f[1] = 1)",
        cfg,
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run_check(&unsup_tla, &unsup_cfg, backend, &[]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding trap blamed encoding: {backend}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::Unsupported.description()),
            "{backend}: {msg}"
        );
    }
    let auto = run_check(&unsup_tla, &unsup_cfg, "auto", &[]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 7, "{v}");

    // SetCharge trap inside Next
    let (charge_tla, charge_cfg) = write_case(
        &dir,
        "TrapSetChargeNext",
        "EXTENDS Integers, FiniteSets\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} /\\ (x < 5 \\/ Cardinality((SUBSET s) \\cup {{9}}) > 1)",
        cfg,
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run_check(&charge_tla, &charge_cfg, backend, &["--max-set-size", "33"]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding trap blamed encoding: {backend}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::SetCharge.description()),
            "{backend}: {msg}"
        );
    }
    let auto = run_check(&charge_tla, &charge_cfg, "auto", &["--max-set-size", "33"]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 7, "{v}");

    // SetOrder trap inside Next (depends on TLC's set iteration order)
    let (order_tla, order_cfg) = write_case(
        &dir,
        "TrapSetOrderNext",
        "EXTENDS Integers, Sequences\n\
         CONSTANT m\n\
         VARIABLE v\n\
         Init == v = 0\n\
         Next == v' = 1 - v /\\ (v = 0 \\/ \
         (LET f == [i \\in SUBSET {1}, j \\in {1} |-> 0] \
          IN (\\E n \\in {f, m, <<1>>} : TRUE) /\\ f[<<{}, 1, 2>>] = 0))",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n",
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run_check(&order_tla, &order_cfg, backend, &[]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding trap blamed encoding: {backend}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::SetOrder.description()),
            "{backend}: {msg}"
        );
    }
}

#[test]
fn a_stop_names_its_check_only_where_the_model_has_no_other_for_it() {
    let dir = TempDir::new().unwrap();
    const CHECK: &str = "integer exceeds the canonical width";
    let capacity = TrapReason::Capacity.description();
    let (tla, cfg) = write_case(
        &dir,
        "TrapPlace",
        "EXTENDS Integers\n\
         VARIABLES x, s\n\
         Init == x = 1 /\\ s = {1}\n\
         Next == \\E y \\in s : x' = (IF x = 1 THEN x + 2147483647 ELSE y) /\\ s' = s \\cup {2}",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        // a search that goes on after a violation keeps each state's successors in a batch, and
        // a full batch stops the run too, which is no check of the spec
        for (extra, place) in [
            (&[][..], format!("{capacity}: {CHECK}")),
            (&["--continue"], format!("{capacity}, possibly {CHECK}")),
        ] {
            let out = run_check(&tla, &cfg, backend, extra);
            assert_eq!(out.status.code(), Some(1), "{backend} {extra:?}: {out:?}");
            let v = json(&out);
            assert_eq!(v["result"], "stopped", "{backend} {extra:?}: {v}");
            let msg = v["error"]["message"].as_str().unwrap();
            assert!(msg.contains(&place), "{backend} {extra:?}: {msg}");
        }
    }
}

#[test]
fn a_value_that_does_not_fit_is_named_with_its_limit() {
    let dir = TempDir::new().unwrap();
    let cache = dir.path().join("cache");
    let (tla, cfg) = write_case(
        &dir,
        "Misfit",
        "EXTENDS Integers, Sequences\n\
         VARIABLES q, r\n\
         Init == q = <<>> /\\ r = <<>>\n\
         Next == q' = q /\\ r' = Append(r, 2)",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    // the second run reads the names from the cached image
    for run in ["cold", "cached"] {
        let out = run_check_cached(&tla, &cfg, "jit", &cache, &[]);
        assert_eq!(out.status.code(), Some(1), "{run}: {out:?}");
        let v = json(&out);
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{run}: {v}");
        let cause = &v["error"]["cause"];
        assert_eq!(cause["kind"], "seq_len", "{run}: {v}");
        assert_eq!(cause["at"], "r", "{run}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        let named = format!(": a sequence in r ({})", cause["detail"].as_str().unwrap());
        assert!(msg.contains(&named), "{run}: {msg}");
    }
}

/// Every kind of value that can outgrow its room, with the cause a stop gives
#[test]
fn each_value_that_outgrows_its_room_is_named() {
    let dir = TempDir::new().unwrap();
    for (name, body, kind, at) in [
        (
            "SeqAppend",
            "VARIABLE q\nInit == q = <<>>\nNext == q' = Append(q, Len(q))",
            "seq_len",
            "Append",
        ),
        (
            "SeqAppendTwo",
            "VARIABLES q, r\n\
             Init == q = <<>> /\\ r = <<>>\n\
             Next == (q' = Append(q, 1) /\\ r' = r) \\/ (r' = Append(r, 2) /\\ q' = q)",
            "seq_len",
            "q",
        ),
        (
            "SeqConcat",
            "VARIABLE q\nInit == q = <<1>>\nNext == q' = q \\o q",
            "seq_len",
            "\\o",
        ),
        (
            "SeqInRec",
            "VARIABLE r\n\
             Init == r = [log |-> <<>>, n |-> 0]\n\
             Next == r' = [r EXCEPT !.log = Append(@, 3)]",
            "seq_len",
            "r",
        ),
        (
            "SeqFun",
            "VARIABLE f\n\
             Init == f = [i \\in 1..2 |-> <<>>]\n\
             Next == \\E i \\in 1..2 : f' = [f EXCEPT ![i] = Append(@, i)]",
            "seq_len",
            "Append",
        ),
        // one action updates either entry, so it stores the whole function
        (
            "SeqFunLengths",
            "VARIABLE f\n\
             Init == f = [i \\in 1..2 |-> <<>>]\n\
             Next == \\E i \\in 1..2 : f' = [f EXCEPT ![i] = Append(@, Len(@))]",
            "seq_len",
            "Append",
        ),
        (
            "RecFunLengths",
            "VARIABLE f\n\
             Init == f = [i \\in 1..2 |-> [n |-> 0, q |-> <<>>]]\n\
             Next == \\E i \\in 1..2 : f' = [f EXCEPT ![i].q = Append(@, Len(@))]",
            "seq_len",
            "Append",
        ),
        (
            "IntInRecFun",
            "VARIABLE f\n\
             Init == f = [i \\in 1..2 |-> [n |-> 0, q |-> <<>>]]\n\
             Next == \\E i \\in 1..2 : f' = [f EXCEPT ![i] = [n |-> @.n * 2 + 1, q |-> @.q]]",
            "int",
            "f",
        ),
        (
            "IntInSeq",
            "VARIABLE q\n\
             Init == q = <<[a |-> 0, b |-> 0]>>\n\
             Next == q' = [q EXCEPT ![1] = [a |-> @.a * 2 + 1, b |-> 1 - @.b]]",
            "int",
            "q",
        ),
        (
            "SetGrow",
            "VARIABLES s, n\n\
             Init == s = {} /\\ n = 0\n\
             Next == n' = n + 1 /\\ s' = s \\cup {n * 1000}",
            "value",
            "s",
        ),
        (
            "SeqBig",
            "VARIABLES q, n\n\
             Init == q = <<>> /\\ n = 1\n\
             Next == n' = n * 7 /\\ q' = Append(q, n % 5)",
            "int",
            "n",
        ),
        // n has the room its remainder proves, so the sequence is the first to outgrow its own.
        // v0.4.0 proved no bound here and stopped on n
        (
            "SeqOfBounded",
            "VARIABLES q, n\n\
             Init == q = <<>> /\\ n = 1\n\
             Next == n' = (n * 7) % 1000003 /\\ q' = Append(q, n)",
            "seq_len",
            "Append",
        ),
        // either arm of a choice makes the value the variable stores
        (
            "SeqChosen",
            "VARIABLE q\n\
             Init == q = <<>>\n\
             Next == q' = IF Len(q) % 2 = 0 THEN Append(q, Len(q)) ELSE Append(q, 0)",
            "seq_len",
            "Append",
        ),
        (
            "SeqChosenInRec",
            "VARIABLE r\n\
             Init == r = [log |-> <<>>, n |-> 0]\n\
             Next == r' = [log |-> IF Len(r.log) % 2 = 0 THEN Append(r.log, Len(r.log))\n\
             \x20                 ELSE Append(r.log, 0), n |-> 1]",
            "seq_len",
            "Append",
        ),
        (
            "IntInRec",
            "VARIABLE r\n\
             Init == r = [a |-> 1, n |-> TRUE]\n\
             Next == r' = [r EXCEPT !.a = @ + 1]",
            "int",
            "r",
        ),
    ] {
        let (tla, cfg) = write_case(
            &dir,
            name,
            &format!("EXTENDS Integers, Sequences\n{body}"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let out = run_check(&tla, &cfg, "jit", &["--seq-words", "1", "--no-auto-widen"]);
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let v = json(&out);
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{name}: {v}");
        let cause = &v["error"]["cause"];
        assert_eq!(cause["kind"], kind, "{name}: {v}");
        assert_eq!(cause["at"], at, "{name}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        let limit = format!(" {at} ({})", cause["detail"].as_str().unwrap());
        assert!(msg.contains(&limit), "{name}: {msg}");
    }
}

fn run_check_cached(
    tla: &str,
    cfg: &str,
    cpu_backend: &str,
    cache_dir: &std::path::Path,
    extra: &[&str],
) -> Output {
    Command::new(harness::program(cpu_backend))
        .args([
            "check",
            tla,
            cfg,
            "--json",
            "--cache-dir",
            cache_dir.to_str().expect("UTF-8 cache dir"),
            "--cpu-backend",
            cpu_backend,
        ])
        .args(extra)
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_TIER0", "off")
        .output()
        .expect("run warpspec check")
}

#[test]
fn invariant_traps_preserve_reason_in_bfs_dfid_compact_and_spill() {
    let dir = TempDir::new().unwrap();
    let cache = dir.path().join("cache");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let assert_inv_trap = |name: &str,
                           tla: &str,
                           cfg_path: &str,
                           base_args: &[&str],
                           want_reason: &str,
                           trap: TrapReason| {
        let spill = dir.path().join(format!("spill-{name}"));
        let spill_s = spill.to_str().expect("UTF-8 spill path").to_owned();
        let mode_args: [(&str, Vec<&str>); 4] = [
            ("bfs", base_args.to_vec()),
            ("dfid", [base_args, &["--dfid", "10"]].concat()),
            ("compact", [base_args, &["--compact", "16"]].concat()),
            (
                "spill",
                [
                    base_args,
                    &["--compact", "16", "--spill", &spill_s, "--spill-ram", "0"],
                ]
                .concat(),
            ),
        ];

        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            for (mode, extra) in &mode_args {
                if *mode == "spill" {
                    let _ = std::fs::remove_dir_all(&spill);
                }
                let out = run_check_cached(tla, cfg_path, backend, &cache, extra);
                assert_eq!(
                    out.status.code(),
                    Some(1),
                    "{name} {backend} {mode}: {out:?}"
                );
                let v = json(&out);
                assert_eq!(v["result"], "stopped", "{name} {backend} {mode}: {v}");
                assert_eq!(v["error"]["kind"], "runner", "{name} {backend} {mode}: {v}");
                assert_eq!(
                    v["error"]["reason"], want_reason,
                    "{name} {backend} {mode}: {v}"
                );
                assert!(
                    v["stats"].is_null() && v["trace"].is_null(),
                    "{name} {backend} {mode}: stopped report must carry no answer: {v}"
                );
                let msg = v["error"]["message"].as_str().unwrap();
                assert!(
                    !msg.contains("left the"),
                    "non-encoding invariant trap blamed encoding: {name} {backend} {mode}: {msg}"
                );
                assert!(
                    msg.contains(trap.description()),
                    "{name} {backend} {mode}: {msg}"
                );
            }
        }

        // auto falls back to the interpreter and matches TLC (7 distinct, 7 generated, depth 7)
        let auto = run_check_cached(tla, cfg_path, "auto", &cache, base_args);
        assert!(auto.status.success(), "{name} auto: {auto:?}");
        let v = json(&auto);
        assert_eq!(v["result"], "ok", "{name} auto: {v}");
        assert_eq!(v["stats"]["distinct"], 7, "{name} auto: {v}");
        assert_eq!(v["stats"]["generated"], 7, "{name} auto: {v}");
        assert_eq!(v["stats"]["depth"], 7, "{name} auto: {v}");
    };

    // SetCharge trap inside INVARIANT
    let (charge_tla, charge_cfg) = write_case(
        &dir,
        "TrapSetChargeInv",
        "EXTENDS Integers, FiniteSets\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x}\n\
         Inv == x # 5 \\/ Cardinality((SUBSET s) \\cup {{9}}) > 1",
        cfg,
    );
    assert_inv_trap(
        "TrapSetChargeInv",
        &charge_tla,
        &charge_cfg,
        &["--max-set-size", "33"],
        "unsettled",
        TrapReason::SetCharge,
    );

    // Unsupported trap inside INVARIANT
    let (unsup_tla, unsup_cfg) = write_case(
        &dir,
        "TrapUnsupportedInv",
        "EXTENDS Integers\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {1}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x}\n\
         Inv == x < 5 \\/ (\\E f \\in [s -> s] : f[1] = 1)",
        cfg,
    );
    assert_inv_trap(
        "TrapUnsupportedInv",
        &unsup_tla,
        &unsup_cfg,
        &[],
        "unsupported",
        TrapReason::Unsupported,
    );
}

#[test]
fn simulate_set_charge_trap_reports_unsettled() {
    let dir = TempDir::new().unwrap();
    let (charge_tla, charge_cfg) = write_case(
        &dir,
        "TrapSetChargeSim",
        "EXTENDS Integers, FiniteSets\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} /\\ (x < 5 \\/ Cardinality((SUBSET s) \\cup {{9}}) > 1)",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let out = run_check(
        &charge_tla,
        &charge_cfg,
        "jit",
        &[
            "--max-set-size",
            "33",
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "10",
            "--seed",
            "1",
        ],
    );
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let v = json(&out);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "runner", "{v}");
    assert_eq!(v["error"]["reason"], "unsettled", "{v}");
    let msg = v["error"]["message"].as_str().unwrap();
    assert!(
        !msg.contains("left the"),
        "simulation SetCharge trap blamed encoding: {msg}"
    );
    assert!(msg.contains(TrapReason::SetCharge.description()), "{msg}");
}
