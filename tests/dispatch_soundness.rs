#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, warpspec};
use serde_json::{Value, json};
use std::{fs, path::Path};

fn check(dir: &Path, body: &str, cfg: &str, cpu: &str, options: &[&str], exit: i32) -> Value {
    fs::write(
        dir.join("M.tla"),
        format!("---- MODULE M ----\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(dir.join("M.cfg"), format!("INIT Init\nNEXT Next\n{cfg}\n")).unwrap();
    let out = warpspec(&[
        "check",
        "M.tla",
        "--cpu",
        "--cpu-backend",
        cpu,
        "--threads",
        "1",
        "--json",
    ])
    .current_dir(dir)
    .args(options)
    .output()
    .unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{cpu} {options:?}: {v}");
    if exit == 1 {
        assert_eq!(v["result"], "stopped", "{v}");
        assert_ne!(v["cpu_backend"], "interp", "{v}");
        for field in ["stats", "trace", "violation", "simulation"] {
            assert!(v[field].is_null(), "{field}: {v}");
        }
    }
    v
}

#[test]
fn initial_errors_before_a_search_name_no_backend() {
    let dir = tempfile::tempdir().unwrap();
    for (body, cfg, total) in [
        (
            r#"EXTENDS TLC
VARIABLE x
Init == x = 0 /\ Assert(FALSE, "bad")
Next == UNCHANGED x"#,
            "",
            0,
        ),
        (
            r#"EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
ASSUME TLCSet(1, 1)
Left == IF TLCSet(1, x) THEN {} ELSE {}
Right == IF TLCGet(1) = x THEN Nat ELSE {"a"}
Inv == "a" \in (Left \cup Right)"#,
            "INVARIANT Inv",
            1,
        ),
    ] {
        for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
            for flags in [&[][..], &["--compact", "32", "--skip-liveness"]] {
                let v = check(dir.path(), body, cfg, cpu, flags, 75);
                assert_eq!(v["result"], "error");
                assert!(v["cpu_backend"].is_null(), "{v}");
                assert_eq!(counts(&v), (total, total, total));
                assert!(v["tier0"].is_null(), "{v}");
            }
        }
        for cpu in ["auto", "interp"] {
            let v = check(dir.path(), body, cfg, cpu, &[], 75);
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(v["result"], "error");
            assert_eq!(counts(&v), (total, total, total));
            assert!(v["trace"].is_null(), "{v}");
        }
    }
}

#[test]
fn a_lazy_function_only_fails_when_init_selects_the_bad_variant() {
    let dir = tempfile::tempdir().unwrap();
    let body = r#"EXTENDS Naturals, Sequences, TLC
VARIABLE x
Variant(tag, val) == [t \in {tag} |-> val]
Get(tag, v, d) == IF tag \in DOMAIN v THEN v[tag] ELSE d
V == Get("A", Variant("B", CASE FALSE -> <<0>>), <<1,2,3>>)
Init == x = LET r[t \in {V}] == Len(t) IN r[<<1,2,3>>]
Next == UNCHANGED x"#;
    let error = body.replace(r#"Get("A""#, r#"Get("B""#);
    for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
        let v = check(dir.path(), body, "", cpu, &[], 0);
        assert_eq!(v["cpu_backend"], cpu);
        assert_eq!(counts(&v), (1, 2, 1));
        let v = check(dir.path(), &error, "", cpu, &[], 75);
        assert_eq!(v["result"], "error");
        assert_eq!(v["error"]["kind"], "init_evaluation");
        assert_eq!(counts(&v), (0, 0, 0));
        assert!(v["cpu_backend"].is_null() && v["trace"].is_null(), "{v}");
    }
}

const STRINGS: &str = r#"EXTENDS Naturals, Sequences, SequencesExt, TLC
VARIABLE x
Init == x = "z" \o "1"
Next == x' = "a" \o "1"
Order(s) == SetToSeq({s \o "1", "z" \o "1"})"#;

#[test]
fn postconditions_use_the_search_string_order_or_stop_before_printing() {
    let dir = tempfile::tempdir().unwrap();
    let body = format!("{STRINGS}\nPost == PrintT(<<TLCGet(\"config\").mode, Order(\"a\")>>)");
    let cfg = "POSTCONDITION Post";
    for (mode, name) in [
        (&[][..], "bfs"),
        (
            &[
                "--simulate",
                "--num-traces",
                "1",
                "--depth",
                "3",
                "--seed",
                "1",
            ],
            "simulate",
        ),
    ] {
        for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
            let v = check(dir.path(), &body, cfg, cpu, mode, 1);
            assert_eq!(v["error"]["reason"], "unsupported", "{v}");
            assert!(v["postcondition"].is_null(), "{v}");
            assert_eq!(v["prints"], json!([]));
        }
        for cpu in ["auto", AUTO_COLD, "interp"] {
            let v = check(dir.path(), &body, cfg, cpu, mode, 0);
            assert_eq!(v["cpu_backend"], "interp");
            if mode.is_empty() {
                assert_eq!(counts(&v), (2, 3, 2));
            }
            assert_eq!(
                v["postcondition"]["printed"],
                json!([format!(r#"<<"{name}", <<"z1", "a1">>>>"#)])
            );
        }
        let out = warpspec(&["check", "M.tla", "--threads", "1", "--json"])
            .current_dir(dir.path())
            .args(mode)
            .output()
            .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["cpu_backend"], "interp");
        assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{v}");
        assert_eq!(
            v["gpu_ineligible"]["blockers"][0]["kind"], "unsupported_construct",
            "{v}"
        );
        assert_eq!(
            v["postcondition"]["printed"],
            json!([format!(r#"<<"{name}", <<"z1", "a1">>>>"#)])
        );
    }
    for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
        let numeric = format!("{STRINGS}\nPost == TLCGet(\"distinct\") = 2 /\\ PrintT(2)");
        let v = check(dir.path(), &numeric, cfg, cpu, &[], 1);
        assert_eq!(v["error"]["reason"], "unsupported");
        let single = numeric.replace(r#""z" \o "1""#, r#""z1""#);
        let v = check(dir.path(), &single, cfg, cpu, &[], 0);
        assert_eq!(v["cpu_backend"], cpu);
        assert_eq!(counts(&v), (2, 3, 2));
        assert_eq!(v["postcondition"]["printed"], json!(["2"]));
    }
}

#[test]
fn both_alias_and_plain_trace_keep_strings_from_other_branches_in_order() {
    let body = r#"EXTENDS Naturals, Sequences, SequencesExt, TLC
VARIABLES n, x, s
Init == n \in {1, 2} /\ x = "q" /\ s = {}
Off == n = 1 /\ n' = 3 /\ x' = "a" \o "1" /\ s' = {}
On == n = 2 /\ n' = 4 /\ x' = "z" \o "1" /\ s' = {"z" \o "1", "a" \o "1"}
Next == Off \/ On
Inv == n # 4
Row == [x |-> x, str |-> ToString(s)]"#;
    for (alias, first, last) in [
        (
            "ALIAS Row",
            json!({"x":"q", "str":"{}"}),
            json!({"x":"z1", "str":r#"{"a1", "z1"}"#}),
        ),
        (
            "",
            json!({"n":2,"s":[],"x":"q"}),
            json!({"n":4,"s":["a1","z1"],"x":"z1"}),
        ),
    ] {
        let cfg = format!("INVARIANT Inv\nCHECK_DEADLOCK FALSE\n{alias}");
        check_search_string_trace(body, &cfg, first, last);
    }
}

fn check_search_string_trace(body: &str, cfg: &str, first: Value, last: Value) {
    let dir = tempfile::tempdir().unwrap();
    let verify = |v: &Value| {
        assert_eq!(v["cpu_backend"], "interp", "{v}");
        assert_eq!(v["violation"]["property"], "Inv");
        assert_eq!(v["trace"].as_array().unwrap().len(), 2);
        assert_eq!(v["trace"][0]["vars"], first);
        assert_eq!(v["trace"][1]["vars"], last);
    };
    for flags in [
        &[][..],
        &[
            "--simulate",
            "--num-traces",
            "10",
            "--depth",
            "5",
            "--seed",
            "1",
        ],
    ] {
        for cpu in ["auto", "interp"] {
            let v = check(dir.path(), body, cfg, cpu, flags, 12);
            verify(&v);
            if flags.is_empty() {
                assert_eq!(counts(&v), (4, 4, 2));
            } else {
                assert_eq!(v["simulation"]["init"], 2);
                assert_eq!(v["simulation"]["failing_trace"], 2);
            }
        }
        for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
            let v = check(dir.path(), body, cfg, cpu, flags, 1);
            assert_eq!(v["error"]["reason"], "unsupported", "{v}");
            assert!(v["cpu_backend"].is_null() && v["model"].is_null(), "{v}");
        }
        let out = warpspec(&["check", "M.tla", "--gpu", "--json"])
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(dir.path())
            .args(flags)
            .output()
            .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["result"], "stopped");
        assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
        assert_eq!(v["error"]["kind"], "generation", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert_eq!(
            v["gpu_ineligible"]["blockers"][0]["kind"], "unsupported_construct",
            "{v}"
        );
        for field in [
            "model",
            "device",
            "stats",
            "trace",
            "simulation",
            "violation",
        ] {
            assert!(v[field].is_null(), "{field}: {v}");
        }
    }
    let v = check(dir.path(), body, cfg, "auto", &["--compact", "32"], 1);
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    assert!(v["cpu_backend"].is_null());
    let out = warpspec(&[
        "check",
        "M.tla",
        "--cpu",
        "--cpu-backend",
        AUTO_COLD,
        "--threads",
        "1",
        "--json",
    ])
    .env("WARPSPEC_TIER0_MAX_STATES", "1")
    .env("WARPSPEC_NO_GPU", "1")
    .current_dir(dir.path())
    .output()
    .unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    verify(&v);
    assert_eq!(counts(&v), (4, 4, 2));
}

#[test]
fn collections_from_local_and_higher_order_calls_keep_search_order() {
    for on in [
        r#"On == n = 2 /\ n' = 4 /\ x' = "z" \o "1" /\ s' = LET f(a) == a \o "1" IN {f("z"), f("a")}"#,
        r#"Mk(a) == a \o "1"
Pair(Op(_)) == {Op("z"), Op("a")}
On == n = 2 /\ n' = 4 /\ x' = Mk("z") /\ s' = Pair(Mk)"#,
    ] {
        let body = format!(
            r#"EXTENDS Naturals, Sequences
VARIABLES n, x, s
Init == n \in {{1, 2}} /\ x = "q" /\ s = {{}}
Off == n = 1 /\ n' = 3 /\ x' = "a" \o "1" /\ s' = {{}}
{on}
Next == Off \/ On
Inv == n # 4"#
        );
        check_search_string_trace(
            &body,
            "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
            json!({"n":2, "x":"q", "s":[]}),
            json!({"n":4, "x":"z1", "s":["a1","z1"]}),
        );
    }
}

#[test]
fn a_set_decoded_in_an_alias_uses_the_search_string_order() {
    check_search_string_trace(
        r#"EXTENDS Naturals, Sequences, CBOR
VARIABLES n, x
Init == n \in {1, 2} /\ x = "q"
Off == n = 1 /\ n' = 3 /\ x' = "a" \o "1"
On == n = 2 /\ n' = 4 /\ x' = "z" \o "1"
Next == Off \/ On
Inv == n # 4
Row == [x |-> x, s |-> FromCBOR(<<217, 1, 2, 130, 98, 122, 49, 98, 97, 49>>)]"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE\nALIAS Row",
        json!({"x":"q", "s":["a1","z1"]}),
        json!({"x":"z1", "s":["a1","z1"]}),
    );
}

#[test]
fn integer_queue_updates_keep_the_compiled_trace() {
    let dir = tempfile::tempdir().unwrap();
    let body = r"EXTENDS Naturals, Sequences
CONSTANT P
VARIABLES q, n
Init == q = [p \in P |-> <<>>] /\ n = 0
Send(p) == n < 4 /\ q' = [q EXCEPT ![p] = Append(@, n)] /\ n' = n + 1
Recv(p) == q[p] # <<>> /\ q' = [q EXCEPT ![p] = Tail(@)] /\ n' = n
Next == \E p \in P : Send(p) \/ Recv(p)
Inv == \E p \in P : Len(q[p]) < 2
Row == [q |-> q, lens |-> [p \in P |-> Len(q[p])]]";
    let cfg = "CONSTANT P = {1, 2}\nINVARIANT Inv\nALIAS Row\nCHECK_DEADLOCK FALSE";
    let spill = dir.path().join("spill");
    for (cpu, flags) in crate::harness::active_rows(
        [
            ("jit", &[][..]),
            ("rustc", &[]),
            ("auto", &["--compact", "32"]),
            ("auto", &["--spill", spill.to_str().unwrap()]),
            ("auto", &[]),
        ],
        |row| row.0,
    ) {
        let v = check(dir.path(), body, cfg, cpu, flags, 12);
        assert_eq!(v["cpu_backend"], if cpu == "auto" { "jit" } else { cpu });
        assert_eq!(v["violation"]["property"], "Inv");
        assert_eq!(counts(&v), (27, 34, 5));
        let rows: Vec<_> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| &s["vars"])
            .collect();
        assert_eq!(
            json!(rows),
            json!([
                {"q":[[],[]],"lens":[0,0]},
                {"q":[[0],[]],"lens":[1,0]},
                {"q":[[0,1],[]],"lens":[2,0]},
                {"q":[[0,1],[2]],"lens":[2,1]},
                {"q":[[0,1],[2,3]],"lens":[2,2]},
            ])
        );
    }
}

#[test]
fn an_unrelated_status_string_does_not_turn_a_queue_into_a_string() {
    let dir = tempfile::tempdir().unwrap();
    let body = r#"EXTENDS Naturals, Sequences
VARIABLES q, status
Init == q = <<1, 2, 3>> /\ status = "ready"
Next == q' = Tail(q) /\ UNCHANGED status
Inv == Len(q) > 1
Row == [q |-> q, values |-> {q[i] : i \in DOMAIN q}]"#;
    let sliced = body.replace("Tail(q)", r"SubSeq(q, 2, Len(q)) \o <<>>");
    for (cpu, model) in [("jit", body), ("auto", body), ("jit", sliced.as_str())] {
        let v = check(
            dir.path(),
            model,
            "INVARIANT Inv\nALIAS Row\nCHECK_DEADLOCK FALSE",
            cpu,
            &[],
            12,
        );
        assert_eq!(v["cpu_backend"], "jit");
        assert_eq!(counts(&v), (3, 3, 3));
        assert_eq!(v["trace"][2]["vars"], json!({"q":[3], "values":[3]}));
    }
}

#[test]
fn aliases_cannot_reconstruct_string_ranks_from_a_partial_trace() {
    let dir = tempfile::tempdir().unwrap();
    let body = format!(
        "{STRINGS}\nInv == x = \"z\" \\o \"1\"\nRow == [x |-> x, ordered |-> Order(\"a\")]"
    );
    let cfg = "INVARIANT Inv\nALIAS Row";
    for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
        let v = check(dir.path(), &body, cfg, cpu, &[], 1);
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    }
    let v = check(dir.path(), &body, cfg, "auto", &[], 12);
    assert_eq!(v["cpu_backend"], "interp");
    assert_eq!(v["violation"]["property"], "Inv");
    assert_eq!(counts(&v), (2, 2, 2));
    assert_eq!(v["trace"].as_array().unwrap().len(), 2);
    for (i, x) in ["z1", "a1"].into_iter().enumerate() {
        assert_eq!(
            v["trace"][i]["vars"],
            json!({"x": x, "ordered": ["z1", "a1"]})
        );
    }
}

/// Nothing proves a bound of these variables, so a value outgrows the room a flag or a default
/// gives it. The default check goes on to the interpreter, whoever chose the room, and only a
/// forced engine or compiled storage stops. TLC reaches each violation and each total
#[test]
fn automatic_search_leaves_a_layout_that_an_open_bound_outgrows() {
    for (body, cfg, flag, exit, totals) in [
        (
            r"EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == x + y < 81 /\ x' = y /\ y' = x + 2",
            "CHECK_DEADLOCK FALSE",
            ["--int-bits", "1"],
            0,
            (41, 41, 41),
        ),
        (
            r"EXTENDS Naturals, Sequences
VARIABLES s, t
Init == s = <<>> /\ t = <<>>
Next == s' = Append(t, Len(s) % 4) /\ t' = Append(s, 3)
Inv == Len(s) # 40",
            "INVARIANT Inv",
            ["--seq-words", "1"],
            12,
            (41, 41, 41),
        ),
        (
            r"EXTENDS Naturals
VARIABLE s
Init == s = {}
Next == \E i \in 0..19 : (\A j \in s : j < i * 500) /\ (\A k \in 0..19 : k < i => k * 500 \in s)
        /\ s' = s \cup {i * 500}
TypeOK == s \subseteq 0..9999
Inv == 19 * 500 \notin s",
            "INVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE",
            ["--set-cap", "1"],
            12,
            (21, 21, 21),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spill = dir.path().join("spill");
        let default_room = if flag[0] == "--seq-words" {
            &flag[..]
        } else {
            &[]
        };
        for (cpu, flags) in [
            (AUTO_COLD, &[][..]),
            ("auto", &[]),
            (AUTO_COLD, &flag),
            ("auto", &flag),
        ] {
            let flags = [&["--no-auto-widen"][..], flags].concat();
            let v = check(dir.path(), body, cfg, cpu, &flags, exit);
            assert_eq!(v["cpu_backend"], "interp", "{v}");
            assert_eq!(counts(&v), totals, "{v}");
        }
<<<<<<< 8a7564f476a9cb68fcb3bd866ccadc7956451f6e
        for (cpu, flags) in crate::harness::active_rows(
            [
                ("jit", &[][..]),
                ("rustc", &[]),
                ("auto", &["--compact", "32"]),
                ("auto", &["--spill", spill.to_str().unwrap()]),
                ("auto", &[flag, "1"]),
                (AUTO_COLD, &[flag, "1"]),
            ],
            |row| row.0,
        ) {
||||||| 7e32ce302
        for (cpu, flags) in [
            ("jit", &[][..]),
            ("rustc", &[]),
            ("auto", &["--compact", "32"]),
            ("auto", &["--spill", spill.to_str().unwrap()]),
            ("auto", &[flag, "1"]),
            (AUTO_COLD, &[flag, "1"]),
        ] {
=======
        for (cpu, flags) in [
            ("jit", default_room),
            ("rustc", default_room),
            ("jit", &flag),
            ("auto", &["--compact", "32", flag[0], flag[1]]),
            (
                "auto",
                &["--spill", spill.to_str().unwrap(), flag[0], flag[1]],
            ),
        ] {
>>>>>>> 91f62232cf46e4e0d27d8b655573aaa8b28a7d88
            let flags = [&["--no-auto-widen"][..], flags].concat();
            let v = check(dir.path(), body, cfg, cpu, &flags, 1);
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
        }
    }
}

#[test]
fn automatic_integer_overflow_reuses_startup() {
    let body = r#"EXTENDS Naturals, TLC, CSV
VARIABLES x, y
ASSUME PrintT("begin") /\ CSVWrite("%1$s", <<1>>, "events.csv")
Init == x = 0 /\ y = 1
Next == x + y < 81 /\ x' = y /\ y' = x + 2
Post == TLCGet("distinct") = 41 /\ PrintT("done") /\ CSVWrite("%1$s", <<2>>, "events.csv")"#;
    let cfg = "CHECK_DEADLOCK FALSE\nPOSTCONDITION Post";
<<<<<<< 8a7564f476a9cb68fcb3bd866ccadc7956451f6e
    for (cpu, flags, exit) in crate::harness::active_rows(
        [
            (AUTO_COLD, &["--no-auto-widen"][..], 0),
            ("jit", &["--no-auto-widen"], 1),
            ("rustc", &["--no-auto-widen"], 1),
            ("auto", &["--no-auto-widen", "--int-bits", "5"], 1),
        ],
        |row| row.0,
    ) {
||||||| 7e32ce302
    for (cpu, flags, exit) in [
        (AUTO_COLD, &["--no-auto-widen"][..], 0),
        ("jit", &["--no-auto-widen"], 1),
        ("rustc", &["--no-auto-widen"], 1),
        ("auto", &["--no-auto-widen", "--int-bits", "5"], 1),
    ] {
=======
    for (cpu, flags, exit) in [
        (AUTO_COLD, &["--no-auto-widen"][..], 0),
        (AUTO_COLD, &["--no-auto-widen", "--int-bits", "5"], 0),
        ("jit", &["--no-auto-widen"], 1),
        ("rustc", &["--no-auto-widen"], 1),
    ] {
>>>>>>> 91f62232cf46e4e0d27d8b655573aaa8b28a7d88
        let dir = tempfile::tempdir().unwrap();
        let v = check(dir.path(), body, cfg, cpu, flags, exit);
        let rows = fs::read_to_string(dir.path().join("events.csv")).unwrap();
        if exit == 0 {
            assert_eq!(v["prints"], json!([r#""begin""#, r#""done""#]));
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(v["tier0"]["outcome"], "fallback");
            assert_eq!(counts(&v), (41, 41, 41));
            assert_eq!(v["postcondition"]["printed"], json!([r#""done""#]));
            assert_eq!(rows, "1\n2\n");
        } else {
            assert_eq!(v["prints"], json!([r#""begin""#]));
            assert_eq!(v["error"]["kind"], "encoding_overflow");
            assert_eq!(rows, "1\n");
        }
    }
}
