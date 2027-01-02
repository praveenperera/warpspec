#[path = "../crates/gen/tests/support/packed_queues.rs"]
mod fixtures;
#[path = "support/harness.rs"]
mod harness;

use harness::{SelectCpu, counts, json};
use std::process::Command;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Queue,
    Overflow,
    View,
    Fold,
}

fn parity(
    (name, body, cfg): (&str, &str, &str),
    (exit, distinct, generated): (i32, u64, u64),
    kind: Kind,
) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{name}.tla"));
    let config = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&spec, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    std::fs::write(&config, cfg).unwrap();
    let cache = harness::cache_dir();
    let spill = dir.path().join("spill");
    std::fs::create_dir(&spill).unwrap();
    let modes: &[&str] = match kind {
        Kind::Fold => &["jit", "rustc", "auto"],
        Kind::View => &["jit", "auto", "rustc", "compact", "spill"],
        Kind::Queue | Kind::Overflow => &["auto", "jit", "rustc", "compact", "spill"],
    };
    for mode in harness::active_backends(modes) {
        let compact = matches!(mode, "compact" | "spill");
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.env("CUDA_VISIBLE_DEVICES", "")
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .arg("check")
            .arg(&spec)
            .arg(&config)
            .args(["--cpu", "--threads", "1", "--json"])
            .cpu_backend_arg(if compact { "jit" } else { mode });
        if compact {
            cmd.args(["--compact", "4096"]);
        }
        if mode == "spill" {
            cmd.arg("--spill").arg(&spill).args(["--spill-ram", "1M"]);
        }
        let overflow = kind == Kind::Overflow && mode != "auto";
        if overflow {
            cmd.arg("--no-auto-widen");
        }
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        let at = format!("{name} [{mode}]: {v}");
        if overflow || kind == Kind::View && compact {
            assert_eq!(out.status.code(), Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(v["stats"].is_null(), "{at}");
            if overflow {
                assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}");
            } else {
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
            }
            continue;
        }
        assert_eq!(out.status.code(), Some(exit), "{at}");
        assert_eq!(v["result"], if exit == 0 { "ok" } else { "error" }, "{at}");
        let (d, g, _) = counts(&v);
        assert_eq!((d, g), (distinct, generated), "{at}");
        if matches!(kind, Kind::View | Kind::Fold) && matches!(mode, "jit" | "auto") {
            assert_eq!(v["cpu_backend"], "jit", "{at}");
        }
    }

    let tools = harness::repo().join("tools");
    let jar = tools.join("tla2tools.jar");
    let community = tools.join("CommunityModules-deps.jar");
    if jar.is_file() && (kind != Kind::Fold || community.is_file()) {
        let tlc = Command::new("timeout")
            .args(["-k", "3", "30", "java", "-XX:+UseParallelGC", "-cp"])
            .arg(std::env::join_paths([jar, community]).unwrap())
            .args([
                "tlc2.TLC",
                "-cleanup",
                "-noGenerateSpecTE",
                "-workers",
                "1",
                "-config",
            ])
            .arg(config)
            .arg(spec)
            .current_dir(dir.path())
            .output()
            .expect("run TLC");
        let text = harness::stdout(&tlc);
        assert_eq!(tlc.status.code(), Some(exit), "{name}: {text}");
        let totals = format!("{generated} states generated, {distinct} distinct states found,");
        assert!(
            text.lines().any(|line| line.starts_with(&totals)),
            "{name}: {text}"
        );
    }
}

#[test]
fn packed_queue_cli_modes_match_pinned_tlc() {
    let cases = [
        (
            "CliPackedRoundTrip",
            r#"EXTENDS Naturals, Sequences
VARIABLES q, log
Init == q = <<>> /\ log = 0
Push == /\ Len(q) < 4
        /\ \E t \in {"req", "ack"} :
           \E c \in 0..2 :
             q' = Append(q, [clock |-> c, type |-> t])
        /\ UNCHANGED log
Pop == /\ Len(q) > 0
       /\ q' = Tail(q)
       /\ log' = Head(q).clock
Edit == /\ Len(q) >= 2
        /\ q' = [q EXCEPT ![2] = [clock |-> 2, type |-> "ack"]]
        /\ UNCHANGED log
OobEdit == /\ Len(q) >= 1
           /\ q' = [q EXCEPT ![Len(q) + 1] = [clock |-> 999, type |-> "ack"]]
           /\ UNCHANGED log
Next == Push \/ Pop \/ Edit \/ OobEdit
Inv == /\ Len(q) <= 4
       /\ (Len(q) >= 2 => SubSeq(q, 2, Len(q)) = Tail(q))
       /\ SubSeq(q, 3, 1) = <<>>"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            (0, 4665, 18631),
            Kind::Queue,
        ),
        (
            "CliEmptyHead",
            r#"EXTENDS Naturals, Sequences
VARIABLES q, x
Init == q = <<[a |-> 1, b |-> "x"]>> /\ x = 0
Next == \/ /\ Len(q) > 0 /\ q' = Tail(q) /\ x' = Head(q).a
        \/ /\ Len(q) = 0 /\ x' = Head(q).a /\ UNCHANGED q"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (255, 2, 2),
            Kind::Queue,
        ),
        (
            "CliCapOverflow",
            r#"EXTENDS Naturals, Sequences
VARIABLES q, step
Init == q = <<>> /\ step = 0
Next == /\ step < 20
        /\ step' = step + 1
        /\ q' = Append(q, [k |-> step % 8, tag |-> IF step % 2 = 0 THEN "a" ELSE "b"])"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (0, 21, 21),
            Kind::Overflow,
        ),
        (
            "CliMixedCap",
            r#"EXTENDS Naturals, Sequences
VARIABLES small, big
Init == small = <<>> /\ big = <<>>
Next == \/ /\ Len(small) < 3 /\ small' = Append(small, Len(small) % 2 = 0) /\ UNCHANGED big
        \/ /\ Len(small) > 0 /\ small' = Tail(small) /\ UNCHANGED big
        \/ /\ Len(big) < 10 /\ big' = Append(big, Len(big)) /\ UNCHANGED small
Inv == (small \o <<>>) = small /\ Len(big) <= 10"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            (0, 121, 298),
            Kind::Queue,
        ),
    ];

    for (name, body, cfg, expected, kind) in cases {
        parity((name, body, cfg), expected, kind);
    }
}

#[test]
fn tuple_view_matches_pinned_tlc() {
    parity(fixtures::VIEW, (0, 20, 81), Kind::View);
}

#[test]
fn non_converging_folds_match_pinned_tlc() {
    for case in fixtures::FOLDS {
        parity(case, (0, 112, 337), Kind::Fold);
    }
}
