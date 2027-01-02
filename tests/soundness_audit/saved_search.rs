//! A search the interpreter saves between two levels goes on as if it had never stopped: with
//! the verdict, counts and trace of the uninterrupted run, the registers it had, and only the
//! prints still to come. Where a compiled search cannot go on from a checkpoint of its own, the
//! interpreter starts again from Init and says so

use std::path::Path;
use std::process::{Command, Output};

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, assert_answer, forces_compiled};
use crate::gen_error_class::EVERY_BACKEND;
use crate::harness::{AUTO_COLD, json, run, warpspec};
use crate::support::{Ends, arg, ends_as, write_spec};

/// The backends that may leave a check to the interpreter, and the interpreter itself
const SAVERS: [&str; 3] = ["auto", AUTO_COLD, "interp"];

/// A spec and its cfg on disk, with a directory for its checkpoints
struct Files {
    dir: tempfile::TempDir,
    tla: String,
    cfg: String,
}

impl Files {
    fn of(name: &str, tla: &str, cfg: &str) -> Self {
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = write_spec(dir.path(), name, tla, cfg);
        let (tla, cfg) = (arg(&tla).to_owned(), arg(&cfg).to_owned());
        Self { dir, tla, cfg }
    }

    fn regress(name: &str) -> Self {
        let at = |ext| format!("{}/specs/regress/{name}.{ext}", env!("CARGO_MANIFEST_DIR"));
        let read = |ext| std::fs::read_to_string(at(ext)).expect("a regression spec");
        Self::of(name, &read("tla"), &read("cfg"))
    }

    fn saved(&self, name: &str) -> String {
        arg(&self.dir.path().join(name)).to_owned()
    }

    fn command(&self, backend: &str, threads: &str, extra: &[&str]) -> Command {
        let args = [
            "check",
            &self.tla,
            &self.cfg,
            "--cpu",
            "--cpu-backend",
            backend,
        ];
        let run = ["--threads", threads, "--skip-liveness", "--json"];
        warpspec(&[&args[..], &run, extra].concat())
    }

    fn check(&self, backend: &str, threads: &str, extra: &[&str]) -> Output {
        let mut c = self.command(backend, threads, extra);
        c.output().expect("run warpspec")
    }

    /// The check paused before the level at `depth` expands, its checkpoint in `saved`
    fn pause(&self, backend: &str, threads: &str, depth: u64, saved: &str) -> Value {
        let extra = ["--checkpoint", saved];
        let mut c = self.command(backend, threads, &extra);
        let out = c.env("TLAGPU_PAUSE_AT_DEPTH", depth.to_string()).output();
        let out = out.expect("run warpspec");
        let (at, v) = (format!("{backend} paused at {depth}"), json(&out));
        assert_eq!(out.status.code(), Some(3), "{at}: {v}");
        assert_eq!(v["result"], "paused", "{at}: {v}");
        assert_eq!(v["checkpoint"]["depth"], depth, "{at}: {v}");
        for part in ["stats", "stopped_bfs", "violation", "trace"] {
            assert!(v[part].is_null(), "{part}: {at}: {v}");
        }
        v
    }
}

fn prints(v: &Value) -> Vec<String> {
    let lines = v["prints"].as_array().into_iter().flatten();
    lines
        .map(|line| match line.as_str() {
            Some(line) => line.to_owned(),
            None => line.to_string(),
        })
        .collect()
}

fn manifest(saved: &str) -> Vec<u8> {
    std::fs::read(Path::new(saved).join("manifest.json")).expect("a manifest")
}

/// Who saved the checkpoint in `saved`, none for a compiled search
fn engine(saved: &str) -> Value {
    let manifest: Value = serde_json::from_slice(&manifest(saved)).expect("JSON");
    manifest["identity"]["engine"].clone()
}

/// Pauses before each level up to `last` and goes on with one worker and with four, which must
/// give `want` with the prints of both runs in order
fn resumes(files: &Files, pausers: &[&str], goers: &[&str], last: u64, want: &Answer) {
    for backend in SAVERS {
        let whole = files.check(backend, "1", &[]);
        let all = prints(&json(&whole));
        assert_answer(backend, whole.status.code(), &json(&whole), want);
        for depth in 1..=last {
            for from in pausers {
                for to in goers {
                    let at = format!("{backend} {from} to {to} workers at {depth}");
                    let saved = files.saved(&format!("{backend}-{from}-{to}-{depth}"));
                    let paused = files.pause(backend, from, depth, &saved);
                    assert_eq!(engine(&saved), "interpreter", "{at}");

                    let out = files.check(backend, to, &["--recover", &saved]);
                    let mut v = json(&out);
                    let mut printed = prints(&paused);
                    printed.extend(prints(&v));
                    assert_eq!(printed, all, "{at}: {v}");
                    assert_eq!(v["checkpoint"]["recovered_depth"], depth, "{at}: {v}");
                    v["prints"] = json!(printed);
                    assert_answer(&at, out.status.code(), &v, want);
                }
            }
        }
    }
}

const CHAIN_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Each step writes a register, prints it and makes a string
const LOG: &str = r#"---- MODULE Log ----
EXTENDS Integers, Sequences, TLC
VARIABLES x, log
Init == x = 0 /\ log = <<>> /\ TLCSet(1, 0)
Next ==
    /\ x < 5
    /\ \E d \in {1, 2} : x' = x + d /\ log' = Append(log, ToString(d))
    /\ TLCSet(1, TLCGet(1) + 1)
    /\ PrintT(<<x, TLCGet(1)>>)
Inv == log # <<"2", "1", "2">>
Small == x < 9
====
"#;

/// TLC passes with 25 generated, 25 distinct and depth 6, and its register reaches 24
#[test]
fn registers_and_prints_go_on_where_they_stopped() {
    let files = Files::of("Log", LOG, &CHAIN_CFG.replace("Inv", "Small"));
    let printed = [
        "<<0, 1>>",
        "<<0, 2>>",
        "<<1, 3>>",
        "<<1, 4>>",
        "<<2, 5>>",
        "<<2, 6>>",
        "<<2, 7>>",
        "<<2, 8>>",
        "<<3, 9>>",
        "<<3, 10>>",
        "<<3, 11>>",
        "<<3, 12>>",
        "<<4, 13>>",
        "<<4, 14>>",
        "<<3, 15>>",
        "<<3, 16>>",
        "<<4, 17>>",
        "<<4, 18>>",
        "<<4, 19>>",
        "<<4, 20>>",
        "<<4, 21>>",
        "<<4, 22>>",
        "<<4, 23>>",
        "<<4, 24>>",
    ];
    let want = Answer::passed((25, 25, 6)).printing(&printed);
    resumes(&files, &["1"], &["1"], 5, &want);
}

/// TLC stops with 13 generated, 13 distinct and depth 4. The walks that rebuild its trace start
/// from the registers Init left and print again
#[test]
fn a_violation_after_a_pause_has_the_whole_trace() {
    let files = Files::of("Log", LOG, CHAIN_CFG);
    let printed = [
        "<<0, 1>>",
        "<<0, 2>>",
        "<<1, 3>>",
        "<<1, 4>>",
        "<<2, 5>>",
        "<<2, 6>>",
        "<<2, 7>>",
        "<<2, 8>>",
        "<<3, 9>>",
        "<<3, 10>>",
        "<<3, 11>>",
        "<<3, 12>>",
        "<<0, 1>>",
        "<<0, 2>>",
        "<<2, 3>>",
        "<<2, 4>>",
        "<<3, 5>>",
        "<<3, 6>>",
        "<<0, 1>>",
        "<<0, 2>>",
        "<<2, 3>>",
        "<<2, 4>>",
        "<<3, 5>>",
        "<<3, 6>>",
    ];
    let trace = [
        json!({"x": "0", "log": "<<>>"}),
        json!({"x": "2", "log": r#"<<"2">>"#}),
        json!({"x": "3", "log": r#"<<"2", "1">>"#}),
        json!({"x": "5", "log": r#"<<"2", "1", "2">>"#}),
    ];
    let want = Answer::violated("Inv", (13, 13, 4), &trace).printing(&printed);
    resumes(&files, &["1"], &["1"], 3, &want);
}

/// Prints without registers, so any number of workers may save and go on
const STEPS: &str = r#"---- MODULE Steps ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 10} /\ PrintT("init")
Next == x % 10 < 3 /\ PrintT(<<"step", x>>) /\ x' = x + 1
Inv == x # 99
====
"#;

/// What [`STEPS`] prints
const STEPPED: [&str; 8] = [
    "\"init\"",
    "\"init\"",
    "<<\"step\", 0>>",
    "<<\"step\", 10>>",
    "<<\"step\", 1>>",
    "<<\"step\", 11>>",
    "<<\"step\", 2>>",
    "<<\"step\", 12>>",
];

/// TLC passes with 8 generated, 8 distinct and depth 4
#[test]
fn any_number_of_workers_goes_on_from_a_saved_search() {
    let files = Files::of("Steps", STEPS, CHAIN_CFG);
    let want = Answer::passed((8, 8, 4)).printing(&STEPPED);
    resumes(&files, &["1", "4"], &["1", "4"], 3, &want);
}

/// What a search printed before it paused is shown then, in TLC's message stream too, as the
/// run that goes on shows only the rest. TLC writes the same lines
#[test]
fn a_pause_shows_what_the_spec_printed() {
    let files = Files::of("Steps", STEPS, CHAIN_CFG);
    let (before, after) = STEPPED.split_at(4);
    let lines = |out: &Output| -> Vec<String> {
        let text = String::from_utf8(out.stdout.clone()).expect("UTF-8");
        let printed = text.lines().filter(|line| STEPPED.contains(line));
        printed.map(str::to_owned).collect()
    };
    for (tool, save, go) in [
        ("check", &["--checkpoint"][..], "--recover"),
        ("tlc", &["-checkpoint", "1", "-metadir"], "-recover"),
    ] {
        let saved = files.saved(tool);
        let spec: &[&str] = match tool {
            "check" => &["check", &files.tla, &files.cfg, "--cpu"],
            _ => &["tlc", "-config", &files.cfg, &files.tla],
        };
        let paused = warpspec(&[&spec[..1], save, &[&saved], &spec[1..]].concat())
            .env("TLAGPU_PAUSE_AT_DEPTH", "2")
            .output();
        let paused = paused.expect("run warpspec");
        assert_eq!(paused.status.code(), Some(3), "{tool}: {paused:?}");
        assert_eq!(lines(&paused), before, "{tool}: {paused:?}");
        let done = run(&[&spec[..1], &[go, &saved], &spec[1..]].concat());
        assert_eq!(done.status.code(), Some(0), "{tool}: {done:?}");
        assert_eq!(lines(&done), after, "{tool}: {done:?}");
    }
}

/// A search that saves each level answers as one that saves none, and the last checkpoint goes
/// on to the same answer
#[test]
fn saving_each_level_changes_no_answer() {
    let files = Files::of("Steps", STEPS, CHAIN_CFG);
    for backend in SAVERS {
        let saved = files.saved(backend);
        let extra = ["--checkpoint", &saved, "--checkpoint-interval", "0"];
        let out = files.check(backend, "1", &extra);
        let v = json(&out);
        let want = Answer::passed((8, 8, 4));
        assert_answer(backend, out.status.code(), &v, &want.printing(&STEPPED));
        assert_eq!(v["checkpoint"]["mode"], "interpreter", "{backend}: {v}");
        assert_eq!(v["checkpoint"]["saves"], 4, "{backend}: {v}");
        assert_eq!(v["checkpoint"]["depth"], 4, "{backend}: {v}");
        let out = files.check(backend, "1", &["--recover", &saved]);
        let want = Answer::passed((8, 8, 4));
        assert_answer(backend, out.status.code(), &json(&out), &want);
    }
}

/// A limit too small stops either engine's search and leaves its checkpoint alone, and a larger
/// one goes on
#[test]
fn a_search_short_of_room_keeps_its_checkpoint() {
    let steps = Files::of("Steps", STEPS, CHAIN_CFG);
    let plain = Files::of("Plain", PLAIN, CHAIN_CFG);
    let stepped = Answer::passed((8, 8, 4)).printing(&STEPPED[4..]);
    for backend in ["auto", AUTO_COLD] {
        for (files, want, option, short, enough) in [
            (&steps, &stepped, "--slots", "7", "8"),
            (&steps, &stepped, "--frontier", "1", "2"),
            (&plain, &Answer::passed((5, 5, 5)), "--slots", "3", "64"),
        ] {
            let at = format!("{backend} {} {option}", files.tla);
            let saved = files.saved(backend);
            let _ = std::fs::remove_dir_all(&saved);
            files.pause(backend, "1", 2, &saved);
            let before = manifest(&saved);

            let out = files.check(backend, "1", &["--recover", &saved, option, short]);
            let v = json(&out);
            ends_as(&at, out.status.code(), &v, Ends::Stops);
            assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
            let hint = v["error"]["hint"].as_str().unwrap_or_default();
            let on = format!("--recover {saved}");
            assert!(hint.contains(option) && hint.contains(&on), "{at}: {v}");
            assert_eq!(manifest(&saved), before, "{at}");

            let out = files.check(backend, "1", &["--recover", &saved, option, enough]);
            assert_answer(&at, out.status.code(), &json(&out), want);
        }
    }
}

fn restarted(at: &str, out: &Output) -> Value {
    let (err, v) = (String::from_utf8_lossy(&out.stderr), json(out));
    assert!(err.contains("starts again from Init"), "{at}: {err}\n{v}");
    assert!(err.contains("printed again"), "{at}: {err}");
    assert!(v["checkpoint"]["recovered_from"].is_null(), "{at}: {v}");
    v
}

/// TLC passes with 1763 generated, 860 distinct and depth 9. The compiled search saves its first
/// levels and then traps on a comparison, which no larger limit changes
#[test]
fn a_compiled_search_that_traps_starts_again_in_the_interpreter() {
    let files = Files::regress("SnapshotFold");
    let want = Answer::passed((860, 1763, 9));
    for backend in ["auto", AUTO_COLD] {
        let saved = files.saved(backend);
        files.pause(backend, "1", 2, &saved);
        assert!(engine(&saved).is_null(), "{backend}");
        let before = manifest(&saved);

        // no save is due, so the checkpoint stays as it was
        let out = files.check(backend, "1", &["--recover", &saved]);
        let v = restarted(backend, &out);
        assert_answer(backend, out.status.code(), &v, &want);
        assert_eq!(manifest(&saved), before, "{backend}");

        let extra = ["--recover", &saved, "--checkpoint-interval", "0"];
        let out = files.check(backend, "1", &extra);
        let v = restarted(backend, &out);
        assert_answer(backend, out.status.code(), &v, &want);
        assert_eq!(engine(&saved), "interpreter", "{backend}");
        let out = files.check(backend, "1", &["--recover", &saved]);
        assert_answer(backend, out.status.code(), &json(&out), &want);
    }
}

const PLAIN: &str = "---- MODULE Plain ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 4 /\\ x' = x + 1
Inv == x < 9
====
";

/// The compiler declines the spec that now prints, before it can tell whose checkpoint this is,
/// so the interpreter starts from Init and writes nothing there
#[test]
fn a_spec_the_compiler_now_declines_leaves_the_checkpoint_alone() {
    let files = Files::of("Plain", PLAIN, CHAIN_CFG);
    let saved = files.saved("saved");
    files.pause("auto", "1", 2, &saved);
    assert!(engine(&saved).is_null());
    let before = manifest(&saved);
    let prints = PLAIN.replace("Next ==", "Next == PrintT(x) /\\");
    std::fs::write(&files.tla, prints).expect("write the spec");
    for backend in ["auto", AUTO_COLD] {
        let extra = ["--recover", &saved, "--checkpoint-interval", "0"];
        let out = files.check(backend, "1", &extra);
        let v = restarted(backend, &out);
        let want = Answer::passed((5, 5, 5)).printing(&["0", "1", "2", "3", "4"]);
        assert_answer(backend, out.status.code(), &v, &want);
        assert_eq!(manifest(&saved), before, "{backend}");
    }
}

/// No engine goes on from another's search, or from that of a check that differs
#[test]
fn a_checkpoint_of_another_search_is_refused() {
    let files = Files::of("Steps", STEPS, CHAIN_CFG);
    let saved = files.saved("saved");
    files.pause("auto", "1", 2, &saved);
    let refused = |at: &str, out: &Output, why: &str| {
        let v = json(out);
        ends_as(at, out.status.code(), &v, Ends::Stops);
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains(why), "{at}: {v}");
        assert!(prints(&v).is_empty(), "{at}: {v}");
    };

    let out = files.check("interp", "1", &["--recover", &saved, "--no-deadlock"]);
    refused("--no-deadlock", &out, "a different check");
    let out = files.check("auto", "1", &["--checkpoint", &saved]);
    refused("--checkpoint", &out, "holds a checkpoint already");
    std::fs::write(&files.tla, STEPS.replace("# 99", "# 98")).expect("write the spec");
    let out = files.check("auto", "1", &["--recover", &saved]);
    refused("another spec", &out, "a different check");

    let plain = Files::of("Plain", PLAIN, CHAIN_CFG);
    let compiled = plain.saved("compiled");
    plain.pause("jit", "1", 2, &compiled);
    let out = plain.check("interp", "1", &["--recover", &compiled]);
    refused("interp", &out, "a compiled search saved");
    let own = plain.saved("own");
    plain.pause("interp", "1", 2, &own);
    let out = plain.check("jit", "1", &["--recover", &own]);
    refused("jit", &out, "the interpreter's search saved");
    let out = plain.check("auto", "1", &["--recover", &own]);
    let want = Answer::passed((5, 5, 5));
    assert_answer("auto", out.status.code(), &json(&out), &want);
}

/// A file that changed since it was saved stops the run with no answer
#[test]
fn a_corrupt_search_is_refused() {
    let files = Files::of("Steps", STEPS, CHAIN_CFG);
    let saved = files.saved("saved");
    files.pause("auto", "1", 2, &saved);
    let data = Path::new(&saved).join("ckpt-0/search.bin");
    let whole = std::fs::read(&data).expect("the saved search");
    let mut flipped = whole.clone();
    flipped[whole.len() / 2] ^= 1;
    for (bytes, why) in [
        (&flipped[..], "corrupt"),
        (&whole[..whole.len() - 8], "truncated"),
    ] {
        std::fs::write(&data, bytes).expect("write the saved search");
        let out = files.check("auto", "1", &["--recover", &saved]);
        let v = json(&out);
        ends_as(why, out.status.code(), &v, Ends::Stops);
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains(why), "{why}: {v}");
    }
}

/// A check that draws at random could differ when it runs again, so it is answered and never
/// saved, and the report says so
#[test]
fn a_search_that_cannot_be_saved_still_answers() {
    let draws = "C == RandomElement(1..9)\nNext == PrintT(C > 0) /\\";
    let tla = PLAIN.replace("Next ==", draws);
    let files = Files::of("Plain", &tla, CHAIN_CFG);
    for backend in SAVERS {
        let saved = files.saved(backend);
        let extra = ["--checkpoint", &saved, "--checkpoint-interval", "0"];
        let out = files.check(backend, "1", &extra);
        let v = json(&out);
        let want = Answer::passed((5, 5, 5)).printing(&["TRUE"; 5]);
        assert_answer(backend, out.status.code(), &v, &want);
        let notes = v["notes"].as_array().into_iter().flatten();
        let mut notes = notes.filter_map(Value::as_str);
        assert!(
            notes.any(|note| note.contains("--checkpoint saves this search no further")),
            "{backend}: {v}"
        );
        assert!(
            !Path::new(&saved).join("manifest.json").exists(),
            "{backend}"
        );
    }
}

/// A compiled search keeps no states a finalizer may read across a checkpoint, so the interpreter
/// makes one that needs them, and saves it
#[test]
fn a_search_whose_states_a_finalizer_may_read_is_saved() {
    let spec = format!("{}/tests/specs/AliasCfg", env!("CARGO_MANIFEST_DIR"));
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = (format!("{spec}.tla"), format!("{spec}Valued.cfg"));
    for backend in EVERY_BACKEND {
        let saved = dir.path().join(backend);
        let args = ["check", &tla, &cfg, "--cpu", "--cpu-backend", backend];
        let saving = ["--checkpoint-interval", "0", "--threads", "1", "--json"];
        let out = run(&[&args[..], &["--checkpoint", arg(&saved)], &saving].concat());
        let v = json(&out);
        if forces_compiled(backend) {
            ends_as(backend, out.status.code(), &v, Ends::Stops);
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(message.contains("may read its states"), "{backend}: {v}");
            continue;
        }
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Small", "{backend}: {v}");
        let states = v["trace"].as_array().expect("trace");
        let xs: Vec<_> = states.iter().map(|s| &s["tla"]["x"]).collect();
        assert_eq!(xs, ["0", "1", "2"], "{backend}: {v}");
        assert_eq!(v["checkpoint"]["saves"], 2, "{backend}: {v}");
        assert_eq!(engine(arg(&saved)), "interpreter", "{backend}");
    }
}

/// The graph a temporal check needs is in no checkpoint, whichever engine searches
#[test]
fn a_temporal_check_saves_nothing() {
    let spec = format!("{}/specs/regress/LiveCounter", env!("CARGO_MANIFEST_DIR"));
    let dir = tempfile::tempdir().expect("temp dir");
    let saved = dir.path().join("saved");
    let (tla, cfg) = (format!("{spec}.tla"), format!("{spec}.cfg"));
    for backend in EVERY_BACKEND {
        let args = ["check", &tla, &cfg, "--cpu", "--cpu-backend", backend];
        let out = run(&[&args[..], &["--checkpoint", arg(&saved), "--json"]].concat());
        let v = json(&out);
        ends_as(backend, out.status.code(), &v, Ends::Stops);
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains("--skip-liveness"), "{backend}: {v}");
    }
}

/// Runs for seconds, with a level every few milliseconds
#[cfg(unix)]
const LONG: &str = "---- MODULE Long ----
EXTENDS Integers, TLC
VARIABLES x, y, z
Init == x = 0 /\\ y = 0 /\\ z = 0 /\\ TLCSet(1, 0)
Next ==
    /\\ TLCSet(1, TLCGet(1) + 1)
    /\\ \\/ x < 200 /\\ x' = x + 1 /\\ UNCHANGED <<y, z>>
       \\/ y < 200 /\\ y' = y + 1 /\\ UNCHANGED <<x, z>>
       \\/ z < 200 /\\ z' = z + 1 /\\ UNCHANGED <<x, y>>
Inv == x < 999
====
";

/// Ctrl-C and SIGTERM pause a search at its next level, and end one that cannot be saved as they
/// end a check without checkpoints
#[cfg(unix)]
#[test]
fn a_signal_pauses_a_search_that_can_be_saved() {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::Stdio;
    use std::time::Duration;

    let draws = LONG.replace("Inv ==", "C == RandomElement(1..9)\nInv == C < 10 /\\");
    for (tla, savable) in [(LONG, true), (&draws, false)] {
        let files = Files::of("Long", tla, CHAIN_CFG);
        for signal in [libc::SIGINT, libc::SIGTERM] {
            let at = format!("savable={savable} signal {signal}");
            let saved = files.saved(&format!("{signal}"));
            let args = ["check", &files.tla, &files.cfg, "--cpu", "--threads", "1"];
            let mut c = warpspec(&[&args[..], &["--checkpoint", &saved]].concat());
            // a shell without job control starts its commands with SIGINT ignored
            // SAFETY: signal is a plain system call, safe between fork and exec
            unsafe {
                c.pre_exec(|| {
                    for signal in [libc::SIGINT, libc::SIGTERM] {
                        libc::signal(signal, libc::SIG_DFL);
                    }
                    Ok(())
                });
            }
            let run = c.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn();
            let mut run = run.expect("run warpspec");
            while !Path::new(&saved).join("lock").exists() {
                let ended = run.try_wait().expect("look at warpspec");
                assert!(ended.is_none(), "{at}: it ended first, {ended:?}");
                std::thread::sleep(Duration::from_millis(5));
            }
            std::thread::sleep(Duration::from_millis(500));
            let pid = libc::pid_t::try_from(run.id()).expect("a pid");
            // SAFETY: `pid` is this test's child, which nothing has waited for yet
            assert_eq!(unsafe { libc::kill(pid, signal) }, 0, "{at}");
            let out = run.wait_with_output().expect("wait for warpspec");
            let ended = match savable {
                true => (Some(3), None),
                false => (None, Some(signal)),
            };
            assert_eq!(
                (out.status.code(), out.status.signal()),
                ended,
                "{at}: {out:?}"
            );
            let manifest = Path::new(&saved).join("manifest.json");
            assert_eq!(manifest.exists(), savable, "{at}");
        }
    }
}
