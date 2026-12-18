//! The plain CPU search's auto-sized table (`gen-cpu-bfs` without `--slots` or `--compact`):
//! a small model's table grows from its 4,096 slots only as far as its states need, a bigger
//! one doubles it many times from a tiny start,
//! and a run whose table outgrows a tiny `--auto-ram` moves to the compact set and the spill
//! tier partway through the search. Past `--auto-compact-slots` the table's keys move into the
//! sharded compact set instead of doubling it, and under a budget that set makes the frontier
//! wait on disk before it spills. Counts, verdicts and traces must match TLC's and the
//! fixed-table search's, and the spill directory must be empty once the run ends

use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

/// A run's exit status, its JSON summary (null when it printed none) and its stdout and stderr
struct Run {
    ok: bool,
    json: Value,
    stdout: String,
    stderr: String,
}

fn host(args: &[&str]) -> Run {
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec-host")).args(args).output().expect("run warpspec-host");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let json = stdout.lines().last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or(Value::Null);
    Run { ok: out.status.success(), json, stdout, stderr: String::from_utf8_lossy(&out.stderr).into_owned() }
}

fn gen_cpu(model: &str, extra: &[&str]) -> Run {
    let mut args = vec!["gen-cpu-bfs", "--model", model, "--threads", "4", "--skip-liveness"];
    args.extend_from_slice(extra);
    host(&args)
}

fn spill_dir(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("auto-spill").join(name);
    // a run that failed before may have left its directory
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
}

fn grows(stderr: &str) -> usize {
    stderr.lines().filter(|l| l.starts_with("fingerprint table grown to ")).count()
}

/// TLC v1.8.0: results/tlc/ewd998big-n2-w8.log, lm-c6-w24.log and kvs-safety-small-w8.log
const EWD: (u64, u64, u64) = (16_354, 83_308, 35);
const LM: (u64, u64, u64) = (724_274, 2_729_079, 61);
const KVS: (u64, u64, u64) = (3_409_605, 56_349_379, 23);

#[test]
fn a_small_model_grows_its_table_only_as_far_as_its_states_need() {
    let r = gen_cpu("ewd998big_n2", &[]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), EWD);
    let x = &r.json["extra"];
    assert_eq!(x["auto"]["start_slots"].as_u64(), Some(warpspec_host::generated::AUTO_START), "{x}");
    // 16,354 states, grown at half load: 4,096 slots doubled three times to 32,768 (256 KiB)
    assert_eq!(x["slots"].as_u64(), Some(1 << 15), "{x}");
    assert_eq!(x["auto"]["grows"].as_u64(), Some(3), "{x}");
    assert_eq!(x["auto"]["spilled"].as_bool(), Some(false), "{x}");
    assert_eq!(grows(&r.stderr), 3, "{}", r.stderr);
    // a 256 KiB table, not the 1 GiB a fixed default would touch a page of per state
    // peak RSS comes from /proc, so other systems report none
    if cfg!(target_os = "linux") {
        let rss = x["peak_rss"].as_u64().expect("peak_rss on Linux");
        assert!(rss < 64 << 20, "peak RSS {rss}");
    }
}

#[test]
fn the_table_doubles_from_a_tiny_start_and_keeps_tlc_counts() {
    // KeyValueStore's states have about 16 successors, so a chunk of 1,024 of them can add
    // more states than a small table has room for, and some wait for the next table
    for (model, want, min_grows) in [("lm_c6", LM, 10), ("kvs_small", KVS, 15)] {
        let r = gen_cpu(model, &["--auto-start", "16"]);
        assert!(r.ok, "{model}: {}", r.stderr);
        assert_eq!(counts(&r.json), want, "{model}");
        let x = &r.json["extra"];
        let n = x["auto"]["grows"].as_u64().unwrap();
        assert!(n >= min_grows, "{model}: {x}");
        assert_eq!(grows(&r.stderr) as u64, n, "{model}: {}", r.stderr);
        assert_eq!(x["slots"].as_u64(), Some(16 << n), "{model}: {x}");
        // grown at half load, so at least a quarter full
        assert!(want.0 * 4 >= 16 << n, "{model}: {x}");
        assert_eq!(x["auto"]["spilled"].as_bool(), Some(false), "{model}: {x}");
    }
}

#[test]
fn one_worker_doubles_in_place_spills_partway_through_a_block_and_keeps_tlc_counts() {
    // one worker expands a level a packed block at a time and doubles the table in place,
    // weighing the bytes it has packed; past the budget it stops partway through a block, puts
    // the block's rest back and hands it over with the blocks after it
    for (model, ram, want) in [("ewd998big_n2", "64K", EWD), ("lm_c6", "2M", LM), ("kvs_small", "8M", KVS)] {
        let dir = spill_dir(&format!("one-{model}-{ram}"));
        let r = host(&["gen-cpu-bfs", "--model", model, "--threads", "1", "--skip-liveness", "--auto-start", "16", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
        assert!(r.ok, "{model} {ram}: {}", r.stderr);
        assert_eq!(counts(&r.json), want, "{model} {ram}");
        let x = &r.json["extra"];
        assert_eq!(x["auto"]["spilled"].as_bool(), Some(true), "{model} {ram}: {x}");
        assert!(x["auto"]["grows"].as_u64().unwrap() > 0, "{model} {ram}: {x}");
        assert!(x["auto"]["frontier_peak_bytes"].as_u64().unwrap() > 0, "{model} {ram}: {x}");
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{model} {ram}: files left in {}", dir.display());
    }

    let r = host(&["gen-cpu-bfs", "--model", "lm_c6", "--threads", "1", "--skip-liveness", "--auto-start", "16"]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), LM);
    assert_eq!(r.json["extra"]["auto"]["spilled"].as_bool(), Some(false), "{}", r.json);
}

#[test]
fn past_the_budget_the_search_spills_and_keeps_tlc_counts() {
    // budgets that leave the table a few doublings, so the search spills partway through
    for (model, ram, want) in [("ewd998big_n2", "64K", EWD), ("lm_c6", "2M", LM), ("lm_c6", "4M", LM), ("kvs_small", "8M", KVS)] {
        let dir = spill_dir(&format!("{model}-{ram}"));
        let r = gen_cpu(model, &["--auto-start", "1024", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
        assert!(r.ok, "{model} {ram}: {}", r.stderr);
        assert_eq!(counts(&r.json), want, "{model} {ram}");
        let x = &r.json["extra"];
        assert_eq!(x["auto"]["spilled"].as_bool(), Some(true), "{model} {ram}: {x}");
        assert!(x["auto"]["spill_depth"].as_u64().unwrap() > 0, "{model} {ram}: {x}");
        assert!(x["auto"]["spill_states"].as_u64().unwrap() < want.0, "{model} {ram}: {x}");
        assert!(r.stderr.contains("moving to the compact set and spilling to"), "{model} {ram}: {}", r.stderr);
        let s = &x["spill"];
        assert!(s["flushes"].as_u64().unwrap() > 0, "{model} {ram}: {s}");
        assert!(s["found_in_runs"].as_u64().unwrap() > 0, "{model} {ram}: {s}");
        // the run's directory goes when it ends
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{model} {ram}: files left in {}", dir.display());
    }
}

#[test]
fn a_table_full_at_its_most_slots_keeps_its_keys_in_memory_and_tlc_counts() {
    // a table that may not grow past 2^12 slots fills with most of the budget free: its keys go
    // into a hot tier that may grow into that room, and with plenty of it nothing goes to files,
    // while a tight budget flushes the hot tier into runs as before
    for (model, ram, want, flushes) in [("lm_c6", "1G", LM, false), ("kvs_small", "1G", KVS, false), ("kvs_small", "24M", KVS, true)] {
        let dir = spill_dir(&format!("{model}-max-{ram}"));
        let r = gen_cpu(model, &["--auto-start", "1024", "--auto-max-slots", "4096", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
        assert!(r.ok, "{model} {ram}: {}", r.stderr);
        assert_eq!(counts(&r.json), want, "{model} {ram}");
        let x = &r.json["extra"];
        assert_eq!(x["slots"].as_u64(), Some(4096), "{model} {ram}: {x}");
        assert_eq!(x["auto"]["spilled"].as_bool(), Some(true), "{model} {ram}: {x}");
        let held = x["auto"]["spill_states"].as_u64().unwrap();
        assert_eq!(x["auto"]["hot_keys"].as_u64(), Some(held), "{model} {ram}: every key the table held went into the hot tier: {x}");
        let s = &x["spill"];
        assert_eq!(s["flushes"].as_u64().unwrap() > 0, flushes, "{model} {ram}: {s}");
        if !flushes {
            assert_eq!(s["file_runs"].as_u64(), Some(0), "{model} {ram}: {s}");
            assert_eq!(s["file_chunks"].as_u64(), Some(0), "{model} {ram}: {s}");
            // the hot tier starts in step with the keys it takes and grows as the search adds
            // more, rather than taking the whole room at once
            assert!(x["auto"]["hot_grows"].as_u64().unwrap() > 0, "{model} {ram}: {x}");
            let hot = x["compact"]["bytes"].as_u64().unwrap();
            assert!(hot < x["auto"]["hot_room_bytes"].as_u64().unwrap() / 4, "{model} {ram}: {x}");
        }
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{model} {ram}: files left in {}", dir.display());
    }

    // --continue hands its full table over the same way
    let dir = spill_dir("continue-lm_c6-max");
    let r = gen_cpu("lm_c6", &["--continue", "--auto-start", "1024", "--auto-max-slots", "4096", "--auto-ram", "1G", "--auto-spill-dir", dir.to_str().unwrap()]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), LM);
    let x = &r.json["extra"];
    assert_eq!(x["auto"]["hot_keys"], x["auto"]["spill_states"], "{x}");
    // its engine grows the hot tier as the plain search's does
    assert!(x["auto"]["hot_grows"].as_u64().unwrap() > 0, "{x}");
    assert_eq!((x["spill"]["file_runs"].as_u64(), x["spill"]["file_chunks"].as_u64()), (Some(0), Some(0)), "{x}");
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "files left in {}", dir.display());

    let r = gen_cpu("lm_c6", &["--auto-max-slots", "1000"]);
    assert!(!r.ok && r.stderr.contains("--auto-max-slots takes a power of two"), "{}", r.stderr);
}

#[test]
fn past_compact_slots_the_keys_move_into_the_compact_set_and_keep_tlc_counts() {
    // a table held to 2^12 slots hands its keys to the sharded compact set each time it is half
    // full, on one worker and on several
    for (model, want) in [("lm_c6", LM), ("kvs_small", KVS)] {
        for threads in ["4", "1"] {
            let r = host(&["gen-cpu-bfs", "--model", model, "--threads", threads, "--skip-liveness", "--auto-start", "16", "--auto-compact-slots", "4096"]);
            assert!(r.ok, "{model} {threads}: {}", r.stderr);
            assert_eq!(counts(&r.json), want, "{model} {threads}");
            let x = &r.json["extra"];
            assert_eq!(x["slots"].as_u64(), Some(4096), "{model} {threads}: {x}");
            assert_eq!(x["auto"]["grows"].as_u64(), Some(8), "{model} {threads}: {x}");
            assert_eq!(x["auto"]["spilled"].as_bool(), Some(false), "{model} {threads}: {x}");
            let c = &x["auto"]["compact_set"];
            let keys = c["keys"].as_u64().unwrap();
            // the table holds the states since the last pass, under 2^11
            assert!(keys <= want.0 && keys + 2048 > want.0, "{model} {threads}: {c}");
            assert!(c["passes"].as_u64().unwrap() > 100, "{model} {threads}: {c}");
            // under 10 bytes a key even in the narrow layouts of shards this small, where a table
            // that doubles takes 16 to 32, or the set's least size, a page a shard
            assert!(c["bytes"].as_u64().unwrap() <= (10 * keys).max(2048 * 4096), "{model} {threads}: {c}");
            assert_eq!(r.stderr.lines().filter(|l| l.starts_with("fingerprint table moved to the compact set: ")).count(), 1, "{model} {threads}: {}", r.stderr);
        }
    }

    // a symmetric model's keys move too, its parallel workers looking states up in the set as
    // they expand and the ordered commit as it admits them
    let one = host(&["gen-cpu-bfs", "--model", "german_cmp", "--threads", "1", "--skip-liveness"]);
    assert!(one.ok, "{}", one.stderr);
    let r = gen_cpu("german_cmp", &["--auto-start", "16", "--auto-compact-slots", "256"]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), counts(&one.json));
    assert!(r.json["extra"]["auto"]["compact_set"]["passes"].as_u64().unwrap() > 1, "{}", r.json);

    // under a budget the set reaches, its keys and the table's become the spill tier's runs, a
    // shard at a time (`resume_compact`), and the search goes on there
    let dir = spill_dir("kvs-compact-spill");
    let r = gen_cpu("kvs_small", &["--auto-start", "16", "--auto-compact-slots", "4096", "--auto-ram", "16M", "--auto-spill-dir", dir.to_str().unwrap()]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), KVS);
    let x = &r.json["extra"];
    assert_eq!(x["auto"]["spilled"].as_bool(), Some(true), "{x}");
    assert!(x["auto"]["compact_set"]["keys"].as_u64().unwrap() > 0, "{x}");
    assert!(r.stderr.contains("the compact set, the fingerprint table and the frontier reached the 16 MiB memory budget"), "{}", r.stderr);
    assert!(x["spill"]["found_in_runs"].as_u64().unwrap() > 0, "{}", x["spill"]);
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "files left in {}", dir.display());

    // 0 doubles up to the budget as before
    let r = gen_cpu("kvs_small", &["--auto-start", "16", "--auto-compact-slots", "0"]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), KVS);
    assert!(r.json["extra"]["auto"]["compact_set"].is_null(), "{}", r.json);
    assert!(grows(&r.stderr) >= 15, "{}", r.stderr);

    let r = gen_cpu("lm_c6", &["--auto-compact-slots", "1000"]);
    assert!(!r.ok && r.stderr.contains("--auto-compact-slots takes 0 or a power of two"), "{}", r.stderr);
}

#[test]
fn past_the_budget_the_compact_set_spools_the_frontier_then_spills_and_keeps_tlc_counts() {
    // budgets well under the compact set KeyValueStore ends with (26 MB): the frontier waits on
    // disk first, levels expand from it, and then the set's keys become runs and the search
    // spills. Compressed, and sorted on several workers, KeyValueStore's frontier on four workers
    // stays under the sixteenth of the budget below which the search spills rather than spools,
    // at every budget the set's 8 MiB floor leaves room for; one worker keeps its blocks' order
    // and reaches it at 9 and 10 MiB, so the spool runs there, a worker reading its blocks back
    // one at a time. Several workers spooling a compressed frontier are not tested here
    for (ram, threads) in [("9M", "1"), ("10M", "1")] {
        let dir = spill_dir(&format!("kvs-compact-{ram}-{threads}"));
        // the frontier as it was packed, so that it goes to disk rather than packing denser
        let r = host(&["gen-cpu-bfs", "--model", "kvs_small", "--threads", threads, "--skip-liveness", "--auto-start", "16", "--auto-compact-slots", "4096", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap(), "--auto-frontier-level", "0"]);
        assert!(r.ok, "{ram} {threads}: {}", r.stderr);
        assert_eq!(counts(&r.json), KVS, "{ram} {threads}");
        let x = &r.json["extra"];
        assert_eq!(x["auto"]["spilled"].as_bool(), Some(true), "{ram} {threads}: {x}");
        let at = x["auto"]["spill_states"].as_u64().unwrap();
        assert!(at < KVS.0 && at > KVS.0 / 4, "{ram} {threads}: {x}");
        assert!(x["auto"]["compact_set"]["keys"].as_u64().unwrap() > 0, "{ram} {threads}: {x}");
        assert!(x["auto"]["frontier_spool"]["bytes_written"].as_u64().unwrap() > 0, "{ram} {threads}: {x}");
        assert!(r.stderr.contains("the frontier is waiting on disk in "), "{ram} {threads}: {}", r.stderr);
        assert!(r.stderr.contains("the compact set, the fingerprint table and the frontier reached the"), "{ram} {threads}: {}", r.stderr);
        assert!(x["spill"]["found_in_runs"].as_u64().unwrap() > 0, "{ram} {threads}: {}", x["spill"]);
        // the spool file is unlinked from the start, and the spill tier's files go as it ends
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{ram} {threads}: files left in {}", dir.display());
    }
}

#[test]
fn a_frontier_the_disk_cannot_take_stops_the_run_and_says_so() {
    // a reserve no disk has: the first spool finds no room, and the run stops at the budget
    let dir = spill_dir("kvs-compact-reserve");
    let r = host(&["gen-cpu-bfs", "--model", "kvs_small", "--threads", "1", "--skip-liveness", "--auto-start", "16", "--auto-compact-slots", "4096", "--auto-ram", "9M", "--auto-disk-reserve", "1000T", "--auto-spill-dir", dir.to_str().unwrap(), "--auto-frontier-level", "0"]);
    assert!(!r.ok, "{}", r.stdout);
    assert!(r.stderr.contains("and the frontier must put") && r.stderr.contains("raise --auto-ram, or set --auto-spill-dir"), "{}", r.stderr);
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "files left in {}", dir.display());
}

#[test]
fn symmetry_multi_worker_packed_frontier_grows_spills_and_keeps_hot_tier_in_memory() {
    // parallel SYMMETRY expansion reads packed blocks speculatively and frees them only on
    // ordered commit, so table growth, tight spill and hot-tier handover preserve 1-worker counts
    for (model, spill_ram, max_slots) in [("voting", "512", "64"), ("german_cmp", "4K", "512"), ("german_control", "4K", "512"), ("kvs_medium", "2M", "4096")] {
        let one = host(&["gen-cpu-bfs", "--model", model, "--threads", "1", "--skip-liveness"]);
        assert!(one.ok, "{model} 1-thread: {}", one.stderr);
        let want = counts(&one.json);

        let grown = gen_cpu(model, &["--auto-start", "16"]);
        assert!(grown.ok, "{model} grown: {}", grown.stderr);
        assert_eq!(counts(&grown.json), want, "{model} grown");
        assert!(grown.json["extra"]["auto"]["grows"].as_u64().unwrap() > 0);
        assert!(grown.json["extra"]["auto"]["frontier_peak_bytes"].as_u64().unwrap() > 0);

        let dir_spill = spill_dir(&format!("sym-spill-{model}"));
        let spilled = gen_cpu(model, &["--auto-start", "16", "--auto-ram", spill_ram, "--auto-spill-dir", dir_spill.to_str().unwrap()]);
        assert!(spilled.ok, "{model} spilled: {}", spilled.stderr);
        assert_eq!(counts(&spilled.json), want, "{model} spilled");
        assert_eq!(spilled.json["extra"]["auto"]["spilled"].as_bool(), Some(true), "{model}: {}", spilled.json);
        assert_eq!(std::fs::read_dir(&dir_spill).unwrap().count(), 0);

        let dir_hot = spill_dir(&format!("sym-hot-{model}"));
        let hot = gen_cpu(model, &["--auto-start", "16", "--auto-max-slots", max_slots, "--auto-ram", "1G", "--auto-spill-dir", dir_hot.to_str().unwrap()]);
        assert!(hot.ok, "{model} hot: {}", hot.stderr);
        assert_eq!(counts(&hot.json), want, "{model} hot");
        assert_eq!(hot.json["extra"]["auto"]["spilled"].as_bool(), Some(true), "{model}: {}", hot.json);
        assert_eq!(hot.json["extra"]["auto"]["hot_keys"], hot.json["extra"]["auto"]["spill_states"]);
        assert_eq!(hot.json["extra"]["spill"]["file_runs"].as_u64(), Some(0));
        assert_eq!(hot.json["extra"]["spill"]["file_chunks"].as_u64(), Some(0));
        assert_eq!(std::fs::read_dir(&dir_hot).unwrap().count(), 0);
    }
}

#[test]
fn violations_past_the_spill_point_match_the_fixed_table() {
    // budgets from none at all (the search spills before Init) up to a few tables, so the
    // spill comes before, at or after the failing level
    for model in ["trace_diehard", "trace_deadlock", "trace_twoinv", "trace_hanoi"] {
        let fixed = gen_cpu(model, &["--slots", "1048576"]);
        assert!(!fixed.ok, "{model} should stop");
        let line = |s: &str| s.lines().find(|l| l.contains("checker error:")).map(str::to_string);
        assert!(line(&fixed.stderr).is_some(), "{model}: {}", fixed.stderr);
        let mut spilled = 0;
        for ram in ["0", "256", "1K", "4K"] {
            let dir = spill_dir(&format!("{model}-{ram}"));
            let r = gen_cpu(model, &["--auto-start", "16", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
            assert!(!r.ok, "{model} {ram} should stop");
            assert_eq!(line(&r.stderr), line(&fixed.stderr), "{model} {ram}");
            // the counterexample's JSON is all stdout holds, and it is the fixed table's
            assert_eq!(r.stdout, fixed.stdout, "{model} {ram}");
            assert!(r.stdout.contains("\"trace\"") || r.stdout.contains("\"steps\""), "{model} {ram}: {}", r.stdout);
            spilled += usize::from(r.stderr.contains("moving to the compact set"));
            assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{model} {ram}: files left in {}", dir.display());
        }
        assert!(spilled > 0, "{model} never spilled");
    }
}

#[test]
fn an_explicit_table_still_stops_when_full() {
    let r = gen_cpu("lm_c6", &["--slots", "65536", "--no-trace"]);
    assert!(!r.ok);
    assert!(r.stderr.contains("checker error: table full"), "{}", r.stderr);
    assert_eq!(grows(&r.stderr), 0, "{}", r.stderr);
}

#[test]
fn auto_flags_need_an_auto_sized_table() {
    // --continue and --checkpoint take them, as they size their table the same way
    for extra in [&["--slots", "1024", "--auto-ram", "1M"][..], &["--compact", "1024", "--auto-start", "64"][..]] {
        let r = gen_cpu("lm_c6", extra);
        assert!(!r.ok, "{extra:?}");
        assert!(r.stderr.contains("cannot be used with"), "{extra:?}: {}", r.stderr);
    }
}

#[test]
fn a_checkpointed_run_grows_its_table() {
    // a checkpoint holds fingerprints, so the table it restores into can be any size
    let dir = spill_dir("checkpoint").join("ck");
    let r = gen_cpu("lm_c6", &["--checkpoint", dir.to_str().unwrap(), "--auto-start", "16", "--auto-ram", "1G"]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), LM);
    let x = &r.json["extra"];
    let n = x["auto"]["grows"].as_u64().unwrap();
    assert!(n >= 10, "{x}");
    assert_eq!(grows(&r.stderr) as u64, n, "{}", r.stderr);
    assert_eq!(r.json["checkpoint"]["mode"], "plain", "{}", r.json);
}

/// What `--continue` reports that every sizing of its table must agree on: the counts, the
/// status and each kind of failure with its count, depth and trace. Where the search first met
/// a failure in its level is left out: the spill tier, and a state that waited for room in the
/// table, know no place, so `same_places` checks it apart. So are TLC's totals where its
/// -continue stops and where each failure sits against that stop, which a spilled search does
/// not give, and `stops` checks apart
fn continued(v: &Value) -> Value {
    let mut violations = v["violations"].clone();
    for f in violations.as_array_mut().into_iter().flatten() {
        if let Some(o) = f.as_object_mut() {
            o.remove("first");
            o.remove("stopped_bfs");
            o.remove("tlc_cutoff");
        }
    }
    serde_json::json!({"counts": [v["distinct"], v["generated_all"], v["depth"]], "status": v["status"], "violations": violations})
}

/// TLC's totals where its -continue stops, for each kind of failure, with where the kind sits
/// against that stop; nulls where the search gave neither
fn stops(v: &Value) -> Vec<Value> {
    v["violations"].as_array().into_iter().flatten().map(|f| serde_json::json!([f["stopped_bfs"], f["tlc_cutoff"]])).collect()
}

/// Whether the search gave no stop: no totals and no kind placed against them
fn no_stop(stop: &Value) -> bool {
    stop[0].is_null() && stop[1].is_null()
}

/// Each place `got` gives where the search first met a failure is the one `want`, a run on a
/// fixed table that knows every place, gives
fn same_places(got: &Value, want: &Value, what: &str) {
    let firsts = |v: &Value| -> Vec<Value> { v["violations"].as_array().into_iter().flatten().map(|f| f["first"].clone()).collect() };
    let want = firsts(want);
    assert!(want.iter().all(Value::is_array), "{what}: the fixed table knows every place: {want:?}");
    for (g, w) in firsts(got).iter().zip(&want) {
        assert!(g.is_null() || g == w, "{what}: first met at {g}, the fixed table at {w}");
    }
}

#[test]
fn continue_grows_and_spills_its_table_and_keeps_every_failure() {
    // TLC -continue on TraceTwoInv: 7 generated, 3 distinct, depth 2, A and B violated once
    // each; the other models' fixed-table runs match TLC in continue_check.rs and the CLI tests
    let models = ["trace_twoinv", "continue_all", "trace_deadlock", "trace_pruned", "trace_pruned_init", "trace_hanoi", "trace_missionaries", "trace_invdepths"];
    for model in models {
        let fixed = gen_cpu(model, &["--continue", "--slots", "1048576"]);
        assert!(fixed.json.is_object(), "{model}: {}", fixed.stderr);
        let want = continued(&fixed.json);
        if model == "trace_twoinv" {
            assert_eq!(want["counts"], serde_json::json!([3, 7, 2]), "{want}");
            let names: Vec<&Value> = want["violations"].as_array().unwrap().iter().map(|f| &f["name"]).collect();
            assert_eq!(names, [&serde_json::json!("A"), &serde_json::json!("B")], "{want}");
        }
        // a deadlock stops TLC's -continue, so the fixed table says where
        if model == "trace_deadlock" {
            assert!(stops(&fixed.json).iter().any(|s| s[0].is_object() && s[1] == "stop"), "{}", fixed.json);
        }
        let grown = gen_cpu(model, &["--continue", "--auto-start", "16"]);
        assert_eq!(continued(&grown.json), want, "{model} grown: {}", grown.stderr);
        assert_eq!(stops(&grown.json), stops(&fixed.json), "{model} grown");
        same_places(&grown.json, &fixed.json, &format!("{model} grown"));
        assert_eq!(grown.ok, fixed.ok, "{model}");
        let mut spilled = 0;
        // from no budget at all, which spills before Init, up to a few tables
        for ram in ["0", "256", "1K", "4K"] {
            let dir = spill_dir(&format!("continue-{model}-{ram}"));
            let r = gen_cpu(model, &["--continue", "--auto-start", "16", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
            assert_eq!(continued(&r.json), want, "{model} {ram}: {}", r.stderr);
            same_places(&r.json, &fixed.json, &format!("{model} {ram}"));
            assert_eq!(r.ok, fixed.ok, "{model} {ram}");
            let spill = r.json["extra"]["auto"]["spilled"] == true;
            if spill {
                assert!(stops(&r.json).iter().all(no_stop), "{model} {ram}: {}", r.json);
            } else {
                assert_eq!(stops(&r.json), stops(&fixed.json), "{model} {ram}");
            }
            spilled += usize::from(spill);
            assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{model} {ram}: files left in {}", dir.display());
        }
        assert!(spilled > 0, "{model} never spilled");
    }

    // a search too big for its budget spills and still finds every state
    let dir = spill_dir("continue-lm-2M");
    let r = gen_cpu("lm_c6", &["--continue", "--auto-start", "1024", "--auto-ram", "2M", "--auto-spill-dir", dir.to_str().unwrap()]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), LM);
    assert_eq!(r.json["status"], "ok");
    assert_eq!(r.json["extra"]["auto"]["spilled"], true, "{}", r.json);
}

#[test]
fn zero_threads_run_one_and_keep_every_key_through_the_doublings() {
    // the doublings rehash on as many workers as the run has, and none would drop every key
    let r = host(&["gen-cpu-bfs", "--model", "ewd998big_n2", "--threads", "0", "--skip-liveness", "--auto-start", "16"]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), EWD);
    assert!(grows(&r.stderr) >= 10, "{}", r.stderr);
    assert_eq!(r.json["extra"]["threads"], 1, "{}", r.stdout);
}

#[test]
fn under_a_symmetry_the_compact_search_keeps_its_frontiers_order() {
    // which state of an orbit the search keeps follows the order a level's states are expanded
    // in, so the frontier's blocks keep it; lm_c6 has no SYMMETRY, and sorts them on several
    // workers, but not on one, which keeps TLC's order for the totals at a failure
    for (model, threads, want, sorted) in [("german_cmp", "4", (1107, 3281, 19), false), ("lm_c6", "4", LM, true), ("lm_c6", "1", LM, false)] {
        let r = host(&["gen-cpu-bfs", "--model", model, "--threads", threads, "--skip-liveness", "--auto-start", "16", "--auto-compact-slots", "256"]);
        assert!(r.ok, "{model} {threads}: {}", r.stderr);
        assert_eq!(counts(&r.json), want, "{model} {threads}");
        assert!(r.json["extra"]["auto"]["compact_set"]["keys"].as_u64().unwrap() > 0, "{model} {threads}: {}", r.json);
        assert_eq!(r.json["extra"]["auto"]["frontier_codec"]["sorted"].as_bool(), Some(sorted), "{model} {threads}: {}", r.json);
    }
}

#[test]
fn a_violation_past_the_compact_move_matches_the_fixed_table_on_one_worker_and_several() {
    // past the move the frontier's blocks are packed with zstd, and sorted on several workers;
    // one worker keeps TLC's order and replays the failing block in it, so the verdict, the
    // totals and the trace are the fixed table's either way
    for model in ["trace_diehard", "trace_mcdieharder", "trace_hanoi"] {
        for threads in ["1", "4"] {
            let fixed = host(&["gen-cpu-bfs", "--model", model, "--threads", threads, "--skip-liveness", "--slots", "1048576"]);
            assert!(!fixed.ok, "{model} {threads} should stop");
            // these one-word models would take the dense bitmap, which never moves
            let r = host(&["gen-cpu-bfs", "--model", model, "--threads", threads, "--skip-liveness", "--auto-start", "16", "--auto-compact-slots", "16", "--no-dense-bitmap"]);
            assert!(!r.ok, "{model} {threads} should stop");
            assert!(r.stderr.contains("fingerprint table moved to the compact set"), "{model} {threads}: {}", r.stderr);
            // the counterexample's JSON is all stdout holds, and it is the fixed table's
            assert_eq!(r.stdout, fixed.stdout, "{model} {threads}");
            assert!(r.stdout.contains("\"trace\"") || r.stdout.contains("\"steps\""), "{model} {threads}: {}", r.stdout);
            let line = |s: &str| s.lines().find(|l| l.contains("checker error:")).map(str::to_string);
            assert!(line(&r.stderr).is_some() && line(&r.stderr) == line(&fixed.stderr), "{model} {threads}: {}", r.stderr);
        }
    }
}

#[test]
fn at_the_budget_the_frontier_packs_denser_before_it_waits_on_disk_and_keeps_tlc_counts() {
    // under a budget the compact set reaches, the frontier is packed again at a dense zstd level
    // with a dictionary learnt from its blocks, and new blocks are packed so from then on; it
    // waits on disk only for what that does not free
    for (ram, level) in [("9M", "19"), ("10M", "9")] {
        let dir = spill_dir(&format!("kvs-dense-{ram}"));
        // one worker, whose frontier reaches the budget there (see the spool test above)
        let r = host(&["gen-cpu-bfs", "--model", "kvs_small", "--threads", "1", "--skip-liveness", "--auto-start", "16", "--auto-compact-slots", "4096", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap(), "--auto-frontier-level", level]);
        assert!(r.ok, "{ram}: {}", r.stderr);
        assert_eq!(counts(&r.json), KVS, "{ram}");
        let f = &r.json["extra"]["auto"]["frontier_codec"];
        assert_eq!(f["dense_level"].as_i64(), Some(level.parse().unwrap()), "{ram}: {f}");
        assert_eq!(f["sorted"].as_bool(), Some(false), "{ram}: {f}");
        assert!(f["dense_saved_bytes"].as_u64().unwrap() > 0, "{ram}: {f}");
        assert!(r.stderr.contains(&format!("the frontier packs at zstd level {level} from here")), "{ram}: {}", r.stderr);
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{ram}: files left in {}", dir.display());
    }

    let r = gen_cpu("lm_c6", &["--auto-frontier-level", "23"]);
    assert!(!r.ok && r.stderr.contains("--auto-frontier-level takes 0, or a zstd level from 1 to 22"), "{}", r.stderr);
}
