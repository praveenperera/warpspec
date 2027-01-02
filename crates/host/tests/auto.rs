//! The CPU search's own table, without `--slots` or `--compact`: it grows only as far as the
//! states need, and past a tiny budget goes on in files. Counts, verdicts and counterexamples
//! must match TLC's and the fixed-table search's, and the spill directory must be empty once
//! the run ends

mod support;

use support::{Counts, End, Job, Ran, fresh, listing, path};
use warpspec_abi::CapacityKind;
use warpspec_abi::wire::claim::Stop;

/// TLC v1.8.0: results/tlc/ewd998big-n2-w8.log, lm-c6-w24.log and kvs-safety-small-w8.log
const EWD: Counts = (16_354, 83_308, 35);
const LM: Counts = (724_274, 2_729_079, 61);
const KVS: Counts = (3_409_605, 56_349_379, 23);

/// `job` under a budget of `ram` bytes, whose files must go when it ends
fn budgeted(job: Job, name: &str, ram: u64) -> Ran {
    let dir = fresh("auto", name);
    let ran = job.flags(&["--spill", path(&dir), "--spill-ram", &ram.to_string()]).run();
    assert_eq!(listing(&dir), Vec::<String>::new(), "{name}");
    ran
}

#[test]
fn a_one_word_model_keeps_a_bitmap_unless_it_is_asked_for_a_table() {
    for (flags, kind) in [(&[][..], "bitmap"), (&["--no-dense-bitmap"], "narrow"), (&["--fp128"], "wide")] {
        let ran = Job::new("ewd998big_n2").workers(4).flags(flags).run();
        assert_eq!(ran.passed(), EWD, "{flags:?}");
        assert_eq!(ran.index()["kind"], kind, "{flags:?}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_small_model_takes_little_memory() {
    for flags in [&[][..], &["--no-dense-bitmap"]] {
        let (ran, peak) = Job::new("ewd998big_n2").workers(4).flags(flags).run_and_measure();
        assert_eq!(ran.passed(), EWD, "{flags:?}");
        assert!(peak < 64 << 20, "{flags:?}: {peak} bytes");
        // the process alone takes more than this, so a smaller reading measured nothing
        assert!(peak > 1 << 20, "{flags:?}: {peak} bytes");
    }
}

#[test]
fn past_the_budget_the_search_spills_and_keeps_tlc_counts() {
    for (model, ram, flags, want) in [
        ("ewd998big_n2", 64 << 10, &["--no-dense-bitmap"][..], EWD),
        ("lm_c6", 2 << 20, &["--no-dense-bitmap"], LM),
        ("lm_c6", 2 << 20, &["--fp128"], LM),
        ("lm_c6", 4 << 20, &["--no-dense-bitmap"], LM),
        ("kvs_small", 8 << 20, &["--no-dense-bitmap"], KVS),
    ] {
        for workers in [1, 4] {
            let name = format!("{model}-{ram}-{workers}{}", flags.concat());
            let ran = budgeted(Job::new(model).workers(workers).flags(flags), &name, ram);
            assert_eq!(ran.passed(), want, "{name}");
            let index = ran.index();
            assert_eq!(index["kind"], "spill", "{name}: {index}");
            assert!(index["flushes"].as_u64().unwrap() > 0, "{name}: {index}");
            assert!(index["file_runs"].as_u64().unwrap() > 0, "{name}: {index}");
        }
    }
}

#[test]
fn symmetry_keeps_its_counts_past_the_budget() {
    for (model, ram) in [("voting", 512), ("german_cmp", 4 << 10), ("german_control", 4 << 10), ("kvs_medium", 2 << 20)] {
        let want = Job::new(model).run().passed();
        assert_eq!(Job::new(model).workers(4).run().passed(), want, "{model} on 4 workers");
        let spilled = budgeted(Job::new(model).workers(4), &format!("sym-{model}"), ram);
        assert_eq!(spilled.passed(), want, "{model} spilled");
        assert_eq!(spilled.index()["kind"], "spill", "{model}");
    }
}

#[test]
fn violations_past_the_spill_point_match_the_fixed_table() {
    // budgets from none at all (the search spills before Init) up to a few tables, so the
    // spill comes before, at or after the failing level
    for model in ["trace_diehard", "trace_deadlock", "trace_twoinv", "trace_hanoi"] {
        let fixed = Job::new(model).workers(4).flags(&["--slots", "1048576"]).run();
        assert!(!fixed.safety().1.is_empty(), "{model}");
        for ram in [0, 256, 1 << 10, 4 << 10] {
            let ran = budgeted(Job::new(model).workers(4), &format!("{model}-{ram}"), ram);
            assert_eq!(ran.end(), fixed.end(), "{model} {ram}");
            assert_eq!(ran.counts(), fixed.counts(), "{model} {ram}");
        }
    }
}

#[test]
fn an_explicit_table_still_stops_when_full() {
    let end = Job::new("lm_c6").workers(4).flags(&["--slots", "65536"]).run().end();
    assert!(matches!(&end, End::Stopped(Stop::Capacity { limit: CapacityKind::TableFull, .. })), "{end:?}");
}
