//! A simulation's `TLCGet("stats")` in a postcondition was a partial record that passed for
//! TLC's: it lacked `behavior`, `actions` and `levelvariance`, and its `levelmean` was the
//! states of a behavior rather than TLC's integer running mean of their levels. Then its
//! `generated`, `levelmean` and `levelvariance` read warpspec's own walks, which are not TLC's:
//! TLC picks an action and then a successor with its own generator, so even on one worker with
//! the same seed it walks other behaviors and counts other states. A field warpspec knows now
//! reads as TLC's, and the whole record, its `DOMAIN` or a field of TLC's walks stops the check
//! rather than answer what TLC does not

use crate::support::{BACKENDS, tlc, write_module};

/// The exit code and output of simulating `name` twice to depth 3 with seed 1, plus `more`
fn simulate(
    dir: &std::path::Path,
    backend: &str,
    name: &str,
    more: &[&str],
) -> (Option<i32>, String) {
    let mut args = vec!["-simulate", "num=2", "-depth", "3", "-seed", "1"];
    args.extend_from_slice(more);
    args.push(name);
    tlc(dir, backend, &args)
}

/// TLC (2026.12.04): two behaviors of 3 states each fold to `levelmean` 3, so `levelmean = 4`
/// is false (exit 10), and its `traces` is 2 (exit 0), with 7 states generated. warpspec
/// cannot know TLC's levels or generated states in general, so it stops on `levelmean` and
/// `generated` (exit 1) and answers `traces` as TLC does
#[test]
fn a_simulation_s_walk_counts_are_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let spec = "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n";
    for (name, post) in [
        ("SimLevelMean", "TLCGet(\"stats\").levelmean = 4"),
        ("SimLevelVariance", "TLCGet(\"stats\").levelvariance = 0"),
        ("SimGeneratedStat", "TLCGet(\"stats\").generated = 7"),
    ] {
        write_module(d, name, &format!("{spec}Post == {post}"));
        std::fs::write(
            d.join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
        )
        .unwrap();
    }
    write_module(
        d,
        "SimTracesOk",
        &format!("{spec}Post == TLCGet(\"stats\").traces = 2"),
    );
    std::fs::write(
        d.join("SimTracesOk.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for b in BACKENDS {
        for (name, field) in [
            ("SimLevelMean", "levelmean"),
            ("SimLevelVariance", "levelvariance"),
            ("SimGeneratedStat", "generated"),
        ] {
            let (code, text) = simulate(d, b, name, &[]);
            assert_eq!(code, Some(1), "{b} {name}: {text}");
            assert!(
                text.contains(&format!("TLCGet(\"stats\").{field} in a POSTCONDITION: "))
                    && text.contains("which warpspec's walks do not reproduce")
                    && !text.contains("is false"),
                "{b} {name}: {text}"
            );
        }

        let (code, text) = simulate(d, b, "SimTracesOk", &[]);
        assert_eq!(code, Some(0), "{b}: {text}");
        assert!(
            text.contains("The number of states generated: 7") && !text.contains("Postcondition"),
            "{b}: {text}"
        );
    }
}

/// TLC (2026.12.04): its record holds `behavior` and `actions`, so `Ops!Post` is false (exit
/// 10), and comparing the whole record holds (exit 0); warpspec knows neither field, so
/// both stop the check (exit 1) rather than answer from a partial record
#[test]
fn a_simulation_s_whole_stats_record_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let spec = "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x";
    write_module(d, "SimExternalStats", spec);
    std::fs::write(d.join("SimExternalStats.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    write_module(
        d,
        "Ops",
        "EXTENDS TLC\nPost == ~(\"behavior\" \\in DOMAIN TLCGet(\"stats\"))",
    );
    write_module(
        d,
        "SimDomainStats",
        &format!("{spec}\nPost == ~(\"behavior\" \\in DOMAIN TLCGet(\"stats\"))"),
    );
    std::fs::write(
        d.join("SimDomainStats.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    write_module(
        d,
        "SimWholeStats",
        &format!("{spec}\nPost == TLCGet(\"stats\").traces = 2 /\\ TLCGet(\"stats\") # [a |-> 1]"),
    );
    std::fs::write(
        d.join("SimWholeStats.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for b in BACKENDS {
        let (code, text) = simulate(d, b, "SimExternalStats", &["-postCondition", "Ops!Post"]);
        assert_eq!(code, Some(1), "{b}: {text}");
        assert!(
            text.contains("-postCondition") && !text.contains("is false"),
            "{b}: {text}"
        );
        for name in ["SimDomainStats", "SimWholeStats"] {
            let (code, text) = simulate(d, b, name, &[]);
            assert_eq!(code, Some(1), "{b} {name}: {text}");
            assert!(
                text.contains("TLCGet(\"stats\") in a POSTCONDITION: its field")
                    && text.contains("is not known")
                    && !text.contains("is false"),
                "{b} {name}: {text}"
            );
        }
    }
}

/// TLC (2026.12.05) under `-simulate num=5 -depth 3`: the first behavior breaks Inv, exit 12,
/// and the postcondition prints `<<"POST-TRACES", 5>>`, a count of the behaviors TLC's workers
/// walked before one failed, which warpspec's walks do not reproduce. The verdict and trace
/// stay and `traces` is refused rather than answered from warpspec's own walks
#[test]
fn a_failed_simulation_s_traces_are_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_module(
        d,
        "SimFailTraces",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == x = 0\n\
         Post == PrintT(<<\"POST-TRACES\", TLCGet(\"stats\").traces>>)",
    );
    std::fs::write(
        d.join("SimFailTraces.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for b in BACKENDS {
        for workers in ["1", "4"] {
            let (code, text) = tlc(
                d,
                b,
                &[
                    "-workers",
                    workers,
                    "-simulate",
                    "num=5",
                    "-depth",
                    "3",
                    "-seed",
                    "1",
                    "SimFailTraces",
                ],
            );
            assert_eq!(code, Some(12), "{b} {workers}: {text}");
            assert!(
                text.contains("Error: Invariant Inv is violated.")
                    && text.contains("TLCGet(\"stats\").traces in a POSTCONDITION: ")
                    && text.contains("counts the behaviors it walked before one failed")
                    && !text.contains("POST-TRACES"),
                "{b} {workers}: {text}"
            );
        }
    }
}

/// TLC (2026.12.05): `-simulate num=0` and `num=-3` walk one behavior per worker, as a worker
/// checks its count only after each, so `traces` is 1 with one worker; `config.traces` is
/// still num times the workers, -6 with two
#[test]
fn a_simulation_count_of_zero_or_less_walks_one_behavior_a_worker() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_module(
        d,
        "SimZero",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
         Post == PrintT(<<\"POST\", TLCGet(\"stats\").traces, TLCGet(\"config\").traces>>)",
    );
    std::fs::write(
        d.join("SimZero.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for b in BACKENDS {
        for (workers, num, want) in [
            ("1", "num=0", "<<\"POST\", 1, 0>>"),
            ("2", "num=-3", "<<\"POST\", 2, -6>>"),
        ] {
            let (code, text) = tlc(
                d,
                b,
                &[
                    "-workers",
                    workers,
                    "-simulate",
                    num,
                    "-depth",
                    "3",
                    "-seed",
                    "1",
                    "SimZero",
                ],
            );
            assert_eq!(code, Some(0), "{b} {num}: {text}");
            assert!(text.contains(want), "{b} {num}: {text}");
        }
    }
}
