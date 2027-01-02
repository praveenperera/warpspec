//! Fast in-process metamorphic laws for `warpspec-interp`: algebraic, scoping, and
//! worker-count invariants checked in milliseconds with no CLI subprocesses or TLC jar

use std::fs;

use warpspec_interp::{Limits, Options, Report, RunConfig, Verdict, check_with};

fn run_spec(name: &str, tla: &str, cfg: &str, others: &[(&str, &str)], workers: u32) -> Report {
    let dir = tempfile::tempdir().expect("tempdir");
    for (mod_name, body) in others {
        fs::write(dir.path().join(format!("{mod_name}.tla")), body).expect("write helper module");
    }
    let tla_path = dir.path().join(format!("{name}.tla"));
    let cfg_path = dir.path().join(format!("{name}.cfg"));
    fs::write(&tla_path, tla).expect("write spec");
    fs::write(&cfg_path, cfg).expect("write cfg");
    let opts = Options {
        workers,
        ..Options::default()
    };
    check_with(
        &tla_path,
        &cfg_path,
        RunConfig::recorded(opts, Limits::default()),
    )
    .unwrap_or_else(|stop| panic!("{name}: unexpected stop: {stop:?}"))
}

#[test]
fn interval_narrowing_matches_naive_comprehension() {
    let cases = [
        ("-5..5", "-2..2"),
        ("0..10", "0..10"),
        ("0..10", "11..20"),
        ("5..1", "1..5"),
        ("1..8", "8..1"),
        ("-3..6", "-3..0"),
        ("-3..6", "3..6"),
    ];
    for (lhs, rhs) in cases {
        let tla = format!(
            "---- MODULE IntervalLaw ----\nEXTENDS Integers\nVARIABLE x\n\
             A == {lhs}\nB == {rhs}\n\
             ASSUME (A \\ B) = {{k \\in A : k \\notin B}}\n\
             ASSUME (A \\cap B) = {{k \\in A : k \\in B}}\n\
             Init == x = 0\nNext == x' = x\n====\n"
        );
        let report = run_spec("IntervalLaw", &tla, "INIT Init\nNEXT Next\n", &[], 1);
        assert!(matches!(report.verdict, Verdict::Passed));
        assert_eq!((report.stats.distinct, report.stats.generated), (1, 2));
    }
}

#[test]
fn bare_instance_is_isolated_from_unrelated_sibling_modules() {
    let sub = "---- MODULE Sub ----\nEXTENDS Integers\nHelper == 10\n====\n";
    let decoy = "---- MODULE Decoy ----\nEXTENDS Integers\nHelper == 999\n====\n";
    let tla = "---- MODULE Root ----\nEXTENDS Integers\nINSTANCE Sub\nVARIABLE x\n\
               Init == x = Helper\nNext == x' = IF x < 12 THEN x + 1 ELSE x\n\
               Inv == x <= 12\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let without_decoy = run_spec("Root", tla, cfg, &[("Sub", sub)], 1);
    let with_decoy = run_spec("Root", tla, cfg, &[("Sub", sub), ("Decoy", decoy)], 1);
    assert!(matches!(without_decoy.verdict, Verdict::Passed));
    assert!(matches!(with_decoy.verdict, Verdict::Passed));
    assert_eq!(without_decoy.stats.distinct, with_decoy.stats.distinct);
    assert_eq!(without_decoy.stats.generated, with_decoy.stats.generated);
    assert_eq!(without_decoy.stats.depth, with_decoy.stats.depth);
}

#[test]
fn single_and_multi_worker_searches_agree_on_counts_and_verdicts() {
    let tla = "---- MODULE WorkersLaw ----\nEXTENDS Integers\nVARIABLES a, b\n\
               Init == a \\in 0..2 /\\ b \\in 0..2\n\
               Next == (a' = (a + 1) % 5 /\\ b' = b) \\/ (b' = (b + 1) % 5 /\\ a' = a)\n\
               Inv == a + b < 9\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r1 = run_spec("WorkersLaw", tla, cfg, &[], 1);
    let r4 = run_spec("WorkersLaw", tla, cfg, &[], 4);
    assert!(matches!(r1.verdict, Verdict::Passed));
    assert!(matches!(r4.verdict, Verdict::Passed));
    assert_eq!(r1.stats.distinct, r4.stats.distinct);
    assert_eq!(r1.stats.generated, r4.stats.generated);
    assert_eq!(r1.stats.depth, r4.stats.depth);
}

#[test]
fn parameterized_instance_substitution_matches_direct_instance() {
    let inner = "---- MODULE Inner ----\nEXTENDS Integers\nCONSTANT c\nVARIABLE x\n\
                 Step == x' = (x + c) % 7\nOk == x < 7 /\\ c > 0\n====\n";
    let direct = "---- MODULE Direct ----\nEXTENDS Integers\nVARIABLE x\n\
                  P == INSTANCE Inner WITH c <- 2\n\
                  Init == x = 0\nNext == P!Step\nInv == P!Ok\n====\n";
    let param = "---- MODULE Param ----\nEXTENDS Integers\nVARIABLE x\n\
                 P(k) == INSTANCE Inner WITH c <- k\n\
                 Init == x = 0\nNext == P(2)!Step\nInv == P(2)!Ok\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r_direct = run_spec("Direct", direct, cfg, &[("Inner", inner)], 1);
    let r_param = run_spec("Param", param, cfg, &[("Inner", inner)], 1);
    assert!(matches!(r_direct.verdict, Verdict::Passed));
    assert!(matches!(r_param.verdict, Verdict::Passed));
    assert_eq!(r_direct.stats.distinct, r_param.stats.distinct);
    assert_eq!(r_direct.stats.generated, r_param.stats.generated);
    assert_eq!(r_direct.stats.depth, r_param.stats.depth);
}
