//! Comparing an interval of more than 2^31 - 1 members (TLC 2026.11.28). TLC's
//! `IntervalValue.equals` takes its own size first, which stops it on such an interval
//! whatever it is compared with, and sizes the other interval only when its own is empty, so
//! `(0..5) = (0..2147483647)` is FALSE while the reverse stops TLC. The generator once
//! compared two intervals by their bounds alone, so every compiled tier and the default
//! backend passed `(0..2147483647) = (0..2147483647)`, where TLC stops with exit 75

use serde_json::json;

use crate::support::{
    BACKENDS, Run, Tlc, Verdict, assert_report, assert_run, assert_verdict, check_modes_with_args,
    for_each_fixture_run,
};

#[test]
fn an_interval_tlc_cannot_size_stops_the_comparison_on_every_run() {
    let first = [json!({"x": 0})];
    let error = Tlc::Successor(75, "next_evaluation", &first);
    for (module, want) in [
        ("OversizeEq", error),
        ("OversizeNeq", error),
        // the small left interval is unequal without sizing the right one
        ("OversizeRight", Tlc::Deadlock(&first)),
        // a tuple keeps the interval as it is until the comparison sizes it
        ("OversizeTuple", error),
    ] {
        for_each_fixture_run(module, &["--tlc-ints"], |run, code, v| {
            let at = format!("{module} on {run:?}");
            match run {
                Run::Interp | Run::AutoCold | Run::AutoWarm => {
                    assert_report(&at, code, v, &want);
                }
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
                    assert_eq!(v["error"].get("reason"), None, "{at}: {v}");
                    assert_eq!(
                        v["error"]["message"], "an interval of 2147483648 is too large",
                        "{at}: {v}"
                    );
                    assert_eq!(v["prints"], json!([]), "{at}: {v}");
                    for field in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                        assert!(v[field].is_null(), "{at}: {v}");
                    }
                }
            }
        });
    }
}

/// TLC reads no numeral past 2^31 - 1, so it checks the first spec's differences at 32 bits
/// (exit 0, 1 distinct, 2 generated). At 64 bits the same differences hold at the ends of
/// WarpSpec's integers, and one of two intervals of 2^64 members is found without listing either
#[test]
fn a_difference_of_intervals_is_exact_at_the_last_integers() {
    let spec = |lo: &str, hi: &str, whole: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nLo == {lo}\nHi == {hi}\nASSUME (Lo..Lo + 10) \\ (Lo..Lo + 10) = {{}}\nASSUME (Hi - 10..Hi) \\ (Hi - 10..Hi) = {{}}\nASSUME (Lo..Lo + 2) \\ (Lo + 1..Hi) = {{Lo}}\nASSUME (Hi - 2..Hi) \\ (Lo..Hi - 1) = {{Hi}}\n{whole}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\n";
    let narrow = spec("-2147483647 - 1", "2147483647", "");
    assert_verdict("32 bits", &narrow, cfg, &[], Verdict::Ok(1, 2));
    let whole = "ASSUME (Lo..Hi) \\ (Lo..Hi) = {}\nASSUME (Lo..Hi) \\ (Lo + 1..Hi - 1) = {Lo, Hi}";
    let wide = spec("-9223372036854775807 - 1", "9223372036854775807", whole);
    assert_verdict("64 bits", &wide, cfg, &[], Verdict::Ok(1, 2));
}

/// TLC draws from `1..2147483647` (exit 0) and stops on `0..2147483647`, whose size does not
/// fit its integers (exit 10). Without `--tlc-ints` every interval of 64-bit integers is drawn
/// from, and sixteen draws of 10^19 members are not all the same
#[test]
fn a_random_element_of_a_wide_interval_is_one_of_its_members() {
    let spec = |asserts: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x' = x\nLo == -5000000000000000000\nHi == 5000000000000000000\n{asserts}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\n";
    let wide = spec(
        "ASSUME \\A i \\in 1..16 : RandomElement(Lo..Hi) \\in Lo..Hi\nASSUME Cardinality({RandomElement(Lo..Hi) : i \\in 1..16}) > 1\nASSUME RandomElement((-9223372036854775807 - 1)..9223372036854775807) \\in Int\nASSUME RandomElement(0..2147483647) \\in 0..2147483647",
    );
    assert_verdict("64 bits", &wide, cfg, &[], Verdict::Ok(1, 2));

    let narrow = |lo: u32| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nASSUME RandomElement({lo}..2147483647) \\in {lo}..2147483647\n====\n"
        )
    };
    for backend in BACKENDS {
        for (at, (code, v)) in check_modes_with_args(&narrow(1), cfg, &[], backend, &["--tlc-ints"])
        {
            assert_run(&at, code, &v, Verdict::Ok(1, 2));
        }
        for (at, (code, v)) in check_modes_with_args(&narrow(0), cfg, &[], backend, &["--tlc-ints"])
        {
            assert_run(&at, code, &v, Verdict::Error(10));
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(
                message.contains(
                    "Size of interval value exceeds the maximum representable size (32bits): 0..2147483647."
                ),
                "{at}: {v}"
            );
        }
    }
}
