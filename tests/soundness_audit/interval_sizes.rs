//! Comparing an interval of more than 2^31 - 1 members (TLC 2026.11.28). TLC's
//! `IntervalValue.equals` takes its own size first, which stops it on such an interval
//! whatever it is compared with, and sizes the other interval only when its own is empty, so
//! `(0..5) = (0..2147483647)` is FALSE while the reverse stops TLC. The generator once
//! compared two intervals by their bounds alone, so every compiled tier and the default
//! backend passed `(0..2147483647) = (0..2147483647)`, where TLC stops with exit 75

use serde_json::json;

use crate::support::{Run, Tlc, assert_report, for_each_fixture_run};

#[test]
fn an_interval_tlc_cannot_size_stops_the_comparison_on_every_run() {
    let first = [json!({"x": 0})];
    let error = Tlc::Successor(75, "next_evaluation", &first);
    for (module, want) in [
        ("OversizeEq", error),
        ("OversizeNeq", error),
        // the small left interval is unequal without sizing the right one
        ("OversizeRight", Tlc::Deadlock(&first)),
        // the interpreter cannot keep the oversized interval inside a tuple
        ("OversizeTuple", Tlc::Refused),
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
