use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use warpspec_interp::{
    ConformOptions, Limits, MonotonicClock, Options, RunConfig, SimOptions, Stop, Verdict,
    check_source, conform_source, simulate_source,
};

const CFG: &str = "INIT Init\nNEXT Next\n";
const COUNTER: &str = r#"---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
===="#;

#[test]
fn advancing_clock_enforces_max_elapsed() {
    let ms = AtomicU64::new(0);
    let opts = Options {
        clock: MonotonicClock::from_millis(move || ms.fetch_add(10, Ordering::Relaxed)),
        ..Options::default()
    };
    let report = check_source("M", COUNTER, CFG, &[], &opts, Limits::default()).unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!((report.stats.generated, report.stats.distinct), (3, 2));
    assert!(report.stats.seconds > 0.0);

    let limits = Limits {
        max_elapsed: Some(Duration::from_millis(1)),
        ..Limits::default()
    };
    assert_eq!(
        check_source("M", COUNTER, CFG, &[], &opts, limits).unwrap_err(),
        Stop::Limit("longer than 1 ms".into())
    );
}

#[test]
fn explicit_stack_budget_refuses_deep_recursion() {
    let source = r#"---- MODULE M ----
EXTENDS Integers
VARIABLE x
RECURSIVE Descend(_)
Descend(n) == IF n = 0 THEN 0 ELSE Descend(n - 1)
Init == x = 0
Next == x' = Descend(x + 5000)
===="#;
    let opts = Options {
        stack_bytes: Some(128 << 10),
        ..Options::default()
    };
    let err = check_source("M", source, CFG, &[], &opts, Limits::default()).unwrap_err();
    assert_eq!(
        err,
        Stop::Unsupported("evaluation recursed deeper than the interpreter allows".into())
    );

    #[cfg(target_arch = "wasm32")]
    assert_eq!(
        check_source(
            "M",
            source,
            CFG,
            &[],
            &Options::default(),
            Limits::default()
        )
        .unwrap_err(),
        err
    );

    let shallow = source.replace("5000", "0");
    let report = check_source(
        "M",
        &shallow,
        CFG,
        &[],
        &Options::default(),
        Limits::default(),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!((report.stats.generated, report.stats.distinct), (2, 1));
}

#[test]
fn text_source_supports_simulation_and_conformance() {
    let config = || RunConfig::recorded(Options::default(), Limits::default());
    let sim = SimOptions {
        traces: 1,
        depth: 2,
        seed: 1,
        startup_seed: 1,
        replay: None,
        refuse_draws: false,
        file: None,
        workers: 1,
        per_worker: None,
    };
    let report = simulate_source("M", COUNTER, CFG, &[], &sim, config()).unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(report.stats.traces_completed, 1);
    assert_eq!(report.stats.max_depth_reached, 2);

    let conform = ConformOptions {
        log_text: "{\"x\": 0}\n{\"x\": 1}\n".into(),
        hidden: 0,
        stutter: false,
        invariants: true,
        max_frontier: 16,
        nearest: 1,
        behavior: false,
    };
    let report = conform_source("M", COUNTER, CFG, &[], &conform, config()).unwrap();
    assert_eq!(report["verdict"], "conforms");
}

#[cfg(target_arch = "wasm32")]
#[test]
fn browser_sandbox_refuses_ambient_host_operations() {
    let options = Options {
        workers: 4,
        ..Options::default()
    };
    assert_eq!(options.tlc_workers(), 1);
    let limits = Limits {
        max_elapsed: Some(Duration::from_secs(1)),
        ..Limits::default()
    };
    assert_eq!(
        check_source("M", COUNTER, CFG, &[], &options, limits).unwrap_err(),
        Stop::Unsupported("a time limit on wasm32 requires an injected clock".into())
    );
    for (module, expression) in [
        ("IOUtils", "IOEnv.PATH"),
        ("IOUtils", "IOExec(\"unused\")"),
        ("IOUtils", "IODeserialize(\"unused\", FALSE)"),
        ("IOUtils", "IOSerialize(0, \"unused\", FALSE)"),
        ("CSV", "CSVRecords(\"unused\")"),
        ("CSV", "CSVWrite(\"%s\", <<0>>, \"unused\")"),
        ("Json", "JsonDeserialize(\"unused\")"),
        ("Json", "JsonSerialize(\"unused\", 0)"),
        ("CBOR", "CBORDeserialize(\"unused\")"),
        ("CBOR", "CBORSerialize(\"unused\", 0)"),
        ("TLC", "JavaTime"),
    ] {
        let src = format!(
            "---- MODULE M ----\nEXTENDS {module}\nVARIABLE x\n\
             Init == x = {expression}\nNext == UNCHANGED x\n===="
        );
        let stop = check_source("M", &src, CFG, &[], &options, Limits::default()).unwrap_err();
        assert!(
            matches!(stop, Stop::Unsupported(ref why) if why.ends_with("not available on wasm32")),
            "{expression}: {stop:?}"
        );
    }

    let src = "---- MODULE M ----\nEXTENDS Json\nVARIABLE x\n\
               Init == x = ToJson(0)\nNext == UNCHANGED x\n====";
    let report = check_source("M", src, CFG, &[], &options, Limits::default()).unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!((report.stats.generated, report.stats.distinct), (2, 1));
}
