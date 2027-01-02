//! Specs on which the interpreter once departed from TLC, each with what TLC 2026.11.28
//! reports for it: a verdict, TLC's counts, or the cfg error TLC stops with

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use serde_json::{Value as Json, json};
use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::ReplayCheck;

#[path = "support/effects.rs"]
mod effects;

use warpspec_interp::{
    AfterAssigned, Cancel, ConfigError, ConfigFault, InitCount, InitDiagnostic, InitStep,
    InitTotals, InitialContext, IntegerPolicy, InvariantErrorAt, Limits, NextCause, Options,
    PossibleRegisters, PropertyKind, Pruner, Replay, Report, SpecError, StateCheck, Stop, Verdict,
    check,
};

fn spec(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/specs/{name}.tla"))
}

fn cfg(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/specs/{name}.cfg"))
}

/// Checks `module` under `config` with no limits
fn run_with(module: &str, config: &str, opts: &Options) -> Result<Report, Stop> {
    check(&spec(module), &cfg(config), opts, Limits::default())
}

fn run(name: &str) -> Result<Report, Stop> {
    run_with(name, name, &Options::default())
}

/// Select TLC's size limit for cases where the overflow itself is observable
fn tlc_integers() -> Options {
    Options {
        integers: IntegerPolicy::Tlc32,
        ..Options::default()
    }
}

fn violated(r: Result<Report, Stop>) -> String {
    match r {
        Ok(Report {
            verdict: Verdict::Violated { invariant },
            ..
        }) => invariant,
        other => panic!("expected a violation, got {other:?}"),
    }
}

fn config(fault: ConfigFault, message: &str) -> Stop {
    Stop::Config(ConfigError::new(fault, message))
}

fn config_error(r: Result<Report, Stop>) -> String {
    match r {
        Err(
            Stop::Config(ConfigError { message: m, .. }) | Stop::ConstantCheck { message: m, .. },
        ) => m,
        other => panic!("expected a cfg error, got {other:?}"),
    }
}

#[test]
fn a_cfg_replacement_outranks_a_value_in_either_order() {
    // `N = 0` and `N <- Replacement`, written in both orders: TLC takes x = 1
    assert_eq!(violated(run("SubstOverValue")), "Inv");
    assert_eq!(
        violated(run_with(
            "SubstOverValue",
            "SubstOverValueRev",
            &Options::default()
        )),
        "Inv"
    );
}

#[test]
fn a_selector_of_the_whole_definition_ignores_its_replacement() {
    // D!: is D's own body, 1, though the cfg replaces D by 2
    assert_eq!(violated(run("SelectorReplaced")), "Inv");
}

#[test]
fn arguments_and_function_values_are_evaluated_only_where_used() {
    // Ignore's argument never runs its TLCSet, and F[1] builds only F's first value
    assert_eq!(violated(run("LazyArgs")), "Inv");
    assert_eq!(violated(run("LazyFcn")), "Inv");
}

#[test]
fn a_boxed_property_is_named_as_tlc_names_it() {
    // `Prop == []Safe` reports Safe, `Prop == [](x = 0)` reports Prop
    assert_eq!(violated(run("PropBox")), "Safe");
    assert_eq!(violated(run("PropInline")), "Prop");
}

#[test]
fn skipping_liveness_keeps_the_boxed_conjuncts_of_a_mixed_property() {
    // with liveness on, `[]Safe` fails before the temporal conjunct's verdict, as TLC
    // reports it (exit 12)
    assert_eq!(violated(run("MixedProp")), "Safe");
    let opts = Options {
        skip_liveness: true,
        ..Options::default()
    };
    let r = run_with("MixedProp", "MixedProp", &opts);
    let notes = r.as_ref().map(|r| r.notes.clone()).unwrap_or_default();
    assert_eq!(violated(r), "Safe");
    assert!(
        notes
            .iter()
            .any(|n| n.contains("PROPERTY Prop not checked")),
        "{notes:?}"
    );
}

#[test]
fn assert_evaluates_its_message_on_an_initial_state() {
    // `Assert(TRUE, 1 \div x)` at x = 0: TLC fails computing the initial states (exit 75)
    match run("AssertMsg") {
        Ok(Report {
            verdict:
                Verdict::InvariantError {
                    invariant,
                    message,
                    at,
                    ..
                },
            ..
        }) => {
            assert_eq!(invariant, "Inv");
            assert!(matches!(at, InvariantErrorAt::Initial(_)), "{at:?}");
            assert!(message.contains("\\div"), "{message}");
        }
        other => panic!("expected an invariant error, got {other:?}"),
    }
}

#[test]
fn unchanged_evaluates_its_operands_in_order() {
    // `UNCHANGED <<x + y, x, y>>` reads x' before it is set
    match run("UnchangedOrder") {
        Ok(Report {
            verdict: Verdict::NextError { message, .. },
            ..
        }) => assert_eq!(
            message.to_string(),
            "In evaluation, the identifier x is either undefined or not an operator.\nline 6, col 21 to line 6, col 21 of module UnchangedOrder"
        ),
        other => panic!("expected an error in Next, got {other:?}"),
    }
}

#[test]
fn a_constant_init_next_or_false_invariant_is_a_cfg_error() {
    assert_eq!(
        config_error(run("ConstInit")),
        "The initial predicate Init cannot be a constant."
    );
    assert_eq!(
        config_error(run("ConstNext")),
        "The next state action Next cannot be a constant."
    );
    assert_eq!(
        config_error(run("ConstInvBad")),
        "The invariant of Inv is equal to FALSE"
    );
}

#[test]
fn substitution_chains_and_recursion_stop_cleanly() {
    assert_eq!(
        config_error(run("SubstChain")),
        "In the configuration file, the identifier B appears\non the right-hand side of a <- after already appearing on the\nleft-hand side of one."
    );
    // TLC overflows its stack on `A <- B` with `B == A + 1`; the interpreter declines at its
    // depth limit, in a debug build too, rather than overflow
    match run("SubstRec") {
        Err(Stop::Unsupported(m)) => assert!(m.contains("deeper"), "{m}"),
        other => panic!("expected a refusal, got {other:?}"),
    }
}

#[test]
fn real_is_declined_and_empty_products_are_finite() {
    match run("RealSet") {
        Err(Stop::Unsupported(m)) => assert!(m.contains("Real"), "{m}"),
        other => panic!("expected a refusal, got {other:?}"),
    }
    // `~IsFiniteSet(Seq(1..0))` and `~IsFiniteSet({} \X Nat)` are false
    let empty = |c: &str| violated(run_with("FiniteEmpty", c, &Options::default()));
    assert_eq!(empty("SeqEmptyInterval"), "SeqEmpty");
    assert_eq!(empty("ProductEmpty"), "ProductEmpty");
}

#[test]
fn a_chain_of_let_definitions_each_naming_the_last_twice_is_levelled_once_per_definition() {
    // D30 == D29 \/ D29, ..., D1 == D0 \/ D0: SANY's level walk reads both operands of
    // each, so a walk that keeps no LET definition's level reads 2^30 paths; TLC finds no
    // error, with 2 states generated and 1 distinct
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(run("LetChain").map(|r| (r.verdict, r.stats.generated, r.stats.distinct)));
    });
    let r = rx
        .recv_timeout(Duration::from_secs(60))
        .expect("LetChain checks within a minute");
    assert_eq!(r.expect("LetChain checks"), (Verdict::Passed, 2, 1));
}

#[test]
fn repeated_initial_states_count_as_generated() {
    // `x \in 0..1 \/ x \in 0..2`: TLC generates 5 initial states, 3 distinct, then 3 more
    let r = run("InitDup").expect("InitDup checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (
            r.stats.init,
            r.stats.generated,
            r.stats.distinct,
            r.stats.depth,
            r.stats.queue
        ),
        (
            Some(InitCount {
                generated: 5,
                distinct: 3
            }),
            8,
            3,
            1,
            0
        )
    );
}

#[test]
fn a_parameter_bound_to_a_primed_variable_assigns_it() {
    // `Set(x')` assigns x' = 1, under ENABLED too, so the invariant fails at x = 1
    assert_eq!(violated(run("ParamPrimed")), "Inv");
}

#[test]
fn the_limits_hold_inside_init_and_a_wide_fanout() {
    let limits = Limits {
        max_distinct: Some(2),
        max_elapsed: Some(Duration::from_secs(1)),
        ..Limits::default()
    };
    for name in ["InitFan", "NextFan"] {
        let start = Instant::now();
        let r = check(&spec(name), &cfg(name), &Options::default(), limits.clone());
        assert!(matches!(r, Err(Stop::Limit(_))), "{name}: {r:?}");
        // a debug build stops within a few seconds rather than finishing the search
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{name}: {:?}",
            start.elapsed()
        );
    }
}

#[test]
fn a_search_its_caller_gives_up_stops_with_its_limit() {
    // with no state or time limit, InitFan's billion initial states run on until the caller
    // gives the search up, from another thread or before it starts
    for (name, early) in [("InitFan", false), ("InitFan", true)] {
        let cancel = Cancel::default();
        let limits = Limits {
            cancel: Some(cancel.clone()),
            ..Limits::default()
        };
        if early {
            cancel.cancel();
        }
        let giver = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(50));
            cancel.cancel();
        });
        let start = Instant::now();
        let r = check(&spec(name), &cfg(name), &Options::default(), limits);
        giver.join().expect("the thread giving the search up");
        match r {
            Err(Stop::Limit(why)) => assert_eq!(why, "given up by its caller", "{name}"),
            r => panic!("{name}: {r:?}"),
        }
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{name}: {:?}",
            start.elapsed()
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_search_stops_short_of_the_memory_it_may_hold() {
    use warpspec_interp::MemoryLimit;
    // InitFan's billion initial states pass the 64 MiB the search may add to its resident set
    let limits = Limits {
        memory: MemoryLimit {
            address_space: None,
            resident_growth: Some(64 << 20),
        },
        ..Limits::default()
    };
    let r = check(
        &spec("InitFan"),
        &cfg("InitFan"),
        &Options::default(),
        limits,
    );
    match r {
        Err(Stop::Memory(why)) => assert!(why.contains("near the 64 MiB it may add"), "{why}"),
        r => panic!("{r:?}"),
    }
}

#[test]
fn a_function_keeps_the_form_of_the_domain_it_was_built_on() {
    // TLC 2026.11.28: `[i \in {1, 2} |-> 0]` equals <<0, 0>>, but its domain prints as
    // {1, 2}, so `ToString(DOMAIN x) = "1..2"` fails on the initial state
    assert_eq!(violated(run("DomainFalsePass")), "Inv");
    assert_eq!(passed("DomainStyle"), (1, 2, 1));
    assert_eq!(passed("DomainForms"), (4, 5, 4));
}

#[test]
fn an_init_error_says_whether_init_or_a_state_check_raised_it() {
    // only an error evaluating Init itself leaves TLC's totals with the search
    let at = |name: &str| match run(name).map(|r| r.verdict) {
        Ok(Verdict::InitError { at, .. }) => at,
        r => panic!("{name}: {r:?}"),
    };
    assert_eq!(at("InitPredicateListed"), InitStep::Predicate);
    // TLC's second pass raises membership in `{"a"}`, which Init writes in place, as a
    // `FingerprintException`, which it counts past, every one of the 3 initial states
    assert_eq!(
        at("InitConstraintListed"),
        InitStep::State(StateCheck::Constraint, InitTotals::Replayed(3))
    );
    // `x \div 0` in an initial state's invariant is a standard module's error, which keeps
    // TLC's totals
    assert!(matches!(
        run("InitInvErr").map(|r| r.verdict),
        Ok(Verdict::InvariantError {
            at: InvariantErrorAt::Initial(InitTotals::SoFar),
            ..
        })
    ));
}

#[test]
fn a_cfg_replacement_of_a_native_operator_is_called() {
    // `MapThenFoldSet <- Replacement`: TLC calls Replacement, 42, rather than Folds' 3
    assert_eq!(violated(run("NativeOverride")), "Inv");
}

#[test]
fn an_unused_action_argument_is_never_evaluated() {
    // A(TLCSet(0, 1)) never uses its argument, so TLC never sets the register to 1
    assert_eq!(violated(run("LabelUnusedPass")), "Inv");
}

/// `name`'s distinct, generated and depth under `after`, which must pass
fn passed_after(name: &str, after: AfterAssigned) -> (u64, u64, u64) {
    let opts = Options {
        after_assigned: after,
        ..Options::default()
    };
    let r = run_with(name, name, &opts).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
    assert_eq!(r.verdict, Verdict::Passed, "{name} under {after:?}");
    (r.stats.distinct, r.stats.generated, r.stats.depth)
}

/// The values of `x` along a report's trace
fn trace_xs(r: &Report) -> Vec<Json> {
    let trace = r.trace.as_ref().expect("a trace");
    trace.json["trace"]
        .as_array()
        .expect("trace states")
        .iter()
        .map(|t| t["vars"]["x"].clone())
        .collect()
}

#[test]
fn next_tests_the_rest_as_a_boolean_once_every_variable_is_assigned() {
    use AfterAssigned::{Test, Walk};
    // by default TLC evaluates what is left of Next as a Boolean once x' is assigned, and
    // under -nowarning keeps walking it (TLC 2026.11.28: default, then -nowarning, each
    // distinct, generated and depth)
    for (name, test, walk) in [
        ("NextAfterPlain", (1, 2, 1), (1, 3, 1)),
        ("PlainOr", (1, 2, 1), (1, 3, 1)),
        // the \A instances after the first are conjuncts too
        ("CompletesForAll", (1, 2, 1), (1, 7, 1)),
    ] {
        assert_eq!(passed_after(name, Test), test, "{name}");
        assert_eq!(passed_after(name, Walk), walk, "{name} under -nowarning");
    }
    // a disjunct after one that holds is never evaluated, so the Assert in it never fails
    // (TLC: exit 0, 2 generated); walked, the second disjunct raises it (exit 14)
    assert_eq!(passed_after("UniversalErr", Test), (1, 2, 1));
    let walked = run_with(
        "UniversalErr",
        "UniversalErr",
        &Options {
            after_assigned: Walk,
            ..Options::default()
        },
    );
    assert!(
        matches!(&walked, Ok(r) if matches!(
            r.verdict,
            Verdict::NextError {
                cause: NextCause::Assert,
                ..
            }
        )),
        "{walked:?}"
    );
    // only the first TLCSet disjunct runs, so x = 1 steps back to x = 1 (TLC: exit 0, 3
    // generated, 2 distinct); walked, the second leaves the register at 2 and x = 1 steps to
    // x = 2 (exit 12 on 0 -> 1 -> 2)
    assert_eq!(passed_after("NextEffectsPass", Test), (2, 3, 2));
    let walk = Options {
        after_assigned: Walk,
        ..Options::default()
    };
    let r = run_with("NextEffectsPass", "NextEffectsPass", &walk).expect("NextEffectsPass checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(trace_xs(&r), [json!(0), json!(1), json!(2)]);
    // one TLCSet per step leaves the register at 2 at x = 2 (TLC: exit 12 on 0 -> 1 -> 2);
    // walked, each runs and Inv reads 3 at the first x = 2 (exit 0, 5 generated, 3 distinct)
    let r = run("AfterAssigned").expect("AfterAssigned checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(trace_xs(&r), [json!(0), json!(1), json!(2)]);
    assert_eq!(passed_after("AfterAssigned", Walk), (3, 5, 3));
}

#[test]
fn the_finiteness_of_a_difference_of_infinite_sets_is_tlcs_error() {
    // TLC cannot tell whether Nat \ Nat is finite and stops with exit 75
    match run("InfiniteDiff") {
        Ok(Report {
            verdict:
                Verdict::InvariantError {
                    invariant,
                    message,
                    at: InvariantErrorAt::Initial(_),
                    ..
                },
            ..
        }) => {
            assert_eq!(invariant, "Inv");
            assert!(message.contains("is finite"), "{message}");
        }
        other => panic!("expected TLC's error, got {other:?}"),
    }
}

#[test]
fn a_false_assert_in_next_is_told_apart() {
    // TLC exits 14 for it, rather than its 75 for another error computing a successor
    match run("AssertNext") {
        Ok(Report {
            verdict: Verdict::NextError { action, cause, .. },
            ..
        }) => {
            assert_eq!(cause, NextCause::Assert);
            assert_eq!(action.as_deref(), Some("Next"));
        }
        other => panic!("expected Assert's error, got {other:?}"),
    }
}

#[test]
fn except_at_a_key_of_the_wrong_type_is_tlcs_error() {
    // TLC's second pass over Init built the tuple, so it goes past the error and counts the
    // second state. One startup computed stops it at the first
    for (tuple, totals) in [
        ("<<0>>", InitTotals::Replayed(2)),
        ("Zero", InitTotals::SoFar),
    ] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let specs = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/regress");
        let read = |name| std::fs::read_to_string(specs.join(name)).expect("a fixture");
        let spec = read("RuntimeTupleModelKey.tla").replace(
            "Init == s = <<0>>",
            &format!("Zero == <<0>>\nInit == s = {tuple}"),
        );
        let (tla, cfg) = (
            dir.path().join("RuntimeTupleModelKey.tla"),
            dir.path().join("RuntimeTupleModelKey.cfg"),
        );
        std::fs::write(&tla, spec).expect("a spec");
        std::fs::write(&cfg, read("RuntimeTupleModelKey.cfg")).expect("a configuration");
        match check(&tla, &cfg, &Options::default(), Limits::default()) {
            Ok(Report {
                verdict:
                    Verdict::InvariantError {
                        invariant,
                        message,
                        at: InvariantErrorAt::Initial(found),
                        ..
                    },
                stats,
                ..
            }) => {
                assert_eq!(invariant, "Inv", "{tuple}");
                assert_eq!(found, totals, "{tuple}");
                let cause = "Attempted to access tuple at a non integral index: A";
                assert!(message.to_string().contains(cause), "{tuple}: {message}");
                assert_eq!((stats.generated, stats.distinct), (1, 1), "{tuple}");
            }
            other => panic!("{tuple}: expected TLC's error, got {other:?}"),
        }
    }
}

/// `x \in SUBSET (1..22)` makes each of its 4,194,304 subsets as Init assigns it, so a limit
/// of one state stops the search at once rather than after listing them all
#[test]
fn a_limit_stops_init_before_it_lists_a_powerset() {
    let limits = Limits {
        max_distinct: Some(1),
        max_elapsed: None,
        ..Limits::default()
    };
    let start = Instant::now();
    let r = check(
        &spec("PowerInit"),
        &cfg("PowerInit"),
        &Options::default(),
        limits,
    );
    assert!(matches!(r, Err(Stop::Limit(_))), "{r:?}");
    // listing them takes over a second in a debug build, and one state a few milliseconds
    assert!(
        start.elapsed() < Duration::from_millis(250),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn a_symmetry_over_every_permutation_is_not_closed_again() {
    // Permutations of eight model values is a group of 40,320 already; TLC finds 1 distinct
    // state of 16 generated, 8 of them initial
    let start = Instant::now();
    let r = run("SymWide").expect("SymWide checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 16, 1)
    );
    assert!(
        start.elapsed() < Duration::from_secs(30),
        "{:?}",
        start.elapsed()
    );
}

/// The refusal the interpreter stops `name` with
fn refused(name: &str) -> String {
    match run(name) {
        Err(Stop::Unsupported(m)) => m,
        other => panic!("expected {name} refused, got {other:?}"),
    }
}

#[test]
fn a_local_copy_of_a_proof_module_is_refused() {
    // TLC loads the local TLAPS beside the spec and fails on its ASSUME (exit 10), where
    // the interpreter would skip it as it skips the built-in TLAPS
    let m = refused("ShadowTlaps/ShadowTlaps");
    assert!(m.contains("standard module TLAPS"), "{m}");
}

#[test]
fn a_local_definition_never_reaches_an_importer() {
    // TLC reads Sequences' Len outside the helper that defines its own LOCAL Len, as the
    // helper's own extends, instance or LOCAL INSTANCE brings it (exit 12 at x = 1)
    for name in ["LocalLen", "LocalLenInst"] {
        assert_eq!(violated(run(name)), "Inv", "{name}");
    }
    // a LOCAL INSTANCE in the helper keeps the instanced module's Len out of the root's
    // scope, which the binding plan reads, so the root's Len is Sequences' as TLC finds it
    assert_eq!(violated(run("LocalInstLen")), "Inv");
}

#[test]
fn a_function_built_in_full_runs_no_effect() {
    // TLC applies F lazily through `Id(F)[1]`, so F[2]'s TLCSet never runs: TLCGet(0)
    // is 1, Inv fails where it asks for 2 (exit 12) and holds where it asks for 1 (exit 0)
    let r = run("LazyFalsePass").expect("LazyFalsePass checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(passed("LazyFalseFail"), (1, 2, 1));
    // When a function with a TLCSet in its entries IS built in full (e.g. for equality),
    // the interpreter still refuses rather than run deferred effects out of TLC's order
    let err = run_inline(
        "built-in-full-effect",
        "BuiltInFullEffect",
        "---- MODULE BuiltInFullEffect ----\nEXTENDS Naturals, TLC\nVARIABLE x\nF == [i \\in {1, 2} |-> TLCSet(0, i) /\\ x = x]\nInit == x = 0\nNext == UNCHANGED x\nInv == F = F\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
    )
    .expect_err("function built in full with TLCSet is refused");
    assert!(
        err.message()
            .contains("TlcSet in the entries of a function built in full"),
        "{err:?}"
    );
}

#[test]
fn an_unlisted_set_is_compared_only_as_tlc_compares_it() {
    // TLC fails to list Nat \ Nat to compare it with {} (exit 75, 1 state generated, 1 distinct)
    let r = run("InfiniteEq").expect("TLC's error");
    let Verdict::InvariantError { invariant, at, .. } = &r.verdict else {
        panic!("{:?}", r.verdict);
    };
    assert_eq!(invariant, "Inv");
    assert_eq!(*at, InvariantErrorAt::Initial(InitTotals::SoFar));
    assert_eq!((r.stats.generated, r.stats.distinct), (1, 1));
}

#[test]
fn init_without_variables_is_a_constant() {
    assert_eq!(
        config_error(run("NoVars")),
        "The initial predicate Init cannot be a constant."
    );
}

/// The verdict and distinct, generated states and depth of a check that passed
fn passed(name: &str) -> (u64, u64, u64) {
    let r = run(name).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
    assert_eq!(r.verdict, Verdict::Passed, "{name}");
    (r.stats.distinct, r.stats.generated, r.stats.depth)
}

#[test]
fn a_let_keeps_its_values_only_where_tlc_reads_it_as_an_expression() {
    // read as an expression (an invariant, a CONSTRAINT, an ASSUME, a LET inside x' = ..),
    // TLC evaluates `A == TLCSet(..)` once per LET, so `A /\ A` counts 1; walked as an action
    // in Init or Next it evaluates A at each use and counts 2, even where A sits inside an
    // expression; the violations stop at x = 2 or where x = 1 needs a count of 2
    for name in ["LetTrace", "LetGlobal", "LetAct", "LetInit", "LetActExpr"] {
        assert_eq!(violated(run(name)), "Inv", "{name}");
    }
    assert_eq!(passed("LetActIn"), (2, 2, 2));
    assert_eq!(passed("LetConstraint"), (4, 4, 4));
    assert_eq!(passed("LetAssume"), (1, 2, 1));
    // an action-level LET re-evaluates `x' = x'` as a test of the x' already assigned
    assert_eq!(passed("LetPrimed"), (2, 2, 2));
    let r = run("LetPrint").expect("LetPrint checks");
    assert_eq!(r.prints.values(), vec![vec!["\"once\"".to_string()]]);
}

#[test]
fn an_instance_substitution_kept_in_one_state_reaches_no_other() {
    // `C <- x + 1`, read unprimed and primed in Next and twice in Inv: TLC 2026.11.28 finds 3
    // distinct states, 4 generated, depth 3
    assert_eq!(passed("SubstKept"), (3, 4, 3));
}

#[test]
fn an_argument_is_evaluated_as_often_as_tlc_evaluates_it() {
    // an argument read once, twice, in a quantifier's body, through a LET or by a nested
    // call prints once a state in TLC 2026.11.28, as does one an action reads twice
    let r = run("ReadOnce").expect("ReadOnce checks");
    assert_eq!(r.verdict, Verdict::Passed);
    let mut want = Vec::new();
    for x in 0..2 {
        for what in ["once", "twice", "loop", "let", "nested"] {
            want.push(vec![format!("<<\"{what}\", {x}>>")]);
        }
        if x == 0 {
            want.push(vec!["<<\"next\", 0>>".to_string()]);
            want.push(vec!["<<\"next2\", 0>>".to_string()]);
        }
    }
    assert_eq!(r.prints.values(), want);
}

#[test]
fn a_string_cut_inside_a_character_outside_the_bmp_is_refused() {
    // TLC keeps the lone UTF-16 surrogates of `Tail("😀")` and `SubSeq("😀", 1, 1)`, which
    // a Rust string cannot hold (TLC: exit 12 on both)
    for name in ["TailSurrogate", "SubSeqSurrEq"] {
        let m = refused(name);
        assert!(m.contains("lone UTF-16 surrogate"), "{name}: {m}");
    }
}

#[test]
fn a_constant_false_property_and_a_replacement_of_another_arity_are_cfg_errors() {
    for name in ["PropFalse", "PropFalseEmpty"] {
        assert_eq!(
            config_error(run(name)),
            "The property of Prop is equal to FALSE",
            "{name}"
        );
    }
    // whether or not the replaced operator is used, and for a constant replaced by an
    // operator with parameters
    for (name, what) in [
        ("ArityOverride", "F with G"),
        ("ArityUnused", "F with G"),
        ("ArityConst", "C with G"),
    ] {
        assert_eq!(
            config_error(run(name)),
            format!(
                "The configuration file substitutes for {what} of different number of arguments."
            ),
            "{name}"
        );
    }
}

#[test]
fn a_recursive_specification_or_property_is_refused_without_overflow() {
    // TLC overflows its stack on each (exit 255); `R == R` in a SPECIFICATION holds no
    // temporal operator, so it is an initial predicate the evaluator's depth limit stops
    for (name, why) in [
        ("RecSpec", "recursed deeper than the interpreter allows"),
        (
            "RecSpecBox",
            "a SPECIFICATION whose definitions name each other more than 64 deep",
        ),
        (
            "RecProp",
            "a PROPERTY whose definitions name each other more than 64 deep",
        ),
    ] {
        let m = refused(name);
        assert!(m.contains(why), "{name}: {m}");
    }
}

#[test]
fn a_boxed_property_is_an_invariant_only_one_box_deep() {
    // TLC reports the deadlock, then the temporal violation, and keeps the deadlock's exit 11
    let r = run("BoxBox").expect("BoxBox");
    assert_eq!(r.verdict, Verdict::Deadlock);
    assert_eq!(r.messages.also_violated.as_deref(), Some("Prop"));
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 2));
    assert_eq!(trace_xs(&r), vec![json!(0), json!(1)]);
    let opts = Options {
        no_deadlock: true,
        ..Options::default()
    };
    let r = run_with("BoxBox", "BoxBox", &opts).expect("BoxBox without deadlock");
    assert_eq!(
        r.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            property: "Prop".into(),
        }
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 2));
    assert_eq!(trace_xs(&r), vec![json!(0), json!(1)]);
    // TLC names `[]P` by P whenever P is a bare name, TRUE and FALSE among them
    assert_eq!(violated(run("BoxFalse")), "FALSE");
    assert_eq!(violated(run("BoxVar")), "b");
    assert_eq!(violated(run("BoxConst")), "C");
}

#[test]
fn an_operator_argument_named_in_two_modules_reads_each_module_s_own() {
    // `Apply(F, x)` in the root passes its own F, `Helper(x)` the helper's LOCAL F, which is
    // renamed apart in the helper (TLC: exit 12 on Safe at x = 1, and exit 12 on Bad at x = 0)
    let r = run("HigherScope");
    let trace = r.as_ref().ok().map(trace_xs);
    assert_eq!(violated(r), "Safe");
    assert_eq!(trace, Some(vec![json!(0), json!(1)]));
    let r = run("HigherScopeOwn");
    let trace = r.as_ref().ok().map(trace_xs);
    assert_eq!(violated(r), "Bad");
    assert_eq!(trace, Some(vec![json!(0)]));
}

#[test]
fn the_constraint_runs_on_every_initial_state_a_repeat_too() {
    // the second `x = 0` passes `Allow` once the first raised the register to 1, so x = 1
    // is reached (TLC: exit 12; Init 2 generated, 1 distinct; then 3 generated, 2 distinct,
    // 0 left on queue, depth 2)
    let r = run("DupInitSwallow");
    let stats = r.as_ref().map(|r| r.stats.clone()).unwrap_or_default();
    assert_eq!(violated(r), "Safe");
    assert_eq!(
        (
            stats.init,
            stats.generated,
            stats.distinct,
            stats.queue,
            stats.depth
        ),
        (
            Some(InitCount {
                generated: 2,
                distinct: 1
            }),
            3,
            2,
            0,
            2
        )
    );
}

#[test]
fn a_step_is_checked_at_the_level_of_the_state_it_leaves() {
    // `[][x' = TLCGet("level")]_x` fails on 0 -> 2 at level 1 (TLC: exit 13), and an
    // ACTION_CONSTRAINT `TLCGet("level") = 1` keeps 0 -> 1 (TLC: exit 12 at x = 2)
    match run("ActionLevelMiss") {
        Ok(Report {
            verdict: Verdict::PropertyViolated { kind, property },
            ..
        }) => assert_eq!((kind, property.as_str()), (PropertyKind::Action, "Safe")),
        other => panic!("expected an action property violated, got {other:?}"),
    }
    assert_eq!(violated(run("ActionConstraintLevel")), "Safe");
}

#[test]
fn skipping_liveness_keeps_a_boxed_conjunct_beside_one_it_cannot_check() {
    // `[]Safe /\ [][]Other`: TLC checks []Safe as an invariant (exit 12 at x = 1) both with
    // liveness on and when liveness is skipped
    assert_eq!(violated(run("MixedSafetySkipped")), "Safe");
    let opts = Options {
        skip_liveness: true,
        ..Options::default()
    };
    let r = run_with("MixedSafetySkipped", "MixedSafetySkipped", &opts);
    assert_eq!(violated(r), "Safe");
}

#[test]
fn a_function_set_into_an_empty_range_is_empty() {
    // `[Nat -> {}] = {}`, and `[{} -> R] = {<<>>}` whatever R (TLC: exit 12 at x = 1)
    assert_eq!(violated(run("FuncSubset")), "Safe");
    assert_eq!(violated(run("FuncSubsetMore")), "Safe");
}

#[test]
fn a_symmetry_set_of_fewer_than_two_is_ignored() {
    // TLC warns that the set "contains less than two elements" and checks every state,
    // though its one member swaps A and B (TLC: exit 12 at x = B; 2 distinct, 4 generated)
    assert_eq!(violated(run("SingleSwap")), "Safe");
    // so it does for a set with no more members than its definition lists
    assert_eq!(violated(run("WrittenSwap")), "Safe");
    assert_eq!(passed("SymmetricSingleton"), (2, 4, 1));
}

#[test]
fn a_symmetry_set_is_checked_for_functions_before_its_size() {
    let check_set = |set: &str| {
        let tla = format!(
            "---- MODULE SymSet ----\nEXTENDS Integers\nCONSTANTS a, b\nVARIABLE x\nP == {{a, b}}\n\
             Init == x = a\nNext == x' \\in P\nSym == {set}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCONSTANTS a = a b = b\nSYMMETRY Sym\n";
        run_inline("symmetry-set", "SymSet", &tla, cfg, &[])
    };
    // TLC: exit 255, "The symmetry values must be function records."
    for set in ["{1, 2}", "{1}", "{<<1>>, <<2>>}", "{[f |-> 1], [f |-> 2]}"] {
        match check_set(set) {
            Err(Stop::Unsupported(m)) => {
                assert_eq!(m, "a SYMMETRY whose members are not functions", "{set}")
            }
            other => panic!("expected {set} refused, got {other:?}"),
        }
    }
    // TLC: exit 255, "The symmetry operator must specify a set of functions."
    for set in ["[P -> P]", "[{a} -> {a}]", "1..0"] {
        match check_set(set) {
            Err(Stop::Unsupported(m)) => {
                assert_eq!(
                    m, "a SYMMETRY that is not an enumerated set of functions",
                    "{set}"
                )
            }
            other => panic!("expected {set} refused, got {other:?}"),
        }
    }
    // TLC accepts functions over any domain and ignores a set this small: exit 0
    let r = check_set(r"{[i \in {1} |-> 1], [i \in {2} |-> 2]}").expect("a report");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (2, 5, 2)
    );
}

#[test]
fn slots_fill_where_the_compiled_checkers_table_does() {
    // x = 5 fails Inv as the sixth distinct state, which five slots cannot hold, but its
    // level is checked to the end, so the failure is TLC's with TLC's totals
    let with = |slots| Options {
        slots: Some(slots),
        ..Options::default()
    };
    let r = run_with("SlotsFull", "SlotsFull", &with(5)).expect("a report");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (6, 6, 6)
    );
    assert_eq!(
        violated(run_with("SlotsFull", "SlotsFull", &with(6))),
        "Inv"
    );
    // x = 3 has no slot and passes Inv, so the table is full at its level's end
    assert_eq!(
        run_with("SlotsFull", "SlotsFull", &with(3)),
        Err(Stop::TableFull(Default::default()))
    );
}

#[test]
fn skipping_liveness_checks_a_box_under_quantifier_param_or_let() {
    // TLC checks `\A k \in {0, 1}: [](x # k)`, `Check(0)` and `LET P == x # 0 IN []P` as
    // invariants, all false at x = 0 (TLC: exit 12), where dropping them would pass
    let opts = Options {
        skip_liveness: true,
        ..Options::default()
    };
    for (name, want) in [
        (
            "SkipForall",
            "line 5, col 26 to line 5, col 34 of module SkipForall",
        ),
        ("SkipParam", "Check"),
        ("SkipLet", "P"),
    ] {
        let report = run_with(name, name, &opts).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(
            report.verdict,
            Verdict::Violated {
                invariant: want.to_string(),
            },
            "{name}: {report:?}"
        );
        assert_eq!(
            (report.stats.distinct, report.stats.generated),
            (1, 1),
            "{name}: {report:?}"
        );
    }
}

#[test]
fn a_view_reads_the_level_of_the_state_it_fingerprints() {
    // `<<x, min(TLCGet("level"), 3)>>` tells the self-loop's states apart up to level 3,
    // with or without an ACTION_CONSTRAINT (TLC: 3 distinct, 4 generated, depth 3)
    assert_eq!(passed("FiniteViewLevel"), (3, 4, 3));
    assert_eq!(passed("FiniteViewLevelAC"), (3, 4, 3));
}

#[test]
fn a_constant_conjunct_of_the_specification_is_read_as_tlc_reads_it() {
    // `FALSE /\ Init /\ [][Next]_x` and `CF /\ ..` with `CF == FALSE` are trivially false,
    // and `TRUE /\ [][Next]_x` has no initial predicate (TLC: exit 151 for each)
    assert_eq!(
        config_error(run("InitSpecFalse")),
        "The spec is trivially false because FALSE is false."
    );
    assert_eq!(
        config_error(run("SpecFalseDef")),
        "The spec is trivially false because CF is false."
    );
    assert_eq!(
        config_error(run("SpecConstant")),
        "The configuration file did not specify the initial state predicate."
    );
    // with no variables a FALSE conjunct is still trivially false, but a missing initial
    // predicate finds no state (TLC: exit 151, then exit 0 with 0 states)
    assert_eq!(
        config_error(run("NoVarFalse")),
        "The spec is trivially false because FALSE is false."
    );
    assert_eq!(passed("NoVarNoInit"), (0, 0, 0));
    // TLC reads a constant invariant's value, the SPECIFICATION, a constant property's value,
    // then wants an initial predicate (TLC: exit 151 for each)
    assert_eq!(
        config_error(run("SpecOrderInv")),
        "The invariant of Inv is equal to FALSE"
    );
    assert_eq!(
        config_error(run("SpecOrderProp")),
        "The spec is trivially false because FALSE is false."
    );
    assert_eq!(
        config_error(run("NoInitProp")),
        "The property of P is equal to FALSE"
    );
}

#[test]
fn the_cfg_never_names_another_modules_local_definition() {
    // the helper's `LOCAL Hidden == x = 0` is no invariant the root's cfg can name (TLC:
    // exit 151, "The invariant Hidden specified in the configuration file is not defined")
    assert_eq!(
        config_error(run("LocalCfg")),
        "The invariant Hidden specified in the configuration file\nis not defined in the specification."
    );
}

#[test]
fn a_cardinality_past_tlcs_integers_is_tlcs_overflow() {
    // the product of seven intervals holds 2^64 - 1 tuples, which TLC fails to count at
    // x = 0 (exit 75) rather than wrap to -1 and pass
    match run_with("CardWrap", "CardWrap", &tlc_integers()) {
        Ok(Report {
            verdict:
                Verdict::InvariantError {
                    invariant,
                    message,
                    at: InvariantErrorAt::Initial(InitTotals::SoFar),
                    ..
                },
            ..
        }) => {
            assert_eq!(invariant, "Inv");
            assert!(message.contains("Overflow"), "{message}");
        }
        other => panic!("expected TLC's overflow, got {other:?}"),
    }

    // MethodValue stops TLC at x = 2 even when another initial state exists
    for last in [2, 3] {
        let tla = include_str!("specs/CardWrap.tla")
            .replace("Init == x = 0", &format!(r"Init == x \in 1..{last}"))
            .replace(r"Inv == x = 0 /\", r"Inv == x = 1 \/");
        let r = check_inline(
            "CardWrap",
            &tla,
            include_str!("specs/CardWrap.cfg"),
            &tlc_integers(),
        )
        .expect("CardWrap checks");
        assert!(
            matches!(
                &r.verdict,
                Verdict::InvariantError {
                    at: InvariantErrorAt::Initial(totals),
                    invariant,
                    ..
                } if *totals == InitTotals::SoFar && invariant == "Inv"
            ),
            "{:?}",
            r.verdict
        );
        assert_eq!(totals(&r), (None, 2, 2, 2, 1));
        assert_eq!(trace_states(&r), ["x=2"]);
    }
}

/// The states of a check's trace, each as `x=v` joined by spaces, `null` for a variable
/// Next left unassigned
fn trace_states(r: &Report) -> Vec<String> {
    let t = r.trace.as_ref().expect("a trace");
    t.json["trace"]
        .as_array()
        .expect("trace states")
        .iter()
        .map(|s| {
            let tla = s["tla"].as_object().expect("the state's values");
            tla.iter()
                .map(|(k, v)| format!("{k}={}", v.as_str().expect("TLA+ text")))
                .collect::<Vec<_>>()
                .join(" ")
        })
        .collect()
}

#[test]
fn a_successor_error_traces_the_successor_tlc_traces() {
    // `\div` by 0 in a CONSTRAINT on x = 1 (TLC 2026.11.28: exit 255, standard-module
    // EvalException), a CONSTRAINT that is no Boolean on x = 1 (exit 75), a false Assert in
    // one (exit 14), each tracing 0 -> 1
    for (name, cause, last) in [
        (
            "ConstraintError",
            NextCause::ConstraintModule(Pruner::Constraint),
            "x=1",
        ),
        (
            "ConstraintFlag",
            NextCause::ConstraintNotBoolean(Pruner::Constraint),
            "x=1",
        ),
        (
            "ConstraintAssert",
            NextCause::ConstraintAssert(Pruner::Constraint),
            "x=1 y=0",
        ),
    ] {
        let r = run(name).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
        match &r.verdict {
            Verdict::NextError { cause: c, .. } => assert_eq!(*c, cause, "{name}"),
            other => panic!("expected {name}'s error, got {other:?}"),
        }
        assert_eq!(
            trace_states(&r).last().map(String::as_str),
            Some(last),
            "{name}"
        );
        assert_eq!(trace_states(&r).len(), 2, "{name}");
    }
    // `x < 2 => x' = x + 1` leaves x unassigned at x = 2 (TLC: exit 75, 0 -> 1 -> 2 -> null),
    // and `TRUE /\ (x < 1 => x' = x + 1)` leaves y and z unassigned at once
    for (name, want) in [
        ("ImpliedAssign", vec!["x=0", "x=1", "x=2", "x=null"]),
        ("ImpliedTwo", vec!["x=0 y=0 z=0", "x=1 y=null z=null"]),
    ] {
        let r = run(name).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
        match &r.verdict {
            Verdict::NextError { cause, message, .. } => {
                assert_eq!(*cause, NextCause::Incomplete, "{name}");
                assert!(
                    message.starts_with(
                        "Successor state is not completely specified by the next-state action."
                    ),
                    "{name}: {message}"
                );
            }
            other => panic!("expected {name}'s error, got {other:?}"),
        }
        assert_eq!(trace_states(&r), want, "{name}");
    }
    let r = run("ImpliedTwo").expect("ImpliedTwo checks");
    match r.verdict {
        Verdict::NextError { message, .. } => assert!(
            message.ends_with("The following variables are not defined: y, z."),
            "{message}"
        ),
        other => panic!("expected an error, got {other:?}"),
    }
}

#[test]
fn a_cfg_value_outranks_the_invariant_it_names() {
    // `CONSTANT Inv = TRUE` for a defined `Inv == x = 1` checks nothing (TLC: exit 0, 2
    // generated, 1 distinct), and `CONSTANT Inv = 5` is TLC's cfg error
    assert_eq!(passed("CfgValuedDef"), (1, 2, 1));
    assert_eq!(
        config_error(run("CfgValuedFive")),
        "The invariant of Inv is equal to 5"
    );
}

#[test]
fn properties_are_checked_in_the_cfgs_order() {
    // `PROPERTIES P Q` with `P == []A /\ x = 0` and `Q == []B`, both false at x = 0: TLC
    // reports A, and the inline `[](x = 1)` by where it is written (exit 12)
    assert_eq!(violated(run("PropOrderNamed")), "A");
    assert_eq!(
        violated(run("PropOrder")),
        "line 5, col 6 to line 5, col 14 of module PropOrder"
    );
}

#[test]
fn a_square_action_keeps_the_name_of_the_action_holding_it() {
    // TLC's split into actions stops at `[A]_x`, so the step is Next's, not A's (TLC: exit 12,
    // State 2 <Next ...>)
    let r = run("SquareLabel").expect("SquareLabel checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Safe".into()
        }
    );
    assert_eq!(trace_xs(&r), [json!(0), json!(1)]);
    let trace = r.trace.expect("a trace");
    assert_eq!(trace.json["trace"][1]["action"], "Next");
}

#[test]
fn a_cyclic_definition_under_unchanged_is_refused() {
    // `C <- Ref` with `Ref == C` reaches itself under UNCHANGED, which TLC overflows its stack
    // on (exit 255); the interpreter stops at its depth limit rather than abort
    assert!(
        matches!(run("RecursiveUnchanged"), Err(Stop::Unsupported(ref m)) if m.contains("recursed")),
        "{:?}",
        run("RecursiveUnchanged")
    );
}

#[test]
fn non_enumerable_subseteq_left_operands_raise_tlc_eval_error() {
    // TLC exits 75 ("Attempted to evaluate an expression of form S \subseteq T, but S was not
    // enumerable") on `Nat \subseteq Int`, `Nat \subseteq Nat`, and `Int \subseteq Int`
    for name in ["NatSubsetInt", "NatSubsetNat", "IntSubsetInt"] {
        let message = inv_error_on_init(name);
        assert!(
            message.contains("non-enumerable"),
            "{name}: unexpected message {message}"
        );
    }
}

#[test]
fn seq_empty_stays_non_enumerable_while_keeping_membership_and_finiteness() {
    // TLC exits 75 on enumerating `Seq({})`, `Cardinality(Seq({}))`, and `Seq({}) = {<<>>}`,
    // while accepting `\in`, `IsFiniteSet`, `Seq(S) = Seq(T)`, and finite interval `\subseteq`
    let r = run("SeqEmptyInit").expect("SeqEmptyInit matches TLC exit 75");
    assert!(
        matches!(
            r.verdict,
            Verdict::InitError {
                at: InitStep::Predicate,
                ..
            }
        ),
        "SeqEmptyInit: expected InitError(Predicate), got {:?}",
        r.verdict
    );
    assert_eq!(totals(&r), (None, 0, 0, 0, 0));
    // TLC compares a set it describes with no set of another kind
    assert_eq!(
        inv_error_on_init("SeqEmptyEq"),
        "Attempted to compare overridden value Seq({}) with non-overridden value:\n{<<>>}"
    );
    // Cardinality is TLC's size(), which fails on Seq({}) whatever its members
    let message = inv_error_on_init("SeqEmptyCard");
    assert!(message.contains("Seq({})"), "{message}");
    assert_eq!(passed("SeqEmptyCompat"), (1, 2, 1));
}

/// A report's totals where the search stopped: Init's generated and distinct states once it
/// finished, then generated, distinct, left on the queue and depth
type Totals = (Option<(u64, u64)>, u64, u64, u64, u64);

fn totals(r: &Report) -> Totals {
    let s = &r.stats;
    (
        s.init.map(|i| (i.generated, i.distinct)),
        s.generated,
        s.distinct,
        s.queue,
        s.depth,
    )
}

#[test]
fn a_kept_argument_or_let_value_is_never_read_in_another_successor_or_witness() {
    // Test(x') with `(p = 0) /\ ENABLED (x' = 1 /\ p = 1)` and its LET forms: p is 0 in the
    // step and 1 in ENABLED's witness, so Test holds, ~Test fails and x = 0 deadlocks; a
    // witness that tries x' = 1 then x' = 2 reads p again in the second (TLC: exit 11, 1
    // generated, 1 distinct, 0 left, depth 1, trace x = 0)
    for name in [
        "NestedEnabledArg",
        "NestedEnabledLet",
        "NestedEnabledLetDirect",
        "NestedEnabledParamThunk",
        "NestedEnabledPartial",
        "NestedEnabledLetPartial",
    ] {
        let r = run(name).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
        assert_eq!(r.verdict, Verdict::Deadlock, "{name}");
        assert_eq!(trace_xs(&r), vec![json!(0)], "{name}");
        assert_eq!(totals(&r), (Some((1, 1)), 1, 1, 0, 1), "{name}");
    }
    // a value is reused in a witness that only assigned more variables since, as TLC's cache
    // is, so the argument's PrintT runs once (TLC: exit 0, one print)
    let r = run("NestedEnabledReuse").expect("NestedEnabledReuse checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(r.prints.values(), vec![vec!["<<\"p\", 1>>".to_string()]]);
}

#[test]
fn tlc_eval_lists_an_interval_and_keeps_what_tlc_keeps() {
    // ToString(TLCEval(1..2)) is "{1, 2}" (TLC: exit 12 at x = 0)
    assert_eq!(violated(run("ForceInterval")), "Inv");
    // only the top set is listed: <<1..2>>, {1..2}, Nat and Seq({1}) stay (TLC: exit 0)
    let r = run("TlcEvalKeeps").expect("TlcEvalKeeps checks");
    assert_eq!(r.verdict, Verdict::Passed);
    // TLC fails to list Nat \cup {-1} (exit 75 on the initial state)
    let r = run("TlcEvalUnlisted").expect("TlcEvalUnlisted checks");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Inv"),
        "{:?}",
        r.verdict
    );
}

#[test]
fn a_state_keeps_an_interval_as_written_and_identifies_it_by_its_members() {
    // x = 1..2 prints as 1..2 (TLC: exit 12 at x = 1..2)
    let r = run("KeepInterval");
    let t = trace_states(r.as_ref().expect("KeepInterval checks"));
    assert_eq!(violated(r), "Inv");
    assert_eq!(t, ["x=1..2"]);
    // TLC traces 1..2 then 1..3
    let r = run("IntervalTrace");
    let t = trace_states(r.as_ref().expect("IntervalTrace checks"));
    assert_eq!(violated(r), "Inv");
    assert_eq!(t, ["x=1..2", "x=1..3"]);
    // inside a tuple and a record too
    let r = run("IntervalTuple");
    let t = trace_states(r.as_ref().expect("IntervalTuple checks"));
    assert_eq!(violated(r), "Inv");
    assert_eq!(t, ["x=<<1..2, [a |-> 2..3]>>"]);
    // every lazy set but an interval is listed, wherever it is (TLC: exit 12)
    let r = run("Kinds");
    let t = trace_states(r.as_ref().expect("Kinds checks"));
    assert_eq!(violated(r), "Inv");
    assert_eq!(
        t,
        [
            "a=1..2 b={<<2>>} c={[f1 |-> 1]} d={<<1, 2>>} e={{}, {1}} f=<<1..2>> \
             g=[r |-> 1..2] h={1..2, 3..4} i=<<1..1, 1..2>>"
        ]
    );
    // {1, 2} after 1..2 is a new state only for n, and keeps its own form (TLC: exit 12,
    // 2 generated, 2 distinct)
    let r = run("IntervalSame");
    let (t, n) = {
        let r = r.as_ref().expect("IntervalSame checks");
        (trace_states(r), totals(r))
    };
    assert_eq!(violated(r), "Inv");
    assert_eq!(t, ["n=0 x=1..2", "n=1 x={1, 2}"]);
    assert_eq!(n, (Some((1, 1)), 2, 2, 0, 2));
    // x' = 1..2 from x = {1, 2} is the state seen, which keeps {1, 2} (TLC: exit 0, 2
    // generated, 1 distinct)
    let r = run("SetSame").expect("SetSame checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(totals(&r), (Some((1, 1)), 2, 1, 0, 1));
}

#[test]
fn a_failure_stops_with_tlcs_totals_where_it_stopped() {
    // (module, TLC's Init generated and distinct when Init finished, then generated,
    // distinct, left on the queue and depth), TLC 2026.11.28 with one worker
    let cases: &[(&str, Totals)] = &[
        // a successor violates the invariant: it is distinct, and never queued
        ("ViolationCounts", (Some((1, 1)), 2, 2, 0, 2)),
        // two initial states still queued
        ("QueueViol", (Some((3, 3)), 4, 4, 2, 2)),
        // a deadlock at level 2, a level-3 state queued
        ("DeadL2", (Some((2, 2)), 5, 5, 1, 3)),
        // a repeated initial state is generated, not distinct
        ("DeadInitDup", (Some((3, 2)), 3, 2, 1, 1)),
        // a pruned successor that violates the invariant counts as generated only
        ("PrunedViol", (Some((2, 1)), 3, 1, 0, 1)),
        // an error computing x = 1's successors, after x = 0's
        ("NextErr", (Some((3, 3)), 4, 4, 2, 2)),
        // errors before Init finished: the states kept so far are all queued
        ("InitInvErr", (None, 2, 2, 2, 1)),
        ("InitErr", (None, 1, 1, 1, 1)),
        // the CONSTRAINT prunes every initial state: depth 1, as one was generated
        ("NoInitCounts", (Some((1, 0)), 1, 0, 0, 1)),
        // VIEW 0 makes both initial states one
        ("ViewCounts", (Some((2, 1)), 3, 1, 0, 1)),
    ];
    for &(name, want) in cases {
        let r = run(name).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
        assert_eq!(totals(&r), want, "{name}: {:?}", r.verdict);
    }
    // an initial state that violates the invariant stops Init before it finishes
    let r = run("InitViol").expect("InitViol checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(r.stats.init, None);
}

#[test]
fn membership_in_a_set_written_out_compares_its_members_in_order() {
    // `0 \notin {1, TRUE}` compares 0 with 1, then TRUE, which TLC cannot (exit 75 on the
    // initial state), where sorting the set first would refuse it
    let r = run("TypedSetTail").expect("TypedSetTail checks");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Inv"),
        "{:?}",
        r.verdict
    );
}

#[test]
fn enabled_primed_level_uses_current_state_level() {
    // inside ENABLED, TLCGet("level")' reads the current state's level (1 at Init), not 2
    let r = run("EnabledPrimedLevel");
    assert_eq!(violated(r), "Inv");
    assert_eq!(passed("EnabledNestedLevel"), (1, 2, 1));
    // outside ENABLED, ordinary priming in Next still reads level + 1 (= 2)
    let r = run("NextPrimedLevel").expect("NextPrimedLevel checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(trace_states(&r), ["x=0", "x=1"]);
    assert_eq!(totals(&r), (Some((1, 1)), 2, 2, 0, 2));
}

#[test]
fn function_set_finiteness_and_cardinality_handle_singleton_ranges() {
    // [Nat -> {1}] is finite with cardinality 1; [Nat -> {1, 2}] is infinite
    assert_eq!(violated(run("FiniteSingletonRange")), "Inv");
    assert_eq!(passed("FiniteSingletonRangeCard"), (1, 2, 1));
}

#[test]
fn set_construction_enforces_max_set_size_and_mixed_kind_unions() {
    // default 1,000,000 bound rejects (1..500001) \cup (500002..1000001), matching TLC exit 75
    let r = run("UnionLimitOutput").expect("UnionLimitOutput checks");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Inv"),
        "{:?}",
        r.verdict
    );
    assert_eq!(totals(&r), (None, 1, 1, 1, 1));
    // raising max_set_size lets it pass, and standalone Cardinality(1..1000001) passes by default
    let raised = check(
        &spec("UnionLimitOutput"),
        &cfg("UnionLimitOutput"),
        &Options {
            max_set_size: 1_100_000,
            ..Options::default()
        },
        Limits::default(),
    )
    .expect("raised max_set_size passes");
    assert_eq!(raised.verdict, Verdict::Passed);
    assert_eq!(passed("IntervalCardOverLimit"), (1, 2, 1));
    // (1..4000000) \cup (5000000..9000000) stops immediately without allocating millions
    let start = Instant::now();
    let r = run("UnionLeftLarge").expect("UnionLeftLarge checks");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Inv"),
        "{:?}",
        r.verdict
    );
    assert!(
        start.elapsed() < Duration::from_millis(250),
        "UnionLeftLarge took {:?}",
        start.elapsed()
    );
    // 1 \in ({1} \cup {TRUE}) raises TLC's mixed-kind comparison error (exit 75)
    let r = run("UnionMixedHit").expect("UnionMixedHit checks");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Inv"),
        "{:?}",
        r.verdict
    );
    assert_eq!(totals(&r), (None, 1, 1, 1, 1));
}

#[test]
fn lazy_set_constructors_defer_operand_checks_like_tlc() {
    for name in [
        "FinitenessUnknownEmpty",
        "ProductBadSide",
        "RecordBadField",
        "FuncSetBadRange",
        "SeqInBadBase",
    ] {
        assert_eq!(passed(name), (1, 2, 1), "{name}");
    }
    // matching nonempty and reversed-order controls still raise TLC's evaluation error
    let dir = std::env::temp_dir().join(format!("warpspec-interp-r13-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let controls = [
        ("ProdBadFirst", "Cardinality(7 \\X {}) = 0"),
        ("ProdNonEmptyBad", "Cardinality({1} \\X 7) = 0"),
        ("RecBadFirst", "Cardinality([b : 7, a : {}]) = 0"),
        ("RecNonEmptyBad", "Cardinality([a : {1}, b : 7]) = 0"),
        ("FuncBadDom", "Cardinality([7 -> {}]) = 0"),
        ("FuncNonEmptyBad", "Cardinality([{1} -> 7]) = 1"),
        ("SeqNonEmptyBad", "<<1>> \\in Seq(1)"),
        ("FinDiffSingleton", "IsFiniteSet([(Nat \\ Nat) -> {1}])"),
    ];
    for (name, expr) in controls {
        let p = dir.join(format!("{name}.tla"));
        let c = dir.join(format!("{name}.cfg"));
        std::fs::write(
            &p,
            format!(
                "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == ({expr})\n====\n"
            ),
        )
        .expect("write spec");
        std::fs::write(&c, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");
        let r = check(&p, &c, &Options::default(), Limits::default())
            .unwrap_or_else(|e| panic!("{name}: unexpected stop {e:?}"));
        assert!(
            matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Inv"),
            "{name}: {:?}",
            r.verdict
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn promotion_deadline_bounds_large_set_construction() {
    let limits = Limits {
        max_distinct: None,
        max_elapsed: Some(Duration::from_millis(5)),
        ..Limits::default()
    };
    let start = Instant::now();
    let r = check(
        &spec("BenchInterrupt"),
        &cfg("BenchInterrupt"),
        &Options::default(),
        limits,
    );
    assert!(matches!(r, Err(Stop::Limit(_))), "{r:?}");
    assert!(
        start.elapsed() < Duration::from_millis(100),
        "5 ms budget ran for {:?}",
        start.elapsed()
    );
}

/// Asserts `name`'s invariant `Inv` fails to evaluate on an initial state, which is TLC's
/// exit 75, returning the error's message
fn inv_error_on_init(name: &str) -> String {
    initial_inv_error(name, run(name))
}

fn initial_inv_error(name: &str, result: Result<Report, Stop>) -> String {
    match result {
        Ok(Report {
            verdict:
                Verdict::InvariantError {
                    invariant,
                    message,
                    at: InvariantErrorAt::Initial(_),
                    ..
                },
            ..
        }) if invariant == "Inv" => message.to_string(),
        other => panic!("{name}: expected Inv to fail on an initial state, got {other:?}"),
    }
}

#[test]
fn to_string_fails_where_tlc_cannot_list_the_set_and_writes_large_sets_as_tlc_does() {
    // TLC's ToString lists a set it holds described, failing where listing or counting it
    // fails (TLC 2026.11.28: exit 75), where a message writes such a set as an expression
    for name in [
        "ToStringDynamic",
        "ToStringCupNat",
        "ToStringSubsetNat",
        "ToStringFunSetNat",
        "ToStringRecSetNat",
        "ToStringProductNat",
        "ToStringSeqDiff",
        "ToStringFunSetNonSet",
    ] {
        let message = inv_error_on_init(name);
        assert!(!message.is_empty(), "{name}");
    }
    // past TLC's enumBound, or SUBSET of 7 or more, TLC writes the expression in its own form
    assert_eq!(passed("ToStringAsWritten"), (1, 2, 1));
}

#[test]
fn cardinality_asks_each_part_its_size_as_tlc_does() {
    // [0..2147483647 -> {0}] has one member, but TLC asks the domain its size first, which
    // overflows its 32 bits; a product asks each factor whether it is empty, in order
    for name in [
        "FunSetDomainOverflow",
        "FunSetDomainOverflowWide",
        "FunSetRangeOverflow",
        "ProductOverflowFirst",
    ] {
        let message = initial_inv_error(name, run_with(name, name, &tlc_integers()));
        assert!(message.contains("2147483647"), "{name}: {message}");
    }
    let name = "ProductEmptyFirst";
    let r = run_with(name, name, &tlc_integers()).expect("empty factor before overflow");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );
}

#[test]
fn membership_of_a_value_of_another_kind_is_tlcs_error() {
    // TLC tests a value against Nat, STRING, an interval or a listed set only when it can
    // compare it with their members
    for name in [
        "IntervalKind",
        "NatKind",
        "StringKind",
        "EnumIntervalKind",
        "ListedKindBool",
        "ListedKindInt",
    ] {
        inv_error_on_init(name);
    }
    // IntervalValue.member answers FALSE for an empty interval before it asks what the
    // value is (TLC 2026.11.28: 2 distinct, 4 generated, depth 1)
    assert_eq!(passed("EmptyIntervalKind"), (2, 4, 1));
}

#[test]
fn a_failure_closes_with_tlcs_totals_at_the_failure() {
    // TLC 2026.11.28: x = 2 violates Inv after A(1) and A(2) are generated from x = 0, so
    // 3 generated, 3 distinct, x = 1 left on the queue, depth 2
    let r = run("TraceOrder").expect("TraceOrder checks");
    assert!(matches!(&r.verdict, Verdict::Violated { invariant } if invariant == "Inv"));
    assert_eq!(trace_states(&r), ["x=0", "x=2"]);
    assert_eq!(totals(&r), (Some((1, 1)), 3, 3, 1, 2));
}

#[test]
fn mixed_kind_unions_empty_set_ops_max_set_size_and_successor_faults_match_tlc() {
    // TLC dispatches \cup on the Reducible operand (`{"hello"}` before `Nat`), so
    // `0 \in (Nat \cup {"hello"})` and `(Nat \cup {"hello"}) \cap {0} = {0}` raise TLC's
    // comparison error (exit 75), while `"hello" \in (Nat \cup {"hello"})` and
    // `0 \in (Nat \cup STRING)` pass (2 generated, 1 distinct)
    for name in ["UnionBlocks", "UnionBlocksIn"] {
        inv_error_on_init(name);
    }
    assert_eq!(passed("UnionBlocksHi"), (1, 2, 1));
    assert_eq!(passed("UnionBlocksNatStr"), (1, 2, 1));

    // TLC visits the empty operand before checking whether the other operand is a set
    for name in [
        "SetCompareSub",
        "SetCompareIvSub",
        "SetCompareDiff",
        "SetCompareCap",
    ] {
        assert_eq!(passed(name), (1, 2, 1), "{name}");
    }

    // TLC's ValueVec starts at capacity 10 and checks -maxSetSize only on growth past
    // its capacity, so -maxSetSize 2 allows up to 10 elements and rejects 11
    let cap2 = Options {
        max_set_size: 2,
        ..Options::default()
    };
    let r = check(
        &spec("WideSetsMap8"),
        &cfg("WideSetsMap8"),
        &cap2,
        Limits::default(),
    )
    .expect("WideSetsMap8 checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (8, 16, 1)
    );
    let r = check(
        &spec("WideSetsCup4"),
        &cfg("WideSetsCup4"),
        &cap2,
        Limits::default(),
    )
    .expect("WideSetsCup4 checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );
    let r = check(
        &spec("WideSetsMap11"),
        &cfg("WideSetsMap11"),
        &cap2,
        Limits::default(),
    )
    .expect("WideSetsMap11 checks");
    assert!(
        matches!(&r.verdict, Verdict::InitError { message, .. } if message.contains("(>2)")),
        "{:?}",
        r.verdict
    );

    // \div by 0 in Next and in VIEW on a successor raise TLC's module EvalException
    // (exit 255), tracing State 1 (`x = 0`), with 1 and 2 generated states respectively
    for (name, generated) in [("DivNext", 1), ("DivInView", 2)] {
        let r = run(name).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
        assert!(
            matches!(
                &r.verdict,
                Verdict::NextError {
                    cause: NextCause::Module,
                    ..
                }
            ),
            "{name}: {:?}",
            r.verdict
        );
        assert_eq!(trace_states(&r), ["x=0"], "{name}");
        assert_eq!(totals(&r), (Some((1, 1)), generated, 1, 0, 1), "{name}");
    }

    // TLC's Worker.addElement counts an incomplete successor in generated (2, 1, 0)
    // without inserting it into distinct states or the queue
    let r = run("IncompleteNext").expect("IncompleteNext checks");
    assert!(
        matches!(
            &r.verdict,
            Verdict::NextError {
                cause: NextCause::Incomplete,
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(trace_states(&r), ["x=0", "x=null"]);
    assert_eq!(totals(&r), (Some((1, 1)), 2, 1, 0, 1));
}

#[test]
fn the_configured_set_bound_reaches_every_listing_and_intervals_stay_walkable() {
    let bound11 = Options {
        max_set_size: 11,
        ..Options::default()
    };
    // TLCEval and ToString list (1..4) \X (1..4), 16 members past -maxSetSize 11: TLC stops
    // on the initial state x = 0 with 1 generated, 1 distinct, 1 queued, depth 1 (exit 75)
    for name in ["EvalProductBound", "StringProductBound"] {
        let r = run_with(name, name, &bound11).expect("checks");
        assert!(
            matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), message, .. }
                if invariant == "Inv" && message.contains("too many elements (>11)")),
            "{name}: {:?}",
            r.verdict
        );
        assert_eq!(trace_states(&r), ["x=0"], "{name}");
        assert_eq!(totals(&r), (None, 1, 1, 1, 1), "{name}");
        // the default bound lists it
        assert_eq!(
            run(name).expect("checks").verdict,
            Verdict::Passed,
            "{name}"
        );
    }
    // TLC keeps the product in the state unlisted and fails to fingerprint it with
    // 1 generated, 0 distinct, 0 queued, depth 1 (exit 75)
    let r = run_with("StateProductBound", "StateProductBound", &bound11)
        .expect("StateProductBound checks");
    assert!(
        matches!(
            &r.verdict,
            Verdict::InitError {
                message,
                at: InitStep::State(StateCheck::Fingerprint, InitTotals::SoFar),
            } if message.contains("too many elements (>11)")
        ),
        "StateProductBound: {:?}",
        r.verdict
    );
    assert_eq!(totals(&r), (None, 1, 0, 0, 1));
    // TLC walks an interval past the bound without listing it: (1..12) \subseteq Nat passes
    let r = run_with("RangeBound", "RangeBound", &bound11).expect("RangeBound checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(totals(&r), (Some((1, 1)), 2, 1, 0, 1));
    assert_eq!(passed("LargeSubset"), (1, 2, 1));
    // (0..2147483647) \subseteq (Nat \cup STRING) holds on Nat, the union's first operand,
    // without testing each member
    let start = Instant::now();
    assert_eq!(passed("SubsetDeadline"), (1, 2, 1));
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn a_deadline_stops_an_interval_subset_test_as_it_runs() {
    // (0..2147483647) \subseteq ((Nat \ {5}) \cup Nat) tests the difference first, member
    // by member, so only the evaluation's deadline stops it
    let start = Instant::now();
    let r = check(
        &spec("SubsetWalk"),
        &cfg("SubsetWalk"),
        &Options::default(),
        Limits {
            max_distinct: None,
            max_elapsed: Some(Duration::from_millis(1)),
            ..Limits::default()
        },
    );
    assert!(matches!(r, Err(Stop::Limit(_))), "{r:?}");
    assert!(
        start.elapsed() < Duration::from_secs(2),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn let_aliases_resolve_as_assignment_targets_in_init_next_unchanged_and_enabled() {
    // Next, Init, chained LETs, and LHS LET wrappers assign through zero-arg LET aliases in
    // their captured frames, matching TLC's violation and two-state trace x = 0 -> x = 1
    for name in [
        "LetAssign",
        "LetInitAssign",
        "LetChainedAssign",
        "LetLhsAssign",
    ] {
        let r = run(name).unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
        assert_eq!(
            r.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{name}"
        );
        assert_eq!(trace_states(&r), ["x=0", "x=1"], "{name}");
        assert_eq!(totals(&r), (Some((1, 1)), 2, 2, 0, 2), "{name}");
    }
    // ENABLED (LET y == x IN y' = 1) holds on both states (2 distinct, 3 generated, depth 2)
    assert_eq!(passed("EnabledLet"), (2, 3, 2));
    // LET shadowed inside a called operator preserves each alias's captured frame
    let r = run("LetArgShadow").expect("LetArgShadow checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(trace_states(&r), ["x=0 y=0", "x=1 y=2"]);
    assert_eq!(totals(&r), (Some((1, 1)), 2, 2, 0, 2));
    // y' \in {1, 2} assigns each member through the LET alias
    let r = run("LetInAssign").expect("LetInAssign checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(trace_states(&r), ["x=0", "x=2"]);
    assert_eq!(totals(&r), (Some((1, 1)), 3, 3, 1, 2));
    // UNCHANGED a, UNCHANGED <<a, b>>, and UNCHANGED (LET a == x IN a) assign variables
    assert_eq!(passed("LetUnchangedAssign"), (1, 3, 1));
    assert_eq!(passed("LetLhsUnchanged"), (1, 2, 1));
    // TLC does not assign through a parameterized LET call `f(x)' = 1` (exit 75 in Next)
    let r = run("LetParamAssign").expect("LetParamAssign checks");
    assert!(
        matches!(
            &r.verdict,
            Verdict::NextError {
                cause: NextCause::Eval,
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(trace_states(&r), ["x=0"]);
    // a cyclic alias target hits the depth limit as Unsupported, never a false TLC eval error
    assert!(
        matches!(run("CyclicAssignTarget"), Err(Stop::Unsupported(_))),
        "{:?}",
        run("CyclicAssignTarget")
    );
    // RejectedTrace fails Inv on the initial state x = 0 with TLC's error and totals 1/1/1/1
    let r = run("RejectedTrace").expect("RejectedTrace checks");
    assert!(
        matches!(
            &r.verdict,
            Verdict::InvariantError {
                invariant,
                at: InvariantErrorAt::Initial(_),
                ..
            } if invariant == "Inv"
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(trace_states(&r), ["x=0"]);
    assert_eq!(totals(&r), (None, 1, 1, 1, 1));
}

#[test]
fn quantifiers_walk_a_union_normalized_and_subseteq_assigns() {
    // TLC 2026.12.01: CHOOSE and \E walk `(SUBSET {2}) \cup (SUBSET {1})` sorted, without
    // the repeated {}, so CHOOSE takes {1} and Next generates 10 states; `x' \in S` walks
    // the sides in turn, {} twice, and generates 13
    let r = run("ChooseUnion").expect("ChooseUnion checks");
    assert!(matches!(&r.verdict, Verdict::Violated { invariant } if invariant == "Inv"));
    assert_eq!(trace_states(&r), ["x={1}"]);
    let r = run("QuantUnionTrace").expect("QuantUnionTrace checks");
    assert!(matches!(&r.verdict, Verdict::Violated { invariant } if invariant == "Inv"));
    assert_eq!(trace_states(&r), ["x={}", "x={1}"]);
    assert_eq!(passed("QuantUnion"), (3, 10, 2));
    assert_eq!(passed("NextInUnion"), (3, 13, 2));
    // \cap, \ and {x \in S : P} of the union hold {} once
    assert_eq!(passed("UnionSetOps"), (1, 2, 1));
    // an unassigned `x \subseteq {1, 2}` takes each subset in Init, Next and ENABLED
    assert_eq!(passed("InitSubset"), (4, 8, 1));
    assert_eq!(passed("NextSubset"), (4, 17, 2));
    assert_eq!(passed("EnabledSubset"), (1, 2, 1));
}

#[test]
fn a_quantifier_lists_its_set_under_the_set_bound() {
    // TLC lists [1..4 -> BOOLEAN] for `\E f \in ...`: 16 functions, past -maxSetSize 10,
    // stop x = 0 with 1 generated, 1 distinct, 1 queued, depth 1 (exit 75)
    let bound10 = Options {
        max_set_size: 10,
        ..Options::default()
    };
    let r = run_with("QuantSetCapSmall", "QuantSetCapSmall", &bound10).expect("checks");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), message, .. }
            if invariant == "Inv" && message.contains("too many elements (>10)")),
        "{:?}",
        r.verdict
    );
    assert_eq!(trace_states(&r), ["x=0"]);
    assert_eq!(totals(&r), (None, 1, 1, 1, 1));
    // the default bound lists its 16 functions
    assert_eq!(passed("QuantSetCapSmall"), (1, 2, 1));
}

#[test]
fn a_non_boolean_constraint_on_an_initial_state_stops_with_totals_so_far() {
    // TLC stops at x = 1, the first initial state, with 1 generated and none kept
    let r = run("ConstraintNonBoolCounts").expect("checks");
    assert!(
        matches!(
            &r.verdict,
            Verdict::InitError {
                at: InitStep::State(StateCheck::Constraint, InitTotals::SoFar),
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (1, 0, 0)
    );
}

#[test]
fn a_lazy_set_operation_is_bounded_only_when_listed() {
    // TLC keeps `UNION {1..600000, 600001..1200000}`, `((1..1100) \X (1..1000)) \ {<<2, 2>>}`
    // and the `\cap` of two such products lazy, so membership in each passes under the
    // default bound of 1,000,000, with 3 generated and 2 distinct, before listing anything
    for name in ["LazyUnionDefault", "LazyDiffDefault", "LazyCapDefault"] {
        let start = Instant::now();
        assert_eq!(passed(name), (2, 3, 2), "{name}");
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "{name} took {:?}",
            start.elapsed()
        );
    }
}

#[test]
fn a_specification_conjunct_is_read_through_let_and_application() {
    // TLC 2026.11.28 follows a LET to its body and an operator to its body with the
    // arguments in place, and stops on the FALSE or the constant it reaches
    for (module, name) in [
        ("SpecLetFalse", "FALSE"),
        ("SpecIdFalse", "FALSE"),
        ("SpecLetSplitFalse", "FALSE"),
        ("SpecLetConstFalse", "C"),
    ] {
        assert_eq!(
            config_error(run(module)),
            format!("The spec is trivially false because {name} is false."),
            "{module}"
        );
    }
    // a LET of state level is an initial predicate whole, so its FALSE leaves no state
    let r = run("SpecLetStateFalse").expect("a pass with no states");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (0, 0));
    // the TRUE part is dropped and the state part joins Init
    let r = run("SpecLetSplitTrue").expect("a pass");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
}

#[test]
fn an_invariant_error_on_a_successor_follows_tlcs_replay_of_the_step() {
    // TLC 2026.11.28 generates x = 0's successors again to place the error, keeping the
    // ones it had not seen: Inv fails to evaluate on the next one (exit 75), or holds and
    // the state is queued (exit 76)
    let core = Replay::Raised {
        check: ReplayCheck::Invariant,
        kind: Some(RaisedKind::Core),
    };
    for (module, replay, queue) in [
        ("ReplaySubset", core, 0),
        ("ReplayDomain", core, 0),
        ("ReplayQuiet", Replay::Quiet, 1),
    ] {
        let r = run(module).expect("an invariant error");
        assert!(
            matches!(
                &r.verdict,
                Verdict::InvariantError { invariant, at: InvariantErrorAt::Successor(at), .. }
                    if invariant == "Inv" && *at == replay
            ),
            "{module}: {:?}",
            r.verdict
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (2, 3, queue),
            "{module}"
        );
    }
}

/// The verdict, distinct and generated states and trace text of `LazyCup` under `config`
fn lazy_cup(config: &str) -> (Verdict, u64, u64, String) {
    let r = run_with("LazyCup", config, &Options::default())
        .unwrap_or_else(|e| panic!("{config}: {e:?}"));
    let trace = r.trace.map(|t| t.text).unwrap_or_default();
    (r.verdict, r.stats.distinct, r.stats.generated, trace)
}

#[test]
fn a_union_tlc_keeps_unbuilt_is_assigned_operand_by_operand() {
    // <<1, 1>> is in both operands and assigned twice from each state
    let (v, d, g, _) = lazy_cup("LazyCupL");
    assert_eq!((v, d, g), (Verdict::Passed, 4, 17));
    let (v, d, g, _) = lazy_cup("LazyCupP");
    assert_eq!((v, d, g), (Verdict::Passed, 4, 17));
    // an empty set written out gives the product alone
    let (v, d, g, _) = lazy_cup("LazyCupE");
    assert_eq!((v, d, g), (Verdict::Passed, 3, 7));
    // <<2, 1>> comes after <<1, 1>>, <<3, 3>> and <<1, 1>> again
    let (v, d, g, trace) = lazy_cup("LazyCupTwo");
    assert_eq!(
        v,
        Verdict::Violated {
            invariant: "NoTwoOne".into()
        }
    );
    assert_eq!((d, g), (4, 5));
    assert!(
        trace.ends_with("/\\ x = <<2, 1>>\n/\\ s = {<<5, 5>>}"),
        "{trace}"
    );
    // the set written out comes first though the product is written first
    let (v, d, g, _) = lazy_cup("LazyCupSwap");
    assert_eq!(
        v,
        Verdict::Violated {
            invariant: "NoThree".into()
        }
    );
    assert_eq!((d, g), (3, 3));
    // Init assigns in the same order
    let (v, _, _, trace) = lazy_cup("LazyCupInitTwo");
    assert_eq!(
        v,
        Verdict::Violated {
            invariant: "NoTwoOne".into()
        }
    );
    assert!(trace.contains("/\\ x = <<2, 1>>"), "{trace}");
    // and so does ENABLED's search for a witness, which meets <<3, 3>> first
    let (v, d, g, _) = lazy_cup("LazyCupWitness");
    assert_eq!((v, d, g), (Verdict::Passed, 4, 17));
    // a union a LET or a kept definition names, and one with a variable, as TLC 2026.11.28
    // walks them
    for (config, d, g) in [
        ("LazyCupLet", 3, 10),
        ("LazyCupKept", 3, 10),
        ("LazyCupVar", 3, 7),
    ] {
        let (v, dd, gg, _) = lazy_cup(config);
        assert_eq!((v, dd, gg), (Verdict::Passed, d, g), "{config}");
    }
}

#[test]
fn a_definition_a_module_sees_alone_keeps_its_module() {
    // ScopeClashHelper's LOCAL `Sum` and the `Twice` and Java `SetToSeqs` its LOCAL INSTANCEs
    // bring stay its own beside the root's definitions of those names (TLC 2026.11.28: exit 0,
    // 3 distinct, 3 generated, depth 3)
    let r = run("ScopeClash").unwrap_or_else(|e| panic!("ScopeClash checks: {e:?}"));
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3, 3, 3)
    );
}

#[test]
fn startup_computes_operators_and_parameterized_instances_but_no_theorem() {
    // TLC 2026.11.28 never computes the THEOREM's print and unbounded `\A`, prints `Plain`'s
    // once, and passes (1 distinct, 2 generated)
    let r = run("ScopeTheorem").unwrap_or_else(|e| panic!("ScopeTheorem checks: {e:?}"));
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(r.prints.values(), vec![vec!["\"plain\"".to_string()]]);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    // the ASSUME applies the parameterized instance P(c) for each c (TLC: 1 distinct, 2
    // generated)
    let r = run("ScopeParam").unwrap_or_else(|e| panic!("ScopeParam checks: {e:?}"));
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
}

fn run_inline(
    tag: &str,
    main_name: &str,
    main_tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
) -> Result<warpspec_interp::Report, Stop> {
    let dir =
        std::env::temp_dir().join(format!("warpspec-interp-test-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create tempdir");
    for (name, body) in others {
        std::fs::write(dir.join(format!("{name}.tla")), body).expect("write helper");
    }
    let spec_path = dir.join(format!("{main_name}.tla"));
    let cfg_path = dir.join(format!("{main_name}.cfg"));
    std::fs::write(&spec_path, main_tla).expect("write spec");
    std::fs::write(&cfg_path, cfg).expect("write cfg");
    let res = check(
        &spec_path,
        &cfg_path,
        &Options::default(),
        Limits::default(),
    );
    let _ = std::fs::remove_dir_all(&dir);
    res
}

#[test]
fn cyclic_subscript_lazy_rec_fn_temporal_next_prefix_ops_and_let_instance() {
    // 1. Cyclic [][Next]_vars subscript -> refusal (TLC exit 255, no states)
    let r = run_inline(
        "cyclic-sub",
        "CyclicSub",
        "---- MODULE CyclicSub ----\nVARIABLE x, z\nvars == <<x>>\nReDefVars == <<vars, z>>\nInit == x = 0 /\\ z = 0\nNext == x' = x /\\ z' = z\nSpec == Init /\\ [][Next]_vars\n====\n",
        "SPECIFICATION Spec\nCONSTANT vars <- ReDefVars\n",
        &[],
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))));

    // 2. Recursive function with a divergent unused entry: DOMAIN and applied terminating key
    // both succeed lazily without forcing the divergent entry (matching TLC OPCODE_rfs)
    let r = run_inline(
        "rec-fn-partial",
        "RecFnPartial",
        "---- MODULE RecFnPartial ----\nEXTENDS Naturals\nVARIABLE x\nf[i \\in 0..3] == IF i = 0 THEN 42 ELSE f[i]\nInit == x = f[0]\nNext == UNCHANGED x\nInv == DOMAIN f = 0..3 /\\ x = 42\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
    )
    .expect("partial recursive function");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // 3. Temporal Next short-circuited by FALSE reaches Deadlock (TLC exit 11)
    let r = run_inline(
        "temporal-next-deadlock",
        "TemporalNextDeadlock",
        "---- MODULE TemporalNextDeadlock ----\nVARIABLE x\nInit == x = 0\nNext == FALSE /\\ [][FALSE /\\ x' = x]_<<x>>\n====\n",
        "INIT Init\nNEXT Next\n",
        &[],
    )
    .expect("short-circuited temporal Next");
    assert_eq!(r.verdict, Verdict::Deadlock);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 1));

    // 4. Temporal Next evaluated at runtime raises NextError (TLC exit 75)
    let r = run_inline(
        "temporal-next-eval",
        "TemporalNextEval",
        "---- MODULE TemporalNextEval ----\nVARIABLE x\nInit == x = 0\nNext == [][FALSE /\\ x' = x]_<<x>>\n====\n",
        "INIT Init\nNEXT Next\n",
        &[],
    )
    .expect("evaluated temporal Next");
    assert!(
        matches!(&r.verdict, Verdict::NextError { message, .. } if message.contains("temporal formula ([]A)")),
        "{:?}",
        r.verdict
    );
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 1));

    // 5. Prefix built-in operators and LET INSTANCE capture
    let r = run_inline(
        "let-inst-prefix",
        "LetInstPrefix",
        "---- MODULE LetInstPrefix ----\nEXTENDS Naturals\nVARIABLE y\nASSUME \\in(1, {1}) /\\ \\cup({1}, {2}) = {1, 2}\nInit == y = 0\nNext == LET x == y + 1 M == INSTANCE Helper IN y' = (M!xplus1 - 1) % 5\nSpec == Init /\\ [][Next]_y /\\ WF_y(Next)\nLiveness == []<>(y = 4)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Liveness\n",
        &[(
            "Helper",
            "---- MODULE Helper ----\nEXTENDS Naturals\nVARIABLE x\nxplus1 == x + 1\n====\n",
        )],
    )
    .expect("LET INSTANCE + prefix builtins");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (5, 6, 5)
    );
}

#[test]
fn state_memo_lazy_cache_and_deep_finite_subscript_match_tlc() {
    // A state-memoized function reading a subset of variables must stay lazy on application
    // so unread entries (here `1 \div x` when `x = 0`) are not forced (TLC: exit 0, 1 distinct, 2 generated)
    let r = run_inline(
        "state-memo-lazy",
        "StateMemoLazy",
        "---- MODULE StateMemoLazy ----\nEXTENDS Naturals\nVARIABLE x, y\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\nF == [i \\in 0..1 |-> IF i = 0 THEN x ELSE 1 \\div x]\nInv == F[0] = 0\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
    )
    .expect("state_memo function applies lazily");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // A LET definition or operator argument returning a lazy function constructor through IF
    // caches the evaluated bounds on first use, matching TLC's LazyValue + FcnLambdaValue
    // (TLC: exit 0, 1 distinct, 2 generated)
    let r = run_inline(
        "lazy-lambda-memo",
        "LazyLambdaMemo",
        "---- MODULE LazyLambdaMemo ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nApplyTwice(f) == f[TRUE] /\\ f[TRUE]\nInv ==\n    /\\ TLCSet(0, 0)\n    /\\ (LET f == IF TRUE THEN [i \\in {TLCSet(0, TLCGet(0) + 1), TRUE} |-> i] ELSE <<>>\n        IN f[TRUE] /\\ f[TRUE])\n    /\\ TLCGet(0) = 1\n    /\\ TLCSet(0, 0)\n    /\\ ApplyTwice(IF TRUE THEN [i \\in {TLCSet(0, TLCGet(0) + 1), TRUE} |-> i] ELSE <<>>)\n    /\\ TLCGet(0) = 1\n    /\\ TLCSet(0, 0)\n    /\\ (LET f == (LET a == TLCSet(0, TLCGet(0) + 1) IN [i \\in {0} |-> a])\n        IN f[0] /\\ f[0])\n    /\\ TLCGet(0) = 1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
    )
    .expect("lazy lambda bounds cached once");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // A finite 70-deep nested tuple subscript or non-recursive nested operator call is not a cycle
    let mut sub = "x".to_string();
    for _ in 0..70 {
        sub = format!("<<{sub}>>");
    }
    let deep_tla = format!(
        "---- MODULE DeepSub ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nWrap(a) == <<a>>\nSpec == Init /\\ [][Next]_(Wrap(Wrap({sub})))\n====\n"
    );
    let r = run_inline(
        "deep-sub",
        "DeepSub",
        &deep_tla,
        "SPECIFICATION Spec\n",
        &[],
    )
    .expect("deep finite subscript passes");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // Subscript cycle checked at the [][Next]_vars conjunct's own position:
    // Init /\ [][Next]_vars /\ Flag (Flag == FALSE) -> StackOverflowError (TLC exit 255),
    // whereas Flag /\ Init /\ [][Next]_vars -> trivially false (TLC exit 151/spec check).
    let r = run_inline(
        "sub-before-false",
        "SubBeforeFalse",
        "---- MODULE SubBeforeFalse ----\nVARIABLE x\nvars == <<x>>\nReDefVars == vars\nFlag == FALSE\nInit == x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_vars /\\ Flag\n====\n",
        "SPECIFICATION Spec\nCONSTANT vars <- ReDefVars\n",
        &[],
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))));

    let r = run_inline(
        "false-before-sub",
        "FalseBeforeSub",
        "---- MODULE FalseBeforeSub ----\nVARIABLE x\nvars == <<x>>\nReDefVars == vars\nFlag == FALSE\nInit == x = 0\nNext == UNCHANGED x\nSpec == Flag /\\ Init /\\ [][Next]_vars\n====\n",
        "SPECIFICATION Spec\nCONSTANT vars <- ReDefVars\n",
        &[],
    );
    assert!(
        matches!(&r, Err(Stop::Config(e)) if e.fault == ConfigFault::TriviallyFalse && e.message.contains("trivially false")),
        "expected trivially false config error, got {r:?}"
    );

    // Cyclic subscript through an operator argument (TLC overflows its stack in SubscriptCollector)
    let r = run_inline(
        "ho-sub-cycle",
        "HoSubCycle",
        "---- MODULE HoSubCycle ----\nVARIABLE x\nApply(Op(_), v) == Op(v)\nRECURSIVE Rec(_)\nRec(v) == Rec(v)\nInit == x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_(Apply(Rec, x))\n====\n",
        "SPECIFICATION Spec\n",
        &[],
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))));

    // Effectful WITH substitution in a LET INSTANCE is refused rather than sharing one LET cache
    // across separate instantiated definitions (where TLC runs one SubstInNode per definition)
    let r = run_inline(
        "let-inst-effectful-with",
        "LetInstEffectfulWith",
        "---- MODULE LetInstEffectfulWith ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv ==\n    /\\ TLCSet(1, 0)\n    /\\ LET I == INSTANCE SubMod WITH v <- TLCSet(1, TLCGet(1) + 1)\n       IN I!D /\\ I!E /\\ TLCGet(1) = 2\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[(
            "SubMod",
            "---- MODULE SubMod ----\nCONSTANT v\nD == v\nE == v\n====\n",
        )],
    );
    assert!(
        matches!(r, Err(Stop::Unsupported(_))),
        "expected refusal on effectful LET INSTANCE WITH, got {r:?}"
    );

    // A function returned out of a LET keeps its cached LET lambdas alive for both direct
    // SelfFrame and nested-LET lambdas so bounds/effects run once, matching TLC (exit 0)
    let r = run_inline(
        "escaped-lazy-fn-cache",
        "EscapedLazyFnCache",
        "---- MODULE EscapedLazyFnCache ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nf[i \\in 0..2] == IF i = 0 THEN 1 \\div 0 ELSE f[i - 1]\nDom(h) == DOMAIN h\nInv ==\n    /\\ TLCSet(0, 0)\n    /\\ (LET g == [i \\in {TLCSet(0, TLCGet(0) + 1), TRUE} |-> i]\n        IN IF g[TRUE] THEN [j \\in {0} |-> g[TRUE]] ELSE [j \\in {0} |-> FALSE])[0]\n    /\\ TLCGet(0) = 1\n    /\\ TLCSet(0, 0)\n    /\\ (LET g == (LET a == TLCSet(0, TLCGet(0) + 1) IN [i \\in {0} |-> a])\n        IN IF g[0] THEN [j \\in {0} |-> g[0]] ELSE [j \\in {0} |-> FALSE])[0]\n    /\\ TLCGet(0) = 1\n    /\\ (LET h == f IN DOMAIN h = 0..2 /\\ Dom(h) = 0..2 /\\ DOMAIN (IF TRUE THEN h ELSE <<>>) = 0..2)\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
    )
    .expect("escaped lazy function keeps cached bounds and lazy DOMAIN through LET/arg/IF");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // TLC forces non-recursive entries before reading the domain
    let r = run_inline(
        "eager-nonrec-domain",
        "EagerNonrecDomain",
        "---- MODULE EagerNonrecDomain ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == DOMAIN [i \\in 0..1 |-> 1 \\div 0] = 0..1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
    );
    let r = r.expect("eager function error");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { message, .. } if message.contains("\\div is 0"))
    );
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 1));

    // Finite higher-order subscript reduction: F(Wrap, x) -> Wrap(x) -> F(Id, x) -> Id(x) -> x
    // terminates in TLC (exit 0, 1 distinct, 2 generated) even though F appears twice on the stack
    // with different operator arguments (and likewise through an intermediate LET operator).
    let r = run_inline(
        "ho-finite-sub",
        "HoFiniteSub",
        "---- MODULE HoFiniteSub ----\nVARIABLE x\nId(t) == t\nF(Op(_), t) == Op(t)\nWrap(t) == F(Id, t)\nInit == x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_(F(Wrap, x))\n====\n",
        "SPECIFICATION Spec\n",
        &[],
    )
    .expect("finite higher-order subscript passes");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    let r = run_inline(
        "ho-finite-let-sub",
        "HoFiniteLetSub",
        "---- MODULE HoFiniteLetSub ----\nVARIABLE x\nId(t) == t\nF(Op(_), t) == LET G(u) == Op(u) IN G(t)\nWrap(t) == F(Id, t)\nInit == x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_(F(Wrap, x))\n====\n",
        "SPECIFICATION Spec\n",
        &[],
    )
    .expect("finite higher-order subscript through LET passes");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // Repeating a higher-order operator with the same operator argument is a confirmed cycle
    // (TLC: exit 255, StackOverflowError).
    let r = run_inline(
        "ho-loop-sub",
        "HoLoopSub",
        "---- MODULE HoLoopSub ----\nVARIABLE x\nId(t) == t\nRECURSIVE Loop(_, _)\nLoop(Op(_), t) == Loop(Op, t)\nInit == x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_(Loop(Id, x))\n====\n",
        "SPECIFICATION Spec\n",
        &[],
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))));
}

fn check_inline(name: &str, tla: &str, cfg_src: &str, opts: &Options) -> Result<Report, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-interp-lazy-{name}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let sp = dir.join(format!("{name}.tla"));
    let cp = dir.join(format!("{name}.cfg"));
    std::fs::write(&sp, tla).expect("write spec");
    std::fs::write(&cp, cfg_src).expect("write cfg");
    let res = check(&sp, &cp, opts, Limits::default());
    let _ = std::fs::remove_dir_all(&dir);
    res
}

#[test]
fn lazy_functions_except_domain_and_primed_capture_match_tlc() {
    let tla = r#"---- MODULE LazyFunOps ----
EXTENDS Integers, TLC
VARIABLES x, y
f1[i \in Int] == i + 2
f3[i, j \in Int, <<k, l>> \in Int \X Int, m \in {5, 7, 8}] ==
    i + 2*j + 3*k + 4*l + 5*m
f4[i, j \in Int] == [a |-> i, b |-> j]
fp[i \in Nat] == x' + x + 2*i

Init == x = 1 /\ y = 1
Next ==
    \/ /\ x = 1 /\ x' = 2
       /\ fp[1] = 5
       /\ fp[x'] = 7
       /\ [fp EXCEPT ![x'] = x' + x + 3][2] = 6
       /\ [fp EXCEPT ![2] = x' + x + 3][x'] = 6
       /\ y' = 1
    \/ UNCHANGED <<x, y>>

Inv ==
    LET r == [a |-> f1, b |-> f4]
        nested == [i \in Nat |-> [j \in Nat |-> 2*i + j]]
        multi == [i \in Nat, j \in STRING |-> <<i + 1, j>>]
    IN /\ r.a[3] = 5
       /\ f3[1, 2, <<3, 4>>, 5] = 55
       /\ f3[<<1, 2, <<3, 4>>, 5>>] = 55
       /\ [nested EXCEPT ![5][3] = @ + 1, ![5][3] = @ + 2][5][3] = 16
       /\ [nested EXCEPT ![5][4] = @ + 2, ![5][3] = @ + 1][5][4] = 16
       /\ [f1 EXCEPT ![3] = [i \in Int |-> @ + i], ![3][6] = 44][3][6] = 44
       /\ [f1 EXCEPT ![3] = [i \in Int |-> @ + i], ![3][6] = 44][3][7] = 12
       /\ [f4 EXCEPT ![3, 4].b = 17, ![3, 4].a = 18, ![<<3, 4>>].b = @ + 5][3, 4].b = 22
       /\ [f4 EXCEPT ![3, 4].b = 17, ![3, 4].a = 18][3, 4].a = 18
       /\ [multi EXCEPT ![22, "d"] = @[1]][22, "d"] = 23
       /\ [multi EXCEPT ![22, "c"] = 15][22, "b"] = <<23, "b">>
       /\ 5 \in DOMAIN f1
       /\ {1, 2, 3} \in DOMAIN [T \in SUBSET Int |-> T \cup {1}]
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r = check_inline("LazyFunOps", tla, cfg, &Options::default()).expect("LazyFunOps checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (2, 4, 2)
    );
}

#[test]
fn lazy_filters_and_infinite_set_ops_match_tlc() {
    let tla = r#"---- MODULE LazyFilterOps ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = TRUE
Next == UNCHANGED x
Inv ==
    LET S1 == [l1 : Int, l2 : [{1, 2} -> {i \in Int : i > 5}]]
        S2(j) == [l1 : {1, 3}, l2 : {f \in [{1, 2} -> 1..10] : f[1] > j /\ f[2] > j}]
        C == Int \cap Nat
    IN /\ ({1, 2, 3, 4} \cap {i \in Int : i > 2}) = {3, 4}
       /\ ({1, 2, 3, 4} \ {i \in Int : i > 2}) = {1, 2}
       /\ ~({1, 2, 3} \subseteq {i \in Int : i < 3})
       /\ [l1 |-> 1, l2 |-> [i \in {1, 2} |-> i + 5]] \in S1
       /\ [l1 |-> 1, l2 |-> [i \in {1, 2} |-> i + 4]] \notin S1
       /\ (S2(5) \subseteq S1)
       /\ ~(S2(4) \subseteq S1)
       /\ <<1, 2>> \in Seq({n \in Int : n < 22})
       /\ <<1, 2>> \notin Seq({n \in Int : n > 22})
       /\ 3 \in C /\ -1 \notin C
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r = check_inline("LazyFilterOps", tla, cfg, &Options::default()).expect("LazyFilterOps");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );
}

#[test]
fn infinite_state_values_under_view_pass_serial_and_parallel() {
    let tla = r#"---- MODULE InfiniteView ----
EXTENDS Integers
VARIABLES nat, sub, fcn, pred, i, k
Init == /\ nat = Nat
        /\ sub = SUBSET Nat
        /\ fcn = [n \in Nat |-> n]
        /\ pred = {n \in Nat : n > 0}
        /\ i = 0
        /\ k \in 1..8
Next == /\ i < 3
        /\ i' = i + 1
        /\ UNCHANGED <<nat, sub, fcn, pred, k>>
View == <<i, k>>
Inv == /\ 1 \in nat /\ -1 \notin nat
       /\ {0, 1} \in sub /\ {-1} \notin sub
       /\ fcn[42] = 42
       /\ 1 \in pred /\ 0 \notin pred
====
"#;
    let cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for workers in [1, 2] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check_inline("InfiniteView", tla, cfg, &opts)
            .unwrap_or_else(|e| panic!("InfiniteView workers={workers}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (32, 32, 4)
        );
    }
}

#[test]
fn fingerprint_time_listing_raises_on_unfingerprintable_states_and_skips_pruned() {
    // SUBSET(SUBSET(1..36)) overflows TLC's 32-bit SubsetValue.size() when fingerprinting Init
    let fp_init = r#"---- MODULE FpOverflowInit ----
EXTENDS Integers
VARIABLE x
Init == x = SUBSET (SUBSET (1..36))
Next == UNCHANGED x
====
"#;
    let r = check_inline(
        "FpOverflowInit",
        fp_init,
        "INIT Init\nNEXT Next\n",
        &tlc_integers(),
    )
    .expect("FpOverflowInit checks");
    assert!(
        matches!(
            &r.verdict,
            Verdict::InitError {
                message,
                at: InitStep::State(StateCheck::Fingerprint, InitTotals::SoFar),
            } if message.contains("Overflow")
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(totals(&r), (None, 1, 0, 0, 1));

    // DoInitFunctor counts the two remaining states after a FingerprintException
    // but adds neither of them to the queue or the distinct states
    let more = fp_init.replace(
        "SUBSET (SUBSET (1..36))",
        r"SUBSET (SUBSET (1..36)) \/ x = 1 \/ x = 2",
    );
    let r = check_inline(
        "FpOverflowInit",
        &more,
        "INIT Init\nNEXT Next\n",
        &tlc_integers(),
    )
    .expect("FpOverflowInit with more initial states checks");
    assert!(
        matches!(
            &r.verdict,
            Verdict::InitError {
                at: InitStep::State(StateCheck::Fingerprint, InitTotals::Replayed(3)),
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(totals(&r), (None, 1, 0, 0, 1));

    // Infinite values (Nat, LazyFun, LazyFilter) in Init without VIEW fail fingerprinting
    for (tag, expr) in [
        ("Nat", "Nat"),
        ("Fun", "[n \\in Nat |-> n]"),
        ("Filter", "{n \\in Nat : n > 0}"),
    ] {
        let tla = format!(
            "---- MODULE FpInf{tag} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {expr}\nNext == UNCHANGED x\n====\n"
        );
        let r = check_inline(
            &format!("FpInf{tag}"),
            &tla,
            "INIT Init\nNEXT Next\n",
            &Options::default(),
        );
        let r = r.unwrap_or_else(|e| panic!("FpInf{tag}: {e:?}"));
        // the error state must show what TLC prints, not a placeholder
        let shown = match tag {
            "Fun" => Some(
                "x = [n \\in Nat |-> <expression line 4, col 28 to line 4, col 28 of \
                 module FpInfFun>]",
            ),
            "Filter" => Some(
                "x = {n \\in Nat : <expression line 4, col 26 to line 4, col 30 of \
                 module FpInfFilter> }",
            ),
            _ => None,
        };
        if let Some(shown) = shown {
            let Some(InitDiagnostic::Evaluation { context, .. }) = &r.init_diagnostic else {
                panic!("FpInf{tag}: {:?}", r.init_diagnostic);
            };
            let InitialContext::AtState(state) = &**context else {
                panic!("FpInf{tag}: {context:?}");
            };
            assert!(state.text.contains(shown), "{}", state.text);
        }
        assert!(
            matches!(
                &r.verdict,
                Verdict::InitError {
                    at: InitStep::State(StateCheck::Fingerprint, InitTotals::SoFar),
                    ..
                }
            ),
            "FpInf{tag}: {:?}",
            r.verdict
        );
        assert_eq!(totals(&r), (None, 1, 0, 0, 1), "FpInf{tag}");
    }

    // A pruned successor holding Nat is never fingerprinted, so the check passes
    let pruned = r#"---- MODULE FpPrunedNat ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = {}
Next == x = 0 /\ x' = 1 /\ y' = Nat
Keep == x = 0
====
"#;
    let r = check_inline(
        "FpPrunedNat",
        pruned,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
    )
    .expect("FpPrunedNat checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );
}

#[test]
fn subset_subseteq_subset_avoids_powerset_enumeration() {
    let tla = r#"---- MODULE SubsetEqLazy ----
EXTENDS Integers
VARIABLE b
Init == b = TRUE
Next == b' = /\ (SUBSET (1..23) \subseteq SUBSET (1..42))
             /\ ~(SUBSET (1..42) \subseteq SUBSET (1..23))
             /\ (SUBSET (2..42) \subseteq SUBSET (1..42))
             /\ (SUBSET {1} \subseteq SUBSET Int)
             /\ (SUBSET {1} \subseteq SUBSET Nat)
Inv == b = TRUE
====
"#;
    let r = check_inline(
        "SubsetEqLazy",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
    )
    .expect("SubsetEqLazy checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );

    // TLC refuses `SUBSET Nat \subseteq SUBSET Int` because `Nat` is not `Enumerable`;
    // warpspec must not silently accept it as TRUE
    let non_enum = r#"---- MODULE SubsetEqNat ----
EXTENDS Integers
VARIABLE b
Init == b = (SUBSET Nat \subseteq SUBSET Int)
Next == UNCHANGED b
====
"#;
    let r = check_inline(
        "SubsetEqNat",
        non_enum,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
    );
    assert!(
        !matches!(
            r,
            Ok(Report {
                verdict: Verdict::Passed,
                ..
            })
        ),
        "SUBSET Nat \\subseteq SUBSET Int must not pass: {r:?}"
    );
}

#[test]
fn lazy_equality_and_ordering_preserve_tlc_left_operand_dispatch() {
    // TLC dispatches `=` and `compareTo` on the left operand: an untyped model value on the
    // right does NOT short-circuit `FcnLambdaValue`, `SetPredValue`, `SubsetValue`, or
    // `SetCapValue`, whereas an untyped model value on the left returns FALSE without
    // materializing the right operand
    let left_fails = [
        ("FunNeqModel", "[n \\in Nat |-> n] # M"),
        ("FilterNeqModel", "{n \\in Nat : n > 0} # M"),
        ("SubsetNeqModel", "(SUBSET Nat) # M"),
        ("CapNeqModel", "(Int \\cap Nat) # M"),
        ("IntvOverflowNeqModel", "(0..2147483647) # M"),
    ];
    for (tag, expr) in left_fails {
        let tla = format!(
            "---- MODULE LazyEq{tag} ----\nEXTENDS Naturals, Integers\nCONSTANT M\nASSUME {expr}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n"
        );
        let r = check_inline(
            &format!("LazyEq{tag}"),
            &tla,
            "CONSTANT M = M\nINIT Init\nNEXT Next\n",
            &tlc_integers(),
        )
        .unwrap_or_else(|e| panic!("LazyEq{tag}: {e:?}"));
        assert!(
            matches!(r.verdict, Verdict::Assumption { .. }),
            "LazyEq{tag} must fail assumption like TLC, got {:?}",
            r.verdict
        );
    }

    // Reversed operand order dispatches `ModelValue.equals` and passes without materializing
    let right_passes = r#"---- MODULE ModelEqLazyRight ----
EXTENDS Naturals, Integers
CONSTANT M
ASSUME M # [n \in Nat |-> n]
ASSUME M # {n \in Nat : n > 0}
ASSUME M # (SUBSET Nat)
ASSUME M # (Int \cap Nat)
ASSUME M # (0..2147483647)
VARIABLE x
Init == x = 0
Next == x' = x
====
"#;
    let r = check_inline(
        "ModelEqLazyRight",
        right_passes,
        "CONSTANT M = M\nINIT Init\nNEXT Next\n",
        &tlc_integers(),
    )
    .expect("ModelEqLazyRight checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );
}

#[test]
fn an_infinite_function_or_filter_is_never_shown_as_a_placeholder() {
    // Under VIEW, a state can carry an infinite function or filter. The trace to a false
    // invariant shows either as TLC does, where its body is
    let cases = [
        (
            "Fun",
            "[n \\in Nat |-> n]",
            "f = [n \\in Nat |-> <expression line 4, col 37 to line 4, col 37 of \
             module LazyTraceFun>]",
        ),
        (
            "Filter",
            "{n \\in Nat : n > 0}",
            "f = {n \\in Nat : <expression line 4, col 35 to line 4, col 39 of \
             module LazyTraceFilter> }",
        ),
    ];
    for (tag, val, shown) in cases {
        let tla = format!(
            "---- MODULE LazyTrace{tag} ----\nEXTENDS Naturals\nVARIABLES i, f\nInit == i = 0 /\\ f = {val}\nNext == i < 2 /\\ i' = i + 1 /\\ UNCHANGED f\nView == i\nInv == i < 1\n====\n"
        );
        let res = check_inline(
            &format!("LazyTrace{tag}"),
            &tla,
            "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &Options::default(),
        );
        let report = res.expect("TLC prints the value");
        assert!(matches!(&report.verdict, Verdict::Violated { invariant } if invariant == "Inv"));
        assert_eq!((report.stats.generated, report.stats.distinct), (2, 2));
        let text = report.trace.expect("a trace").text;
        assert!(text.contains(shown), "{text}");

        // the interpreter keeps no source range for an assumption, so it refuses the function there
        // rather than print a placeholder. TLC lists the filter as `PrintT` prints it, and fails
        let print_tla = format!(
            "---- MODULE LazyPrint{tag} ----\nEXTENDS Naturals, TLC\nASSUME PrintT({val})\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n"
        );
        let print_res = check_inline(
            &format!("LazyPrint{tag}"),
            &print_tla,
            "INIT Init\nNEXT Next\n",
            &Options::default(),
        );
        match (tag, print_res) {
            ("Fun", Err(Stop::Unsupported(_))) => {}
            ("Filter", Ok(report)) => {
                let Verdict::Assumption { message, .. } = &report.verdict else {
                    panic!("LazyPrintFilter: {:?}", report.verdict);
                };
                let listed =
                    "Attempted to enumerate { x \\in S : p(x) } when S:\nNat\nis not enumerable";
                assert!(message.contains(listed), "{message}");
                assert!(report.prints.is_empty());
            }
            (_, other) => panic!("LazyPrint{tag}: {other:?}"),
        }
    }
}

#[test]
fn parallel_view_with_lazy_cap_state_does_not_panic_in_wire_skip() {
    // Reproduces multi-worker wire encoding/skipping of `Lazy::Cap` (`Int \cap Nat`) in a
    // state under VIEW with >32 initial states and an invariant referencing both variables
    let tla = r#"---- MODULE ParLazyCapView ----
EXTENDS Naturals, Integers
VARIABLES x, s
Init == x \in 0..39 /\ s = (Int \cap Nat)
Next == x < 40 /\ x' = x + 1 /\ s' = IF x % 2 = 0 THEN (Int \cap Nat) ELSE s
View == x
Inv == x \in s
====
"#;
    for workers in [1u32, 4] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check_inline(
            "ParLazyCapView",
            tla,
            "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &opts,
        )
        .unwrap_or_else(|e| panic!("ParLazyCapView workers={workers}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "workers={workers}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (41, 80, 2),
            "workers={workers}"
        );
    }
}

#[test]
fn lazy_fun_field_access_tlceval_short_except_and_large_non_reducible_domain_match_tlc() {
    // Field access (`f.hello`) on `FcnLambdaValue` materializes via `toRcd()` in TLC and fails
    // on an infinite domain instead of selecting `"hello"`
    let rec_access = r#"---- MODULE LazyFunField ----
EXTENDS Naturals
f == [s \in STRING |-> s]
VARIABLE x
Init == x = f.hello
Next == x' = x
====
"#;
    let r = check_inline(
        "LazyFunField",
        rec_access,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
    )
    .expect("LazyFunField reports TLC error");
    assert!(
        matches!(r.verdict, Verdict::InitError { .. }),
        "LazyFunField must fail like TLC: {:?}",
        r.verdict
    );

    // `TLCEval` materializes `FcnLambdaValue` and fails on an infinite domain
    let tlc_eval = r#"---- MODULE LazyFunTlcEval ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = (TLCEval([n \in Nat |-> n])[0])
Next == x' = x
====
"#;
    let r = check_inline(
        "LazyFunTlcEval",
        tlc_eval,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
    )
    .expect("LazyFunTlcEval reports TLC error");
    assert!(
        matches!(r.verdict, Verdict::InitError { .. }),
        "LazyFunTlcEval must fail like TLC: {:?}",
        r.verdict
    );

    // Short tuple key in multi-argument `EXCEPT` fails like TLC's `FcnLambdaValue.select`
    let short_except = r#"---- MODULE LazyFunShortExcept ----
EXTENDS Naturals
f == [a \in Nat, b \in Nat |-> a + b]
g == [f EXCEPT ![<<1>>] = 0]
VARIABLE x
Init == x = g[1, 2]
Next == x' = x
====
"#;
    let r = check_inline(
        "LazyFunShortExcept",
        short_except,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
    )
    .expect("LazyFunShortExcept reports TLC error");
    assert!(
        matches!(r.verdict, Verdict::InitError { .. }),
        "LazyFunShortExcept must fail like TLC: {:?}",
        r.verdict
    );

    // Large non-reducible domain exceeding `-maxSetSize` stays lazy in TLC (`FcnLambdaValue`)
    let large_dom = r#"---- MODULE LazyFunLargeDom ----
EXTENDS Naturals
f == [g \in [1..2 -> 1..2000] |-> 0]
h == [f EXCEPT ![<<1, 1>>] = 42]
VARIABLE x
Init == x = (<<1, 1>> \in DOMAIN f /\ h[<<1, 1>>] = 42 /\ h[<<1, 2>>] = 0)
Next == x' = x
Inv == x = TRUE
====
"#;
    let r = check_inline(
        "LazyFunLargeDom",
        large_dom,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
    )
    .expect("LazyFunLargeDom passes like TLC");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );
}

#[test]
fn let_instance_hygiene_action_labels_and_rec_fn_startup_domain() {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-interp-let-inst-hygiene-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    std::fs::write(
        dir.join("SeqM.tla"),
        "---- MODULE SeqM ----\nEXTENDS Sequences\nCONSTANT N\nF == Len(<<N, N>>)\n====\n",
    )
    .expect("write SeqM");
    let spec = dir.join("Hygiene.tla");
    let cfg = dir.join("Hygiene.cfg");
    std::fs::write(
        &spec,
        "---- MODULE Hygiene ----\nEXTENDS Naturals\nVARIABLE x\n\
         Op(N) == LET Len(s) == 100\n             I == INSTANCE SeqM\n         IN I!F\n\
         Init == x = Op(1)\nNext == UNCHANGED x\nInv == x = 2\n====\n",
    )
    .expect("write Hygiene");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");
    let r = check(&spec, &cfg, &Options::default(), Limits::default()).expect("check Hygiene");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // Substituted LET INSTANCE keeps <I!N> as a single unsplit action like TLC
    std::fs::write(
        dir.join("ActH.tla"),
        "---- MODULE ActH ----\nEXTENDS Naturals\nVARIABLE v\n\
         A == v' = v + 1\nB == v' = v + 2\nN == A \\/ B\n====\n",
    )
    .expect("write ActH");
    let act_spec = dir.join("ActS.tla");
    let act_cfg = dir.join("ActS.cfg");
    std::fs::write(
        &act_spec,
        "---- MODULE ActS ----\nEXTENDS Naturals\nVARIABLE y\nInit == y = 0\n\
         Next == LET I == INSTANCE ActH WITH v <- y IN I!N\nInv == y < 2\n====\n",
    )
    .expect("write ActS");
    std::fs::write(&act_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write ActS cfg");
    let r = check(&act_spec, &act_cfg, &Options::default(), Limits::default()).expect("check ActS");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let trace = r.trace.expect("trace");
    assert_eq!(trace.json["trace"][1]["action"], "I!N");

    // Constant recursive function domain evaluates Print once at startup (including self-value
    // uses like `Apply0(f)` and `DOMAIN f`), complete function value works without RefCell borrow
    // panic, and shared repeated unions in cached domains refuse across both 1 and 2 workers
    let rec_spec = dir.join("RecDom.tla");
    let rec_cfg = dir.join("RecDom.cfg");
    std::fs::write(
        &rec_spec,
        "---- MODULE RecDom ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x\n\
         Apply0(g) == g[0]\n\
         f[i \\in Print(\"dom\", 0..3)] == IF i = 0 THEN 0 ELSE f[i - 1] + 1\n\
         g[i \\in Print(\"self_param\", 0..3)] == IF i = 0 THEN 0 ELSE Apply0(g) + 1\n\
         h[i \\in Print(\"self_dom\", 0..3)] == IF i = 0 THEN 0 ELSE Cardinality(DOMAIN h)\n\
         Init == x = 0\nNext == x' = (x + 1) % 2\n\
         Inv == f[3] = 3 /\\ f[2] = 2 /\\ g[1] = 1 /\\ h[1] = 4\n====\n",
    )
    .expect("write RecDom");
    std::fs::write(&rec_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write RecDom cfg");
    let r =
        check(&rec_spec, &rec_cfg, &Options::default(), Limits::default()).expect("check RecDom");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        r.prints.values(),
        vec![
            vec!["\"dom\"".to_string(), "0..3".to_string()],
            vec!["\"self_param\"".to_string(), "0..3".to_string()],
            vec!["\"self_dom\"".to_string(), "0..3".to_string()],
        ],
        "each constant rec_fn domain Print must run once at startup"
    );

    // First use as complete function value (`Init == x = f`) must not panic on RefCell borrow
    let rec_val_spec = dir.join("RecValue.tla");
    let rec_val_cfg = dir.join("RecValue.cfg");
    std::fs::write(
        &rec_val_spec,
        "---- MODULE RecValue ----\nEXTENDS Naturals\nVARIABLE x\n\
         f[i \\in 0..3] == IF i = 0 THEN 0 ELSE f[i - 1] + 1\n\
         Init == x = f\nNext == UNCHANGED x\nInv == x[3] = 3\n====\n",
    )
    .expect("write RecValue");
    std::fs::write(&rec_val_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .expect("write RecValue cfg");
    let r = check(
        &rec_val_spec,
        &rec_val_cfg,
        &Options::default(),
        Limits::default(),
    )
    .expect("check RecValue");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // Renamed local action enclosing a LET INSTANCE keeps its original source label (<Len>)
    let label_spec = dir.join("LabelRename.tla");
    let label_cfg = dir.join("LabelRename.cfg");
    std::fs::write(
        &label_spec,
        "---- MODULE LabelRename ----\nEXTENDS Naturals\nVARIABLE x\n\
         Init == x = 0\n\
         Next == LET Len == x' = x + 1\n             I == INSTANCE SeqM WITH N <- 1\n         IN Len\n\
         Inv == x < 1\n====\n",
    )
    .expect("write LabelRename");
    std::fs::write(&label_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .expect("write LabelRename cfg");
    let r = check(
        &label_spec,
        &label_cfg,
        &Options::default(),
        Limits::default(),
    )
    .expect("check LabelRename");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let trace = r.trace.expect("trace");
    assert_eq!(trace.json["trace"][1]["action"], "Len");

    // Wide frontier (>= 40 states) actually exercises parallel worker pool transfer of cached
    // rec_fn domains: both passing transfer and shared-union refusal match 1-worker behavior
    let par_ok_spec = dir.join("ParRecOk.tla");
    let par_ok_cfg = dir.join("ParRecOk.cfg");
    std::fs::write(
        &par_ok_spec,
        "---- MODULE ParRecOk ----\nEXTENDS Naturals\nVARIABLE x, j\n\
         f[i \\in 0..3] == IF i = 0 THEN 0 ELSE f[i - 1] + 1\n\
         Init == x = 0 /\\ j \\in 1..40\n\
         Next == x' = (x + 1) % 2 /\\ UNCHANGED j\n\
         Inv == f[3] = 3 /\\ x \\in {0, 1}\n====\n",
    )
    .expect("write ParRecOk");
    std::fs::write(&par_ok_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .expect("write ParRecOk cfg");
    for workers in [1u32, 2] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check(&par_ok_spec, &par_ok_cfg, &opts, Limits::default()).expect("check ParRecOk");
        assert_eq!(r.verdict, Verdict::Passed, "workers={workers}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated),
            (80, 120),
            "workers={workers}"
        );
    }

    for (name, src) in [
        (
            "RecDomDirect",
            "---- MODULE RecDomDirect ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x, j\n\
             f[i \\in (SUBSET {0}) \\cup (SUBSET {0})] == IF i = {} THEN 0 ELSE f[{}]\n\
             Warm == Print(\"warm\", f[{}])\n\
             ASSUME Cardinality(DOMAIN f) = 2\n\
             Init == x = {} /\\ j \\in 1..40\n\
             Next == x' \\in DOMAIN f /\\ UNCHANGED j\n\
             Inv == x \\in {{}, {0}}\n====\n",
        ),
        (
            "RecDomWorkers",
            "---- MODULE RecDomWorkers ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x, j\n\
             S == (SUBSET {0}) \\cup (SUBSET {0})\n\
             f[i \\in S] == IF i = {} THEN 0 ELSE f[{}]\n\
             Warm == Print(\"warm\", f[{}])\n\
             ASSUME Cardinality(S) = 2\n\
             Init == x = {} /\\ j \\in 1..40\n\
             Next == x' \\in DOMAIN f /\\ UNCHANGED j\n\
             Inv == x \\in {{}, {0}}\n====\n",
        ),
    ] {
        let p = dir.join(format!("{name}.tla"));
        let c = dir.join(format!("{name}.cfg"));
        std::fs::write(&p, src).expect("write shared union rec_fn spec");
        std::fs::write(&c, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");
        for workers in [1u32, 2] {
            let opts = Options {
                workers,
                ..Options::default()
            };
            let err = check(&p, &c, &opts, Limits::default())
                .expect_err("shared repeated union in cached rec_fn domain must refuse");
            // a refusal past startup keeps the line Warm printed as TLC evaluated it
            let warm = [vec!["\"warm\"".to_string(), "0".to_string()]];
            assert!(
                match &err {
                    Stop::Unsupported(m) => m.contains("unbuilt union"),
                    Stop::Startup {
                        stop: reason,
                        prints: startup,
                        ..
                    } =>
                        matches!(&**reason,Stop::Unsupported(why) if why.contains("unbuilt union"))
                            && *startup == warm,
                    _ => false,
                },
                "{name} workers={workers}: {err:?}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}
#[test]
fn cdot_and_enabled_match_tlc_state_levels_and_fairness_subscript() {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-interp-cdot-levels-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");

    // TLC's exact (TLCGet("level"), TLCGet("level")') in A and B of A \cdot B:
    // eval (ACTION_CONSTRAINT): A sees (L, 1), B sees (L+1, L+1)
    // Next (getNextStates): A sees (L, L), B sees (L+1, L+1)
    // ENABLED (enabled): plain sees (L, 1); A sees (L, L), B sees (L+1, 1)
    let cases = [
        (
            "EvalCdotLvl",
            "---- MODULE EvalCdotLvl ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\n\
             Next == x < 2 /\\ x' = x + 1\n\
             A == x' = x + 1 /\\ PrintT(<<\"eval_A\", x, TLCGet(\"level\"), TLCGet(\"level\")'>>)\n\
             B == x' = x /\\ PrintT(<<\"eval_B\", x, TLCGet(\"level\"), TLCGet(\"level\")'>>)\n\
             Con == A \\cdot B\n====\n",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
            vec![
                "<<\"eval_A\", 0, 1, 1>>",
                "<<\"eval_B\", 1, 2, 2>>",
                "<<\"eval_A\", 1, 2, 1>>",
                "<<\"eval_B\", 2, 3, 3>>",
            ],
        ),
        (
            "NextCdotLvl",
            "---- MODULE NextCdotLvl ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\n\
             A == x < 2 /\\ x' = x + 1 /\\ PrintT(<<\"next_A\", x, TLCGet(\"level\"), TLCGet(\"level\")'>>)\n\
             B == x' = x /\\ PrintT(<<\"next_B\", x, TLCGet(\"level\"), TLCGet(\"level\")'>>)\n\
             Next == A \\cdot B\n====\n",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            vec![
                "<<\"next_A\", 0, 1, 1>>",
                "<<\"next_B\", 1, 2, 2>>",
                "<<\"next_A\", 1, 2, 2>>",
                "<<\"next_B\", 2, 3, 3>>",
            ],
        ),
        (
            "EnCdotLvl",
            "---- MODULE EnCdotLvl ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\n\
             A == x' = x + 1 /\\ PrintT(<<\"en_A\", x, TLCGet(\"level\"), TLCGet(\"level\")'>>)\n\
             B == x' = x /\\ PrintT(<<\"en_B\", x, TLCGet(\"level\"), TLCGet(\"level\")'>>)\n\
             Next == x < 2 /\\ x' = x + 1\n\
             Inv == ENABLED (A \\cdot B)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            vec![
                "<<\"en_A\", 0, 1, 1>>",
                "<<\"en_B\", 1, 2, 1>>",
                "<<\"en_A\", 1, 2, 2>>",
                "<<\"en_B\", 2, 3, 1>>",
                "<<\"en_A\", 2, 3, 3>>",
                "<<\"en_B\", 3, 4, 1>>",
            ],
        ),
        (
            "EnPlainLvl",
            "---- MODULE EnPlainLvl ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\n\
             Next == x < 2 /\\ x' = x + 1\n\
             A == x' = x + 1 /\\ PrintT(<<\"en\", x, TLCGet(\"level\"), TLCGet(\"level\")'>>)\n\
             Inv == ENABLED A\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            vec![
                "<<\"en\", 0, 1, 1>>",
                "<<\"en\", 1, 2, 1>>",
                "<<\"en\", 2, 3, 1>>",
            ],
        ),
    ];
    for (name, src, cfg, want_prints) in cases {
        let p = dir.join(format!("{name}.tla"));
        let c = dir.join(format!("{name}.cfg"));
        std::fs::write(&p, src).expect("write spec");
        std::fs::write(&c, cfg).expect("write cfg");
        let r = check(&p, &c, &Options::default(), Limits::default()).expect("check");
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        let got: Vec<String> = r
            .prints
            .into_values()
            .into_iter()
            .map(|line| line.join(" "))
            .collect();
        assert_eq!(got, want_prints, "{name}");
    }

    // WF_x(A \cdot BOne) compares x' against A's intermediate state (x = 1), so ENABLED is FALSE
    // at x = 0 and GoalOne == <>(x = 1) is violated on the stuttering lasso
    let fair_p = dir.join("FairCdotSub.tla");
    let fair_c = dir.join("FairCdotSub.cfg");
    std::fs::write(
        &fair_p,
        "---- MODULE FairCdotSub ----\nEXTENDS Integers\nVARIABLE x\n\
         Init == x = 0\n\
         Next == x' = 1 \\/ UNCHANGED x\n\
         A == x' = 1\n\
         B == x' = 1\n\
         Spec == Init /\\ [][Next]_x /\\ WF_x(A \\cdot B)\n\
         Goal == <>(x = 1)\n====\n",
    )
    .expect("write FairCdotSub");
    std::fs::write(&fair_c, "SPECIFICATION Spec\nPROPERTY Goal\n").expect("write FairCdotSub cfg");
    let r =
        check(&fair_p, &fair_c, &Options::default(), Limits::default()).expect("check FairCdotSub");
    assert!(
        matches!(r.verdict, Verdict::LivenessViolated { ref property, .. } if property == "Goal"),
        "expected Goal violation, got {:?}",
        r.verdict
    );

    // StateVec.addElement updates the mutable intermediate state's level to s0.level + 1 after
    // collecting the first choice of A, so later choices in A read level + 1 in both Next and eval
    let f1_cases = [
        (
            "F1Next",
            "---- MODULE F1Next ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\n\
             A == x' = 1 \\/ (x' = 2 /\\ TLCGet(\"level\")' = 2)\n\
             Next == x = 0 /\\ (A \\cdot (UNCHANGED x))\n\
             Inv == x # 2\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "F1Eval",
            "---- MODULE F1Eval ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\n\
             Next == x = 0 /\\ x' = 2\n\
             A == x' = 1 \\/ (x' = 2 /\\ TLCGet(\"level\")' = 2)\n\
             Con == A \\cdot (x' = x)\n\
             Inv == x # 2\n====\n",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Con\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "F2Next",
            "---- MODULE F2Next ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\n\
             A == x' = 0\n\
             B == x' \\in 1..2 /\\ TLCGet(\"level\") = 2\n\
             Next == x = 0 /\\ (A \\cdot B)\n\
             Inv == x # 2\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (name, src, cfg) in f1_cases {
        let p = dir.join(format!("{name}.tla"));
        let c = dir.join(format!("{name}.cfg"));
        std::fs::write(&p, src).expect("write spec");
        std::fs::write(&c, cfg).expect("write cfg");
        let r = check(&p, &c, &Options::default(), Limits::default()).expect("check");
        assert!(
            matches!(r.verdict, Verdict::Violated { ref invariant, .. } if invariant == "Inv"),
            "{name}: expected Inv violation, got {:?}",
            r.verdict
        );
    }

    // ACTION_CONSTRAINT sees the outer parent's level (1, 2) while B's choices keep level 2
    let ac_p = dir.join("F2AC.tla");
    let ac_c = dir.join("F2AC.cfg");
    std::fs::write(
        &ac_p,
        "---- MODULE F2AC ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
         Init == x = 0\n\
         A == x' = 0\n\
         B == x' \\in 1..2 /\\ PrintT(<<\"B\", x', TLCGet(\"level\")>>)\n\
         Next == x = 0 /\\ (A \\cdot B)\n\
         AC == PrintT(<<\"AC\", x, x', TLCGet(\"level\"), TLCGet(\"level\")'>>)\n====\n",
    )
    .expect("write F2AC");
    std::fs::write(
        &ac_c,
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write F2AC cfg");
    let r = check(&ac_p, &ac_c, &Options::default(), Limits::default()).expect("check F2AC");
    assert_eq!(r.verdict, Verdict::Passed, "F2AC");
    let got: Vec<String> = r
        .prints
        .into_values()
        .into_iter()
        .map(|line| line.join(" "))
        .collect();
    assert_eq!(
        got,
        vec![
            "<<\"B\", 1, 2>>",
            "<<\"AC\", 0, 1, 1, 2>>",
            "<<\"B\", 2, 2>>",
            "<<\"AC\", 0, 2, 1, 2>>",
        ],
        "F2AC"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn lazy_union_operations_errors_and_parallel_view_match_tlc() {
    let dir = std::env::temp_dir().join(format!("warpspec_lazy_union_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");

    let run_inline = |name: &str, tla: &str, cfg: &str, workers: u32| {
        let p = dir.join(format!("{name}.tla"));
        let c = dir.join(format!("{name}.cfg"));
        std::fs::write(&p, tla).expect("write tla");
        std::fs::write(&c, cfg).expect("write cfg");
        let opts = Options {
            workers,
            ..Options::default()
        };
        check(&p, &c, &opts, Limits::default())
    };

    // Core Lazy::Union operations verified against TLC (all pass: 1 distinct, 2 generated, depth 1)
    let pass_tla = r#"---- MODULE LazyUnionPass ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANTS NULL, M
VARIABLE x
Init == x = 0
Next == UNCHANGED x
UInt == UNION { Int }
UNat == UNION { Nat }
UEmpty == UNION { 1..0 }
UOne == UNION { 1..1 }
UFin == UNION { 1..3, 2..4 }
URing == [
    slots: UNION { [0..3 -> Int \cup {NULL}] },
    readers: UNION { [0..3 -> SUBSET {"r1", "r2"}] },
    writers: UNION { [0..3 -> SUBSET {"w1"}] }
]
RingVal == [
    slots |-> [i \in 0..3 |-> IF i = 0 THEN NULL ELSE i],
    readers |-> [i \in 0..3 |-> {"r1"}],
    writers |-> [i \in 0..3 |-> {}]
]
Inv ==
    /\ RingVal \in URing
    /\ 1 \in UInt
    /\ -5 \in UInt
    /\ ~(-1 \in UNat)
    /\ UFin = {1, 2, 3, 4}
    /\ Cardinality(UFin) = 4
    /\ Cardinality(UEmpty) = 0
    /\ ~IsFiniteSet(UInt)
    /\ IsFiniteSet(UFin)
    /\ IsFiniteSet(UEmpty)
    /\ IsFiniteSet(Seq(UEmpty))
    /\ IsFiniteSet([UEmpty -> Nat])
    /\ IsFiniteSet([Nat -> UOne])
    /\ IsFiniteSet([a : UEmpty, b : Nat])
    /\ IsFiniteSet(UEmpty \X Nat)
    /\ {1, 2} \in SUBSET UInt
    /\ <<1, 2>> \in Seq(UInt)
    /\ {1} \subseteq UInt
    /\ (UInt \cap {1, 2}) = {1, 2}
    /\ 1 \in (UInt \cap UNat)
    /\ ~(-1 \in (UInt \cap UNat))
    /\ 1 \in (UInt \ {2})
    /\ ~(2 \in (UInt \ {2}))
    /\ 1 \in (UInt \cup {1})
    /\ [a |-> 1] \in [a : UInt]
    /\ [i \in 0..1 |-> i] \in [0..1 -> UInt]
    /\ <<1, 2>> \in (UInt \X UInt)
    /\ Cardinality([{} -> UInt]) = 1
    /\ [{} -> UInt] = {<<>>}
    /\ [UEmpty -> Int] = {<<>>}
    /\ 1 \in UNION ({ Int } \cup SUBSET {1})
    /\ ~(M = UInt)
    /\ <<UNION 1>> # <<>>
    /\ <<UNION { 1 }>> # <<>>
    /\ <<UNION { Int }>> # <<>>
    /\ LET f == [y \in UInt |-> y + 1] IN f[5] = 6 /\ 5 \in DOMAIN f
====
"#;
    let pass_cfg =
        "INIT Init\nNEXT Next\nCONSTANTS NULL = NULL\nM = M\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let r = run_inline("LazyUnionPass", pass_tla, pass_cfg, 1).expect("LazyUnionPass checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );

    // TLC raises an evaluation error (exit 75) whenever an unlisted UNION is forced, sized,
    // formatted, compared on the left against a model value, or combined with incomparable sets
    for (name, inv_expr) in [
        ("CardUnionInt", "Cardinality(UNION { Int }) = 0"),
        ("CardUnionNonSet", "Cardinality(UNION { 1 }) = 0"),
        ("CardUnionScalar", "Cardinality(UNION 1) = 0"),
        ("FinUnionNonSet", "IsFiniteSet(UNION { 1 })"),
        ("FinUnionScalar", "IsFiniteSet(UNION 1)"),
        ("MemUnionNonSet", "1 \\in UNION { 1 }"),
        ("MemUnionScalar", "1 \\in UNION 1"),
        ("SubseteqUnionInt", "(UNION { Int }) \\subseteq Int"),
        ("ToStringUnionInt", "ToString(UNION { Int }) # \"\""),
        ("LeftModelUnionInt", "(UNION { Int }) = M"),
        (
            "CupReducibleFirst",
            "1 \\in ((UNION { Int }) \\cup {\"a\"})",
        ),
        ("CombineIncompTwo", "<<UNION { {1}, {\"a\"} }>> # <<>>"),
        ("CombineIncompOne", "<<UNION { {1, \"a\"} }>> # <<>>"),
        ("UnsortedOuterScalar", "1 \\in UNION { {1}, 2 }"),
        ("UnsortedOuterInt", "1 \\in UNION { {1}, Int }"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Integers, Sequences, FiniteSets, TLC\n\
             CONSTANT M\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv_expr}\n====\n"
        );
        let r = run_inline(
            name,
            &tla,
            "INIT Init\nNEXT Next\nCONSTANT M = M\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            1,
        )
        .unwrap_or_else(|e| panic!("{name}: expected InvariantError, got {e:?}"));
        assert!(
            matches!(
                r.verdict,
                Verdict::InvariantError {
                    ref invariant,
                    at: warpspec_interp::InvariantErrorAt::Initial(_),
                    ..
                } if invariant == "Inv"
            ),
            "{name}: expected initial InvariantError, got {:?}",
            r.verdict
        );
    }

    // TLC lists both sets to compare them, and fails on the UNION (exit 75, 1 state generated,
    // 1 distinct)
    for (name, inv_expr) in [
        ("EqUnionSelf", "(UNION { Int }) = (UNION { Int })"),
        ("EqUnionEmpty", "(UNION { Int }) = {}"),
        ("EqEmptyUnion", "{} = (UNION { Int })"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\n\
             Init == x = 0\nNext == UNCHANGED x\nInv == {inv_expr}\n====\n"
        );
        let r = run_inline(
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            1,
        )
        .unwrap_or_else(|stop| panic!("{name}: {stop:?}"));
        let Verdict::InvariantError { invariant, at, .. } = &r.verdict else {
            panic!("{name}: {:?}", r.verdict);
        };
        assert_eq!(invariant, "Inv", "{name}");
        assert!(
            matches!(at, warpspec_interp::InvariantErrorAt::Initial(_)),
            "{name}: {at:?}"
        );
        assert_eq!((r.stats.generated, r.stats.distinct), (1, 1), "{name}");
    }

    // Storing an unlisted UNION in an initial state variable fails fingerprinting and then
    // `UnionValue.toString` throws uncaught (exit 255 / InitStep::Unprintable), while storing
    // one in a successor state fails fingerprinting with NextError (exit 75)
    let fp_tla = "---- MODULE UnionFp ----\nEXTENDS Integers\nVARIABLE x\n\
                  Init == x = UNION { Int }\nNext == UNCHANGED x\n====\n";
    let r = run_inline(
        "UnionFp",
        fp_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        1,
    )
    .expect("UnionFp checks");
    assert!(
        matches!(
            r.verdict,
            Verdict::InitError {
                at: warpspec_interp::InitStep::Unprintable,
                ..
            }
        ),
        "UnionFp: expected InitError(Unprintable), got {:?}",
        r.verdict
    );

    let next_fp_tla = "---- MODULE UnionNextFp ----\nEXTENDS Integers\nVARIABLE x\n\
                       Init == x = 0\nNext == x' = UNION { Int }\n====\n";
    let r = run_inline(
        "UnionNextFp",
        next_fp_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        1,
    )
    .expect("UnionNextFp checks");
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "UnionNextFp: expected NextError, got {:?}",
        r.verdict
    );

    // Keeping an unlisted UNION in a state variable omitted from VIEW succeeds in both serial
    // and multi-worker search (exercising wire encode/decode and skip_value for LAZY_UNION)
    let view_tla = "---- MODULE UnionViewPar ----\nEXTENDS Naturals, Integers\n\
                    VARIABLES u, j\n\
                    Init == u = UNION { [0..1 -> Int] } /\\ j \\in 1..40\n\
                    Next == u' = u /\\ j' = IF j < 40 THEN j + 1 ELSE 1\n\
                    View == j\n\
                    Inv == [i \\in 0..1 |-> j] \\in u\n====\n";
    let view_cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for workers in [1u32, 2] {
        let r = run_inline("UnionViewPar", view_tla, view_cfg, workers)
            .unwrap_or_else(|e| panic!("UnionViewPar workers={workers}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "workers={workers}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (40, 80, 1),
            "workers={workers}"
        );
    }

    // TLC's `UnionValue.deepNormalize` normalizes its outer set even under VIEW, so an
    // unsorted outer set like `UNION {1, "a"}` fails with InitStep::Unprintable (exit 255)
    let view_unsorted_tla = "---- MODULE UnionViewUnsorted ----\nEXTENDS Integers\n\
                             VARIABLES u, x\n\
                             Init == u = UNION {1, \"a\"} /\\ x = 0\n\
                             Next == UNCHANGED <<u, x>>\n\
                             View == x\n====\n";
    let r = run_inline(
        "UnionViewUnsorted",
        view_unsorted_tla,
        "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n",
        1,
    )
    .expect("UnionViewUnsorted checks");
    assert!(
        matches!(
            r.verdict,
            Verdict::InitError {
                at: warpspec_interp::InitStep::Unprintable,
                ..
            }
        ),
        "UnionViewUnsorted: expected InitError(Unprintable), got {:?}",
        r.verdict
    );

    // Eager `UnionValue.union` compares elements via `equals` rather than `compareTo`, so
    // `UNION {{SUBSET Nat, SUBSET Int}}` and `UNION {{[1..2 -> Nat], [1..2 -> Int]}}` succeed
    // without listing the powersets or function sets
    let eager_eq_tla = "---- MODULE UnionEagerEq ----\nEXTENDS Integers\nVARIABLE x\n\
                        Init == x = 0\nNext == UNCHANGED x\n\
                        Inv == x = 0\n\
                            /\\ <<UNION {{SUBSET Nat, SUBSET Int}}>> # <<>>\n\
                            /\\ <<UNION {{[1..2 -> Nat], [1..2 -> Int]}}>> # <<>>\n====\n";
    let r = run_inline(
        "UnionEagerEq",
        eager_eq_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        1,
    )
    .expect("UnionEagerEq checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // `1 \in UNION ({{1}} \cup F)` returns TRUE from `{{1}}` without evaluating `F`'s failing
    // predicate (`SetPredValue.elements()` does not run the predicate in its constructor), whereas
    // `SUBSET F` lists `F` and `UNION F` advances `F` by one element in their enumerator
    // constructors, so `SUBSET F` and `UNION F` raise the `Head` fault even before `{{1}}` runs;
    // when `F`'s first element succeeds, `UNION F`'s constructor stops there and `{{1}}` matches
    let early_cup_tla = "---- MODULE UnionCupEarly ----\nEXTENDS Naturals, Sequences\n\
                         VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
                         F == {s \\in SUBSET {1} : Head(<<>>) = x}\n\
                         FPass == {s \\in SUBSET {1} : IF s = {} THEN TRUE ELSE Head(<<>>) = x}\n\
                         Inv == 1 \\in UNION ({{1}} \\cup F)\n\
                             /\\ 1 \\in UNION ({{1}} \\cup UNION FPass)\n====\n";
    let r = run_inline(
        "UnionCupEarly",
        early_cup_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        1,
    )
    .expect("UnionCupEarly checks");
    assert_eq!(r.verdict, Verdict::Passed);

    for (name, rhs) in [
        ("UnionCupSubsetF", "SUBSET F"),
        ("UnionCupNestedUnionF", "UNION F"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\n\
             VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
             F == {{s \\in SUBSET {{1}} : Head(<<>>) = x}}\n\
             Inv == 1 \\in UNION ({{{{1}}}} \\cup {rhs})\n====\n"
        );
        let r = run_inline(
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            1,
        )
        .unwrap_or_else(|e| panic!("{name}: expected InvariantError, got {e:?}"));
        assert!(
            matches!(
                r.verdict,
                Verdict::InvariantError {
                    ref invariant,
                    at: warpspec_interp::InvariantErrorAt::Initial(_),
                    ..
                } if invariant == "Inv"
            ),
            "{name}: expected initial InvariantError, got {:?}",
            r.verdict
        );
    }

    // `IsFiniteSet(UNION F)` in Next wraps the outer filter's module fault in TLC's
    // `FingerprintException` (`NextCause::Eval`, exit 75) rather than `NextCause::Module` (255)
    let outer_filt_next_tla = "---- MODULE UnionOuterFiltNext ----\nEXTENDS Naturals, Sequences, FiniteSets\n\
         VARIABLE x\nInit == x = 0\n\
         Next == x' = IF IsFiniteSet(UNION {s \\in SUBSET {1} : Head(<<>>) = x}) THEN 1 ELSE 2\n====\n";
    let r = run_inline(
        "UnionOuterFiltNext",
        outer_filt_next_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        1,
    )
    .expect("UnionOuterFiltNext checks");
    assert!(
        matches!(
            r.verdict,
            Verdict::NextError {
                cause: warpspec_interp::NextCause::Eval,
                ..
            }
        ),
        "UnionOuterFiltNext: expected NextError(Eval), got {:?}",
        r.verdict
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_early_cfg_read_does_not_replace_the_scheduled_domain_evaluation() {
    let r = check_inline(
        "EarlyDomain",
        r#"---- MODULE EarlyDomain ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
Early == Print("early", C)
f[i \in Print("domain", 0..2)] == IF i = 0 THEN 0 ELSE f[i-1] + 1
G == f[2]
Init == x = Early
Next == x' = x
Inv == f[2] = 2
===="#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT C <- G\n",
        &Options::default(),
    )
    .unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    let domain = vec!["\"domain\"".to_string(), "0..2".to_string()];
    assert_eq!(
        r.prints.values(),
        [
            domain.clone(),
            domain.clone(),
            vec!["\"early\"".into(), "2".into()],
            domain
        ]
    );
}

#[test]
fn escaped_sibling_keeps_let_effects_memoized() {
    let r = check_inline(
        "Escaped",
        r#"---- MODULE Escaped ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x' = x
Inv == LET r == LET a == [f |-> IF TLCSet(1, TLCGet(1) + 1) THEN [i \in Nat |-> i + x] ELSE <<>>]
                    g == [j \in Nat |-> a.f[j] + 1]
                IN <<a.f[1], g>>
       IN Head(r) + Head(Tail(r))[1] = 2 * x + 3 /\ TLCGet(1) = 1
===="#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
    )
    .unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
}

#[test]
fn fresh_cfg_references_do_not_share_the_recursive_calls_domain() {
    let r = check_inline(
        "FreshDomain",
        r#"---- MODULE FreshDomain ----
EXTENDS Naturals, TLC
CONSTANT C(_)
VARIABLE x
Early == Print("early", C(2))
f[i \in Print("domain", 0..2)] == IF i = 0 THEN 0 ELSE C(0) + f[i-1] + 1
H(k) == f[k]
Init == x = Early
Next == x' = x
===="#,
        "INIT Init\nNEXT Next\nCONSTANT C <- H\n",
        &Options::default(),
    )
    .unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    let domain = vec!["\"domain\"".to_string(), "0..2".to_string()];
    assert_eq!(
        r.prints.values(),
        [
            domain.clone(),
            domain.clone(),
            domain.clone(),
            vec!["\"early\"".into(), "2".into()],
            domain,
        ]
    );
}

/// Checks the module `M` with `text` under `cfg`, both written to a fresh directory
fn run_text(name: &str, text: &str, cfg: &str, opts: &Options) -> Result<Report, Stop> {
    run_texts(name, text, &[], cfg, opts)
}

/// [`run_text`] with `others`, each a module's name and text, beside `M`
fn run_texts(
    name: &str,
    text: &str,
    others: &[(&str, &str)],
    cfg: &str,
    opts: &Options,
) -> Result<Report, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_review_{}_{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a spec directory");
    for (module, text) in others {
        std::fs::write(dir.join(format!("{module}.tla")), text).expect("write a module");
    }
    let (spec, conf) = (dir.join("M.tla"), dir.join("M.cfg"));
    std::fs::write(&spec, text).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the cfg");
    let report = check(&spec, &conf, opts, Limits::default());
    std::fs::remove_dir_all(&dir).expect("remove the spec directory");
    report
}

/// Why `r` stopped with no answer
fn unsupported(r: Result<Report, Stop>) -> String {
    match r {
        Err(Stop::Startup { stop, .. }) => unsupported(Err(*stop)),
        Err(Stop::Unsupported(why)) => why,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

fn counts(r: Result<Report, Stop>) -> (u64, u64) {
    match r {
        Ok(Report {
            verdict: Verdict::Passed,
            stats,
            ..
        }) => (stats.distinct, stats.generated),
        other => panic!("expected a pass, got {other:?}"),
    }
}

/// TLC loads `_TLCTrace` and the modules it extends to write a trace, so its root table holds
/// their Java methods by bare name, and with `-noGenerateSpecTE` loads none of them: then a
/// `<-` naming `Nat` with no module importing Naturals is undefined, and the root's `Len` and
/// `Head` are the root's own definitions
#[test]
fn tlcs_trace_modules_decide_what_its_root_table_holds() {
    let no_te = Options {
        generate_spec_te: false,
        ..Options::default()
    };
    let defs = |defs: &str| {
        format!(
            "---- MODULE M ----\nCONSTANT K\nVARIABLE x\n{defs}Init == x = 0\nNext == x' = x\n====\n"
        )
    };
    let cfg = |rest: &str| format!("INIT Init\nNEXT Next\n{rest}");

    let nat = (
        defs("Inv == K = K\n"),
        cfg("CONSTANT K <- Nat\nINVARIANT Inv\n"),
    );
    assert_eq!(
        counts(run_text("nat", &nat.0, &nat.1, &Options::default())),
        (1, 2)
    );
    assert_eq!(
        config_error(run_text("nat_no_te", &nat.0, &nat.1, &no_te)),
        "The configuration file substitutes for K with the undefined identifier Nat."
    );

    let len = (
        defs("Len(s) == 0\nInv == TRUE\n"),
        cfg("INVARIANT Inv\nCONSTANT K <- Len\n"),
    );
    assert_eq!(
        counts(run_text("len", &len.0, &len.1, &Options::default())),
        (1, 2)
    );
    assert_eq!(
        config_error(run_text("len_no_te", &len.0, &len.1, &no_te)),
        "The configuration file substitutes for K with Len of different number of arguments."
    );

    let head = (
        "---- MODULE M ----\nVARIABLE x\nHead == TRUE\nInit == x = 0\nNext == x' = x\n====\n"
            .to_owned(),
        cfg("INVARIANT Head\n"),
    );
    assert_eq!(
        config_error(run_text("head", &head.0, &head.1, &Options::default())),
        "The invariant of Head is equal to <Java Method: public static tlc2.value.impl.Value \
         tlc2.module.Sequences.Head(tlc2.value.impl.Value)>"
    );
    assert_eq!(
        counts(run_text("head_no_te", &head.0, &head.1, &no_te)),
        (1, 2)
    );
}

/// TLC looks a `_POSSIBLE` predicate up in its generated wrapper after the cfg is processed, so
/// a module-scoped binding on the predicate's body is what it tracks
#[test]
fn a_possible_predicate_reads_its_scoped_binding() {
    let text = "---- MODULE M ----\nVARIABLE x\nP == x = 0\nInit == x = 0\nNext == x' = x\n====\n";
    let tracked = |name: &str, cfg: &str| match run_text(name, text, cfg, &Options::default()) {
        Ok(Report {
            verdict: Verdict::Passed,
            stats,
            possible: Some(PossibleRegisters::Counts { explorer, .. }),
            ..
        }) => ((stats.distinct, stats.generated), explorer),
        other => panic!("expected a pass with _POSSIBLE counts, got {other:?}"),
    };
    let (plain_counts, plain) = tracked("possible_plain", "INIT Init\nNEXT Next\n_POSSIBLE P\n");
    assert_eq!(plain_counts, (1, 2));
    assert_eq!(plain, Some(BTreeMap::from([("P".to_owned(), 2)])));
    let (scoped_counts, scoped) = tracked(
        "possible_scoped",
        "INIT Init\nNEXT Next\nCONSTANT P <-[M] FALSE\n_POSSIBLE P\n",
    );
    assert_eq!(scoped_counts, (1, 2));
    assert_eq!(scoped, Some(BTreeMap::from([("P".to_owned(), 0)])));
}

/// TLC's processing of a CONSTRAINT or ACTION_CONSTRAINT stores it on the named definition's
/// node in the place of a module-scoped binding on its body, which the reference a cfg
/// `_POSSIBLE` makes then misses too (TLC answers 2 generated, 1 distinct where the binding
/// would leave the possible untouched), so a constraint over a binding `_POSSIBLE` reads is
/// refused; one over a definition the cfg leaves alone is tracked
#[test]
fn a_constraint_over_a_scoped_binding_a_possible_reads_is_refused() {
    let text = "---- MODULE M ----\nVARIABLE x\nF == FALSE\nC == x = 0\nInit == x = 0\nNext == x' = x\n====\n";
    for field in ["CONSTRAINT", "ACTION_CONSTRAINT"] {
        for binding in ["C = [M] FALSE", "C <- [M] F"] {
            let cfg = format!("INIT Init\nNEXT Next\n{field} C\n_POSSIBLE C\nCONSTANT {binding}\n");
            let refused = warpspec_sema::binding::PlanRefusal::ConstraintOverScopedBinding {
                field,
                name: "C".into(),
            }
            .to_string();
            match run_text("possible_constraint", text, &cfg, &Options::default()) {
                Err(Stop::Unsupported(why)) => assert_eq!(why, refused, "{field} under {binding}"),
                other => panic!("{field} under {binding}: expected the refusal, got {other:?}"),
            }
        }
        let cfg = format!("INIT Init\nNEXT Next\n{field} C\n_POSSIBLE C\n");
        match run_text("possible_constraint_plain", text, &cfg, &Options::default()) {
            Ok(Report {
                verdict: Verdict::Passed,
                stats,
                possible: Some(PossibleRegisters::Counts { explorer, .. }),
                ..
            }) => {
                assert_eq!((stats.distinct, stats.generated), (1, 2), "{field}");
                assert_eq!(
                    explorer,
                    Some(BTreeMap::from([("C".to_owned(), 2)])),
                    "{field}"
                );
            }
            other => panic!("{field}: expected a pass with _POSSIBLE counts, got {other:?}"),
        }
    }
}

/// With `-noGenerateSpecTE` TLC loads no trace module, so a constant named `Head` is the
/// constant alone in its root table and an INVARIANT naming it reads its value; a `LOCAL
/// INSTANCE Sequences` puts the method back over it there, while the spec's reads still take
/// the cfg value (TLC 2026.11.28: 1 distinct, 2 generated, or exit 151 for the INVARIANT)
#[test]
fn a_constant_named_like_a_java_method_without_trace_modules() {
    let no_te = Options {
        generate_spec_te: false,
        ..Options::default()
    };
    let a = [("A", "---- MODULE A ----\nLOCAL INSTANCE Sequences\n====\n")];
    let value = "---- MODULE M ----\nCONSTANT Head\nVARIABLE x\nInit == x = Head\nNext == x' = x\nInv == x = 1\n====\n";
    let table = "---- MODULE M ----\nCONSTANT Head(_)\nVARIABLE x\nInit == x = Head(1)\nNext == x' = x\nInv == x = 2\n====\n";
    let inv =
        "---- MODULE M ----\nCONSTANT Head\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
    let extending = |text: &str| text.replace("CONSTANT", "EXTENDS A\nCONSTANT");
    let cfg = |entry: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {entry}\n");
    let inv_cfg = "INIT Init\nNEXT Next\nINVARIANT Head\nCONSTANT Head = TRUE\n";
    assert_eq!(
        counts(run_text("head_value", value, &cfg("Head = 1"), &no_te)),
        (1, 2)
    );
    assert_eq!(counts(run_text("head_inv", inv, inv_cfg, &no_te)), (1, 2));
    for (name, text, entry) in [
        ("nte_value", value, "Head = 1"),
        ("nte_table", table, "Head(1) = 2"),
    ] {
        let r = run_texts(name, &extending(text), &a, &cfg(entry), &no_te);
        assert_eq!(counts(r), (1, 2), "{entry}");
    }
    assert_eq!(
        config_error(run_texts("nte_inv", &extending(inv), &a, inv_cfg, &no_te)),
        "The invariant of Head is equal to <Java Method: public static tlc2.value.impl.Value tlc2.module.Sequences.Head(tlc2.value.impl.Value)>"
    );
}

/// A constant INVARIANT operator that fails at startup stops TLC before it reads a later
/// CONSTRAINT (TLC 2026.11.28 prints `"inv_probe"  FALSE` and exits 151 with
/// `The invariant of BadInv is equal to FALSE`), so a missing CONSTRAINT after it must not
/// report the later config error first; without the missing CONSTRAINT, the startup check
/// reports the invariant error and keeps its startup print
#[test]
fn a_constant_invariant_op_defers_later_constraint_errors() {
    let text = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nBadInv == Print(\"inv_probe\", FALSE)\n====\n";
    let with_missing = "INIT Init\nNEXT Next\nINVARIANT BadInv\nCONSTRAINT MissingC\n";
    for cfg in [with_missing, "INIT Init\nNEXT Next\nINVARIANT BadInv\n"] {
        match run_text(
            "const_inv_defers_constraint",
            text,
            cfg,
            &Options::default(),
        ) {
            Err(Stop::Startup {
                stop: reason,
                prints: startup,
                ..
            }) => {
                let Stop::ConstantCheck { message: why } = *reason else {
                    panic!("{reason:?}")
                };
                assert_eq!(why, "The invariant of BadInv is equal to FALSE");
                assert_eq!(
                    startup,
                    vec![vec!["\"inv_probe\"".to_owned(), "FALSE".to_owned()]]
                );
            }
            other => panic!("expected the startup error for BadInv, got {other:?}"),
        }
    }
}

#[test]
fn a_live_startup_reaches_the_svg_write_but_not_unused_let_operators() {
    use warpspec_interp::{RunConfig, check_with};

    let dir = std::env::temp_dir().join(format!("startup_svg_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("M.tla");
    let cfg = dir.join("M.cfg");
    let prefix = dir.join("f_");
    let model = format!(
        r#"---- MODULE M ----
EXTENDS SVG
VARIABLE x
Frame == SVGSerialize(Svg(<<>>, [width |-> "10"]), "{}", 1)
Init == x = 1
Next == UNCHANGED x
Inv == x = 1
====
"#,
        prefix.display()
    );
    std::fs::write(&spec, model).unwrap();
    std::fs::write(&cfg, "INIT Init NEXT Next INVARIANT Inv").unwrap();
    let config = RunConfig {
        grant: effects::startup(),
        limits: Limits::default(),
        options: Options::default(),
    };
    assert_eq!(counts(check_with(&spec, &cfg, config)), (1, 2));
    assert_eq!(
        std::fs::read_to_string(dir.join("f_001.svg")).unwrap(),
        "<svg width='10'></svg>"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

const STARTUP_MODEL: &str = r#"---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = x
Boot == PrintT("boot")
Bad == FALSE
Good == TRUE
Act == x' = x
LOCAL H == x = 0
F(i) == i
S == FALSE /\ Init /\ [][Next]_x
====
"#;

fn startup_stops(name: &str, text: &str, cfg: &str, opts: &Options) -> [Result<(), Stop>; 3] {
    use warpspec_interp::{RunConfig, SimOptions, simulate, startup};
    let dir = std::env::temp_dir().join(format!("startup_stops_{name}_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("M.tla");
    let conf = dir.join("M.cfg");
    std::fs::write(&spec, text).unwrap();
    std::fs::write(&conf, cfg).unwrap();
    let config = || RunConfig::recorded(opts.clone(), Limits::default());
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
    let results = [
        check(&spec, &conf, opts, Limits::default()).map(|_| ()),
        startup(&spec, &conf, config(), |_| Ok(())),
        simulate(&spec, &conf, &sim, config()).map(|_| ()),
    ];
    std::fs::remove_dir_all(dir).unwrap();
    results
}

#[test]
fn ordered_startup_keeps_the_first_error_and_one_print_in_every_mode() {
    let invariant = "The invariant of Bad is equal to FALSE";
    let missing = |field: &str| {
        format!(
            "The {field} Missing specified in the configuration file\nis not defined in the specification."
        )
    };
    let violation =
        "The invariant Act is not a state predicate (one with no primes or temporal operators).";
    for (cfg, expected) in [
        (
            "INVARIANT Bad _POSSIBLE H",
            Stop::ConstantCheck {
                message: invariant.into(),
            },
        ),
        (
            "INVARIANT Bad VIEW Missing",
            Stop::ConstantCheck {
                message: invariant.into(),
            },
        ),
        (
            "PROPERTY Bad VIEW Missing",
            Stop::ConstantCheck {
                message: "The property of Bad is equal to FALSE".into(),
            },
        ),
        (
            "PROPERTY Act Missing",
            config(
                ConfigFault::General,
                "The formula Act is an action-level formula (i.e., it contains no temporal operators). Only temporal-level (or state-level) formulas are allowed under PROPERTY or PROPERTIES.",
            ),
        ),
        (
            "SPECIFICATION S PROPERTY F",
            config(
                ConfigFault::TriviallyFalse,
                "The spec is trivially false because FALSE is false.",
            ),
        ),
        (
            "CONSTRAINT Missing",
            config(ConfigFault::Undefined, &missing("constraint")),
        ),
        (
            "_RL_REWARD Missing _POSSIBLE H",
            config(ConfigFault::Undefined, &missing("rlreward")),
        ),
        (
            "_POSSIBLE H Missing",
            config(ConfigFault::Undefined, &missing("possible")),
        ),
        (
            "_POSSIBLE Good",
            config(
                ConfigFault::IsConstant,
                "The possible Good cannot be a constant.",
            ),
        ),
        (
            "VIEW Good",
            config(
                ConfigFault::IsConstant,
                "The view function Good cannot be a constant.",
            ),
        ),
        (
            "INVARIANT Act",
            Stop::InvariantLevel {
                name: "Act".into(),
                message: violation.into(),
            },
        ),
        (
            "INVARIANT Bad _PERIODIC Missing",
            Stop::ConstantCheck {
                message: invariant.into(),
            },
        ),
        (
            "_PERIODIC Missing",
            config(ConfigFault::Undefined, &missing("periodic")),
        ),
        (
            "_POSSIBLE H",
            Stop::Spec(SpecError::Generated(
                warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED.into(),
            )),
        ),
    ] {
        let cfg = if cfg.starts_with("SPECIFICATION") {
            cfg.to_owned()
        } else {
            format!("INIT Init NEXT Next {cfg}")
        };
        for (mode, actual) in startup_stops("ordered", STARTUP_MODEL, &cfg, &Options::default())
            .into_iter()
            .enumerate()
        {
            assert_eq!(
                actual,
                Err(Stop::Startup {
                    stop: Box::new(expected.clone()),
                    warned: vec![],
                    prints: vec![vec!["\"boot\"".into()]]
                }),
                "{cfg} mode {mode}"
            );
        }
    }
}

#[test]
fn ordered_startup_keeps_output_on_mode_refusals() {
    let opts = Options {
        continue_search: true,
        ..Options::default()
    };
    let cfg = "INIT Init NEXT Next _POSSIBLE Act";
    let [_, result, _] = startup_stops("continue_finalizer", STARTUP_MODEL, cfg, &opts);
    assert_eq!(
        result,
        Err(Stop::Startup {
            stop: Box::new(Stop::UncountedPossible(
                warpspec_interp::Uncounted::Continue
            )),
            prints: vec![vec!["\"boot\"".into()]],
            warned: vec![],
        })
    );
    let results = startup_stops(
        "continue",
        STARTUP_MODEL,
        "INIT Init NEXT Next PROPERTY H",
        &opts,
    );
    for result in &results[..2] {
        assert!(
            matches!(result,Err(Stop::Startup {stop: reason, prints: startup, ..}) if matches!(&**reason,Stop::Unsupported(m) if m.contains("--continue")) && *startup==[["\"boot\""]]),
            "{result:?}"
        );
    }
    let temporal = STARTUP_MODEL.replace("====", "T == []<>(x = 0)\nU == []<>(x = 1)\n====");
    let [_, _, result] = startup_stops(
        "multiple",
        &temporal,
        "INIT Init NEXT Next PROPERTY T U",
        &Options::default(),
    );
    assert!(
        matches!(&result,Err(Stop::Startup {stop: reason, prints: startup, ..}) if matches!(&**reason,Stop::Unsupported(m) if m.contains("multiple temporal")) && *startup==[["\"boot\""]]),
        "{result:?}"
    );
}

#[test]
fn ordered_startup_resolves_the_implicit_graph_without_exporting_it() {
    let trace = "---- MODULE M ----\nEXTENDS TLCExt\nVARIABLE x\nInit == x = AssertEq(1,2)\nNext == x' = x\n====\n";
    let plain = "---- MODULE M ----\nVARIABLE x\nF(i) == i\nInit == x = 0\nNext == x' = x\n====\n";
    let cfg = "INIT Init NEXT Next CONSTANT Len <-[Sequences] F";
    let opts = Options::default();
    assert_eq!(
        counts(run_text(
            "trace_body",
            trace,
            "INIT Init NEXT Next CONSTANT AssertEq = [_TLCTrace] TRUE",
            &opts
        )),
        (1, 2)
    );
    assert_eq!(counts(run_text("trace_module", plain, cfg, &opts)), (1, 2));
    let off = Options {
        generate_spec_te: false,
        ..opts
    };
    assert_eq!(
        config_error(run_text("no_trace", plain, cfg, &off)),
        "In the configuration file, the module name Sequences is not a module in the specification."
    );
}

#[test]
fn ordered_startup_tracks_the_selected_level_and_exported_scope() {
    let opts = Options::default();
    let model = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = x\nA == x' = x\nP == x = 0 /\\ A\n====\n";
    let report = run_text(
        "action_possible",
        model,
        "INIT Init NEXT Next CONSTANT A = [M] TRUE _POSSIBLE P CHECK_DEADLOCK FALSE",
        &opts,
    )
    .unwrap();
    assert_eq!((report.stats.distinct, report.stats.generated), (1, 1));
    let warpspec_interp::Postconditions::Ran { outcomes } =
        report.finalized.unwrap().postconditions
    else {
        panic!("expected a witness check")
    };
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::False);
    let m =
        "---- MODULE M ----\nVARIABLE x\nLOCAL INSTANCE Z\nInit == x = 0\nNext == x' = x\n====\n";
    let z = [("Z", "---- MODULE Z ----\nVARIABLE x\nH == x = 0\n====\n")];
    assert_eq!(
        counts(run_texts(
            "private",
            m,
            &z,
            "INIT Init NEXT Next INVARIANT H",
            &opts
        )),
        (1, 2)
    );
    assert!(
        matches!(run_texts("exported",m,&z,"INIT Init NEXT Next INVARIANT H _POSSIBLE H",&opts),Err(Stop::Spec(SpecError::Generated(m))) if m==warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED)
    );
    let replay = "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE x\nZero(i) == 0\nInit == x = Len(<<1>>)\nNext == x' = x\nP == x = 0\n====\n";
    let entry = "INIT Init NEXT Next CONSTANT Len <-[Sequences] Zero INVARIANT P";
    assert_eq!(counts(run_text("no_replay", replay, entry, &opts)), (1, 2));
    assert_eq!(
        run_text("replay", replay, &format!("{entry} _POSSIBLE P"), &opts).unwrap_err(),
        Stop::Unsupported(
            warpspec_sema::PlanRefusal::PossibleRebind {
                module: "Sequences".into(),
                name: "Len".into()
            }
            .to_string()
        )
    );
}

#[test]
fn ordered_startup_distinguishes_declaration_and_root_writes() {
    let opts = Options::default();
    let len = "---- MODULE M ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = x\nR(a) == 5\nInv == Len(<<x>>) = 5\n====\n";
    let r = run_text(
        "discarded_operand",
        len,
        "INIT Init NEXT Next CONSTANT Len = 7 CONSTANT Len <-[Sequences] R INVARIANT Inv",
        &opts,
    )
    .unwrap();
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(trace_xs(&r), [json!(0)]);
    let m = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nBad == FALSE\nInv == x = 1\n====\n";
    let r = run_text(
        "post_written",
        m,
        "INIT Init NEXT Next CONSTANT Bad = [M] TRUE POSTCONDITION Bad",
        &opts,
    )
    .unwrap();
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    let warpspec_interp::Postconditions::Ran { outcomes } = r.finalized.unwrap().postconditions
    else {
        panic!("expected the written postcondition")
    };
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::False);
    let r = run_text(
        "alias_written",
        m,
        "INIT Init NEXT Next CONSTANT Bad = [M] TRUE ALIAS Bad INVARIANT Inv",
        &opts,
    )
    .unwrap();
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(
        r.finalized.unwrap().alias.unwrap().rows[0].shown.text,
        "x = 0"
    );
    let m = m.replace("Bad == FALSE", "CONSTANT C\nD == FALSE");
    let r = run_text(
        "declaration_only",
        &m,
        "INIT Init NEXT Next CONSTANT C <- D INVARIANT D",
        &opts,
    )
    .unwrap();
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "D".into()
        }
    );
    assert_eq!(trace_xs(&r), [json!(0)]);
    let rec = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit[i \\in CHOOSE j \\in {}: TRUE] == IF i = 0 THEN 0 ELSE Init[0]\nNext == x' = x\nASSUME PrintT(\"assume\")\n====\n";
    let r = run_text("domain", rec, "INIT Init NEXT Next", &opts).unwrap();
    assert!(matches!(r.verdict, Verdict::InitError { .. }), "{r:?}");
    assert_eq!((r.stats.distinct, r.stats.generated), (0, 0));
    assert_eq!(r.prints.values(), [["\"assume\""]]);
}

/// TLC keeps the root write of `D` beside the later substitution's write to `B`'s table, and
/// rejects the constant invariant (exit 151). In one module the substitution runs first and
/// `D` never reaches the root table, so an empty Init passes (exit 0)
#[test]
fn a_later_declaration_write_keeps_the_root_entry() {
    let cfg = "CONSTANT C <- D INIT Init NEXT Next INVARIANT D";
    let opts = Options::default();
    let body = "VARIABLE x\nInit == x \\in {}\nNext == UNCHANGED x\n====\n";
    let stop = run_texts(
        "root_then_declaration",
        &format!("---- MODULE M ----\nEXTENDS A, B\n{body}"),
        &[
            ("A", "---- MODULE A ----\nD == FALSE\n====\n"),
            ("B", "---- MODULE B ----\nCONSTANT C\n====\n"),
        ],
        cfg,
        &opts,
    )
    .expect_err("a constant invariant");
    let stop = match stop {
        Stop::Startup { stop, .. } => *stop,
        stop => stop,
    };
    assert_eq!(
        stop,
        Stop::ConstantCheck {
            message: "The invariant of D is equal to FALSE".into()
        }
    );
    let r = run_text(
        "declaration_before_root",
        &format!("---- MODULE M ----\nCONSTANT C\nD == FALSE\n{body}"),
        cfg,
        &opts,
    );
    assert_eq!(counts(r), (0, 0));
}

#[test]
fn ordered_startup_validates_symmetry_before_assumptions() {
    let m = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSym == {1}\nASSUME PrintT(\"assume\")\n====\n";
    let cfg = "INIT Init NEXT Next SYMMETRY Sym";
    let opts = Options::default();
    assert_eq!(
        run_text("singleton", m, cfg, &opts).unwrap_err(),
        Stop::Unsupported("a SYMMETRY whose members are not functions".into())
    );
    let r = run_text("twice", &m.replace("{1}", "Print(\"sym\", {})"), cfg, &opts).unwrap();
    assert_eq!(
        r.prints.values(),
        [
            vec!["\"sym\"", "{}"],
            vec!["\"sym\"", "{}"],
            vec!["\"assume\""]
        ]
    );
    assert_eq!(counts(Ok(r)), (1, 2));
}

#[test]
fn ordered_startup_requires_only_the_effective_behavior() {
    let opts = Options::default();
    for field in ["INVARIANT", "PROPERTY", "CONSTRAINT", "ACTION_CONSTRAINT"] {
        let m = "---- MODULE M ----\nEXTENDS TLC\nGood == TRUE\nASSUME PrintT(\"assume\")\n====\n";
        let r = run_text("absent", m, &format!("{field} Good"), &opts).unwrap();
        assert_eq!(r.prints.values(), [["\"assume\""]]);
        assert_eq!(counts(Ok(r)), (0, 0));
    }
    let folded = STARTUP_MODEL.replace("====", "Inv == Act\n====");
    let r = run_text(
        "folded_action",
        &folded,
        "INIT Init NEXT Next CONSTANT Act = TRUE INVARIANT Inv",
        &opts,
    )
    .unwrap();
    assert_eq!(r.prints.values(), [["\"boot\""]]);
    assert_eq!(counts(Ok(r)), (1, 2));
    let r = run_text("missing_next", STARTUP_MODEL, "INIT Init", &opts).unwrap();
    assert_eq!(r.verdict, Verdict::NoNextAction);
    assert_eq!(r.prints.values(), [["\"boot\""]]);
    let m = "---- MODULE M ----\nEXTENDS Z\nCONSTANT C\nVARIABLE x\nInit == x = 0\nNext == x' = x\nF(i) == i\nG == IF TRUE THEN TRUE ELSE x = 0\n====\n";
    let z = [(
        "Z",
        "---- MODULE Z ----\nEXTENDS TLC\nS == PrintT(\"dep\")\n====\n",
    )];
    assert_eq!(
        run_texts("arity", m, &z, "INIT Init NEXT Next CONSTANT C <- F", &opts).unwrap_err(),
        Stop::Startup {
            warned: vec![],
            stop: Box::new(config(
                ConfigFault::ReplacementArity,
                "The configuration file substitutes for C with F of different number of arguments."
            )),
            prints: vec![vec!["\"dep\"".into()]]
        }
    );
    let r = run_texts(
        "dynamic",
        m,
        &z,
        "INIT Init NEXT Next CONSTANT C <- G",
        &opts,
    )
    .unwrap();
    assert_eq!(r.prints.values(), [["\"dep\""]]);
    assert_eq!(counts(Ok(r)), (1, 2));
}

#[test]
fn ordered_startup_keeps_distinct_declarations_and_body_bindings() {
    let opts = Options::default();
    // a bare local instance imports Out, not the private Foo that Out still reads
    let deps = [
        (
            "Z",
            "---- MODULE Z ----\nLOCAL Foo == 1\nOut == Foo\n====\n",
        ),
        (
            "A",
            "---- MODULE A ----\nLOCAL INSTANCE Z\nOther == Out\n====\n",
        ),
    ];
    let root = "---- MODULE M ----\nEXTENDS Z, A\nCONSTANT Foo\nVARIABLE x\nInit == x = <<Out, Other, Foo>>\nNext == x' = x\nInv == x = <<1,1,2>>\n====\n";
    let cfg = "INIT Init NEXT Next INVARIANT Inv CONSTANT Foo = 2";
    assert_eq!(
        counts(run_texts("private_copy", root, &deps, cfg, &opts)),
        (1, 2)
    );
    for (name, head, z, init, inv, entry) in [
        (
            "private_local",
            "EXTENDS Z\nCONSTANT Foo",
            "LOCAL Foo == 1\nOut == Foo",
            "<<Out,Foo>>",
            "<<1,2>>",
            "Foo = 2",
        ),
        (
            "qualified_replace",
            "I == INSTANCE Z\nTwo == 2",
            "Foo == 1",
            "I!Foo",
            "2",
            "I!Foo <- Two",
        ),
        (
            "qualified_value",
            "I == INSTANCE Z",
            "Foo == 1",
            "I!Foo",
            "2",
            "I!Foo = 2",
        ),
        (
            "scoped_table",
            "G(i) == i",
            "Foo == 1",
            "G(1)",
            "2",
            "G(1) = [M] 2",
        ),
        (
            "separate",
            "F(i) == i\nG(i) == i",
            "Foo == 1",
            "<<F(1),G(1)>>",
            "<<1,2>>",
            "F <- G G = [M] 2",
        ),
    ] {
        let m = format!(
            "---- MODULE M ----\n{head}\nVARIABLE x\nInit == x = {init}\nNext == x' = x\nInv == x = {inv}\n====\n"
        );
        let z = format!("---- MODULE Z ----\n{z}\n====\n");
        let cfg = format!("INIT Init NEXT Next INVARIANT Inv CONSTANT {entry}");
        let r = run_texts(name, &m, &[("Z", &z)], &cfg, &opts);
        assert_eq!(counts(r), (1, 2), "{name}");
    }
    let m = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == x = 0\nQ == x = 1\nR == x = 0\nInv == Q\n====\n";
    assert_eq!(
        counts(run_text(
            "constraint_identity",
            m,
            "INIT Init NEXT Next CONSTANT P <-[M] R Q <-[M] R CONSTRAINT P INVARIANT Inv",
            &opts
        )),
        (1, 2)
    );
}

#[test]
fn cfg_entries_evaluate_bodies_but_nested_references_read_startup_values() {
    let model = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
CONSTANT C
VARIABLE x
D == TLCGetOrDefault(1, TRUE)
ASSUME TLCSet(1, FALSE)
Init == x = 1
Next == x' = 3 - x
Inv == x > 0 /\ D
Safe == x < 4
===="#;
    let run = |text: &str, field: &str| {
        run_text(
            "cfg_body",
            text,
            &format!("INIT Init NEXT Next CONSTANT C <- D {field}"),
            &Options::default(),
        )
    };
    let initial = run(model, "INVARIANT D").unwrap();
    assert_eq!(trace_xs(&initial), [json!(1)]);
    assert_eq!(violated(Ok(initial)), "D");
    assert_eq!(counts(run(model, "INVARIANT Inv")), (2, 3));
    let post = model
        .replace("1, TRUE", "1, FALSE")
        .replace("TLCSet(1, FALSE)", "TLCSet(1, TRUE)");
    let r = run(&post, "POSTCONDITION D").unwrap();
    let warpspec_interp::Postconditions::Ran { outcomes } =
        &r.finalized.as_ref().unwrap().postconditions
    else {
        panic!("missing postcondition")
    };
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::True);
    assert_eq!(counts(Ok(r)), (2, 3));

    let step = model
        .replace("3 - x", r"(x % 9) + 1 /\ TLCSet(1, x)")
        .replace("1, FALSE", "1, 1")
        .replace("1, TRUE", "1, 0");
    let constraint = step.replace(
        "D == TLCGetOrDefault(1, 0)",
        "D == TLCGetOrDefault(1, 0) < 4",
    );
    for field in ["CONSTRAINT D", "ACTION_CONSTRAINT D"] {
        assert_eq!(counts(run(&constraint, field)), (4, 5));
    }
    let alias = step.replace(
        "D == TLCGetOrDefault(1, 0)",
        "D == [y |-> TLCGetOrDefault(1, 0)]",
    );
    let r = run(&alias, "INVARIANT Safe ALIAS D").unwrap();
    assert_eq!((r.stats.generated, r.stats.distinct), (4, 4));
    let rows = &r.finalized.as_ref().unwrap().alias.as_ref().unwrap().rows;
    assert_eq!(
        rows.iter()
            .map(|r| r.shown.text.as_str())
            .collect::<Vec<_>>(),
        ["y = 1", "y = 1", "y = 2", "y = 3"]
    );
    assert_eq!(violated(Ok(r)), "Safe");
}

#[test]
fn singleton_symmetry_requires_a_function_but_no_model_value_permutation() {
    let run = |sy: &str, prop: &str| {
        run_text(
            "one_function",
            &format!(
                r#"---- MODULE M ----
EXTENDS TLC
CONSTANTS a, b, Proc
VARIABLE x
Single == Permutations({{a}})
Sy == {sy}
Init == x \in {{1,2}}
Next == UNCHANGED x
Prop == []<>(x \in {{1,2}})
===="#
            ),
            &format!("INIT Init NEXT Next SYMMETRY Sy CONSTANTS a = a b = b Proc = {{1}} {prop}"),
            &Options::default(),
        )
    };
    for sy in [
        "Permutations(Proc)",
        r#"Permutations({"p"})"#,
        r"{[i \in {a} |-> 1]}",
        r"{[i \in {a} |-> b]}",
        // TLC sets aside an empty set whose expression has operands
        r"{f \in Permutations(Proc) : FALSE}",
    ] {
        for prop in ["", "PROPERTY Prop"] {
            assert_eq!(counts(run(sy, prop)), (2, 4), "{sy} {prop}");
        }
    }
    // TLC exits 255 on each, though most have fewer than two members
    for sy in [
        "{3}",
        "Permutations({1,2})",
        "{}",
        "Single",
        "{[a |-> 1]}",
        "{[a |-> b]}",
        "{[a |-> 1], [a |-> 2]}",
        "{<<1>>}",
        r"{[i \in SUBSET {a} |-> 1]}",
        "[{a} -> {a}]",
        r"{f \in [{a} -> {a}] : TRUE}",
    ] {
        let stop = run(sy, "").expect_err(sy);
        let stop = match stop {
            Stop::Startup { stop, .. } => *stop,
            stop => stop,
        };
        assert!(matches!(stop, Stop::Unsupported(_)), "{sy}: {stop:?}");
    }
}

/// TLC reads the operands of the SYMMETRY as written, though a cfg value for `P` replaces the
/// whole of `P(1)`: with one it sets the empty set aside, and with none it exits 255
#[test]
fn a_cfg_value_does_not_erase_the_operands_of_a_symmetry() {
    let run = |def: &str, sy: &str, constant: &str| {
        run_text(
            "symmetry_operands",
            &format!(
                "---- MODULE M ----\nVARIABLE x\n{def} == {{}}\nSy == {sy}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            ),
            &format!("INIT Init NEXT Next SYMMETRY Sy {constant}"),
            &Options::default(),
        )
    };
    let value = "CONSTANT P = {}";
    for constant in [value, ""] {
        assert_eq!(counts(run("P(v)", "P(1)", constant)), (1, 2), "{constant}");
    }
    for (def, sy, constant) in [("P(v)", "{}", ""), ("P", "P", value), ("P", "P", "")] {
        assert_eq!(
            unsupported(run(def, sy, constant)),
            "a SYMMETRY of fewer than two functions written without operands, such as {}",
            "{sy} {constant}"
        );
    }
    // no operator application at all, on which TLC exits 255 too
    for sy in ["lab :: P", "LET z == 1 IN P"] {
        assert_eq!(
            unsupported(run("P", sy, value)),
            "a SYMMETRY whose definition is not an operator application, such as a LET",
            "{sy}"
        );
    }
}

#[test]
fn parallel_workers_search_under_the_symmetry_startup_resolved() {
    let run = |sy: &str, extra: &str, workers: u32| {
        counts(run_text(
            "parallel_symmetry",
            &format!(
                r#"---- MODULE M ----
EXTENDS TLC, Naturals
CONSTANTS a, b, Proc
VARIABLES x, p
Pair == Permutations({{a, b}})
Sy == {sy}
Init == x \in 1..40 /\ p \in {{a, b}}
Next == UNCHANGED <<x, p>>
===="#
            ),
            &format!("INIT Init NEXT Next SYMMETRY Sy CONSTANTS a = a b = b Proc = {{1}} {extra}"),
            &Options {
                workers,
                ..Options::default()
            },
        ))
    };
    // TLC's counts, on levels wide enough to start the workers
    for (sy, extra, expected) in [
        ("Permutations({a})", "", (80, 160)),
        (r"{[i \in {a} |-> 1]}", "", (80, 160)),
        (r"{f \in Permutations(Proc) : FALSE}", "", (80, 160)),
        ("Permutations({a, b})", "", (40, 120)),
        // the cfg's replacement is the SYMMETRY, not the definition it replaces
        ("Permutations({a})", "Sy <- Pair", (40, 120)),
    ] {
        for workers in [1, 2] {
            assert_eq!(
                run(sy, extra, workers),
                expected,
                "{sy} {extra} workers={workers}"
            );
        }
    }
}

#[test]
fn instance_override_leaves_other_declarations_with_the_same_name_alone() {
    for (extends, sibling, other, expected) in [
        ("", "Foo == 5", "Foo", 5),
        ("", "J == INSTANCE M", "J!Foo", 1),
        ("", "J == INSTANCE N", "J!Foo", 1),
        ("EXTENDS M", "", "Foo", 1),
    ] {
        let text = format!(
            r#"---- MODULE S ----
{extends}
VARIABLE x
I == INSTANCE M
{sibling}
Init == x \in {{I!Foo, {other}}}
Next == UNCHANGED x
Bound == x \in {{2, {expected}}} /\ I!Foo = 2 /\ {other} = {expected}
===="#
        );
        let r = run_inline(
            "qualified-override",
            "S",
            &text,
            "INIT Init NEXT Next CONSTANT I!Foo = 2 INVARIANT Bound",
            &[
                ("M", "---- MODULE M ----\nFoo == 1\n===="),
                ("N", "---- MODULE N ----\nFoo == 1\n===="),
            ],
        );
        assert_eq!(counts(r), (2, 4));
    }
}

fn seeded(seed: u64) -> Options {
    Options {
        seed: Some(seed),
        ..Options::default()
    }
}

/// `C <- D` computes `D` once more for `M`'s constant, whose value the spec's own uses of `D`
/// then read, while the cfg reads the first draw, which `Z` put in the root table. TLC draws
/// FALSE then TRUE under seed 4096 (exit 151) and TRUE then FALSE under seed 1 (exit 0), and
/// a value for `C` leaves the first draw alone. A definition replaced by `D` computes it again
/// without touching the root entry either: under seed 3 `D` draws TRUE, then FALSE (exit 0)
#[test]
fn a_second_draw_never_reaches_the_root_table() {
    let check = |name: &str, seed: u64, text: &str, cfg: &str| {
        let z = "---- MODULE Z ----\nEXTENDS TLC\nD == RandomElement({FALSE, TRUE})\n====\n";
        match run_texts(name, text, &[("Z", z)], cfg, &seeded(seed)) {
            Err(Stop::Startup { stop, .. }) => Err(*stop),
            r => r.map(|r| (r.verdict, r.stats.distinct, r.stats.generated)),
        }
    };
    let is_false = Err(Stop::ConstantCheck {
        message: "The invariant of D is equal to FALSE".into(),
    });
    let extends = "---- MODULE M ----\nEXTENDS Z\nCONSTANT C\n====\n";
    for cfg in ["CONSTANT C <- D INVARIANT D", "CONSTANT C = 1 INVARIANT D"] {
        assert_eq!(check("root_draw", 4096, extends, cfg), is_false, "{cfg}");
        let passed = Ok((Verdict::Passed, 0, 0));
        assert_eq!(check("root_draw", 1, extends, cfg), passed, "{cfg}");
    }
    let replaced = "---- MODULE M ----\nEXTENDS TLC, Naturals\n\
         D == CHOOSE b \\in {RandomElement(1..100) > 50} : PrintT(b)\nF == TRUE\n====\n";
    let r = run_text(
        "root_draw_twice",
        replaced,
        "CONSTANT F <- D INVARIANT D",
        &seeded(3),
    )
    .expect("a pass");
    assert_eq!(r.prints.values(), [["TRUE"], ["FALSE"]]);
    assert_eq!(r.verdict, Verdict::Passed);
}

/// TLC draws anew at each use of `C`, so `C` and `D` differ in one state (seed 1: 208 beside
/// 411). The search draws nothing, so it gives no answer rather than one value for both
#[test]
fn a_constant_replaced_by_a_draw_is_refused_where_the_search_reads_it() {
    let why = unsupported(run_text(
        "constant_draw",
        "---- MODULE M ----\nEXTENDS TLC, Naturals\nCONSTANT C\nVARIABLE x\n\
         D == RandomElement(1..1000)\nInit == x = <<C, D>>\nNext == UNCHANGED x\n====\n",
        "CONSTANT C <- D INIT Init NEXT Next",
        &seeded(1),
    ));
    assert_eq!(
        why,
        "RandomElement, which TLC computes from the clock or randomness"
    );
}

/// Checks `M`, extending `Z` and `Naturals`, whose state is `init` and whose invariant is
/// `inv`, beside `Z` and the other modules, each given by its body
fn run_beside(
    name: &str,
    z: &str,
    others: &[(&str, &str)],
    defs: &str,
    (init, inv): (&str, &str),
    cfg: &str,
) -> Result<Report, Stop> {
    let others: Vec<(&str, String)> = others
        .iter()
        .chain([&("Z", z)])
        .map(|(m, body)| (*m, format!("---- MODULE {m} ----\n{body}\n====\n")))
        .collect();
    let others: Vec<(&str, &str)> = others.iter().map(|(m, t)| (*m, t.as_str())).collect();
    run_texts(
        name,
        &format!(
            "---- MODULE M ----\nEXTENDS Z, Naturals, TLC\nVARIABLE x\n{defs}\nInit == x = {init}\n\
             Next == UNCHANGED x\nInv == {inv}\n====\n"
        ),
        &others,
        &format!("INIT Init NEXT Next INVARIANT Inv {cfg}"),
        &Options::default(),
    )
}

/// A module nested in `Z` reads `Z`'s LOCAL `F` wherever it is instantiated, and the root its
/// own `F`. TLC: exit 0, 2 states generated, 1 distinct, depth 1 for each
#[test]
fn a_nested_module_reads_the_local_definition_around_it() {
    let inner = "LOCAL F == 1\n---- MODULE Inner ----\nG == F\n====";
    let q = [("Q", "CONSTANT F\nV == F")];
    let instance = "F == 2\nI == INSTANCE Inner";
    let scoped = "CONSTANT F <- [Z] R";
    for (name, z, others, defs, state, cfg) in [
        ("unused", inner, &[][..], "F == 2", ("0", "x = 0"), ""),
        (
            "no_inner",
            "LOCAL F == 1",
            &[],
            "F == 2",
            ("0", "x = 0"),
            "",
        ),
        (
            "from_root",
            inner,
            &[],
            instance,
            ("<<I!G, F>>", "x = <<1, 2>>"),
            "",
        ),
        (
            "from_outer",
            &format!("{inner}\nI == INSTANCE Inner\nH == I!G"),
            &[],
            "F == 2",
            ("<<H, F>>", "x = <<1, 2>>"),
            "",
        ),
        (
            "loaded_twice",
            &format!("{inner}\nB == INSTANCE Inner\nH == B!G"),
            &[],
            "F == 2\nA == INSTANCE Z\nI == INSTANCE Inner",
            ("<<A!H, I!G, H, A!B!G>>", "x = <<1, 1, 1, 1>>"),
            "",
        ),
        // `Mid`'s own LOCAL K moves apart from the root's too
        (
            "two_deep",
            "LOCAL F == 1\n---- MODULE Mid ----\nLOCAL K == 7\n---- MODULE Inner ----\n\
             G == <<F, K>>\n====\nI == INSTANCE Inner\n====",
            &[],
            "F == 2\nK == 3\nN == INSTANCE Mid",
            ("<<N!I!G, F, K>>", "x = <<<<1, 7>>, 2, 3>>"),
            "",
        ),
        (
            "let_and_parameterized",
            "LOCAL F == 1\n---- MODULE Inner ----\nCONSTANT p\nG == <<F, p>>\n====",
            &[],
            "F == 2\nP(p) == INSTANCE Inner",
            (
                "<<LET J == INSTANCE Inner WITH p <- F IN J!G, P(9)!G>>",
                "x = <<<<1, 2>>, <<1, 9>>>>",
            ),
            "",
        ),
        // a module written before the definition has an `F` of its own
        (
            "own",
            "---- MODULE Inner ----\nF == 5\nG == F\n====\nLOCAL F == 1\nH == F",
            &[],
            instance,
            ("<<I!G, I!F, H, F>>", "x = <<5, 5, 1, 2>>"),
            "",
        ),
        (
            "local_instance",
            "LOCAL INSTANCE Q\n---- MODULE Inner ----\nG == F\n====",
            &[("Q", "F == 1")],
            instance,
            ("<<I!G, F>>", "x = <<1, 2>>"),
            "",
        ),
        // `F` reaches Q's constant with no WITH to name it
        (
            "implicit",
            "LOCAL F == 1\nH == LET I == INSTANCE Q IN I!V",
            &q,
            "F == 2",
            ("<<H, F>>", "x = <<1, 2>>"),
            "",
        ),
        (
            "implicit_inner",
            "LOCAL F == 1\n---- MODULE Inner ----\nH == LET I == INSTANCE Q IN I!V\n====",
            &q,
            instance,
            ("<<I!H, F>>", "x = <<1, 2>>"),
            "",
        ),
        (
            "root_value",
            inner,
            &[],
            instance,
            ("<<I!G, F>>", "x = <<1, 5>>"),
            "CONSTANT F = 5",
        ),
        (
            "scoped",
            inner,
            &[],
            "F == 2\nR == 8\nI == INSTANCE Inner",
            ("<<I!G, F>>", "x = <<8, 2>>"),
            scoped,
        ),
    ] {
        let r = run_beside(&format!("nested_{name}"), z, others, defs, state, cfg)
            .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (1, 2, 1),
            "{name}"
        );
    }
}

/// `Z`'s `F` cannot move apart from the root's where its new name is taken. TLC passes each
/// spec (exit 0, 2 states generated, 1 distinct). `Z` and a module nested in it read `Z`'s `F`.
/// A root that reads its own (`root_use`, `both_use`) and a startup that would show the one left
/// out are refused although TLC answers them
#[test]
fn a_clash_no_rename_settles_is_refused_only_where_it_shows() {
    let run = |name: &str, z: &str, defs: &str, state: &str| {
        run_beside(&format!("clash_{name}"), z, &[], defs, (state, "x = x"), "")
    };
    let taken = "LOCAL F == 1\nLOCAL F__local_Z == 3";
    let inner = "LOCAL F == 1\n---- MODULE Inner ----\nG(F__local_Z) == <<F, F__local_Z>>\n====";
    let helper = "LOCAL P(v) == 1\nLOCAL P__local_Z == 3";
    for (name, z, defs) in [
        ("unused", taken, "F == 2"),
        ("unused_inner", inner, "F == 2"),
        ("unused_helper", helper, "P(v) == PrintT(v)"),
        (
            "standard",
            "LOCAL Range == 1\nLOCAL Range__local_Z == 1",
            "Range == 2",
        ),
    ] {
        assert_eq!(counts(run(name, z, defs, "0")), (1, 2), "{name}");
    }
    let distinct = "distinct declarations of F in the loaded modules";
    let used = "LOCAL F == 1\nLOCAL F__local_Z == 3\nH == F";
    let nested = "F == 2\nI == INSTANCE Inner";
    for (name, z, defs, shows) in [
        ("own_use", used, "F == 2", ("H", "x = 1")),
        ("inner_use", inner, nested, ("I!G(4)", "x = <<1, 4>>")),
    ] {
        let report = run_beside(&format!("clash_{name}"), z, &[], defs, shows, "");
        assert_eq!(counts(report), (1, 2), "{name}");
    }
    for (name, z, state) in [("root_use", taken, "F"), ("both_use", used, "<<H, F>>")] {
        assert_eq!(
            unsupported(run(name, z, "F == 2", state)),
            distinct,
            "{name}"
        );
    }
    let shown = format!("{distinct}, one of which may show what startup computes of it");
    let both = format!("{taken}\n{helper}");
    for (name, z, defs) in [
        ("print", taken, "F == PrintT(\"hi\")"),
        ("draw", taken, "F == RandomElement({1, 2})"),
        ("string", taken, "F == ToString(7)"),
        ("through_kept", taken, "T(v) == PrintT(v)\nF == T(1)"),
        ("through_dropped", &both, "P(v) == PrintT(v)\nF == P(1)"),
        (
            "through_both",
            &both,
            "P(v) == PrintT(v)\nT(v) == P(v)\nF == T(1)",
        ),
    ] {
        assert_eq!(unsupported(run(name, z, defs, "0")), shown, "{name}");
    }
}

/// The root repeats operators of the module it instantiates, which SANY accepts with a
/// warning. TLC passes the identical ones (exit 0, 5 states generated, 4 distinct, depth 4).
/// A cfg replacement of the root's leaves the module's as written, and TLC's counts stay the
/// same. A body that sets the two apart is still refused
#[test]
fn a_repeated_operator_that_reads_only_its_parameters_is_one_operator() {
    let counter = [(
        "Counter",
        "EXTENDS Naturals, Sequences
CONSTANT Most
VARIABLE x
Step(n) == n + 1
Last(s) == s[Len(s)]
Init == x = Last(<<5, 0>>)
Next == x' = IF x < Most THEN Step(x) ELSE x
Inv == x \\in 0..Most",
    )];
    let run = |name: &str, defs: &str, cfg: &str| {
        let others = counter.map(|(m, t)| (m, format!("---- MODULE {m} ----\n{t}\n====\n")));
        run_texts(
            &format!("repeated_{name}"),
            &format!(
                "---- MODULE M ----\nEXTENDS Naturals, Sequences\nCONSTANT Most\nVARIABLE x\n\
                 {defs}\nINSTANCE Counter\n====\n"
            ),
            &others.each_ref().map(|(m, t)| (*m, t.as_str())),
            &format!("CONSTANT Most = 3 INIT Init NEXT Next INVARIANT Inv {cfg}"),
            &Options::default(),
        )
    };
    let both = "Step(n) == n + 1\nLast(s) == s[Len(s)]";
    assert_eq!(counts(run("same", both, "")), (4, 5));
    // a cfg replacement reaches the root's declaration alone
    let replaced = run(
        "replaced",
        "Step(n) == n + 1\nTwo(n) == n + 2",
        "CONSTANT Step <- Two",
    );
    assert_eq!(counts(replaced), (4, 5));
    let apart = run("apart", "Step(n) == n + 2", "");
    assert_eq!(
        unsupported(apart),
        "distinct declarations of Step in the loaded modules"
    );
}

#[test]
fn a_repeated_tuple_of_the_shared_variables_is_one_definition() {
    let counter = r"---- MODULE Counter ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Move == x < 3 /\ x' = x + 1 /\ UNCHANGED y
Next == Move \/ (x = 3 /\ y < 2 /\ y' = y + 1 /\ x' = x)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
====
";
    let run = |name: &str, defs: &str, with: &str| {
        run_texts(
            &format!("repeated_vars_{name}"),
            &format!(
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\n{defs}\n\
                 INSTANCE Counter {with}\nDone == <>(x = 3 /\\ y = 2)\n\
                 Mine == [][x' + y' > x + y]_vars\n====\n"
            ),
            &[("Counter", counter)],
            "SPECIFICATION Spec PROPERTY Done Mine CHECK_DEADLOCK FALSE",
            &Options::default(),
        )
    };
    assert_eq!(counts(run("same", "vars == <<x, y>>", "")), (6, 6));
    let refused = "distinct declarations of vars in the loaded modules";
    let swapped = run("swapped", "vars == <<x, y>>", "WITH x <- y, y <- x");
    assert_eq!(unsupported(swapped), refused);
    assert_eq!(unsupported(run("apart", "vars == <<y, x>>", "")), refused);
}

/// TLC walks `SUBSET S` member by member however large `S` is, and drops the error of a
/// startup definition that passes -maxSetSize
#[test]
fn a_subset_of_more_than_63_members_is_walked_as_tlc_walks_it() {
    let run = |name: &str, inv: &str| {
        run_texts(
            &format!("wide_subset_{name}"),
            &format!(
                "---- MODULE M ----\nEXTENDS FiniteSets, Naturals, Bags\nVARIABLE v\n\
                 B == (1..8) \\X (1..20)\nBig == SubBag(SetToBag(B))\nInit == v = 0\n\
                 Next == v' = (v + 1) % 3\nInv == {inv}\n====\n"
            ),
            &[],
            "INIT Init NEXT Next INVARIANT Inv",
            &Options {
                max_set_size: 2000,
                ..Options::default()
            },
        )
    };
    let pair = r"Cardinality(S) = 2 /\ <<8, 7>> \in S /\ <<8, 8>> \in S";
    for (name, inv) in [
        ("unused", "v < 5".to_string()),
        ("exists", format!(r"\E S \in SUBSET B : {pair}")),
        (
            "choose",
            r"(CHOOSE S \in SUBSET B : Cardinality(S) = 2 /\ <<2, 3>> \in S) = {<<1, 1>>, <<2, 3>>}"
                .to_string(),
        ),
    ] {
        assert_eq!(counts(run(name, &inv)), (3, 4), "{name}");
    }
    let listed = run("listed", r"B \in {S : S \in SUBSET B}").expect("checks");
    assert!(
        matches!(&listed.verdict, Verdict::InvariantError { at: InvariantErrorAt::Initial(_), message, .. }
            if message.contains("too many elements (>2000)")),
        "{:?}",
        listed.verdict
    );
}

/// TLC compares variables by name as it levels a definition, so `n` bound in `Parts` makes each
/// union state-level: every test of it builds its parts again
#[test]
fn a_union_of_function_sets_is_tested_part_by_part() {
    let parts = r"---- MODULE Parts ----
EXTENDS Naturals
Sized(S) == UNION {IF n = 0 THEN {<<>>} ELSE [1..n -> S] : n \in 0..3}
Equal(S) == UNION {[{n} -> S] : n \in 1..3}
====
";
    let run = run_texts(
        "union_parts",
        r"---- MODULE M ----
EXTENDS Parts
VARIABLES n, f
Init == n = 0 /\ f \in Sized(1..2) \cup Equal(1..2)
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED f
Inv == /\ f \in Sized(1..2) <=> DOMAIN f \in {1..k : k \in 0..3}
       /\ f \in Equal(1..2) <=> DOMAIN f \in {{1}, {2}, {3}}
       /\ f \notin Sized(3..4) \/ f = <<>>
====
",
        &[("Parts", parts)],
        "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE",
        &Options::default(),
    );
    assert_eq!(counts(run), (57, 59));
}

/// Action splitting levels a 30-deep doubling LET chain passed as an action argument in
/// linear time, and keeps distinct levels for a parameterized operator's LET definition
#[test]
fn action_splitting_memoizes_let_chains_without_colliding_across_calls() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    let dir = TempDir(
        std::env::temp_dir().join(format!("warpspec_split_let_chain_{}", std::process::id())),
    );
    let _ = std::fs::remove_dir_all(&dir.0);
    std::fs::create_dir_all(&dir.0).expect("create temp dir");
    let make_chain = |base: &str| {
        let mut s = format!("    D0 == {base}\n");
        for i in 1..=30 {
            s.push_str(&format!("    D{i} == D{p} \\/ D{p}\n", p = i - 1));
        }
        s
    };
    let const_chain = make_chain("TRUE");
    let state_chain = make_chain("x = 0");
    let mut param_chain = String::from("    P0(a) == a\n");
    for i in 1..=30 {
        param_chain.push_str(&format!("    P{i}(a) == P{p}(a) \\/ P{p}(a)\n", p = i - 1));
    }
    let tla = format!(
        "---- MODULE SplitLetChain ----\n\
         EXTENDS Naturals, Sequences\n\
         VARIABLE x\n\
         Init == x = 0\n\
         A1 == x' = 1\n\
         A2 == x' = <<1>>[x + 2]\n\
         Step(p) == A1 \\/ A2\n\
         F(p) == LET D == p IN D + D\n\
         G(p) == LET D(a) == p + a IN D(0) + D(1)\n\
         NextConst == LET\n\
         {const_chain}\
         IN Step(D30)\n\
         NextState == LET\n\
         {state_chain}\
         IN Step(D30)\n\
         NextParamConst == LET\n\
         {param_chain}\
         IN Step(P30(TRUE))\n\
         NextParamState == LET\n\
         {param_chain}\
         IN Step(P30(x = 0))\n\
         NextMixed == Step(F(0) + F(x))\n\
         NextParamMixed == Step(G(0) + G(x))\n\
         Inv == x # 1\n\
         ====\n"
    );
    let spec_path = dir.0.join("SplitLetChain.tla");
    std::fs::write(&spec_path, tla).expect("write spec");
    let run_dfid = |cfg_name: &str, next: &str| -> Report {
        let cfg_path = dir.0.join(cfg_name);
        std::fs::write(
            &cfg_path,
            format!("INIT Init\nNEXT {next}\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("write cfg");
        let opts = Options {
            dfid: std::num::NonZeroU32::new(3),
            ..Options::default()
        };
        warpspec_interp::startup(
            &spec_path,
            &cfg_path,
            warpspec_interp::RunConfig::recorded(opts, Limits::default()),
            |out| {
                let warpspec_interp::StartupOutcome::Ready(ready) = out else {
                    panic!("expected search to start for {next}");
                };
                let (searched, exit) = ready.search()?;
                searched.finish(exit)
            },
        )
        .expect("dfid check runs")
        .report
    };

    // constant 30-deep doubling LET chains split Step into A1 and A2, hitting Inv on A1
    for (cfg_name, next) in [
        ("const.cfg", "NextConst"),
        ("param_const.cfg", "NextParamConst"),
    ] {
        let start = Instant::now();
        let r = run_dfid(cfg_name, next);
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{next} action splitting took {:?}",
            start.elapsed()
        );
        assert_eq!(
            r.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{next}"
        );
    }

    // state-level 30-deep doubling LET chains keep Step one action, hitting A2's error
    for (cfg_name, next) in [
        ("state.cfg", "NextState"),
        ("param_state.cfg", "NextParamState"),
    ] {
        let start = Instant::now();
        let r = run_dfid(cfg_name, next);
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{next} action splitting took {:?}",
            start.elapsed()
        );
        assert!(
            matches!(r.verdict, Verdict::NextError { .. }),
            "{next}: expected NextError, got {:?}",
            r.verdict
        );
    }

    // F(0) + F(x) and G(0) + G(x) have state level (the constant call's memo must not poison
    // the state call), so Step stays one action and A2's error runs before A1's invariant check
    for (cfg_name, next) in [
        ("mixed.cfg", "NextMixed"),
        ("param_mixed.cfg", "NextParamMixed"),
    ] {
        let r = run_dfid(cfg_name, next);
        assert!(
            matches!(r.verdict, Verdict::NextError { .. }),
            "{next}: expected NextError, got {:?}",
            r.verdict
        );
    }
}

/// Bound names from quantifiers and function constructors survive unfolding into operators and
/// LET definitions, even when an extended module's bound name matches a root state variable
/// (TLC 2026.11.28 `-workers 1 -dfid 3`: exit 12, Inv violated, 2 states generated / distinct)
#[test]
fn bound_names_survive_unfold_during_action_splitting() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    let dir =
        TempDir(std::env::temp_dir().join(format!("warpspec_bound_unfold_{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&dir.0);
    std::fs::create_dir_all(&dir.0).expect("create temp dir");

    let lib = "\
---- MODULE Lib ----
EXTENDS Naturals
Id(a) == a
Some(S) == \\E v \\in S : Id(v) = v
Iter(S) ==
    LET iter[s \\in SUBSET S] == LET x == s IN x
    IN iter[S]
====
";
    let main = "\
---- MODULE BoundUnfold ----
EXTENDS Naturals, Sequences, Lib
VARIABLE v, s
Init == v = 0 /\\ s = 0
A1 == v' = 1 /\\ s' = 0
A2 == v' = <<1>>[v + 2] /\\ s' = 0
Step(p) == A1 \\/ A2
NextSome == Step(Some({1}))
NextIter == Step(Iter({1}))
Inv == v # 1
====
";
    std::fs::write(dir.0.join("Lib.tla"), lib).expect("write Lib.tla");
    let spec_path = dir.0.join("BoundUnfold.tla");
    std::fs::write(&spec_path, main).expect("write BoundUnfold.tla");

    for (cfg_name, next) in [("some.cfg", "NextSome"), ("iter.cfg", "NextIter")] {
        let cfg_path = dir.0.join(cfg_name);
        std::fs::write(
            &cfg_path,
            format!("INIT Init\nNEXT {next}\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("write cfg");
        let opts = Options {
            dfid: std::num::NonZeroU32::new(3),
            ..Options::default()
        };
        let r = warpspec_interp::startup(
            &spec_path,
            &cfg_path,
            warpspec_interp::RunConfig::recorded(opts, Limits::default()),
            |out| {
                let warpspec_interp::StartupOutcome::Ready(ready) = out else {
                    panic!("expected search to start for {next}");
                };
                let (searched, exit) = ready.search()?;
                searched.finish(exit)
            },
        )
        .expect("dfid check runs")
        .report;
        assert_eq!(
            r.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{next}"
        );
        assert_eq!(r.stats.generated, 2, "{next}");
        assert_eq!(r.stats.distinct, 2, "{next}");
    }
}

/// Recursive LET operators (`LET RECURSIVE s(_)`) and recursive LET functions (`LET iter[n \in ...]`)
/// resolve self-calls inside their own lexical frame rather than falling through to a root state
/// variable or root function of the same name (TLC 2026.11.28 `-workers 1`: DFID 3 exits 12 with
/// Inv violated and 2 states generated/distinct; BFS trace reports action `A1`, not `Step`)
#[test]
fn recursive_let_defs_and_functions_stay_scoped_during_action_splitting() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    let dir = TempDir(
        std::env::temp_dir().join(format!("warpspec_rec_let_split_{}", std::process::id())),
    );
    let _ = std::fs::remove_dir_all(&dir.0);
    std::fs::create_dir_all(&dir.0).expect("create temp dir");

    let lib = "\
---- MODULE Lib ----
EXTENDS Naturals
Iter(k) ==
    LET RECURSIVE s(_)
        s(n) == IF n = 0 THEN 0 ELSE s(n - 1)
    IN s(k)
====
";
    let lib_f = "\
---- MODULE LibF ----
EXTENDS Naturals
IterF(k) ==
    LET iter[n \\in 0..3] == IF n = 0 THEN 0 ELSE iter[n - 1]
    IN iter[k]
====
";
    let main = "\
---- MODULE RecLetSplit ----
EXTENDS Naturals, Sequences, Lib, LibF
VARIABLE v, s
Init == v = 0 /\\ s = 0
iter[n \\in 0..3] == v + n
A1 == v' = 1 /\\ s' = 0
A2 == v' = <<1>>[v + 2] /\\ s' = 0
Step(p) == A1 \\/ A2
NextRec == Step(Iter(2))
NextRecFn == Step(IterF(2))
Inv == v # 1
====
";
    std::fs::write(dir.0.join("Lib.tla"), lib).expect("write Lib.tla");
    std::fs::write(dir.0.join("LibF.tla"), lib_f).expect("write LibF.tla");
    let spec_path = dir.0.join("RecLetSplit.tla");
    std::fs::write(&spec_path, main).expect("write RecLetSplit.tla");

    for (cfg_name, next) in [("rec.cfg", "NextRec"), ("recfn.cfg", "NextRecFn")] {
        let cfg_path = dir.0.join(cfg_name);
        std::fs::write(
            &cfg_path,
            format!("INIT Init\nNEXT {next}\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("write cfg");

        // DFID 3 splits Step into A1 and A2, violating Inv on A1 before A2 runs
        let dfid_opts = Options {
            dfid: std::num::NonZeroU32::new(3),
            ..Options::default()
        };
        let r = warpspec_interp::startup(
            &spec_path,
            &cfg_path,
            warpspec_interp::RunConfig::recorded(dfid_opts, Limits::default()),
            |out| {
                let warpspec_interp::StartupOutcome::Ready(ready) = out else {
                    panic!("expected search to start for {next}");
                };
                let (searched, exit) = ready.search()?;
                searched.finish(exit)
            },
        )
        .expect("dfid check runs")
        .report;
        assert_eq!(
            r.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{next} dfid"
        );
        assert_eq!(r.stats.generated, 2, "{next} dfid");
        assert_eq!(r.stats.distinct, 2, "{next} dfid");

        // Default BFS search reports split action name A1 (not Step) on the violating step
        let bfs = check(
            &spec_path,
            &cfg_path,
            &Options::default(),
            Limits::default(),
        )
        .expect("bfs check runs");
        assert_eq!(
            bfs.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{next} bfs"
        );
        let trace = bfs.trace.as_ref().expect("bfs trace");
        let states = trace.json["trace"].as_array().expect("trace states");
        assert_eq!(
            states[1]["action"].as_str(),
            Some("A1"),
            "{next} bfs action: {}",
            trace.json
        );
    }
}
