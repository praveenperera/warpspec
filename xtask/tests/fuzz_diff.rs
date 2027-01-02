//! `fuzz diff` end to end: TLC (`java` and `tla2tools.jar`, from `TLA2TOOLS_JAR` or
//! `tools/`) and a release warpspec, on specs whose answers are known. Like trace_validate.rs
//! it needs java, so PR CI leaves it out and the nightly FuzzTLA workflow runs it

use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

#[path = "support/warpspec_bin.rs"]
mod warpspec_bin;

use warpspec_bin::warpspec;
use xtask::fuzz::diff::coverage::{Shortfall, Tally, Terminal, Threshold};
use xtask::fuzz::diff::{self, Case, Check, CheckResult, Field, Oracles, Session};
use xtask::fuzz::minimize;
use xtask::fuzz::oracle::{CpuBackend, Outcome, Run, Stats, TlcMode, Unanswered, Walk, WsMode};
use xtask::fuzz::spec::{Action, Cmp, Expr, Init, Kind, Spec, Update, Var};
use xtask::fuzz::templates::Template;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask has a parent")
        .to_path_buf()
}

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/fuzz/diff")
}

fn oracles(cache: &Path) -> Oracles {
    // a fresh checkout installs the verified jar on the first call
    static SETUP: Mutex<()> = Mutex::new(());
    let _setup = SETUP.lock().unwrap();
    let jar = std::env::var_os("TLA2TOOLS_JAR").map(PathBuf::from);
    let java = std::env::var_os("JAVA").unwrap_or_else(|| "java".into());
    let mut oracles = diff::oracles(
        &root(),
        Some(warpspec()),
        jar.as_deref(),
        Path::new(&java),
        cache.to_path_buf(),
        300,
    )
    .unwrap();
    use xtask::tlc_cache::{CacheSettings, Reads, TlcCache};
    oracles.tlc.cache = TlcCache::new(
        if std::env::var("WARPSPEC_LIVE_TLC").as_deref() == Ok("1") {
            CacheSettings::LiveOnly
        } else {
            CacheSettings::Store {
                dir: cache.join("tlc"),
                reads: Reads::Use,
            }
        },
    );
    oracles
}

/// Whether an automatic check of an input the compiler declines answered as TLC does. Only the
/// interpreter can answer it, and the answer counts as a fallback when the compiler declines
/// before the interpreter's first probe finishes
fn declined_auto_agrees(session: &mut Session, result: &CheckResult) -> bool {
    let run = session.ws(WsMode::Backend(CpuBackend::Auto)).unwrap();
    // a fallback that disagrees with TLC stays a mismatch
    run.backend.as_deref() == Some("interp")
        && match result.terminal() {
            Terminal::Matched => !run.fallback,
            Terminal::Unsupported => run.fallback,
            _ => false,
        }
}

/// The warpspec run `check` made, of the checks the fixed inputs run
fn own_run(session: &Session, check: Check) -> Run {
    let mode = match check {
        Check::Bfs => WsMode::Bfs,
        Check::Spill => WsMode::Spill,
        Check::Jit => WsMode::Backend(CpuBackend::Jit),
        Check::Interp => WsMode::Backend(CpuBackend::Interp),
        Check::ColdAuto => WsMode::Backend(CpuBackend::Auto),
        Check::ContinueDeadlock => WsMode::ContinueDeadlock,
        Check::ContinueTlc => WsMode::ContinueTlc,
        other => panic!("no fixed input runs {other}"),
    };
    session.made(mode).expect("the check made its run").clone()
}

/// Whether `run` stopped for `why` and reports no part of an answer
fn stopped_empty(run: &Run, why: Unanswered) -> bool {
    run.outcome == Outcome::Unanswered(why)
        && run.stats.is_none()
        && run.generated.is_none()
        && run.trace.is_none()
        && run.states.is_empty()
        && run.violations.is_none()
}

/// Records `failure` unless `ok`, so one run names every fixed input that fails
fn expect(failures: &mut Vec<String>, ok: bool, failure: impl FnOnce() -> String) {
    if !ok {
        failures.push(failure());
    }
}

#[test]
fn only_searches_that_answer_count_on_the_feature_spec() {
    // records, a variant record, a sequence with Append, Tail, Head and SelectSeq, a function
    // with EXCEPT, CHOOSE, LOCAL definitions, quantifiers, div and % on negative values, a
    // CONSTRAINT and an ACTION_CONSTRAINT
    let scratch = tempfile::tempdir().unwrap();
    for f in ["Agree.tla", "Agree.cfg"] {
        std::fs::copy(fixtures().join(f), scratch.path().join(f)).unwrap();
    }
    let oracles = oracles(&scratch.path().join("cache"));
    let mut session = Session::new(&oracles, scratch.path(), "Agree", 4);
    // TLC 1.8.0 (-workers 1): 2317 generated, 716 distinct, depth 14
    let tlc = session.tlc(TlcMode::Bfs).unwrap();
    assert_eq!(tlc.outcome, Outcome::Pass, "{tlc:?}");
    assert_eq!(
        tlc.stats,
        Some(Stats {
            distinct: 716,
            generated: 2317,
            depth: Some(14)
        })
    );
    let interp = session.ws(WsMode::Backend(CpuBackend::Interp)).unwrap();
    assert_eq!(interp.backend.as_deref(), Some("interp"));
    assert_eq!(interp.stats, tlc.stats);
    for check in Template::Random.default_checks() {
        let result = session.check(check).unwrap();
        assert_eq!(
            result.terminal(),
            Terminal::Matched,
            "{check:?}: {result:?}"
        );
    }
    let default = session.made(WsMode::DefaultInts).unwrap();
    assert_eq!(default.backend.as_deref(), Some("interp"));
    assert_eq!(default.stats, tlc.stats);
}

#[test]
fn tlc_integer_overflow_is_not_a_verdict_on_default_arithmetic() {
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    for (template, index, feature, code) in [
        (Template::Override, 371, "bag_sum_overflow", 255),
        (Template::Override, 413, "bag_total_overflow", 255),
        (Template::MixedFailures, 5, "overflow", 76),
        (Template::Multiplicity, 1, "integer_overflow", 255),
        (Template::TlcgetKey, 12, "overflow_before_exit", 255),
    ] {
        let dir = scratch.path().join(format!("{}-{index}", template.label()));
        let seed = xtask::fuzz::spec::spec_seed(52241821827, index);
        let (case, features) = Case::generate(template, seed);
        // a template change can give the seed a spec that no longer overflows
        assert!(
            features.contains(&feature),
            "{template:?} {index}: {features:?}"
        );
        case.write(&dir).unwrap();
        let mut session = Session::for_spec(&oracles, &dir, 3);
        assert_eq!(
            session.tlc(TlcMode::Bfs).unwrap().outcome,
            Outcome::EvalError(Some(code))
        );
        assert_eq!(session.check(Check::Interp).unwrap(), CheckResult::Agree);
        assert_eq!(
            session.check(Check::DefaultInts).unwrap().terminal(),
            Terminal::NoReference
        );
        assert!(session.made(WsMode::DefaultInts).is_none());
    }
}

#[test]
fn deadlock_beside_a_deeper_violation_agrees_with_tlc() {
    // x = 10 deadlocks at depth 1, and x = 0 steps to x = 1, which fails Inv at depth 2. TLC
    // expands x = 0 first and reports Inv, and warpspec replays the failing level in TLC's
    // order, so it reports Inv too
    let scratch = tempfile::tempdir().unwrap();
    let tla = "---- MODULE Dl ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 10}\nNext == x = 0 /\\ x' = 1\nInv == x # 1\n====\n";
    std::fs::write(scratch.path().join("Dl.tla"), tla).unwrap();
    std::fs::write(
        scratch.path().join("Dl.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK TRUE\n",
    )
    .unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    let mut session = Session::new(&oracles, scratch.path(), "Dl", 3);
    let tlc = session.tlc(TlcMode::Bfs).unwrap();
    assert_eq!(tlc.outcome, Outcome::Invariant("Inv".into()), "{tlc:?}");
    assert_eq!(tlc.trace, Some(2));
    let ws = session.ws(WsMode::Bfs).unwrap();
    assert_eq!(ws.outcome, Outcome::Invariant("Inv".into()), "{ws:?}");
    assert_eq!(ws.trace, Some(2));
    for check in [Check::Bfs, Check::Jit, Check::Interp, Check::Threads] {
        assert_eq!(
            session.check(check).unwrap(),
            CheckResult::Agree,
            "{check:?}"
        );
    }
    assert_eq!(
        session.ws(WsMode::Bfs).unwrap().backend.as_deref(),
        Some("rustc")
    );
    assert_eq!(
        session
            .ws(WsMode::Backend(CpuBackend::Jit))
            .unwrap()
            .backend
            .as_deref(),
        Some("jit")
    );
}

fn int(n: i64) -> Box<Expr> {
    Box::new(Expr::Int(n))
}

fn var(i: usize) -> Box<Expr> {
    Box::new(Expr::Var(i, false))
}

/// `[k \in 1..1 |-> 1]`
fn one_to_one() -> Expr {
    Expr::FunLit("k".into(), Box::new(Expr::Range(int(1), int(1))), int(1))
}

/// `f[1]` quadruples out of `Bounds` in one step, into a state that fails `Inv`: TLC checks the
/// invariant before the constraint prunes the state, and so does warpspec
fn pruned_violation() -> Spec {
    let f1 = Box::new(Expr::Apply(var(0), int(1)));
    Spec {
        vars: vec![Var {
            name: "f1".into(),
            kind: Kind::Fun { n: 1 },
            lo: 0,
            hi: 1,
            init: Init::Eq(one_to_one()),
        }],
        defs: vec![],
        actions: vec![Action {
            name: "A1".into(),
            param: None,
            guards: vec![],
            updates: vec![Update::Eq(Expr::ExceptIndex(
                var(0),
                int(1),
                Box::new(Expr::Arith(
                    xtask::fuzz::spec::Arith::Mul,
                    f1.clone(),
                    int(4),
                )),
            ))],
        }],
        // f1 = [k \in 1..1 |-> 1], which bounds no range warpspec would tighten
        invariants: vec![Expr::Cmp(Cmp::Eq, var(0), Box::new(one_to_one()))],
        type_ok: true,
        type_slack: 12,
        bounds: true,
        constraints: vec![],
        action_constraints: vec![],
        check_deadlock: false,
    }
}

#[test]
fn a_violation_on_a_pruned_state_agrees_with_tlc() {
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    let spec = pruned_violation();
    diff::write_spec(scratch.path(), &spec).unwrap();
    let mut session = Session::for_spec(&oracles, scratch.path(), 3);
    // both report Inv1 on the pruned successor <<4>>
    assert_eq!(
        session.tlc(TlcMode::Bfs).unwrap().outcome,
        Outcome::Invariant("Inv1".into())
    );
    assert_eq!(
        session
            .ws(WsMode::Backend(CpuBackend::Interp))
            .unwrap()
            .outcome,
        Outcome::Invariant("Inv1".into())
    );
    assert_eq!(session.check(Check::Interp).unwrap(), CheckResult::Agree);
    for check in [Check::Bfs, Check::Continue, Check::Dfid] {
        assert_eq!(
            session.check(check).unwrap(),
            CheckResult::Agree,
            "{}",
            check.label()
        );
    }
}

#[test]
fn the_minimizer_shrinks_a_spec_under_a_real_tlc_predicate() {
    // three variables and three actions; the failure is TLC finding Inv1 violated after
    // exactly two steps, which only i1's climb causes
    let scratch = tempfile::tempdir().unwrap();
    // a shrink that drops i1's bound leaves TLC no end to its search; such a candidate
    // times out and keeps nothing
    let oracles = oracles(&scratch.path().join("cache")).with_timeout(Duration::from_secs(10));
    let lt = |a: Box<Expr>, b: Box<Expr>| Expr::Cmp(Cmp::Lt, a, b);
    let spec = Spec {
        vars: vec![
            Var {
                name: "i1".into(),
                kind: Kind::Int,
                lo: -3,
                hi: 3,
                init: Init::Eq(Expr::Int(-1)),
            },
            Var {
                name: "b2".into(),
                kind: Kind::Bool,
                lo: 0,
                hi: 1,
                init: Init::In(Expr::BoolSet),
            },
            Var {
                name: "s3".into(),
                kind: Kind::Seq { max: 2 },
                lo: -2,
                hi: 2,
                init: Init::Eq(Expr::SeqLit(vec![])),
            },
        ],
        defs: vec![],
        actions: vec![
            Action {
                name: "A1".into(),
                param: None,
                guards: vec![lt(var(0), int(3))],
                updates: vec![
                    Update::Eq(Expr::Arith(xtask::fuzz::spec::Arith::Add, var(0), int(1))),
                    Update::Unchanged,
                    Update::Unchanged,
                ],
            },
            Action {
                name: "A2".into(),
                param: None,
                guards: vec![],
                updates: vec![
                    Update::Unchanged,
                    Update::Eq(Expr::Not(var(1))),
                    Update::Unchanged,
                ],
            },
            Action {
                name: "A3".into(),
                param: Some(("p".into(), -1, 1)),
                guards: vec![lt(Box::new(Expr::Len(var(2))), int(2))],
                updates: vec![
                    Update::Unchanged,
                    Update::Unchanged,
                    Update::Eq(Expr::Append(var(2), Box::new(Expr::Bound("p".into())))),
                ],
            },
        ],
        invariants: vec![
            lt(var(0), int(1)),
            Expr::Cmp(Cmp::Le, Box::new(Expr::Len(var(2))), int(2)),
        ],
        type_ok: true,
        type_slack: 0,
        bounds: true,
        constraints: vec![],
        action_constraints: vec![],
        check_deadlock: false,
    };
    let mut n = 0;
    let fails = |s: &Spec| -> color_eyre::eyre::Result<bool> {
        n += 1;
        let dir = scratch.path().join(format!("c{n}"));
        diff::write_spec(&dir, s)?;
        let run = Session::for_spec(&oracles, &dir, 3).tlc(TlcMode::Bfs)?;
        Ok(run.outcome == Outcome::Invariant("Inv1".into()) && run.trace == Some(3))
    };
    let m = minimize::minimize(spec.clone(), 200, fails).unwrap();
    let min = m.value;
    assert!(!m.exhausted, "{}", min.module());
    assert_eq!(min.vars.len(), 1, "{}", min.module());
    assert_eq!(min.vars[0].name, "i1");
    assert_eq!(min.actions.len(), 1);
    assert_eq!(min.actions[0].name, "A1");
    assert!(min.actions[0].guards.is_empty());
    assert_eq!(min.invariants.len(), 1);
    assert!(!min.type_ok && !min.bounds);
    assert_eq!(
        min.module()
            .lines()
            .filter(|l| l.starts_with("Init") || l.starts_with("A1") || l.starts_with("Inv1"))
            .collect::<Vec<_>>(),
        [
            "Init == (i1 = (-1))",
            "A1 == (i1' = (i1 + 1))",
            "Inv1 == (i1 < 1)"
        ]
    );
}

#[test]
fn module_overrides_need_the_community_jar() {
    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    let mut oracles = oracles(&dir.join("cache"));
    let (case, _) = Case::generate(Template::ModuleOverrides, 0);
    case.write(dir).unwrap();
    // isolate the TLC jar so its manifest cannot load a sibling instead of the explicit entry
    let bare = dir.join("tla2tools.jar");
    std::fs::copy(&oracles.tlc.jar, &bare).unwrap();
    oracles.tlc.jar = bare;
    let mut session = Session::for_spec(&oracles, dir, 3);
    let run = session.tlc(TlcMode::Bfs).unwrap();
    assert_eq!(run.outcome, Outcome::Pass);
    assert_eq!(
        run.stats,
        Some(Stats {
            generated: 2,
            distinct: 1,
            depth: Some(1)
        })
    );
    assert_eq!(session.check(Check::Interp).unwrap(), CheckResult::Agree);
    drop(session);

    // a missing classpath entry leaves TLC with only the isolated jar
    let pinned = std::mem::replace(&mut oracles.tlc.community, dir.join("missing.jar"));
    let mut session = Session::for_spec(&oracles, dir, 3);
    let run = session.tlc(TlcMode::Bfs).unwrap();
    assert_eq!(run.outcome, Outcome::Rejected(150));
    assert_eq!(run.stats, None);
    assert_eq!(
        session.check(Check::Interp).unwrap().terminal(),
        Terminal::Mismatched
    );
    let stale = dir.join("CommunityModules-deps.jar");
    std::fs::write(&stale, b"stale").unwrap();
    let link = dir.join("links/tla2tools.jar");
    std::fs::create_dir(dir.join("links")).unwrap();
    std::os::unix::fs::symlink(&oracles.tlc.jar, &link).unwrap();
    for jar in [&oracles.tlc.jar, &link] {
        let error = diff::oracles(
            &root(),
            Some(warpspec()),
            Some(jar),
            &oracles.tlc.java,
            dir.join("cache"),
            300,
        )
        .expect_err("stale manifest dependency must stop setup");
        assert_eq!(
            error.to_string(),
            format!(
                "{} shadows the pinned {}",
                stale.canonicalize().unwrap().display(),
                pinned.display()
            )
        );
    }
}

#[test]
fn coverage_counts_matches_invalid_inputs_and_unsupported_backends_separately() {
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    let dir = scratch.path();
    let (case, _) = Case::generate(Template::HostileText, 0);
    case.write(dir).unwrap();
    let mut session = Session::for_spec(&oracles, dir, 3);
    let mut tally = Tally::default();
    let reference = session.tlc(TlcMode::Bfs).unwrap();
    assert_eq!(reference.outcome, Outcome::Invariant("Inv1".into()));
    assert_eq!(reference.trace, Some(3));
    assert_eq!(
        reference.stats,
        Some(Stats {
            generated: 9,
            distinct: 9,
            depth: Some(3)
        })
    );
    for check in [Check::Interp, Check::Jit, Check::ColdAuto] {
        let result = session.check(check).unwrap();
        assert_eq!(result, CheckResult::Agree, "{check:?}");
        tally.record(result.terminal());
    }
    // either engine may finish an automatic check first
    let auto = session.ws(WsMode::Backend(CpuBackend::Auto)).unwrap();
    assert!(
        matches!(auto.backend.as_deref(), Some("jit" | "interp")),
        "{auto:?}"
    );
    drop(session);

    let module = dir.join("Fuzz.tla");
    let source = std::fs::read_to_string(&module).unwrap();
    std::fs::write(module, source.replacen("VARIABLES ", "VARIABLES 42, ", 1)).unwrap();
    let mut session = Session::for_spec(&oracles, dir, 3);
    assert_eq!(
        session.tlc(TlcMode::Bfs).unwrap().outcome,
        Outcome::Rejected(150)
    );
    tally.record(session.check(Check::Interp).unwrap().terminal());
    drop(session);

    // this Subseq case remains unsupported on compiled backends
    let (case, _) = Case::generate(Template::Subseq, 0);
    case.write(dir).unwrap();
    let mut session = Session::for_spec(&oracles, dir, 3);
    assert!(session.tlc(TlcMode::Bfs).unwrap().outcome.answered());
    for check in [Check::Bfs, Check::Jit] {
        tally.record(session.check(check).unwrap().terminal());
    }
    assert_eq!(tally.attempted(), 6);
    assert_eq!(tally.compared(), 3);
    assert_eq!(tally.matched(), 3);
    assert_eq!(tally.count(Terminal::Unsupported), 2);
    assert_eq!(tally.no_reference(), 1);
    assert_eq!(
        Threshold {
            min_compared: 1,
            min_coverage_pct: 60
        }
        .shortfall(&tally),
        Some(Shortfall::LowCoverage {
            compared: 3,
            attempted: 6,
            min_pct: 60
        })
    );
}

#[test]
fn every_template_checks_fixed_inputs_without_sampling_until_agreement() {
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    let mut failures = Vec::new();
    for t in Template::ADVERSARIAL {
        // temporal cases and seeded walks have their own oracle tests
        if matches!(t, Template::Temporal | Template::SimulationOrder) {
            continue;
        }
        // the query overflow campaign exercises the compatibility CLI's continuation
        let (primary, mode) = match t {
            Template::QueryOverflow => (Check::ContinueTlc, TlcMode::ContinueDeadlock),
            _ => (Check::Interp, TlcMode::Bfs),
        };
        let mut tally = Tally::default();
        for seed in 0..2 {
            let (case, _) = Case::generate(t, seed);
            let dir = scratch.path().join(format!("{}-{seed}", t.label()));
            case.write(&dir).unwrap();
            let mut s = Session::for_spec(&oracles, &dir, 3);
            let reference = s.tlc(mode).unwrap();
            expect(
                &mut failures,
                !matches!(
                    reference.outcome,
                    Outcome::Rejected(_) | Outcome::Unanswered(_)
                ),
                || format!("{t:?} {seed}: {reference:?}"),
            );
            let error = match (t, seed) {
                (Template::Bitwise | Template::PrunedAction, 0)
                | (Template::BagQueries, _)
                | (Template::FilterFault | Template::QueryOverflow, 1) => Some(255),
                (Template::Bitwise, 1) | (Template::FilterFault, 0) | (Template::InitOrder, _) => {
                    Some(75)
                }
                _ => None,
            };
            if let Some(code) = error {
                expect(
                    &mut failures,
                    reference.outcome == Outcome::EvalError(Some(code)),
                    || {
                        format!(
                            "{t:?} {seed}: expected evaluation error {code}, TLC gave {reference:?}"
                        )
                    },
                );
            }
            if (t, seed) == (Template::Override, 1) {
                let stats = Some(Stats {
                    generated: 3,
                    distinct: 3,
                    depth: Some(3),
                });
                expect(
                    &mut failures,
                    reference.outcome == Outcome::EvalError(Some(76)) && reference.stats == stats,
                    || {
                        format!(
                            "Override {seed}: expected exit 76 and {stats:?}, TLC gave {reference:?}"
                        )
                    },
                );
            }
            if (t, seed) == (Template::PrunedAction, 1) {
                let stats = Some(Stats {
                    generated: 9,
                    distinct: 8,
                    depth: Some(8),
                });
                expect(
                    &mut failures,
                    reference.outcome == Outcome::Temporal("Prop".into())
                        && reference.stats == stats
                        && reference.trace == Some(9),
                    || {
                        format!(
                            "PrunedAction {seed}: expected Prop to fail with {stats:?}, TLC gave {reference:?}"
                        )
                    },
                );
            }
            let counts = match (t, seed) {
                (Template::CommunityIo | Template::StatementCache, _)
                | (Template::QueryOverflow, 0)
                | (Template::SetQuantifier, 1) => Some((2, 1, 1)),
                // the interpreter walks both occurrences of 1 in the mixed UNION
                (Template::Multiplicity, 0) => Some((13, 3, 2)),
                (Template::InfiniteCompare, 1) => Some((12, 6, 4)),
                _ => None,
            };
            if let Some((generated, distinct, depth)) = counts {
                let stats = Some(Stats {
                    generated,
                    distinct,
                    depth: Some(depth),
                });
                expect(
                    &mut failures,
                    reference.outcome == Outcome::Pass && reference.stats == stats,
                    || format!("{t:?} {seed}: expected {stats:?}, TLC gave {reference:?}"),
                );
            }
            let checks = match t {
                Template::ContinuedDeadlock
                | Template::QueryOverflow
                | Template::StatementCache
                | Template::CommunityIo
                | Template::MixedFailures => t.default_checks(),
                Template::Override if seed == 1 => vec![
                    Check::Bfs,
                    Check::Spill,
                    Check::Jit,
                    Check::Interp,
                    Check::ColdAuto,
                ],
                _ => vec![Check::Bfs, Check::Spill, Check::Jit, Check::Interp],
            };
            for check in checks {
                let result = s.check(check).unwrap();
                let expected = match (check, t, seed) {
                    (Check::ColdAuto, Template::MixedFailures, 0) => {
                        declined_auto_agrees(&mut s, &result)
                    }
                    (Check::Interp, Template::TlcgetKey, 0)
                    | (Check::Spill, Template::InitOrder, 1)
                    | (Check::Bfs | Check::Jit | Check::Spill, Template::FilterFault, 0) => {
                        result.terminal() == Terminal::Unsupported
                    }
                    (Check::Interp, Template::FilterFault, 0) => {
                        result.terminal() == Terminal::Refused
                    }
                    (Check::Interp | Check::ContinueTlc, _, _)
                    | (
                        _,
                        Template::CommunityIo
                        | Template::Bitwise
                        | Template::BagQueries
                        | Template::InitOrder
                        | Template::PrunedAction
                        | Template::StatementCache
                        | Template::ContinuedDeadlock
                        | Template::HostileText
                        | Template::ModelOrSet
                        | Template::Override
                        | Template::RuntimeSetTuple
                        | Template::Symmetry,
                        _,
                    )
                    | (_, Template::InfiniteCompare | Template::StoredFunction, 0)
                    | (
                        _,
                        Template::FilterFault
                        | Template::MixedFailures
                        | Template::Multiplicity
                        | Template::TlcgetKey
                        | Template::SetQuantifier
                        | Template::Subseq,
                        1,
                    ) => result == CheckResult::Agree,
                    (_, Template::LazyFunction, 1) => result.terminal() == Terminal::Refused,
                    _ => result.terminal() == Terminal::Unsupported,
                };
                expect(&mut failures, expected, || {
                    format!("{t:?} {seed} {check:?}: unexpected {result:?}")
                });
                if (t, seed) == (Template::Override, 1) {
                    let run = own_run(&s, check);
                    expect(
                        &mut failures,
                        run.outcome == reference.outcome
                            && run.stats == reference.stats
                            && run.trace == Some(3)
                            && (check == Check::ColdAuto
                                || run.backend.as_deref()
                                    == Some(check.mode().requested_backend.name())),
                        || format!("Override {seed} {check:?}: {run:?}"),
                    );
                }
                if (check, t, seed) == (Check::ContinueDeadlock, Template::ContinuedDeadlock, 1) {
                    let continued = s.tlc(TlcMode::ContinueDeadlock).unwrap();
                    let violations = continued.violations.unwrap();
                    assert_eq!(violations.get("Inv"), Some(&10));
                    assert_eq!(violations.get("deadlock"), Some(&12));
                    let run = own_run(&s, check);
                    assert_eq!(run.outcome, Outcome::Deadlock);
                    assert_eq!(run.trace, Some(12));
                    assert_eq!(
                        run.stats,
                        Some(Stats {
                            generated: 12,
                            distinct: 12,
                            depth: Some(12)
                        })
                    );
                }
                // a missing reference alone must not pass for a backend refusal
                if let CheckResult::Unanswered { why, .. } = &result
                    && check != Check::ColdAuto
                {
                    let run = own_run(&s, check);
                    expect(&mut failures, stopped_empty(&run, *why), || {
                        format!("{t:?} {seed} {check:?}: expected its own empty stop: {run:?}")
                    });
                }
                if check == primary {
                    tally.record(result.terminal());
                }
            }
            // the lazy function and the infinite set value trap inside the backend's own run
            let outcome = match (t, seed) {
                (Template::LazyFunction, 0) => Outcome::EvalError(Some(75)),
                (Template::InfiniteCompare, 1) => Outcome::Pass,
                _ => continue,
            };
            expect(&mut failures, reference.outcome == outcome, || {
                format!("{t:?} {seed}: expected {outcome:?}, TLC gave {reference:?}")
            });
            for (check, backend) in [
                (Check::Bfs, CpuBackend::Rustc),
                (Check::Spill, CpuBackend::Rustc),
                (Check::Jit, CpuBackend::Jit),
            ] {
                let run = own_run(&s, check);
                let stopped_in = Some(backend.name());
                expect(
                    &mut failures,
                    run.backend.as_deref() == stopped_in
                        && stopped_empty(&run, Unanswered::Backend),
                    || {
                        format!(
                            "{t:?} {seed} {check:?}: expected a stop in {stopped_in:?}: {run:?}"
                        )
                    },
                );
            }
            let auto = s.check(Check::ColdAuto).unwrap();
            let agrees = declined_auto_agrees(&mut s, &auto);
            expect(&mut failures, agrees, || {
                format!("{t:?} {seed}: unexpected automatic answer {auto:?}")
            });
        }
        let matched = match t {
            Template::TlcgetKey | Template::FilterFault => 1,
            _ => 2,
        };
        expect(
            &mut failures,
            tally.attempted() == 2 && tally.matched() == matched,
            || {
                format!(
                    "{t:?}: expected {matched} matches on {primary:?} for two inputs, got {tally:?}"
                )
            },
        );
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn seeded_walks_keep_tlc_order_and_report_unavailable_modes() {
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    let mut tally = Tally::default();
    for (index, feature) in [
        (0, "live_deadlock"),
        (1, "random_element"),
        (2, "successor_order"),
        (6, "ordered_trace"),
        (8, "walk_deadlock"),
        (11, "bounded_walk"),
    ] {
        let (case, features) = Case::generate(
            Template::SimulationOrder,
            xtask::fuzz::spec::spec_seed(17, index),
        );
        assert_eq!(features, [feature]);
        case.write(scratch.path()).unwrap();
        let mut session = Session::for_spec(&oracles, scratch.path(), 3);
        for (check, walk) in [
            (Check::Simulate, Walk::Simulate),
            (Check::Generate, Walk::Generate),
        ] {
            let run = session.tlc(TlcMode::Walk(walk)).unwrap();
            match feature {
                "successor_order" => {
                    assert_eq!(run.outcome, Outcome::Invariant("Second".into()));
                    assert_eq!(run.states, ["x = 0\n", "x = 55\n"]);
                    assert_eq!(run.generated, Some(2));
                }
                "ordered_trace" => {
                    assert_eq!(run.outcome, Outcome::Invariant("First".into()));
                    assert_eq!(run.states, ["x = 0\n", "x = 17\n", "x = 18\n"]);
                    assert_eq!(run.generated, Some(3));
                }
                "bounded_walk" => {
                    assert_eq!(run.outcome, Outcome::Pass);
                    assert_eq!(run.generated, Some(7));
                }
                "live_deadlock" | "walk_deadlock" => assert_eq!(run.outcome, Outcome::Deadlock),
                "random_element" => assert_eq!(run.outcome, Outcome::Invariant("Second".into())),
                _ => unreachable!(),
            }
            let result = session.check(check).unwrap();
            let expected = match (check, feature) {
                // no seed reproduces the clock or TLC's choice among several candidates
                (_, "random_element") | (Check::Generate, "successor_order") => {
                    Terminal::Unsupported
                }
                _ => Terminal::Matched,
            };
            assert_eq!(
                result.terminal(),
                expected,
                "{check:?} {feature}: {result:?}"
            );
            tally.record(result.terminal());
        }
    }
    assert_eq!(tally.attempted(), 12);
    assert_eq!(tally.matched(), 9);
    assert_eq!(tally.count(Terminal::Unsupported), 3);
}

#[test]
fn temporal_safety_cases_reach_the_four_worker_interpreter() {
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    for (index, expected) in [
        (3, Outcome::Pass),
        (7, Outcome::Invariant("Prop".into())),
        (15, Outcome::Temporal("Prop".into())),
    ] {
        let dir = scratch.path().join(index.to_string());
        let seed = Template::Temporal.case_seed(15838, index);
        Case::generate(Template::Temporal, seed)
            .0
            .write(&dir)
            .unwrap();
        let mut session = Session::for_spec(&oracles, &dir, 3);
        assert_eq!(session.tlc(TlcMode::Bfs).unwrap().outcome, expected);
        assert_eq!(
            session.check(Check::ThreadsInterp).unwrap(),
            CheckResult::Agree
        );
        let run = session.made(WsMode::Threads(CpuBackend::Interp)).unwrap();
        assert_eq!(run.backend.as_deref(), Some("interp"));
        assert_eq!(run.threads, Some(4));
    }
}

#[test]
fn temporal_action_conjunct_replays_by_source_location() {
    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    let oracles = oracles(&dir.join("cache"));
    let seed = Template::Temporal.case_seed(31676, 1);
    let (case, features) = Case::generate(Template::Temporal, seed);
    assert!(features.contains(&"mixed_step_eventuality"));
    case.write(dir).unwrap();
    let mut session = Session::for_spec(&oracles, dir, 3);
    assert_eq!(
        session.tlc(TlcMode::Bfs).unwrap().outcome,
        Outcome::Temporal("line 8, col 9 to line 8, col 23 of module Fuzz".into())
    );
    assert_eq!(session.check(Check::Interp).unwrap(), CheckResult::Agree);
}

#[test]
fn temporal_template_specs_parse_and_run_in_tlc() {
    // Verify that `Template::Temporal` generates valid TLA+ modules that TLC parses and runs
    // cleanly across safety (exit 12), liveness (exit 13), pass (exit 0), and evaluation-error
    // (exit 75/76/255) verdicts.
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    let mut saw_pass = false;
    let mut saw_safety = false;
    let mut saw_temporal = false;
    let mut saw_eval_75_or_76 = false;
    let mut saw_eval_255 = false;
    // seed 39 has a finite violation, 60 passes and 155 stutters at the initial state
    for seed in (0..30).chain([39, 60, 155, 161]) {
        let (case, _features) = Case::generate(Template::Temporal, seed);
        let dir = scratch.path().join(format!("temporal-{seed}"));
        case.write(&dir).unwrap();
        let mut s = Session::for_spec(&oracles, &dir, 3);
        let tlc = s.tlc(TlcMode::Bfs).unwrap();
        assert!(
            tlc.outcome.answered(),
            "temporal seed {seed} was not answered by TLC: {tlc:?}"
        );
        if seed == 155 {
            assert_eq!(tlc.outcome, Outcome::Temporal("Prop".into()));
            assert_eq!(
                tlc.stats,
                Some(Stats {
                    generated: 4,
                    distinct: 3,
                    depth: Some(3)
                })
            );
            assert!(!tlc.finite_trace);
        }
        if matches!(seed, 60 | 161) {
            assert_eq!(tlc.outcome, Outcome::Pass);
        }
        if seed == 39 {
            assert_eq!(s.check(Check::Interp).unwrap(), CheckResult::Agree);
            assert_eq!(s.check(Check::Bfs).unwrap(), CheckResult::Agree);
        }
        match tlc.outcome {
            Outcome::Pass => saw_pass = true,
            Outcome::Invariant(_) => saw_safety = true,
            Outcome::Temporal(_) => saw_temporal = true,
            Outcome::EvalError(Some(75 | 76)) => saw_eval_75_or_76 = true,
            Outcome::EvalError(Some(255)) => saw_eval_255 = true,
            _ => {}
        }
    }
    assert!(saw_pass, "temporal template never produced a TLC Pass");
    assert!(
        saw_safety,
        "temporal template never produced a TLC exit-12 safety violation"
    );
    assert!(
        saw_temporal,
        "temporal template never produced a TLC exit-13 temporal violation"
    );
    assert!(
        saw_eval_75_or_76,
        "temporal template never produced a TLC exit-75/76 evaluation error"
    );
    assert!(
        saw_eval_255,
        "temporal template never produced a TLC exit-255 evaluation error"
    );
}

#[test]
fn tlc_oracle_pins_targeted_temporal_phase_and_folding_outcomes() {
    // Pin TLC's exact verdicts, exit codes, and finite trace lengths on the targeted
    // temporal phase, promotion, and constant-folding races so oracle or template regressions
    // cannot hide behind aggregate bucket checks.
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";

    struct PinnedCase {
        name: &'static str,
        module: &'static str,
        outcome: Outcome,
        finite_trace: Option<bool>,
        trace: Option<u64>,
    }

    let cases = [
        PinnedCase {
            name: "labeled_always_stays_liveness_behind_inv",
            module: "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == IF x < 2 THEN x' = x + 1 ELSE x' = x\n\
             Spec == Init /\\ [][Next]_x\n\
             Inv == x # 2\n\
             Prop == L :: [](x # 1)\n",
            outcome: Outcome::Invariant("Inv".into()),
            finite_trace: Some(true),
            trace: Some(3),
        },
        PinnedCase {
            name: "labeled_always_stays_liveness_behind_next_error",
            module: "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == CASE x = 0 -> x' = 1\n\
             Spec == Init /\\ [][Next]_x\n\
             Inv == TRUE\n\
             Prop == L :: [](x # 1)\n",
            outcome: Outcome::EvalError(Some(75)),
            finite_trace: None,
            trace: None,
        },
        PinnedCase {
            name: "always_not_eventually_promotes_to_safety",
            module: "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == IF x < 2 THEN x' = x + 1 ELSE x' = x\n\
             Spec == Init /\\ [][Next]_x\n\
             Inv == TRUE\n\
             Prop == [](~<>(x = 1))\n",
            outcome: Outcome::Invariant("Prop".into()),
            finite_trace: Some(true),
            trace: Some(2),
        },
        PinnedCase {
            name: "unwrapped_not_eventually_also_promotes_to_exit_12",
            module: "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == IF x < 2 THEN x' = x + 1 ELSE x' = x\n\
             Spec == Init /\\ [][Next]_x\n\
             Inv == TRUE\n\
             Prop == ~<>(x = 1)\n",
            outcome: Outcome::Invariant("Prop".into()),
            finite_trace: Some(true),
            trace: Some(2),
        },
        PinnedCase {
            name: "infinitely_often_liveness_violation_is_exit_13_lasso",
            module: "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == IF x < 2 THEN x' = x + 1 ELSE x' = x\n\
             Spec == Init /\\ [][Next]_x\n\
             Inv == TRUE\n\
             Prop == []<>(x = 1)\n",
            outcome: Outcome::Temporal("Prop".into()),
            finite_trace: Some(false),
            trace: None,
        },
        PinnedCase {
            name: "if_undefined_cond_equal_temporal_branches_is_exit_255",
            module: "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = x\n\
             Spec == Init /\\ [][Next]_x\n\
             Inv == TRUE\n\
             Prop == IF <<x>>[2] = 1 THEN <>TRUE ELSE TRUE\n",
            outcome: Outcome::EvalError(Some(255)),
            finite_trace: None,
            trace: None,
        },
        PinnedCase {
            name: "action_property_violation_records_finite_trace",
            module: "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == IF x < 1 THEN x' = 1 ELSE x' = x\n\
             Spec == Init /\\ [][Next]_x\n\
             Inv == TRUE\n\
             Prop == [][x' = x]_x\n",
            outcome: Outcome::Temporal("Prop".into()),
            finite_trace: Some(true),
            trace: Some(2),
        },
    ];

    for c in &cases {
        let dir = scratch.path().join(c.name);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("Fuzz.tla"),
            format!("---- MODULE Fuzz ----\n{}====\n", c.module),
        )
        .unwrap();
        std::fs::write(dir.join("Fuzz.cfg"), cfg).unwrap();
        let mut s = Session::for_spec(&oracles, &dir, 3);
        let tlc = s.tlc(TlcMode::Bfs).unwrap();
        assert_eq!(
            tlc.outcome, c.outcome,
            "{}: unexpected TLC outcome ({tlc:?})",
            c.name
        );
        if let Some(finite) = c.finite_trace {
            assert_eq!(
                tlc.finite_trace, finite,
                "{}: finite_trace mismatch",
                c.name
            );
        }
        if let Some(trace) = c.trace {
            assert_eq!(tlc.trace, Some(trace), "{}: trace length mismatch", c.name);
        }
    }
}

fn with_report(dir: &Path, code: i32) -> Oracles {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use xtask::fuzz::adapter::WarpspecBin;

    let mut oracles = oracles(&dir.join("cache"));
    let script = dir.join("report");
    fs::write(
        &script,
        format!("#!/bin/sh\ncat ../report.json\nexit {code}\n"),
    )
    .unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    // it stands in for the reference too, which the rustc checks run
    oracles.warpspec.reference = script.clone();
    oracles.warpspec.bin = WarpspecBin::resolve(&script).unwrap();
    oracles
}

#[test]
fn dfid_replays_tied_action_violations_on_the_reported_path() {
    use serde_json::json;
    use std::fs;

    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    fs::write(
        dir.join("Fork.tla"),
        r"---- MODULE Fork ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' \in {1, 2} ELSE x' = x + 2
Prop == [][x' < 3]_x
====
",
    )
    .unwrap();
    fs::write(
        dir.join("Fork.cfg"),
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    )
    .unwrap();
    let native = oracles(&dir.join("cache"));
    let mut session = Session::new(&native, dir, "Fork", 5);
    let reference = session.tlc(TlcMode::Dfid(5)).unwrap();
    assert_eq!(reference.outcome, Outcome::Temporal("Prop".into()));
    assert_eq!(reference.trace, Some(3));
    assert_eq!(session.check(Check::Dfid).unwrap(), CheckResult::Agree);

    // both paths end in a violation, but swapping their final states breaks Next
    let reports = with_report(dir, 13);
    for (middle, last, valid) in [
        ("1", "3", true),
        ("2", "4", true),
        ("1", "4", false),
        ("2", "3", false),
    ] {
        let report = json!({
            "result":"violation","exit_code":13,"cpu_backend":"rustc","mode":"dfid","backend":"cpu","threads":1,
            "violation":{"kind":"action","property":"Prop"},
            "trace":[{"action":"Initial predicate","tla":{"x":"0"}},
                     {"action":"Next","tla":{"x":middle}},
                     {"action":"Next","tla":{"x":last}}]
        });
        fs::write(dir.join("report.json"), report.to_string()).unwrap();
        let result = Session::new(&reports, dir, "Fork", 5)
            .check(Check::Dfid)
            .unwrap();
        if valid {
            assert_eq!(result, CheckResult::Agree);
        } else {
            assert!(matches!(result, CheckResult::Mismatch { .. }), "{result:?}");
        }
    }
}

#[test]
fn dfid_replays_the_other_shortest_invariant_failure() {
    use serde_json::json;
    use std::fs;

    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    fs::write(
        dir.join("Fork.tla"),
        r"---- MODULE Fork ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' \in {1, 2} ELSE IF x < 3 THEN x' = x + 2 ELSE UNCHANGED x
Inv == x # 3
Inv2 == x # 4
====
",
    )
    .unwrap();
    fs::write(
        dir.join("Fork.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv Inv2\n",
    )
    .unwrap();
    let oracles = with_report(dir, 12);
    let mut session = Session::new(&oracles, dir, "Fork", 4);
    let reference = session.tlc(TlcMode::Dfid(4)).unwrap();
    assert_eq!(reference.trace, Some(3));
    // force a tie regardless of the branch TLC happened to explore first
    let (name, middle, last) = match reference.outcome {
        Outcome::Invariant(inv) if inv == "Inv" => ("Inv2", "2", "4"),
        Outcome::Invariant(inv) if inv == "Inv2" => ("Inv", "1", "3"),
        other => panic!("unexpected DFID verdict: {other:?}"),
    };
    let report = json!({
        "result":"violation","exit_code":12,"cpu_backend":"rustc","mode":"dfid","backend":"cpu","threads":1,
        "violation":{"kind":"invariant","property":name},
        "trace":[{"action":"Initial predicate","tla":{"x":"0"}},
                 {"action":"Next","tla":{"x":middle}},
                 {"action":"Next","tla":{"x":last}}]
    });
    fs::write(dir.join("report.json"), report.to_string()).unwrap();
    assert_eq!(session.check(Check::Dfid).unwrap(), CheckResult::Agree);
    let found = session.tlc(TlcMode::Continue).unwrap().violations.unwrap();
    assert_eq!(found["Inv"], 3);
    assert_eq!(found["Inv2"], 3);
}

#[test]
fn a_tied_invariant_needs_a_real_path_to_its_own_failure() {
    use serde_json::json;
    use std::fs;

    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    fs::write(
        dir.join("Fork.tla"),
        r"---- MODULE Fork ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in {1, 2}
First == x # 1
Second == x # 2
====
",
    )
    .unwrap();
    fs::write(
        dir.join("Fork.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT First Second\n",
    )
    .unwrap();
    let mut oracles = with_report(dir, 12);
    let report = |x| {
        json!({
            "result":"violation","exit_code":12,"cpu_backend":"rustc","mode":"exhaustive","backend":"cpu","threads":1,
            "violation":{"kind":"invariant","property":"Second"},
            "trace":[{"action":"Initial predicate","tla":{"x":"0"}},{"action":"Next","tla":{"x":x}}]
        })
    };
    let write = |x| fs::write(dir.join("report.json"), report(x).to_string()).unwrap();
    write("2");
    let mut session = Session::new(&oracles, dir, "Fork", 3);
    assert_eq!(
        session.tlc(TlcMode::Bfs).unwrap().outcome,
        Outcome::Invariant("First".into())
    );
    assert_eq!(session.check(Check::Bfs).unwrap(), CheckResult::Agree);
    drop(session);
    write("3");
    assert!(matches!(
        Session::new(&oracles, dir, "Fork", 3)
            .check(Check::Bfs)
            .unwrap(),
        CheckResult::Mismatch { .. }
    ));
    write("2");
    oracles.tlc.java = dir.join("missing-java");
    assert_eq!(
        Session::new(&oracles, dir, "Fork", 3)
            .ws(WsMode::Bfs)
            .unwrap()
            .outcome,
        Outcome::Invariant("Second".into())
    );

    oracles.tlc.java = "java".into();
    let spec = fs::read_to_string(dir.join("Fork.tla")).unwrap();
    fs::write(
        dir.join("Fork.tla"),
        spec.replace("== x # 1", "== [](x # 1)")
            .replace("== x # 2", "== [](x # 2)"),
    )
    .unwrap();
    fs::write(
        dir.join("Fork.cfg"),
        "INIT Init\nNEXT Next\nPROPERTY First Second\n",
    )
    .unwrap();
    for (x, valid) in [("2", true), ("3", false)] {
        let mut prefix = report(x);
        prefix["violation"]["kind"] = json!("safety_temporal");
        fs::write(dir.join("report.json"), prefix.to_string()).unwrap();
        let result = Session::new(&oracles, dir, "Fork", 3)
            .check(Check::Bfs)
            .unwrap();
        if valid {
            assert_eq!(result, CheckResult::Agree);
        } else {
            assert!(matches!(result, CheckResult::Mismatch { .. }));
        }
    }
}

#[test]
fn a_property_tlc_lists_beside_another_needs_its_own_finite_violation() {
    use serde_json::json;
    use std::fs;

    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    // TLC lists each property that fails when `x = 0` repeats forever, but the state itself
    // refutes only the one that folds to FALSE
    fs::write(
        dir.join("Fuzz.tla"),
        r"---- MODULE Fuzz ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Folded == IF TRUE THEN FALSE ELSE <>(x = 1)
Eventually == <>(x = 1)
Other == <><<x' = x + 1>>_x
====
",
    )
    .unwrap();
    let configure = |properties: &str| {
        fs::write(
            dir.join("Fuzz.cfg"),
            format!("SPECIFICATION Spec\nPROPERTY {properties}\nCHECK_DEADLOCK FALSE\n"),
        )
        .unwrap();
    };
    let start = json!({"action":"Initial predicate","tla":{"x":"0"}});
    let finite = |property: &str| {
        json!({
            "result":"violation","exit_code":12,"cpu_backend":"rustc","mode":"exhaustive","backend":"cpu","threads":1,
            "violation":{"kind":"safety_temporal","property":property},
            "trace":[start],
            "stats":{"generated":2,"distinct":2,"depth":2}
        })
    };
    let oracles = with_report(dir, 12);
    let compare = |report: &serde_json::Value| {
        fs::write(dir.join("report.json"), report.to_string()).unwrap();
        let mut session = Session::new(&oracles, dir, "Fuzz", 3);
        let reference = session.tlc(TlcMode::Bfs).unwrap();
        (reference, session.check(Check::Bfs).unwrap())
    };
    for (listed, bogus, why) in [
        ("Folded Eventually", "Eventually", "TLC needs a cycle"),
        ("Eventually Folded", "Eventually", "TLC needs a cycle"),
        (
            "Folded Other",
            "Other",
            "Temporal formulas containing actions",
        ),
        (
            "Other Folded",
            "Other",
            "Temporal formulas containing actions",
        ),
    ] {
        configure(listed);
        let (reference, result) = compare(&finite("Folded"));
        assert_eq!(reference.outcome, Outcome::Invariant(String::new()));
        assert!(reference.one_of.iter().any(|name| name == bogus));
        assert_eq!((reference.trace, reference.finite_trace), (Some(1), true));
        assert_eq!(result, CheckResult::Agree, "{listed}");
        let (_, CheckResult::Mismatch { mismatches }) = compare(&finite(bogus)) else {
            panic!("{listed}: a finite violation of {bogus} was accepted");
        };
        assert_eq!(mismatches.len(), 1, "{mismatches:?}");
        assert_eq!(mismatches[0].field, Field::Trace);
        assert!(mismatches[0].warpspec.contains(why), "{mismatches:?}");
    }

    // the same state is a counterexample of `Eventually` only as a cycle
    configure("Eventually");
    assert!(matches!(
        compare(&finite("Eventually")).1,
        CheckResult::Mismatch { .. }
    ));
    let oracles = with_report(dir, 13);
    let mut session = Session::new(&oracles, dir, "Fuzz", 3);
    let reference = session.tlc(TlcMode::Bfs).unwrap();
    assert_eq!(reference.outcome, Outcome::Temporal("Eventually".into()));
    assert!(!reference.finite_trace);
    let mut lasso = json!({
        "result":"violation","exit_code":13,"cpu_backend":"rustc","mode":"exhaustive","backend":"cpu","threads":1,
        "violation":{"kind":"temporal","property":"Eventually"},
        "stats":reference.stats.unwrap(),
        "lasso_trace":{
            "stem":[],"cycle":[start],"back_to":{"action":"Stuttering","state":1}
        }
    });
    fs::write(dir.join("report.json"), lasso.to_string()).unwrap();
    assert_eq!(session.check(Check::Bfs).unwrap(), CheckResult::Agree);
    lasso["lasso_trace"] = serde_json::Value::Null;
    lasso["trace"] = json!([start]);
    fs::write(dir.join("report.json"), lasso.to_string()).unwrap();
    assert!(matches!(
        Session::new(&oracles, dir, "Fuzz", 3)
            .check(Check::Bfs)
            .unwrap(),
        CheckResult::Mismatch { .. }
    ));
}

#[test]
fn a_finite_violation_is_judged_on_the_values_tlc_built() {
    use serde_json::json;
    use std::fs;

    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    // `2..2` equals `{2}`, so TLC prints one state, and only the model's own step rebuilds it as a
    // range, which prints differently
    fs::write(
        dir.join("Form.tla"),
        r#"---- MODULE Form ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = {2}
Next == x' = 2..2
View == x
Prop == [][](ToString(x) = "{2}")
Taut == TRUE
====
"#,
    )
    .unwrap();
    let oracles = with_report(dir, 12);
    for properties in ["Prop", "Prop Taut", "Taut Prop"] {
        for view in ["", "VIEW View\n"] {
            fs::write(
                dir.join("Form.cfg"),
                format!("INIT Init\nNEXT Next\nPROPERTY {properties}\n{view}"),
            )
            .unwrap();
            for (property, value, agrees) in [
                ("Prop", "{2}", true),
                ("Prop", "{3}", false),
                ("Taut", "{2}", false),
            ] {
                let report = json!({
                    "result":"violation","exit_code":12,"cpu_backend":"rustc","mode":"exhaustive","backend":"cpu","threads":1,
                    "violation":{"kind":"safety_temporal","property":property},
                    "trace":[{"action":"Initial predicate","tla":{"x":value}}]
                });
                fs::write(dir.join("report.json"), report.to_string()).unwrap();
                let result = Session::new(&oracles, dir, "Form", 3)
                    .check(Check::Bfs)
                    .unwrap();
                let context = format!("{properties} {view}: {property} at {value}: {result:?}");
                if agrees {
                    assert_eq!(result, CheckResult::Agree, "{context}");
                } else {
                    assert!(matches!(result, CheckResult::Mismatch { .. }), "{context}");
                }
            }
        }
    }
}

#[test]
fn temporal_comparison_requires_a_fair_closed_cycle() {
    use serde_json::{Value, json};
    use std::fs;

    let scratch = tempfile::tempdir().unwrap();
    let dir = scratch.path();
    fs::write(
        dir.join("Flip.tla"),
        r"---- MODULE Flip ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <>(x = 2)
====
",
    )
    .unwrap();
    fs::write(dir.join("Flip.cfg"), "SPECIFICATION Spec\nPROPERTY Live\n").unwrap();
    let oracles = with_report(dir, 13);
    let reference = Session::new(&oracles, dir, "Flip", 3)
        .tlc(TlcMode::Bfs)
        .unwrap();
    assert_eq!(reference.outcome, Outcome::Temporal("Live".into()));
    let report = json!({
        "result":"violation", "exit_code":13, "cpu_backend":"rustc","mode":"exhaustive","backend":"cpu","threads":1,
        "violation":{"kind":"temporal","property":"Live"},
        "stats":reference.stats.unwrap(),
        "lasso_trace":{"stem":[],"cycle":[
            {"action":"Initial predicate","tla":{"x":"0"}},
            {"action":"Next","tla":{"x":"1"}}
        ],"back_to":{"action":"Next","state":1}}
    });
    let check = |report: &Value| {
        fs::write(dir.join("report.json"), report.to_string()).unwrap();
        Session::new(&oracles, dir, "Flip", 3)
            .check(Check::Bfs)
            .unwrap()
    };
    assert_eq!(check(&report), CheckResult::Agree);
    for (path, value) in [
        ("/lasso_trace", Value::Null),
        ("/lasso_trace/cycle", json!([])),
        ("/lasso_trace/back_to/state", json!(2)),
        (
            "/lasso_trace",
            json!({"stem":[],"cycle":[report["lasso_trace"]["cycle"][0]],
            "back_to":{"action":"Stuttering","state":1}}),
        ),
    ] {
        let mut broken = report.clone();
        *broken.pointer_mut(path).unwrap() = value;
        assert!(
            matches!(check(&broken), CheckResult::Mismatch { .. }),
            "{broken}"
        );
    }
}
