//! `fuzz diff` end to end: TLC (`java` and `tla2tools.jar`, from `TLA2TOOLS_JAR` or
//! `tools/`) and a release warpspec, on specs whose answers are known. Like trace_validate.rs
//! it needs java, so PR CI leaves it out and the nightly FuzzTLA workflow runs it

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

use xtask::fuzz::diff::coverage::Terminal;
use xtask::fuzz::diff::{self, Case, Check, CheckResult, Oracles, Session};
use xtask::fuzz::minimize;
use xtask::fuzz::oracle::{CpuBackend, Outcome, Stats, TlcMode, Walk, WsMode};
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

/// A release warpspec from this checkout, or `$WARPSPEC_BIN`
fn warpspec() -> PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        if let Some(bin) = std::env::var_os("WARPSPEC_BIN") {
            return PathBuf::from(bin);
        }
        let target = xtask::util::cache_dir().unwrap().join("target-fuzz");
        let status = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
            .args(["build", "--release", "--quiet", "-p", "warpspec"])
            .arg("--manifest-path")
            .arg(root().join("Cargo.toml"))
            .env("CARGO_TARGET_DIR", &target)
            .status()
            .expect("run cargo build for warpspec");
        assert!(status.success(), "building warpspec failed");
        target.join("release/warpspec")
    })
    .clone()
}

fn oracles(cache: &Path) -> Oracles {
    let jar = std::env::var_os("TLA2TOOLS_JAR").map(PathBuf::from);
    let mut oracles = diff::oracles(
        &root(),
        Some(&warpspec()),
        jar.as_deref(),
        Path::new("java"),
        cache.to_path_buf(),
        300,
    )
    .unwrap_or_else(|e| panic!("{e}; set TLA2TOOLS_JAR to a tla2tools.jar"));
    oracles.tlc.cache = xtask::tlc_cache::TlcCache::new(xtask::tlc_cache::CacheSettings::Store {
        dir: cache.join("tlc"),
        reads: xtask::tlc_cache::Reads::Use,
    });
    oracles
}

#[test]
fn every_mode_agrees_with_tlc_on_the_feature_spec() {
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
    assert_eq!(session.ws(WsMode::Bfs).unwrap().stats, tlc.stats);
    // the JIT checks the states the constraints prune, as TLC does, so every check agrees
    for check in Template::Random.default_checks() {
        assert_eq!(
            session.check(check).unwrap(),
            CheckResult::Agree,
            "{}",
            check.label()
        );
    }
    // the reference runs on the rustc runner and the zero-rustc check on its own backend, so
    // no backend is compared with itself
    assert_eq!(
        session.ws(WsMode::Bfs).unwrap().backend.as_deref(),
        Some("rustc")
    );
    let b = CpuBackend::Jit;
    assert_eq!(
        session.ws(WsMode::Backend(b)).unwrap().backend.as_deref(),
        Some(b.name())
    );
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
    for check in [Check::Bfs, Check::Jit, Check::Threads] {
        assert_eq!(
            session.check(check).unwrap(),
            CheckResult::Agree,
            "{check:?}"
        );
    }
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
        session.ws(WsMode::Bfs).unwrap().outcome,
        Outcome::Invariant("Inv1".into())
    );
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
fn every_template_agrees_with_tlc_through_the_differential_checks() {
    // each adversarial family's first two specs that TLC answers and that order their model
    // values by text, as warpspec does (tests/cross_product.rs's tlc_value_order holds the
    // rest), under TLC and warpspec's exact, spilling and JIT searches
    let scratch = tempfile::tempdir().unwrap();
    let mut oracles = oracles(&scratch.path().join("cache"));
    // use the same pinned overrides as the campaign even with a standalone TLC jar
    oracles.tlc.community = Some(xtask::verify::suites::community_jar(&root()).unwrap());
    for t in Template::ADVERSARIAL {
        // temporal cases and seeded walks have their own oracle tests below
        if matches!(t, Template::Temporal | Template::SimulationOrder) {
            continue;
        }
        let mut agreed = 0;
        for seed in 0..20 {
            let (case, features) = Case::generate(t, seed);
            if features.contains(&"unordered_names") {
                continue;
            }
            let dir = scratch.path().join(format!("{}-{seed}", t.label()));
            case.write(&dir).unwrap();
            let mut s = Session::for_spec(&oracles, &dir, 3);
            let bfs = s.check(Check::Bfs).unwrap();
            if t == Template::ModuleOverrides && seed == 0 {
                let run = s.tlc(TlcMode::Bfs).unwrap();
                assert_eq!(run.outcome, Outcome::Pass);
                assert_eq!(
                    run.stats,
                    Some(Stats {
                        generated: 2,
                        distinct: 1,
                        depth: Some(1)
                    })
                );
                assert_eq!(bfs, CheckResult::Agree);
            }
            assert!(
                !matches!(bfs, CheckResult::Mismatch { .. }),
                "{} seed {seed}: {bfs:?}",
                t.label()
            );
            if bfs != CheckResult::Agree {
                continue;
            }
            // `--compact` and `--spill` refuse any cfg with a VIEW before they run
            let view = features.iter().any(|f| f.starts_with("view"));
            let checks = match t {
                Template::ContinuedDeadlock
                | Template::StatementCache
                | Template::CommunityIo
                | Template::MixedFailures => t.default_checks(),
                _ => vec![Check::Spill, Check::Jit],
            };
            for check in checks {
                if t.skip_reason(check).is_some() || (view && check == Check::Spill) {
                    continue;
                }
                let result = s.check(check).unwrap();
                if check == Check::ContinueTlc
                    && (features.contains(&"action_property")
                        || features.contains(&"postcondition"))
                {
                    assert_eq!(result.terminal(), Terminal::Unsupported, "{result:?}");
                    continue;
                }
                assert_eq!(
                    result,
                    CheckResult::Agree,
                    "{} seed {seed} {}",
                    t.label(),
                    check.label()
                );
            }
            agreed += 1;
            if agreed == 2 {
                break;
            }
        }
        assert_eq!(agreed, 2, "{}: too few specs TLC answers", t.label());
    }
}

#[test]
fn seeded_walks_compare_counterexamples_and_distinguish_stops() {
    let scratch = tempfile::tempdir().unwrap();
    let oracles = oracles(&scratch.path().join("cache"));
    for (index, feature, expected) in [
        (0, "live_deadlock", Terminal::Matched),
        (1, "random_element", Terminal::Unsupported),
        (2, "successor_order", Terminal::Matched),
        (6, "ordered_trace", Terminal::Matched),
        (8, "walk_deadlock", Terminal::Matched),
        (11, "bounded_walk", Terminal::Matched),
    ] {
        let (case, features) = Case::generate(
            Template::SimulationOrder,
            xtask::fuzz::spec::spec_seed(17, index),
        );
        assert_eq!(features, [feature]);
        case.write(scratch.path()).unwrap();
        let mut session = Session::for_spec(&oracles, scratch.path(), 3);
        for check in Template::SimulationOrder.default_checks() {
            let result = session.check(check).unwrap();
            let expected = if feature == "successor_order" && check == Check::Generate {
                Terminal::Refused
            } else {
                expected
            };
            assert_eq!(
                result.terminal(),
                expected,
                "{check:?} {feature}: {result:?}"
            );
        }
        if feature == "successor_order" {
            for run in [
                session.tlc(TlcMode::Walk(Walk::Simulate)).unwrap(),
                session.ws(WsMode::Walk(Walk::Simulate)).unwrap(),
            ] {
                assert_eq!(run.outcome, Outcome::Invariant("Second".into()));
                assert_eq!(run.states, ["x = 0\n", "x = 55\n"]);
                assert_eq!(run.generated, Some(2));
            }
        }
        if feature == "ordered_trace" {
            let run = session.tlc(TlcMode::Walk(Walk::Simulate)).unwrap();
            assert_eq!(run.outcome, Outcome::Invariant("First".into()));
            assert_eq!(run.states.len(), 3);
            assert_eq!(run.generated, Some(3));
        }
    }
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
    // seed 39 is a finite temporal violation and seed 60 passes
    for seed in (0..30).chain([39, 60]) {
        let (case, _features) = Case::generate(Template::Temporal, seed);
        let dir = scratch.path().join(format!("temporal-{seed}"));
        case.write(&dir).unwrap();
        let mut s = Session::for_spec(&oracles, &dir, 3);
        let tlc = s.tlc(TlcMode::Bfs).unwrap();
        assert!(
            tlc.outcome.answered(),
            "temporal seed {seed} was not answered by TLC: {tlc:?}"
        );
        if seed == 39 {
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
    oracles.warpspec.bin = WarpspecBin::resolve(&script).unwrap();
    oracles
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
            "result":"violation","exit_code":12,"cpu_backend":"rustc",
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
        "result":"violation", "exit_code":13, "cpu_backend":"rustc",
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
