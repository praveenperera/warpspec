//! `fuzz diff` end to end: TLC (`java` and `tla2tools.jar`, from `TLA2TOOLS_JAR` or
//! `tools/`) and a release warpspec, on specs whose answers are known. Like trace_validate.rs
//! it needs java, so PR CI leaves it out and the nightly FuzzTLA workflow runs it

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

use xtask::fuzz::diff::{self, Case, Check, CheckResult, Oracles, Session};
use xtask::fuzz::minimize;
use xtask::fuzz::oracle::{CpuBackend, Outcome, Stats, TlcMode, WsMode};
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
    diff::oracles(
        &root(),
        Some(&warpspec()),
        jar.as_deref(),
        Path::new("java"),
        cache.to_path_buf(),
        300,
    )
    .unwrap_or_else(|e| panic!("{e}; set TLA2TOOLS_JAR to a tla2tools.jar"))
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
    for check in Check::all() {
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
    let oracles = oracles(&scratch.path().join("cache"));
    for t in Template::ADVERSARIAL {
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
            assert!(
                !matches!(bfs, CheckResult::Mismatch { .. }),
                "{} seed {seed}: {bfs:?}",
                t.label()
            );
            if bfs != CheckResult::Agree {
                continue;
            }
            for check in [Check::Spill, Check::Jit] {
                assert_eq!(
                    s.check(check).unwrap(),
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
