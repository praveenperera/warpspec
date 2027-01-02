//! `cargo xtask fuzz promoted`: generate models over sets and functions TLC keeps unbuilt,
//! evaluate each expression in the first state, a later state, an action or an initial
//! predicate, and compare five uncached engines with TLC on exit code, counts, violated
//! name, trace length and last state

pub mod generate;
pub mod model;

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use clap::Args;
use color_eyre::eyre::{Context, Result, eyre};
use rayon::prelude::*;
use serde::Serialize;
use serde_json::json;

use super::diff::{self, Check, CheckResult, Field, Mismatch, Oracles, Session, Signature};
use super::minimize;
use super::oracle::{Engine, Outcome, Run, TlcMode, Unanswered, WsMode};
use super::spec::{MODULE, spec_seed};
use crate::util;
use generate::{Family, Weights};
use model::Model;

/// The share of models, in percent, above which one TLC exit makes the spread too narrow
const MAX_SHARE: u64 = 70;

/// `cargo xtask fuzz promoted`
#[derive(Debug, Args)]
pub struct PromotedArgs {
    #[arg(long, default_value_t = 6000)]
    pub count: u64,
    #[arg(long, default_value_t = 1)]
    pub seed: u64,
    #[arg(long, value_enum, default_value_t = Family::Broad)]
    pub family: Family,
    #[arg(long, default_value_t = 0)]
    pub first: u64,
    /// Check only these model indexes (repeatable)
    #[arg(long, value_delimiter = ',')]
    pub only: Vec<u64>,
    #[arg(long, default_value_t = 4)]
    pub jobs: usize,
    #[arg(long)]
    pub out: PathBuf,
    #[arg(long, env = "WARPSPEC_BIN")]
    pub warpspec: Option<PathBuf>,
    #[arg(long, env = "TLA2TOOLS_JAR")]
    pub tla2tools: Option<PathBuf>,
    #[arg(long, env = "JAVA", default_value = "java")]
    pub java: PathBuf,
    /// The limit on one check, in seconds
    #[arg(long, default_value_t = 20)]
    pub timeout: u64,
    /// Predicate evaluations the minimizer may spend on each wrong answer
    #[arg(long, default_value_t = 300)]
    pub minimize_budget: usize,
    #[arg(long, default_value_t = 10)]
    pub minimize_timeout: u64,
    /// Run TLC alone, to see the spread of its exits
    #[arg(long)]
    pub tlc_only: bool,
    /// Percent of bodies that raise
    #[arg(long)]
    pub raise: Option<u64>,
    /// Percent of operands of mixed kinds
    #[arg(long)]
    pub mixed: Option<u64>,
    /// Percent of infinite sets
    #[arg(long)]
    pub infinite: Option<u64>,
    /// Percent of keys outside the domain
    #[arg(long)]
    pub outside: Option<u64>,
    /// Percent of empty sets
    #[arg(long)]
    pub empty: Option<u64>,
    /// Percent of negated results
    #[arg(long)]
    pub negate: Option<u64>,
}

impl PromotedArgs {
    fn weights(&self) -> Weights {
        let d = Weights::default();
        Weights {
            raise: self.raise.unwrap_or(d.raise),
            mixed: self.mixed.unwrap_or(d.mixed),
            infinite: self.infinite.unwrap_or(d.infinite),
            outside: self.outside.unwrap_or(d.outside),
            empty: self.empty.unwrap_or(d.empty),
            negate: self.negate.unwrap_or(d.negate),
        }
    }
}

/// What one run showed
#[derive(Clone, Debug, Serialize)]
struct Seen {
    outcome: Outcome,
    exit: Option<i32>,
    generated: Option<u64>,
    distinct: Option<u64>,
    trace: usize,
    last: Option<String>,
    backend: Option<String>,
    detail: String,
}

impl Seen {
    fn of(run: &Run) -> Self {
        Self {
            outcome: run.outcome.clone(),
            exit: run.exit,
            generated: run.stats.map(|s| s.generated),
            distinct: run.stats.map(|s| s.distinct),
            trace: run.evidence.trace_len(),
            last: run.evidence.last_state(),
            backend: run.backend.clone(),
            detail: run.detail.chars().take(300).collect(),
        }
    }

    fn comment(&self) -> String {
        let n = |v: Option<u64>| v.map_or("none".into(), |v| v.to_string());
        format!(
            "TLC exit {}, generated {}, distinct {}",
            self.exit.map_or("none".into(), |e| e.to_string()),
            n(self.generated),
            n(self.distinct)
        )
    }
}

/// How one engine did on one model
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Class {
    Agree,
    Wrong,
    Stop,
    Timeout,
    /// The engine crashed or gave a report that contradicts itself
    Fault,
    NoReference,
}

fn class(result: &CheckResult, ws: &Run) -> Class {
    match (&ws.outcome, result) {
        (Outcome::Unanswered(Unanswered::Timeout), _) => Class::Timeout,
        (Outcome::Unanswered(_), _) => Class::Stop,
        (_, CheckResult::Agree) => Class::Agree,
        (_, CheckResult::Mismatch { mismatches })
            if mismatches.iter().any(|m| m.field == Field::Fault) =>
        {
            Class::Fault
        }
        (_, CheckResult::Mismatch { .. }) => Class::Wrong,
        (_, CheckResult::Unanswered { .. } | CheckResult::Skipped { .. }) => Class::NoReference,
    }
}

#[derive(Clone, Debug, Serialize)]
struct Answer {
    engine: &'static str,
    class: Class,
    seen: Seen,
    mismatches: Vec<Mismatch>,
}

#[derive(Clone, Debug, Serialize)]
struct Record {
    index: u64,
    module: String,
    features: Vec<&'static str>,
    tlc: Seen,
    answers: Vec<Answer>,
    reduced: Vec<String>,
}

fn write(dir: &Path, m: &Model) -> Result<()> {
    diff::write_case(dir, MODULE, &m.module(MODULE, None), &m.cfg())
}

fn session<'a>(o: &'a Oracles, dir: &Path) -> Session<'a> {
    Session::new(o, dir, MODULE, 0)
}

fn keeps(o: &Oracles, dir: &Path, m: &Model, first: &Mismatch) -> Result<bool> {
    let sig = &first.signature();
    write(dir, m)?;
    let mut s = session(o, dir);
    // the engine is cheaper than TLC, so a candidate it stops on or answers otherwise ends here
    let ws = s.ws(WsMode::Exact(
        sig.check.engine().ok_or_else(|| eyre!("not exact"))?,
    ))?;
    if ws.outcome.label() != first.warpspec_kind
        || sig
            .eval_codes
            .is_some_and(|(_, code)| code != ws.outcome.eval_code())
    {
        return Ok(false);
    }
    // a smaller model keeps both kinds of outcome, so it stays about the same failure
    Ok(
        matches!(s.check(sig.check)?, CheckResult::Mismatch { mismatches }
        if mismatches.iter().any(|m| m.signature() == *sig
            && m.reference_kind == first.reference_kind
            && m.warpspec_kind == first.warpspec_kind)),
    )
}

fn run_one(a: &PromotedArgs, o: &Oracles, out: &Path, index: u64) -> Result<Record> {
    let model = generate::generate_in(a.family, spec_seed(a.seed, index), index, a.weights());
    let dir = out.join("work").join(index.to_string());
    write(&dir, &model)?;
    let mut s = session(o, &dir);
    let tlc = Seen::of(&s.tlc(TlcMode::Bfs)?);
    let mut answers = Vec::new();
    if !a.tlc_only {
        for engine in Engine::ALL {
            let result = s.check(Check::exact(engine))?;
            let ws = s.ws(WsMode::Exact(engine))?;
            answers.push(Answer {
                engine: engine.label(),
                class: class(&result, &ws),
                seen: Seen::of(&ws),
                mismatches: match result {
                    CheckResult::Mismatch { mismatches } => mismatches,
                    _ => Vec::new(),
                },
            });
        }
    }
    drop(s);
    let mut reduced = Vec::new();
    let mut done: Vec<Signature> = Vec::new();
    // reduce on a deterministic engine first; the same failure on another engine adds nothing
    let mut order: Vec<&Answer> = answers
        .iter()
        .filter(|r| matches!(r.class, Class::Wrong | Class::Fault))
        .collect();
    order.sort_by_key(|r| {
        [
            Engine::Jit,
            Engine::Interp,
            Engine::JitCompact,
            Engine::Promoted,
            Engine::Auto,
        ]
        .iter()
        .position(|e| e.label() == r.engine)
    });
    for r in order {
        let Some(m) = r.mismatches.first() else {
            continue;
        };
        let sig = m.signature();
        let same = Signature {
            check: Check::ExactJit,
            ..sig.clone()
        };
        if done.contains(&same) {
            continue;
        }
        done.push(same);
        let name = match a.family {
            Family::Broad => format!("M{}_{index}", a.seed),
            Family::Tangled => format!("G{}_{index}", a.seed),
        };
        let name = if reduced.is_empty() {
            name
        } else {
            format!("{name}_{}", reduced.len())
        };
        let target = out.join("reduced").join(&name);
        let quick = o.with_timeout(Duration::from_secs(a.minimize_timeout));
        let mut n = 0;
        let min = minimize::minimize(model.clone(), a.minimize_budget, |c| {
            n += 1;
            let d = dir.join(format!("min-{n}"));
            let k = keeps(&quick, &d, c, m);
            let _ = fs::remove_dir_all(&d);
            k
        })?;
        let replay = dir.join("replay");
        let kept = keeps(o, &replay, &min.value, m)?;
        let published = if kept { &min.value } else { &model };
        let again = dir.join("again");
        write(&again, published)?;
        let mut s2 = session(o, &again);
        let t2 = Seen::of(&s2.tlc(TlcMode::Bfs)?);
        let mut all = BTreeMap::new();
        for engine in Engine::ALL {
            let result = s2.check(Check::exact(engine))?;
            let ws = s2.ws(WsMode::Exact(engine))?;
            all.insert(
                engine.label(),
                json!({ "class": class(&result, &ws), "seen": Seen::of(&ws), "result": result }),
            );
        }
        diff::write_case(
            &target,
            &name,
            &published.module(&name, Some(&t2.comment())),
            &published.cfg(),
        )?;
        write(&target.join("original"), &model)?;
        let repro = json!({
            "seed": a.seed, "index": index, "mismatch": m, "features": model.features,
            "kept": kept, "tests": min.tests, "steps": min.steps, "exhausted": min.exhausted,
            "tlc": t2, "answers": all,
        });
        fs::write(
            target.join("repro.json"),
            serde_json::to_string_pretty(&repro)?,
        )?;
        reduced.push(name);
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(Record {
        index,
        module: model.module(MODULE, None),
        features: model.features.into_iter().collect(),
        tlc,
        answers,
        reduced,
    })
}

fn bump(map: &mut BTreeMap<String, u64>, key: impl Into<String>) {
    *map.entry(key.into()).or_default() += 1;
}

fn summarize(a: &PromotedArgs, records: &[Record], secs: f64) -> (serde_json::Value, bool) {
    let mut exits = BTreeMap::new();
    let mut features = BTreeMap::new();
    let mut engines: BTreeMap<&str, BTreeMap<String, u64>> = BTreeMap::new();
    let mut backends: BTreeMap<&str, BTreeMap<String, u64>> = BTreeMap::new();
    let mut stops: BTreeMap<&str, BTreeMap<String, u64>> = BTreeMap::new();
    let mut lost = Vec::new();
    let mut wrong = Vec::new();
    for r in records {
        let exit = match (&r.tlc.outcome, r.tlc.exit) {
            (Outcome::Unanswered(u), e) => format!(
                "{} ({})",
                Outcome::Unanswered(*u).label(),
                e.map_or("none".into(), |e| e.to_string())
            ),
            (_, e) => e.map_or("none".into(), |e| e.to_string()),
        };
        bump(&mut exits, exit);
        for f in &r.features {
            bump(&mut features, *f);
        }
        let interp_agrees = r
            .answers
            .iter()
            .any(|x| x.engine == Engine::Interp.label() && x.class == Class::Agree);
        for x in &r.answers {
            let c = serde_json::to_value(x.class).unwrap_or_default();
            bump(
                engines.entry(x.engine).or_default(),
                c.as_str().unwrap_or("?"),
            );
            bump(
                backends.entry(x.engine).or_default(),
                x.seen.backend.clone().unwrap_or("none".into()),
            );
            if x.class == Class::Stop {
                let msg: String = x.seen.detail.chars().take(160).collect();
                bump(stops.entry(x.engine).or_default(), msg);
                if interp_agrees
                    && [Engine::Auto, Engine::Promoted]
                        .iter()
                        .any(|e| e.label() == x.engine)
                {
                    lost.push(
                        json!({ "index": r.index, "engine": x.engine, "detail": x.seen.detail }),
                    );
                }
            }
        }
        if !r.reduced.is_empty() {
            wrong.push(json!({ "index": r.index, "reduced": r.reduced }));
        }
    }
    let narrow: Vec<String> = exits
        .iter()
        .filter(|(_, n)| **n * 100 > MAX_SHARE * records.len() as u64)
        .map(|(e, _)| e.clone())
        .collect();
    let ok = wrong.is_empty() && narrow.is_empty();
    (
        json!({
            "seed": a.seed, "models": records.len(), "seconds": secs.round(),
            "tlc_exits": exits, "exits_over_70_percent": narrow,
            "engines": engines, "backends": backends, "stops": stops,
            "default_stops_where_interp_agrees": lost, "wrong": wrong, "features": features,
        }),
        ok,
    )
}

pub fn run(root: &Path, a: &PromotedArgs) -> Result<bool> {
    let started = Instant::now();
    let out = util::absolute(&a.out)?;
    fs::create_dir_all(&out)?;
    let o = diff::oracles(
        root,
        a.warpspec.as_deref(),
        a.tla2tools.as_deref(),
        &a.java,
        out.join("cache"),
        a.timeout,
    )?;
    let indexes: Vec<u64> = if a.only.is_empty() {
        (a.first..a.first + a.count).collect()
    } else {
        a.only.clone()
    };
    let log = Mutex::new((fs::File::create(out.join("models.jsonl"))?, 0usize));
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(a.jobs.max(1))
        .build()?;
    let records = pool.install(|| {
        indexes
            .par_iter()
            .map(|&i| {
                let r = run_one(a, &o, &out, i).wrap_err_with(|| format!("model {i}"))?;
                let mut l = log.lock().map_err(|_| eyre!("log lock"))?;
                writeln!(l.0, "{}", serde_json::to_string(&r)?)?;
                l.1 += 1;
                if !r.reduced.is_empty() || l.1 % 100 == 0 {
                    util::say(&format!(
                        "[{}/{}] model {i} {}",
                        l.1,
                        indexes.len(),
                        r.reduced.join(" ")
                    ));
                }
                Ok(r)
            })
            .collect::<Result<Vec<_>>>()
    })?;
    let _ = fs::remove_dir_all(out.join("work"));
    let (summary, ok) = summarize(a, &records, started.elapsed().as_secs_f64());
    fs::write(
        out.join("summary.json"),
        serde_json::to_string_pretty(&summary)? + "\n",
    )?;
    util::say(&format!(
        "fuzz promoted: TLC exits {}; engines {}",
        summary["tlc_exits"], summary["engines"]
    ));
    Ok(ok)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fuzz::minimize::Shrink;
    use crate::fuzz::oracle::{CpuBackend, CreatedModels, Warpspec, parse_tlc, parse_warpspec};
    use std::collections::BTreeSet;

    fn models(n: u64) -> Vec<Model> {
        (0..n)
            .map(|i| generate::generate(spec_seed(7, i), i, Weights::default()))
            .collect()
    }

    #[test]
    fn models_are_fixed_by_seed_and_cover_every_form() {
        let all = models(3000);
        assert_eq!(
            all[11],
            generate::generate(spec_seed(7, 11), 11, Weights::default())
        );
        let seen: BTreeSet<&str> = all
            .iter()
            .flat_map(|m| m.features.iter().copied())
            .collect();
        for want in [
            "first-state",
            "later-state",
            "action-guard",
            "action-assign",
            "action-walk",
            "init",
            "initial-property",
            "SUBSET",
            "UNION",
            "cup",
            "cap",
            "minus",
            "filter",
            "map",
            "function-set",
            "record-set",
            "product",
            "interval",
            "Nat",
            "Seq",
            "STRING",
            "empty",
            "mixed",
            "raises",
            "function",
            "nested-function",
            "apply",
            "compare-function",
            "EXCEPT",
            "key-inside",
            "key-outside",
            "in-IF",
            "in-LET",
            "in-tuple",
            "in-record",
            "IsFiniteSet",
            "Cardinality",
            "DOMAIN",
            "in",
            "subseteq",
            "equal",
            "CHOOSE",
            "quantifier",
            "TLCEval",
            "ToString",
            "Permutations",
            "Len",
            "Append",
            "IsABag",
            "BagToSet",
            "SetToBag",
            "BagIn",
            "EmptyBag",
            "bag-sum",
            "bag-diff",
            "BagUnion",
            "sqsubseteq",
            "SubBag",
            "BagOfAll",
            "BagCardinality",
            "CopiesIn",
            "reads-state",
            "constant",
        ] {
            assert!(seen.contains(want), "no model has {want}");
        }
    }

    #[test]
    fn tangled_models_cover_every_place() {
        let seen: BTreeSet<&str> = (0..400)
            .flat_map(|i| {
                generate::generate_in(Family::Tangled, spec_seed(7, i), i, Weights::default())
                    .features
            })
            .collect();
        for want in model::Place::ALL
            .map(model::Place::label)
            .into_iter()
            .chain([
                "tangled",
                "mixed",
                "empty",
                "raises",
                "Seq",
                "EXCEPT",
                "nested-function",
                "IsFiniteSet",
                "reads-state",
                "constant",
            ])
        {
            assert!(seen.contains(want), "no model has {want}");
        }
    }

    #[test]
    fn the_minimizer_shrinks_a_model() {
        let m = models(2).remove(1);
        let min = minimize::minimize(m.clone(), 500, |_| Ok(true)).unwrap();
        assert!(!min.exhausted);
        assert!(min.value.size() < m.size());
        assert_eq!(min.value.steps, 0);
    }

    #[test]
    fn engines_run_uncached_on_one_thread() {
        let dir = tempfile::tempdir().unwrap();
        let bin = dir.path().join("warpspec");
        fs::write(&bin, "").unwrap();
        let ws = Warpspec {
            bin: super::super::adapter::WarpspecBin::resolve(&bin).unwrap(),
            cache_dir: dir.path().into(),
            timeout: Duration::from_secs(1),
            created: std::sync::Arc::new(CreatedModels::new(dir.path())),
        };
        let args = |e| {
            let cmd = ws.command(dir.path(), "M", WsMode::Exact(e));
            let limit = cmd
                .get_envs()
                .find(|(k, _)| *k == "WARPSPEC_TIER0_MAX_STATES")
                .and_then(|(_, v)| v)
                .map(|v| v.to_string_lossy().into_owned());
            assert_eq!(limit.as_deref(), (e == Engine::Promoted).then_some("1"));
            let all: Vec<String> = cmd.get_args().map(|a| a.to_string_lossy().into()).collect();
            all[5..].join(" ")
        };
        let base = "--no-cache --threads 1";
        assert_eq!(args(Engine::Interp), format!("{base} --cpu-backend interp"));
        assert_eq!(args(Engine::Auto), base);
        assert_eq!(args(Engine::Promoted), base);
        assert_eq!(args(Engine::Jit), format!("{base} --cpu-backend jit"));
        assert_eq!(
            args(Engine::JitCompact),
            format!("{base} --cpu-backend jit --compact 1024")
        );
    }

    // TLC faafd17 on `Init == x = 0`, `Next == x < 3 /\ x' = x + 1`,
    // `P == x < 2 \/ 1 \div 0 = 1`
    const TLC_ERROR: &str = "Error: Evaluating invariant P failed.\nThe second argument of \\div is 0.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next line 5, col 9 to line 5, col 27 of module T>\nx = 1\n\nState 3: <Next line 5, col 9 to line 5, col 27 of module T>\nx = 2\n\n3 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 3.\n";

    fn fields(generated: u64, states: &[u8]) -> Vec<Field> {
        let tlc = parse_tlc(TLC_ERROR, Some(76), TlcMode::Bfs);
        let trace: Vec<_> = states
            .iter()
            .map(|x| json!({"tla": {"x": x.to_string()}}))
            .collect();
        let report = json!({
            "result": "error", "exit_code": 76, "cpu_backend": "jit", "threads": 1,
            "error": {"kind": "evaluation", "message": "m"},
            "stats": null, "compiled_bfs": {"generated": generated, "distinct": 3, "depth": 3}, "trace": trace,
        });
        let ws = parse_warpspec(&report.to_string(), Some(76), CpuBackend::Jit);
        match diff::compare_exact(Check::ExactJit, &tlc, &ws) {
            CheckResult::Agree => vec![],
            CheckResult::Mismatch { mismatches } => mismatches.iter().map(|m| m.field).collect(),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn exact_checks_compare_counts_and_trace_of_an_error() {
        assert_eq!(fields(3, &[0, 1, 2]), []);
        assert_eq!(fields(4, &[0, 1, 2]), [Field::Generated]);
        assert_eq!(fields(3, &[0, 1]), [Field::Trace]);
        assert_eq!(fields(3, &[0, 1, 5]), [Field::Trace]);
    }
}
