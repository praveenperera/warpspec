//! One check run on the interpreter and through `pipeline::compile`, compared engine by engine
//!
//! A case the pipeline compiles is searched on the raw and the optimized LIR, each on the LIR
//! interpreter and on Cranelift, and its counts and verdict must be the reference
//! interpreter's. A case it does not compile must give a typed decline, never a wrong model

#![allow(dead_code, reason = "each suite uses its own part of the harness")]

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

use warpspec_abi::wire::claim::UnkeyedInit;
use warpspec_abi::{
    FaultCause, FaultKind, FaultStage, InvFailureKind, RaisedKind, decode_inv_code,
};
use warpspec_cranelift::bfs::{self, Model as BfsModel, Stop as FirstStop};
use warpspec_cranelift::{Arena, CompiledModel, FirstFailure, Hosts, StateBuf, TracedModel};
use warpspec_gen::pipeline::control::{CompileControl, ControlledError};
use warpspec_gen::pipeline::core_ir::verify_core;
use warpspec_gen::pipeline::lower::{LowerError, lower_raw};
use warpspec_gen::pipeline::passes::{analyze, finish, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, CompiledPackage,
    DeclineReason, EffectGrant, LayoutPlan, TrapReason,
};
use warpspec_interp::{
    InitStep, InitTotals, InvariantErrorAt, Limits, NextCause, Options, Pruner, Report, RunConfig,
    StartupOutcome, StartupSnapshot, Stop, Verdict, startup,
};
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{ArenaFn, HostFn, Int, Ty};
use warpspec_lir::meta::Liveness;
use warpspec_lir::traced::TRACE_FAULT_FN;
use warpspec_lir::{Dialect, RunnerSource, VerifiedModule, emit_runner};
use warpspec_sema::IntegerPolicy;
use warpspec_sema::hir::IdSpace;
use warpspec_sema::startup::CompilerInput;
use warpspec_value::TlcException;

/// The repository root, whether the including suite is the root package's or this crate's
pub fn repo_root() -> PathBuf {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    match manifest.join("crates").is_dir() {
        true => manifest.to_path_buf(),
        false => manifest.join("../.."),
    }
}

/// The CPU verdict request every case compiles for, with the checker's runtime granted
pub const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));

/// States one case may reach, which keeps the LIR interpreter's walk short
const STATE_LIMIT: usize = 4096;

const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);

/// The kind of a decline with what identifies it, apart from its wording
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decline {
    Identity,
    Layout,
    Effect,
    Feature,
    Recursion,
    Resource,
    Budget,
    Set,
    Startup,
    InitialEvaluation,
    StateArithmetic,
    Integer,
    Encoding(String),
    Interned,
    DeviceLiveness,
    Uncompiled(String),
}

impl From<&DeclineReason> for Decline {
    fn from(d: &DeclineReason) -> Self {
        match d {
            DeclineReason::Expansion(_) | DeclineReason::Budget { .. } => Self::Budget,
            DeclineReason::InitialEvaluation => Self::InitialEvaluation,
            DeclineReason::IntegerWidth => Self::Integer,
            DeclineReason::StateArithmetic => Self::StateArithmetic,
            DeclineReason::Encoding { name, .. } => Self::Encoding(name.clone()),
            DeclineReason::IdentitySensitive { .. } => Self::Identity,
            DeclineReason::StartupAdmission { .. } => Self::Startup,
            DeclineReason::UnsupportedEffect { .. } => Self::Effect,
            DeclineReason::UnboundedRecursion { .. } => Self::Recursion,
            DeclineReason::InternedHandle { .. } => Self::Interned,
            DeclineReason::LayoutLimit { .. } => Self::Layout,
            DeclineReason::ResourceLimit { .. } => Self::Resource,
            DeclineReason::UnboundedSet { .. } => Self::Set,
            DeclineReason::UnsupportedFeature { .. } => Self::Feature,
            DeclineReason::DeviceLiveness(_) => Self::DeviceLiveness,
            DeclineReason::UncompiledTemporal { name } => Self::Uncompiled(name.clone()),
        }
    }
}

/// How the reference interpreter ended a check, with the name TLC reports
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Pass,
    Deadlock,
    Violated(String),
    InvariantError(String),
    PropertyViolated(String),
    LivenessViolated(String),
    InitError,
    NextError,
    AssumeFailed,
    LivenessError,
    InitTemporalError,
    /// The interpreter stopped with no answer, as TLC's depends on state it does not track
    Refused,
}

pub fn violated(name: &str) -> End {
    End::Violated(name.into())
}

pub fn invariant_error(name: &str) -> End {
    End::InvariantError(name.into())
}

impl From<&Verdict> for End {
    fn from(v: &Verdict) -> Self {
        match v {
            Verdict::Passed => Self::Pass,
            Verdict::Deadlock => Self::Deadlock,
            Verdict::Violated { invariant } => Self::Violated(invariant.clone()),
            Verdict::InvariantError { invariant, .. } => Self::InvariantError(invariant.clone()),
            Verdict::PropertyViolated { property, .. } => Self::PropertyViolated(property.clone()),
            Verdict::LivenessViolated { property, .. } => Self::LivenessViolated(property.clone()),
            Verdict::InitError { .. } => Self::InitError,
            Verdict::NextError { .. } => Self::NextError,
            Verdict::Assumption { .. } => Self::AssumeFailed,
            Verdict::LivenessError { .. } => Self::LivenessError,
            Verdict::InitTemporalError { .. } => Self::InitTemporalError,
            other => panic!("a verdict no case expects: {other:?}"),
        }
    }
}

/// Distinct and generated states and the depth, as TLC reports them
pub type Counts = (u64, u64, u64);

/// What a case gives on the interpreter and the pipeline, for a table of cases
pub enum Answer {
    Compiles(End, Counts),
    Declines(End, Counts, Decline),
    /// As `Declines`, where the interpreter generates more initial states than TLC does before
    /// it stops on the same error, so only the error is TLC's
    DeclinesUncounted(End, Decline),
    /// As `Compiles`, over more states than the LIR interpreter walks here, so Cranelift's search
    /// alone answers
    Searched(End, Counts),
    /// The reference answers, and the model stops without an answer: at a trap of this reason,
    /// or with none at a value past its stored form
    Stops(End, Counts, Option<TrapReason>),
    Refused(Decline),
    RefusedAtStartup,
}

/// A spec and cfg on disk with the options it is checked under
pub struct Case {
    name: String,
    spec: PathBuf,
    cfg: PathBuf,
    options: Options,
    compile: CompileOptions,
    _dir: Option<tempfile::TempDir>,
}

impl Case {
    /// A module `name` of `body`, without its header and footer
    pub fn new(name: &str, body: &str, cfg: &str) -> Self {
        Self::with_modules(name, &[(name, body)], cfg)
    }

    /// The root module `name` among `files`, each a module's name and body
    pub fn with_modules(name: &str, files: &[(&str, &str)], cfg: &str) -> Self {
        let dir = tempfile::tempdir().expect("a spec directory");
        for (module, body) in files {
            std::fs::write(
                dir.path().join(format!("{module}.tla")),
                format!("---- MODULE {module} ----\n{body}\n====\n"),
            )
            .expect("write the module");
        }
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        std::fs::write(&cfg_path, cfg).expect("write the cfg");
        Self {
            name: name.into(),
            spec: dir.path().join(format!("{name}.tla")),
            cfg: cfg_path,
            options: Options::default(),
            compile: CompileOptions::default(),
            _dir: Some(dir),
        }
    }

    /// `specs/regress`'s module `spec` under the cfg `cfg`
    pub fn regress(spec: &str, cfg: &str) -> Self {
        Self::repo("specs/regress", spec, cfg)
    }

    /// The module `spec` under the cfg `cfg` in `dir`, from the repository root
    pub fn repo(dir: &str, spec: &str, cfg: &str) -> Self {
        let dir = repo_root().join(dir);
        Self {
            name: cfg.into(),
            spec: dir.join(format!("{spec}.tla")),
            cfg: dir.join(format!("{cfg}.cfg")),
            options: Options::default(),
            compile: CompileOptions::default(),
            _dir: None,
        }
    }

    /// TLC's `-maxSetSize`
    pub fn max_set_size(mut self, n: u64) -> Self {
        self.options.max_set_size = n;
        self
    }

    /// The width `--int-bits` gives an integer nothing bounds
    pub fn int_bits(mut self, bits: u32) -> Self {
        self.compile.int_bits = Some(bits);
        self
    }

    /// TLC's own 32-bit integers
    pub fn tlc_ints(mut self) -> Self {
        self.options.integers = IntegerPolicy::Tlc32;
        self
    }

    /// Runs startup alone and calls `f` on the compiler input it freezes for `request`
    pub fn with_input<T: Send>(
        &self,
        request: CompileRequest,
        f: impl FnOnce(&CompilerInput<'_>) -> T + Send,
    ) -> T {
        let snapshot = self.snapshot();
        let input = snapshot
            .compiler_input(request)
            .unwrap_or_else(|e| panic!("{}: no compiler input: {e}", self.name));
        f(&input)
    }

    /// Compiles the startup alone, for a check that never ends on the interpreter
    pub fn compile_only(&self) -> Result<Compiled, Decline> {
        compile(&self.name, &self.snapshot(), self.compile, CPU)
    }

    /// What startup freezes, with nothing searched
    fn snapshot(&self) -> Arc<StartupSnapshot> {
        startup(
            &self.spec,
            &self.cfg,
            RunConfig::recorded(self.options.clone(), Limits::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("{}: startup settled the check", self.name);
                };
                Ok(Arc::clone(ready.snapshot().expect("a snapshot")))
            },
        )
        .unwrap_or_else(|e| panic!("{}: {e:?}", self.name))
    }

    /// What compiling the check under `control` gives
    pub fn compile_under(
        &self,
        control: &dyn CompileControl,
    ) -> Result<CompiledPackage, ControlledError> {
        let snapshot = self.snapshot();
        pipeline::compile_under(
            &compiler_input(&self.name, &snapshot, CPU),
            self.compile,
            control,
        )
    }

    /// How the check compiled from hints `seed` made wrong compares with `reference`
    pub fn misguessed(&self, reference: &Reference, seed: u64) -> Outcome {
        let snapshot = self.snapshot();
        let input = compiler_input(&self.name, &snapshot, CPU);
        let facts = analyze(&input, self.compile).expect("an analysis");
        let package = match finish(facts.misguess(seed)) {
            Ok(package) => package,
            Err(LowerError::Declined(why)) => return Outcome::Declined(Decline::from(&why)),
            Err(other) => return Outcome::Wrong(format!("{other}")),
        };
        let model = Compiled {
            name: self.name.clone(),
            raw: package.lir().expect("a verdict module").clone(),
            package,
            snapshot: Arc::clone(&snapshot),
            options: self.compile,
        };
        model.outcome(reference)
    }

    /// Runs the check on the reference interpreter and compiles its startup, returning the raw
    /// interpreter verdict alongside [`Ran`]
    pub fn run_with_verdict(&self) -> (Ran, Option<Verdict>) {
        self.run_for(CPU)
    }

    /// The GPU's own package gives TLC's answer `end` and `counts` on the LIR interpreter and on
    /// Cranelift, with the trace of the reference interpreter where that answers, and both
    /// dialects take it
    #[track_caller]
    pub fn answers_on_gpus(&self, end: End, counts: Counts) -> Compiled {
        let ran = self.run_for(GPU).0;
        let compiled = match ran.compiled {
            Some(Ok(compiled)) => compiled,
            other => panic!("{}: not compiled: {:?}", self.name, other.map(|r| r.err())),
        };
        assert!(compiled.lir().intern.is_none(), "{}", self.name);
        if ran.reference.end != End::Refused {
            ran.reference.expect(&self.name, &end, Some(counts));
            if let Some(found) = compiled.behavior(&end) {
                assert_eq!(found, ran.reference.trace, "{}", self.name);
            }
        }
        // the search generates all of Init, where TLC counts up to the state that fails
        let searched = match (&end, counts) {
            (End::InvariantError(_), (distinct, _, 1)) => {
                (distinct, compiled.lir().meta.init_generated, 1)
            }
            _ => counts,
        };
        let reached = (counts.0 as usize).max(STATE_LIMIT);
        compiled.engines_agree_until(reached, &|s| s.fails_as(&end));
        compiled.answers(&Reference {
            end,
            counts: Some(searched),
            prints: Vec::new(),
            trace: Vec::new(),
        });
        for dialect in [Dialect::Cuda, Dialect::Msl] {
            if let Err(b) = compiled.package.runnable_gpu(dialect) {
                panic!("{} {dialect:?}: {b}", self.name);
            }
        }
        compiled
    }

    fn run_for(&self, request: CompileRequest) -> (Ran, Option<Verdict>) {
        let started = startup(
            &self.spec,
            &self.cfg,
            RunConfig::recorded(self.options.clone(), Limits::default()),
            |outcome| {
                let ready = match outcome {
                    StartupOutcome::Ready(ready) => ready,
                    StartupOutcome::Settled(report) => {
                        let verdict = report.verdict.clone();
                        let settled = Reference {
                            end: End::from(&report.verdict),
                            counts: None,
                            trace: Vec::new(),
                            prints: report.prints.into_values(),
                        };
                        return Ok((settled, Some(verdict), None));
                    }
                };
                let snapshot = ready.snapshot().map(Arc::clone).ok();
                let report = ready
                    .search()
                    .and_then(|(searched, exit)| searched.finish(exit))
                    .map(|r| r.report);
                let verdict = report.as_ref().ok().map(|r| r.verdict.clone());
                Ok((Reference::from(report), verdict, snapshot))
            },
        );
        let (reference, verdict, snapshot) =
            started.unwrap_or_else(|stop| (Reference::from(Err(stop)), None, None));
        let ran = Ran {
            name: self.name.clone(),
            reference,
            compiled: snapshot.map(|s| compile(&self.name, &s, self.compile, request)),
        };
        (ran, verdict)
    }

    /// Runs the check on the reference interpreter and compiles its startup
    pub fn run(&self) -> Ran {
        self.run_with_verdict().0
    }

    /// The reference answer `end` with `counts`, and a compiled model that agrees with it
    #[track_caller]
    pub fn compiles(&self, end: End, counts: Counts) -> Compiled {
        let ran = self.run();
        ran.reference.expect(&self.name, &end, Some(counts));
        let compiled = match ran.compiled {
            Some(Ok(compiled)) => compiled,
            other => panic!("{}: not compiled: {:?}", self.name, other.map(|r| r.err())),
        };
        compiled.agree(&ran.reference);
        compiled
    }

    /// The reference answer `end` with `counts`, which a compiled run falls back to because
    /// the pipeline declines the check with `decline`
    #[track_caller]
    pub fn declines(&self, end: End, counts: Counts, decline: Decline) -> Reference {
        let ran = self.run();
        ran.reference.expect(&self.name, &end, Some(counts));
        ran.declined(&decline);
        ran.reference
    }

    /// Neither the interpreter nor the pipeline answers, so no run gives a wrong verdict
    #[track_caller]
    pub fn refused(&self, decline: Decline) {
        let ran = self.run();
        ran.reference.expect(&self.name, &End::Refused, None);
        ran.declined(&decline);
    }

    /// The reference gives `end` with `counts`, and the model stops without an answer, at a trap
    /// for `trap` or with none at a value past its stored form
    #[track_caller]
    pub fn stops(&self, end: End, counts: Option<Counts>, trap: Option<TrapReason>) {
        let ran = self.run();
        ran.reference.expect(&self.name, &end, counts);
        let model = match ran.compiled {
            Some(Ok(model)) => model,
            other => panic!("{}: not compiled: {:?}", self.name, other.map(|r| r.err())),
        };
        let traps = model.package.traps();
        assert!(
            trap.map_or(traps.is_empty(), |t| traps.iter().any(|at| at.reason == t)),
            "{}: {traps:?}",
            self.name
        );
        assert!(
            model.stopped(&ran.reference),
            "{}: {}",
            self.name,
            model.against(&ran.reference)
        );
    }

    /// Startup refuses the check, so there is nothing to compile
    #[track_caller]
    pub fn refused_at_startup(&self) {
        let ran = self.run();
        ran.reference.expect(&self.name, &End::Refused, None);
        assert!(ran.compiled.is_none(), "{}: startup read it", self.name);
    }

    /// The case gives `answer`, and its model when that is a compiled one
    #[track_caller]
    pub fn gives(&self, answer: Answer) -> Option<Compiled> {
        match answer {
            Answer::Compiles(end, counts) => return Some(self.compiles(end, counts)),
            Answer::Declines(end, counts, decline) => {
                self.declines(end, counts, decline);
            }
            Answer::DeclinesUncounted(end, decline) => {
                let ran = self.run();
                assert_eq!(ran.reference.end, end, "{}", self.name);
                ran.declined(&decline);
            }
            Answer::Searched(end, counts) => {
                let ran = self.run();
                ran.reference.expect(&self.name, &end, Some(counts));
                let Some(Ok(model)) = ran.compiled else {
                    panic!("{}: not compiled", self.name);
                };
                let found = model.found();
                assert!(found.stop.is_none(), "{}: {found:?}", self.name);
                assert_eq!((found.distinct, found.generated, found.depth), counts);
            }
            Answer::Stops(end, counts, trap) => self.stops(end, Some(counts), trap),
            Answer::Refused(decline) => self.refused(decline),
            Answer::RefusedAtStartup => self.refused_at_startup(),
        }
        None
    }

    /// Startup itself ends the check with `end`, before anything is compiled
    #[track_caller]
    pub fn settles(&self, end: End) {
        let ran = self.run();
        ran.reference.expect(&self.name, &end, None);
        assert!(ran.compiled.is_none(), "{}: startup settled it", self.name);
    }
}

/// Each case gives its answer. Every case runs, so one failure names all that fail
#[track_caller]
pub fn each_gives(cases: impl IntoIterator<Item = (Case, Answer)>) {
    let failed: Vec<String> = cases
        .into_iter()
        .filter_map(|(case, answer)| {
            let ran = std::panic::AssertUnwindSafe(|| drop(case.gives(answer)));
            let e = std::panic::catch_unwind(ran).err()?;
            let why = match e.downcast_ref::<String>() {
                Some(s) => s.as_str(),
                None => e.downcast_ref::<&str>().copied().unwrap_or("panicked"),
            };
            Some(format!("{}: {why}", case.name))
        })
        .collect();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

/// The reference interpreter's answer
#[derive(Debug)]
pub struct Reference {
    pub end: End,
    pub counts: Option<Counts>,
    pub prints: Vec<Vec<String>>,
    /// The counterexample's states as TLC prints them
    pub trace: Vec<PrintedState>,
}

impl From<Result<Report, Stop>> for Reference {
    fn from(report: Result<Report, Stop>) -> Self {
        match report {
            Ok(r) => Self {
                end: End::from(&r.verdict),
                counts: totals(&r),
                trace: printed_states(r.trace.as_ref()),
                prints: r.prints.into_values(),
            },
            Err(Stop::Startup { stop, .. }) => Self::from(Err(*stop)),
            Err(Stop::Unsupported(_) | Stop::MaybeEval(_)) => Self {
                end: End::Refused,
                counts: None,
                prints: Vec::new(),
                trace: Vec::new(),
            },
            Err(stop) => panic!("a stop no case expects: {stop:?}"),
        }
    }
}

/// Each variable of a state with its value as TLC prints it
pub type PrintedState = BTreeMap<String, String>;

/// The states of the counterexample as TLC prints them
fn printed_states(trace: Option<&warpspec_interp::Trace>) -> Vec<PrintedState> {
    let Some(trace) = trace else {
        return Vec::new();
    };
    let states = trace.json["trace"].as_array().expect("a trace's states");
    let text = |s: &serde_json::Value| {
        let vars = s["tla"].as_object().expect("a printed state").iter();
        vars.map(|(name, v)| {
            (
                name.clone(),
                v.as_str().expect("a printed value").to_string(),
            )
        })
        .collect()
    };
    states.iter().map(text).collect()
}

/// The counts TLC reports, which a replay of an initial state's error adds to
fn totals(r: &Report) -> Option<Counts> {
    let at = match &r.verdict {
        Verdict::InitError {
            at: InitStep::State(t),
            ..
        }
        | Verdict::InvariantError {
            at: InvariantErrorAt::Initial(t),
            ..
        } => *t,
        _ => InitTotals::SoFar,
    };
    let generated = match at {
        InitTotals::SoFar => r.stats.generated,
        InitTotals::Replayed(n) => n,
        InitTotals::Unknown => return None,
    };
    Some((r.stats.distinct, generated, r.stats.depth))
}

impl Reference {
    #[track_caller]
    fn expect(&self, name: &str, end: &End, counts: Option<Counts>) {
        assert_eq!((&self.end, self.counts), (end, counts), "{name}");
    }
}

/// What one case gave on both paths
pub struct Ran {
    name: String,
    pub reference: Reference,
    /// None when startup settled or refused the check
    pub compiled: Option<Result<Compiled, Decline>>,
}

/// Result of compiling and verifying a model under `misguess` wrong hints
#[derive(Debug)]
pub struct MisguessRun {
    pub outcome: Outcome,
    /// Whether the mutated hints produced a different [`LayoutPlan`] (state or `VIEW` schema)
    /// than the baseline compile
    pub changed_layout: bool,
}

/// How a compiled run compares with the reference
#[derive(Debug)]
pub enum Outcome {
    /// The reference's answer, or none to compile since startup settled the check
    Agrees,
    Declined(Decline),
    /// The search stopped with no answer
    Stopped,
    Wrong(String),
}

impl Ran {
    /// How the compiled run compares with the reference
    pub fn outcome(&self) -> Outcome {
        match &self.compiled {
            None => Outcome::Agrees,
            Some(Err(why)) => Outcome::Declined(why.clone()),
            Some(Ok(model)) => model.outcome(&self.reference),
        }
    }

    #[track_caller]
    fn declined(&self, decline: &Decline) {
        match &self.compiled {
            Some(Err(d)) => assert_eq!(d, decline, "{}", self.name),
            Some(Ok(model)) => panic!(
                "{}: compiled, not declined with {decline:?}: {}",
                self.name,
                model.against(&self.reference)
            ),
            None => panic!("{}: startup gave no snapshot to compile", self.name),
        }
    }
}

fn compiler_input<'s>(
    name: &str,
    snapshot: &'s StartupSnapshot,
    request: CompileRequest,
) -> CompilerInput<'s> {
    snapshot
        .compiler_input(request)
        .unwrap_or_else(|e| panic!("{name}: no compiler input: {e}"))
}

fn compile(
    name: &str,
    snapshot: &Arc<StartupSnapshot>,
    options: CompileOptions,
    request: CompileRequest,
) -> Result<Compiled, Decline> {
    let input = compiler_input(name, snapshot, request);
    let declined = |e: LowerError| match e {
        LowerError::Declined(d) => {
            eprintln!("{name}: {d}");
            Decline::from(&d)
        }
        LowerError::Internal(why) => panic!("{name}: a compiler defect: {why}"),
    };
    let (package, core) = pipeline::compile_with_core(&input, options).map_err(declined)?;
    // the same program without the optimizer, whose output must be the package's
    let (CompiledArtifact::Verdict(raw), layout) = lower_raw(&core).expect("raw LIR") else {
        panic!("{name}: a verdict request gives a verdict module");
    };
    assert_eq!(&layout, package.layout(), "{name}");
    let optimized = package.lir().expect("a verdict module");
    assert!(!raw.meta.optimized && optimized.meta.optimized, "{name}");
    assert_eq!(raw.meta.init, optimized.meta.init, "{name}");
    assert_eq!(
        raw.meta.init_generated, optimized.meta.init_generated,
        "{name}"
    );
    assert_eq!(raw.intern, optimized.intern, "{name}");
    Ok(Compiled {
        name: name.into(),
        raw,
        package,
        snapshot: Arc::clone(snapshot),
        options,
    })
}

/// What a model's search found
enum Searched {
    Answered(bfs::Counts),
    /// The arena left an operation unanswered, so the host withholds the verdict
    Withheld(bfs::Counts),
}

/// A model the pipeline compiled, before and after optimization
pub struct Compiled {
    name: String,
    raw: VerifiedModule,
    pub package: CompiledPackage,
    snapshot: Arc<StartupSnapshot>,
    options: CompileOptions,
}

impl Compiled {
    pub fn lir(&self) -> &VerifiedModule {
        self.package.lir().expect("a verdict module")
    }

    /// The raw and optimized modules
    pub fn modules(&self) -> [&VerifiedModule; 2] {
        [&self.raw, self.lir()]
    }

    /// Walks the four engines, which must give the same states, checks and prints
    #[track_caller]
    pub fn engines_agree(&self) {
        self.engines_agree_over(STATE_LIMIT);
    }

    /// [`Self::engines_agree`] for a model of up to `limit` states
    #[track_caller]
    pub fn engines_agree_over(&self, limit: usize) {
        self.engines_agree_until(limit, &|_| false);
    }

    /// [`Self::engines_agree_over`] up to the first state that is `last`
    #[track_caller]
    fn engines_agree_until(&self, limit: usize, last: &dyn Fn(&Step) -> bool) {
        let name = &self.name;
        let raw = walk_until(&self.raw, Engine::Interp, limit, last);
        for (m, engine) in [
            (&self.raw, Engine::Cranelift),
            (self.lir(), Engine::Interp),
            (self.lir(), Engine::Cranelift),
        ] {
            let other = walk_until(m, engine, limit, last);
            assert_eq!(raw.steps.len(), other.steps.len(), "{name} {engine:?}");
            for (a, b) in raw.steps.iter().zip(&other.steps) {
                assert_eq!(a, b, "{name} {engine:?}");
            }
            assert_eq!(raw.prints, other.prints, "{name} {engine:?}");
        }
    }

    /// The engines agree, and Cranelift's search gives `end` and `counts`
    #[track_caller]
    pub fn checks(&self, end: End, counts: Counts) {
        self.agree(&Reference {
            end,
            counts: Some(counts),
            prints: Vec::new(),
            trace: Vec::new(),
        });
    }

    /// The engines agree, and Cranelift's search gives the reference's counts and verdict
    #[track_caller]
    fn agree(&self, reference: &Reference) {
        let reached = reference.counts.map_or(0, |(n, ..)| n as usize);
        self.engines_agree_over(reached.max(STATE_LIMIT));
        self.answers(reference);
    }

    /// Cranelift's search of each module gives the reference's counts and verdict
    #[track_caller]
    fn answers(&self, reference: &Reference) {
        let name = &self.name;
        for m in self.modules() {
            let ((found, stopped_init), _) = with_runtime(m, |hosts| {
                let jit = CompiledModel::compile_in(m, hosts).expect("Cranelift compiles");
                (bfs::search(&jit), init_view_stop(m, &jit))
            });
            // the VIEW fault also needs its full key and exception evidence
            if let Some(counts) = stopped_init {
                assert_eq!(End::InitError, reference.end, "{name}");
                assert_eq!(Some(counts), reference.counts, "{name}");
                continue;
            }
            // the PROPERTIES are the module's liveness tables', which this search never reads
            let unseen = match &reference.end {
                End::LivenessViolated(name) | End::PropertyViolated(name) => Some(Some(name)),
                End::LivenessError | End::InitTemporalError => Some(None),
                _ => None,
            };
            if let Some(property) = unseen {
                // past where TLC stops this search may meet a later failure, except where the
                // PROPERTIES are only read once it is done
                if matches!(reference.end, End::LivenessViolated(_)) {
                    assert_eq!(found.stop, None, "{name}");
                }
                let properties = self.properties();
                assert!(!properties.is_empty(), "{name}: no PROPERTY is compiled");
                if let Some(property) = property {
                    assert!(properties.contains(property), "{name}: {properties:?}");
                }
                if matches!(reference.end, End::LivenessViolated(_)) {
                    let counts = (found.distinct, found.generated, found.depth);
                    assert_eq!(Some(counts), reference.counts, "{name}");
                }
                continue;
            }
            let end = match found.stop {
                None => End::Pass,
                Some(FirstStop::Init) => End::InitError,
                Some(FirstStop::Deadlock) => End::Deadlock,
                Some(FirstStop::Encoding) => End::NextError,
                // TLC checks a successor before the CONSTRAINT prunes it, and names the same check
                Some(FirstStop::Invariant(code) | FirstStop::Pruned(code)) => {
                    let decoded = decode_inv_code(code)
                        .unwrap_or_else(|| panic!("{name}: invalid invariant code {code:#x}"));
                    let failed = m.meta.invariant_names[decoded.index].clone();
                    match decoded.kind {
                        InvFailureKind::Violated => End::Violated(failed),
                        InvFailureKind::EvalError => End::InvariantError(failed),
                        InvFailureKind::Overflow => {
                            panic!(
                                "{name}: invariant `{failed}` stopped without an answer (code={code:#x}, trap={:?})",
                                decoded.trap
                            );
                        }
                    }
                }
            };
            assert_eq!(end, reference.end, "{name}");
            // a successor that raises the error is generated on Cranelift's own search alone,
            // whose order-aware host leaves it out
            if end != End::NextError {
                // TLC prints no level for a violation on an initial state, and the interpreter 0
                let (distinct, generated, depth) = reference.counts.expect("counts");
                assert_eq!(
                    (found.distinct, found.generated, found.depth),
                    (distinct, generated, depth.max(1)),
                    "{name}"
                );
            }
        }
    }

    /// Recompiles this check's frozen startup snapshot with wrong hints `seed` and checks
    /// raw LIR, optimized LIR, LIR interpreter, Cranelift, counts, and error classes, also
    /// reporting whether the mutated hints changed the compiled [`LayoutPlan`]
    pub fn misguessed_strict(
        &self,
        reference: &Reference,
        verdict: Option<&Verdict>,
        seed: u64,
    ) -> MisguessRun {
        misguessed_from_snapshot(
            &self.name,
            &self.snapshot,
            self.options,
            self.package.plan(),
            reference,
            verdict,
            seed,
        )
    }

    /// How the model compares with `reference` and `verdict`, checking raw LIR, optimized LIR,
    /// LIR interpreter, Cranelift, exact counts, and fault error classes (core eval vs standard
    /// module vs pruning stage vs init VIEW)
    pub fn strict_outcome(&self, reference: &Reference, verdict: Option<&Verdict>) -> Outcome {
        let short = reference
            .counts
            .is_none_or(|(n, ..)| n <= STATE_LIMIT as u64);
        let mut any_stopped = false;
        let mut raw_steps: Option<Vec<Step>> = None;
        for (stage, m) in [("raw", &self.raw), ("opt", self.lir())] {
            let (outcome, walked) =
                check_module_strict(&self.name, stage, m, reference, verdict, short);
            match outcome {
                Outcome::Agrees => {
                    if let Some(walked) = walked {
                        if let Some(prev) = &raw_steps {
                            if prev != &walked {
                                return Outcome::Wrong(format!(
                                    "{}: raw vs opt LIR walk diverged",
                                    self.name
                                ));
                            }
                        } else {
                            raw_steps = Some(walked);
                        }
                    }
                }
                Outcome::Stopped => any_stopped = true,
                Outcome::Declined(d) => return Outcome::Declined(d),
                Outcome::Wrong(why) => return Outcome::Wrong(why),
            }
        }
        if any_stopped {
            return Outcome::Stopped;
        }
        Outcome::Agrees
    }

    /// How the model compares with `reference`. The engines are compared state by state only
    /// where the reference reached every state and the walk is short
    fn outcome(&self, reference: &Reference) -> Outcome {
        if self.stopped(reference) {
            return Outcome::Stopped;
        }
        let short = reference.end == End::Pass
            && (reference.counts).is_some_and(|(n, ..)| n <= STATE_LIMIT as u64);
        let agrees = std::panic::AssertUnwindSafe(|| {
            if short {
                self.engines_agree();
            }
            self.answers(reference);
        });
        match std::panic::catch_unwind(agrees) {
            Ok(()) => Outcome::Agrees,
            Err(_) => Outcome::Wrong(format!("{:?}, not {reference:?}", self.found())),
        }
    }

    /// What the model's own search on Cranelift finds
    pub fn found(&self) -> bfs::Counts {
        match self.searched() {
            Searched::Answered(found) => found,
            Searched::Withheld(found) => bfs::Counts {
                stop: Some(FirstStop::Encoding),
                ..found
            },
        }
    }

    fn searched(&self) -> Searched {
        let m = self.lir();
        with_runtime(m, |hosts| {
            let jit = CompiledModel::compile_in(m, hosts).expect("Cranelift compiles");
            let found = bfs::search(&jit);
            let arena = hosts.arena.as_ref();
            match arena.is_some_and(|a| a.unanswered().is_some()) {
                true => Searched::Withheld(found),
                false => Searched::Answered(found),
            }
        })
        .0
    }

    /// Whether the model's own search stops where `reference` goes on, with no answer
    fn stopped(&self, reference: &Reference) -> bool {
        let found = match self.searched() {
            Searched::Answered(found) => found,
            Searched::Withheld(_) => return true,
        };
        match found.stop {
            Some(FirstStop::Encoding) => reference.end != End::NextError,
            Some(FirstStop::Invariant(code) | FirstStop::Pruned(code)) => {
                code & self.lir().meta.inv_overflow != 0
            }
            None | Some(FirstStop::Deadlock | FirstStop::Init) => false,
        }
    }

    /// How the model's own search compares with `reference`: the same answer, a stop without
    /// one, or a wrong one
    fn against(&self, reference: &Reference) -> String {
        if self.stopped(reference) {
            return format!("a stop without an answer, traps {:?}", self.package.traps());
        }
        let agrees = std::panic::AssertUnwindSafe(|| self.agree(reference));
        match std::panic::catch_unwind(agrees) {
            Ok(()) => "the reference's answer".into(),
            Err(_) => format!(
                "a WRONG answer {:?}, where the reference gives {reference:?}",
                self.found()
            ),
        }
    }

    /// Every PROPERTY the module's liveness tables check
    pub fn properties(&self) -> BTreeSet<String> {
        let Some(Liveness::Lowered(live)) = Liveness::of_module(&self.lir().live) else {
            return BTreeSet::new();
        };
        let checked = live.init.into_iter().chain(live.action);
        checked
            .map(|(name, _)| name)
            .chain(live.checks.into_iter().map(|c| c.property))
            .collect()
    }

    /// The reachable states in the search's order, as the layout decodes them, on every module
    pub fn states(&self) -> Vec<Vec<(String, warpspec_trace::Val)>> {
        walk(self.lir(), Engine::Cranelift)
            .steps
            .iter()
            .map(|s| {
                self.package
                    .layout()
                    .try_decode(&s.state)
                    .expect("a decodable state")
                    .into_iter()
                    .map(|(n, v)| (n.to_string(), v))
                    .collect()
            })
            .collect()
    }

    /// The behavior the LIR interpreter's search ends with at the first state that fails as
    /// `end` tells, each state as TLC prints it. None for a check that fails at no state here
    fn behavior(&self, end: &End) -> Option<Vec<PrintedState>> {
        if !matches!(
            end,
            End::Violated(_) | End::InvariantError(_) | End::Deadlock | End::NextError
        ) {
            return None;
        }
        let fails = |s: &Step| s.fails_as(end);
        let steps = walk_until(self.lir(), Engine::Interp, STATE_LIMIT, &fails).steps;
        let mut at = steps.len().checked_sub(1).filter(|i| fails(&steps[*i]))?;
        let mut behavior = vec![at];
        // a state is met first from the first state that leads to it
        while let Some(from) = steps[..at]
            .iter()
            .position(|s| s.kept.contains(&steps[at].state))
            .filter(|_| {
                !self
                    .lir()
                    .meta
                    .init
                    .chunks(steps[at].state.len())
                    .any(|i| i == steps[at].state)
            })
        {
            at = from;
            behavior.push(at);
        }
        let printed = |i: &usize| {
            let vars = self.package.layout().try_decode(&steps[*i].state);
            let vars = vars.expect("a decodable state");
            (vars.iter())
                .map(|(name, v)| (name.to_string(), v.to_tla()))
                .collect()
        };
        Some(behavior.iter().rev().map(printed).collect())
    }

    /// Each initial state Init lists, repeats and all, with the pair of fingerprints that keys it
    pub fn keyed_initial_states(&self) -> Vec<(Vec<u64>, (u64, u64))> {
        let m = self.lir();
        with_runtime(m, |hosts| {
            let jit = CompiledModel::compile_in(m, hosts).expect("Cranelift compiles the module");
            m.meta
                .init
                .chunks_exact(m.meta.words as usize)
                .map(|s| {
                    let hi = jit
                        .fingerprint_hi(s)
                        .expect("a verdict module keys states twice");
                    (s.to_vec(), (jit.fingerprint(s), hi))
                })
                .collect()
        })
        .0
    }

    /// States reached, states that fail an invariant and successors that leave the encoding or
    /// raise an error, over every state the model reaches
    pub fn failures(&self) -> (usize, usize, u64) {
        let steps = walk(self.lir(), Engine::Cranelift).steps;
        (
            steps.len(),
            steps.iter().filter(|s| s.invariants != 0).count(),
            steps.iter().map(|s| s.overflow).sum(),
        )
    }

    /// What the search printed, Init's prints first
    pub fn prints(&self) -> Vec<Vec<String>> {
        walk(self.lir(), Engine::Cranelift).prints
    }

    /// The same check compiled for the GPU lowers to both shader dialects with the CPU's
    /// layout
    #[track_caller]
    pub fn runs_on_gpus(&self) -> &Self {
        let request = CompileRequest::verdict(CompileTarget::Gpu);
        let input = self.snapshot.compiler_input(request).expect("a GPU input");
        let gpu = pipeline::compile(&input, self.options)
            .unwrap_or_else(|e| panic!("{}: {e}", self.name));
        assert_eq!(gpu.layout(), self.package.layout(), "{}", self.name);
        for dialect in [Dialect::Cuda, Dialect::Msl] {
            if let Err(b) = gpu.runnable_gpu(dialect) {
                panic!("{} {dialect:?}: {b}", self.name);
            }
        }
        self
    }

    /// The generated Rust runner's source
    pub fn rust(&self) -> String {
        emit_runner(
            self.lir(),
            &RunnerSource {
                header: &[],
                layout: self.package.layout(),
            },
        )
        .unwrap_or_else(|b| panic!("{}: {b}", self.name))
        .code
    }
}

#[derive(Clone, Copy, Debug)]
enum Engine {
    Interp,
    Cranelift,
}

/// One expanded state: what each engine says of it and of its successors
#[derive(Debug, PartialEq)]
struct Step {
    state: Vec<u64>,
    fingerprint: (u64, u64),
    invariants: u32,
    returned: u32,
    generated: u64,
    overflow: u64,
    kept: Vec<Vec<u64>>,
    pruned: Vec<u32>,
}

impl Step {
    /// Whether a search that ends as `end` ends at this state
    fn fails_as(&self, end: &End) -> bool {
        match end {
            End::Violated(_) | End::InvariantError(_) => self.invariants != 0,
            End::Deadlock => self.returned == 0,
            End::NextError => self.overflow != 0,
            End::Pass
            | End::PropertyViolated(_)
            | End::LivenessViolated(_)
            | End::InitError
            | End::AssumeFailed
            | End::LivenessError
            | End::InitTemporalError
            | End::Refused => false,
        }
    }
}

#[derive(Debug, Default)]
struct Walk {
    steps: Vec<Step>,
    prints: Vec<Vec<String>>,
}

/// Expands every state `m` reaches on `engine`, past failures too, so each engine shows
/// every state and check
fn walk(m: &VerifiedModule, engine: Engine) -> Walk {
    walk_within(m, engine, STATE_LIMIT)
}

fn walk_within(m: &VerifiedModule, engine: Engine, limit: usize) -> Walk {
    walk_until(m, engine, limit, &|_| false)
}

/// [`walk_within`], ending at the first state that is `last`
fn walk_until(
    m: &VerifiedModule,
    engine: Engine,
    limit: usize,
    last: &dyn Fn(&Step) -> bool,
) -> Walk {
    let (steps, prints) = with_runtime(m, |hosts| match engine {
        Engine::Interp => {
            let it = Interp::new(m)
                .expect("an interpretable module")
                .with_stack_budget(1 << 20);
            let call = |name: &str, s: &[u64], sink: &mut Collect| {
                it.call(name, &mut [words(s)], Some(sink))
                    .unwrap_or_else(|e| panic!("{name}: {e:?}"))
                    .bits()
                    .expect("a scalar")
            };
            expand_until(m, limit, last, |s| {
                let mut sink = Collect::new(hosts);
                let fingerprint = (
                    call("fingerprint", s, &mut sink) as u64,
                    call("fingerprint_hi", s, &mut sink) as u64,
                );
                let invariants = call("invariants_hold", s, &mut sink) as u32;
                let returned = call("successors", s, &mut sink) as u32;
                Step {
                    state: s.to_vec(),
                    fingerprint,
                    invariants,
                    returned,
                    generated: sink.generated,
                    overflow: sink.overflow,
                    kept: sink.kept,
                    pruned: sink.pruned,
                }
            })
        }
        Engine::Cranelift => {
            let jit = CompiledModel::compile_in(m, hosts).expect("Cranelift compiles the module");
            let traced = TracedModel::compile_with(m, hosts).expect("the trace walks compile");
            expand_until(m, limit, last, |s| {
                let mut buf = StateBuf::new(jit.words());
                let fingerprint = (
                    jit.fingerprint(s),
                    jit.fingerprint_hi(s)
                        .expect("a verdict module keys states twice"),
                );
                let invariants = jit.invariants_hold(s);
                let returned = jit.successors(s, &mut buf);
                let kept: Vec<Vec<u64>> = buf.states().map(<[_]>::to_vec).collect();
                // a failed check on a pruned successor ends the search there, and so does a state
                // that fails an invariant, whose successors may leave the range the invariant gives
                // a variable, so a trace walks neither
                if invariants == 0
                    && buf.pruned().is_empty()
                    && !m.meta.runtime
                    && m.intern.is_none()
                {
                    let mut edges = Vec::new();
                    traced.traced_successors(s, &mut |_, t| edges.push(t.to_vec()));
                    assert_eq!(
                        edges, kept,
                        "the trace walk replays the search's successors"
                    );
                }
                Step {
                    state: s.to_vec(),
                    fingerprint,
                    invariants,
                    returned,
                    generated: buf.generated_count(),
                    overflow: buf.overflow_count(),
                    kept,
                    pruned: buf.pruned().iter().map(|p| p.code).collect(),
                }
            })
        }
    });
    Walk { steps, prints }
}

/// The counts of a check that ends where a VIEW fails on an initial state, unless a state kept
/// before it already fails a check
fn init_view_stop(m: &VerifiedModule, jit: &CompiledModel) -> Option<Counts> {
    let kept = || m.meta.init.chunks_exact(m.meta.words as usize);
    if !m.meta.view_init_error()
        || (m.meta.checks.pruned_codes()).is_some_and(|codes| !codes.init.is_empty())
        || kept().any(|s| jit.invariants_hold(s) != 0)
    {
        return None;
    }
    let keys: HashSet<_> = kept()
        .map(|s| {
            let hi = jit
                .fingerprint_hi(s)
                .expect("a verdict module keys states twice");
            (jit.fingerprint(s), hi)
        })
        .collect();
    Some((keys.len() as u64, m.meta.init_generated, 1))
}

fn expand(m: &VerifiedModule, limit: usize, step: impl FnMut(&[u64]) -> Step) -> Vec<Step> {
    expand_until(m, limit, &|_| false, step)
}

fn expand_until(
    m: &VerifiedModule,
    limit: usize,
    last: &dyn Fn(&Step) -> bool,
    mut step: impl FnMut(&[u64]) -> Step,
) -> Vec<Step> {
    let mut queue: VecDeque<Vec<u64>> = m
        .meta
        .init
        .chunks_exact(m.meta.words as usize)
        .map(<[_]>::to_vec)
        .collect();
    let (mut met, mut seen) = (HashSet::new(), HashSet::new());
    let mut steps = Vec::new();
    while let Some(s) = queue.pop_front() {
        // a state met again is never expanded, so it prints nothing
        if !met.insert(s.clone()) {
            continue;
        }
        let out = step(&s);
        if !seen.insert(out.fingerprint) {
            continue;
        }
        assert!(seen.len() <= limit, "a case of too many states");
        queue.extend(out.kept.iter().cloned());
        let done = last(&out);
        steps.push(out);
        if done {
            break;
        }
    }
    steps
}

pub fn words(s: &[u64]) -> Value {
    Value::Array(s.iter().map(|&w| Value::int(Int::U64, w.into())).collect())
}

/// A sink that keeps what one expansion hands it
pub struct Collect<'h> {
    arena: Option<&'h Arena>,
    pub generated: u64,
    pub overflow: u64,
    pub kept: Vec<Vec<u64>>,
    pub pruned: Vec<u32>,
}

impl<'h> Collect<'h> {
    pub fn new(hosts: &'h Hosts) -> Self {
        Self {
            arena: hosts.arena.as_deref(),
            generated: 0,
            overflow: 0,
            kept: Vec::new(),
            pruned: Vec::new(),
        }
    }
}

impl Sink for Collect<'_> {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn overflow(&mut self) {
        self.overflow += 1;
    }
    fn emit(&mut self, state: Value) {
        let Value::Array(ws) = state else {
            panic!("a state, not {state:?}")
        };
        self.kept.push(
            ws.iter()
                .map(|w| w.bits().expect("a word") as u64)
                .collect(),
        );
    }
    fn pruned(&mut self, code: u32) {
        self.pruned.push(code);
    }
    fn runtime(&mut self, f: HostFn, args: &[Value]) -> Result<Value, Error> {
        Ok(RT.with_borrow_mut(|rt| rt.call(f, args)))
    }
    fn arena(&mut self, f: ArenaFn, args: &[Value]) -> Result<Value, Error> {
        self.arena
            .expect("a model that calls its arena has one")
            .eval(f, args)
            .map_err(Error::Malformed)
    }
}

/// The checker's runtime as the host keeps it for one worker: a numbered print or register
/// write is done once per state expanded, and a numbered read is read once
#[derive(Clone, Default)]
struct TestRuntime {
    starting: bool,
    regs: BTreeMap<i64, i64>,
    done: HashSet<u64>,
    reads: BTreeMap<u64, Option<i64>>,
    on: bool,
    parts: Vec<String>,
    cur: Vec<u8>,
    prints: Vec<Vec<String>>,
}

impl TestRuntime {
    fn fresh(&mut self, fx: u64) -> bool {
        self.starting || fx == 0 || self.done.insert(fx)
    }

    fn read(&mut self, fx: u64, i: i64) -> Option<i64> {
        let now = self.regs.get(&i).copied();
        if fx == 0 {
            return now;
        }
        *self.reads.entry(fx).or_insert(now)
    }

    fn call(&mut self, f: HostFn, args: &[Value]) -> Value {
        let a = |i: usize| args[i].bits().expect("a scalar argument") as u64;
        match f {
            HostFn::RegHas => return Value::Bool(self.read(a(0), a(1) as i64).is_some()),
            HostFn::RegGet => {
                let v = self.read(a(0), a(1) as i64).unwrap_or(0);
                return Value::int(Int::I64, v.into());
            }
            HostFn::RegSet => {
                if a(0) != 0 && self.fresh(a(1)) {
                    self.regs.insert(a(2) as i64, a(3) as i64);
                }
            }
            HostFn::PrBegin => {
                self.on = a(0) != 0 && self.fresh(a(1));
                self.parts.clear();
                self.cur.clear();
            }
            HostFn::PrText => {
                if self.on && a(1) != 0 {
                    let n = (a(3) as usize).min(8);
                    self.cur.extend_from_slice(&a(2).to_le_bytes()[..n]);
                }
            }
            HostFn::PrInt => {
                if self.on && a(1) != 0 {
                    self.cur
                        .extend_from_slice((a(2) as i64).to_string().as_bytes());
                }
            }
            HostFn::PrNext | HostFn::PrEnd => {
                let cur = std::mem::take(&mut self.cur);
                self.parts
                    .push(String::from_utf8(cur).expect("a print in UTF-8"));
                if f == HostFn::PrEnd && std::mem::take(&mut self.on) {
                    let parts = std::mem::take(&mut self.parts);
                    self.prints.push(parts);
                }
            }
            HostFn::ExpandBegin => {
                self.done.clear();
                self.reads.clear();
            }
            other => panic!("rt::{}: a call no case expects", other.name()),
        }
        Value::int(Int::U64, 0)
    }
}

thread_local! {
    static RT: RefCell<TestRuntime> = RefCell::default();
}

/// What the model printed since the last call, for a walk that compares prints step by step
pub fn take_prints() -> Vec<Vec<String>> {
    RT.with_borrow_mut(|rt| std::mem::take(&mut rt.prints))
}

/// Runs `walk` on a copy of the runtime that is then dropped, so a second walk of a state
/// repeats no effect the first one had
pub fn on_scratch_runtime<T>(walk: impl FnOnce() -> T) -> T {
    let kept = RT.with_borrow(TestRuntime::clone);
    let out = walk();
    RT.with_borrow_mut(|rt| *rt = kept);
    out
}

/// Readies the runtime and an arena for one search of `m`, does Init's effects and gives what
/// the search printed
pub fn with_runtime<T>(
    m: &VerifiedModule,
    search: impl FnOnce(&Hosts) -> T,
) -> (T, Vec<Vec<String>>) {
    let hosts = Hosts::new(m, m.meta.runtime.then(jit_runtime));
    RT.with_borrow_mut(|rt| *rt = TestRuntime::default());
    if m.meta.runtime {
        RT.with_borrow_mut(|rt| rt.starting = true);
        Interp::new(m)
            .expect("an interpretable module")
            .call("rt_start", &mut [], Some(&mut Collect::new(&hosts)))
            .expect("rt_start");
        RT.with_borrow_mut(|rt| rt.starting = false);
    }
    let found = search(&hosts);
    (
        found,
        RT.with_borrow_mut(|rt| std::mem::take(&mut rt.prints)),
    )
}

/// The test runtime behind the C ABI Cranelift's code calls, Booleans passed as bytes
fn jit_runtime() -> warpspec_cranelift::Runtime {
    macro_rules! entry {
        ($name:ident, $op:ident, $ret:ty, $($x:ident: $ty:ty),*) => {
            extern "C" fn $name($($x: $ty),*) -> $ret {
                let op = HostFn::$op;
                let args = op
                    .sig()
                    .0
                    .into_iter()
                    .zip([$($x as i128),*] as [i128; _])
                    .map(|(ty, n)| match ty {
                        Ty::Bool => Value::Bool(n != 0),
                        Ty::Int(i) => Value::int(i, n),
                        other => panic!("a scalar argument, not {other:?}"),
                    })
                    .collect::<Vec<_>>();
                RT.with_borrow_mut(|rt| rt.call(op, &args).bits().expect("a scalar") as $ret)
            }
        };
    }
    entry!(level, Level, i64,);
    entry!(has, RegHas, u8, x: u64, i: i64);
    entry!(get, RegGet, i64, x: u64, i: i64);
    entry!(set, RegSet, u64, on: u8, x: u64, i: i64, v: i64);
    entry!(begin, PrBegin, u64, on: u8, x: u64);
    entry!(text, PrText, u64, t: u64, on: u8, w: u64, n: u32);
    entry!(int, PrInt, u64, t: u64, on: u8, v: i64);
    entry!(next, PrNext, u64, t: u64, on: u8);
    entry!(end, PrEnd, u64, t: u64, on: u8);
    entry!(expand_begin, ExpandBegin, u64,);
    entry!(draw, Draw, u32, x: u64, bound: u32);
    // SAFETY: each function above has the C ABI HostFn::sig gives its HostFn, in
    // HostFn::ALL's order, and lives for the whole test binary
    unsafe {
        warpspec_cranelift::Runtime::new(
            [
                level as *const (),
                has as *const (),
                get as *const (),
                set as *const (),
                begin as *const (),
                text as *const (),
                int as *const (),
                next as *const (),
                end as *const (),
                expand_begin as *const (),
                draw as *const (),
            ]
            .map(|p| p as usize),
        )
    }
}

/// Compiles the generated Rust of `models` in one rustc run and searches each, which must
/// reach the states Cranelift does. A model that calls the runtime or an arena needs the
/// runner's host, so it takes no part
#[track_caller]
pub fn rustc_agrees(models: &[&Compiled]) {
    let dir = tempfile::tempdir().expect("a crate directory");
    let mut mods = String::new();
    let mut calls = String::new();
    let mut expected = String::new();
    for (i, c) in models.iter().enumerate() {
        let m = c.lir();
        assert!(!m.meta.runtime && m.intern.is_none(), "{}", c.name);
        std::fs::write(dir.path().join(format!("m{i}.rs")), c.rust()).expect("write the model");
        mods.push_str(&format!("mod m{i};\n"));
        calls.push_str(&format!("    search!(m{i});\n"));
        let steps = walk(m, Engine::Cranelift).steps;
        let generated: u64 = steps.iter().map(|s| s.generated).sum();
        let failed = steps.iter().filter(|s| s.invariants != 0).count();
        let overflow: u64 = steps.iter().map(|s| s.overflow).sum();
        expected.push_str(&format!(
            "{} {} {failed} {overflow}\n",
            steps.len(),
            generated + m.meta.init_generated
        ));
    }
    let main = format!(
        r#"#![allow(dead_code, unused)]
{mods}
macro_rules! search {{
    ($m:ident) => {{{{
        #[derive(Default)]
        struct Out {{ kept: Vec<$m::State>, generated: u64, overflow: u64 }}
        impl $m::Sink for Out {{
            const PRUNED: bool = true;
            fn generated(&mut self) {{ self.generated += 1; }}
            fn emit(&mut self, s: &$m::State) {{ self.kept.push(*s); }}
            fn overflow(&mut self) {{ self.overflow += 1; }}
            fn pruned(&mut self, _: u32) {{}}
        }}
        let mut queue: std::collections::VecDeque<_> = $m::INIT.iter().copied().collect();
        let mut seen = std::collections::HashSet::new();
        let (mut generated, mut failed, mut overflow) = ($m::INIT_GENERATED as u64, 0, 0);
        while let Some(s) = queue.pop_front() {{
            if !seen.insert(($m::fingerprint(&s), $m::fingerprint_hi(&s))) {{
                continue;
            }}
            failed += u32::from($m::invariants_hold(&s, &$m::Params) != 0);
            let mut out = Out::default();
            $m::successors(&s, &$m::Params, &mut out);
            generated += out.generated;
            overflow += out.overflow;
            queue.extend(out.kept);
        }}
        println!("{{}} {{}} {{}} {{}}", seen.len(), generated, failed, overflow);
    }}}};
}}
fn main() {{
{calls}}}
"#
    );
    std::fs::write(dir.path().join("main.rs"), main).expect("write main.rs");
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let built = Command::new(rustc)
        // rustc reads the variable too, and deeply nested code overflows a test's small stack
        .env("RUST_MIN_STACK", "268435456")
        .current_dir(dir.path())
        .args(["--edition=2024", "main.rs"])
        .output()
        .expect("run rustc");
    assert!(
        built.status.success(),
        "a generated model does not compile:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(dir.path().join("main"))
        .output()
        .expect("run the models");
    assert!(ran.status.success(), "{ran:?}");
    let found = String::from_utf8(ran.stdout).expect("UTF-8");
    for ((c, a), b) in models.iter().zip(found.lines()).zip(expected.lines()) {
        assert_eq!(a, b, "{}: distinct, generated, failed, overflow", c.name);
    }
    assert_eq!(found.lines().count(), models.len());
}

fn misguessed_from_snapshot(
    name: &str,
    snapshot: &Arc<StartupSnapshot>,
    options: CompileOptions,
    baseline_plan: &LayoutPlan,
    reference: &Reference,
    verdict: Option<&Verdict>,
    seed: u64,
) -> MisguessRun {
    let input = compiler_input(name, snapshot, CPU);
    let facts = analyze(&input, options).expect("an analysis");
    let package = match finish(facts.misguess(seed)) {
        Ok(package) => package,
        Err(LowerError::Declined(why)) => {
            return MisguessRun {
                outcome: Outcome::Declined(Decline::from(&why)),
                changed_layout: false,
            };
        }
        Err(other) => {
            return MisguessRun {
                outcome: Outcome::Wrong(format!("{other}")),
                changed_layout: false,
            };
        }
    };
    let changed_layout = package.plan() != baseline_plan;
    let raw = match analyze(&input, options)
        .map_err(|e| format!("analyze: {e}"))
        .and_then(|f| infer_schema(f.misguess(seed)).map_err(|e| format!("infer_schema: {e}")))
        .and_then(|l| specialize(l).map_err(|e| format!("specialize: {e}")))
        .and_then(|c| verify_core(c).map_err(|e| format!("verify_core: {e}")))
        .and_then(|c| lower_raw(&c).map_err(|e| format!("lower_raw: {e}")))
        .and_then(|(artifact, _)| match artifact {
            CompiledArtifact::Verdict(m) => Ok(m),
            CompiledArtifact::Probe(_) => Err("lower_raw returned a Probe artifact".into()),
        }) {
        Ok(raw) => raw,
        Err(why) => {
            return MisguessRun {
                outcome: Outcome::Wrong(format!(
                    "{name} (seed={seed}): raw compilation failed after finish() succeeded: {why}"
                )),
                changed_layout,
            };
        }
    };
    let model = Compiled {
        name: name.into(),
        raw,
        package,
        snapshot: Arc::clone(snapshot),
        options,
    };
    MisguessRun {
        outcome: model.strict_outcome(reference, verdict),
        changed_layout,
    }
}

/// Records the last expanded state while delegating [`BfsModel`] to a [`CompiledModel`]
struct RecordingModel<'a> {
    inner: &'a CompiledModel,
    last_overflow: RefCell<Option<Vec<u64>>>,
}

impl BfsModel for RecordingModel<'_> {
    fn words(&self) -> usize {
        self.inner.words()
    }
    fn init(&self) -> &[u64] {
        self.inner.init()
    }
    fn init_generated(&self) -> u64 {
        self.inner.init_generated()
    }
    fn init_stopped(&self) -> bool {
        self.inner.init_stopped()
    }
    fn check_deadlock(&self) -> bool {
        self.inner.check_deadlock()
    }
    fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        let n = self.inner.successors(s, out);
        if out.overflowed() {
            *self.last_overflow.borrow_mut() = Some(s.to_vec());
        }
        n
    }
    fn invariants_hold(&self, s: &[u64]) -> u32 {
        self.inner.invariants_hold(s)
    }
    fn fingerprint(&self, s: &[u64]) -> u64 {
        self.inner.fingerprint(s)
    }
    fn init_pruned(&self) -> &[u32] {
        self.inner.init_pruned()
    }
    fn init_at(&self) -> &[u32] {
        self.inner.init_at()
    }
}

/// Walks `m` on the LIR interpreter against `hosts`, reusing the caller's arena
fn walk_interp_with(m: &VerifiedModule, hosts: &Hosts, limit: usize) -> Vec<Step> {
    let it = Interp::new(m)
        .expect("an interpretable module")
        .with_stack_budget(1 << 20);
    let call = |name: &str, s: &[u64], sink: &mut Collect| {
        it.call(name, &mut [words(s)], Some(sink))
            .unwrap_or_else(|e| panic!("{name}: {e:?}"))
            .bits()
            .expect("a scalar")
    };
    expand(m, limit, |s| {
        let mut sink = Collect::new(hosts);
        let fingerprint = (
            call("fingerprint", s, &mut sink) as u64,
            call("fingerprint_hi", s, &mut sink) as u64,
        );
        let invariants = call("invariants_hold", s, &mut sink) as u32;
        let returned = call("successors", s, &mut sink) as u32;
        Step {
            state: s.to_vec(),
            fingerprint,
            invariants,
            returned,
            generated: sink.generated,
            overflow: sink.overflow,
            kept: sink.kept,
            pruned: sink.pruned,
        }
    })
}

/// Walks `m` on an already-compiled Cranelift [`CompiledModel`], checking `traced_successors`
/// replay parity on states where trace walks apply
fn walk_cranelift_with(
    m: &VerifiedModule,
    hosts: &Hosts,
    jit: &CompiledModel,
    limit: usize,
) -> Vec<Step> {
    let traced = (!m.meta.runtime && m.intern.is_none())
        .then(|| TracedModel::compile_with(m, hosts).expect("the trace walks compile"));
    expand(m, limit, |s| {
        let mut buf = StateBuf::new(jit.words());
        let fingerprint = (
            jit.fingerprint(s),
            jit.fingerprint_hi(s)
                .expect("a verdict module keys states twice"),
        );
        let invariants = jit.invariants_hold(s);
        let returned = jit.successors(s, &mut buf);
        let kept: Vec<Vec<u64>> = buf.states().map(<[_]>::to_vec).collect();
        // a failed check on a pruned successor ends the search there, and so does a state
        // that fails an invariant, whose successors may leave the range the invariant gives
        // a variable, so a trace walks neither
        if let Some(traced) = &traced
            && invariants == 0
            && buf.pruned().is_empty()
        {
            if buf.overflow_count() == 0 {
                let mut edges = Vec::new();
                traced.traced_successors(s, &mut |_, t| edges.push(t.to_vec()));
                assert_eq!(
                    edges, kept,
                    "the trace walk replays the search's successors"
                );
            } else {
                // `traced_successors` uses `TraceWalk::Builds` and walks past `Event::Overflow`
                // to later slots, while `successors` stops at the first overflow; confirm the
                // trace walk agrees that this state overflows
                assert!(
                    matches!(
                        traced.first_failure(s, None),
                        Some(FirstFailure::Overflow { .. })
                    ),
                    "the trace walk replays the search's overflow"
                );
            }
        }
        Step {
            state: s.to_vec(),
            fingerprint,
            invariants,
            returned,
            generated: buf.generated_count(),
            overflow: buf.overflow_count(),
            kept,
            pruned: buf.pruned().iter().map(|p| p.code).collect(),
        }
    })
}

/// Verifies one compiled LIR module against the reference interpreter's verdict, error class,
/// and `(distinct, generated, depth)` counts, and (when `walk_engines` is true) compares the LIR
/// interpreter against the already-compiled Cranelift model step by step
fn check_module_strict(
    name: &str,
    stage: &str,
    m: &VerifiedModule,
    reference: &Reference,
    verdict: Option<&Verdict>,
    walk_engines: bool,
) -> (Outcome, Option<Vec<Step>>) {
    let check = std::panic::AssertUnwindSafe(|| {
        with_runtime(m, |hosts| {
            let jit = CompiledModel::compile_in(m, hosts).expect("Cranelift compiles");
            let outcome = verify_compiled_bfs(name, stage, m, hosts, &jit, reference, verdict);
            if !matches!(outcome, Outcome::Agrees) || !walk_engines || m.meta.runtime {
                return (outcome, None);
            }
            let jit_steps = walk_cranelift_with(m, hosts, &jit, STATE_LIMIT);
            let interp_steps = walk_interp_with(m, hosts, STATE_LIMIT);
            if jit_steps != interp_steps {
                return (
                    Outcome::Wrong(format!(
                        "{name} ({stage}): LIR interp vs Cranelift step mismatch"
                    )),
                    None,
                );
            }
            (Outcome::Agrees, Some(jit_steps))
        })
        .0
    });
    match std::panic::catch_unwind(check) {
        Ok(res) => res,
        Err(payload) => {
            let msg = payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("panicked");
            (
                Outcome::Wrong(format!("{name} ({stage}): panicked: {msg}")),
                None,
            )
        }
    }
}

fn verify_compiled_bfs(
    name: &str,
    stage: &str,
    m: &VerifiedModule,
    hosts: &Hosts,
    jit: &CompiledModel,
    reference: &Reference,
    verdict: Option<&Verdict>,
) -> Outcome {
    if let Some(counts) = init_view_stop(m, jit) {
        if reference.end != End::InitError {
            return Outcome::Wrong(format!(
                "{name} ({stage}): init VIEW error, reference gave {:?}",
                reference.end
            ));
        }
        if reference.counts != Some(counts) {
            return Outcome::Wrong(format!(
                "{name} ({stage}): init VIEW counts {counts:?}, reference gave {:?}",
                reference.counts
            ));
        }
        if let Some(Verdict::InitError { message, .. }) = verdict
            && let Some(UnkeyedInit::View { fault, .. }) = m
                .meta
                .unkeyed_init
                .iter()
                .find(|u| matches!(u, UnkeyedInit::View { .. }))
            && let Some(exc) = message.exception()
        {
            let matches_class = match exc {
                TlcException::Eval => {
                    matches!(fault.raised, RaisedKind::Module | RaisedKind::Assert)
                }
                TlcException::Runtime | TlcException::Fingerprint => {
                    matches!(fault.raised, RaisedKind::Core | RaisedKind::Undefined)
                }
            };
            if !matches_class {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): init VIEW error class {:?} != reference {exc:?}",
                    fault.raised
                ));
            }
        }
        return Outcome::Agrees;
    }

    let recording = RecordingModel {
        inner: jit,
        last_overflow: RefCell::new(None),
    };
    let found = bfs::search(&recording);
    if hosts
        .arena
        .as_ref()
        .is_some_and(|a| a.unanswered().is_some())
    {
        return Outcome::Stopped;
    }

    match found.stop {
        None => {
            if reference.end != End::Pass {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): compiled Pass, reference gave {:?}",
                    reference.end
                ));
            }
            let got = (found.distinct, found.generated, found.depth);
            if reference.counts != Some(got) {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): Pass counts {got:?} != reference {:?}",
                    reference.counts
                ));
            }
            Outcome::Agrees
        }
        Some(FirstStop::Init) => {
            let got = (found.distinct, found.generated, found.depth);
            if reference.end == End::InitError && reference.counts == Some(got) {
                Outcome::Agrees
            } else {
                Outcome::Wrong(format!(
                    "{name} ({stage}): Init error at {got:?}, reference gave {reference:?}"
                ))
            }
        }
        Some(FirstStop::Deadlock) => {
            if reference.end != End::Deadlock {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): compiled Deadlock, reference gave {:?}",
                    reference.end
                ));
            }
            if let Some((d, g, depth)) = reference.counts {
                let got = (found.distinct, found.generated, found.depth);
                let want = (d, g, depth.max(1));
                if got != want {
                    return Outcome::Wrong(format!(
                        "{name} ({stage}): Deadlock counts {got:?} != reference {want:?}"
                    ));
                }
            }
            Outcome::Agrees
        }
        Some(FirstStop::Invariant(code) | FirstStop::Pruned(code)) => {
            let Some(decoded) = decode_inv_code(code) else {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): invalid invariant code {code:#x}"
                ));
            };
            let failed = m.meta.invariant_names[decoded.index].clone();
            let end = match decoded.kind {
                InvFailureKind::Overflow => return Outcome::Stopped,
                InvFailureKind::EvalError => End::InvariantError(failed),
                InvFailureKind::Violated => End::Violated(failed),
            };
            if end != reference.end {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): compiled {end:?} != reference {:?}",
                    reference.end
                ));
            }
            if let Some((d, g, depth)) = reference.counts {
                let got = (found.distinct, found.generated, found.depth);
                let want = (d, g, depth.max(1));
                if got != want {
                    return Outcome::Wrong(format!(
                        "{name} ({stage}): {end:?} counts {got:?} != reference {want:?}"
                    ));
                }
            }
            Outcome::Agrees
        }
        Some(FirstStop::Encoding) => {
            let Some(failing_state) = recording.last_overflow.into_inner() else {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): Encoding stop without recorded failing state"
                ));
            };
            let traced = TracedModel::compile_with(m, hosts)
                .expect("TracedModel compiles for verdict module");
            let Some(FirstFailure::Overflow {
                slot,
                fault,
                site,
                it,
            }) = traced.first_failure(&failing_state, None)
            else {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): Encoding stop without traced Overflow failure"
                ));
            };

            if site == warpspec_abi::INCOMPLETE_SITE && fault == FaultKind::EncodingLimit {
                if !matches!(
                    verdict,
                    Some(Verdict::NextError {
                        cause: NextCause::Incomplete,
                        ..
                    })
                ) {
                    return Outcome::Wrong(format!(
                        "{name} ({stage}): compiled Incomplete != reference {verdict:?}"
                    ));
                }
                if let Some((d, g, depth)) = reference.counts {
                    let got = (found.distinct, found.generated + 1, found.depth);
                    let want = (d, g, depth.max(1));
                    if got != want {
                        return Outcome::Wrong(format!(
                            "{name} ({stage}): Incomplete counts {got:?} != reference {want:?}"
                        ));
                    }
                }
                return Outcome::Agrees;
            }

            if matches!(
                fault.cause(),
                FaultCause::EncodingLimit | FaultCause::Trap(_) | FaultCause::UnknownError
            ) {
                return Outcome::Stopped;
            }

            // confirm the LIR interpreter's trace_fault matches Cranelift's fault code
            if m.func(TRACE_FAULT_FN).is_some()
                && let Some(shape) = m.shape()
            {
                let mut cursor = it.clone();
                cursor.resize(shape.famw as usize, 0);
                let lir_interp = Interp::new(m)
                    .expect("an interpretable module")
                    .with_stack_budget(1 << 20);
                let mut sink = Collect::new(hosts);
                let got_code = lir_interp
                    .call(
                        TRACE_FAULT_FN,
                        &mut [
                            words(&failing_state),
                            Value::int(Int::U32, i128::from(slot)),
                            words(&cursor),
                        ],
                        Some(&mut sink),
                    )
                    .expect("trace_fault runs on LIR interp")
                    .bits()
                    .expect("scalar fault code") as u32;
                if got_code != fault.to_code() {
                    return Outcome::Wrong(format!(
                        "{name} ({stage}): LIR interp trace_fault {got_code} != Cranelift {}",
                        fault.to_code()
                    ));
                }
            }

            let Some(Verdict::NextError { cause, .. }) = verdict else {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): compiled NextError({fault:?}) != reference {:?}",
                    reference.end
                ));
            };

            let compiled_raised = match fault.raised().expect("TLC fault has raised class") {
                RaisedKind::Undefined => RaisedKind::Core,
                other => other,
            };
            let ref_raised = cause.raised();
            if compiled_raised != ref_raised {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): fault class {compiled_raised:?} ({fault:?}) != reference {ref_raised:?} ({cause:?})"
                ));
            }

            let ref_stage = match cause.pruner() {
                None => FaultStage::Next,
                Some(Pruner::Constraint) => FaultStage::Constraint,
                Some(Pruner::ActionConstraint) => FaultStage::ActionConstraint,
            };
            if fault.stage() != ref_stage {
                return Outcome::Wrong(format!(
                    "{name} ({stage}): fault stage {:?} != reference {ref_stage:?} ({cause:?})",
                    fault.stage()
                ));
            }

            let counted = matches!(
                site,
                warpspec_abi::INCOMPLETE_SITE | warpspec_abi::GENERATED_SITE
            ) || (fault.stage().on_successor() && fault.raised().is_some());
            if let Some((d, g, depth)) = reference.counts {
                let got = (
                    found.distinct,
                    found.generated + u64::from(counted),
                    found.depth,
                );
                let want = (d, g, depth.max(1));
                if got != want {
                    return Outcome::Wrong(format!(
                        "{name} ({stage}): NextError counts {got:?} != reference {want:?} (fault={fault:?}, site={site})"
                    ));
                }
            }
            Outcome::Agrees
        }
    }
}

/// Runs `test` on a stack of the size the checker's own thread compiles on
pub fn on_checker_stack<T: Send>(test: impl FnOnce() -> T + Send) -> T {
    let space = IdSpace::current();
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(scope, move || space.enter(test))
            .expect("a thread for the test")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}
