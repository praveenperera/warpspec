//! `warpspec check --gpu-report`: whether the GPU backend can check a spec, every reason it
//! cannot with its place, and this machine's GPU, without checking anything
//!
//! The blockers come from the same compiler, admission and flag rules a check runs through
//! ([`Survey`], [`eligibility`]), so a spec the report calls eligible is one a check starts on
//! the GPU. A spec with no behavior has nothing to start there, so only the flags block it
//! ([`no_behavior`]). Startup runs as a check's does, except that no process runs and no file is
//! written: a spec whose startup needs either stops the report ([`Withheld`]). What startup
//! prints is never shown, even where it stops or settles the check

use super::{CheckEffects, CpuOnly, Plan, eligibility, simulate};
use crate::device::ConstraintNames;
use crate::report;
use crate::request::{Backend, CudaBackend, Mode, Output as Format, Request};
use serde::Serialize;
use std::path::{Path, PathBuf, absolute};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use warpspec_abi::effect_gate::{EffectEvent, ProcessPermit, WorldWritePermit};
use warpspec_gen::pipeline::survey::{JavaOverride, OpId, OverrideEffect};
use warpspec_gen::pipeline::types::{Budget, EncodingLimit};
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, GpuRefusal, Survey,
};
use warpspec_interp::{
    self as interp, CompilerInput, EffectObserver, LiveEffects, ProcessGrant, ReadyRun, Registers,
    RunConfig, SeenStates, SourceDeps, StartupOutcome, StartupWrite, Stop, Verdict,
};
use warpspec_lir::Blocker;
use warpspec_lir::gpu::{Kind, Location, SubjectKind};
use warpspec_syntax::ast::{Def, ExprKind, Ident, Module, PathKind, Unit};
use warpspec_syntax::{Checked, cfg};

/// Startup's effects without a process or a write, which a report never makes
#[derive(Debug)]
struct Withheld {
    startup: Arc<CheckEffects>,
    /// Whether startup asked for one, so what it found stands for no check
    asked: AtomicBool,
}

impl Withheld {
    fn withhold(&self, what: &str) -> Result<(), String> {
        self.asked.store(true, Ordering::Relaxed);
        Err(format!("--gpu-report {what}"))
    }
}

impl EffectObserver for Withheld {
    fn write(&self, _: &Path, _: &mut dyn FnMut(WorldWritePermit<'_>)) -> Result<(), String> {
        self.withhold("writes no file")
    }

    fn process(&self, _: ProcessGrant, _: &mut dyn FnMut(ProcessPermit<'_>)) -> Result<(), String> {
        self.withhold("runs no process")
    }

    fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        // the survey reads whether startup printed, so the line stays on the machine and only
        // what the report shows leaves it out
        self.startup.print(startup, output, line)
    }

    fn startup_write(&self, path: &Path) -> StartupWrite {
        self.startup.startup_write(path)
    }

    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        self.startup.record(event, startup)
    }

    fn permit_output(&self, _: &Path) -> Result<(), String> {
        self.withhold("writes no file")
    }
}

/// What startup left to report on
enum Surveyed {
    /// Startup settled the check, whose own answer stands
    Settled(report::Completion),
    /// Every reason the check cannot run on the GPU
    Blocked(Vec<Blocker>),
}

/// Reports on the check `r` asks for, in place of making it
pub(super) fn run(mut r: Request, plan: &Plan, output: report::Output) -> ExitCode {
    let cuda = match r.backend {
        Backend::Automatic { cuda, .. } | Backend::Gpu { cuda } => cuda,
        Backend::Cpu(_) => None,
    };
    let effects = match CheckEffects::new() {
        Ok(owner) => owner,
        Err(e) => return output.stop(Stop::Fault(format!("the report's effects: {e}"))),
    };
    let withheld = Arc::new(Withheld {
        startup: Arc::clone(&effects),
        asked: AtomicBool::new(false),
    });
    let config = |options| RunConfig {
        grant: LiveEffects::new(Arc::clone(&withheld) as Arc<dyn EffectObserver>),
        limits: Default::default(),
        options,
    };
    let format = std::mem::replace(&mut r.effects.output, Format::Json);
    let walk = match std::mem::replace(&mut r.mode, Mode::Bfs) {
        Mode::Walk(w) => match simulate::plan(w, &r.options, false) {
            Ok(plan) => Some(plan),
            Err(stop) => return output.stop(stop),
        },
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => None,
    };
    let options = std::mem::take(&mut r.options);
    let survey = Report {
        spec: &r.spec,
        cfg: &r.cfg,
        libraries: options.clone(),
        plan,
        cuda,
        compile: r.compile,
        walks: walk.is_some(),
    };
    let surveyed = |outcome: StartupOutcome<'_, LiveEffects>| match outcome {
        StartupOutcome::Settled(done) if no_behavior(&done.verdict) => {
            Ok(Surveyed::Blocked(survey.flags()))
        }
        StartupOutcome::Settled(done) => Ok(Surveyed::Settled(report::Completion::settled(
            done.without_prints(),
        ))),
        StartupOutcome::Ready(ready) => survey.blockers(&ready).map(Surveyed::Blocked),
    };
    let result = match walk {
        Some(walk) => interp::startup_walk(&r.spec, &r.cfg, config(options), walk, surveyed),
        None => interp::startup(&r.spec, &r.cfg, config(options), surveyed),
    };
    if withheld.asked.load(Ordering::Relaxed) {
        return output.misused(
            "--gpu-report cannot tell whether the GPU can check this spec without running the \
             processes or writes its ASSUMEs and constants need, such as IOExec's, and a report \
             performs none",
            Some("run `warpspec check` on the spec, which performs them"),
        );
    }
    let blockers = match result {
        Ok(Surveyed::Blocked(blockers)) => blockers,
        Ok(Surveyed::Settled(answer)) => return output.show(Ok(answer), Vec::new(), &effects),
        Err(stop) if stop.cause() == &Stop::NoBehavior => survey.flags(),
        Err(stop) => return output.show(Err(stop.without_prints()), Vec::new(), &effects),
    };
    let device = device(cuda);
    match format {
        Format::Json => {
            let json = Json {
                tool: "warpspec",
                kind: "gpu_report",
                schema_version: 1,
                version: env!("CARGO_PKG_VERSION"),
                backend: eligibility::platform(cuda),
                spec: shown(&r.spec),
                cfg: shown(&r.cfg),
                eligible: blockers.is_empty(),
                blockers: &blockers,
                device: Device {
                    usable: device.is_ok(),
                    name: device.as_ref().ok(),
                    blocker: device.as_ref().err(),
                },
            };
            match serde_json::to_string(&json) {
                Ok(json) => println!("{json}"),
                Err(e) => return output.stop(Stop::Fault(format!("write the report: {e}"))),
            }
        }
        Format::Text { .. } => print(eligibility::platform(cuda), &blockers, &device),
    }
    ExitCode::SUCCESS
}

/// Whether a startup that settled the check with `verdict` found no fault, which it does only
/// for a spec with neither Init nor Next: its ASSUMEs hold and there is nothing to search
fn no_behavior(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::Passed => true,
        Verdict::NoNextAction
        | Verdict::Violated { .. }
        | Verdict::InvariantError { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::NextError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::InitError { .. }
        | Verdict::Assumption { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. }
        | Verdict::Continued(_) => false,
    }
}

/// The report's JSON, docs/schema/gpu-report-v1.json
#[derive(Serialize)]
struct Json<'a> {
    tool: &'static str,
    kind: &'static str,
    schema_version: u32,
    version: &'static str,
    backend: eligibility::Platform,
    spec: String,
    cfg: String,
    eligible: bool,
    blockers: &'a [Blocker],
    device: Device<'a>,
}

#[derive(Serialize)]
struct Device<'a> {
    usable: bool,
    name: Option<&'a String>,
    blocker: Option<&'a Blocker>,
}

fn print(platform: eligibility::Platform, blockers: &[Blocker], device: &Result<String, Blocker>) {
    let name = platform.title();
    match blockers.len() {
        0 => println!("GPU eligible: yes ({name})"),
        1 => println!("GPU eligible: no ({name}): 1 blocker"),
        n => println!("GPU eligible: no ({name}): {n} blockers"),
    }
    for b in blockers {
        match &b.location {
            Some(at) => {
                let file = Path::new(&at.file);
                let file = file.file_name().unwrap_or(file.as_os_str());
                let (reason, line, column) = (&b.reason, at.line, at.column);
                println!("  - {reason} ({}:{line}:{column})", file.display());
            }
            None => println!("  - {}", b.reason),
        }
        if !b.hint.is_empty() {
            println!("    to run on the GPU: {}", b.hint);
        }
    }
    match device {
        Ok(name) => println!("device: {name}"),
        Err(why) => {
            println!("device: none usable: {}", why.reason);
            if !why.hint.is_empty() {
                println!("  to use a GPU here: {}", why.hint);
            }
        }
    }
}

/// The path from the filesystem's root, or as given where the current directory has none
fn shown(path: &Path) -> String {
    absolute(path)
        .unwrap_or_else(|_| path.to_owned())
        .display()
        .to_string()
}

/// The GPU a check on this machine would run on
fn device(cuda: Option<CudaBackend>) -> Result<String, Blocker> {
    if let Some(off) = eligibility::no_gpu_env() {
        return Err(off);
    }
    let platform = eligibility::platform(cuda);
    if platform == eligibility::Platform::Cuda
        && let Some(arch) = std::env::var_os("WARPSPEC_ARCH").filter(|a| !a.is_empty())
    {
        let arch = arch.to_string_lossy();
        return Err(Blocker::new(
            Kind::Device,
            format!("WARPSPEC_ARCH={arch} builds for that arch without looking for a GPU"),
            "unset WARPSPEC_ARCH to probe this machine's GPU",
        )
        .about(SubjectKind::Env, "WARPSPEC_ARCH"));
    }
    eligibility::probe_device(platform)
}

/// One check to find the blockers of
struct Report<'a> {
    spec: &'a Path,
    cfg: &'a Path,
    libraries: interp::Options,
    plan: &'a Plan,
    cuda: Option<CudaBackend>,
    compile: CompileOptions,
    walks: bool,
}

impl Report<'_> {
    /// The blockers of the flags alone, which are all that a spec with no behavior has
    fn flags(&self) -> Vec<Blocker> {
        self.plan.cpu_only.iter().map(|o| flag(*o)).collect()
    }

    /// Every blocker, those of the flags and settings before those of the cfg and the spec
    fn blockers(&self, ready: &ReadyRun<'_, LiveEffects>) -> Result<Vec<Blocker>, Stop> {
        let deps = ready.source_deps();
        let places = Places::of(self.spec, deps, &self.libraries);
        let mut found = self.flags();
        if self.plan.spills_graph(ready.has_liveness()) {
            found.push(eligibility::live_spill());
        }
        let possible = self.possible(deps, &places)?;
        let counted = !possible.is_empty();
        found.extend(possible);
        found.extend(eligibility::behavior_files(ready));

        let snapshot = match ready.snapshot() {
            Ok(snapshot) => snapshot,
            Err(why) => {
                found.push(eligibility::unsupported(why));
                return Ok(found);
            }
        };
        let request = CompileRequest::verdict(CompileTarget::Gpu);
        let input = match snapshot.compiler_input(request) {
            Ok(input) => input,
            Err(why) => {
                found.push(eligibility::unsupported(why));
                return Ok(found);
            }
        };
        if self.walks {
            found.extend(eligibility::walk_view(&input));
        }
        if self.walks
            && let Some(why) = eligibility::walk_liveness(&input)
        {
            let at = why
                .subject
                .as_ref()
                .and_then(|s| places.definition(&s.name));
            found.push(why.at(at));
        }
        let mut constraints = ConstraintNames::default();
        // the `_POSSIBLE` predicates above are what adds constraints with no name and has the
        // finalizers read the registers
        if !self.walks && !counted {
            if ready.prove_unused::<Registers>().is_none() {
                found.push(eligibility::finalizer_registers());
            }
            if ready.prove_unused::<SeenStates>().is_none() {
                found.push(eligibility::finalizer_seen_states());
            }
            match eligibility::constraint_names(input.constraint_names()) {
                Ok(names) => constraints = names,
                Err(why) => found.push(why),
            }
        }
        let survey = Survey::of(&input, self.compile)
            .map_err(|defect| Stop::Fault(format!("compiler defect: {defect}")))?;
        let package = match survey {
            Survey::Admitted(package) => *package,
            Survey::Refused { first, rest } => {
                let refusals = std::iter::once(first).chain(rest);
                found.extend(
                    refusals
                        .map(|why| self.refused(why, &input, &places))
                        // a refusal with no place in the spec may be of the constraints that
                        // count the `_POSSIBLE` predicates, which go with them
                        .filter(|why| !counted || why.location.is_some()),
                );
                return Ok(found);
            }
        };
        if !found.is_empty() {
            return Ok(found);
        }
        if self.walks
            && let Some(why) = eligibility::walk_runtime(ready)
        {
            return Ok(vec![why]);
        }
        let bound = ready
            .bind_input(&input)
            .ok_or_else(|| Stop::Fault("the compiler input is not this run's".into()))?;
        let request = if self.walks {
            ready.walk_request(&bound, &package)
        } else {
            ready.packed_request(&bound, &package)
        }?;
        let target = eligibility::target(self.cuda);
        match crate::device::admit_package(target, &package, request, constraints) {
            Ok(()) => Ok(found),
            Err(stop) => match stop.decline_blocker() {
                Some(why) => Ok(vec![why]),
                None => Err(Stop::Fault(stop.to_string())),
            },
        }
    }

    /// The cfg's `_POSSIBLE` predicates, which only the interpreter's labeled search counts
    fn possible(&self, deps: &SourceDeps, places: &Places) -> Result<Vec<Blocker>, Stop> {
        let range = self.libraries.integers.range();
        let text = String::from_utf8_lossy(&deps.cfg_bytes);
        let config = cfg::parse_with_range(&self.cfg.display().to_string(), &text, range)
            .map_err(|e| Stop::Fault(format!("parse the cfg again: {e}")))?;
        Ok(config
            .possible
            .iter()
            .map(|p| {
                let name = p.name.as_str();
                Blocker::new(
                    Kind::Mode,
                    format!(
                        "the cfg's _POSSIBLE predicate `{name}` is counted on every state and \
                         step by the interpreter's search, which the GPU searches do not do"
                    ),
                    "remove the cfg's _POSSIBLE entries to check on the GPU",
                )
                .about(SubjectKind::Operator, name)
                .at(places.definition(name))
            })
            .collect())
    }

    fn refused(&self, why: GpuRefusal, input: &CompilerInput<'_>, places: &Places) -> Blocker {
        let reason = match why {
            GpuRefusal::Runtime { operator, within } => {
                let within: Vec<&str> = within.iter().map(|id| op_name(input, *id)).collect();
                return self.runtime(operator, &within, places);
            }
            GpuRefusal::Declined(reason) => reason,
        };
        let hint = hint(&reason);
        let at = match &reason {
            DeclineReason::UncompiledTemporal { name } => {
                return eligibility::compile_error(reason.clone()).at(places.definition(name));
            }
            // the refusal says what to change itself
            DeclineReason::DeviceLiveness(_) => return eligibility::compile_error(reason),
            DeclineReason::InternedHandle {
                variable: Some((_, name)),
            }
            | DeclineReason::Encoding { name, .. } => places.variable(name),
            DeclineReason::IdentitySensitive { op: Some(op), .. }
            | DeclineReason::UnsupportedEffect { op: Some(op), .. } => {
                let name = op_name(input, *op);
                let mut blocker = eligibility::compile_error(reason.clone())
                    .about(SubjectKind::Operator, name)
                    .at(places.definition(name));
                blocker.hint = hint;
                return blocker;
            }
            DeclineReason::InternedHandle { variable: None }
            | DeclineReason::IdentitySensitive { op: None, .. }
            | DeclineReason::UnsupportedEffect { op: None, .. }
            | DeclineReason::Expansion(_)
            | DeclineReason::Budget { .. }
            | DeclineReason::InitialEvaluation
            | DeclineReason::IntegerWidth
            | DeclineReason::StateArithmetic
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnboundedRecursion { .. }
            | DeclineReason::LayoutLimit { .. }
            | DeclineReason::ResourceLimit { .. }
            | DeclineReason::UnboundedSet { .. }
            | DeclineReason::UnsupportedFeature { .. } => None,
        };
        let mut blocker = eligibility::compile_error(reason).at(at);
        blocker.hint = hint;
        blocker
    }

    /// The TLC runtime operator `operator`, applied in the definitions `within`
    fn runtime(&self, operator: JavaOverride, within: &[&str], places: &Places) -> Blocker {
        let catalog = operator.operator();
        let name = catalog.name;
        let does = match (operator, catalog.effect) {
            (JavaOverride::Print | JavaOverride::PrintT, _) => "prints as states are explored",
            (_, OverrideEffect::Write) => "writes a file as states are explored",
            (_, OverrideEffect::Process) => "runs a process as states are explored",
            (_, OverrideEffect::Read) => "reads the world outside the spec",
            (_, OverrideEffect::Registers) => "uses TLC's registers",
            (_, OverrideEffect::Random) => "draws from TLC's random source",
            (_, OverrideEffect::Names) => "makes model values",
            (_, OverrideEffect::State) => "reads the running search",
            (_, OverrideEffect::Pure) => "runs in Java",
        };
        let kernels = eligibility::platform(self.cuda).title();
        Blocker::new(
            Kind::CpuOnlyBuiltin,
            format!(
                "`{name}` is a CPU-only runtime builtin: it {does}, which the {kernels} kernels \
                 do not"
            ),
            format!("remove the {name} calls"),
        )
        .about(SubjectKind::Operator, name)
        .at(places.call(name, within))
    }
}

fn op_name<'a>(input: &'a CompilerInput<'_>, id: OpId) -> &'a str {
    &input.program.ops[id].name
}

/// The blocker of an option only a CPU search has
fn flag(option: CpuOnly) -> Blocker {
    let (does, instead) = match option {
        CpuOnly::Continue => (
            "searches on the CPU; the GPU searches stop at the first violation",
            "to stop at the first violation on the GPU",
        ),
        CpuOnly::Graph(_) => (
            "follows every step of the search in order, which the GPU searches do not keep",
            "to search on the GPU",
        ),
        CpuOnly::Dfid => (
            "deepens a depth-first search on the CPU; the GPU searches are breadth-first",
            "to search breadth-first on the GPU",
        ),
        CpuOnly::AutoRam => (
            "spills the CPU search's tables to disk; the GPU searches keep theirs in device memory",
            "to search in the GPU's memory",
        ),
        CpuOnly::Spill => (
            "spills the CPU search's tables to disk; the GPU searches keep theirs in device memory",
            "to search in the GPU's memory",
        ),
        CpuOnly::Compact => (
            "keeps compact fingerprints, which the GPU searches do not",
            "to search on the GPU with full fingerprints",
        ),
        CpuOnly::Fp128 => (
            "keys the visited set on 128-bit fingerprints, which the GPU searches do not",
            "to search on the GPU with 64-bit fingerprints",
        ),
        CpuOnly::NoDenseBitmap => (
            "picks between the CPU search's tables, which the GPU searches do not use",
            "to search on the GPU",
        ),
        CpuOnly::Frontier => (
            "fixes the CPU search's frontier; the GPU searches size their own",
            "to let the GPU search size its frontier",
        ),
        CpuOnly::Slots => (
            "fixes the CPU search's table; the GPU searches size their own",
            "to let the GPU search size its table",
        ),
        CpuOnly::Threads => (
            "searches on CPU threads, which the GPU searches do not use",
            "to search on the GPU",
        ),
    };
    let flag = option.flag();
    Blocker::new(
        Kind::Mode,
        format!("{flag} {does}"),
        format!("drop {flag} {instead}"),
    )
    .about(SubjectKind::Flag, flag)
}

/// What to change so the model packs or compiles for the GPU, empty where only the CPU checks it
fn hint(reason: &DeclineReason) -> String {
    match reason {
        DeclineReason::InternedHandle {
            variable: Some((_, name)),
        } => format!(
            "bound `{name}`'s shape: give it values of one kind in every state, with the same \
             fields in each record and the same domain in each function, so it packs into the state"
        ),
        DeclineReason::Budget { what, size, .. } => match what {
            Budget::CodeBytes => format!("raise --max-code-mb to {}", size.div_ceil(1 << 20)),
            Budget::Temporaries => format!("raise --max-temps to {size}"),
        },
        DeclineReason::Encoding { limit, .. } => match limit {
            EncodingLimit::Integer { bits, .. } if *bits <= 32 => {
                format!("raise --int-bits to {bits}")
            }
            EncodingLimit::Sequence { .. } => "raise --seq-words".into(),
            EncodingLimit::Set { len, .. } if *len <= 64 => format!("raise --set-cap to {len}"),
            // past the widest room the flags give
            EncodingLimit::Integer { .. } | EncodingLimit::Set { .. } => String::new(),
        },
        DeclineReason::InternedHandle { variable: None }
        | DeclineReason::Expansion(_)
        | DeclineReason::InitialEvaluation
        | DeclineReason::IntegerWidth
        | DeclineReason::StateArithmetic
        | DeclineReason::IdentitySensitive { .. }
        | DeclineReason::StartupAdmission { .. }
        | DeclineReason::UnsupportedEffect { .. }
        | DeclineReason::UnboundedRecursion { .. }
        | DeclineReason::LayoutLimit { .. }
        | DeclineReason::ResourceLimit { .. }
        | DeclineReason::UnboundedSet { .. }
        | DeclineReason::UnsupportedFeature { .. }
        | DeclineReason::DeviceLiveness(_)
        | DeclineReason::UncompiledTemporal { .. } => String::new(),
    }
}

/// Where the spec's own modules declare, define and use names, read from their syntax
struct Places {
    checked: Checked,
}

impl Places {
    /// The places in the sources startup loaded, which `deps` holds, without reading them again
    fn of(spec: &Path, deps: &SourceDeps, options: &interp::Options) -> Self {
        Self {
            checked: deps.snapshot(spec).check(&options.library()),
        }
    }

    /// Each module of the spec's own files, the root's first and the others as SANY parsed them
    fn modules(&self) -> Vec<(PathBuf, &Module)> {
        fn nested<'m>(path: &Path, module: &'m Module, found: &mut Vec<(PathBuf, &'m Module)>) {
            found.push((path.to_owned(), module));
            for unit in &module.units {
                if let Unit::Module(inner) = unit {
                    nested(path, inner, found);
                }
            }
        }
        let mut files: Vec<_> = self
            .checked
            .sources()
            .iter()
            .filter(|file| !file.standard)
            .filter_map(|file| Some((file.parsed, file.path.as_ref()?, &file.module)))
            .collect();
        files.sort_by_key(|(parsed, ..)| *parsed);
        let mut found = Vec::new();
        for (_, path, module) in files {
            nested(path, module, &mut found);
        }
        found
    }

    fn variable(&self, name: &str) -> Option<Location> {
        self.modules().iter().find_map(|(path, module)| {
            module
                .units
                .iter()
                .filter_map(|unit| match unit {
                    Unit::Variables { names, .. } => Some(names),
                    _ => None,
                })
                .flatten()
                .find(|declared| *declared.name == *name)
                .map(|declared| at(path, declared))
        })
    }

    fn definition(&self, name: &str) -> Option<Location> {
        let name = unqualified(name);
        self.modules().iter().find_map(|(path, module)| {
            definitions(module)
                .find(|def| *def.name.name == *name)
                .map(|def| at(path, &def.name))
        })
    }

    /// The first use of `operator` in the definitions `within`, else its first use in the spec's
    /// modules, else the first use of the library definition that applies it
    fn call(&self, operator: &str, within: &[&str]) -> Option<Location> {
        let modules = self.modules();
        let first = |sought: &dyn Fn(&str) -> bool, inside: &dyn Fn(&str) -> bool| {
            modules.iter().find_map(|(path, module)| {
                definitions(module)
                    .filter(|def| inside(&def.name.name))
                    .find_map(|def| first_use(def, sought))
                    .map(|used| at(path, &used))
            })
        };
        let within: Vec<&str> = within.iter().map(|name| unqualified(name)).collect();
        let is_operator = |name: &str| name == operator;
        let applies_it = |name: &str| within.contains(&name);
        first(&is_operator, &applies_it)
            .or_else(|| first(&is_operator, &|_| true))
            .or_else(|| first(&applies_it, &|_| true))
    }
}

/// The name an instance's definition `I!J!Op` has in its own module
fn unqualified(name: &str) -> &str {
    name.rsplit('!').next().unwrap_or(name)
}

fn definitions(module: &Module) -> impl Iterator<Item = &Def> {
    module.units.iter().filter_map(|unit| match unit {
        Unit::Def(def) => Some(def),
        _ => None,
    })
}

/// The first name in `def` that `sought` accepts, in reading order
fn first_use(def: &Def, sought: &dyn Fn(&str) -> bool) -> Option<Ident> {
    let mut first: Option<Ident> = None;
    def.each_expr(&mut |e| {
        if let ExprKind::Name(id) = &e.kind
            && let PathKind::Name(ident) = &id.last().kind
            && sought(&ident.name)
        {
            let place = |i: &Ident| (i.range.begin_line, i.range.begin_col);
            if first.as_ref().is_none_or(|f| place(ident) < place(f)) {
                first = Some(ident.clone());
            }
        }
    });
    first
}

fn at(path: &Path, ident: &Ident) -> Location {
    Location {
        file: shown(path),
        line: ident.range.begin_line,
        column: ident.range.begin_col,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU64;
    use warpspec_gen::pipeline::types::GenerationLimit;

    /// `--max-code-mb` takes whole MiB, so the hint rounds the size the model needs up to one
    /// that admits it
    #[test]
    fn a_code_limit_hint_admits_the_measured_size() {
        let needs = |size| {
            hint(&DeclineReason::Budget {
                what: Budget::CodeBytes,
                size,
                limit: GenerationLimit::Requested(NonZeroU64::MIN),
            })
        };
        assert_eq!(needs(3 << 20), "raise --max-code-mb to 3");
        assert_eq!(needs((3 << 20) + 1), "raise --max-code-mb to 4");
    }

    /// A flag's room ends at its widest value, past which no hint can name one that works
    #[test]
    fn an_encoding_hint_stays_within_its_flag() {
        let needs = |limit| {
            hint(&DeclineReason::Encoding {
                name: "x".into(),
                limit,
            })
        };
        let int = |bits| EncodingLimit::Integer {
            source: warpspec_gen::pipeline::types::LimitSource::Requested,
            bits,
            available: 8,
        };
        assert_eq!(needs(int(32)), "raise --int-bits to 32");
        assert_eq!(needs(int(33)), "");
        let set = |len| EncodingLimit::Set {
            source: warpspec_gen::pipeline::types::LimitSource::Requested,
            len,
            available: 4,
        };
        assert_eq!(needs(set(64)), "raise --set-cap to 64");
        assert_eq!(needs(set(65)), "");
    }
}
