//! A check compared step by step with the TLA+ interpreter, on concrete states
//!
//! The interpreter answers for whole checks only, so [`Model::reference`] asks it about one
//! state at a time: a probe module extends the model, starts at that state and prints each
//! successor as the interpreter generates it and again once every constraint kept it. The
//! model's own Next, CONSTRAINT and ACTION_CONSTRAINT run unchanged between those prints.
//! Each compiled engine then walks the same states, and [`compare`] names the first step
//! and field where one differs

#![allow(dead_code, reason = "each suite uses its own part of the harness")]

use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::ops::{AddAssign, ControlFlow};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use warpspec_abi::{
    DecodedPrunedCode, FaultCause, FaultKind, FaultStage, InvFailureKind, RaisedKind, SiteRef,
    classify_site, decode_inv_code, decode_pruned_code,
};
use warpspec_cranelift::{CompiledModel, Hosts, StateBuf, TracedModel};
use warpspec_interp::{
    Limits, NextCause, Options, PrintPhase, Pruner, Report, Stop, Verdict, check as interpret,
};
use warpspec_lir::VerifiedModule;
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{ArenaFn, HostFn};
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_trace::Layout;

use crate::parity::{
    Case, Collect, Compiled, Counts, on_scratch_runtime, take_prints, with_runtime, words,
};

/// States one model may reach
const STATE_LIMIT: usize = 64;

/// The tags a probe prints its states under, which no model prints
const GENERATED: &str = "@generated";
const KEPT: &str = "@kept";
const KEY: &str = "@key";

/// A small check, its cfg held by part so that a probe can replace some of them
#[derive(Clone, Copy)]
pub struct Model {
    pub name: &'static str,
    /// The standard modules it extends, separated by commas
    pub extends: &'static str,
    pub variables: &'static [&'static str],
    /// The module after its VARIABLES, which defines `Init` and `Next`
    pub body: &'static str,
    pub invariants: &'static [&'static str],
    pub constraints: &'static [&'static str],
    pub action_constraints: &'static [&'static str],
    pub view: Option<&'static str>,
    pub max_set_size: Option<u64>,
    /// The width of an integer nothing bounds
    pub int_bits: Option<u32>,
}

/// One state as TLC prints it, a value for each variable in order
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Concrete(pub Vec<String>);

/// What the INVARIANTs answer on a state
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Check {
    Holds,
    Violated(String),
    Raised(String),
    /// A compiled model stopped on the named invariant without an answer
    Withheld(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fate {
    Kept,
    /// Dropped by a CONSTRAINT or ACTION_CONSTRAINT, with what the INVARIANTs say of it
    Rejected(Check),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Successor {
    pub state: Concrete,
    pub fate: Fate,
}

/// Where an error stopped a state's expansion
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultSite {
    /// Computing a successor, before TLC counted it
    Computing,
    /// On a successor TLC had counted
    Counted,
    /// On a successor with a variable left unassigned
    Incomplete,
    /// Inside an action composition
    Composed,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub raised: RaisedKind,
    pub stage: FaultStage,
    pub site: FaultSite,
    pub action: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ending {
    Complete,
    Raised(Fault),
    /// The last successor was rejected and fails a check, where TLC's search ends
    RejectedFailing,
    /// A compiled model stopped at a limit of its encoding, without an answer
    Withheld(FaultCause),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expansion {
    /// In the order Next generates them, repeats and all
    pub successors: Vec<Successor>,
    pub ending: Ending,
    pub prints: Vec<Vec<String>>,
}

#[derive(Clone, Debug)]
pub struct Step {
    pub state: Concrete,
    /// What tells the state apart from others: its VIEW, else itself
    key: String,
    pub check: Check,
    check_prints: Vec<Vec<String>>,
    /// None for a state that fails its check, where TLC's search ends
    pub expansion: Option<Expansion>,
}

/// Every state the interpreter reaches, in breadth-first order
#[derive(Debug)]
pub struct Reference {
    /// The initial states a CONSTRAINT keeps, repeats and all
    init: Vec<Concrete>,
    init_generated: u64,
    init_prints: Vec<Vec<String>>,
    pub steps: Vec<Step>,
    /// How the interpreter's own search of the unchanged check ends
    pub verdict: Verdict,
    /// Its distinct and generated states and its depth
    pub counts: Counts,
}

/// The first field where an engine's step differs from the interpreter's
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepDiff {
    /// The interpreter generates this successor and the engine does not
    MissingSuccessor {
        ordinal: usize,
        expected: Concrete,
    },
    /// The engine generates this successor and the interpreter does not
    ExtraSuccessor {
        ordinal: usize,
        found: Concrete,
    },
    /// The same successors in another order
    SuccessorOrder {
        ordinal: usize,
        expected: Concrete,
        found: Concrete,
    },
    /// A successor with another value in one variable, the first that differs
    StateValueMismatch {
        ordinal: usize,
        variable: String,
        expected: String,
        found: String,
    },
    /// A successor one side keeps and the other rejects, or whose check on rejection differs
    FateMismatch {
        ordinal: usize,
        expected: Fate,
        found: Fate,
    },
    /// Another count of successors, though each compared one agrees
    GeneratedMismatch {
        expected: u64,
        found: u64,
    },
    FaultMismatch {
        expected: Ending,
        found: Ending,
    },
    InvariantMismatch {
        expected: Check,
        found: Check,
    },
    PrintMismatch {
        ordinal: usize,
        expected: Option<Vec<String>>,
        found: Option<Vec<String>>,
    },
    /// Two states share a key on one side alone, so the next state each side has not met before
    /// differs
    KeyMismatch {
        expected: Option<Concrete>,
        found: Option<Concrete>,
    },
    /// The engine stopped without an answer where the test allows no such stop
    UnexpectedStop(FaultCause),
    /// The search and the trace walk of one engine disagree
    WalkMismatch {
        field: &'static str,
        search: String,
        walk: String,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Engine {
    Interp,
    Cranelift,
}

pub const ENGINES: [Engine; 2] = [Engine::Interp, Engine::Cranelift];

/// Where a comparison stood when it found a difference
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum At {
    Init,
    State(usize, Concrete),
}

#[derive(Clone, Debug)]
pub struct Divergence {
    pub model: String,
    pub engine: Engine,
    pub optimized: bool,
    pub at: At,
    /// The action whose successor or fault differs, where the engine names one
    pub action: Option<String>,
    pub diff: StepDiff,
}

impl fmt::Display for Divergence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let lir = if self.optimized { "optimized" } else { "raw" };
        write!(f, "{} on {:?} ({lir} LIR), ", self.model, self.engine)?;
        match &self.at {
            At::Init => f.write_str("Init")?,
            At::State(step, state) => write!(f, "step {step} from {state:?}")?,
        }
        if let Some(action) = &self.action {
            write!(f, ", action {action}")?;
        }
        write!(f, ": {:?}", self.diff)
    }
}

/// How often a comparison met each kind of path
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tally {
    pub states: usize,
    pub kept: usize,
    /// Successors generated again from the same state
    pub repeated: usize,
    pub rejected: usize,
    /// Those of the rejected successors that fail an INVARIANT
    pub rejected_failing: usize,
    /// Successors another state's VIEW hides
    pub merged: usize,
    pub violated: usize,
    pub check_raised: usize,
    pub faults: usize,
    pub prints: usize,
    pub withheld: usize,
}

impl AddAssign for Tally {
    fn add_assign(&mut self, other: Self) {
        self.states += other.states;
        self.kept += other.kept;
        self.repeated += other.repeated;
        self.rejected += other.rejected;
        self.rejected_failing += other.rejected_failing;
        self.merged += other.merged;
        self.violated += other.violated;
        self.check_raised += other.check_raised;
        self.faults += other.faults;
        self.prints += other.prints;
        self.withheld += other.withheld;
    }
}

/// What a probe asks the interpreter
enum Ask<'a> {
    Init,
    Successors(&'a Concrete),
    Check(&'a Concrete),
}

/// The probe's answer: the states printed under each tag and what the model itself printed
struct Told {
    generated: Vec<Concrete>,
    kept: Vec<Concrete>,
    key: Option<String>,
    prints: Vec<Vec<String>>,
    report: Report,
}

impl Model {
    /// A model with nothing but defaults, for a constant to fill in
    pub const EMPTY: Self = Self {
        name: "",
        extends: "",
        variables: &[],
        body: "",
        invariants: &[],
        constraints: &[],
        action_constraints: &[],
        view: None,
        max_set_size: None,
        int_bits: None,
    };

    fn module(&self) -> String {
        let variables = self.variables.join(", ");
        format!(
            "EXTENDS {}\nVARIABLES {variables}\n{}",
            self.extends, self.body
        )
    }

    fn cfg(&self) -> String {
        let mut cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n".to_string();
        push_names(&mut cfg, "INVARIANTS", self.invariants);
        push_names(&mut cfg, "CONSTRAINTS", self.constraints);
        push_names(&mut cfg, "ACTION_CONSTRAINTS", self.action_constraints);
        push_names(&mut cfg, "VIEW", self.view.as_slice());
        cfg
    }

    /// The model's module and cfg as TLC reads them
    pub fn source(&self) -> (String, String) {
        let body = self.module();
        (
            format!("---- MODULE {} ----\n{body}\n====\n", self.name),
            self.cfg(),
        )
    }

    pub fn compile(&self) -> Compiled {
        let mut case = Case::new(self.name, &self.module(), &self.cfg());
        if let Some(n) = self.max_set_size {
            case = case.max_set_size(n);
        }
        if let Some(bits) = self.int_bits {
            case = case.int_bits(bits);
        }
        case.compile_only()
            .unwrap_or_else(|why| panic!("{}: not compiled: {why:?}", self.name))
    }

    fn options(&self) -> Options {
        let mut options = Options::default();
        if let Some(n) = self.max_set_size {
            options.max_set_size = n;
        }
        options
    }

    fn probe<'a>(&'a self, variables: &'a [String]) -> Probe<'a> {
        Probe {
            name: self.name,
            module: self.name,
            init_op: "Init",
            next_op: "Next",
            variables,
            invariants: self.invariants.iter().map(|s| (*s).to_string()).collect(),
            constraints: self.constraints.iter().map(|s| (*s).to_string()).collect(),
            action_constraints: self
                .action_constraints
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            view: self.view,
            extra_cfg: "",
            options: self.options(),
        }
    }

    /// Walks every state on the interpreter
    pub fn reference(&self) -> Reference {
        let dir = tempfile::tempdir().expect("a spec directory");
        let (module, cfg) = self.source();
        let spec = dir.path().join(format!("{}.tla", self.name));
        let cfg_path = dir.path().join(format!("{}.cfg", self.name));
        std::fs::write(&spec, module).expect("write the module");
        std::fs::write(&cfg_path, cfg).expect("write the cfg");
        let whole = interpret(&spec, &cfg_path, &self.options(), Limits::default())
            .unwrap_or_else(|stop| panic!("{}: {stop:?}", self.name));
        let variables: Vec<String> = self.variables.iter().map(|v| (*v).to_string()).collect();
        let probe = self.probe(&variables);
        probe
            .walk(dir.path(), whole, STATE_LIMIT)
            .unwrap_or_else(|why| panic!("{}: {why:?}", self.name))
    }
}

/// An on-disk specification and configuration for step-by-step comparison against the interpreter
#[derive(Clone, Debug)]
pub struct DiskSpec {
    pub name: String,
    pub module: String,
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub init_op: String,
    pub next_op: String,
    pub variables: Vec<String>,
    pub invariants: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub view: Option<String>,
    /// Preserved cfg directives (such as CONSTANT/CONSTANTS) copied into probe configs
    pub extra_cfg: String,
    pub max_set_size: Option<u64>,
    pub int_bits: Option<u32>,
}

impl DiskSpec {
    pub fn options(&self) -> Options {
        let mut options = Options {
            no_deadlock: true,
            ..Options::default()
        };
        if let Some(parent) = self.spec.parent() {
            options.libs.push(parent.to_path_buf());
        }
        if let Some(n) = self.max_set_size {
            options.max_set_size = n;
        }
        options
    }

    /// Walks the states of the whole check on the interpreter, if it stays within both limits
    pub fn try_reference(
        &self,
        state_limit: usize,
        max_generated: u64,
    ) -> Result<Reference, Unwalked> {
        let options = self.options();
        let started = Instant::now();
        let limits = Limits {
            max_distinct: Some(state_limit as u64),
            max_elapsed: Some(HUNG_AFTER),
            ..Limits::default()
        };
        let whole = match interpret(&self.spec, &self.cfg, &options, limits) {
            Ok(whole) => whole,
            Err(Stop::Limit(_)) if started.elapsed() < HUNG_AFTER => {
                return Err(Unwalked::Outside(Outside::TooLarge));
            }
            Err(stop) => return Err(Unwalked::stopped(&stop, started)),
        };
        if !matches!(
            whole.verdict,
            Verdict::Passed
                | Verdict::Violated { .. }
                | Verdict::InvariantError { .. }
                | Verdict::NextError { .. }
        ) {
            return Err(Unwalked::Outside(Outside::Verdict));
        }
        if whole.stats.distinct == 0 {
            return Err(Unwalked::Outside(Outside::NoStates));
        }
        if whole.stats.generated > max_generated {
            return Err(Unwalked::Outside(Outside::TooLarge));
        }
        let dir = tempfile::tempdir().expect("a spec directory");
        let probe = Probe {
            name: &self.name,
            module: &self.module,
            init_op: &self.init_op,
            next_op: &self.next_op,
            variables: &self.variables,
            invariants: self.invariants.clone(),
            constraints: self.constraints.clone(),
            action_constraints: self.action_constraints.clone(),
            view: self.view.as_deref(),
            extra_cfg: &self.extra_cfg,
            options,
        };
        probe.walk(dir.path(), whole, state_limit)
    }
}

/// How long one run of the interpreter may take before the walk reports that it hangs
const HUNG_AFTER: Duration = Duration::from_secs(120);

/// Why there is no reference to compare a spec with
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unwalked {
    Outside(Outside),
    /// The probes and the whole check disagree, or a run hung
    Broken(String),
}

/// What puts a check outside those the walk follows
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outside {
    /// The check passes a limit of the walk
    TooLarge,
    /// The check ends in a way the walk does not model, such as an error in Init
    Verdict,
    /// Init has no state
    NoStates,
    /// The interpreter stopped without an answer on the check or on a probe of one state
    Stopped(String),
}

impl Unwalked {
    fn stopped(stop: &Stop, started: Instant) -> Self {
        if started.elapsed() < HUNG_AFTER {
            Self::Outside(Outside::Stopped(stop.message().into_owned()))
        } else {
            Self::Broken(format!("the interpreter ran for over {HUNG_AFTER:?}"))
        }
    }
}

struct Probe<'a> {
    name: &'a str,
    module: &'a str,
    init_op: &'a str,
    next_op: &'a str,
    variables: &'a [String],
    invariants: Vec<String>,
    constraints: Vec<String>,
    action_constraints: Vec<String>,
    view: Option<&'a str>,
    extra_cfg: &'a str,
    options: Options,
}

impl Probe<'_> {
    fn walk(&self, dir: &Path, whole: Report, state_limit: usize) -> Result<Reference, Unwalked> {
        let init = self.ask(dir, &Ask::Init)?;
        if init.report.verdict != Verdict::Passed {
            return Err(Unwalked::Broken(format!(
                "Init alone gives {:?}",
                init.report.verdict
            )));
        }
        let mut queue: VecDeque<Concrete> = init.kept.iter().cloned().collect();
        let mut seen = HashSet::new();
        let mut steps = Vec::new();
        while let Some(state) = queue.pop_front() {
            let checked = self.checked(dir, &state)?;
            if !seen.insert(checked.key.clone()) {
                continue;
            }
            if steps.len() >= state_limit {
                return Err(match whole.verdict {
                    Verdict::Passed => Unwalked::Broken(format!(
                        "the probes pass the {} states of the whole check",
                        whole.stats.distinct
                    )),
                    // the whole check stopped at its failure, and the probes go on past it
                    _ => Unwalked::Outside(Outside::TooLarge),
                });
            }
            let expansion = if checked.check == Check::Holds {
                let expansion = self.expanded(dir, &state)?;
                queue.extend(kept(&expansion.successors).cloned());
                Some(expansion)
            } else {
                None
            };
            steps.push(Step {
                state,
                key: checked.key,
                check: checked.check,
                check_prints: checked.prints,
                expansion,
            });
        }
        let reference = Reference {
            init_generated: init.generated.len() as u64,
            init: init.kept,
            init_prints: init.prints,
            steps,
            verdict: whole.verdict,
            counts: (
                whole.stats.distinct,
                whole.stats.generated,
                whole.stats.depth,
            ),
        };
        if reference.verdict == Verdict::Passed {
            let generated = reference.init_generated
                + reference
                    .steps
                    .iter()
                    .filter_map(|s| s.expansion.as_ref())
                    .map(|e| e.successors.len() as u64)
                    .sum::<u64>();
            let probed = (reference.steps.len() as u64, generated);
            let whole = (reference.counts.0, reference.counts.1);
            if probed != whole {
                return Err(Unwalked::Broken(format!(
                    "the probes count {probed:?} distinct and generated states, and the whole \
                     check {whole:?}"
                )));
            }
        }
        Ok(reference)
    }

    fn checked(&self, dir: &Path, state: &Concrete) -> Result<Checked, Unwalked> {
        let told = self.ask(dir, &Ask::Check(state))?;
        let check = match told.report.verdict {
            Verdict::Passed => Check::Holds,
            Verdict::Violated { invariant } => Check::Violated(invariant),
            Verdict::InvariantError { invariant, .. } => Check::Raised(invariant),
            other => {
                return Err(Unwalked::Broken(format!(
                    "checking {state:?} gives {other:?}"
                )));
            }
        };
        Ok(Checked {
            check,
            key: told.key.unwrap_or_else(|| format!("{:?}", state.0)),
            prints: told.prints,
        })
    }

    fn expanded(&self, dir: &Path, state: &Concrete) -> Result<Expansion, Unwalked> {
        let told = self.ask(dir, &Ask::Successors(state))?;
        let broken = |why: &str| Unwalked::Broken(format!("expanding {state:?}: {why}"));
        // the probe's own initial state passes the CONSTRAINTs first, under the same tag
        let (from, generated) = told
            .generated
            .split_first()
            .ok_or_else(|| broken("the probe's own state is missing"))?;
        if from != state {
            return Err(broken(&format!("the probe starts at {from:?}")));
        }
        let mut kept = told.kept.into_iter().peekable();
        let mut successors: Vec<Successor> = Vec::with_capacity(generated.len());
        let mut rejected_failing = false;
        for (i, state) in generated.iter().enumerate() {
            let last = i + 1 == generated.len();
            let fate = match kept.next_if_eq(state) {
                Some(_) => Fate::Kept,
                // an error in a constraint ends the expansion on the successor it met
                None if last && constraint_raised(&told.report.verdict) => break,
                None => Fate::Rejected(self.checked(dir, state)?.check),
            };
            rejected_failing = matches!(&fate, Fate::Rejected(check) if *check != Check::Holds);
            successors.push(Successor {
                state: state.clone(),
                fate,
            });
            if rejected_failing {
                break;
            }
        }
        if rejected_failing {
            if !told.prints.is_empty() {
                return Err(broken("the probe prints past a rejected state"));
            }
            return Ok(Expansion {
                successors,
                ending: Ending::RejectedFailing,
                prints: Vec::new(),
            });
        }
        if kept.next().is_some() {
            return Err(broken("the probe keeps a state it did not generate"));
        }
        let ending = match told.report.verdict {
            Verdict::Passed => Ending::Complete,
            Verdict::NextError { action, cause, .. } => Ending::Raised(Fault::of(action, cause)),
            other => return Err(broken(&format!("{other:?}"))),
        };
        Ok(Expansion {
            successors,
            ending,
            prints: told.prints,
        })
    }

    /// Runs one probe module on the interpreter
    fn ask(&self, dir: &Path, ask: &Ask<'_>) -> Result<Told, Unwalked> {
        let say = |tag: &str| {
            let each = self.variables.iter().enumerate();
            each.map(|(i, v)| format!("PrintT(<<\"{tag}\", {i}, {v}>>)"))
                .collect::<Vec<_>>()
                .join(" /\\ ")
        };
        let start = match ask {
            Ask::Init => self.init_op.to_string(),
            Ask::Successors(state) | Ask::Check(state) => {
                let each = self.variables.iter().zip(&state.0);
                each.map(|(v, value)| format!("{v} = {value}"))
                    .collect::<Vec<_>>()
                    .join(" /\\ ")
            }
        };
        let vars = self.variables.join(", ");
        let key = self.view.map_or("TRUE".into(), |view| {
            format!("PrintT(<<\"{KEY}\", 0, {view}>>)")
        });
        let module = format!(
            "---- MODULE Probe ----\nEXTENDS {}, TLC\n\
             ProbeInit == {start}\n\
             ProbeStay == FALSE /\\ UNCHANGED <<{vars}>>\n\
             ProbeGenerated == {}\n\
             ProbeKeptInitial == {} /\\ FALSE\n\
             ProbeKept == ({})' /\\ FALSE\n\
             ProbeKey == {key}\n====\n",
            self.module,
            say(GENERATED),
            say(KEPT),
            say(KEPT),
        );
        let mut cfg = String::new();
        if !self.extra_cfg.is_empty() {
            cfg.push_str(self.extra_cfg);
            if !cfg.ends_with('\n') {
                cfg.push('\n');
            }
        }
        cfg.push_str("INIT ProbeInit\nCHECK_DEADLOCK FALSE\n");
        let mut constraints: Vec<&str> = vec![];
        match ask {
            Ask::Init => {
                cfg.push_str("NEXT ProbeStay\n");
                constraints.push("ProbeGenerated");
                constraints.extend(self.constraints.iter().map(String::as_str));
                constraints.push("ProbeKeptInitial");
            }
            Ask::Successors(_) => {
                cfg.push_str(&format!("NEXT {}\n", self.next_op));
                constraints.push("ProbeGenerated");
                constraints.extend(self.constraints.iter().map(String::as_str));
                let mut actions: Vec<&str> =
                    self.action_constraints.iter().map(String::as_str).collect();
                actions.push("ProbeKept");
                push_names(&mut cfg, "ACTION_CONSTRAINTS", &actions);
            }
            Ask::Check(_) => {
                cfg.push_str("NEXT ProbeStay\n");
                constraints.push("ProbeKey");
                let invs: Vec<&str> = self.invariants.iter().map(String::as_str).collect();
                push_names(&mut cfg, "INVARIANTS", &invs);
            }
        }
        push_names(&mut cfg, "CONSTRAINTS", &constraints);
        let (spec, cfg_path) = (dir.join("Probe.tla"), dir.join("Probe.cfg"));
        std::fs::write(&spec, &module).expect("write the probe");
        std::fs::write(&cfg_path, &cfg).expect("write the probe's cfg");
        let started = Instant::now();
        let limits = Limits {
            max_elapsed: Some(HUNG_AFTER),
            ..Limits::default()
        };
        let report = interpret(&spec, &cfg_path, &self.options, limits)
            .map_err(|stop| Unwalked::stopped(&stop, started))?;

        let mut told = Told {
            generated: Vec::new(),
            kept: Vec::new(),
            key: None,
            prints: Vec::new(),
            report,
        };
        let phases: &[PrintPhase] = match ask {
            Ask::Init => &[
                PrintPhase::Constants,
                PrintPhase::Assumptions,
                PrintPhase::Initial,
            ],
            Ask::Successors(_) => &[PrintPhase::Initial, PrintPhase::Search],
            Ask::Check(_) => &[PrintPhase::Initial],
        };
        for entry in told.report.prints.entries() {
            if !phases.contains(&entry.phase) {
                continue;
            }
            match tagged(&entry.values) {
                Some((GENERATED, i, value)) => push_value(&mut told.generated, i, value),
                Some((KEPT, i, value)) => push_value(&mut told.kept, i, value),
                Some((_, _, value)) => told.key = Some(value.into()),
                None => told.prints.push(entry.values.clone()),
            }
        }
        Ok(told)
    }
}

struct Checked {
    check: Check,
    key: String,
    prints: Vec<Vec<String>>,
}

fn push_names(cfg: &mut String, what: &str, names: &[&str]) {
    if !names.is_empty() {
        cfg.push_str(&format!("{what} {}\n", names.join(" ")));
    }
}

/// The tag, variable and value of a probe's own print
fn tagged(values: &[String]) -> Option<(&'static str, usize, &str)> {
    let [value] = values else { return None };
    [GENERATED, KEPT, KEY].into_iter().find_map(|tag| {
        let rest = value.strip_prefix(&format!("<<\"{tag}\", "))?;
        let (i, value) = rest.strip_suffix(">>")?.split_once(", ")?;
        Some((tag, i.parse().ok()?, value))
    })
}

fn push_value(states: &mut Vec<Concrete>, variable: usize, value: &str) {
    if variable == 0 {
        states.push(Concrete(Vec::new()));
    }
    let state = states.last_mut().expect("a state's first variable");
    assert_eq!(state.0.len(), variable, "a state's variables in order");
    state.0.push(value.into());
}

fn constraint_raised(verdict: &Verdict) -> bool {
    matches!(verdict, Verdict::NextError { cause, .. } if cause.constraint())
}

fn kept(successors: &[Successor]) -> impl Iterator<Item = &Concrete> {
    successors
        .iter()
        .filter(|s| s.fate == Fate::Kept)
        .map(|s| &s.state)
}

impl Fault {
    fn of(action: Option<String>, cause: NextCause) -> Self {
        Self {
            raised: cause.raised(),
            stage: match cause.pruner() {
                None => FaultStage::Next,
                Some(Pruner::Constraint) => FaultStage::Constraint,
                Some(Pruner::ActionConstraint) => FaultStage::ActionConstraint,
            },
            site: match cause {
                NextCause::Incomplete => FaultSite::Incomplete,
                NextCause::Composed => FaultSite::Composed,
                _ if cause.constraint() => FaultSite::Counted,
                _ => FaultSite::Computing,
            },
            action: action.map(|a| op_name(&a).to_string()),
        }
    }
}

/// One build of the ordered trace walk
struct Build {
    slot: u32,
    copies: u32,
    outcome: Outcome,
    state: Vec<u64>,
}

/// What `successors` hands its sink
struct Searched {
    generated: u64,
    stopped: bool,
    kept: Vec<Vec<u64>>,
    pruned: Vec<u32>,
}

/// One engine over one module
enum Runner<'m> {
    Interp(Box<Interp<'m>>),
    Cranelift(Box<CompiledModel>, Box<TracedModel>),
}

/// A sink for the ordered trace walk on the LIR interpreter
struct Builds<'h> {
    inner: Collect<'h>,
    builds: Vec<Build>,
}

impl Sink for Builds<'_> {
    fn generated(&mut self) {
        self.inner.generated();
    }
    fn overflow(&mut self) {
        self.inner.overflow();
    }
    fn emit(&mut self, state: Value) {
        self.inner.emit(state);
    }
    fn pruned(&mut self, code: u32) {
        self.inner.pruned(code);
    }
    fn runtime(&mut self, f: HostFn, args: &[Value]) -> Result<Value, Error> {
        self.inner.runtime(f, args)
    }
    fn arena(&mut self, f: ArenaFn, args: &[Value]) -> Result<Value, Error> {
        self.inner.arena(f, args)
    }
    fn trace(&mut self, ev: Event<'_>) -> Result<bool, Error> {
        Ok(push_build(&mut self.builds, ev).is_break())
    }
}

/// Keeps a build, and stops the walk where the search stops
fn push_build(builds: &mut Vec<Build>, ev: Event<'_>) -> ControlFlow<()> {
    let Event::Build {
        slot,
        copies,
        outcome,
        state,
        ..
    } = ev
    else {
        panic!("the ordered walk reports builds alone, not {ev:?}");
    };
    builds.push(Build {
        slot,
        copies,
        outcome,
        state: state.to_vec(),
    });
    match outcome {
        Outcome::Failed { .. } | Outcome::Fork => ControlFlow::Break(()),
        Outcome::Pruned { code } if code != 0 => ControlFlow::Break(()),
        Outcome::Kept | Outcome::Pruned { .. } | Outcome::Intermediate => ControlFlow::Continue(()),
    }
}

impl<'m> Runner<'m> {
    fn new(engine: Engine, m: &'m VerifiedModule, hosts: &Hosts) -> Self {
        match engine {
            Engine::Interp => Self::Interp(Box::new(
                Interp::new(m)
                    .expect("an interpretable module")
                    .with_stack_budget(1 << 20),
            )),
            Engine::Cranelift => Self::Cranelift(
                Box::new(CompiledModel::compile_in(m, hosts).expect("Cranelift compiles")),
                Box::new(TracedModel::compile_with(m, hosts).expect("the trace walks compile")),
            ),
        }
    }

    fn scalar(it: &Interp<'_>, name: &str, s: &[u64], sink: &mut dyn Sink) -> u128 {
        it.call(name, &mut [words(s)], Some(sink))
            .unwrap_or_else(|e| panic!("{name}: {e:?}"))
            .bits()
            .expect("a scalar")
    }

    fn fingerprint(&self, hosts: &Hosts, s: &[u64]) -> (u64, u64) {
        match self {
            Self::Interp(it) => {
                let of = |name| Self::scalar(it, name, s, &mut Collect::new(hosts)) as u64;
                (of("fingerprint"), of("fingerprint_hi"))
            }
            Self::Cranelift(jit, _) => (
                jit.fingerprint(s),
                jit.fingerprint_hi(s)
                    .expect("a verdict module keys states twice"),
            ),
        }
    }

    fn check(&self, hosts: &Hosts, s: &[u64]) -> u32 {
        match self {
            Self::Interp(it) => {
                Self::scalar(it, "invariants_hold", s, &mut Collect::new(hosts)) as u32
            }
            Self::Cranelift(jit, _) => jit.invariants_hold(s),
        }
    }

    fn successors(&self, hosts: &Hosts, s: &[u64]) -> Searched {
        match self {
            Self::Interp(it) => {
                let mut sink = Collect::new(hosts);
                Self::scalar(it, "successors", s, &mut sink);
                Searched {
                    generated: sink.generated,
                    stopped: sink.overflow != 0,
                    kept: sink.kept,
                    pruned: sink.pruned,
                }
            }
            Self::Cranelift(jit, _) => {
                let mut buf = StateBuf::new(jit.words());
                jit.successors(s, &mut buf);
                Searched {
                    generated: buf.generated_count(),
                    stopped: buf.overflowed(),
                    kept: buf.states().map(<[_]>::to_vec).collect(),
                    pruned: buf.pruned().iter().map(|p| p.code).collect(),
                }
            }
        }
    }

    fn builds(&self, hosts: &Hosts, s: &[u64]) -> Vec<Build> {
        match self {
            Self::Interp(it) => {
                let mut sink = Builds {
                    inner: Collect::new(hosts),
                    builds: Vec::new(),
                };
                Self::scalar(it, TraceWalk::Ordered.name(), s, &mut sink);
                sink.builds
            }
            Self::Cranelift(_, traced) => {
                let mut builds = Vec::new();
                traced.walk(TraceWalk::Ordered, s, &mut |ev| push_build(&mut builds, ev));
                builds
            }
        }
    }
}

/// A module with the names its codes, slots and state words stand for
struct Decoder<'m> {
    m: &'m VerifiedModule,
    layout: &'m Layout,
}

impl Decoder<'_> {
    fn state(&self, s: &[u64]) -> Concrete {
        let vals = self.layout.try_decode(s);
        let vals = vals.unwrap_or_else(|why| panic!("{s:x?} is no state: {why}"));
        Concrete(vals.iter().map(|(_, v)| v.to_tla()).collect())
    }

    fn check(&self, code: u32) -> Check {
        if code == 0 {
            return Check::Holds;
        }
        let failed = decode_inv_code(code).unwrap_or_else(|| panic!("no invariant: {code:#x}"));
        let name = self.m.meta.invariant_names[failed.index].clone();
        match failed.kind {
            InvFailureKind::Violated => Check::Violated(name),
            InvFailureKind::EvalError => Check::Raised(name),
            InvFailureKind::Overflow => Check::Withheld(name),
        }
    }

    fn rejected(&self, code: u32) -> Check {
        match (code != 0).then(|| decode_pruned_code(code)) {
            None => Check::Holds,
            Some(Some(DecodedPrunedCode::Invariant(_))) => self.check(code),
            Some(other) => panic!("a check no model here makes: {other:?}"),
        }
    }

    fn ending(&self, slot: u32, code: u32, site: u64) -> Ending {
        let fault = FaultKind::from_code(code).unwrap_or_else(|| panic!("no fault: {code:#x}"));
        // the walk reports a successor left incomplete as an encoding fault at its own site
        let site = match classify_site(site) {
            SiteRef::Incomplete => FaultSite::Incomplete,
            SiteRef::Composed => FaultSite::Composed,
            SiteRef::Generated => FaultSite::Counted,
            SiteRef::EvalError
            | SiteRef::Table(_)
            | SiteRef::Fork
            | SiteRef::Truncated
            | SiteRef::None => FaultSite::Computing,
        };
        let raised = match (fault.raised(), site) {
            (Some(RaisedKind::Undefined), _) | (None, FaultSite::Incomplete) => RaisedKind::Core,
            (Some(raised), _) => raised,
            (None, _) => return Ending::Withheld(fault.cause()),
        };
        Ending::Raised(Fault {
            raised,
            stage: fault.stage(),
            site,
            action: Some(op_name(self.layout.slot_name(slot)).to_string()),
        })
    }
}

/// Whether a comparison may end at a limit of the compiled encoding
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stops {
    Refused,
    Allowed,
}

/// One comparison as it goes
struct Comparison<'a> {
    variables: &'a [String],
    decode: Decoder<'a>,
    tally: Tally,
}

type Differs = (Option<String>, StepDiff);

/// Walks `m` on `engine` beside `reference`, with effects of its own, and gives what the walk
/// met or the first step that differs
pub fn compare(
    model: &Model,
    reference: &Reference,
    m: &VerifiedModule,
    layout: &Layout,
    engine: Engine,
    stops: Stops,
) -> Result<Tally, Box<Divergence>> {
    let variables: Vec<String> = model.variables.iter().map(|v| (*v).to_string()).collect();
    compare_with(model.name, &variables, reference, m, layout, engine, stops)
}

/// Walks `m` on `engine` beside `reference` for an on-disk specification
pub fn compare_spec(
    spec: &DiskSpec,
    reference: &Reference,
    m: &VerifiedModule,
    layout: &Layout,
    engine: Engine,
    stops: Stops,
) -> Result<Tally, Box<Divergence>> {
    compare_with(
        &spec.name,
        &spec.variables,
        reference,
        m,
        layout,
        engine,
        stops,
    )
}

fn compare_with(
    name: &str,
    variables: &[String],
    reference: &Reference,
    m: &VerifiedModule,
    layout: &Layout,
    engine: Engine,
    stops: Stops,
) -> Result<Tally, Box<Divergence>> {
    let mut comparison = Comparison {
        variables,
        decode: Decoder { m, layout },
        tally: Tally::default(),
    };
    let differs = |at: At, (action, diff): Differs| {
        Box::new(Divergence {
            model: name.to_string(),
            engine,
            optimized: m.meta.optimized,
            at,
            action,
            diff,
        })
    };
    let walked = with_runtime(m, |hosts| {
        let runner = Runner::new(engine, m, hosts);
        let mut queue = comparison
            .init(reference)
            .map_err(|diff| differs(At::Init, (None, diff)))?;
        let mut fingerprints = HashMap::new();
        let mut steps = reference.steps.iter().enumerate();
        while let Some(s) = queue.pop_front() {
            let fingerprint = runner.fingerprint(hosts, &s);
            let state = comparison.decode.state(&s);
            // a state met again is one the interpreter skipped as well, unless its key is new
            if let Some(known) = fingerprints.get(&fingerprint) {
                comparison.tally.merged += usize::from(known != &state);
                continue;
            }
            fingerprints.insert(fingerprint, state.clone());
            let Some((i, step)) = steps.next() else {
                let diff = StepDiff::KeyMismatch {
                    expected: None,
                    found: Some(state.clone()),
                };
                return Err(differs(
                    At::State(reference.steps.len(), state),
                    (None, diff),
                ));
            };
            let at = |e| differs(At::State(i, step.state.clone()), e);
            if state != step.state {
                let diff = StepDiff::KeyMismatch {
                    expected: Some(step.state.clone()),
                    found: Some(state),
                };
                return Err(at((None, diff)));
            }
            comparison.tally.states += 1;
            let kept = comparison
                .step(step, &runner, hosts, &s, stops)
                .map_err(at)?;
            queue.extend(kept);
            if comparison.tally.withheld != 0 {
                return Ok(());
            }
        }
        match steps.next() {
            None => Ok(()),
            Some((i, step)) => Err(differs(
                At::State(i, step.state.clone()),
                (
                    None,
                    StepDiff::KeyMismatch {
                        expected: Some(step.state.clone()),
                        found: None,
                    },
                ),
            )),
        }
    })
    .0;
    walked.map(|()| comparison.tally)
}

impl Comparison<'_> {
    /// The initial states, which the module lists rather than computes
    fn init(&mut self, reference: &Reference) -> Result<VecDeque<Vec<u64>>, StepDiff> {
        let meta = &self.decode.m.meta;
        let init: VecDeque<Vec<u64>> = meta
            .init
            .chunks_exact(meta.words as usize)
            .map(<[_]>::to_vec)
            .collect();
        let found: Vec<Concrete> = init.iter().map(|s| self.decode.state(s)).collect();
        self.states(&reference.init, &found)?;
        same_count(reference.init_generated, meta.init_generated)?;
        self.prints(&reference.init_prints)?;
        Ok(init)
    }

    /// Compares one step, and gives the states it kept
    fn step(
        &mut self,
        step: &Step,
        runner: &Runner<'_>,
        hosts: &Hosts,
        s: &[u64],
        stops: Stops,
    ) -> Result<Vec<Vec<u64>>, Differs> {
        let plain = |diff| (None, diff);
        let check = self.decode.check(runner.check(hosts, s));
        if matches!(check, Check::Withheld(_)) && stops == Stops::Allowed {
            self.tally.withheld += 1;
            return Ok(Vec::new());
        }
        if check != step.check {
            return Err(plain(StepDiff::InvariantMismatch {
                expected: step.check.clone(),
                found: check,
            }));
        }
        self.prints(&step.check_prints).map_err(plain)?;
        match check {
            Check::Holds => {}
            Check::Violated(_) => self.tally.violated += 1,
            Check::Raised(_) => self.tally.check_raised += 1,
            Check::Withheld(_) => unreachable!("the interpreter withholds no check"),
        }
        let Some(expected) = &step.expansion else {
            return Ok(Vec::new());
        };

        // the trace walk names the actions, on effects the search never sees
        let builds = on_scratch_runtime(|| runner.builds(hosts, s));
        let searched = runner.successors(hosts, s);
        let walked = self.walked(&builds);
        let named = |diff: StepDiff| (action_of(&diff, &walked), diff);

        let withheld = match &walked.ending {
            Ending::Withheld(cause) if stops == Stops::Refused => {
                return Err(named(StepDiff::UnexpectedStop(*cause)));
            }
            Ending::Withheld(_) => true,
            Ending::Complete | Ending::Raised(_) | Ending::RejectedFailing => false,
        };
        let found: Vec<Concrete> = searched.kept.iter().map(|t| self.decode.state(t)).collect();
        let all: Vec<Concrete> = kept(&expected.successors).cloned().collect();
        // a stop without an answer leaves out what follows it, and only that
        let until = if withheld {
            found.len().min(all.len())
        } else {
            all.len()
        };
        self.states(&all[..until], &found).map_err(named)?;
        self.fates(&expected.successors, &walked, withheld)
            .map_err(named)?;
        if withheld {
            self.tally.withheld += 1;
        } else if walked.ending != expected.ending {
            return Err(named(StepDiff::FaultMismatch {
                expected: expected.ending.clone(),
                found: walked.ending.clone(),
            }));
        }
        walked.is(&searched, &found).map_err(named)?;
        if !withheld {
            self.prints(&expected.prints).map_err(plain)?;
        }
        self.tally.faults += usize::from(matches!(walked.ending, Ending::Raised(_)));
        self.tally.kept += found.len();
        self.tally.repeated += found.len() - found.iter().collect::<HashSet<_>>().len();
        Ok(searched.kept)
    }

    /// Compares what each generated successor became, the rejected ones' states too
    fn fates(
        &mut self,
        expected: &[Successor],
        walked: &Walked,
        withheld: bool,
    ) -> Result<(), StepDiff> {
        let states =
            |all: &[Successor]| -> Vec<Concrete> { all.iter().map(|s| s.state.clone()).collect() };
        let until = match withheld {
            true => walked.successors.len().min(expected.len()),
            false => expected.len(),
        };
        let expected = &expected[..until];
        self.states(&states(expected), &states(&walked.successors))?;
        for (ordinal, (a, b)) in expected.iter().zip(&walked.successors).enumerate() {
            if a.fate != b.fate {
                return Err(StepDiff::FateMismatch {
                    ordinal,
                    expected: a.fate.clone(),
                    found: b.fate.clone(),
                });
            }
            if let Fate::Rejected(check) = &a.fate {
                self.tally.rejected += 1;
                self.tally.rejected_failing += usize::from(*check != Check::Holds);
            }
        }
        Ok(())
    }

    /// Compares ordered states, repeats and all, and names how the lists differ
    fn states(&self, expected: &[Concrete], found: &[Concrete]) -> Result<(), StepDiff> {
        let same = expected.iter().zip(found).take_while(|(a, b)| a == b);
        let ordinal = same.count();
        let (a, b) = match (expected.get(ordinal), found.get(ordinal)) {
            (None, None) => return Ok(()),
            (Some(a), _) if part_of(found, expected) => {
                return Err(StepDiff::MissingSuccessor {
                    ordinal,
                    expected: a.clone(),
                });
            }
            (_, Some(b)) if part_of(expected, found) => {
                return Err(StepDiff::ExtraSuccessor {
                    ordinal,
                    found: b.clone(),
                });
            }
            (Some(a), Some(b)) => (a, b),
            (Some(_), None) | (None, Some(_)) => unreachable!("a prefix is a part"),
        };
        let sorted = |states: &[Concrete]| {
            let mut all: Vec<_> = states.iter().map(|s| s.0.clone()).collect();
            all.sort();
            all
        };
        if sorted(expected) == sorted(found) {
            return Err(StepDiff::SuccessorOrder {
                ordinal,
                expected: a.clone(),
                found: b.clone(),
            });
        }
        let values = self.variables.iter().zip(a.0.iter().zip(&b.0));
        let (variable, (expected, found)) = values
            .into_iter()
            .find(|(_, (a, b))| a != b)
            .expect("states that differ differ in a variable");
        Err(StepDiff::StateValueMismatch {
            ordinal,
            variable: variable.clone(),
            expected: expected.clone(),
            found: found.clone(),
        })
    }

    /// Compares what the model printed since the last comparison
    fn prints(&mut self, expected: &[Vec<String>]) -> Result<(), StepDiff> {
        let found = take_prints();
        let same = expected.iter().zip(&found).take_while(|(a, b)| a == b);
        let ordinal = same.count();
        self.tally.prints += ordinal;
        if ordinal == expected.len() && ordinal == found.len() {
            return Ok(());
        }
        Err(StepDiff::PrintMismatch {
            ordinal,
            expected: expected.get(ordinal).cloned(),
            found: found.get(ordinal).cloned(),
        })
    }

    fn walked(&self, builds: &[Build]) -> Walked {
        let mut walked = Walked {
            successors: Vec::new(),
            actions: Vec::new(),
            ending: Ending::Complete,
            stopped_in: None,
            pruned: Vec::new(),
        };
        for build in builds {
            let action = || self.decode.layout.slot_name(build.slot).to_string();
            let fate = match build.outcome {
                Outcome::Kept => Fate::Kept,
                Outcome::Pruned { code } => {
                    if code != 0 {
                        walked.pruned.extend((0..build.copies).map(|_| code));
                        walked.ending = Ending::RejectedFailing;
                    }
                    Fate::Rejected(self.decode.rejected(code))
                }
                Outcome::Failed { fault, site } => {
                    walked.ending = self.decode.ending(build.slot, fault, site);
                    walked.stopped_in = Some(action());
                    break;
                }
                Outcome::Fork => {
                    walked.ending = Ending::Withheld(FaultCause::EncodingLimit);
                    walked.stopped_in = Some(action());
                    break;
                }
                Outcome::Intermediate => panic!("no model here composes actions"),
            };
            for _ in 0..build.copies {
                walked.successors.push(Successor {
                    state: self.decode.state(&build.state),
                    fate: fate.clone(),
                });
                walked.actions.push(action());
            }
        }
        walked
    }
}

/// What the ordered trace walk says of one state
struct Walked {
    successors: Vec<Successor>,
    /// The action of each successor
    actions: Vec<String>,
    ending: Ending,
    stopped_in: Option<String>,
    /// The failed checks on rejected successors
    pruned: Vec<u32>,
}

impl Walked {
    /// The walk replays what the engine's own search met
    fn is(&self, searched: &Searched, found: &[Concrete]) -> Result<(), StepDiff> {
        let differs = |field, search: String, walk: String| {
            Err(StepDiff::WalkMismatch {
                field,
                search,
                walk,
            })
        };
        let kept: Vec<&Concrete> = kept(&self.successors).collect();
        if !kept.iter().copied().eq(found) {
            return differs("kept", format!("{found:?}"), format!("{kept:?}"));
        }
        if self.pruned != searched.pruned {
            return differs(
                "pruned",
                format!("{:x?}", searched.pruned),
                format!("{:x?}", self.pruned),
            );
        }
        let stopped = matches!(self.ending, Ending::Raised(_) | Ending::Withheld(_));
        if stopped != searched.stopped {
            return differs("stop", searched.stopped.to_string(), stopped.to_string());
        }
        let counted = match &self.ending {
            // the search counts a successor before the check that failed on it
            Ending::Raised(fault) => fault.site != FaultSite::Computing,
            Ending::Complete | Ending::RejectedFailing => false,
            // an encoding stop may come on either side of the count
            Ending::Withheld(_) => return Ok(()),
        };
        let counted_one = u64::from(counted);
        same_count(
            self.successors.len() as u64 + counted_one,
            searched.generated,
        )
    }
}

/// The action the engine took for what `diff` names, where it took one
fn action_of(diff: &StepDiff, walked: &Walked) -> Option<String> {
    match diff {
        StepDiff::FaultMismatch { .. } | StepDiff::UnexpectedStop(_) => walked.stopped_in.clone(),
        StepDiff::ExtraSuccessor { ordinal, .. }
        | StepDiff::SuccessorOrder { ordinal, .. }
        | StepDiff::StateValueMismatch { ordinal, .. }
        | StepDiff::FateMismatch { ordinal, .. } => walked.actions.get(*ordinal).cloned(),
        StepDiff::MissingSuccessor { .. }
        | StepDiff::GeneratedMismatch { .. }
        | StepDiff::InvariantMismatch { .. }
        | StepDiff::PrintMismatch { .. }
        | StepDiff::KeyMismatch { .. }
        | StepDiff::WalkMismatch { .. } => None,
    }
}

/// The operator an action's name calls, without its arguments
fn op_name(action: &str) -> &str {
    action.split_once('(').map_or(action, |(op, _)| op)
}

fn same_count(expected: u64, found: u64) -> Result<(), StepDiff> {
    match expected == found {
        true => Ok(()),
        false => Err(StepDiff::GeneratedMismatch { expected, found }),
    }
}

/// Whether `some` is `all` with states left out, the rest in order
fn part_of(some: &[Concrete], all: &[Concrete]) -> bool {
    let mut all = all.iter();
    some.iter().all(|s| all.any(|t| s == t))
}
