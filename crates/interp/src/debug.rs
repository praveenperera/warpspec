//! Interactive traversal of one behavior using the interpreter's action enumerator

use std::collections::HashMap;
use std::path::Path;

use crate::action::{Act, Sink, Succ, enumerate_init, enumerate_named};
use crate::check::{StartupFail, run_startup};
use crate::conform::state_kept;
use crate::early::Known;
use crate::error::Fault;
use crate::eval::{Ctx, Machine, Register, STACK, St, Stage};
use crate::ir::OpDef;
use crate::load::{LoadMode, Program, load, load_for_worker};
use crate::par::{decode_state, encode_state, value_holds_opaque};
use crate::value::Cutoff;
use crate::{MemoryLimit, Options, Stop};
pub use warpspec_value::Value;

/// Stack size required by the interpreter thread hosting a debug session
pub const STACK_SIZE: usize = STACK;

/// A loaded model with file and process effects disabled
pub struct Model(Program);

/// One forward path, retaining the original values for stepping back and evaluating watches
pub struct PathRun<'p> {
    machine: Machine<'p>,
    frames: Vec<Frame>,
    end: End,
}

enum End {
    Open,
    Pruned,
    Loop(usize),
}

/// One state and the action that reached it
struct Frame {
    state: Vec<Value>,
    action: String,
    call: Option<String>,
    /// TLC's registers as computing this state left them
    regs: Vec<(Register, Value)>,
}

/// What to select from an enumeration of Init or Next
pub enum Select<'a> {
    /// The first state allowed by state and action constraints
    First,
    /// A complete state recorded in a warpspec report or a TLC JSON trace
    Recorded {
        /// Action name, absent for the initial state
        action: Option<&'a dyn RecordedAction>,
        /// Values by variable name
        values: &'a dyn RecordedValues,
    },
}

/// The action label and optional arguments of a recorded transition
pub trait RecordedAction {
    /// Match an operator name and its application in TLA+ notation
    fn matches(&self, name: &str, call: Option<&str>) -> bool;
}

impl RecordedAction for String {
    fn matches(&self, name: &str, call: Option<&str>) -> bool {
        self == name || Some(self.as_str()) == call
    }
}

/// The step that closes a recorded lasso
#[derive(Clone, Copy)]
pub enum Closing<'a> {
    /// Implicit stuttering on the last state, which no action of the spec takes
    Stuttering,
    /// A step of the spec's next-state relation, which must be enabled and reach the target
    Action(&'a dyn RecordedAction),
}

/// A recorded state compared with candidate values from the running interpreter
pub trait RecordedValues {
    /// Check the variable count and every variable against the recorded state
    fn matches(&self, vars: &[String], state: &[Value]) -> bool;

    /// Whether a lossy encoding requires checking for more than one possible match
    fn lossy(&self) -> bool;
}

struct ClosingState<'a>(&'a [Value]);

impl RecordedValues for ClosingState<'_> {
    fn matches(&self, _: &[String], state: &[Value]) -> bool {
        self.0 == state
    }

    fn lossy(&self) -> bool {
        false
    }
}

fn fault(f: Fault) -> Stop {
    Stop::Unsupported(f.message().into())
}

// a watch draws as the session does, so its startup computes what the session's did
fn start<'p>(program: &'p Program, seed: Option<&Machine<'_>>) -> Result<Machine<'p>, Stop> {
    let mut m = Machine::with_limits(program, Cutoff::default(), MemoryLimit::default(), STACK);
    if let Some(from) = seed {
        m.share_seed(from);
    }
    if let Some(StartupFail::Assumption { message } | StartupFail::SpecError { message }) =
        run_startup(&m, program)?
    {
        return Err(Stop::Spec(message));
    }
    Ok(m)
}

impl Model {
    /// Load the spec with a check's settings, which `TLCGet`, module lookup and the order of
    /// strings read; the spec still writes no file and starts no process
    pub fn open(spec: &Path, cfg: &Path, opts: Options) -> Result<Self, Stop> {
        let opts = Options {
            effects: Default::default(),
            coverage: false,
            dump: None,
            continue_search: false,
            ..opts
        };
        load(spec, cfg, &opts, LoadMode::Conform).map(Self)
    }

    /// Start before Init, with an empty history
    pub fn start(&self) -> Result<PathRun<'_>, Stop> {
        Ok(PathRun {
            machine: start(&self.0, None)?,
            frames: Vec::new(),
            end: End::Open,
        })
    }
}

impl PathRun<'_> {
    /// Append a state, returning false at a dead end and an error for unmatched replay data
    pub fn advance(&mut self, select: Select<'_>) -> Result<bool, Stop> {
        let recorded = matches!(select, Select::Recorded { .. });
        let Some((frame, kept)) = self.select(select)? else {
            if recorded {
                return Err(Stop::Spec(format!(
                    "trace state {} does not match this spec",
                    self.count() + 1
                )));
            }
            return Ok(false);
        };
        let m = &self.machine;
        // restore the selected candidate's registers in case ambiguity checking evaluated
        // later candidates that mutated registers
        *m.regs.borrow_mut() = frame.regs.iter().cloned().collect();
        if m.prog.uses_trace {
            let rec = m.state_record(&frame.state).map_err(fault)?;
            m.trace_prefix
                .borrow_mut()
                .get_or_insert_default()
                .push(rec);
        }
        self.frames.push(frame);
        if !kept {
            self.end = End::Pruned;
        }
        Ok(true)
    }

    /// Validate a recorded closing step and use its zero-based target for primed watches
    pub fn close(&mut self, index: usize, step: Closing<'_>) -> Result<(), Stop> {
        if !matches!(self.end, End::Open) || index >= self.count() {
            return Err(Stop::Spec("invalid trace cycle".into()));
        }
        match step {
            // every state may stutter, so only its target needs checking
            Closing::Stuttering if index + 1 == self.count() => {}
            Closing::Stuttering => return Err(Stop::Spec("invalid trace cycle".into())),
            Closing::Action(action) => {
                let selected = self.select(Select::Recorded {
                    action: Some(action),
                    values: &ClosingState(&self.frames[index].state),
                })?;
                if !matches!(selected, Some((_, true))) {
                    return Err(Stop::Spec("invalid closing action".into()));
                }
            }
        }
        self.end = End::Loop(index);
        Ok(())
    }

    /// Zero-based target of a replay's closing step
    pub fn loop_target(&self) -> Option<usize> {
        match self.end {
            End::Loop(index) => Some(index),
            _ => None,
        }
    }

    fn select(&self, select: Select<'_>) -> Result<Option<(Frame, bool)>, Stop> {
        if !matches!(self.end, End::Open) {
            return Err(Stop::Spec("trace extends beyond its last state".into()));
        }
        let m = &self.machine;
        let prog = m.prog;
        let level = self.frames.len() as u64;
        let cur = self.frames.last().map(|f| f.state.as_slice());
        m.level.set(level);
        m.stage.set(if cur.is_some() {
            Stage::Search
        } else {
            Stage::Init
        });
        if let Some(state) = cur
            && prog.uses_random_search
        {
            m.seed_state_rng(state);
        }
        let mut selected: Option<(Frame, bool)> = None;
        let mut emit = |t: Succ<'_>, act: &Act, _: &Known| {
            let state: Vec<_> = t.iter().cloned().collect();
            // TLC checks invariants on pruned states, so a replay can end at one
            let kept = state_kept(m, prog, cur, &state, level + 1)?;
            if !kept && matches!(select, Select::First) {
                return Ok(true);
            }
            let label = act.label();
            let action = if cur.is_none() {
                prog.spec_info
                    .inits
                    .as_deref()
                    .and_then(|entries| entries.first())
                    .map_or_else(|| "Init".into(), |entry| entry.name.clone())
            } else {
                label.name.to_string()
            };
            let call = label.call();
            if let Select::Recorded {
                action: want,
                values,
            } = select
            {
                if want.is_some_and(|expected| !expected.matches(&action, call.as_deref())) {
                    return Ok(true);
                }
                if !values.matches(&prog.vars, &state) {
                    return Ok(true);
                }
                if let Some((prev, was_kept)) = &selected
                    && (prev.state != state || *was_kept != kept || prev.call != call)
                {
                    return Err(Fault::unsupported("ambiguous state in replay trace"));
                }
            }
            if state.iter().any(value_holds_opaque) {
                return Err(Fault::unsupported("debugging an opaque lazy value"));
            }
            if selected.is_none() {
                let regs = m
                    .regs
                    .borrow()
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                selected = Some((
                    Frame {
                        state,
                        action,
                        call,
                        regs,
                    },
                    kept,
                ));
            }
            Ok(matches!(select, Select::Recorded { values, .. } if values.lossy()))
        };
        let mut sink = Sink::new(&mut emit);
        let mut buf = vec![None; prog.vars.len()];
        match cur {
            None => {
                let init = prog
                    .init
                    .as_ref()
                    .ok_or_else(|| Stop::Config("no initial predicate".into()))?;
                enumerate_init(m, init, &mut buf, &mut sink, None)
            }
            Some(s) => {
                enumerate_named(m, &prog.next, &None, s, &mut buf, "Next", &mut sink).map(|_| ())
            }
        }
        .map_err(|e| fault(e.fault))?;
        Ok(selected)
    }

    /// Number of recorded states, including any past the selected frame
    pub fn count(&self) -> usize {
        self.frames.len()
    }

    /// A recorded action and its optional call with arguments, indexed from zero
    pub fn action(&self, index: usize) -> Option<(&str, Option<&str>)> {
        self.frames
            .get(index)
            .map(|f| (f.action.as_str(), f.call.as_deref()))
    }

    /// State variables in declaration order as TLA+ text
    pub fn variables(&self, index: usize) -> Option<impl Iterator<Item = (&str, String)>> {
        let f = self.frames.get(index)?;
        Some(
            self.machine
                .prog
                .vars
                .iter()
                .zip(&f.state)
                .map(|(name, v)| (name.as_str(), v.to_string())),
        )
    }

    /// First earlier occurrence of this state, if any
    pub fn repeated(&self, index: usize) -> Option<usize> {
        let f = self.frames.get(index)?;
        self.frames[..index].iter().position(|p| p.state == f.state)
    }

    /// Evaluate an expression in a separate interpreter with the captured modules and cfg
    ///
    /// The caller provides an empty scratch directory for the watch module. State values
    /// cross the same interner boundary as parallel workers, keeping model values distinct
    /// from strings and preventing watch effects from altering the running behavior
    pub fn evaluate(&self, index: usize, expression: &str, scratch: &Path) -> Result<String, Stop> {
        let original = self.machine.prog;
        let snapshot = original
            .worker_snapshot
            .as_ref()
            .ok_or_else(|| Stop::Unsupported("missing module snapshot".into()))?;
        // keep root-local definitions visible to both the watch and the original config
        let mut name = String::from("_Watch");
        while original.interner.get(&name).is_some() {
            name.push('_');
        }
        let mut source = snapshot.root_text.clone();
        let end = warpspec_syntax::module_end(&source)
            .ok_or_else(|| Stop::Spec("missing module delimiter".into()))?;
        source.insert_str(end, &format!("\n{name} == (\n{expression}\n)\n"));
        let path = scratch.join(&snapshot.root_file);
        std::fs::write(&path, source).map_err(|e| Stop::Config(e.to_string()))?;
        let prog = load_for_worker(&path, snapshot, &original.interner.names())?;
        if prog.vars != original.vars || index >= self.frames.len() {
            return Err(Stop::Spec("invalid watch context".into()));
        }
        let watch = prog
            .ops
            .iter()
            .find(|op| op.name == name)
            .ok_or_else(|| Stop::Spec("missing watch expression".into()))?;
        let copy_values = |values: &[Value]| {
            if values.iter().any(value_holds_opaque) {
                return Err(Stop::Unsupported(
                    "debugging an opaque lazy value".into(),
                ));
            }
            let mut bytes = Vec::new();
            encode_state(&mut bytes, values, 0, &mut false);
            decode_state(
                &bytes,
                None,
                values.len(),
                &[],
                &prog.interner,
                self.machine.budget(),
            )
            .map(|list| list.to_vec())
            .map_err(fault)
        };
        // the session's startup may have drawn a random value or read a register
        let mut originals: HashMap<&str, Vec<&OpDef>> = HashMap::new();
        for op in &original.ops {
            originals.entry(op.name.as_str()).or_default().push(op);
        }
        let mut seen: HashMap<&str, usize> = HashMap::new();
        for op in &prog.ops {
            let n = seen.entry(op.name.as_str()).or_default();
            let Some(from) = originals.get(op.name.as_str()).and_then(|ops| ops.get(*n)) else {
                continue;
            };
            *n += 1;
            if let Some(v) = &*from.memo.borrow() {
                if !value_holds_opaque(v) {
                    *op.memo.borrow_mut() = copy_values(std::slice::from_ref(v))?.pop();
                } else if from.effectful {
                    return Err(Stop::Unsupported(
                        "debugging an opaque lazy value".into(),
                    ));
                }
            }
            if let Some(sets) = &*from.rec_dom.borrow() {
                if !sets.iter().any(value_holds_opaque) {
                    *op.rec_dom.borrow_mut() = Some(copy_values(sets)?);
                } else if from.effectful {
                    return Err(Stop::Unsupported(
                        "debugging an opaque lazy value".into(),
                    ));
                }
            }
        }
        let m = start(&prog, Some(&self.machine))?;
        let (keys, values): (Vec<_>, Vec<_>) = self.frames[index].regs.iter().cloned().unzip();
        let keys = keys
            .into_iter()
            .map(|k| match k {
                Register::Index(i) => Ok(Register::Index(i)),
                Register::Named(a) => copy_values(&[Value::Str(a)]).and_then(|v| match v.first() {
                    Some(Value::Str(a)) => Ok(Register::Named(a.clone())),
                    _ => Err(Stop::Spec("invalid register".into())),
                }),
            })
            .collect::<Result<Vec<_>, _>>()?;
        *m.regs.borrow_mut() = keys.into_iter().zip(copy_values(&values)?).collect();
        m.stage.set(Stage::Search);
        m.level.set(index as u64 + 1);
        let copy = |frame: &Frame| copy_values(&frame.state);
        let state = copy(&self.frames[index])?;
        let next = self
            .frames
            .get(index + 1)
            .or_else(|| self.loop_target().map(|target| &self.frames[target]))
            .map(copy)
            .transpose()?;
        let cx = Ctx {
            cur: St::Full(&state),
            next: next.as_deref().map_or(St::None, St::Full),
            ..Ctx::CONSTANT
        };
        let prefix = self.frames[..=index]
            .iter()
            .map(|f| m.state_record(&copy(f)?).map_err(fault))
            .collect::<Result<Vec<_>, _>>()?;
        m.trace_prefix.replace(Some(prefix));
        m.eval(&watch.body, &None, &cx)
            .and_then(|v| v.to_tla_string(m.budget()))
            .map_err(fault)
    }
}
