//! Why a check gave no answer

use warpspec_sema::plan::{ConfigError, Uncounted};

use crate::check::PrintLog;
use crate::error::{Fault, RecoveryGap};
use crate::eval::{Draws, Machine};
use crate::load::OutputClash;

use crate::check::limits::Limits;

/// Source of an integer literal rejected during TLC startup
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumeralSite {
    /// A loaded TLA+ module
    Spec,
    /// The model configuration
    Cfg,
}

impl NumeralSite {
    fn tlc_message(self, numeral: &str) -> String {
        match self {
            Self::Cfg => format!(
                "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.NumberFormatException\n: For input string: \"{numeral}\""
            ),
            Self::Spec => format!("TLC can't handle a number this big.\n{numeral}"),
        }
    }
}

/// Which text SANY rejects, with its messages
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecError {
    /// The modules of the specification
    Written(String),
    /// The module TLC generates for the `_POSSIBLE` predicates
    Generated(String),
}

impl From<&str> for SpecError {
    fn from(message: &str) -> Self {
        Self::Written(message.into())
    }
}

impl From<OutputClash> for Stop {
    fn from(clash: OutputClash) -> Self {
        Self::Output(clash)
    }
}

/// Why a check did not finish here
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// Startup failed after printing values or warning of the cfg's checks, before the run
    /// could hand its machine to the caller
    Startup {
        stop: Box<Stop>,
        prints: Vec<Vec<String>>,
        /// The constant-level INVARIANTs equal to TRUE TLC warned about before it stopped,
        /// each once, in the cfg's order ([`CheckMessages::constant_invariants`])
        warned: Vec<String>,
    },
    /// The search passed a limit
    Limit(String),
    /// The spec met a possible TLC evaluation error in an operation whose eagerness or order
    /// TLC may defer, so a handoff must not silently accept a compiled pass
    MaybeEval(String),
    /// The spec needs what the interpreter does not evaluate
    Unsupported(String),
    /// A random walk of a spec with no variables, which has no state to start from. TLC's
    /// simulator stops there (exit 255), where its model checker passes with zero states
    NoBehavior,
    /// The cfg's `_POSSIBLE` predicates, in a check that does not count them
    UncountedPossible(Uncounted),
    /// TLC's recovery of the counterexample may show something else
    Recovery { gap: RecoveryGap, message: String },
    /// A compiler, engine, evidence or output failure, never a fallback request
    Fault(String),
    /// A file the command would write is one it reads
    Output(OutputClash),
    /// An invariant is above state level (TLC exit 76)
    InvariantLevel { name: String, message: String },
    /// TLC finds that no behavior can violate the PROPERTYs, as it unrolls one or once it has
    /// built the liveness checks (`EC.TLC_LIVE_FORMULA_TAUTOLOGY`, TLC exit 77)
    Tautology,
    /// SANY rejects the spec (TLC exit 150)
    Spec(SpecError),
    /// TLC rejects an oversized numeral before startup
    NumberTooBig { site: NumeralSite, numeral: String },
    /// The cfg writes a set of more entries than `-maxSetSize` admits, which TLC raises as it
    /// reads the cfg, before SANY (TLC exit 255)
    OversizedCfgSet(String),
    /// The cfg does not parse, or names what the spec does not define
    Config(ConfigError),
    /// Reading or parsing the configuration failed before SANY
    ConfigFile(warpspec_syntax::cfg::ErrorKind, String),
    /// The checks require a next-state predicate the configuration omitted
    MissingNext,
    /// A configured constant check evaluated to a value other than TRUE
    ConstantCheck {
        /// TLC's message
        message: String,
    },
    /// The search kept more distinct states than `--slots` allows, where a fixed fingerprint
    /// table of that many slots fills, with what it printed before then
    TableFull(PrintLog),
    /// The search, or a value evaluation builds, would pass the memory its [`MemoryLimit`]
    /// lets it hold, or an allocation for either failed, or the interpreter's thread could not
    /// get its stack
    Memory(String),
}

impl Stop {
    /// The stop itself, without what startup showed before it
    pub fn cause(&self) -> &Stop {
        match self {
            Stop::Startup { stop, .. } => stop.cause(),
            Stop::Limit(_)
            | Stop::MaybeEval(_)
            | Stop::Unsupported(_)
            | Stop::NoBehavior
            | Stop::UncountedPossible(_)
            | Stop::Recovery { .. }
            | Stop::Fault(_)
            | Stop::Output(_)
            | Stop::InvariantLevel { .. }
            | Stop::Tautology
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
            | Stop::OversizedCfgSet(_)
            | Stop::Config(_)
            | Stop::ConfigFile(..)
            | Stop::MissingNext
            | Stop::ConstantCheck { .. }
            | Stop::TableFull(_)
            | Stop::Memory(_) => self,
        }
    }

    /// What it says
    pub fn message(&self) -> std::borrow::Cow<'_, str> {
        match self {
            Stop::NumberTooBig { site, numeral } => site.tlc_message(numeral).into(),
            Stop::Startup { stop, .. } => stop.message(),
            Stop::Limit(m)
            | Stop::MaybeEval(m)
            | Stop::Fault(m)
            | Stop::Unsupported(m)
            | Stop::Recovery { message: m, .. }
            | Stop::ConstantCheck { message: m, .. }
            | Stop::ConfigFile(_, m)
            | Stop::OversizedCfgSet(m)
            | Stop::Memory(m) => m.as_str().into(),
            Stop::Spec(SpecError::Written(m) | SpecError::Generated(m)) => m.as_str().into(),
            Stop::Config(e) => e.message.as_str().into(),
            Stop::InvariantLevel { message, .. } => message.as_str().into(),
            Stop::Tautology => {
                "Temporal formula is a tautology (its negation is unsatisfiable).".into()
            }
            Stop::NoBehavior => {
                "a spec with no variables has no initial state, so a random walk has no behavior"
                    .into()
            }
            Stop::Output(clash) => clash.to_string().into(),
            Stop::UncountedPossible(by) => format!(
                "the cfg's _POSSIBLE predicates are counted by the CPU's breadth-first search on \
                 its own, which does not combine with {}",
                by.option().unwrap_or("conform")
            )
            .into(),
            Stop::TableFull(_) => "table full".into(),
            Stop::MissingNext => {
                "The configuration file did not specify the next state predicate.".into()
            }
        }
    }

    /// The same stop without the lines the spec printed before it, for a caller that shows
    /// none of them
    pub fn without_prints(self) -> Self {
        match self {
            Stop::Startup { stop, warned, .. } => Stop::Startup {
                stop: Box::new(stop.without_prints()),
                prints: Vec::new(),
                warned,
            },
            Stop::TableFull(_) => Stop::TableFull(PrintLog::default()),
            Stop::Limit(_)
            | Stop::MaybeEval(_)
            | Stop::Unsupported(_)
            | Stop::NoBehavior
            | Stop::UncountedPossible(_)
            | Stop::Recovery { .. }
            | Stop::Fault(_)
            | Stop::Output(_)
            | Stop::InvariantLevel { .. }
            | Stop::Tautology
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
            | Stop::OversizedCfgSet(_)
            | Stop::Config(_)
            | Stop::ConfigFile(..)
            | Stop::MissingNext
            | Stop::ConstantCheck { .. }
            | Stop::Memory(_) => self,
        }
    }
}

/// Keep only the committed startup prefix. Capacity stops with a full table own their output
pub(crate) fn after_startup(m: &Machine<'_>, e: Stop) -> Stop {
    let prints: Vec<_> = m.output.prints.log().startup().cloned().collect();
    let messages = m.output.messages.borrow();
    if (prints.is_empty() && messages.constant_invariants.is_empty())
        || matches!(e, Stop::TableFull(_) | Stop::Startup { .. })
        || matches!(m.authority, crate::capability::Authority::NoEffects(_))
    {
        return e;
    }
    Stop::Startup {
        stop: Box::new(e),
        prints,
        warned: messages.constant_invariants.clone(),
    }
}

/// Normalize resource failures before attaching any output, for every execution mode
pub(crate) fn settle_result<T>(
    m: &Machine<'_>,
    limits: &Limits,
    result: Result<T, Stop>,
) -> Result<T, Stop> {
    if let Some(why) = m.limits.memory.stopped()
        && !matches!(result, Err(Stop::TableFull(_) | Stop::Fault(_)))
    {
        return Err(after_startup(m, Stop::Memory(why)));
    }
    result.map_err(|e| {
        let reason = match e {
            Stop::Unsupported(_) | Stop::Recovery { .. } | Stop::MaybeEval(_) if m.expired() => {
                Stop::Limit(limits.passed())
            }
            Stop::MaybeEval(why) if m.random.draws.get() != Draws::None => Stop::Unsupported(why),
            e => e,
        };
        after_startup(m, reason)
    })
}

/// Keep operational failures distinct when an evaluation cannot supply a verdict
pub(crate) fn stop_without_verdict(f: Fault) -> Stop {
    if f.is_refusal() {
        stop(f)
    } else {
        Stop::Unsupported(f.message().to_string())
    }
}

/// An error outside the search's own handling: one the interpreter cannot rank as TLC does
pub(crate) fn stop(f: Fault) -> Stop {
    match f {
        Fault::Internal(w) => Stop::Fault(w),
        Fault::MaybeEval(w) => Stop::MaybeEval(w),
        Fault::EffectRequired => Stop::Unsupported(f.to_string()),
        Fault::Unsupported(w) => Stop::Unsupported(w),
        Fault::Recovery(gap, message) => Stop::Recovery { gap, message },
        Fault::Eval(w)
        | Fault::Method(w)
        | Fault::Sourced(w)
        | Fault::Undefined(w)
        | Fault::Module(w)
        | Fault::Arithmetic(_, w)
        | Fault::EmptySequence(w)
        | Fault::Overflow(w)
        | Fault::Assert(w) => Stop::MaybeEval(format!("an evaluation error outside a state: {w}")),
    }
}
