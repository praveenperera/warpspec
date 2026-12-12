//! Evaluation faults and TLC error classification shared across `warpspec-value`,
//! `warpspec-interp`, and `warpspec-gen`.

use std::fmt;

/// The start of a message for an error TLC's evaluation reports too, such as applying a
/// function outside its domain, as opposed to something an engine cannot lower.
pub const EVAL_ERROR: &str = "evaluation error: ";

/// Follows [`EVAL_ERROR`] in the message of an error a standard module's operator raised,
/// such as `\div` by zero or `Head(<<>>)`, which TLC exits 255 on where its core evaluator's
/// errors exit 75; [`eval_message`] leaves it out of every message shown.
pub const MODULE_MARK: char = '\u{1f}';

/// Which TLC exception class an evaluation error corresponds to: TLC's call-stack replay
/// catches `EvalException` separately from `FingerprintException`/`Throwable`, giving exit 14
/// for a false `Assert`, exit 255 for module `EvalException`s (such as `\div`, integer
/// overflow, `Head`/`Tail`), and exit 75 for core `Tool`/`Value` errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalErrorKind {
    /// Core `Tool`/`Value` error (`FingerprintException` / `TLCRuntimeException`, exit 75).
    Core,
    /// Java module override `EvalException` (`Integers`, `Sequences`, `FiniteSets`, etc., exit 255).
    Module,
    /// `TLC!Assert(FALSE, _)` (`EvalException(2132)`, exit 14).
    Assert,
}

impl EvalErrorKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Module => "module",
            Self::Assert => "assert",
        }
    }

    /// The class of the error message `m` reports, which is never a false `Assert`'s.
    pub fn of(m: &str) -> Self {
        match m.strip_prefix(EVAL_ERROR) {
            Some(rest) if rest.starts_with(MODULE_MARK) => Self::Module,
            _ => Self::Core,
        }
    }
}

/// Formats an error TLC's core evaluator raises, such as a function applied outside its domain.
pub fn eval_error(m: String) -> String {
    format!("{EVAL_ERROR}{m}")
}

/// Formats an error an operator of a standard module raises, such as `\div` by zero.
pub fn module_error(m: String) -> String {
    format!("{EVAL_ERROR}{MODULE_MARK}{m}")
}

/// The words of an error TLC raises, without the marks that tell its kind, or `None` for a
/// message that is no such error.
pub fn eval_message(m: &str) -> Option<&str> {
    m.strip_prefix(EVAL_ERROR)
        .map(|m| m.strip_prefix(MODULE_MARK).unwrap_or(m))
}

/// The message `m` as shown, without the mark that tells a standard module's error apart.
pub fn unmarked(m: &str) -> String {
    m.replace(MODULE_MARK, "")
}

/// Why evaluation did not produce a value: an error TLC raises too, or a construct the
/// evaluator does not decide.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Fault {
    /// TLC stops on this too, with this message (TLC's `TLCRuntimeException` / `Assert.fail` /
    /// `FingerprintException`, exit 75 in Next).
    Eval(String),
    /// [`Fault::Eval`] raised inside an operation of a composite value that the expression
    /// being evaluated built, such as comparing a member of a set enumeration written in
    /// place: TLC's replay of Init, which reports an error checking an initial state, builds
    /// that value with its source and raises the error as a `FingerprintException`, which it
    /// keeps going past, counting every initial state.
    Sourced(String),
    /// An undefined identifier or unassigned primed variable in evaluation (`EC.TLC_EVAL_ID_UNDEFINED`,
    /// code 2280), which TLC exits 151 for on an initial liveness atom.
    Undefined(String),
    /// A standard-module `EvalException` (arithmetic div-by-zero/overflow/arg errors,
    /// Sequences, FiniteSets, TLC module ops, and direct membership in `Nat`/`Int`/`STRING`/`Seq`):
    /// TLC exits 75 in Init and Init invariants, 76 in Next invariants, and 255 in Next / VIEW.
    Module(String),
    /// A standard-module `EvalException` for a result outside TLC's 32-bit integers, which
    /// TLC raises as it does [`Fault::Module`] and `--tlc-ints` alone reports with TLC's exit
    /// code: the compiled pipeline reports it as another error otherwise.
    Overflow(String),
    /// An `Assert` whose first argument is `FALSE`, which TLC stops on with this message and,
    /// computing a successor, an exit code of its own.
    Assert(String),
    /// An evaluation error in an operation whose eagerness or order TLC may defer, so TLC
    /// might raise this error too and a handoff must not silently discard it for a pass.
    MaybeEval(String),
    /// The evaluator does not decide this, so it gives no answer rather than a guess.
    Unsupported(String),
}

/// A TLC evaluation fault held inside a lazy set (`SetPredValue`) until TLC forces it.
/// Excludes `MaybeEval` and `Unsupported` by construction.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DeferredFault {
    Eval(String),
    Sourced(String),
    Undefined(String),
    Module(String),
    Overflow(String),
    Assert(String),
}

impl DeferredFault {
    /// Captures a TLC evaluation fault, returning `None` for refusals (`MaybeEval`/`Unsupported`).
    pub fn of(f: &Fault) -> Option<Self> {
        Some(match f {
            Fault::Eval(m) => Self::Eval(m.clone()),
            Fault::Sourced(m) => Self::Sourced(m.clone()),
            Fault::Undefined(m) => Self::Undefined(m.clone()),
            Fault::Module(m) => Self::Module(m.clone()),
            Fault::Overflow(m) => Self::Overflow(m.clone()),
            Fault::Assert(m) => Self::Assert(m.clone()),
            Fault::MaybeEval(_) | Fault::Unsupported(_) => return None,
        })
    }

    /// Reconstructs the underlying [`Fault`] when the lazy set is forced.
    pub fn to_fault(&self) -> Fault {
        match self {
            Self::Eval(m) => Fault::Eval(m.clone()),
            Self::Sourced(m) => Fault::Sourced(m.clone()),
            Self::Undefined(m) => Fault::Undefined(m.clone()),
            Self::Module(m) => Fault::Module(m.clone()),
            Self::Overflow(m) => Fault::Overflow(m.clone()),
            Self::Assert(m) => Fault::Assert(m.clone()),
        }
    }
}

/// An evaluation's result.
pub type R<T> = Result<T, Fault>;

impl Fault {
    pub fn eval(m: impl Into<String>) -> Self {
        Fault::Eval(m.into())
    }

    pub fn undefined(m: impl Into<String>) -> Self {
        Fault::Undefined(m.into())
    }

    /// `self` raised inside an operation of a composite value the expression being evaluated
    /// built: an error TLC raises becomes [`Fault::Sourced`].
    pub fn sourced(self) -> Self {
        match self {
            Fault::Eval(m) => Fault::Sourced(m),
            other => other,
        }
    }

    pub fn module(m: impl Into<String>) -> Self {
        Fault::Module(m.into())
    }

    pub fn overflow(m: impl Into<String>) -> Self {
        Fault::Overflow(m.into())
    }

    pub fn maybe_eval(m: impl Into<String>) -> Self {
        Fault::MaybeEval(m.into())
    }

    pub fn unsupported(m: impl Into<String>) -> Self {
        Fault::Unsupported(m.into())
    }

    /// Demotes a module `EvalException` to a generic `Eval` error, matching TLC's composite
    /// set values that catch `RuntimeException` and wrap it in `FingerprintException` (exit 75).
    pub fn demote_module(self) -> Self {
        match self {
            Fault::Module(m) | Fault::Overflow(m) | Fault::Undefined(m) => Fault::Eval(m),
            other => other,
        }
    }

    /// A runtime exception wrapped by TLC while forcing a value
    pub fn wrapped(self) -> Self {
        match self.demote_module() {
            Fault::Assert(m) | Fault::Sourced(m) => Fault::Eval(m),
            other => other,
        }
    }

    /// The message.
    pub fn message(&self) -> &str {
        match self {
            Fault::Eval(m)
            | Fault::Sourced(m)
            | Fault::Undefined(m)
            | Fault::Module(m)
            | Fault::Overflow(m)
            | Fault::Assert(m)
            | Fault::MaybeEval(m)
            | Fault::Unsupported(m) => m,
        }
    }
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::Eval(m)
            | Fault::Sourced(m)
            | Fault::Undefined(m)
            | Fault::Module(m)
            | Fault::Overflow(m)
            | Fault::Assert(m) => f.write_str(m),
            Fault::MaybeEval(m) | Fault::Unsupported(m) => write!(f, "unsupported: {m}"),
        }
    }
}

impl std::error::Error for Fault {}
