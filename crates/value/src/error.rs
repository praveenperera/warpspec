//! Evaluation faults and TLC error classification shared across `warpspec-value`,
//! `warpspec-interp`, and `warpspec-gen`.

use std::fmt;

/// The start of a message for an error TLC's evaluation reports too, such as applying a
/// function outside its domain, as opposed to something an engine cannot lower.
///
/// Transitional: engines that still carry errors as strings mark them with this prefix. Parse
/// such a string once with [`Fault::from_marked`] and classify it with [`Fault::class`]
/// instead of testing the prefix again downstream.
pub const EVAL_ERROR: &str = "evaluation error: ";

/// Follows [`EVAL_ERROR`] in the message of an error a standard module's operator raised,
/// such as `\div` by zero or `Head(<<>>)`, which TLC exits 255 on where its core evaluator's
/// errors exit 75; [`eval_message`] leaves it out of every message shown.
///
/// Transitional, like [`EVAL_ERROR`]: [`FaultClass::Module`] carries the same fact as a type.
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
    /// The kind's name, as reports and tests spell it.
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
///
/// Transitional string encoding; [`Fault::into_marked`] produces it without losing a class.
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

/// TLC's message for an identifier evaluation reaches with no value, such as a primed variable
/// Next reads before it assigns it (`EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, code 2280), up
/// to the identifier.
const UNDEFINED_IDENT: &str = "In evaluation, the identifier ";

/// The rest of TLC's message for an undefined identifier, after the identifier.
const UNDEFINED_IDENT_END: &str = " is either undefined or not an operator.";

/// The identifier TLC's undefined-identifier message `m` names, or `None` when `m` is no such
/// message. `m` is the message without the [`EVAL_ERROR`] prefix.
pub fn undefined_identifier(m: &str) -> Option<&str> {
    m.strip_prefix(UNDEFINED_IDENT)
        .and_then(|m| m.strip_suffix(UNDEFINED_IDENT_END))
        .filter(|v| !v.is_empty() && !v.contains(char::is_whitespace))
}

/// The start of TLC's message for an integer result past its 32 bits
/// (`EC.TLC_MODULE_OVERFLOW`, code 2178), before the operation written out.
const OVERFLOW_PREFIX: &str = "Overflow when computing ";

/// Which Java exception TLC raises for an error, which decides how its callers catch it and
/// so which exit code the run ends with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TlcException {
    /// `util.Assert$TLCRuntimeException` (or its detailed subclass), which `util.Assert.fail`
    /// throws from TLC's core evaluator (`Tool`, `Value`): exit 75 computing a successor.
    Runtime,
    /// `tlc2.tool.FingerprintException`, which a value built with its source wraps an error
    /// in: exit 75 whatever raised the error inside it.
    Fingerprint,
    /// `tlc2.tool.EvalException`, which a standard module's Java operator throws with the
    /// module's error code: exit 255 computing a successor, or 14 for a false `Assert`.
    Eval,
}

impl TlcException {
    /// The exception's fully qualified Java class name in `tla2tools.jar`.
    pub fn java_class(self) -> &'static str {
        match self {
            Self::Runtime => "util.Assert$TLCRuntimeException",
            Self::Fingerprint => "tlc2.tool.FingerprintException",
            Self::Eval => "tlc2.tool.EvalException",
        }
    }
}

/// The class of a [`Fault`] without its operation or message: what callers match on to
/// pick TLC's exit code, cause or report, in place of testing marker characters in a string.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FaultClass {
    /// [`Fault::Eval`]: TLC's core evaluator raises it.
    Core,
    /// [`Fault::Sourced`]: raised inside a value built with its source.
    Sourced,
    /// [`Fault::Undefined`]: an identifier evaluation reaches with no value.
    Undefined,
    /// [`Fault::Module`], [`Fault::Arithmetic`] or [`Fault::EmptySequence`]: a standard module's
    /// operator raises it.
    Module,
    /// [`Fault::Overflow`]: a standard module's result past TLC's 32-bit integers.
    Overflow,
    /// [`Fault::Assert`]: a false `TLC!Assert`.
    Assert,
    /// [`Fault::MaybeEval`]: an error TLC may or may not raise, which the engine refuses.
    MaybeEval,
    /// [`Fault::Unsupported`]: a construct the engine does not decide.
    Unsupported,
    /// An internal failure that cannot be retried as a model refusal
    Internal,
}

impl FaultClass {
    /// Every class, in declaration order.
    pub const ALL: [FaultClass; 9] = [
        Self::Core,
        Self::Sourced,
        Self::Undefined,
        Self::Module,
        Self::Overflow,
        Self::Assert,
        Self::MaybeEval,
        Self::Unsupported,
        Self::Internal,
    ];

    /// The class's name, as reports and tests spell it.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Sourced => "sourced",
            Self::Undefined => "undefined",
            Self::Module => "module",
            Self::Overflow => "overflow",
            Self::Assert => "assert",
            Self::MaybeEval => "maybe-eval",
            Self::Internal => "fault",
            Self::Unsupported => "unsupported",
        }
    }

    /// Whether TLC raises an error of this class too, so it is part of TLC's answer.
    pub fn is_tlc_error(self) -> bool {
        self.tlc_exception().is_some()
    }

    /// Whether the engine gives no answer for this class rather than TLC's: exactly the
    /// classes that are not TLC errors.
    pub fn is_refusal(self) -> bool {
        !self.is_tlc_error()
    }

    /// The Java exception TLC raises for this class, or `None` for a refusal.
    pub fn tlc_exception(self) -> Option<TlcException> {
        match self {
            // `Tool` raises an undefined identifier through `util.Assert.fail(2280, ...)`
            Self::Core | Self::Undefined => Some(TlcException::Runtime),
            Self::Sourced => Some(TlcException::Fingerprint),
            // `TLC.Assert` throws `EvalException(2132)`; `Integers` throws its overflow as
            // `EvalException(2178)`
            Self::Module | Self::Overflow | Self::Assert => Some(TlcException::Eval),
            Self::MaybeEval | Self::Unsupported | Self::Internal => None,
        }
    }

    /// The legacy [`EvalErrorKind`] of this class, or `None` for a refusal.
    pub fn eval_error_kind(self) -> Option<EvalErrorKind> {
        match self {
            Self::Core | Self::Sourced | Self::Undefined => Some(EvalErrorKind::Core),
            Self::Module | Self::Overflow => Some(EvalErrorKind::Module),
            Self::Assert => Some(EvalErrorKind::Assert),
            Self::MaybeEval | Self::Unsupported | Self::Internal => None,
        }
    }
}

impl fmt::Display for FaultClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

const EFFECT_REQUIRED: &str = "evaluation requires an effect";

pub(crate) const DIVISION_BY_ZERO: &str = "The second argument of \\div is 0.";
pub(crate) const ZERO_POWER_ZERO: &str = "0^0 is undefined.";

/// Whether a fault proves the exact exception text observed by TLCExt!AssertError
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MessageProvenance {
    /// A typed operation with a verified, context-independent TLC message
    Exact(&'static str),
    /// Text for display only, including faults received through a string boundary
    Diagnostic,
}

/// Why evaluation did not produce a value: an error TLC raises too, or a construct the
/// evaluator does not decide.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Fault {
    /// TLC stops on this too, with this message (TLC's `TLCRuntimeException` / `Assert.fail` /
    /// `FingerprintException`, exit 75 in Next).
    Eval(String),
    /// A runtime error that MethodValue raises outside its operand source chain
    Method(String),
    /// [`Fault::Eval`] raised inside an operation of a composite value that the expression
    /// being evaluated built, such as comparing a member of a set enumeration written in
    /// place: TLC's replay of Init, which reports an error checking an initial state, builds
    /// that value with its source and raises the error as a `FingerprintException`, which it
    /// keeps going past, counting every initial state.
    Sourced(String),
    /// An undefined identifier or unassigned primed variable in evaluation
    /// (`EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, code 2280), which TLC exits 151 for on an
    /// initial liveness atom.
    Undefined(String),
    /// A standard-module `EvalException` (arithmetic div-by-zero/overflow/arg errors,
    /// Sequences, FiniteSets, TLC module ops, and direct membership in `Nat`/`Int`/`STRING`/`Seq`):
    /// TLC exits 75 in Init and Init invariants, 76 in Next invariants, and 255 in Next / VIEW.
    Module(String),
    /// A standard module arithmetic error with its original operation
    Arithmetic(ArithmeticFault, String),
    /// `Head` or `Tail` of the empty sequence, which `Sequences` raises as an
    /// `EvalException` of its own code (`EC.TLC_MODULE_APPLY_EMPTY_SEQ`, 2184)
    EmptySequence(String),
    /// Arithmetic overflow in a standard module (EvalException, code 2178)
    Overflow(String),
    /// An `Assert` whose first argument is `FALSE`, which TLC stops on with this message and,
    /// computing a successor, an exit code of its own.
    Assert(String),
    /// An evaluation error in an operation whose eagerness or order TLC may defer, so TLC
    /// might raise this error too and a handoff must not silently discard it for a pass.
    MaybeEval(String),
    /// The evaluator does not decide this, so it gives no answer rather than a guess.
    Unsupported(String),
    /// An internal failure that cannot be retried as a model refusal
    Internal(String),
    /// A pure probe cannot perform the requested effect
    EffectRequired,
}

/// An error TLC raises too, which is part of TLC's answer and so must be reproduced: never a
/// refusal ([`Refusal`]) or a resource stop ([`ResourceStop`]), by construction. Each variant
/// is the [`Fault`] of the same name; a lazy set (`SetPredValue`) holds one until TLC forces it
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TlcError {
    /// [`Fault::Eval`].
    Eval(String),
    /// A runtime error that MethodValue raises outside its operand source chain
    Method(String),
    /// [`Fault::Sourced`].
    Sourced(String),
    /// [`Fault::Undefined`].
    Undefined(String),
    /// [`Fault::Module`].
    Module(String),
    /// A standard module arithmetic error with its original operation
    Arithmetic(ArithmeticFault, String),
    /// [`Fault::EmptySequence`].
    EmptySequence(String),
    /// [`Fault::Overflow`].
    Overflow(String),
    /// [`Fault::Assert`].
    Assert(String),
}

impl TlcError {
    /// The nested message number TLC embeds in tool output, if the error has one
    pub fn message_code(&self) -> Option<u16> {
        Some(match self {
            Self::Assert(_) => 2132,
            Self::Arithmetic(ArithmeticFault::DivisionByZero, _) => 2179,
            Self::Arithmetic(ArithmeticFault::InvalidModulo, _) => 2169,
            Self::Arithmetic(ArithmeticFault::InvalidPower, _) => 2180,
            Self::EmptySequence(_) => 2184,
            Self::Overflow(_) => 2178,
            Self::Undefined(_) => 2280,
            Self::Eval(_) | Self::Method(_) | Self::Sourced(_) | Self::Module(_) => return None,
        })
    }

    /// The TLC error `f` is, or `None` for a refusal (`MaybeEval`, `Unsupported`,
    /// `EffectRequired`)
    pub fn of(f: &Fault) -> Option<Self> {
        f.clone().into_deferred().ok()
    }

    /// The underlying [`Fault`], as when a lazy set holding it is forced
    pub fn to_fault(&self) -> Fault {
        self.clone().into_fault()
    }

    /// The underlying [`Fault`], without copying its message.
    pub fn into_fault(self) -> Fault {
        match self {
            Self::Eval(m) => Fault::Eval(m),
            Self::Method(m) => Fault::Method(m),
            Self::Sourced(m) => Fault::Sourced(m),
            Self::Undefined(m) => Fault::Undefined(m),
            Self::Module(m) => Fault::Module(m),
            Self::Arithmetic(op, m) => Fault::Arithmetic(op, m),
            Self::EmptySequence(m) => Fault::EmptySequence(m),
            Self::Overflow(m) => Fault::Overflow(m),
            Self::Assert(m) => Fault::Assert(m),
        }
    }

    /// The check kind retained by a deferred evaluation error
    pub fn eval_error_kind(&self) -> EvalErrorKind {
        match self {
            Self::Eval(_) | Self::Method(_) | Self::Undefined(_) | Self::Sourced(_) => {
                EvalErrorKind::Core
            }
            Self::Module(_) | Self::Arithmetic(..) | Self::EmptySequence(_) | Self::Overflow(_) => {
                EvalErrorKind::Module
            }
            Self::Assert(_) => EvalErrorKind::Assert,
        }
    }

    /// The class of the fault held, which is always a TLC error.
    pub fn class(&self) -> FaultClass {
        match self {
            Self::Eval(_) | Self::Method(_) => FaultClass::Core,
            Self::Sourced(_) => FaultClass::Sourced,
            Self::Undefined(_) => FaultClass::Undefined,
            Self::Module(_) | Self::Arithmetic(..) | Self::EmptySequence(_) => FaultClass::Module,
            Self::Overflow(_) => FaultClass::Overflow,
            Self::Assert(_) => FaultClass::Assert,
        }
    }

    /// The message.
    pub fn message(&self) -> &str {
        match self {
            Self::Eval(m)
            | Self::Method(m)
            | Self::Sourced(m)
            | Self::Undefined(m)
            | Self::Module(m)
            | Self::Arithmetic(_, m)
            | Self::EmptySequence(m)
            | Self::Overflow(m)
            | Self::Assert(m) => m,
        }
    }
}

/// A [`Fault`] that is no TLC error: the engine gives no answer rather than TLC's. The other
/// half of [`Fault::into_deferred`]'s partition, so a caller that splits a fault keeps the
/// refusal's message and kind instead of collapsing it to `None`.
// no `From<Refusal>` or `From<TlcError>` for `Fault`: a second `From` into `Fault` leaves
// `?` in closures across the workspace without an inferable error type
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Refusal {
    /// A held [`Fault::MaybeEval`].
    MaybeEval(String),
    /// A held [`Fault::Unsupported`].
    Unsupported(String),
    /// An internal failure that cannot be retried as a model refusal
    Internal(String),
    /// A pure probe cannot perform the requested effect
    EffectRequired,
}

impl Refusal {
    /// The class of the refusal held, which is never a TLC error.
    pub fn class(&self) -> FaultClass {
        match self {
            Self::Internal(_) => FaultClass::Internal,
            Self::MaybeEval(_) => FaultClass::MaybeEval,
            Self::EffectRequired | Self::Unsupported(_) => FaultClass::Unsupported,
        }
    }

    /// The message.
    pub fn message(&self) -> &str {
        match self {
            Self::EffectRequired => EFFECT_REQUIRED,
            Self::Internal(m) | Self::MaybeEval(m) | Self::Unsupported(m) => m,
        }
    }

    /// The underlying [`Fault`], without copying its message.
    pub fn into_fault(self) -> Fault {
        match self {
            Self::Internal(m) => Fault::Internal(m),
            Self::MaybeEval(m) => Fault::MaybeEval(m),
            Self::EffectRequired => Fault::EffectRequired,
            Self::Unsupported(m) => Fault::Unsupported(m),
        }
    }
}

/// An evaluation's result.
pub type R<T> = Result<T, Fault>;

impl Fault {
    /// An error TLC's core evaluator raises, such as a function applied outside its domain.
    pub fn eval(m: impl Into<String>) -> Self {
        Fault::Eval(m.into())
    }

    /// An identifier evaluation reaches with no value, with the message `m`.
    pub fn undefined(m: impl Into<String>) -> Self {
        Fault::Undefined(m.into())
    }

    /// TLC's error for the identifier `name` reached with no value, such as `x'` read before
    /// Next assigns it, with TLC's exact message.
    pub fn undefined_identifier(name: &str) -> Self {
        Fault::Undefined(format!("{UNDEFINED_IDENT}{name}{UNDEFINED_IDENT_END}"))
    }

    /// `self` raised inside an operation of a composite value the expression being evaluated
    /// built: an error TLC raises becomes [`Fault::Sourced`].
    pub fn sourced(self) -> Self {
        match self {
            Fault::Eval(m) | Fault::Method(m) => Fault::Sourced(m),
            other => other,
        }
    }

    /// An error a standard module's operator raises, such as `\div` by zero.
    pub fn module(m: impl Into<String>) -> Self {
        Fault::Module(m.into())
    }

    /// `Sequences`' error for `op` (`Head` or `Tail`) applied to the empty sequence, with
    /// TLC's message.
    pub fn empty_sequence(op: &str) -> Self {
        Fault::EmptySequence(format!("Attempted to apply {op} to the empty sequence."))
    }

    /// A standard module's result past TLC's 32-bit integers.
    pub fn overflow(m: impl Into<String>) -> Self {
        Fault::Overflow(m.into())
    }

    /// TLC's error for the integer operation written `op` whose result is past TLC's 32-bit
    /// integers, with TLC's message.
    pub fn integer_overflow(op: &str) -> Self {
        #[cfg(kani)]
        use crate::integer_diagnostic as format;
        Fault::Overflow(format!("{OVERFLOW_PREFIX}{op}"))
    }

    /// A false `TLC!Assert`, with its message.
    pub fn assert(m: impl Into<String>) -> Self {
        Fault::Assert(m.into())
    }

    /// An error TLC may or may not raise, which the engine refuses rather than guess.
    pub fn maybe_eval(m: impl Into<String>) -> Self {
        Fault::MaybeEval(m.into())
    }

    /// A construct the engine does not decide.
    pub fn unsupported(m: impl Into<String>) -> Self {
        Fault::Unsupported(m.into())
    }

    /// Demotes a module `EvalException` to a generic `Eval` error, matching TLC's composite
    /// set values that catch `RuntimeException` and wrap it in `FingerprintException` (exit 75).
    pub fn demote_module(self) -> Self {
        match self {
            Fault::Module(m)
            | Fault::Arithmetic(_, m)
            | Fault::EmptySequence(m)
            | Fault::Overflow(m)
            | Fault::Undefined(m) => Fault::Eval(m),
            other => other,
        }
    }

    /// A runtime exception wrapped by TLC while forcing a value
    pub fn wrapped(self) -> Self {
        match self.demote_module() {
            Fault::Assert(m) | Fault::Method(m) | Fault::Sourced(m) => Fault::Eval(m),
            other => other,
        }
    }

    /// The fault's class, which picks TLC's exception and exit code.
    pub fn class(&self) -> FaultClass {
        match self {
            Fault::Eval(_) | Fault::Method(_) => FaultClass::Core,
            Fault::Sourced(_) => FaultClass::Sourced,
            Fault::Undefined(_) => FaultClass::Undefined,
            Fault::Module(_) | Fault::Arithmetic(..) | Fault::EmptySequence(_) => {
                FaultClass::Module
            }
            Fault::Overflow(_) => FaultClass::Overflow,
            Fault::Assert(_) => FaultClass::Assert,
            Fault::Internal(_) => FaultClass::Internal,
            Fault::MaybeEval(_) => FaultClass::MaybeEval,
            Fault::EffectRequired | Fault::Unsupported(_) => FaultClass::Unsupported,
        }
    }

    /// Evidence for an exact string comparison, independent of exit classification
    pub fn message_provenance(&self) -> MessageProvenance {
        use MessageProvenance::{Diagnostic, Exact};
        // string-only faults lose the operation that produced them, even if their
        // text happens to coincide with a verified message
        match self {
            Self::Arithmetic(ArithmeticFault::DivisionByZero, m) if m == DIVISION_BY_ZERO => {
                Exact(DIVISION_BY_ZERO)
            }
            Self::Arithmetic(ArithmeticFault::InvalidPower, m) if m == ZERO_POWER_ZERO => {
                Exact(ZERO_POWER_ZERO)
            }
            _ => Diagnostic,
        }
    }

    /// Whether TLC raises this error too, so it is part of TLC's answer.
    pub fn is_tlc_error(&self) -> bool {
        self.class().is_tlc_error()
    }

    /// Whether the engine gives no answer here rather than TLC's.
    pub fn is_refusal(&self) -> bool {
        self.class().is_refusal()
    }

    /// Splits the fault into a TLC error a lazy value may hold until TLC forces it, or the
    /// refusal it is, keeping the message either way.
    pub fn into_deferred(self) -> Result<TlcError, Refusal> {
        match self {
            Fault::Eval(m) => Ok(TlcError::Eval(m)),
            Fault::Method(m) => Ok(TlcError::Method(m)),
            Fault::Sourced(m) => Ok(TlcError::Sourced(m)),
            Fault::Undefined(m) => Ok(TlcError::Undefined(m)),
            Fault::Module(m) => Ok(TlcError::Module(m)),
            Fault::Arithmetic(op, m) => Ok(TlcError::Arithmetic(op, m)),
            Fault::EmptySequence(m) => Ok(TlcError::EmptySequence(m)),
            Fault::Overflow(m) => Ok(TlcError::Overflow(m)),
            Fault::Assert(m) => Ok(TlcError::Assert(m)),
            Fault::Internal(m) => Err(Refusal::Internal(m)),
            Fault::MaybeEval(m) => Err(Refusal::MaybeEval(m)),
            Fault::EffectRequired => Err(Refusal::EffectRequired),
            Fault::Unsupported(m) => Err(Refusal::Unsupported(m)),
        }
    }

    /// The fault a lazy value held, raised now that TLC forces the value.
    pub fn from_deferred(f: TlcError) -> Self {
        f.into_fault()
    }

    /// Parses an engine's legacy string error once at its boundary: a message marked with
    /// [`EVAL_ERROR`] (and [`MODULE_MARK`]) becomes the TLC error it encodes, recognizing
    /// TLC's undefined-identifier and integer-overflow messages, and any other message is a
    /// refusal ([`Fault::Unsupported`]). The string encoding cannot tell `Sourced`, `Assert`
    /// or `MaybeEval` apart, so it never yields them.
    pub fn from_marked(m: String) -> Self {
        let Some(rest) = m.strip_prefix(EVAL_ERROR) else {
            return Fault::Unsupported(m);
        };
        if let Some(rest) = rest.strip_prefix(MODULE_MARK) {
            if rest.starts_with(OVERFLOW_PREFIX) {
                return Fault::Overflow(rest.to_string());
            }
            return Fault::Module(rest.to_string());
        }
        if undefined_identifier(rest).is_some() {
            return Fault::Undefined(rest.to_string());
        }
        Fault::Eval(rest.to_string())
    }

    /// The legacy string encoding of the fault, for an engine that still carries errors as
    /// strings, or the fault itself back when that encoding would lose its class or message:
    /// `Ok(s)` holds exactly when [`Fault::from_marked`] gives `self` back from `s`.
    pub fn into_marked(self) -> Result<String, Self> {
        let s = match &self {
            Fault::Eval(m) | Fault::Method(m) | Fault::Undefined(m) => eval_error(m.clone()),
            Fault::Module(m) | Fault::Overflow(m) => module_error(m.clone()),
            Fault::Internal(_) | Fault::EffectRequired => return Err(self),
            Fault::Unsupported(m) => m.clone(),
            Fault::Arithmetic(..)
            | Fault::EmptySequence(_)
            | Fault::Sourced(_)
            | Fault::Assert(_)
            | Fault::MaybeEval(_) => {
                return Err(self);
            }
        };
        if Fault::from_marked(s.clone()) == self {
            Ok(s)
        } else {
            Err(self)
        }
    }

    /// The message.
    pub fn message(&self) -> &str {
        match self {
            Fault::Eval(m)
            | Fault::Method(m)
            | Fault::Sourced(m)
            | Fault::Undefined(m)
            | Fault::Module(m)
            | Fault::Arithmetic(_, m)
            | Fault::EmptySequence(m)
            | Fault::Overflow(m)
            | Fault::Assert(m)
            | Fault::MaybeEval(m)
            | Fault::Internal(m)
            | Fault::Unsupported(m) => m,
            Fault::EffectRequired => EFFECT_REQUIRED,
        }
    }
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::Eval(m)
            | Fault::Method(m)
            | Fault::Sourced(m)
            | Fault::Undefined(m)
            | Fault::Module(m)
            | Fault::Arithmetic(_, m)
            | Fault::EmptySequence(m)
            | Fault::Overflow(m)
            | Fault::Assert(m) => f.write_str(m),
            Fault::EffectRequired => f.write_str(EFFECT_REQUIRED),
            Fault::Internal(m) => write!(f, "internal error: {m}"),
            Fault::MaybeEval(m) | Fault::Unsupported(m) => write!(f, "unsupported: {m}"),
        }
    }
}

impl std::error::Error for Fault {}

// descriptive failures from lowering are refusals. Only explicit constructors
// can report a TLC error, even when input text looks like a diagnostic
impl From<String> for Fault {
    fn from(message: String) -> Self {
        Self::Unsupported(message)
    }
}

impl From<&str> for Fault {
    fn from(message: &str) -> Self {
        Self::unsupported(message)
    }
}

/// The arithmetic error that a standard module raised before returning a result
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArithmeticFault {
    /// Division by zero
    DivisionByZero,
    /// Nonpositive modulo divisor
    InvalidModulo,
    /// Negative exponent or zero raised to zero
    InvalidPower,
}

impl fmt::Display for TlcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message())
    }
}

impl std::error::Error for TlcError {}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EffectRequired => f.write_str(EFFECT_REQUIRED),
            Self::Internal(m) => write!(f, "internal error: {m}"),
            Self::MaybeEval(m) | Self::Unsupported(m) => write!(f, "unsupported: {m}"),
        }
    }
}

impl std::error::Error for Refusal {}

/// A limit of the engine, not of TLC, that stops it before it reaches TLC's answer: the check
/// stops rather than refuse a construct or report a TLC error
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ResourceStop {
    /// The run's time limit passed
    Deadline,
    /// Building more would pass the memory the check may hold; the message says what
    Memory(String),
    /// A table of fixed capacity, such as an intern arena's, is full
    Capacity {
        /// The table, as messages name it
        table: &'static str,
    },
    /// A value larger than the engine builds, such as `SUBSET` of a large set listed
    TooLarge {
        /// What was being built
        what: &'static str,
        /// How large it would be
        size: u64,
    },
    /// A value that does not fit the width its packed encoding gives it
    Encoding(String),
}

impl fmt::Display for ResourceStop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Deadline => f.write_str("evaluation passed the time limit"),
            Self::Memory(why) => write!(f, "stopped short of the memory the check may hold: {why}"),
            Self::Capacity { table } => write!(f, "the {table} table is full"),
            Self::TooLarge { what, size } => write!(f, "{what} of {size} is too large"),
            Self::Encoding(why) => write!(f, "a value does not fit its encoding: {why}"),
        }
    }
}

impl std::error::Error for ResourceStop {}

impl ResourceStop {
    /// The stop as the legacy [`Fault`] channel carries it, which has no variant for a stop: a
    /// refusal ([`Fault::Unsupported`]) with the stop's message. Either way the engine gives
    /// no answer, and a stop is never a TLC error
    pub fn into_fault(self) -> Fault {
        Fault::Unsupported(self.to_string())
    }
}

/// Why an engine gives no answer at all rather than TLC's: a refusal or a resource stop. No
/// construct that catches TLC's errors (such as `TLCExt!AssertError`) may catch it, so a
/// caller gets it apart from any [`TlcError`] it may catch ([`Failure::catch`])
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NoAnswer {
    /// The engine cannot guarantee TLC's exact semantics here
    Refusal(Refusal),
    /// A limit of the engine stopped it
    Stop(ResourceStop),
}

impl NoAnswer {
    /// The legacy [`Fault`] for it, which is always a refusal's
    pub fn into_fault(self) -> Fault {
        match self {
            Self::Refusal(r) => r.into_fault(),
            Self::Stop(s) => s.into_fault(),
        }
    }
}

impl fmt::Display for NoAnswer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refusal(r) => r.fmt(f),
            Self::Stop(s) => s.fmt(f),
        }
    }
}

impl std::error::Error for NoAnswer {}

/// Why evaluation produced no value, split by who owns the answer: TLC's error, which must be
/// reproduced, a refusal, after which another engine must decide, or a stop of this engine.
/// Unlike [`Fault`] the three are apart in the type, so code that handles TLC's errors
/// cannot take a refusal or a stop for one
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Failure {
    /// TLC raises this error too
    Tlc(TlcError),
    /// The engine cannot guarantee TLC's exact semantics here
    Refusal(Refusal),
    /// A limit of the engine stopped it
    Stop(ResourceStop),
}

impl Failure {
    /// The TLC error a construct that catches TLC's errors may catch, or else what gives no
    /// answer, which it must pass on
    pub fn catch(self) -> Result<TlcError, NoAnswer> {
        match self {
            Self::Tlc(e) => Ok(e),
            Self::Refusal(r) => Err(NoAnswer::Refusal(r)),
            Self::Stop(s) => Err(NoAnswer::Stop(s)),
        }
    }

    /// Whether TLC raises this error too, so it is part of TLC's answer
    pub fn is_tlc_error(&self) -> bool {
        matches!(self, Self::Tlc(_))
    }

    /// The legacy [`Fault`]: a TLC error or refusal as itself, and a stop as a refusal
    /// ([`ResourceStop::into_fault`])
    pub fn into_fault(self) -> Fault {
        match self {
            Self::Tlc(e) => e.into_fault(),
            Self::Refusal(r) => r.into_fault(),
            Self::Stop(s) => s.into_fault(),
        }
    }
}

impl From<TlcError> for Failure {
    fn from(e: TlcError) -> Self {
        Self::Tlc(e)
    }
}

impl From<Refusal> for Failure {
    fn from(r: Refusal) -> Self {
        Self::Refusal(r)
    }
}

impl From<ResourceStop> for Failure {
    fn from(s: ResourceStop) -> Self {
        Self::Stop(s)
    }
}

impl From<NoAnswer> for Failure {
    fn from(n: NoAnswer) -> Self {
        match n {
            NoAnswer::Refusal(r) => Self::Refusal(r),
            NoAnswer::Stop(s) => Self::Stop(s),
        }
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Tlc(e) => e.fmt(f),
            Self::Refusal(r) => r.fmt(f),
            Self::Stop(s) => s.fmt(f),
        }
    }
}

impl std::error::Error for Failure {}

impl Fault {
    /// Splits the legacy fault by who owns the answer. The legacy channel has no stop: the
    /// evaluator's deadline and memory limits still travel as [`Fault::Unsupported`], so they
    /// come back as refusals, which, like stops, are never caught as TLC errors
    pub fn split(self) -> Failure {
        match self.into_deferred() {
            Ok(e) => Failure::Tlc(e),
            Err(r) => Failure::Refusal(r),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splitting_a_fault_keeps_tlc_errors_apart_from_refusals() {
        let tlc = Fault::empty_sequence("Head");
        assert_eq!(
            tlc.clone().split(),
            Failure::Tlc(TlcError::EmptySequence(
                "Attempted to apply Head to the empty sequence.".into()
            ))
        );
        assert_eq!(tlc.class(), FaultClass::Module);
        assert_eq!(tlc.clone().split().into_fault(), tlc);
        assert_eq!(
            Fault::maybe_eval("deferred").split().catch(),
            Err(NoAnswer::Refusal(Refusal::MaybeEval("deferred".into())))
        );
        assert_eq!(
            Fault::EffectRequired.split().catch(),
            Err(NoAnswer::Refusal(Refusal::EffectRequired))
        );
        for f in [
            Fault::eval("e"),
            Fault::Method("m".into()),
            Fault::Sourced("s".into()),
            Fault::undefined("u"),
            Fault::module("m"),
            Fault::Arithmetic(ArithmeticFault::DivisionByZero, DIVISION_BY_ZERO.into()),
            Fault::overflow("o"),
            Fault::assert("a"),
            Fault::maybe_eval("x"),
            Fault::unsupported("y"),
            Fault::EffectRequired,
        ] {
            let split = f.clone().split();
            assert_eq!(split.is_tlc_error(), f.is_tlc_error(), "{f:?}");
            assert_eq!(split.into_fault(), f);
        }
    }

    #[test]
    fn a_stop_is_never_caught_as_a_tlc_error() {
        let stop = Failure::from(ResourceStop::Capacity { table: "value" });
        assert!(!stop.is_tlc_error());
        assert_eq!(
            stop.clone().catch(),
            Err(NoAnswer::Stop(ResourceStop::Capacity { table: "value" }))
        );
        let fault = stop.into_fault();
        assert_eq!(fault, Fault::Unsupported("the value table is full".into()));
        assert!(fault.is_refusal());
        assert_eq!(
            Failure::from(NoAnswer::Stop(ResourceStop::Deadline)),
            Failure::Stop(ResourceStop::Deadline)
        );
    }
}
