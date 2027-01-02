//! The errors and stops a program can report, each with its place in the spec

use crate::pipeline::DeclineRule;
use warpspec_abi::{FaultCause, FaultKind};
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::{OpError, OpErrorClass};

use super::super::admission::{Admission, Guard, PathTrap};
use super::super::core_ir::SiteCause;
use super::super::types::{CoreVal, DeclineReason, FaultSiteId, TrapReason};
use super::outcome::{Fails, Halt, decline};
use super::{OperandOrder, R, Spec, static_bool};

/// What an error raised at a point does to the run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Raising {
    /// TLC reports it there
    Own,
    /// FastTool tests temporal atoms without attaching sources to composite values
    Liveness,
    /// Inside a filter's member test or a TLCEval, which turn an `EvalException`, such as a
    /// module's error or a false Assert, into a core evaluation error and pass on an undefined
    /// identifier's
    Demoted,
    /// Inside an operation on a composite set TLC gave a source, which wraps every runtime
    /// exception as a core evaluation error, an undefined identifier's too
    Sourced,
    /// In an entry of a function TLC may leave unbuilt or build later, where the point says
    /// nothing of when, or whether, TLC reports it: the run stops without an answer
    Entry,
    /// In a walk of a set TLC may list in another order, where which member fails first, or
    /// whether TLC reaches one that does, is not known: the run stops without an answer
    Unordered,
    /// In a test TLC makes only of a function it has not built, where the syntax does not tell
    /// whether it has: the run stops without an answer
    Unsettled,
    /// In a VIEW, which TLC evaluates to fingerprint a state: a function built there has no
    /// source to wrap with, so an error in an entry keeps its class
    Fingerprint,
    /// TLCEval wraps errors in a VIEW but still forces entries while fingerprinting
    FingerprintDemoted,
}

impl Raising {
    /// Both VIEW contexts use the permuted state and have no runtime arena
    pub(super) fn is_fingerprint(self) -> bool {
        matches!(self, Self::Fingerprint | Self::FingerprintDemoted)
    }

    /// A composite value wraps errors only when TLC attached a source
    pub(super) fn source_demoted(self) -> Self {
        match self {
            Self::Own | Self::Demoted => Self::Sourced,
            Self::Liveness
            | Self::Sourced
            | Self::Entry
            | Self::Unordered
            | Self::Unsettled
            | Self::Fingerprint
            | Self::FingerprintDemoted => self,
        }
    }

    /// TLC's SetPredValue.member and EvaluatingValue.eval catch the error and raise their own,
    /// even without a source
    pub(super) fn caught(self) -> Self {
        match self {
            Self::Own | Self::Liveness | Self::Demoted => Self::Demoted,
            Self::Sourced => Self::Sourced,
            Self::Fingerprint | Self::FingerprintDemoted => Self::FingerprintDemoted,
            Self::Entry | Self::Unordered | Self::Unsettled => self,
        }
    }

    /// Inside an entry of a function TLC builds here
    pub(super) fn entry(self) -> Self {
        match self {
            Self::Own | Self::Liveness | Self::Demoted | Self::Sourced | Self::Entry => Self::Entry,
            Self::Unordered | Self::Unsettled | Self::Fingerprint | Self::FingerprintDemoted => {
                self
            }
        }
    }

    /// Whether a value already evaluated on a dominating path under `self` satisfies a later
    /// use under `needed`. An evaluation that came to its end raised nothing, so it does not
    /// matter how TLC reports an error at either point, as long as `self` reports a real one:
    /// a use that reports a real error has to follow one that would have
    pub(super) fn satisfies(self, needed: Self) -> bool {
        self == needed
            || match self {
                Self::Own | Self::Demoted | Self::Sourced => match needed {
                    Self::Own
                    | Self::Demoted
                    | Self::Sourced
                    | Self::Entry
                    | Self::Unordered
                    | Self::Unsettled => true,
                    // these read the state another way
                    Self::Liveness | Self::Fingerprint | Self::FingerprintDemoted => false,
                },
                Self::Liveness | Self::Fingerprint | Self::FingerprintDemoted => {
                    matches!(needed, Self::Entry | Self::Unordered | Self::Unsettled)
                }
                Self::Entry | Self::Unordered | Self::Unsettled => false,
            }
    }
}

impl<'a> Spec<'a> {
    // checks, faults and declines

    /// The regions a path that stopped ends with. A decline on a path a run takes only under a
    /// condition is a trap there; anywhere else it goes on to decline the check
    pub(super) fn closed(&mut self, h: Halt) -> R<Fails> {
        match h {
            Halt::Fails(f) => Ok(f),
            Halt::Decline(decline) => {
                let ordered = self.order == OperandOrder::BeforeCall && decline.needs_order();
                if ordered || self.guards == 0 {
                    return Err(Halt::Decline(decline));
                }
                let trap = decline.into_trap().map_err(Halt::Decline)?;
                Ok(Fails::Raise(self.path_trap(trap)))
            }
            h @ Halt::Halted(_) => Err(h),
        }
    }

    pub(super) fn trap(
        &mut self,
        reason: TrapReason,
        label: String,
        expr: Option<ExprId>,
    ) -> FaultSiteId {
        self.path_trap(PathTrap {
            reason,
            label,
            expr,
        })
    }

    fn path_trap(&mut self, trap: PathTrap) -> FaultSiteId {
        let PathTrap {
            reason,
            label,
            expr,
        } = trap;
        let stage = self.stage;
        self.b.site(SiteCause::Trap { reason, stage }, label, expr)
    }

    /// The value of `admission` once the check it owes is written here
    pub(super) fn admitted<T>(&mut self, admission: Admission<T>) -> R<T> {
        let (value, guard) = admission.resolve().map_err(Halt::Decline)?;
        if let Some(Guard { condition, site }) = guard {
            self.b.check(condition, site);
        }
        Ok(value)
    }

    /// Stops the run without an answer where `ok` does not hold
    pub(super) fn trap_unless(
        &mut self,
        ok: CoreVal,
        reason: TrapReason,
        label: &str,
        expr: Option<ExprId>,
    ) -> R<()> {
        let known = static_bool(&ok);
        let trap = PathTrap {
            reason,
            label: label.into(),
            expr,
        };
        let admission = Admission::when(ok, known, (), trap, |trap| self.path_trap(trap));
        self.admitted(admission)
    }

    /// Whether the code written since the site `first` raises no error, and stops at most
    pub(super) fn only_stops(&self, first: usize) -> bool {
        let mut sites = self.b.sites()[first..].iter();
        sites.all(|site| matches!(site.cause, SiteCause::Trap { .. }))
    }

    /// Whether it stops at most at an integer past its range
    pub(super) fn only_overflows(&self, first: usize) -> bool {
        let mut sites = self.b.sites()[first..].iter();
        self.only_stops(first) && sites.all(|site| self.overflows.contains(&site.id))
    }

    /// Runs `f` with its errors reported as `raising` says
    pub(super) fn raising<T>(&mut self, raising: Raising, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.raising, raising);
        let result = f(self);
        self.raising = outer;
        result
    }

    /// Runs `f`, an operator a module's Java calls. It runs under `EvalControl.Clear`, so a
    /// variable left unassigned is an undefined identifier whatever read it, and
    /// `MethodValue.eval` raises its own error in place of that one, which loses its code
    pub(super) fn callback<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let changing = std::mem::replace(&mut self.changing, false);
        let in_method = std::mem::replace(&mut self.in_method, true);
        let result = f(self);
        self.changing = changing;
        self.in_method = in_method;
        result
    }

    /// Records a fault site of `cause` in the current stage
    pub(in crate::pipeline) fn site(
        &mut self,
        cause: FaultCause,
        label: String,
        expr: Option<ExprId>,
    ) -> FaultSiteId {
        let cause = match cause {
            FaultCause::UndefinedIdent if self.in_method => FaultCause::EvalError,
            other => other,
        };
        match self.raising {
            Raising::Entry | Raising::Unsettled => self.trap(TrapReason::Unsupported, label, expr),
            Raising::Unordered => self.trap(TrapReason::SetOrder, label, expr),
            Raising::Demoted | Raising::Sourced | Raising::FingerprintDemoted => {
                let cause = match cause {
                    FaultCause::UndefinedIdent if self.raising == Raising::Sourced => {
                        FaultCause::EvalError
                    }
                    FaultCause::ModuleError | FaultCause::AssertFalse => FaultCause::EvalError,
                    other => other,
                };
                let fault = FaultKind::new(cause, self.stage);
                self.b.site(SiteCause::Fault(fault), label, expr)
            }
            Raising::Own | Raising::Liveness | Raising::Fingerprint => {
                let fault = FaultKind::new(cause, self.stage);
                self.b.site(SiteCause::Fault(fault), label, expr)
            }
        }
    }

    /// Writes a check that `ok` holds where the current point is reached; a check that
    /// certainly fails ends the path as a raise instead
    pub(super) fn check(
        &mut self,
        ok: CoreVal,
        cause: FaultCause,
        label: String,
        expr: Option<ExprId>,
    ) -> R<()> {
        match static_bool(&ok) {
            Some(true) => Ok(()),
            Some(false) => self.fail(cause, label, expr),
            None => {
                let site = self.site(cause, label, expr);
                self.b.check(ok, site);
                Ok(())
            }
        }
    }

    /// Raises TLC's error `cause` here: the path ends
    pub(super) fn fail<T>(
        &mut self,
        cause: FaultCause,
        label: String,
        expr: Option<ExprId>,
    ) -> R<T> {
        Err(self.raise(cause, label, expr))
    }

    /// Only TLC faults become executable raises, deriving the fault cause from the operator's
    /// own typed error class. Preserve a refusal or a resource stop as a distinct reason to stop
    /// compilation, even in a conditional arm
    pub(super) fn op<T>(&mut self, r: Result<T, impl Into<OpError>>, expr: Option<ExprId>) -> R<T> {
        match r.map_err(Into::into) {
            Ok(v) => Ok(v),
            Err(OpError::Tlc(f)) => {
                let cause = match f.error_class() {
                    OpErrorClass::Core => FaultCause::EvalError,
                    OpErrorClass::Module | OpErrorClass::Overflow => FaultCause::ModuleError,
                };
                self.fail(cause, f.to_string(), expr)
            }
            Err(OpError::Decline(d)) => Err(decline(d, expr).into()),
            Err(OpError::Stop(stop)) => Err(DeclineReason::ResourceLimit { expr, stop }.into()),
        }
    }
}

impl Spec<'_> {
    /// TLC's error `cause` raised here, as the halt that ends the path
    pub(super) fn raise(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> Halt {
        match self.raising {
            Raising::Entry => Halt::from(DeclineRule::CertainFailure.with_detail(format!(
                "a function entry that fails, which TLC may never build: {label}"
            ))),
            Raising::Unordered => Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr,
                why: format!(
                    "a test that fails on a member of a set whose order the syntax does not \
                     tell: {label}"
                ),
            }),
            Raising::Unsettled => Halt::from(DeclineRule::LazyValue.with_detail(format!(
                "a test of a key that fails only where TLC has not built the function: {label}"
            ))),
            Raising::Own
            | Raising::Liveness
            | Raising::Demoted
            | Raising::Sourced
            | Raising::Fingerprint
            | Raising::FingerprintDemoted => {
                Halt::Fails(Fails::Raise(self.site(cause, label, expr)))
            }
        }
    }
}
