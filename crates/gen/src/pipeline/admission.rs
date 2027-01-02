//! Why a compilation stops without a model, and what a walk does where it cannot prove a fact
//!
//! Five outcomes are kept apart by type, so no later pass can take one for another:
//!
//! - an error TLC raises is a raise in the program (`specialize::Halt::Fails`);
//! - a capacity the layout lacks and a fact the compiler cannot prove are a [`Decline`], whose
//!   [`DeclineReason`] is the first cause found;
//! - a cancellation is `control::Halt`;
//! - a defect of the compiler is [`LowerError::Internal`].
//!
//! [`Admission`] is the one place a fact is proven, guarded by a run-time check or declined.
//! A decline covers one path or the whole check, which [`DeclineReason::scope`] decides for
//! every reason ([`DeclineScope`]): `Spec::closed` turns the first into a trap where a run takes
//! the path only under a condition, and nothing but the specializer's retry on another unroll
//! limit recovers from the second

use std::fmt;

<<<<<<< HEAD
use warpspec_abi::MAX_WORDS;
||||||| 3e86a7b80
=======
use warpspec_abi::check_order::MergedTwice;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_lir::budget::{BudgetExceeded, NODE_LIMIT};
use warpspec_lir::meta::ChecksRefusal;
use warpspec_sema::hir::{ExprId, OpId, VarId};
use warpspec_sema::startup::Definition;
use warpspec_value::canon::AdmissionError;
use warpspec_value::error::ResourceStop;

pub use warpspec_abi::TrapReason;

use super::core_ir::{CoreVal, FaultSiteId};
use super::decline::DeclineRule;
use super::options::GenerationLimit;

/// The resource measured against a generation limit
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Budget {
    /// Size of the generated Rust model
    CodeBytes,
    /// Number of temporaries in the core program
    Temporaries,
}

/// Why the compiler did not produce a runnable model
///
/// Strictly distinct from `warpspec_value::TlcError`: a decline is never catchable as a TLA+
/// runtime error and never changes an answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclineReason {
    /// Expansion work exceeded the fixed compiler limit
    Expansion(BudgetExceeded),
    /// The generated artifact exceeds a generation limit
    Budget {
        what: Budget,
        size: u64,
        limit: GenerationLimit,
    },
    /// Init faults before producing any state for a compiled search
    InitialEvaluation,
    /// A mathematical integer exceeds the canonical representation
    IntegerWidth,
    /// Behavior depends on TLC Java class, insertion order, normalization history, or lazy
    /// caching (Class C)
    IdentitySensitive {
        op: Option<OpId>,
        expr: Option<ExprId>,
        why: String,
    },
    /// A reachable startup constant, memo, domain, or register did not admit as a canonical
    /// value
    StartupAdmission { slot: String, err: AdmissionError },
    /// An effectful operation (Class D) is disallowed on this target or unsupported by the
    /// compiled runtime
    UnsupportedEffect { op: Option<OpId>, why: String },
    /// A recursive operator cycle cannot be compiled cleanly within static or loop bounds
    UnboundedRecursion {
        operator: Option<Definition>,
        why: String,
    },
    /// The device cannot resolve a handle held by this state variable or temporary
    InternedHandle { variable: Option<(VarId, String)> },
    /// State or field encoding exceeds checked bit-width or word limits
    LayoutLimit { var: Option<VarId>, why: String },
    /// The packed state takes more words than a search holds
    StateWidth { words: u64 },
    /// A limit of the engine, not of TLC, stopped evaluation at compile time, such as a value
    /// larger than the canonical store builds: the stop's own cause, never a TLC error
    ResourceLimit {
        expr: Option<ExprId>,
        stop: ResourceStop,
    },
    /// TLC may raise its `-maxSetSize` error building a set here: a vector it grows may pass
    /// `limit` (`max(10, -maxSetSize)`) with `entries`, or with a count nothing bounds
    UnboundedSet {
        expr: Option<ExprId>,
        entries: Option<u64>,
        limit: u64,
    },
    /// A valid TLA+ construct not yet lowered by the compiled pipeline
    UnsupportedFeature { rule: DeclineRule, why: String },
    /// A GPU's liveness pass cannot make the temporal checks of a module the CPU searches run
    DeviceLiveness(ChecksRefusal),
    /// A temporal PROPERTY no graph answers ([`MergedTwice`]), which no compiled search checks,
    /// so a verdict without it could differ from TLC's. The name is the PROPERTY as TLC
    /// reports it
    UncompiledTemporal { name: String },
}

impl DeclineReason {
    /// The [`DeclineRule`] of an unsupported feature, which every other reason's own variant
    /// stands in for
    pub fn decline_rule(&self) -> Option<DeclineRule> {
        match self {
            Self::UnsupportedFeature { rule, .. } => Some(*rule),
            Self::Expansion(_)
            | Self::Budget { .. }
            | Self::InitialEvaluation
            | Self::IntegerWidth
<<<<<<< HEAD
||||||| 3e86a7b80
            | Self::StateArithmetic
            | Self::Encoding { .. }
=======
            | Self::StateArithmetic
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            | Self::IdentitySensitive { .. }
            | Self::StartupAdmission { .. }
            | Self::UnsupportedEffect { .. }
            | Self::UnboundedRecursion { .. }
            | Self::InternedHandle { .. }
            | Self::LayoutLimit { .. }
            | Self::StateWidth { .. }
            | Self::ResourceLimit { .. }
            | Self::UnboundedSet { .. }
            | Self::DeviceLiveness(_)
            | Self::UncompiledTemporal { .. } => None,
        }
    }

    /// The source expression the decline is about, where it names one
    pub fn expr(&self) -> Option<ExprId> {
        match self {
            Self::IdentitySensitive { expr, .. }
            | Self::ResourceLimit { expr, .. }
            | Self::UnboundedSet { expr, .. } => *expr,
            Self::Expansion(_)
            | Self::Budget { .. }
            | Self::InitialEvaluation
            | Self::IntegerWidth
            | Self::StartupAdmission { .. }
            | Self::UnsupportedEffect { .. }
            | Self::UnboundedRecursion { .. }
            | Self::InternedHandle { .. }
            | Self::LayoutLimit { .. }
            | Self::StateWidth { .. }
            | Self::UnsupportedFeature { .. }
            | Self::DeviceLiveness(_)
            | Self::UncompiledTemporal { .. } => None,
        }
    }
}

impl From<BudgetExceeded> for DeclineReason {
    fn from(e: BudgetExceeded) -> Self {
        Self::Expansion(e)
    }
}

impl fmt::Display for DeclineReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Expansion(e) => write!(
                f,
                "expansion needs {} nodes, exceeding the limit of {NODE_LIMIT}",
                e.size
            ),
            Self::Budget { what, size, limit } => {
                let what = match what {
                    Budget::CodeBytes => "generated Rust bytes (--max-code-mb)",
                    Budget::Temporaries => "temporary count (--max-temps)",
                };
                write!(f, "{what}: {size} exceeds the limit of {}", limit.ceiling())
            }
            Self::InitialEvaluation => f.write_str("Init fails before the first state"),
            Self::IntegerWidth => {
                f.write_str("integer outside the compiled signed 32-bit representation")
            }
            Self::IdentitySensitive { why, .. } => write!(f, "identity-sensitive: {why}"),
            Self::StartupAdmission { slot, err } => {
                write!(f, "startup {slot} is not canonical: {err}")
            }
            Self::UnsupportedEffect { why, .. } => write!(f, "unsupported effect: {why}"),
            Self::UnboundedRecursion {
                operator: Some(operator),
                why,
            } => write!(f, "unbounded recursion in {operator}: {why}"),
            Self::UnboundedRecursion {
                operator: None,
                why,
            } => write!(f, "unbounded recursion: {why}"),
            Self::InternedHandle { variable } => match variable {
                Some((_, name)) => write!(
                    f,
                    "variable `{name}` holds handles into the interned-value arena"
                ),
                None => f.write_str("a temporary needs the CPU's interned-value arena"),
            },
            Self::LayoutLimit { why, .. } => write!(f, "layout limit: {why}"),
            Self::StateWidth { words } => write!(
                f,
                "layout limit: a state of {words} words, past the {MAX_WORDS} a search holds"
            ),
            Self::ResourceLimit { stop, .. } => write!(f, "resource limit: {stop}"),
            Self::UnboundedSet {
                entries: Some(n),
                limit,
                ..
            } => write!(
                f,
                "set size: building {n} entries may pass TLC's limit of {limit}"
            ),
            Self::UnboundedSet { limit, .. } => {
                write!(
                    f,
                    "set size: no bound proves a set build stays within TLC's limit of {limit}"
                )
            }
            Self::UnsupportedFeature { why, .. } => write!(f, "unsupported feature: {why}"),
            Self::DeviceLiveness(refusal) => write!(f, "{refusal}"),
            Self::UncompiledTemporal { name } => write!(
                f,
                "the compiled search does not check the temporal property {name}: {MergedTwice}"
            ),
        }
    }
}

impl std::error::Error for DeclineReason {}

/// Why a pipeline pass gave no compiled model
#[derive(Debug)]
pub enum LowerError {
    /// A capability the compiled path lacks or a layout limit: another engine checks the model
    Declined(DeclineReason),
    /// A defect in the compiler: a plan that breaks the layout contract, a broken lowering
    /// invariant, or a module the LIR builder or verifier refuses
    Internal(String),
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Declined(d) => write!(f, "{d}"),
            Self::Internal(why) => write!(f, "internal compiler error: {why}"),
        }
    }
}

impl std::error::Error for LowerError {}

impl From<DeclineReason> for LowerError {
    fn from(d: DeclineReason) -> Self {
        LowerError::Declined(d)
    }
}

impl DeclineReason {
    /// What a decline for `self` leaves without an answer, wherever the compiler meets it
    pub fn scope(&self) -> DeclineScope {
        match self {
            DeclineReason::IdentitySensitive { .. } => DeclineScope::Path(TrapReason::SetOrder),
            DeclineReason::UnboundedSet { .. } => DeclineScope::Path(TrapReason::SetCharge),
            DeclineReason::UnsupportedFeature { .. } => DeclineScope::Path(TrapReason::Unsupported),
            DeclineReason::ResourceLimit { .. }
            | DeclineReason::LayoutLimit { .. }
<<<<<<< HEAD
            | DeclineReason::StateWidth { .. }
            | DeclineReason::IntegerWidth => TrapReason::Capacity,
            DeclineReason::UnboundedRecursion { .. } => TrapReason::RecursionDepth,
||||||| 3e86a7b80
            | DeclineReason::IntegerWidth => TrapReason::Capacity,
            DeclineReason::UnboundedRecursion { .. } => TrapReason::RecursionDepth,
=======
            | DeclineReason::IntegerWidth => DeclineScope::Path(TrapReason::Capacity),
            DeclineReason::UnboundedRecursion { .. } => {
                DeclineScope::Path(TrapReason::RecursionDepth)
            }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            DeclineReason::Expansion(_)
            | DeclineReason::Budget { .. }
            | DeclineReason::InitialEvaluation
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnsupportedEffect { .. }
            | DeclineReason::InternedHandle { .. }
            | DeclineReason::DeviceLiveness(_)
            | DeclineReason::UncompiledTemporal { .. } => DeclineScope::WholeCheck,
        }
    }
}

/// How much of a check a [`DeclineReason`] stops the compiler from answering
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclineScope {
    /// No model is compiled, so the check declines before any search
    WholeCheck,
    /// Where runs take the path only under a condition, the model still compiles: a trap for
    /// this reason stands for the path, and a run that reaches it stops without an answer.
    /// A path every run takes declines the check
    Path(TrapReason),
}

/// What a [`Decline`] leaves without an answer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scope {
    /// Only runs that reach the point, which a trap there stops for `reason`
    Path {
        reason: TrapReason,
        expr: Option<ExprId>,
    },
    /// The whole check, on any path
    Check,
}

/// A point past which the compiler does not know TLC's answer, with the first cause
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Decline {
    scope: Scope,
    reason: DeclineReason,
}

/// A trap that replaces a declined path
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PathTrap {
    pub reason: TrapReason,
    pub label: String,
    pub expr: Option<ExprId>,
}

impl Decline {
    /// A point a trap for `trap` can stand in for
    pub fn path(trap: TrapReason, reason: DeclineReason) -> Self {
        let expr = reason.expr();
        Self::path_at(trap, expr, reason)
    }

    /// [`Self::path`] at a source expression `reason` does not name
    pub fn path_at(trap: TrapReason, expr: Option<ExprId>, reason: DeclineReason) -> Self {
        let scope = Scope::Path { reason: trap, expr };
        Self { scope, reason }
    }

    /// A decline no trap can stand in for
    pub fn check(reason: DeclineReason) -> Self {
        Self {
            scope: Scope::Check,
            reason,
        }
    }

    /// The decline of a guard that certainly fails, with the cause its trap would have given
    fn failed_guard(trap: TrapReason, label: &str, expr: Option<ExprId>) -> Self {
        let why = label.to_owned();
        let reason = match trap {
            TrapReason::Capacity
            | TrapReason::OutsideUniverse
            | TrapReason::IntervalRoom
            | TrapReason::RecursionDepth => DeclineReason::LayoutLimit { var: None, why },
            TrapReason::MixedKinds | TrapReason::SetOrder => DeclineReason::IdentitySensitive {
                op: None,
                expr,
                why,
            },
            TrapReason::Unsupported
            | TrapReason::UnsupportedBuiltin
            | TrapReason::CoupledSymmetry
            | TrapReason::SetCharge => DeclineRule::CertainFailure.with_detail(why),
        };
        Self::path_at(trap, expr, reason)
    }

    /// Whether a trap could hide which of two operands fails first
    pub fn needs_order(&self) -> bool {
        match self.scope {
            Scope::Path { reason, .. } => order_sensitive(reason),
            Scope::Check => false,
        }
    }

    /// The same cause for the whole check, where a trap could not stand for the path
    pub fn for_whole_check(self) -> Self {
        Self::check(self.reason)
    }

    /// The same cause with its text made more precise by `explain`
    pub fn explained(mut self, explain: impl FnOnce(&mut DeclineReason)) -> Self {
        explain(&mut self.reason);
        self
    }

    /// The trap that stands for the path, or the decline back where none can
    pub fn into_trap(self) -> Result<PathTrap, Self> {
        let Scope::Path { reason, expr } = self.scope else {
            return Err(self);
        };
        let label = match self.reason {
            DeclineReason::UnsupportedFeature { why, .. }
            | DeclineReason::LayoutLimit { why, .. }
            | DeclineReason::IdentitySensitive { why, .. } => why,
            reason @ (DeclineReason::Expansion(_)
            | DeclineReason::Budget { .. }
            | DeclineReason::InitialEvaluation
            | DeclineReason::IntegerWidth
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnsupportedEffect { .. }
            | DeclineReason::UnboundedRecursion { .. }
            | DeclineReason::InternedHandle { .. }
            | DeclineReason::StateWidth { .. }
            | DeclineReason::ResourceLimit { .. }
            | DeclineReason::UnboundedSet { .. }
            | DeclineReason::DeviceLiveness(_)
            | DeclineReason::UncompiledTemporal { .. }) => reason.to_string(),
        };
        Ok(PathTrap {
            reason,
            label,
            expr,
        })
    }

    /// Whether the compiler ran out of room to expand, which a smaller expansion may avoid
    pub fn ran_out(&self) -> bool {
        matches!(self.reason, DeclineReason::Expansion(_))
    }

    /// The first cause
    pub fn into_reason(self) -> DeclineReason {
        self.reason
    }
}

impl From<DeclineReason> for Decline {
    fn from(reason: DeclineReason) -> Self {
        match reason.scope() {
            DeclineScope::Path(trap) => Self::path(trap, reason),
            DeclineScope::WholeCheck => Self::check(reason),
        }
    }
}

/// Whether a trap for `reason` may stand before an operand error TLC reports first
pub(super) fn order_sensitive(reason: TrapReason) -> bool {
    match reason {
        TrapReason::Unsupported
        | TrapReason::UnsupportedBuiltin
        | TrapReason::CoupledSymmetry
        | TrapReason::SetOrder
        | TrapReason::MixedKinds => true,
        TrapReason::Capacity
        | TrapReason::OutsideUniverse
        | TrapReason::IntervalRoom
        | TrapReason::RecursionDepth
        | TrapReason::SetCharge => false,
    }
}

/// What the compiler has of a fact it needs to compile `T`
#[derive(Debug)]
pub(super) struct Admission<T>(State<T>);

#[derive(Debug)]
enum State<T> {
    Proven(T),
    Guarded {
        condition: CoreVal,
        site: FaultSiteId,
        value: T,
    },
    Declined(Decline),
}

/// The check a guarded [`Admission`] owes the program before its value may be used
#[derive(Debug)]
#[must_use = "the value holds only behind this check"]
pub(super) struct Guard {
    pub condition: CoreVal,
    pub site: FaultSiteId,
}

impl<T> Admission<T> {
    /// `value` where `condition` holds: proven or declined when `known` tells the condition at
    /// compile time, and otherwise guarded by a trap at the site `site` opens
    pub fn when(
        condition: CoreVal,
        known: Option<bool>,
        value: T,
        trap: PathTrap,
        site: impl FnOnce(PathTrap) -> FaultSiteId,
    ) -> Self {
        Self(match known {
            Some(true) => State::Proven(value),
            Some(false) => {
                State::Declined(Decline::failed_guard(trap.reason, &trap.label, trap.expr))
            }
            None => State::Guarded {
                condition,
                site: site(trap),
                value,
            },
        })
    }

    /// The value, with the check that must come before it, or the first cause it has none
    pub fn resolve(self) -> Result<(T, Option<Guard>), Decline> {
        match self.0 {
            State::Proven(value) => Ok((value, None)),
            State::Guarded {
                condition,
                site,
                value,
            } => Ok((value, Some(Guard { condition, site }))),
            State::Declined(decline) => Err(decline),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_sema::hir::{Expr, ExprKind, Literal};

    const REASONS: [TrapReason; 9] = [
        TrapReason::Capacity,
        TrapReason::OutsideUniverse,
        TrapReason::IntervalRoom,
        TrapReason::RecursionDepth,
        TrapReason::MixedKinds,
        TrapReason::SetOrder,
        TrapReason::Unsupported,
        TrapReason::UnsupportedBuiltin,
        TrapReason::SetCharge,
    ];

    fn admit(known: Option<bool>, reason: TrapReason, expr: Option<ExprId>) -> Admission<u32> {
        let condition = CoreVal::Dynamic(
            super::super::core_ir::TempId(3),
            super::super::schema::Sort::Bool,
        );
        let trap = PathTrap {
            reason,
            label: "the guard".into(),
            expr,
        };
        Admission::when(condition, known, 7, trap, |_| FaultSiteId(5))
    }

    #[test]
    fn a_fact_is_proven_guarded_or_declined() {
        let (value, guard) = admit(Some(true), TrapReason::Capacity, None)
            .resolve()
            .unwrap();
        assert_eq!((value, guard.is_none()), (7, true));
        let (value, guard) = admit(None, TrapReason::Capacity, None).resolve().unwrap();
        assert_eq!((value, guard.unwrap().site), (7, FaultSiteId(5)));
        assert!(
            admit(Some(false), TrapReason::Capacity, None)
                .resolve()
                .is_err()
        );
    }

    /// A guard folded at compile time must leave the trap a run would have met
    #[test]
    fn a_failed_guard_keeps_its_trap_reason_and_site() {
        let node = Expr::new(ExprKind::Lit(Literal::Bool(false)));
        let at = Some(node.id());
        for reason in REASONS {
            let decline = admit(Some(false), reason, at).resolve().unwrap_err();
            assert_eq!(decline.needs_order(), order_sensitive(reason));
            let trap = decline.into_trap().unwrap();
            assert_eq!(
                trap,
                PathTrap {
                    reason,
                    label: "the guard".into(),
                    expr: at
                }
            );
        }
    }

    /// Only a reason about a path lets a model compile with a trap in its place
    #[test]
    fn a_reason_decides_between_a_trap_and_a_whole_decline() {
        let why = || String::from("why");
        for (reason, scope) in [
            (
                DeclineReason::UnsupportedFeature {
                    rule: DeclineRule::UnsupportedSyntax,
                    why: why(),
                },
                DeclineScope::Path(TrapReason::Unsupported),
            ),
            (
                DeclineReason::UnboundedSet {
                    expr: None,
                    entries: None,
                    limit: 10,
                },
                DeclineScope::Path(TrapReason::SetCharge),
            ),
            (
                DeclineReason::IntegerWidth,
                DeclineScope::Path(TrapReason::Capacity),
            ),
            (DeclineReason::StateArithmetic, DeclineScope::WholeCheck),
            (
                DeclineReason::UnsupportedEffect {
                    op: None,
                    why: why(),
                },
                DeclineScope::WholeCheck,
            ),
        ] {
            assert_eq!(reason.scope(), scope, "{reason}");
            let trap = Decline::from(reason).into_trap().ok().map(|t| t.reason);
            let expected = match scope {
                DeclineScope::WholeCheck => None,
                DeclineScope::Path(trap) => Some(trap),
            };
            assert_eq!(trap, expected);
        }
    }

    #[test]
    fn widening_to_the_check_keeps_the_first_cause() {
        let cause = DeclineRule::UnprovenOperation.with_detail("first");
        let decline = Decline::path(TrapReason::UnsupportedBuiltin, cause.clone());
        let whole = decline.for_whole_check();
        assert!(!whole.needs_order());
        let whole = whole.into_trap().unwrap_err();
        assert_eq!(whole.into_reason(), cause);
    }
}
