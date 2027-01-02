//! The states an expression reads, borrowed or captured by a lazy value

use std::rc::Rc;

use crate::error::Fault;
use crate::value::Value;
use warpspec_sema::messages::subscript_unassigned;

/// A state, or the next state being built
#[derive(Clone, Copy)]
pub(crate) enum St<'a> {
    None,
    Full(&'a [Value]),
    /// A successor being built, one slot per variable; an ENABLED's witness holds after them
    /// one slot per variable an instance's ENABLED primes apart ([`warpspec_sema::hir::FreshVar`])
    Partial(&'a [Option<Value>]),
}

/// TLC's evaluation control, independent of which state an expression reads
#[derive(Clone, Copy)]
pub(crate) enum Control {
    Clear,
    /// Initial predicate evaluation, including expressions under a prime
    Init,
    Enabled,
    /// TLC's Primed control with Enabled clear, used for the second witness operand
    WitnessPrimed,
}

impl Control {
    /// Init and Next consult a lazy predicate's cache before walking its body.
    /// TLC's ENABLED witness search always walks the body
    pub(super) fn reads_action_cache(self) -> bool {
        match self {
            Self::Clear | Self::Init => true,
            Self::Enabled | Self::WitnessPrimed => false,
        }
    }

    /// TLC's `EvalControl.semanticallyEquivalent` ignores Init when reusing a
    /// lazy value, but keeps Enabled and Primed distinct
    pub(crate) fn cache_equivalent(self, other: Self) -> bool {
        match self {
            Self::Clear | Self::Init => matches!(other, Self::Clear | Self::Init),
            Self::Enabled => matches!(other, Self::Enabled),
            Self::WitnessPrimed => matches!(other, Self::WitnessPrimed),
        }
    }

    /// Whether TLCGet reads zero instead of the state's level
    pub(crate) fn reads_zero_level(self) -> bool {
        match self {
            Self::Init => true,
            Self::Clear | Self::Enabled | Self::WitnessPrimed => false,
        }
    }

    /// Whether the successor is an ENABLED witness
    pub(crate) fn is_enabled(self) -> bool {
        match self {
            Self::Enabled => true,
            Self::Clear | Self::Init | Self::WitnessPrimed => false,
        }
    }

    pub(crate) fn action(witness: bool) -> Self {
        if witness { Self::Enabled } else { Self::Clear }
    }

    /// The control TLC passes when comparing the witness against the current state
    pub(crate) fn comparison(self) -> Self {
        match self {
            Self::Clear | Self::Init => self,
            Self::Enabled | Self::WitnessPrimed => Self::WitnessPrimed,
        }
    }

    /// The control an operator argument runs under when a module's Java calls it with Clear.
    /// `OpLambdaValue.eval` restores Enabled from the control that captured it, never Primed
    pub(crate) fn java_callback(self) -> Self {
        match self {
            Self::Enabled => Self::Enabled,
            Self::Clear | Self::Init | Self::WitnessPrimed => Self::Clear,
        }
    }

    /// Tool.evalApplImpl raises 2148 for a missing variable under Primed without Enabled
    pub(crate) fn missing_variable(self, name: &str, prime: &str) -> Fault {
        match self {
            Self::WitnessPrimed => Fault::eval(subscript_unassigned(name)),
            Self::Clear | Self::Init | Self::Enabled => Fault::undefined(format!(
                "In evaluation, the identifier {name}{prime} is either undefined or not an operator"
            )),
        }
    }
}

/// The states an expression reads: unprimed variables from `cur`, primed ones from `next`
#[derive(Clone, Copy)]
pub(crate) struct Ctx<'a> {
    pub cur: St<'a>,
    pub next: St<'a>,
    /// Inside `e'`, where `cur` is the next state
    pub primed: bool,
    pub control: Control,
}

impl<'a> Ctx<'a> {
    pub const CONSTANT: Ctx<'static> = Ctx {
        cur: St::None,
        next: St::None,
        primed: false,
        control: Control::Clear,
    };

    /// Init sees the partial state as current; a step binds it as next
    pub(crate) fn action(
        walk: warpspec_sema::evaluation::Walk,
        witness: bool,
        source: St<'a>,
        target: St<'a>,
    ) -> Self {
        use warpspec_sema::evaluation::Walk;
        match walk {
            Walk::Init => Self {
                cur: target,
                next: St::None,
                primed: false,
                control: Control::Init,
            },
            Walk::Next(_) => Self {
                cur: source,
                next: target,
                primed: false,
                control: Control::action(witness),
            },
        }
    }

    /// A successor `t` read where the enumeration holds it, alone or as the step from `s`
    pub fn succ(s: Option<&'a [Value]>, t: St<'a>) -> Self {
        Ctx {
            cur: s.map_or(t, St::Full),
            next: if s.is_some() { t } else { St::None },
            primed: false,
            control: Control::Clear,
        }
    }

    /// Whether the states read here leave a variable a later conjunct may assign
    pub(super) fn may_be_assigned_more(&self) -> bool {
        [self.cur, self.next].into_iter().any(|st| match st {
            St::None | St::Full(_) => false,
            St::Partial(slots) => slots.iter().any(Option::is_none),
        })
    }

    /// The context of `e'` evaluated in this one: the next state read as the current one
    pub fn primed(&self) -> Ctx<'a> {
        Ctx {
            cur: self.next,
            next: St::None,
            primed: true,
            control: self.control,
        }
    }
}

/// Owned snapshot of [`St`] captured when constructing a lazy function or lazy filter
#[derive(Clone)]
pub(crate) enum SnapSt {
    None,
    Full(Rc<[Value]>),
    Partial(Rc<[Option<Value>]>),
}

impl SnapSt {
    fn from_st(st: St<'_>) -> Self {
        match st {
            St::None => SnapSt::None,
            St::Full(vs) => SnapSt::Full(Rc::from(vs)),
            St::Partial(vs) => SnapSt::Partial(Rc::from(vs)),
        }
    }

    fn as_st(&self) -> St<'_> {
        match self {
            SnapSt::None => St::None,
            SnapSt::Full(vs) => St::Full(vs),
            SnapSt::Partial(vs) => St::Partial(vs),
        }
    }
}

/// Owned snapshot of [`Ctx`] captured when constructing a lazy function or lazy filter
#[derive(Clone)]
pub(crate) struct SnapCtx {
    pub(super) cur: SnapSt,
    pub(super) next: SnapSt,
    primed: bool,
    control: Control,
}

impl SnapCtx {
    pub(super) fn from_ctx(cx: &Ctx<'_>) -> Self {
        SnapCtx {
            cur: SnapSt::from_st(cx.cur),
            next: SnapSt::from_st(cx.next),
            primed: cx.primed,
            control: cx.control,
        }
    }

    pub(super) fn as_ctx(&self) -> Ctx<'_> {
        Ctx {
            cur: self.cur.as_st(),
            next: self.next.as_st(),
            primed: self.primed,
            control: self.control,
        }
    }
}
