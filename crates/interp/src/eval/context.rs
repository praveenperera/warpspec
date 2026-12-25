//! The states an expression reads, borrowed or captured by a lazy value

use std::rc::Rc;

use crate::value::Value;

/// A state, or the next state being built
#[derive(Clone, Copy)]
pub(crate) enum St<'a> {
    None,
    Full(&'a [Value]),
    /// A successor being built, one slot per variable; an ENABLED's witness holds after them
    /// one slot per variable an instance's ENABLED primes apart ([`warpspec_sema::hir::FreshVar`])
    Partial(&'a [Option<Value>]),
}

/// The states an expression reads: unprimed variables from `cur`, primed ones from `next`
#[derive(Clone, Copy)]
pub(crate) struct Ctx<'a> {
    pub cur: St<'a>,
    pub next: St<'a>,
    /// Inside `e'`, where `cur` is the next state
    pub primed: bool,
    /// Inside an ENABLED's witness, where TLC evaluates under its `Enabled` control
    pub enabled: bool,
}

impl<'a> Ctx<'a> {
    pub const CONSTANT: Ctx<'static> = Ctx {
        cur: St::None,
        next: St::None,
        primed: false,
        enabled: false,
    };

    /// A successor `t` read where the enumeration holds it, alone or as the step from `s`
    pub fn succ(s: Option<&'a [Value]>, t: St<'a>) -> Self {
        Ctx {
            cur: s.map_or(t, St::Full),
            next: if s.is_some() { t } else { St::None },
            primed: false,
            enabled: false,
        }
    }

    /// The context of `e'` evaluated in this one: the next state read as the current one
    pub fn primed(&self) -> Ctx<'a> {
        Ctx {
            cur: self.next,
            next: St::None,
            primed: true,
            enabled: self.enabled,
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
    enabled: bool,
}

impl SnapCtx {
    pub(super) fn from_ctx(cx: &Ctx<'_>) -> Self {
        SnapCtx {
            cur: SnapSt::from_st(cx.cur),
            next: SnapSt::from_st(cx.next),
            primed: cx.primed,
            enabled: cx.enabled,
        }
    }

    pub(super) fn as_ctx(&self) -> Ctx<'_> {
        Ctx {
            cur: self.cur.as_st(),
            next: self.next.as_st(),
            primed: self.primed,
            enabled: self.enabled,
        }
    }
}
