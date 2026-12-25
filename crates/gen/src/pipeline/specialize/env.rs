//! The environment of local names a walk evaluates in, as the resolved program's frames lay
//! them out: a global operator's parameters open the only frame of its body, a LET group's
//! definitions share one frame, and each bound of a quantifier, CHOOSE, filter, map or function
//! constructor, an `@` of an EXCEPT and a LAMBDA's parameters open one more

use std::rc::Rc;

use warpspec_sema::hir::{Expr, Lambda, LetDef, LetGroup, LocalSlot, OpId};

use super::super::types::CoreVal;
use super::Mode;

/// The frames of local names, innermost first
pub type Env<'a> = Option<Rc<Frame<'a>>>;

/// One frame of local names
pub struct Frame<'a> {
    pub slots: Vec<Bound<'a>>,
    /// Where the values of the frame come from
    pub from: Source<'a>,
    pub next: Env<'a>,
}

/// Where the values of a frame come from
pub enum Source<'a> {
    /// The walk does not say
    Unknown,
    /// Startup, which normalized them
    Startup,
    /// Each is a member of the set `.0` written in `.1`, or a part of one
    MemberOf(&'a Expr, Env<'a>),
    /// Each is a part of the value of `.0` written in `.1`
    PartOf(&'a Expr, Env<'a>),
}

/// What a local name stands for
#[derive(Clone)]
pub enum Bound<'a> {
    /// A value
    Val(CoreVal),
    /// An argument TLC evaluates where the body uses it, never where it is passed: it is
    /// specialized at each use, in the state the use reads, which matches TLC's call-by-need
    /// for an argument with no effects (the only kind the specializer passes this way)
    Lazy(&'a Expr, Env<'a>),
    /// An operator argument
    Op(Callable<'a>),
    /// A definition of the LET group whose frame holds it
    Let(&'a LetDef),
}

/// An operator a name or argument stands for
#[derive(Clone)]
pub enum Callable<'a> {
    Global(OpId),
    /// A LAMBDA, with the environment it was written in
    Lambda(&'a Lambda, Env<'a>),
    /// A LET definition taking arguments, with the environment of its group's frame
    Let(&'a LetDef, Env<'a>),
}

/// `env` with one more frame of `slots`
pub fn push<'a>(env: &Env<'a>, slots: Vec<Bound<'a>>) -> Env<'a> {
    push_from(env, slots, Source::Unknown)
}

/// [`push`] of values that come `from` a place the walk knows
pub fn push_from<'a>(env: &Env<'a>, slots: Vec<Bound<'a>>, from: Source<'a>) -> Env<'a> {
    Some(Rc::new(Frame {
        slots,
        from,
        next: env.clone(),
    }))
}

/// `env` with the frame of LET group `g`
pub fn let_frame<'a>(g: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
    push(env, g.defs.iter().map(Bound::Let).collect())
}

/// What `slot` names in `env`, with the environment whose innermost frame holds it, or none
/// for a slot past the environment, which the resolver never writes
pub fn lookup<'a>(env: &Env<'a>, slot: LocalSlot) -> Option<(Bound<'a>, Env<'a>)> {
    let mut at = env.clone();
    for _ in 0..slot.depth {
        at = at?.next.clone();
    }
    let frame = at.clone()?;
    let b = frame.slots.get(slot.idx as usize)?.clone();
    Some((b, at))
}

/// A value a name was given where the walk stands, which every later use on the same path has
pub(super) struct Named<'a> {
    pub frame: Rc<Frame<'a>>,
    pub idx: u32,
    pub mode: Mode,
    /// Identifies the state (`0` for the root state, or `MidState::id` inside `A \cdot B`)
    pub state_id: u64,
    pub value: CoreVal,
}
