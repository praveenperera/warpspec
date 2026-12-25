//! How TLC holds the sets a model writes, read from the syntax alone
//!
//! TLC computes some sets at once and keeps others lazily, and a set it keeps lists its
//! members in an order of its own, repeats included. A definition, an argument and a LET
//! name are followed to the expression they stand for; a state variable or a value taken out
//! of one is a set TLC computed only where every assignment to it writes such sets. What the
//! syntax does not tell is [`SetClass::Unknown`], never a guess

use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, LetDef, LetGroup, LocalSlot, OpId, PathEl, VarId,
};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::{CanonValue, Node};

use super::callgraph::kept;
use super::recursion::constant;
use super::{Capture, SearchPlan};

/// How many names and calls a form is followed through
const DEPTH: u32 = 32;

/// How many nodes one question about a form may visit, since arguments used more than once
/// are followed at each use
const STEPS: u32 = 1 << 14;

/// How TLC holds a set
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SetClass {
    /// A `SetEnumValue`
    Enumerated,
    /// A `SetEnumValue` or an `IntervalValue`, TLC's `Reducible`
    Reduced,
    /// A set TLC keeps lazily
    Lazy(LazyForm),
    /// The syntax does not tell
    Unknown,
}

/// The lazy class TLC keeps a set in
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LazyForm {
    /// `SubsetValue`, the one lazy set that lists in canonical order
    Subset,
    /// `SetCupValue`
    Union,
    /// `SetCapValue`
    Intersect,
    /// `SetDiffValue`
    Difference,
    /// `SetPredValue`
    Filter,
    /// `SetOfRcdsValue`, `SetOfFcnsValue` or `SetOfTuplesValue`
    Product,
    /// `Nat`, `Int`, `STRING`, `Seq(S)`
    Infinite,
}

impl SetClass {
    /// Whether TLC computes with the set at once, keeps it lazily, or may do either
    pub fn reduces(self) -> Option<bool> {
        match self {
            SetClass::Enumerated | SetClass::Reduced => Some(true),
            SetClass::Lazy(_) => Some(false),
            SetClass::Unknown => None,
        }
    }

    /// Whether TLC lists the set in canonical order, each member once
    pub fn lists_canonically(self) -> bool {
        match self {
            SetClass::Enumerated | SetClass::Reduced | SetClass::Lazy(LazyForm::Subset) => true,
            SetClass::Lazy(
                LazyForm::Union
                | LazyForm::Intersect
                | LazyForm::Difference
                | LazyForm::Filter
                | LazyForm::Product
                | LazyForm::Infinite,
            )
            | SetClass::Unknown => false,
        }
    }

    fn join(self, o: SetClass) -> SetClass {
        match (self.reduces(), o.reduces()) {
            _ if self == o => self,
            (Some(true), Some(true)) => SetClass::Reduced,
            _ => SetClass::Unknown,
        }
    }
}

/// The frames a set expression's names are read in, as one pass lays them out
pub(crate) trait ShapeFrames<'a>: Clone {
    /// The frames of a global operator's body, which reads no local name
    fn global() -> Self;
    /// These frames with LET group `g`'s frame pushed
    fn let_group(&self, g: &'a LetGroup) -> Self;
    /// These frames with one that binds each of `args`, written in `caller`
    fn arguments(&self, args: &'a [Expr], caller: &Self) -> Self;
    /// These frames with the names `b` binds to members of its set, which is written in `at`
    fn members(&self, b: &'a Bind, at: &Self) -> Self;
    /// These frames with one of names that stand for unknown values
    fn values(&self) -> Self;
    /// The expression a local name aliases with the frames it is written in: a LET
    /// definition of no arguments or an operator argument; none for an evaluated value or
    /// an operator
    fn alias(&self, slot: LocalSlot) -> Option<(&'a Expr, Self)>;
    /// What is known of the evaluated value `slot` names
    fn origin(&self, slot: LocalSlot) -> Origin<'a, Self>;
    /// The frames inside an update of the EXCEPT `e`, written in `at`, which names `@`
    fn updated(&self, e: &'a Expr, at: &Self) -> Self;
}

/// What is known of a value a local name was given
pub(crate) enum Origin<'a, F> {
    /// Nothing
    Unknown,
    /// It holds no set, or startup normalized every set in it
    Settled,
    /// It is a member of a set, or a part of one
    MemberOf(&'a Expr, F),
    /// It is a part of this value
    PartOf(&'a Expr, F),
    /// It is parameter `.1` of the definition with body `.0`
    Parameter(ExprId, u32),
}

/// What is asked of a value and of every part of it, at any depth
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Asked {
    /// TLC computed every set in it when it built the value
    Computed,
    /// [`Asked::Computed`], and it computed the domain of every function in it and every set
    /// in a key
    Keyed,
    /// TLC holds every sequence in it as a tuple, which a tuple of names binds, and none as a
    /// function on `1..n`, which it refuses to bind
    Tuples,
}

/// What the assignments of the search say of the variables' values
#[derive(Debug)]
pub(crate) struct VarForms {
    computed: Holders,
    keyed: Holders,
    tuples: Holders,
}

impl VarForms {
    fn of(&self, asked: Asked) -> &Holders {
        match asked {
            Asked::Computed => &self.computed,
            Asked::Keyed => &self.keyed,
            Asked::Tuples => &self.tuples,
        }
    }
}

/// The variables and parameters every value of which has what is asked
#[derive(Clone, Debug)]
struct Holders {
    vars: Vec<bool>,
    /// Parameters some call gives a value the syntax does not tell this of
    lost: HashSet<(ExprId, u32)>,
}

/// The variables no step changes: each keeps the value the initial states give it
#[derive(Debug)]
pub(crate) struct FrozenVars(Vec<bool>);

impl FrozenVars {
    pub fn holds(&self, v: VarId) -> bool {
        self.0.get(v.index()).copied().unwrap_or(false)
    }
}

/// The class of the set `e` evaluates to in `frames`
pub(crate) fn set_form<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: &VarForms,
    e: &'a Expr,
    frames: &F,
) -> SetClass {
    Forms::new(input, vars, Asked::Computed).class(e, frames, DEPTH)
}

/// Whether TLC computed the set `e` evaluates to and every set inside it at once, so that it
/// lists each in canonical order
pub(crate) fn computed<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: &VarForms,
    e: &'a Expr,
    frames: &F,
) -> bool {
    let forms = || Forms::new(input, vars, Asked::Computed);
    forms().class(e, frames, DEPTH).reduces() == Some(true) && forms().settled(e, frames, DEPTH)
}

/// Whether TLC holds every member of the set `e` evaluates to as a tuple, if it is a sequence
pub(crate) fn lists_tuples<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: &VarForms,
    e: &'a Expr,
    frames: &F,
) -> bool {
    Forms::new(input, vars, Asked::Tuples).settled(e, frames, DEPTH)
}

/// Whether TLC builds the function `e` over an interval, whose keys it walks in ascending
/// order. One built with `@@` can equal it and keep its keys in another order
pub(crate) fn over_interval<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: &VarForms,
    e: &'a Expr,
    frames: &F,
) -> bool {
    let forms = Forms::new(input, vars, Asked::Computed);
    let (mut e, mut frames) = (e, frames.clone());
    while let Some((body, inner)) = forms.follow(e, &frames) {
        if forms.next(1).is_none() {
            return false;
        }
        (e, frames) = (body, inner);
    }
    match &e.kind {
        ExprKind::Tuple(_) => true,
        ExprKind::FuncCons(binds, _) => match binds.as_slice() {
            [b] if !b.tuple && b.n == 1 => {
                matches!(b.set.kind, ExprKind::Builtin(BuiltinId::Range, _))
            }
            _ => false,
        },
        _ => false,
    }
}

struct Forms<'a, 'v> {
    input: &'a CompilerInput<'a>,
    vars: &'v VarForms,
    asked: Asked,
    steps: Cell<u32>,
}

impl<'a, 'v> Forms<'a, 'v> {
    fn new(input: &'a CompilerInput<'a>, vars: &'v VarForms, asked: Asked) -> Self {
        Forms {
            input,
            vars,
            asked,
            steps: Cell::new(STEPS),
        }
    }

    /// Whether every set in the value of `e` that a key may hold too, and every domain, is one
    /// TLC computed, which `DOMAIN` then gives as it is
    fn keyed<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let forms = Forms {
            asked: Asked::Keyed,
            steps: Cell::new(self.steps.get()),
            ..*self
        };
        let keyed = forms.settled(e, frames, depth);
        self.steps.set(forms.steps.get());
        keyed
    }

    /// One node nearer to `depth`, or none once the question has visited enough
    fn next(&self, depth: u32) -> Option<u32> {
        self.steps.set(self.steps.get().checked_sub(1)?);
        depth.checked_sub(1)
    }

    /// The body `e` stands for with its frames, where it is a definition, an argument or a
    /// name for one
    fn follow<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F) -> Option<(&'a Expr, F)> {
        match &e.kind {
            ExprKind::Label(x) => Some((x, frames.clone())),
            ExprKind::Fresh(f) => Some((&f.sub, frames.clone())),
            ExprKind::Let(g, body) => Some((body, frames.let_group(g))),
            ExprKind::Local(slot) => frames.alias(*slot),
            ExprKind::Call(op, args) => {
                let def = &self.input.program.ops[*op];
                (!def.recursive && !def.rec_fn && def.rec_dom_owner.is_none()).then(|| {
                    let inner = match args.is_empty() {
                        true => F::global(),
                        false => F::global().arguments(args, frames),
                    };
                    (&def.body, inner)
                })
            }
            _ => None,
        }
    }

    fn class<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> SetClass {
        use BuiltinId as B;
        let Some(next) = self.next(depth) else {
            return SetClass::Unknown;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.class(e, &frames, next);
        }
        let of = |x: &'a Expr| self.class(x, frames, next);
        let lazy = SetClass::Lazy;
        match &e.kind {
            ExprKind::SetEnum(_) | ExprKind::SetMap(..) => SetClass::Enumerated,
            ExprKind::FuncSet(..) | ExprKind::RecordSet(_) | ExprKind::Product(_) => {
                lazy(LazyForm::Product)
            }
            ExprKind::SetFilter(b, _) => match of(&b.set).reduces() {
                Some(true) => SetClass::Enumerated,
                Some(false) => lazy(LazyForm::Filter),
                None => SetClass::Unknown,
            },
            ExprKind::If(_, a, b) => of(a).join(of(b)),
            ExprKind::Case(arms, other) => arms
                .iter()
                .map(|(_, x)| x)
                .chain(other.as_deref())
                .map(of)
                .reduce(SetClass::join)
                .unwrap_or(SetClass::Unknown),
            ExprKind::Builtin(b, args) => match (b, args.as_slice()) {
                (B::Range, _) => SetClass::Reduced,
                (B::Boolean, _) => SetClass::Enumerated,
                (B::Subset, _) => lazy(LazyForm::Subset),
                (B::Nat | B::IntSet | B::Real | B::Strings | B::Seq, _) => lazy(LazyForm::Infinite),
                (B::Union, [a, b]) => match (of(a).reduces(), of(b).reduces()) {
                    (Some(true), Some(true)) => SetClass::Reduced,
                    (Some(false), _) | (_, Some(false)) => lazy(LazyForm::Union),
                    (None, _) | (_, None) => SetClass::Unknown,
                },
                // the first operand TLC computes at once takes the other
                (B::Intersect, [a, b]) => match (of(a).reduces(), of(b).reduces()) {
                    (Some(true), _) | (_, Some(true)) => SetClass::Enumerated,
                    (Some(false), Some(false)) => lazy(LazyForm::Intersect),
                    (None, _) | (_, None) => SetClass::Unknown,
                },
                (B::SetMinus, [a, _]) => match of(a).reduces() {
                    Some(true) => SetClass::Enumerated,
                    Some(false) => lazy(LazyForm::Difference),
                    None => SetClass::Unknown,
                },
                // UNION is computed at once only over an enumeration of enumerations
                (B::BigUnion, [x]) if self.enumerates_sets(x, frames, next) => SetClass::Enumerated,
                (B::BigUnion, [x]) if self.big_union_is_lazy(x, frames, next) => {
                    lazy(LazyForm::Union)
                }
                (B::BigUnion, [_]) => SetClass::Unknown,
                (B::TlcEval, [x]) => of(x),
                _ => self.held(e, frames, next),
            },
            _ => self.held(e, frames, next),
        }
    }

    /// The class of a set taken out of another value
    fn held<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> SetClass {
        match self.settled(e, frames, depth) {
            true => SetClass::Reduced,
            false => SetClass::Unknown,
        }
    }

    fn big_union_is_lazy<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.big_union_is_lazy(e, &frames, next);
        }
        if self.class(e, frames, next).reduces() == Some(false) {
            return true;
        }
        matches!(
            &e.kind,
            ExprKind::SetEnum(xs) if xs
                .iter()
                .any(|x| self.class(x, frames, next).reduces() == Some(false))
        )
    }

    fn enumerates_sets<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.enumerates_sets(e, &frames, next);
        }
        match &e.kind {
            ExprKind::SetEnum(xs) => xs
                .iter()
                .all(|x| self.class(x, frames, next) == SetClass::Enumerated),
            ExprKind::SetMap(body, binds) => {
                let inner = bound(frames, binds);
                self.class(body, &inner, next) == SetClass::Enumerated
            }
            _ => false,
        }
    }

    /// Whether the value of `e` and every part of it has what is asked
    fn settled<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        use BuiltinId as B;
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.settled(e, &frames, next);
        }
        let of = |x: &'a Expr| self.settled(x, frames, next);
        let all = |xs: &'a [Expr]| xs.iter().all(&of);
        let tuples = self.asked == Asked::Tuples;
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::EvalError(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..)
            // startup normalized a constant's value and everything in it
            | ExprKind::Const(_) => true,
            ExprKind::Local(slot) => match frames.origin(*slot) {
                Origin::Unknown => false,
                // startup keeps the value alone, not how TLC holds a sequence in it
                Origin::Settled => !tuples,
                Origin::MemberOf(set, at) => self.settled_parts(set, &at, next),
                Origin::PartOf(x, at) => self.settled(x, &at, next),
                Origin::Parameter(body, i) => !self.holders().lost.contains(&(body, i)),
            },
            ExprKind::Var(v) | ExprKind::Primed(v) => {
                self.holders().vars.get(v.index()).copied().unwrap_or(false)
            }
            ExprKind::Prime(x) => of(x),
            ExprKind::If(_, a, b) => of(a) && of(b),
            ExprKind::Case(arms, other) => {
                arms.iter().all(|(_, x)| of(x)) && other.as_deref().is_none_or(of)
            }
            ExprKind::SetEnum(xs) | ExprKind::Tuple(xs) => all(xs),
            ExprKind::Record(fs) => fs.iter().all(|(_, x)| of(x)),
            // TLC lists none of these when it builds one
            ExprKind::Product(xs) => tuples && all(xs),
            ExprKind::RecordSet(fs) => tuples && fs.iter().all(|(_, x)| of(x)),
            ExprKind::FuncSet(d, r) => tuples && self.no_sequence(d) && of(r),
            ExprKind::Choose(b, _) => self.settled_parts(&b.set, frames, next),
            ExprKind::SetFilter(b, _) => {
                of(&b.set)
                    && (tuples || self.class(&b.set, frames, next).reduces() == Some(true))
            }
            ExprKind::SetMap(body, binds) => self.settled(body, &bound(frames, binds), next),
            // an application gives the body the argument itself, never the equal member of
            // the domain
            ExprKind::FuncCons(binds, body) => {
                let inner = binds.iter().fold(frames.clone(), |f, _| f.values());
                // over a set TLC keeps, the function keeps it as its domain
                let computed = |b: &'a Bind| {
                    self.class(&b.set, frames, next).reduces() == Some(true) && of(&b.set)
                };
                let keys = match self.asked {
                    Asked::Computed => true,
                    // a function of several arguments may give its domain as a product
                    Asked::Keyed => {
                        matches!(binds.as_slice(), [b] if !b.tuple && b.n == 1 && computed(b))
                    }
                    Asked::Tuples => binds.len() > 1 || self.no_sequence(&binds[0].set),
                };
                keys && self.settled(body, &inner, next)
            }
            ExprKind::Field(x, _) | ExprKind::App(x, _) => of(x),
            ExprKind::Except(f, ups) => {
                // `@` is a part of `f` or of an earlier update, so it settles where they do
                let at = frames.arguments(std::slice::from_ref(&**f), frames);
                of(f) && ups.iter().all(|(_, x)| self.settled(x, &at, next))
            }
            ExprKind::Builtin(b, args) => match b {
                B::Plus
                | B::Minus
                | B::Times
                | B::Div
                | B::Mod
                | B::Pow
                | B::Neg
                | B::Lt
                | B::Gt
                | B::Le
                | B::Ge
                | B::Range
                | B::Boolean
                | B::Subseteq
                | B::Cardinality
                | B::IsFiniteSet
                | B::Len
                | B::PrintT
                | B::Assert
                | B::TlcSet => true,
                B::Union | B::Intersect | B::SetMinus => {
                    (tuples || self.class_of_operands(args, frames, next)) && all(args)
                }
                B::Head | B::Tail | B::Append | B::Concat | B::SubSeq => all(args),
                B::ColonGt | B::AtAt => !tuples && all(args),
                B::Domain => !tuples && self.keyed(&args[0], frames, next),
                // the definition's own body gives a bag operation's result
                B::BagMethod(_) => args.last().is_some_and(of),
                B::Subset | B::Seq | B::BigUnion | B::SelectSeq => tuples && of(&args[0]),
                _ => false,
            },
            _ => false,
        }
    }

    fn holders(&self) -> &Holders {
        self.vars.of(self.asked)
    }

    /// Whether no function on `keys` is one TLA+ calls a sequence
    fn no_sequence(&self, keys: &Expr) -> bool {
        let one = |x: &CanonValue| matches!(x.node(), Node::Int(1));
        constant(self.input, keys)
            .is_some_and(|k| matches!(k.node(), Node::Set(xs) if !xs.iter().any(one)))
    }

    fn class_of_operands<F: ShapeFrames<'a>>(
        &self,
        args: &'a [Expr],
        frames: &F,
        depth: u32,
    ) -> bool {
        args.iter()
            .all(|a| self.class(a, frames, depth).reduces() == Some(true))
    }
}

/// `frames` inside `binds`, one frame for each
fn bound<'a, F: ShapeFrames<'a>>(frames: &F, binds: &'a [Bind]) -> F {
    binds
        .iter()
        .fold(frames.clone(), |f, b| f.members(b, frames))
}

/// The frames the scan of the assignments reads names in
#[derive(Clone)]
struct Scope<'a>(Option<Rc<(Layer<'a>, Scope<'a>)>>);

#[derive(Clone)]
enum Layer<'a> {
    Let(&'a LetGroup),
    Arguments(&'a [Expr], Scope<'a>),
    /// The names bound to members of a set
    Members(&'a Expr, Scope<'a>),
    /// `@` in an update of this EXCEPT
    Updated(&'a Expr, Scope<'a>),
    /// The parameters of the definition with this body
    Parameters(ExprId),
    /// Values startup normalized
    Constants,
    Values,
}

impl<'a> Scope<'a> {
    fn push(&self, layer: Layer<'a>) -> Self {
        Scope(Some(Rc::new((layer, self.clone()))))
    }

    fn at(&self, depth: u32) -> Option<&Self> {
        (0..depth).try_fold(self, |s, _| s.0.as_ref().map(|f| &f.1))
    }
}

impl<'a> Scope<'a> {
    /// The LET definition taking arguments that `slot` names
    fn definition(&self, slot: LocalSlot) -> Option<&'a LetDef> {
        let Layer::Let(g) = self.at(slot.depth)?.0.as_ref()?.0 else {
            return None;
        };
        g.defs
            .get(slot.idx as usize)
            .filter(|d| !d.params.is_empty())
    }
}

impl<'a> ShapeFrames<'a> for Scope<'a> {
    fn global() -> Self {
        Scope(None)
    }

    fn let_group(&self, g: &'a LetGroup) -> Self {
        self.push(Layer::Let(g))
    }

    fn arguments(&self, args: &'a [Expr], caller: &Self) -> Self {
        self.push(Layer::Arguments(args, caller.clone()))
    }

    fn members(&self, b: &'a Bind, at: &Self) -> Self {
        self.push(Layer::Members(&b.set, at.clone()))
    }

    fn values(&self) -> Self {
        self.push(Layer::Values)
    }

    fn updated(&self, e: &'a Expr, at: &Self) -> Self {
        self.push(Layer::Updated(e, at.clone()))
    }

    fn alias(&self, slot: LocalSlot) -> Option<(&'a Expr, Self)> {
        let at = self.at(slot.depth)?;
        match &at.0.as_ref()?.0 {
            Layer::Let(g) => {
                let d = g.defs.get(slot.idx as usize)?;
                (d.params.is_empty() && !d.recursive).then(|| (&d.body, at.clone()))
            }
            Layer::Arguments(args, caller) => Some((args.get(slot.idx as usize)?, caller.clone())),
            Layer::Members(..)
            | Layer::Updated(..)
            | Layer::Parameters(_)
            | Layer::Constants
            | Layer::Values => None,
        }
    }

    fn origin(&self, slot: LocalSlot) -> Origin<'a, Self> {
        match self.at(slot.depth).and_then(|s| s.0.as_deref()) {
            Some((Layer::Members(set, at), _)) => Origin::MemberOf(set, at.clone()),
            Some((Layer::Updated(e, at), _)) => Origin::PartOf(e, at.clone()),
            Some((Layer::Parameters(body), _)) => Origin::Parameter(*body, slot.idx),
            Some((Layer::Constants, _)) => Origin::Settled,
            Some((Layer::Let(_) | Layer::Arguments(..) | Layer::Values, _)) | None => {
                Origin::Unknown
            }
        }
    }
}

/// What an assignment gives a variable
#[derive(Clone, Copy)]
enum Given {
    /// The value itself
    Value,
    /// A member or a subset of the value
    Part,
}

/// What an equation or membership assigns
pub(crate) enum Target {
    Variable(VarId),
    /// What the caller gave a parameter, which the walk to it primed
    Argument,
    Nothing,
    /// A chain of names too long to follow
    Deep,
}

/// What an equation or membership with `lhs`, written in `frames`, on its left assigns:
/// `init` where it stands in Init or under a prime, which name a variable without one. The
/// analysis and the walk both read it here, so they agree on what an action assigns. A
/// parameter with no prime on it is no target: a call that gives one a variable to assign
/// names the variable itself. `slots` counts the values the step holds: an ENABLED's witness
/// has one past the state's variables for each variable an instance primes apart
pub(crate) fn target<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    lhs: &'a Expr,
    init: bool,
    slots: usize,
    frames: &F,
) -> Target {
    let argument = |now: bool| match now == init {
        true => Target::Nothing,
        false => Target::Argument,
    };
    let (mut e, mut init, mut frames) = (lhs, init, frames.clone());
    for _ in 0..DEPTH {
        match &e.kind {
            ExprKind::Var(v) if init => return Target::Variable(*v),
            ExprKind::Primed(v) if !init => return Target::Variable(*v),
            ExprKind::Prime(x) if !init => (e, init) = (x, true),
            ExprKind::Fresh(f) => match f.slot as usize {
                slot if init && slot < slots => return Target::Variable(VarId::from_index(slot)),
                _ => e = &f.sub,
            },
            ExprKind::Label(x) => e = x,
            ExprKind::Let(g, body) => (e, frames) = (body, frames.let_group(g)),
            ExprKind::Local(slot) => match frames.alias(*slot) {
                Some((x, at)) => (e, frames) = (x, at),
                None => return argument(init),
            },
            ExprKind::CallLocal(slot, args) if args.is_empty() => match frames.alias(*slot) {
                Some((x, at)) => (e, frames) = (x, at),
                None => return argument(init),
            },
            ExprKind::Call(op, args) if args.is_empty() && !input.program.ops[*op].rec_fn => {
                (e, frames) = (&input.program.ops[*op].body, F::global());
            }
            _ => return Target::Nothing,
        }
    }
    Target::Deep
}

struct Scan<'a> {
    input: &'a CompilerInput<'a>,
    init: bool,
    sites: Vec<(VarId, Given, &'a Expr, Scope<'a>)>,
    /// What each call gives a parameter
    passed: Vec<((ExprId, u32), &'a Expr, Scope<'a>)>,
    /// Parameters given values the scan cannot see
    hidden: HashSet<(ExprId, u32)>,
    /// Variables passed by name, whose assignments the scan cannot all see
    escaped: Vec<bool>,
    /// Variables passed by name to be read, unless a parameter is primed
    named: Vec<VarId>,
    /// Whether an action assigns through a primed parameter, whose argument the scan does not
    /// follow
    indirect: bool,
    changed: Vec<bool>,
    seen: Vec<bool>,
}

/// What the assignments of the search say of each variable
pub(super) fn variables<'a>(
    input: &'a CompilerInput<'a>,
    search: &SearchPlan<'a>,
) -> (VarForms, FrozenVars) {
    let vars = input.program.vars.len();
    let mut scan = Scan {
        input,
        init: true,
        sites: Vec::new(),
        passed: Vec::new(),
        hidden: HashSet::new(),
        escaped: vec![false; vars],
        named: Vec::new(),
        indirect: false,
        changed: vec![false; vars],
        seen: vec![false; input.program.ops.len()],
    };
    scan.visit(search.init, &Scope(None));
    scan.init = false;
    scan.seen.fill(false);
    for a in &search.actions {
        let scope = a.frames.iter().fold(Scope(None), |s, f| match f {
            Capture::Values(_) => s.push(Layer::Constants),
            Capture::Definitions(g) => scan.group(g, &s),
        });
        scan.visit(a.root.expr, &scope);
    }
    if scan.indirect {
        (scan.named.iter()).for_each(|v| scan.escaped[v.index()] = true);
    }
    let mut forms = VarForms {
        computed: scan.unasked(),
        keyed: scan.unasked(),
        tuples: scan.unasked(),
    };
    // a set of keys is computed only where the function is keyed
    for asked in [Asked::Keyed, Asked::Computed, Asked::Tuples] {
        scan.settle(asked, &mut forms);
    }
    let frozen = (scan.changed.iter().zip(&scan.escaped))
        .map(|(changed, escaped)| !changed && !escaped)
        .collect();
    (forms, FrozenVars(frozen))
}

impl<'a> Forms<'a, '_> {
    /// Whether every member of the set `e` is settled, however TLC holds the set itself
    fn settled_parts<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.settled_parts(e, &frames, next);
        }
        let of = |x: &'a Expr| self.settled_parts(x, frames, next);
        match &e.kind {
            ExprKind::FuncSet(d, r) => {
                let keys = match self.asked {
                    Asked::Computed => true,
                    Asked::Keyed => of(d),
                    Asked::Tuples => self.no_sequence(d),
                };
                keys && of(r)
            }
            ExprKind::RecordSet(fs) => fs.iter().all(|(_, x)| of(x)),
            ExprKind::Product(xs) => xs.iter().all(of),
            ExprKind::SetFilter(b, _) => of(&b.set),
            ExprKind::Builtin(b, args) => match (b, args.as_slice()) {
                (BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings, _) => true,
                (BuiltinId::Subset | BuiltinId::Seq, [x]) => of(x),
                (BuiltinId::Union | BuiltinId::Intersect, [a, b]) => of(a) && of(b),
                (BuiltinId::SetMinus, [a, _]) => of(a),
                _ => self.settled(e, frames, next),
            },
            _ => self.settled(e, frames, next),
        }
    }
}

impl<'a> Scan<'a> {
    /// The variables and parameters the scan sees everything given to
    fn unasked(&self) -> Holders {
        Holders {
            vars: self.escaped.iter().map(|e| !e).collect(),
            lost: self.hidden.clone(),
        }
    }

    /// Leaves in the holders of `asked` those every assignment and every call gives a value
    /// that has it
    fn settle(&self, asked: Asked, all: &mut VarForms) {
        loop {
            let held = all.of(asked);
            let forms = || Forms::new(self.input, all, asked);
            let settled = |given: Given, e, scope| {
                forms().settled(e, scope, DEPTH)
                    || matches!(given, Given::Part) && forms().settled_parts(e, scope, DEPTH)
            };
            let vars: Vec<VarId> = (self.sites.iter())
                .filter(|(v, given, e, scope)| held.vars[v.index()] && !settled(*given, e, scope))
                .map(|(v, ..)| *v)
                .collect();
            let lost: Vec<_> = (self.passed.iter())
                .filter(|(p, e, scope)| !held.lost.contains(p) && !settled(Given::Value, e, scope))
                .map(|(p, ..)| *p)
                .collect();
            if vars.is_empty() && lost.is_empty() {
                return;
            }
            let held = match asked {
                Asked::Computed => &mut all.computed,
                Asked::Keyed => &mut all.keyed,
                Asked::Tuples => &mut all.tuples,
            };
            vars.iter().for_each(|v| held.vars[v.index()] = false);
            held.lost.extend(lost);
        }
    }

    fn assigned(&mut self, lhs: &'a Expr, given: Given, x: &'a Expr, scope: &Scope<'a>) {
        let vars = self.changed.len();
        let v = match target(self.input, lhs, self.init, vars, scope) {
            Target::Variable(v) => v,
            Target::Argument | Target::Deep => {
                self.indirect = true;
                return;
            }
            Target::Nothing => return,
        };
        let same = matches!((given, &x.kind), (Given::Value, ExprKind::Var(w)) if *w == v);
        if !self.init && !same {
            self.changed[v.index()] = true;
        }
        self.sites.push((v, given, x, scope.clone()));
    }

    /// Notes what a call gives the parameters of the definition with body `body`
    fn passes(&mut self, body: ExprId, args: &'a [Expr], scope: &Scope<'a>) {
        let given = (0..).zip(args);
        self.passed
            .extend(given.map(|(i, a)| ((body, i), a, scope.clone())));
    }

    /// Notes that a definition passed as an operator is called where the scan does not see
    fn hides(&mut self, body: ExprId, params: usize) {
        self.hidden.extend((0..).take(params).map(|i| (body, i)));
    }

    fn operator(&mut self, id: OpId) {
        if std::mem::replace(&mut self.seen[id.index()], true) || kept(self.input, id) {
            return;
        }
        let op = &self.input.program.ops[id];
        let scope = match op.params.is_empty() {
            true => Scope(None),
            false => Scope(None).push(Layer::Parameters(op.body.id())),
        };
        self.visit(&op.body, &scope);
    }

    /// Visits the definitions of `g`, giving the frames the names inside it are read in
    fn group(&mut self, g: &'a LetGroup, scope: &Scope<'a>) -> Scope<'a> {
        let inner = scope.let_group(g);
        for d in &g.defs {
            match d.params.is_empty() {
                true => self.visit(&d.body, &inner),
                false => self.visit(&d.body, &inner.push(Layer::Parameters(d.body.id()))),
            }
        }
        inner
    }

    fn visit(&mut self, e: &'a Expr, scope: &Scope<'a>) {
        match &e.kind {
            ExprKind::Eq(l, r) => self.assigned(l, Given::Value, r, scope),
            ExprKind::In(l, r) => self.assigned(l, Given::Part, r, scope),
            ExprKind::Builtin(BuiltinId::Subseteq, args) => {
                if let [l, r] = args.as_slice() {
                    self.assigned(l, Given::Part, r, scope);
                }
            }
            ExprKind::Call(_, args) | ExprKind::CallLocal(_, args) => {
                let vars = self.changed.len();
                for a in args {
                    match target(self.input, a, self.init, vars, scope) {
                        Target::Variable(v) => self.escaped[v.index()] = true,
                        Target::Argument | Target::Deep => self.indirect = true,
                        Target::Nothing => {}
                    }
                    if let Target::Variable(v) = target(self.input, a, true, vars, scope) {
                        self.named.push(v);
                    }
                }
            }
            _ => {}
        }
        match &e.kind {
            ExprKind::Call(op, args) => {
                self.passes(self.input.program.ops[*op].body.id(), args, scope);
                self.operator(*op);
            }
            ExprKind::OpRef(op) => {
                let def = &self.input.program.ops[*op];
                self.hides(def.body.id(), def.params.len());
                self.operator(*op);
            }
            ExprKind::CallLocal(slot, args) => {
                if let Some(def) = scope.definition(*slot) {
                    self.passes(def.body.id(), args, scope);
                }
            }
            ExprKind::Local(slot) => {
                if let Some(def) = scope.definition(*slot) {
                    self.hides(def.body.id(), def.params.len());
                }
            }
            _ => {}
        }
        match &e.kind {
            ExprKind::Let(g, body) => {
                let inner = self.group(g, scope);
                self.visit(body, &inner);
            }
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                binds.iter().for_each(|b| self.visit(&b.set, scope));
                self.visit(body, &bound(scope, binds));
            }
            ExprKind::FuncCons(binds, body) => {
                binds.iter().for_each(|b| self.visit(&b.set, scope));
                let inner = binds.iter().fold(scope.clone(), |s, _| s.values());
                self.visit(body, &inner);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.visit(&b.set, scope);
                self.visit(body, &scope.members(b, scope));
            }
            ExprKind::Lambda(l) => self.visit(&l.body, &scope.push(Layer::Values)),
            ExprKind::Except(f, ups) => {
                self.visit(f, scope);
                for (path, x) in ups {
                    for el in path {
                        if let PathEl::Idx(ix) = el {
                            ix.iter().for_each(|i| self.visit(i, scope));
                        }
                    }
                    self.visit(x, &scope.updated(e, scope));
                }
            }
            _ => e.each_child(&mut |c| self.visit(c, scope)),
        }
    }
}
