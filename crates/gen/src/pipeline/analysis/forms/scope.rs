//! The frames a question about a form is asked in

use std::collections::HashSet;
use std::rc::Rc;

use warpspec_sema::alias::Local;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, LetDef, LetGroup, LocalSlot, VarId};
use warpspec_sema::startup::CompilerInput;

use super::super::recursion::RecursionPlans;
use super::class::bound;
use super::frozen::ConstProps;
use super::variables::Given;
use super::{
    Asked, DEPTH, ExceptUpdate, Forms, FrozenVars, Origin, ShapeFrames, ValueForm, VarForms,
    WitnessForms,
};

/// Which assignments a form query reads. Inside a prime, even a plain variable
/// denotes a witness slot and cannot be replaced by its frozen Init expression
#[derive(Clone, Copy)]
pub(crate) struct FormScope<'v> {
    pub(super) stored: &'v VarForms,
    pub(super) recursion: &'v RecursionPlans,
    pub(super) target: FunctionTarget,
    pub(super) slots: Slots<'v>,
    /// Unprimed variables are read from a state TLC fingerprinted whole, which converts
    /// every function and normalizes every enumeration it stores
    pub(super) fingerprinted: bool,
    /// Whether the fingerprint also listed every filter in such a state. Comparing the state
    /// with its permutations stops at the first variable that differs, and reaches no later one
    pub(super) converted: bool,
}

#[derive(Clone, Copy)]
pub(super) enum Slots<'v> {
    Stored,
    Witness(&'v dyn WitnessForms),
    Primed(&'v dyn WitnessForms),
}

impl<'v> FormScope<'v> {
    pub(crate) fn new(
        stored: &'v VarForms,
        recursion: &'v RecursionPlans,
        target: FunctionTarget,
    ) -> Self {
        Self {
            stored,
            recursion,
            target,
            slots: Slots::Stored,
            fingerprinted: false,
            converted: false,
        }
    }

    pub(crate) fn fingerprinted(self, fingerprinted: bool, symmetry: bool) -> Self {
        Self {
            fingerprinted,
            converted: fingerprinted && !symmetry,
            ..self
        }
    }

    pub(crate) fn witness(self, witness: &'v dyn WitnessForms) -> Self {
        Self {
            slots: Slots::Witness(witness),
            ..self
        }
    }

    pub(crate) fn primed(self, witness: &'v dyn WitnessForms) -> Self {
        Self {
            slots: Slots::Primed(witness),
            ..self
        }
    }

    pub(super) fn holds(self, v: VarId, primed: bool, asked: Asked) -> bool {
        if self.fingerprinted
            && !primed
            && !matches!(self.slots, Slots::Primed(_))
            && matches!(
                asked,
                Asked::Built | Asked::Graph | Asked::WholeKey | Asked::Unique | Asked::FewRepeats
            )
        {
            return true;
        }
        let asked = match asked {
            // the value may not have been in a fingerprinted state yet
            Asked::Listable
                if self.fingerprinted
                    && (primed || !self.converted || matches!(self.slots, Slots::Primed(_))) =>
            {
                Asked::Computed
            }
            asked => asked,
        };
        match self.slots {
            Slots::Witness(_) if !primed => self.stored.holds(v, asked),
            Slots::Stored => self.stored.holds(v, asked),
            Slots::Witness(witness) | Slots::Primed(witness) => {
                witness.assigned_form(v).is_some_and(|form| *form.of(asked))
            }
        }
    }

    pub(crate) fn takes_whole_key<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::WholeKey).settled(e, frames, DEPTH)
    }

    pub(crate) fn updates_whole_key<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        update: ExceptUpdate<'a>,
        frames: &F,
    ) -> bool {
        self.takes_whole_key(input, update.base, frames)
    }

    pub(crate) fn unique_entries<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::Unique).settled(e, frames, DEPTH)
    }

    /// Whether the set `e` holds at most [`MAX_REPEATS`](super::MAX_REPEATS) entries
    /// that repeat a member
    pub(crate) fn few_repeats<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::FewRepeats).settled(e, frames, DEPTH)
    }

    /// Whether TLC lists `e` and every set in it as an enumeration
    pub(crate) fn enumerated<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::EnumSets).settled(e, frames, DEPTH)
    }

    /// Whether TLC tests a member against the members of `e`, which it listed when it
    /// fingerprinted the state `e` is read from
    pub(super) fn lists_kept<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        self.converted && Forms::new(input, self, None, Asked::Listable).settled(e, frames, DEPTH)
    }

    /// Whether no function in the value of `e` is one over an interval, so that TLC converts each
    /// empty one to the empty record
    pub(crate) fn empties_convert<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::NonInterval).settled(e, frames, DEPTH)
    }

    /// Whether TLC tests a member of the value of `e`, in any set of it, by no predicate
    pub(crate) fn unfiltered<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::Unfiltered).settled(e, frames, DEPTH)
    }

    pub(crate) fn empty_reduces<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::EmptyReduced).settled(e, frames, DEPTH)
    }

    /// A set map appends every entry to a growing vector. A successful evaluation
    /// therefore bounds all its copies, even after destructuring a mapped tuple.
    pub(crate) fn mapped_set<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        slot: LocalSlot,
        frames: &F,
    ) -> bool {
        let Origin::MemberOf(source, outer) = frames.origin(slot) else {
            return false;
        };
        let forms = Forms::new(input, self, None, Asked::EnumSets);
        let resolve = |mut e: &'a Expr, mut at: F| {
            for _ in 0..DEPTH {
                let Some(next) = forms.follow(e, &at) else {
                    return Some((e, at));
                };
                (e, at) = next;
            }
            None
        };
        let Some((source, outer)) = resolve(source, outer) else {
            return false;
        };
        let ExprKind::SetMap(body, binds) = &source.kind else {
            return false;
        };
        let Some((body, _)) = resolve(body, bound(&outer, binds)) else {
            return false;
        };
        match &body.kind {
            ExprKind::Tuple(xs) => xs
                .get(slot.idx as usize)
                .is_some_and(|x| matches!(x.kind, ExprKind::SetMap(..))),
            ExprKind::SetMap(..) => true,
            _ => false,
        }
    }

    /// The form every value of this assignment has, even through a member or subset binding
    pub(crate) fn assignment<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        frozen: Option<&FrozenVars<'a>>,
        given: Given,
        e: &'a Expr,
        frames: &F,
    ) -> ValueForm {
        ValueForm::from_fn(|asked| Forms::new(input, self, frozen, asked).given(given, e, frames))
    }
}

/// The variables and parameters every value of which has what is asked
#[derive(Clone, Debug)]
pub(crate) struct Holders {
    pub(super) vars: Vec<bool>,
    /// Parameters some call gives a value the syntax does not tell this of
    pub(super) lost: HashSet<(ExprId, u32)>,
    /// Definitions some evaluation of whose body gives a value the syntax does not tell this of
    pub(super) results: HashSet<ExprId>,
}

/// The frames the scan of the assignments reads names in
#[derive(Clone)]
pub(super) struct Scope<'a>(Option<Rc<(Layer<'a>, Scope<'a>)>>);

#[derive(Clone)]
pub(super) enum Layer<'a> {
    Let(&'a LetGroup),
    Arguments(&'a [Expr], Scope<'a>),
    /// The names bound to members of a set
    Members(&'a Expr, Scope<'a>),
    /// `@` in an update of this EXCEPT
    Updated(ExceptUpdate<'a>, Scope<'a>),
    /// The parameters of the definition with this body
    Parameters(ExprId),
    /// Values startup normalized, with inspected shape properties
    Constants(ConstProps),
    Values,
}

impl<'a> Scope<'a> {
    pub(super) fn push(&self, layer: Layer<'a>) -> Self {
        Scope(Some(Rc::new((layer, self.clone()))))
    }

    pub(super) fn at(&self, depth: u32) -> Option<&Self> {
        (0..depth).try_fold(self, |s, _| s.0.as_ref().map(|f| &f.1))
    }
}

impl<'a> Scope<'a> {
    /// The LET definition taking arguments that `slot` names
    pub(super) fn definition(&self, slot: LocalSlot) -> Option<&'a LetDef> {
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

    fn updated(&self, update: ExceptUpdate<'a>) -> Self {
        self.push(Layer::Updated(update, self.clone()))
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
            | Layer::Constants(_)
            | Layer::Values => None,
        }
    }

    fn local(&self, slot: LocalSlot) -> Local<'a, Self> {
        let Some(at) = self.at(slot.depth) else {
            return Local::Value;
        };
        let Some(node) = at.0.as_ref() else {
            return Local::Value;
        };
        match &node.0 {
            Layer::Let(g) => g
                .defs
                .get(slot.idx as usize)
                .map_or(Local::Value, |d| Local::Let(d, at.clone())),
            Layer::Arguments(args, caller) => args
                .get(slot.idx as usize)
                .map_or(Local::Value, |a| Local::Alias(a, caller.clone())),
            Layer::Parameters(_) => Local::Argument,
            Layer::Members(..) | Layer::Updated(..) | Layer::Constants(_) | Layer::Values => {
                Local::Value
            }
        }
    }

    fn origin(&self, slot: LocalSlot) -> Origin<'a, Self> {
        match self.at(slot.depth).and_then(|s| s.0.as_deref()) {
            Some((Layer::Members(set, at), _)) => Origin::MemberOf(set, at.clone()),
            Some((Layer::Updated(u, at), _)) => Origin::PartOf(*u, at.clone()),
            Some((Layer::Parameters(body), _)) => Origin::Parameter(*body, slot.idx),
            Some((Layer::Constants(props), _)) => Origin::Constant(*props),
            Some((Layer::Let(..) | Layer::Arguments(..) | Layer::Values, _)) | None => {
                Origin::Unknown
            }
        }
    }
}
