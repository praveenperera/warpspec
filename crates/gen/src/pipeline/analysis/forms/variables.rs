//! The form of each state variable, from every assignment the checks make to it

use std::collections::HashSet;

use warpspec_sema::alias;
use warpspec_sema::alias::{Host as AliasHost, Local, Target as AliasTarget};
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{
    BuiltinId, Expr, ExprId, ExprKind, FreshVar, LetGroup, LocalSlot, OpId, Ops, PathEl, VarId,
};
use warpspec_sema::startup::CompilerInput;

use super::super::callgraph::kept;
use super::super::held::KeptFunctions;
use super::super::recursion::RecursionPlans;
use super::super::{Capture, CaptureSlot, PassedOperator, SearchPlan};
use super::class::{bound, keyed};
use super::frozen::{ConstProps, collect_top_init_eqs};
use super::scope::{CapturedSlot, FormScope, Holders, Layer, Scope};
use super::{
    Asked, DEPTH, ExceptUpdate, Forms, FrozenVars, HeldClass, Origin, ShapeFrames, VarForms,
};

/// What an assignment gives a variable
#[derive(Clone, Copy)]
pub(crate) enum Given {
    /// The value itself
    Value,
    /// A member or a subset of the value
    Part,
}

/// Init binds unprimed names. Next can also bind variables primed
/// apart by an enclosing ENABLED, up to the available witness slots.
#[derive(Clone, Copy)]
pub(crate) enum Assignment {
    Init,
    Next { slots: usize },
}

impl Assignment {
    pub(crate) fn is_apart(self, fresh: &FreshVar) -> bool {
        matches!(self, Self::Next {slots} if (fresh.slot as usize) < slots)
    }
}

struct FormsHost<'a, F> {
    assignment: Assignment,
    input: &'a CompilerInput<'a>,
    _frames: std::marker::PhantomData<F>,
}

impl<'a, F: ShapeFrames<'a>> AliasHost<'a> for FormsHost<'a, F> {
    type Frames = F;
    type Error = std::convert::Infallible;

    fn ops(&self) -> &'a Ops {
        &self.input.program.ops
    }

    fn max_depth(&self) -> u32 {
        warpspec_sema::MAX_UNFOLD_DEPTH
    }

    fn global(&self) -> Self::Frames {
        F::global()
    }

    fn let_group(
        &mut self,
        frames: &Self::Frames,
        _site: ExprId,
        group: &'a LetGroup,
    ) -> Self::Frames {
        frames.let_group(group)
    }

    fn arguments(
        &mut self,
        callee: &Self::Frames,
        _site: ExprId,
        _arities: &[u32],
        args: &'a [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error> {
        Ok(callee.arguments(args, caller))
    }

    fn local(&self, frames: &Self::Frames, slot: LocalSlot) -> Local<'a, Self::Frames> {
        frames.local(slot)
    }

    fn is_kept(&self, op: OpId) -> Result<bool, Self::Error> {
        Ok(kept(self.input, op))
    }

    fn is_apart(&self, fresh: &FreshVar) -> bool {
        self.assignment.is_apart(fresh)
    }
}

pub(crate) fn scan_target<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    lhs: &'a Expr,
    assignment: Assignment,
    frames: &F,
) -> AliasTarget<'a, F> {
    let mut host = FormsHost {
        assignment,
        input,
        _frames: std::marker::PhantomData,
    };
    match alias::target(
        &mut host,
        lhs,
        matches!(assignment, Assignment::Init),
        frames.clone(),
    ) {
        Ok(t) => t,
    }
}

pub(super) struct Scan<'a, 'r> {
    recursion: &'r RecursionPlans,
    kept: &'r KeptFunctions,
    input: &'a CompilerInput<'a>,
    assignment: Assignment,
    sites: Vec<(VarId, Given, &'a Expr, Scope<'a>)>,
    writes: Vec<FormalWrite<'a>>,
    /// What each call gives a parameter
    passed: Vec<((ExprId, u32), &'a Expr, Scope<'a>)>,
    /// Parameters given values the scan cannot see
    hidden: HashSet<(ExprId, u32)>,
    /// Bodies of definitions no alias follows
    bodies: Vec<(&'a Expr, Scope<'a>)>,
    /// Variables whose assignments the scan cannot all see
    escaped: Vec<bool>,
    /// Variables passed by name, and how the argument names each
    named: Vec<(VarId, Naming)>,
    /// Assignments to a parameter whose arguments the scan does not all follow, so that any
    /// variable passed by such a name may be the one assigned
    unfollowed: HashSet<Naming>,
    changed: Vec<bool>,
    seen: Vec<bool>,
}

/// An assignment to a parameter, which assigns each variable passed to it
struct FormalWrite<'a> {
    parameter: (ExprId, u32),
    /// How the argument has to name a variable for this to assign it
    naming: Naming,
    given: Given,
    value: &'a Expr,
    scope: Scope<'a>,
}

/// How an argument names a variable
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Naming {
    Plain,
    Primed,
}

impl Naming {
    /// What an assignment has to name on its left to assign a variable
    fn of(assignment: Assignment) -> Self {
        match assignment {
            Assignment::Init => Self::Plain,
            Assignment::Next { .. } => Self::Primed,
        }
    }

    /// An assignment that assigns a variable named so
    fn assignment(self) -> Assignment {
        match self {
            Self::Plain => Assignment::Init,
            Self::Primed => Assignment::Next { slots: 0 },
        }
    }
}

/// The parameter that `e` names, and how its argument has to name a variable for `e` to name
/// it as `naming`
fn formal<'a>(e: &'a Expr, naming: Naming, scope: &Scope<'a>) -> Option<((ExprId, u32), Naming)> {
    let (slot, naming) = match (&e.kind, naming) {
        (ExprKind::Local(slot), _) => (*slot, naming),
        (ExprKind::Prime(x), Naming::Primed) if let ExprKind::Local(slot) = x.kind => {
            (slot, Naming::Plain)
        }
        _ => return None,
    };
    match scope.origin(slot) {
        Origin::Parameter(body, index) => Some(((body, index), naming)),
        _ => None,
    }
}

/// What the assignments of the search say of each variable
pub(in crate::pipeline::analysis) fn variables<'a>(
    input: &'a CompilerInput<'a>,
    recursion: &RecursionPlans,
    kept: &KeptFunctions,
    search: &SearchPlan<'a>,
    disorders: bool,
) -> (VarForms, FrozenVars<'a>) {
    let vars = input.program.vars.len();
    let mut scan = Scan {
        input,
        recursion,
        kept,
        assignment: Assignment::Init,
        sites: Vec::new(),
        writes: Vec::new(),
        passed: Vec::new(),
        hidden: HashSet::new(),
        bodies: Vec::new(),
        escaped: vec![false; vars],
        named: Vec::new(),
        unfollowed: HashSet::new(),
        changed: vec![false; vars],
        seen: vec![false; input.program.ops.len()],
    };
    scan.visit(search.init, &Scope::global());
    scan.resolve_writes();
    let init_site_counts: Vec<usize> = {
        let mut counts = vec![0usize; vars];
        for (v, ..) in &scan.sites {
            counts[v.index()] += 1;
        }
        counts
    };
    scan.assignment = Assignment::Next { slots: 0 };
    scan.seen.fill(false);
    for a in &search.actions {
        let scope = scan.capture_scope(&a.frames);
        scan.visit(a.root.expr, &scope);
    }
    scan.resolve_writes();
    let forms = VarForms {
        disorders,
        ..scan.settle()
    };
    let holds: Vec<bool> = (scan.changed.iter().zip(&scan.escaped))
        .map(|(changed, escaped)| !changed && !escaped)
        .collect();
    let mut init_rhs = vec![None; vars];
    let mut seen_ops = vec![false; input.program.ops.len()];
    collect_top_init_eqs(
        input,
        search.init,
        &holds,
        &init_site_counts,
        &mut seen_ops,
        &mut init_rhs,
    );
    (forms, FrozenVars { holds, init_rhs })
}

/// Whether evaluating `e` itself may build a function with its keys out of order: `@@` and a bag
/// hold them as written, and `[x \in S |-> e]` as TLC enumerates `S`
pub(in crate::pipeline::analysis) fn disorders(input: &CompilerInput<'_>, e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::AtAt | BuiltinId::BagMethod(_), _) => true,
        ExprKind::FuncCons(binds, _) => {
            !(binds.iter()).all(|b| enumerates_in_order(input, &b.set, DEPTH))
        }
        _ => false,
    }
}

/// Whether `set` is written as one TLC lists in order. It enumerates a union of sets it has not
/// listed, such as `SUBSET S \cup T`, one after the other
fn enumerates_in_order(input: &CompilerInput<'_>, set: &Expr, depth: u32) -> bool {
    use BuiltinId as B;
    let Some(next) = depth.checked_sub(1) else {
        return false;
    };
    let of = |x: &Expr| enumerates_in_order(input, x, next);
    match &set.kind {
        ExprKind::SetEnum(_)
        | ExprKind::SetMap(..)
        | ExprKind::Const(_)
        | ExprKind::Builtin(B::Range | B::Boolean, _) => true,
        ExprKind::Label(x) => of(x),
        ExprKind::SetFilter(b, _) => of(&b.set),
        ExprKind::Call(op, _) => of(&input.program.ops[*op].body),
        // TLC lists the result at once where it has listed both
        ExprKind::Builtin(B::Union | B::Intersect | B::SetMinus, xs) => xs.iter().all(|x| {
            matches!(
                x.kind,
                ExprKind::SetEnum(_) | ExprKind::SetMap(..) | ExprKind::Builtin(B::Range, _)
            )
        }),
        ExprKind::Builtin(B::Subset, _) => true,
        _ => false,
    }
}

impl<'a> Scan<'a, '_> {
    /// The variables and parameters the scan sees everything given to
    fn unasked(&self) -> Holders {
        Holders {
            vars: self.escaped.iter().map(|e| !e).collect(),
            lost: self.hidden.clone(),
            results: HashSet::new(),
        }
    }

    /// Greatest fixed point over all variable and parameter forms. Losing a listed
    /// domain can invalidate an enumeration, and losing reducibility can add another
    /// source of intersection members. Either can affect an earlier question
    pub(super) fn settle(&self) -> VarForms {
        let mut forms = VarForms::from_fn(|_| self.unasked());
        loop {
            let mut changed = false;
            for asked in [
                Asked::Unique,
                Asked::FewRepeats,
                Asked::EmptyReduced,
                Asked::EnumSets,
                Asked::NonInterval,
                Asked::Alike,
                Asked::Unfiltered,
                Asked::Listed,
                Asked::Records,
                Asked::Keyed,
                Asked::Built,
                Asked::Graph,
                Asked::WholeKey,
                Asked::Computed,
                Asked::Listable,
                Asked::Tuples,
                Asked::Without(HeldClass::Record),
                Asked::Without(HeldClass::OnStrings),
                Asked::Without(HeldClass::OnIndices),
                Asked::Without(HeldClass::Tuple),
                Asked::Without(HeldClass::OnList),
            ] {
                changed |= self.refine(asked, &mut forms);
            }
            if !changed {
                return forms;
            }
        }
    }

    /// Remove claims contradicted by an assignment or argument. Each change removes
    /// at least one of the finite set of claims still held
    fn refine(&self, asked: Asked, all: &mut VarForms) -> bool {
        let held = all.of(asked);
        let settled = |given, e: &'a Expr, scope: &Scope<'a>, shared: bool| {
            let target = match shared && self.recursion.keeps_lazy(e.id()) {
                true => FunctionTarget::KeepLazy,
                false => FunctionTarget::Reduce,
            };
            let forms = Forms::new(
                self.input,
                FormScope::new(all, self.recursion, self.kept, target),
                None,
                asked,
            );
            match &e.kind {
                ExprKind::FuncCons(..)
                    if asked == Asked::Built && self.recursion.recursive_function(e.id()) =>
                {
                    forms.under_target(FunctionTarget::KeepLazy, |s| s.entries(e, scope, 1, DEPTH))
                }
                _ => forms.given(given, e, scope),
            }
        };
        let vars: Vec<VarId> = (self.sites.iter())
            .filter(|(v, given, e, scope)| {
                held.vars[v.index()] && !settled(*given, e, scope, false)
            })
            .map(|(v, ..)| *v)
            .collect();
        let lost: Vec<_> = (self.passed.iter())
            .filter(|(p, e, scope)| {
                !held.lost.contains(p) && !settled(Given::Value, e, scope, true)
            })
            .map(|(p, ..)| *p)
            .collect();
        let results: Vec<_> = (self.bodies.iter())
            .filter(|_| matches!(asked, Asked::Built | Asked::Graph | Asked::WholeKey))
            .filter(|(e, scope)| {
                !held.results.contains(&e.id()) && !settled(Given::Value, e, scope, true)
            })
            .map(|(e, _)| e.id())
            .collect();
        if vars.is_empty() && lost.is_empty() && results.is_empty() {
            return false;
        }
        let held = match asked {
            Asked::Unique => &mut all.unique,
            Asked::FewRepeats => &mut all.few_repeats,
            Asked::EmptyReduced => &mut all.empty_reduced,
            Asked::Computed => &mut all.computed,
            Asked::Listable => &mut all.listable,
            Asked::Keyed => &mut all.keyed,
            Asked::Built => &mut all.built,
            Asked::Graph => &mut all.graph,
            Asked::WholeKey => &mut all.whole_key,
            Asked::Tuples => &mut all.tuples,
            Asked::Listed => &mut all.listed,
            Asked::Records => &mut all.records,
            Asked::EnumSets => &mut all.enum_sets,
            Asked::NonInterval => &mut all.non_interval,
            Asked::Alike => &mut all.alike,
            Asked::Without(HeldClass::Record) => &mut all.no_record,
            Asked::Without(HeldClass::OnStrings) => &mut all.not_on_strings,
            Asked::Without(HeldClass::OnIndices) => &mut all.not_on_indices,
            Asked::Without(HeldClass::Tuple) => &mut all.no_tuple,
            Asked::Without(HeldClass::OnList) => &mut all.not_on_list,
            Asked::Unfiltered => &mut all.unfiltered,
        };
        vars.iter().for_each(|v| held.vars[v.index()] = false);
        held.lost.extend(lost);
        held.results.extend(results);
        true
    }

    pub(super) fn assigned(&mut self, lhs: &'a Expr, given: Given, x: &'a Expr, scope: &Scope<'a>) {
        let v = match scan_target(self.input, lhs, self.assignment, scope) {
            AliasTarget::Variable(v) => v,
            AliasTarget::Argument
                if let Some((parameter, naming)) =
                    formal(lhs, Naming::of(self.assignment), scope) =>
            {
                self.writes.push(FormalWrite {
                    parameter,
                    naming,
                    given,
                    value: x,
                    scope: scope.clone(),
                });
                return;
            }
            AliasTarget::Argument | AliasTarget::Unresolved(_) => {
                self.unfollowed.extend([Naming::Plain, Naming::Primed]);
                return;
            }
            AliasTarget::Apart(..) | AliasTarget::NotAVariable => return,
        };
        let same = matches!((given, &x.kind), (Given::Value, ExprKind::Var(w)) if *w == v);
        if matches!(self.assignment, Assignment::Next { .. }) && !same {
            self.changed[v.index()] = true;
        }
        self.sites.push((v, given, x, scope.clone()));
    }

    /// A parameter assigned here assigns each variable passed to it, through any parameters in
    /// between. Keep the right-hand side in the callee's scope, where facts hold for every caller
    fn resolve_writes(&mut self) {
        for write in std::mem::take(&mut self.writes) {
            let mut reached = vec![(write.parameter, write.naming)];
            let mut at = 0;
            while let Some(&(parameter, naming)) = reached.get(at) {
                at += 1;
                let mut passed = false;
                for (_, arg, scope) in self.passed.iter().filter(|(p, ..)| *p == parameter) {
                    passed = true;
                    match scan_target(self.input, arg, naming.assignment(), scope) {
                        AliasTarget::Variable(v) => {
                            self.changed[v.index()] |=
                                matches!(self.assignment, Assignment::Next { .. });
                            self.sites
                                .push((v, write.given, write.value, write.scope.clone()));
                        }
                        AliasTarget::Argument => match formal(arg, naming, scope) {
                            Some(outer) if !reached.contains(&outer) => reached.push(outer),
                            Some(_) => {}
                            None => self.unfollowed.extend([Naming::Plain, Naming::Primed]),
                        },
                        AliasTarget::Unresolved(_) => {
                            self.unfollowed.extend([Naming::Plain, Naming::Primed]);
                        }
                        AliasTarget::Apart(..) | AliasTarget::NotAVariable => {}
                    }
                }
                if !passed || self.hidden.contains(&parameter) {
                    self.unfollowed.insert(naming);
                }
            }
        }
        for (v, naming) in self.named.drain(..) {
            self.escaped[v.index()] |= self.unfollowed.contains(&naming);
        }
        self.unfollowed.clear();
    }

    /// Notes what a call gives the parameters of the definition with body `body`
    pub(super) fn passes(&mut self, body: ExprId, args: &'a [Expr], scope: &Scope<'a>) {
        let given = (0..).zip(args);
        self.passed
            .extend(given.map(|(i, a)| ((body, i), a, scope.clone())));
    }

    /// Notes that a definition passed as an operator is called where the scan does not see
    fn hides(&mut self, body: ExprId, params: usize) {
        self.hidden.extend((0..).take(params).map(|i| (body, i)));
    }

    pub(super) fn operator(&mut self, id: OpId) {
        if std::mem::replace(&mut self.seen[id.index()], true) || kept(self.input, id) {
            return;
        }
        let op = &self.input.program.ops[id];
        let scope = match op.params.is_empty() {
            true => Scope::global(),
            false => Scope::global().push(Layer::Parameters(op.body.id())),
        };
        self.bodies.push((&op.body, scope.clone()));
        self.visit(&op.body, &scope);
    }

    fn capture_scope(&mut self, frames: &[Capture<'a>]) -> Scope<'a> {
        frames.iter().fold(Scope::global(), |s, f| match f {
            Capture::Slots(slots) => {
                let bound = slots
                    .iter()
                    .map(|slot| match slot {
                        CaptureSlot::Value(v) => CapturedSlot::Constant(ConstProps::of_value(v)),
                        CaptureSlot::Argument(expr, inner)
                        | CaptureSlot::Operator(PassedOperator::Written(expr), inner) => {
                            let inner_scope = self.capture_scope(inner);
                            self.visit(expr, &inner_scope);
                            CapturedSlot::Argument(expr, inner_scope)
                        }
                        CaptureSlot::Operator(PassedOperator::Definition(d), inner) => {
                            self.hides(d.body.id(), d.params.len());
                            CapturedSlot::Definition(d, self.capture_scope(inner))
                        }
                    })
                    .collect();
                s.push(Layer::Captured(bound))
            }
            Capture::Definitions { group: g, .. } => self.group(g, &s),
        })
    }

    /// Visits the definitions of `g`, giving the frames the names inside it are read in
    pub(super) fn group(&mut self, g: &'a LetGroup, scope: &Scope<'a>) -> Scope<'a> {
        // a name captured from an enclosing action may already have been read
        let inner = scope.push(Layer::Let(g));
        for d in &g.defs {
            match d.params.is_empty() {
                true => {
                    if self.recursion.recursive_function(d.body.id()) {
                        self.bodies.push((&d.body, inner.clone()));
                    }
                    self.visit(&d.body, &inner)
                }
                false => {
                    let at = inner.push(Layer::Parameters(d.body.id()));
                    self.bodies.push((&d.body, at.clone()));
                    self.visit(&d.body, &at);
                }
            }
        }
        inner
    }

    pub(super) fn visit(&mut self, e: &'a Expr, scope: &Scope<'a>) {
        match &e.kind {
            ExprKind::Eq(l, r) => self.assigned(l, Given::Value, r, scope),
            ExprKind::In(l, r) => self.assigned(l, Given::Part, r, scope),
            ExprKind::Builtin(BuiltinId::Subseteq, args) => {
                if let [l, r] = args.as_slice() {
                    self.assigned(l, Given::Part, r, scope);
                }
            }
            ExprKind::Call(_, args) | ExprKind::CallLocal(_, args) => {
                for a in args {
                    for naming in [Naming::Plain, Naming::Primed] {
                        let named = naming.assignment();
                        if let AliasTarget::Variable(v) = scan_target(self.input, a, named, scope) {
                            self.named.push((v, naming));
                        }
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
                let inner = keyed(scope, binds);
                self.visit(body, &inner);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.visit(&b.set, scope);
                self.visit(body, &scope.members(b, scope));
            }
            ExprKind::Lambda(l) => {
                self.hides(l.body.id(), l.params as usize);
                self.visit(&l.body, &scope.push(Layer::Parameters(l.body.id())));
            }
            ExprKind::Except(f, ups) => {
                self.visit(f, scope);
                for u in ExceptUpdate::walk(f, ups) {
                    for el in u.path {
                        if let PathEl::Idx(ix) = el {
                            ix.iter().for_each(|i| self.visit(i, scope));
                        }
                    }
                    self.visit(u.value, &scope.updated(u));
                }
            }
            _ => e.each_child(&mut |c| self.visit(c, scope)),
        }
    }
}
