//! The one walk through calls: what evaluating an expression reaches in the operators it calls
//! or passes on, the LET definitions in its scope and its operator parameters
//!
//! An engine states what one node reaches by itself ([`CallHost::direct`]); how frames, LET
//! recursion, operator arguments and the program's recursion carry it is the same for every
//! question and decided here

use super::{Expr, ExprKind, LetGroup, LocalSlot, OpDef, OpId};
use std::collections::BTreeSet;

/// What evaluating code reaches, which only grows as more of the code is read
pub trait Reached: Clone + Default + PartialEq {
    /// Adds everything `other` reaches
    fn join(&mut self, other: &Self);
}

impl Reached for bool {
    fn join(&mut self, other: &Self) {
        *self |= *other;
    }
}

impl<T: Clone + Ord> Reached for BTreeSet<T> {
    fn join(&mut self, other: &Self) {
        self.extend(other.iter().cloned());
    }
}

/// Which definitions of a LET count towards what the LET reaches
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LetDefinitions {
    /// Each one written, whether or not the code names it
    Written,
    /// Only those the code names, at the occurrences that name them
    Named,
}

/// One question about what a program's code reaches
pub trait CallHost {
    /// The answer, for one expression or operator
    type Fact: Reached;

    /// What evaluating `e` reaches by itself, apart from its operands and what it calls
    fn direct(&self, e: &Expr) -> Self::Fact;

    /// What a call of an operator parameter reaches, or of a name from a scope outside the code.
    /// An operator passed on counts where it is passed, so a walk that reads every caller needs
    /// nothing here, and one that starts below a caller must assume whatever could be passed
    fn unknown(&self) -> Self::Fact;

    /// Whether a reference to `op` evaluates its body, and not a value kept from startup
    fn enters(&self, op: OpId) -> bool;

    /// Which LET definitions count
    fn lets(&self) -> LetDefinitions;
}

/// What each operator of a program reaches, as one [`CallHost`] asks it
#[derive(Debug)]
pub struct CallFacts<'p, H: CallHost> {
    host: H,
    ops: &'p [OpDef],
    facts: Vec<H::Fact>,
}

impl<'p, H: CallHost> CallFacts<'p, H> {
    /// Answers `host`'s question for each of `ops`, through recursion to a fixed point
    pub fn of(ops: &'p [OpDef], host: H) -> Self {
        let mut out = Self {
            host,
            ops,
            facts: vec![H::Fact::default(); ops.len()],
        };
        let order = callees_first(ops);
        loop {
            let mut grown = false;
            for &id in &order {
                if !out.host.enters(id) {
                    continue;
                }
                let op = &ops[id.index()];
                let fact = Walk::new(&out, &mut |_, _| {})
                    .under(Frame::Parameters(op.params.clone()), |w| w.visit(&op.body));
                grown |= out.facts[id.index()] != fact;
                out.facts[id.index()] = fact;
            }
            if !grown {
                return out;
            }
        }
    }

    /// What evaluating a reference to `op` reaches
    pub fn op(&self, op: OpId) -> &H::Fact {
        &self.facts[op.index()]
    }

    /// Each operator's answer, by [`OpId`]
    pub fn into_ops(self) -> Vec<H::Fact> {
        self.facts
    }

    /// What evaluating `e` reaches, where `e` names nothing from a scope around it
    pub fn expr(&self, e: &Expr) -> H::Fact {
        self.each(e, &mut |_, _| {})
    }

    /// What evaluating `e` reaches, the body of an operator with `params` or an expression with
    /// none, where `around` answers for each name from the scopes around it
    pub fn expr_in(
        &self,
        e: &Expr,
        params: &[u32],
        around: &dyn Fn(LocalSlot) -> H::Fact,
    ) -> H::Fact {
        let mut seen = |_: &Expr, _: &H::Fact| {};
        let mut walk = Walk {
            around: Some(around),
            ..Walk::new(self, &mut seen)
        };
        match params {
            [] => walk.visit(e),
            _ => walk.under(Frame::Parameters(params.to_vec()), |w| w.visit(e)),
        }
    }

    /// [`Self::expr`], calling `visit` with every expression written in `e` and what it reaches,
    /// operands before the expression that holds them. A recursive LET's definitions are visited
    /// again as their answers grow
    pub fn each(&self, e: &Expr, visit: &mut dyn FnMut(&Expr, &H::Fact)) -> H::Fact {
        Walk::new(self, visit).visit(e)
    }

    /// [`Self::each`] for the body of `op`, whose parameters are in scope there
    pub fn each_in(&self, op: OpId, visit: &mut dyn FnMut(&Expr, &H::Fact)) -> H::Fact {
        let op = &self.ops[op.index()];
        Walk::new(self, visit).under(Frame::Parameters(op.params.clone()), |w| w.visit(&op.body))
    }
}

/// The names one enclosing binder brings into scope
enum Frame<F> {
    /// Values alone, already evaluated or evaluated where they were passed
    Values,
    /// The parameters of an operator, by their arities
    Parameters(Vec<u32>),
    /// The definitions of a LET, each with what it reaches
    Definitions(Vec<F>),
}

struct Walk<'w, 'p, H: CallHost> {
    calls: &'w CallFacts<'p, H>,
    frames: Vec<Frame<H::Fact>>,
    /// Answers for a name from outside the code, in place of [`CallHost::unknown`]
    around: Option<&'w dyn Fn(LocalSlot) -> H::Fact>,
    seen: &'w mut dyn FnMut(&Expr, &H::Fact),
}

impl<'w, 'p, H: CallHost> Walk<'w, 'p, H> {
    fn new(calls: &'w CallFacts<'p, H>, seen: &'w mut dyn FnMut(&Expr, &H::Fact)) -> Self {
        Self {
            calls,
            frames: Vec::new(),
            around: None,
            seen,
        }
    }

    fn under<T>(&mut self, frame: Frame<H::Fact>, f: impl FnOnce(&mut Self) -> T) -> T {
        self.frames.push(frame);
        let out = f(self);
        self.frames.pop();
        out
    }

    fn local(&self, slot: LocalSlot) -> H::Fact {
        let inside = self.frames.len();
        let frame = (inside.checked_sub(slot.depth as usize + 1)).map(|i| &self.frames[i]);
        let idx = slot.idx as usize;
        let known = match frame {
            Some(Frame::Values) => Some(H::Fact::default()),
            Some(Frame::Parameters(arities)) => {
                (arities.get(idx) == Some(&0)).then(H::Fact::default)
            }
            Some(Frame::Definitions(facts)) => facts.get(idx).cloned(),
            None => self.around.map(|around| {
                around(LocalSlot {
                    depth: slot.depth - inside as u32,
                    ..slot
                })
            }),
        };
        known.unwrap_or_else(|| self.calls.host.unknown())
    }

    fn visit(&mut self, e: &Expr) -> H::Fact {
        let mut out = self.calls.host.direct(e);
        match &e.kind {
            ExprKind::Local(slot) | ExprKind::CallLocal(slot, _) => out.join(&self.local(*slot)),
            ExprKind::Call(op, _) | ExprKind::OpRef(op) => out.join(self.calls.op(*op)),
            _ => {}
        }
        if let ExprKind::Let(group, body) = &e.kind {
            out.join(&self.let_in(group, body));
        } else {
            e.kind.scoped_children(|child, scope| {
                let depth = self.frames.len();
                let frames = scope.frames() as usize;
                self.frames.extend((0..frames).map(|_| Frame::Values));
                out.join(&self.visit(child));
                self.frames.truncate(depth);
            });
        }
        (self.seen)(e, &out);
        out
    }

    fn let_in(&mut self, group: &LetGroup, body: &Expr) -> H::Fact {
        let depth = self.frames.len();
        let none = vec![H::Fact::default(); group.defs.len()];
        self.frames.push(Frame::Definitions(none));
        let recursive = group.defs.iter().any(|d| d.recursive);
        loop {
            let mut grown = false;
            for (i, d) in group.defs.iter().enumerate() {
                let fact = if d.params.is_empty() {
                    self.visit(&d.body)
                } else {
                    self.under(Frame::Parameters(d.params.clone()), |w| w.visit(&d.body))
                };
                let Frame::Definitions(facts) = &mut self.frames[depth] else {
                    unreachable!("the frame this LET pushed");
                };
                let mut fact = fact;
                if let Some(of) = d.evaluated_as {
                    fact.join(&facts[of as usize]);
                }
                grown |= facts[i] != fact;
                facts[i] = fact;
            }
            if !recursive || !grown {
                break;
            }
        }
        let mut out = self.visit(body);
        if let Some(Frame::Definitions(facts)) = self.frames.pop()
            && self.calls.host.lets() == LetDefinitions::Written
        {
            facts.iter().for_each(|f| out.join(f));
        }
        out
    }
}

/// The operators `e` calls or passes on, at any depth of its own text
fn callees(e: &Expr, out: &mut BTreeSet<OpId>) {
    if let ExprKind::Call(id, _) | ExprKind::OpRef(id) = &e.kind {
        out.insert(*id);
    }
    e.each_child(&mut |child| callees(child, out));
}

/// Whether evaluating `roots` may evaluate each operator's body, by [`OpId`], where `enters` says
/// whether a reference to an operator does
pub fn reachable<'e>(
    ops: &[OpDef],
    roots: impl IntoIterator<Item = &'e Expr>,
    enters: impl Fn(OpId) -> bool,
) -> Vec<bool> {
    let mut reached = vec![false; ops.len()];
    let mut work = BTreeSet::new();
    roots.into_iter().for_each(|e| callees(e, &mut work));
    while let Some(id) = work.pop_first() {
        if !std::mem::replace(&mut reached[id.index()], true) && enters(id) {
            callees(&ops[id.index()].body, &mut work);
        }
    }
    reached
}

/// Every operator, each after those it calls except where they call it back, so one pass settles
/// a program without recursion
fn callees_first(ops: &[OpDef]) -> Vec<OpId> {
    enum Step {
        Enter(OpId),
        Leave(OpId),
    }
    let mut entered = vec![false; ops.len()];
    let mut order = Vec::with_capacity(ops.len());
    let mut work: Vec<Step> = (0..ops.len())
        .rev()
        .map(|i| Step::Enter(OpId::from_index(i)))
        .collect();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(id) if !std::mem::replace(&mut entered[id.index()], true) => {
                work.push(Step::Leave(id));
                let mut called = BTreeSet::new();
                callees(&ops[id.index()].body, &mut called);
                work.extend(called.into_iter().map(Step::Enter));
            }
            Step::Enter(_) => {}
            Step::Leave(id) => order.push(id),
        }
    }
    order
}
