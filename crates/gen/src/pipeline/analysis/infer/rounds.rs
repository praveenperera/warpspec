//! The rounds that grow each variable's shape to a fixed point, widen it, and narrow it again

use warpspec_sema::hir::{Expr, ExprKind, Literal};
use warpspec_sema::startup::{CompilerInput, ExpansionPolicy, ModelPurpose};
use warpspec_value::canon::Node;

use super::super::search::SearchPlan;
use super::super::shape::{ShapeId, Shapes};
use super::frames::Scoped;
use super::{BoundProof, Cx, Infer, NO_REST, Next, ROOT};

/// Rounds over Next before a growing range is moved out to a constant the model names
pub(super) const EXACT_ROUNDS: usize = 4;

/// Rounds over Next before a growing range is left open
pub(super) const STEP_ROUNDS: usize = 16;

/// Rounds over Next before the shapes are taken as they are
const MAX_ROUNDS: usize = 48;

/// Rounds that narrow what widening overshot
const NARROW_ROUNDS: usize = 3;

/// The integers the model names, with their neighbors: where a growing count is likely to end
pub(super) fn steps(input: &CompilerInput<'_>) -> Vec<i64> {
    fn visit(e: &Expr, out: &mut Vec<i64>) {
        if let ExprKind::Lit(Literal::Int(i)) = e.kind {
            out.extend([i.saturating_sub(1), i, i.saturating_add(1)]);
        }
        e.each_child(&mut |c| visit(c, out));
    }
    let mut out = vec![-1, 0, 1];
    for (_, op) in input.program.ops.iter().filter(|(_, op)| !op.library) {
        visit(&op.body, &mut out);
    }
    for v in input.startup.cfg.iter().flatten() {
        match v.node() {
            Node::Int(i) => out.extend([i64::from(i) - 1, i64::from(i), i64::from(i) + 1]),
            Node::Set(xs) => out.push(i64::try_from(xs.len()).unwrap_or(i64::MAX)),
            _ => {}
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// What the rounds over Init and Next found
pub(in crate::pipeline::analysis) struct Searched {
    /// Every state the search generates
    pub(super) states: ShapeId,
    /// The states seen before widening
    pub(super) exact: ShapeId,
    /// The states Init gives
    pub(super) first: ShapeId,
    /// How each variable's shape in `states` was arrived at, by [`VarId`](warpspec_sema::hir::VarId)
    pub(super) proofs: Vec<BoundProof>,
}

impl<'a> Infer<'a, '_> {
    pub(super) fn search(&mut self, search: &SearchPlan<'a>) -> Searched {
        let vars = self.input.program.vars.len();
        let none = self.state(vec![Shapes::BOTTOM; vars]);
        let start = Cx {
            env: ROOT,
            now: none,
            next: self.whole(none),
            init: true,
            rest: NO_REST,
            walked: false,
        };
        let first = self
            .act(search.init, start)
            .map_or(none, |end| end.next.state);
        let first_kept = self.kept(first, none);
        let actions: Vec<Scoped<'a>> = (search.actions.iter().enumerate())
            .map(|(action_idx, a)| Scoped {
                expr: a.root.expr,
                env: self.captured(action_idx, &a.frames),
            })
            .collect();
        let (mut all, mut kept) = (first, first_kept);
        let mut exact = first;
        let mut proofs = vec![BoundProof::Settled; vars];
        for round in 0..MAX_ROUNDS {
            let made = self.round(&actions, kept, none);
            all = self.join_states(all, made);
            if round < EXACT_ROUNDS {
                exact = self.cover_states(exact, made);
            }
            let reached = self.kept(made, kept);
            let grown = self.widened(kept, reached, round, &mut proofs);
            if grown == kept || self.halted.is_some() {
                break;
            }
            if round + 1 == MAX_ROUNDS {
                let (old, new) = (self.parts(kept), self.parts(grown));
                for (proof, _) in (proofs.iter_mut().zip(old.iter().zip(new)))
                    .filter(|(_, (old, new))| *old != new)
                {
                    *proof = BoundProof::CutOff;
                }
            }
            kept = grown;
        }
        // widening jumps past a bound a guard holds, which one more look from inside it finds
        for _ in 0..NARROW_ROUNDS {
            let made = self.round(&actions, kept, none);
            let reached = self.kept(made, kept);
            let narrowed = self.join_states(first_kept, reached);
            all = self.join_states(first, made);
            if narrowed == kept || self.halted.is_some() {
                break;
            }
            kept = narrowed;
        }
        Searched {
            states: all,
            exact,
            first,
            proofs,
        }
    }

    pub(super) fn round(&mut self, actions: &[Scoped<'a>], now: ShapeId, none: ShapeId) -> ShapeId {
        let mut made = none;
        for action in actions {
            let cx = Cx {
                env: action.env,
                now,
                next: self.whole(none),
                init: false,
                rest: NO_REST,
                walked: false,
            };
            if let Some(end) = self.act(action.expr, cx) {
                made = self.join_states(made, end.next.state);
            }
        }
        made
    }

    /// Only checks that prevent expansion can narrow the next round's inputs
    pub(super) fn kept(&mut self, made: ShapeId, from: ShapeId) -> ShapeId {
        let checks = &self.input.checks;
        let mut cx = Cx {
            env: ROOT,
            now: made,
            next: self.whole(made),
            init: true,
            rest: NO_REST,
            walked: false,
        };
        let kept = checks.constraints.iter().map(|c| c.expr);
        let stopping = match (self.input.config.expansion, self.input.request.purpose()) {
            (ExpansionPolicy::StopOnViolation, ModelPurpose::VerdictReady) => {
                checks.invariants.as_slice()
            }
            (ExpansionPolicy::Continue, _) | (_, ModelPurpose::Probe) => &[],
        };
        for e in kept.chain(stopping.iter().map(|c| c.expr)) {
            match self.assume(e, true, cx, 0) {
                Some(within) => cx = within,
                None => return made,
            }
        }
        let mut step = Cx {
            env: ROOT,
            now: from,
            next: cx.next,
            init: false,
            rest: NO_REST,
            walked: false,
        };
        for c in &checks.action_constraints {
            match self.assume(c.expr, true, step, 0) {
                Some(within) => step = within,
                None => return made,
            }
        }
        step.next.state
    }

    /// `old` joined with `new`, a range that still grows after the exact rounds widened, which
    /// `proofs` records by variable
    pub(super) fn widened(
        &mut self,
        old: ShapeId,
        new: ShapeId,
        round: usize,
        proofs: &mut [BoundProof],
    ) -> ShapeId {
        if round < EXACT_ROUNDS {
            return self.join_states(old, new);
        }
        let steps = match round < STEP_ROUNDS {
            true => self.steps.clone(),
            false => Vec::new(),
        };
        let (old, new) = (self.parts(old), self.parts(new));
        let parts = (old.iter().zip(new).zip(proofs))
            .map(|((o, n), proof)| {
                let wide = self.s.widen(*o, n, &steps);
                if wide != self.s.join(*o, n) {
                    *proof = BoundProof::Widened;
                }
                wide
            })
            .collect();
        self.state(parts)
    }

    /// The next state `state`, whose variables each have a value on every path or on none
    pub(super) fn whole(&mut self, state: ShapeId) -> Next {
        let vars = self.parts(state).len();
        let partly = self.state(vec![Shapes::BOTTOM; vars]);
        Next { state, partly }
    }

    /// The next states two paths may leave
    pub(super) fn join_paths(&mut self, a: Next, b: Next) -> Next {
        if a == b {
            return a;
        }
        let (xs, ys) = (self.parts(a.state), self.parts(b.state));
        let marked = self.join_states(a.partly, b.partly);
        let partly = (self.parts(marked).into_iter().zip(xs.iter().zip(ys)))
            .map(
                |(mark, (x, y))| match (*x == Shapes::BOTTOM) == (y == Shapes::BOTTOM) {
                    true => mark,
                    false => Shapes::DYNAMIC,
                },
            )
            .collect();
        Next {
            state: self.join_states(a.state, b.state),
            partly: self.state(partly),
        }
    }

    pub(super) fn join_states(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        if a == b {
            return a;
        }
        let (xs, ys) = (self.parts(a), self.parts(b));
        let parts = xs.iter().zip(ys).map(|(x, y)| self.s.join(*x, y)).collect();
        self.state(parts)
    }

    fn cover_states(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        if a == b {
            return a;
        }
        let (xs, ys) = (self.parts(a), self.parts(b));
        let parts = xs
            .iter()
            .zip(ys)
            .map(|(x, y)| self.s.cover(*x, y))
            .collect();
        self.state(parts)
    }
}
