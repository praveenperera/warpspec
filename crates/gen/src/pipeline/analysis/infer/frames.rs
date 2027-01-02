//! The frames a walk evaluates in, shared by the walks that meet the same operator with the same shapes

use std::rc::Rc;

use warpspec_sema::alias::{Host as AliasHost, Local};
use warpspec_sema::hir::{
    Expr, ExprId, ExprKind, FreshVar, Lambda, LetDef, LetGroup, LocalSlot, OpId, Ops,
};

use super::super::callgraph::kept;
use super::super::search::{Capture, CaptureSlot, PassedOperator};
use super::super::shape::{ShapeId, Shapes};
use super::{Cx, EXACT_CALLS, EXACT_DEPTH, EnvId, Infer, MAX_DEPTH, ROOT, STEP_DEPTH};

/// The lexical site that opened a frame of local names, so distinct binders can never alias
/// in [`Infer::env_ids`] even when their parent environment and slot keys match
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::pipeline::analysis) enum BinderSite {
    Root,
    Capture(usize, usize),
    CaptureArg(ExprId, usize),
    Quant(ExprId, u32),
    Let(ExprId),
    Call(OpId),
    LetCall(ExprId),
    Lambda(ExprId),
    FuncCons(ExprId, u32),
    SetFilter(ExprId),
    SetMap(ExprId, u32),
    Choose(ExprId),
    ExceptAt(ExprId, u32),
}

/// An expression paired with the lexical environment its free local slots refer to
#[derive(Clone, Copy)]
pub(super) struct Scoped<'a> {
    pub(super) expr: &'a Expr,
    pub(super) env: EnvId,
}

impl PartialEq for Scoped<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.expr.id() == other.expr.id() && self.env == other.env
    }
}

impl Eq for Scoped<'_> {}

impl std::hash::Hash for Scoped<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.expr.id().hash(state);
        self.env.hash(state);
    }
}

/// What a local name stands for
#[derive(Clone)]
pub(super) enum Slot<'a> {
    Shape(ShapeId),
    /// An argument that reads a next state or one a composition walks through, read again at
    /// each use
    Lazy(Scoped<'a>),
    Let(&'a LetDef),
    Op(Callee<'a>),
}

#[derive(Clone, Copy)]
pub(super) enum Callee<'a> {
    Global(OpId),
    Lambda(&'a Lambda, EnvId),
    Let(&'a LetDef, EnvId),
}

/// What identifies a slot, so equal frames are one frame
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum SlotKey {
    Shape(ShapeId),
    Expr(ExprId, EnvId),
    Let(ExprId),
    Global(OpId),
}

pub(in crate::pipeline::analysis) struct Frame<'a> {
    pub(super) site: BinderSite,
    pub(super) slots: Rc<[Slot<'a>]>,
    pub(super) next: EnvId,
}

impl<'a> Infer<'a, '_> {
    // names

    pub(super) fn push(&mut self, next: EnvId, site: BinderSite, slots: Vec<Slot<'a>>) -> EnvId {
        let keys: Vec<SlotKey> = slots
            .iter()
            .map(|s| match s {
                Slot::Shape(id) => SlotKey::Shape(*id),
                Slot::Lazy(scoped) => SlotKey::Expr(scoped.expr.id(), scoped.env),
                Slot::Let(d) => SlotKey::Let(d.body.id()),
                Slot::Op(Callee::Global(op)) => SlotKey::Global(*op),
                Slot::Op(Callee::Lambda(l, env)) => SlotKey::Expr(l.body.id(), *env),
                Slot::Op(Callee::Let(d, env)) => SlotKey::Expr(d.body.id(), *env),
            })
            .collect();
        if let Some(id) = self.env_ids.get(&(next, site, keys.clone())) {
            return *id;
        }
        let id = EnvId(u32::try_from(self.frames.len()).unwrap_or(ROOT.0));
        self.frames.push(Frame {
            site,
            slots: slots.into(),
            next,
        });
        self.env_ids.insert((next, site, keys), id);
        id
    }

    pub(super) fn let_frame(&mut self, g: &'a LetGroup, env: EnvId, site: BinderSite) -> EnvId {
        self.push(env, site, g.defs.iter().map(Slot::Let).collect())
    }

    /// The definition a LET that is evaluated binds in the slot of `d`, which the frame `at`
    /// binds as a LET that is enumerated does; inference does not tell the two apart and
    /// admits what either gives ([`LetDef::evaluated_as`])
    pub(super) fn evaluated(&self, d: &LetDef, at: EnvId) -> Option<&'a LetDef> {
        let of = d.evaluated_as?;
        match self.frames.get(at.0 as usize)?.slots.get(of as usize)? {
            Slot::Let(original) => Some(original),
            Slot::Shape(_) | Slot::Lazy(_) | Slot::Op(_) => None,
        }
    }

    pub(super) fn captured(&mut self, action_idx: usize, frames: &[Capture<'a>]) -> EnvId {
        self.captured_with(frames, &|frame_idx| {
            BinderSite::Capture(action_idx, frame_idx)
        })
    }

    fn captured_with(
        &mut self,
        frames: &[Capture<'a>],
        site_for: &dyn Fn(usize) -> BinderSite,
    ) -> EnvId {
        frames
            .iter()
            .enumerate()
            .fold(ROOT, |env, (frame_idx, frame)| {
                let site = site_for(frame_idx);
                match frame {
                    Capture::Slots(slots) => {
                        let slots = slots
                            .iter()
                            .map(|slot| match slot {
                                CaptureSlot::Value(v) => Slot::Shape(self.s.value((*v).clone())),
                                CaptureSlot::Argument(expr, inner) => {
                                    let inner_env = self.captured_with(inner, &|idx| {
                                        BinderSite::CaptureArg(expr.id(), idx)
                                    });
                                    Slot::Lazy(Scoped {
                                        expr,
                                        env: inner_env,
                                    })
                                }
                                CaptureSlot::Operator(op, inner) => {
                                    let at = match op {
                                        PassedOperator::Written(e) => e.id(),
                                        PassedOperator::Definition(d) => d.body.id(),
                                    };
                                    let inner_env = self.captured_with(inner, &|idx| {
                                        BinderSite::CaptureArg(at, idx)
                                    });
                                    match op {
                                        PassedOperator::Written(e) => self
                                            .callee(e, inner_env)
                                            .map_or(Slot::Shape(Shapes::DYNAMIC), Slot::Op),
                                        PassedOperator::Definition(d) => {
                                            Slot::Op(Callee::Let(d, inner_env))
                                        }
                                    }
                                }
                            })
                            .collect();
                        self.push(env, site, slots)
                    }
                    Capture::Definitions { group: g, .. } => self.let_frame(g, env, site),
                }
            })
    }

    pub(super) fn lookup(&self, env: EnvId, slot: LocalSlot) -> Option<(Slot<'a>, EnvId)> {
        let mut at = env;
        for _ in 0..slot.depth {
            at = self.frames.get(at.0 as usize)?.next;
        }
        let frame = self.frames.get(at.0 as usize)?;
        Some((frame.slots.get(slot.idx as usize)?.clone(), at))
    }

    /// `env` with the shape `slot` holds replaced
    pub(super) fn replaced(&mut self, env: EnvId, slot: LocalSlot, shape: ShapeId) -> EnvId {
        let Some(frame) = self.frames.get(env.0 as usize) else {
            return env;
        };
        let (site, mut slots, next) = (frame.site, frame.slots.to_vec(), frame.next);
        match slot.depth.checked_sub(1) {
            Some(depth) => {
                let next = self.replaced(next, LocalSlot { depth, ..slot }, shape);
                self.push(next, site, slots)
            }
            None => {
                if let Some(at) = slots.get_mut(slot.idx as usize) {
                    *at = Slot::Shape(shape);
                }
                self.push(next, site, slots)
            }
        }
    }

    pub(super) fn callee(&self, e: &'a Expr, env: EnvId) -> Option<Callee<'a>> {
        match &e.kind {
            ExprKind::OpRef(op) => Some(Callee::Global(*op)),
            ExprKind::Lambda(l) => Some(Callee::Lambda(l, env)),
            ExprKind::Local(slot) => match self.lookup(env, *slot)? {
                (Slot::Op(c), _) => Some(c),
                (Slot::Let(d), at) => Some(Callee::Let(d, at)),
                (Slot::Shape(_) | Slot::Lazy(_), _) => None,
            },
            _ => None,
        }
    }

    /// The body of `c` and the frames it reads its arguments in
    pub(super) fn enter(
        &mut self,
        c: Callee<'a>,
        args: &'a [Expr],
        cx: Cx,
    ) -> Option<(&'a Expr, Cx)> {
        let (body, arities, outer, site): (&'a Expr, Vec<u32>, EnvId, BinderSite) = match c {
            Callee::Global(id) => {
                let op = &self.input.program.ops[id];
                (&op.body, op.params.clone(), ROOT, BinderSite::Call(id))
            }
            Callee::Lambda(l, env) => (
                &l.body,
                vec![0; l.params as usize],
                env,
                BinderSite::Lambda(l.body.id()),
            ),
            Callee::Let(d, env) => (
                &d.body,
                d.params.clone(),
                env,
                BinderSite::LetCall(d.body.id()),
            ),
        };
        if arities.len() != args.len() {
            return None;
        }
        // a name for a variable, which the definition may prime
        let named = |s: &mut Self, a| s.target(a, Cx { init: true, ..cx }, 0).is_some();
        let around = self.outer_arguments(body.id());
        let mut slots = Vec::with_capacity(args.len());
        for (at, (arity, a)) in arities.into_iter().zip(args).enumerate() {
            slots.push(if arity > 0 {
                Slot::Op(self.callee(a, cx.env)?)
            } else if named(self, a) || self.reads_next(a, cx) || self.reads_walked(a, cx) {
                Slot::Lazy(Scoped {
                    expr: a,
                    env: cx.env,
                })
            } else {
                let mut shape = self.eval(a, cx);
                shape = self.deep_argument(around.as_deref(), at, shape);
                Slot::Shape(shape)
            });
        }
        let env = match slots.is_empty() {
            true => outer,
            false => self.push(outer, site, slots),
        };
        Some((body, Cx { env, ..cx }))
    }

    /// Whether the definition may read the argument `a` from another state than the one it is
    /// called in, as the second action of a composition does
    fn reads_walked(&mut self, a: &'a Expr, cx: Cx) -> bool {
        if !self.composes {
            return false;
        }
        let none = self.state(vec![Shapes::BOTTOM; self.input.program.vars.len()]);
        self.eval(a, cx) != self.eval(a, Cx { now: none, ..cx })
    }

    /// The arguments of the innermost call of `body` being read
    fn outer_arguments(&self, body: ExprId) -> Option<Rc<[Slot<'a>]>> {
        let (_, env) = self.calls.iter().rev().find(|(id, _)| *id == body)?;
        Some(self.frames.get(env.0 as usize)?.slots.clone())
    }

    /// What is taken for the argument `at` of a call, that holds `shape`. One nested deep holds
    /// no known value. In a recursion it also holds that of the call outside, whose arguments
    /// are `outer`, and is widened so that one which counts up or down is soon the same at every
    /// level
    fn deep_argument(&mut self, outer: Option<&[Slot<'a>]>, at: usize, shape: ShapeId) -> ShapeId {
        let many = outer.is_some() && self.within > EXACT_CALLS;
        if self.depth <= EXACT_DEPTH && !many {
            return shape;
        }
        let shape = self.s.open(shape);
        let Some(Slot::Shape(before)) = outer.and_then(|slots| slots.get(at)) else {
            return shape;
        };
        let steps = match self.depth < STEP_DEPTH && !many {
            true => self.steps.clone(),
            false => Vec::new(),
        };
        self.s.widen(*before, shape, &steps)
    }

    /// As [`Self::deep_argument`], for the `key` a function whose body is `body` is applied to
    pub(super) fn deep_key(&mut self, body: ExprId, key: ShapeId) -> ShapeId {
        match self.outer_arguments(body).as_deref() {
            Some(outer @ [_]) => self.deep_argument(Some(outer), 0, key),
            Some(_) | None => key,
        }
    }

    pub(super) fn enter_shapes(&mut self, c: Callee<'a>, args: Vec<ShapeId>) -> Scoped<'a> {
        let (expr, outer, site): (&'a Expr, EnvId, BinderSite) = match c {
            Callee::Global(id) => (&self.input.program.ops[id].body, ROOT, BinderSite::Call(id)),
            Callee::Lambda(l, env) => (&l.body, env, BinderSite::Lambda(l.body.id())),
            Callee::Let(d, env) => (&d.body, env, BinderSite::LetCall(d.body.id())),
        };
        let env = self.push(outer, site, args.into_iter().map(Slot::Shape).collect());
        Scoped { expr, env }
    }

    // values

    /// The result of a definition's body, a recursive one read until its result settles
    pub(super) fn body(&mut self, e: &'a Expr, cx: Cx) -> ShapeId {
        let key = (e.id(), cx);
        if let Some(id) = self.memo.get(&key) {
            return *id;
        }
        if let Some((assumed, used)) = self.active.get_mut(&key) {
            *used = true;
            return *assumed;
        }
        if self.depth >= MAX_DEPTH {
            return Shapes::DYNAMIC;
        }
        if self.depth == 0 {
            self.within = 0;
        }
        let inside = self.calls.iter().any(|(id, _)| *id == e.id());
        self.within = self.within.saturating_add(u32::from(inside));
        self.depth += 1;
        let mut assumed = Shapes::BOTTOM;
        let start = self.log.len();
        for _ in 0..8 {
            self.active.insert(key, (assumed, false));
            self.calls.push((e.id(), cx.env));
            let got = self.eval(e, cx);
            self.calls.pop();
            let used = self.active.remove(&key).is_some_and(|(_, used)| used);
            let grown = self.s.join(assumed, got);
            if !used || grown == assumed {
                assumed = grown;
                break;
            }
            assumed = grown;
            for stale in self.log.split_off(start) {
                self.memo.remove(&stale);
            }
        }
        self.depth -= 1;
        self.memo.insert(key, assumed);
        self.log.push(key);
        assumed
    }
}

pub(super) struct InferHost<'i, 'a, 'c>(pub(super) &'i mut Infer<'a, 'c>);

impl<'a> AliasHost<'a> for InferHost<'_, 'a, '_> {
    type Frames = EnvId;
    type Error = std::convert::Infallible;

    fn ops(&self) -> &'a Ops {
        &self.0.input.program.ops
    }

    fn max_depth(&self) -> u32 {
        warpspec_sema::MAX_UNFOLD_DEPTH
    }

    fn global(&self) -> Self::Frames {
        ROOT
    }

    fn let_group(
        &mut self,
        frames: &Self::Frames,
        site: ExprId,
        group: &'a LetGroup,
    ) -> Self::Frames {
        self.0.let_frame(group, *frames, BinderSite::Let(site))
    }

    fn arguments(
        &mut self,
        callee: &Self::Frames,
        site: ExprId,
        _arities: &[u32],
        args: &'a [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error> {
        let slots = args
            .iter()
            .map(|a| {
                Slot::Lazy(Scoped {
                    expr: a,
                    env: *caller,
                })
            })
            .collect();
        Ok(self.0.push(*callee, BinderSite::LetCall(site), slots))
    }

    fn local(&self, frames: &Self::Frames, slot: LocalSlot) -> Local<'a, Self::Frames> {
        match self.0.lookup(*frames, slot) {
            Some((Slot::Lazy(scoped), _)) => Local::Alias(scoped.expr, scoped.env),
            Some((Slot::Let(d), at)) => Local::Let(d, at),
            Some((Slot::Op(Callee::Global(op)), _)) => Local::Global(op),
            Some((Slot::Op(Callee::Let(d, at)), _)) => Local::Let(d, at),
            Some((Slot::Shape(_) | Slot::Op(Callee::Lambda(..)), _)) | None => Local::Value,
        }
    }

    fn is_kept(&self, op: OpId) -> Result<bool, Self::Error> {
        Ok(kept(self.0.input, op))
    }

    fn is_apart(&self, _fresh: &FreshVar) -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::fs;
    use std::sync::Arc;

    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, startup};
    use warpspec_sema::hir::{BuiltinId, ExprKind, LocalSlot};
    use warpspec_sema::startup::CompilerInput;

    use super::*;
    use crate::pipeline::analysis::infer::{reads::touched, rounds::steps};
    use crate::pipeline::analysis::shape::Span;
    use crate::pipeline::control::{PollState, Polling, Unbounded};
    use crate::pipeline::types::{CompileRequest, CompileTarget, EffectGrant};

    fn load_input(name: &str, body: &str, cfg: &str) -> Arc<StartupSnapshot> {
        let dir = tempfile::tempdir().unwrap();
        let tla_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        let tla = format!("---- MODULE {name} ----\nEXTENDS Naturals\n{body}\n====\n");
        fs::write(&tla_path, tla).unwrap();
        fs::write(&cfg_path, cfg).unwrap();
        startup(
            &tla_path,
            &cfg_path,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| {
                Ok(match outcome {
                    StartupOutcome::Ready(ready) => Arc::clone(ready.snapshot().unwrap()),
                    StartupOutcome::Settled(report) => {
                        panic!("expected Ready startup, got settled: {:?}", report.verdict)
                    }
                })
            },
        )
        .unwrap()
    }

    fn new_infer<'a, 'c>(input: &'a CompilerInput<'a>, control: Polling<'c>) -> Infer<'a, 'c> {
        Infer {
            input,
            touched: touched(input),
            s: Shapes::new(&input.startup.tree),
            control,
            halted: None,
            frames: vec![Frame {
                site: BinderSite::Root,
                slots: Rc::new([]),
                next: ROOT,
            }],
            env_ids: HashMap::new(),
            memo: HashMap::new(),
            closed: HashMap::new(),
            acted: HashMap::new(),
            log: Vec::new(),
            active: HashMap::new(),
            calls: Vec::new(),
            within: 0,
            univ: Vec::new(),
            depth: 0,
            steps: steps(input),
            composes: false,
            rests: Vec::new(),
            rest_ids: HashMap::new(),
        }
    }

    #[test]
    fn distinct_binder_sites_never_alias_and_same_site_memoizes() {
        let snap = load_input(
            "BinderSites",
            r#"VARIABLE f
Helper(k) == k = 1
Init == f = [p \in 1..2 |-> [i \in 1..2 |-> 0]]
Next == UNCHANGED f
Inv == \A p \in 1..2, q \in 1..2 : Helper(p) \/ f[p][q] = 0"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let req = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let input = snap.compiler_input(req).unwrap();
        let state = PollState::default();
        let mut run = new_infer(&input, Polling::new(&Unbounded, &state));

        let q_expr = input
            .program
            .ops
            .iter()
            .find(|(_, op)| op.name == "Inv")
            .unwrap()
            .1
            .body
            .id();
        let op_id = input
            .program
            .ops
            .iter()
            .find(|(_, op)| op.name == "Helper")
            .unwrap()
            .0;
        let shape = run.s.int(Span::new(1, 2));
        let slot = vec![Slot::Shape(shape)];

        let q0 = run.push(ROOT, BinderSite::Quant(q_expr, 0), slot.clone());
        let q1 = run.push(ROOT, BinderSite::Quant(q_expr, 1), slot.clone());
        let call = run.push(ROOT, BinderSite::Call(op_id), slot.clone());
        let func = run.push(ROOT, BinderSite::FuncCons(q_expr, 0), slot.clone());
        let q0_again = run.push(ROOT, BinderSite::Quant(q_expr, 0), slot);

        assert_eq!(q0, q0_again);
        assert_ne!(q0, q1);
        assert_ne!(q0, call);
        assert_ne!(q0, func);
        assert_ne!(q1, call);

        // narrowing a slot preserves its original BinderSite
        let narrowed = run.s.int(Span::new(1, 1));
        let q0_narrow = run.replaced(q0, LocalSlot { depth: 0, idx: 0 }, narrowed);
        let call_narrow = run.replaced(call, LocalSlot { depth: 0, idx: 0 }, narrowed);
        assert_ne!(q0_narrow, call_narrow);
        assert_eq!(
            run.frames[q0_narrow.0 as usize].site,
            BinderSite::Quant(q_expr, 0)
        );
        assert_eq!(
            run.frames[call_narrow.0 as usize].site,
            BinderSite::Call(op_id)
        );
    }

    #[test]
    fn same_place_tracks_scopes_across_nested_and_shadowed_quantifiers() {
        let snap = load_input(
            "ScopedPlace",
            r#"VARIABLE f
Init == f = [p \in 1..2 |-> [i \in 1..2 |-> 0]]
Next == UNCHANGED f
Inv == \A p \in 1..2 : \A i \in DOMAIN f[p] : \A q \in 1..2 : f[p][i] <= 5 /\ f[q][i] <= 5"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let req = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let input = snap.compiler_input(req).unwrap();
        let state = PollState::default();
        let mut run = new_infer(&input, Polling::new(&Unbounded, &state));

        let inv = &input
            .program
            .ops
            .iter()
            .find(|(_, op)| op.name == "Inv")
            .unwrap()
            .1
            .body;
        let ExprKind::Quant(true, _, mid) = &inv.kind else {
            panic!("expected outer quantifier");
        };
        let ExprKind::Quant(true, mid_binds, inner) = &mid.kind else {
            panic!("expected middle quantifier");
        };
        let ExprKind::Builtin(BuiltinId::Domain, dom_args) = &mid_binds[0].set.kind else {
            panic!("expected DOMAIN f[p]");
        };
        let outer_fp = &dom_args[0];
        let ExprKind::Quant(true, _, body) = &inner.kind else {
            panic!("expected inner quantifier");
        };
        let ExprKind::And(conjuncts) = &body.kind else {
            panic!("expected conjunction");
        };
        let ExprKind::Builtin(BuiltinId::Le, le_p) = &conjuncts[0].kind else {
            panic!("expected Le");
        };
        let ExprKind::App(inner_fp, _) = &le_p[0].kind else {
            panic!("expected f[p][i]");
        };
        let ExprKind::Builtin(BuiltinId::Le, le_q) = &conjuncts[1].kind else {
            panic!("expected Le");
        };
        let ExprKind::App(inner_fq, _) = &le_q[0].kind else {
            panic!("expected f[q][i]");
        };

        let dom_shape = run.s.int(Span::new(1, 2));
        let env_p = run.push(
            ROOT,
            BinderSite::Quant(inv.id(), 0),
            vec![Slot::Shape(dom_shape)],
        );
        let env_i = run.push(
            env_p,
            BinderSite::Quant(mid.id(), 0),
            vec![Slot::Shape(dom_shape)],
        );
        let env_q = run.push(
            env_i,
            BinderSite::Quant(inner.id(), 0),
            vec![Slot::Shape(dom_shape)],
        );

        let dom_place = Scoped {
            expr: outer_fp,
            env: env_p,
        };
        let same_p = Scoped {
            expr: inner_fp,
            env: env_q,
        };
        let shadowed_q = Scoped {
            expr: inner_fq,
            env: env_q,
        };

        assert!(
            run.same_place(dom_place, same_p, 16),
            "outer f[p] must match f[p] referenced at a deeper LocalSlot depth"
        );
        assert!(
            !run.same_place(dom_place, shadowed_q, 16),
            "outer f[p] must not alias inner f[q] even with identical slot shapes"
        );
    }
}
