//! Value expressions: specialized to a [`CoreVal`], never branching statements
//!
//! A condition known only at run time evaluates each arm it guards inside a [`CoreStmt::If`] on
//! the arm's path condition ([`Spec::arm`]), so the checks and effects an arm writes happen only
//! where TLC evaluates that arm; the arms' values are joined with a total `Select` on the same
//! condition. `/\`, `\/`, `=>`, quantifiers and CHOOSE short-circuit the same way, as TLC does

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprKind, Literal, LocalSlot, Name, PathEl, VarId,
};
use warpspec_value::canon::{CanonValue, Node, Read, Reader, ops};

use super::env::{Bound, Callable, Env, let_frame, lookup, push};
use super::{
    Halt, MAX_UNFOLD, MAX_UNROLL, Mode, R, Spec, St, admission, decline, sorts, unsupported,
};
use crate::pipeline::types::{
    CoreBinOp, CoreExpr, CoreStmt, CoreUnOp, CoreVal, DeclineReason, Sort, TempId,
};

/// The members of a static set, or none for a value that is no set
pub(super) fn members(v: &CanonValue) -> Option<Vec<CanonValue>> {
    match v.node() {
        Node::Set(xs) => Some(xs.to_vec()),
        _ => None,
    }
}

impl<'a> Spec<'a> {
    /// Specializes the value of `e` in `env`, reading the state as `st` says
    pub(super) fn value(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let id = Some(e.id());
        match &e.kind {
            ExprKind::Lit(Literal::Bool(b)) => Ok(self.bool(*b)),
            ExprKind::Lit(Literal::Int(i)) => match i32::try_from(*i) {
                Ok(i) => Ok(CoreVal::Static(self.tree.int(i))),
                Err(_) => unsupported(format!("the integer literal {i} is past TLC's 32 bits")),
            },
            ExprKind::Lit(Literal::Str(n)) => self.string(*n).map(CoreVal::Static),
            ExprKind::Const(c) => match self.input.startup.cfg.get(c.index()) {
                Some(Ok(v)) => Ok(CoreVal::Static(v.clone())),
                Some(Err(err)) => Err(admission(self.input.program.const_name(*c).into(), err)),
                None => unsupported("a constant startup did not compute"),
            },
            ExprKind::EvalError(msg) => self.fail(FaultCause::EvalError, msg.to_string(), id),
            ExprKind::Unsupported(why) => unsupported(why.to_string()),
            ExprKind::Local(slot) => self.local(*slot, env, st),
            ExprKind::Label(x) => self.value(x, env, st),
            ExprKind::Var(v) => self.read_var(*v, st, e),
            ExprKind::Primed(v) => self.read_primed(*v, st, e),
            ExprKind::Prime(x) => match st.mode {
                Mode::Next | Mode::Step => {
                    let next = St {
                        mode: Mode::Successor,
                        primed: st.primed.clone(),
                    };
                    self.value(x, env, &next)
                }
                Mode::Successor => self.value(x, env, st),
                Mode::Init | Mode::State => unsupported("a primed expression outside an action"),
            },
            ExprKind::Call(op, args) => self.call(Callable::Global(*op), args, env, st),
            ExprKind::CallLocal(slot, args) => {
                let Some((b, at)) = lookup(env, *slot) else {
                    return unsupported("a local name past its frames");
                };
                match b {
                    Bound::Let(def) if def.params.is_empty() && args.is_empty() => {
                        self.unfold(|s| s.value(&def.body, &at, st))
                    }
                    Bound::Let(def) => self.call(Callable::Let(def, at), args, env, st),
                    Bound::Op(c) => self.call(c, args, env, st),
                    Bound::Val(_) | Bound::Lazy(..) => {
                        unsupported("a value applied as an operator")
                    }
                }
            }
            ExprKind::Builtin(b, args) => self.builtin(*b, args, env, st, e),
            ExprKind::And(xs) => self.junction(true, xs, env, st),
            ExprKind::Or(xs) => self.junction(false, xs, env, st),
            ExprKind::Not(x) => {
                let v = self.value(x, env, st)?;
                let v = self.boolean(v, "a negation", id)?;
                Ok(self.not(v))
            }
            ExprKind::Implies(a, b) => {
                let a = self.value(a, env, st)?;
                let a = self.boolean(a, "an implication", id)?;
                let na = self.not(a);
                self.short(false, na, |s| {
                    let v = s.value(b, env, st)?;
                    s.boolean(v, "an implication", id)
                })
            }
            ExprKind::Equiv(a, b) => {
                let a = self.value(a, env, st)?;
                let a = self.boolean(a, "an equivalence", id)?;
                let b = self.value(b, env, st)?;
                let b = self.boolean(b, "an equivalence", id)?;
                self.eq(a, b, id)
            }
            ExprKind::Eq(a, b) => {
                let a = self.value(a, env, st)?;
                let b = self.value(b, env, st)?;
                self.eq(a, b, id)
            }
            ExprKind::Neq(a, b) => {
                let a = self.value(a, env, st)?;
                let b = self.value(b, env, st)?;
                let v = self.eq(a, b, id)?;
                Ok(self.not(v))
            }
            ExprKind::In(x, s) => self.member(x, s, env, st),
            ExprKind::NotIn(x, s) => {
                let v = self.member(x, s, env, st)?;
                Ok(self.not(v))
            }
            ExprKind::If(c, a, b) => {
                let c = self.value(c, env, st)?;
                let c = self.boolean(c, "an IF condition", id)?;
                self.cond(c, |s| s.value(a, env, st), |s| s.value(b, env, st))
            }
            ExprKind::Case(arms, other) => self.case(arms, other.as_deref(), env, st, e),
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env);
                self.value(body, &env, st)
            }
            ExprKind::Quant(forall, binds, body) => self.quant(*forall, binds, body, env, st, e),
            ExprKind::Choose(b, body) => self.choose(b, body, env, st, e),
            ExprKind::SetEnum(xs) => {
                let vs = xs
                    .iter()
                    .map(|x| self.value(x, env, st))
                    .collect::<R<Vec<_>>>()?;
                self.make_set(vs, id)
            }
            ExprKind::SetFilter(b, p) => self.filter(b, p, env, st, e),
            ExprKind::SetMap(body, binds) => self.map(body, binds, env, st, e),
            ExprKind::FuncCons(binds, body) => self.func_cons(binds, body, env, st, e),
            ExprKind::Tuple(xs) => {
                let vs = xs
                    .iter()
                    .map(|x| self.value(x, env, st))
                    .collect::<R<Vec<_>>>()?;
                self.make_seq(vs, id)
            }
            ExprKind::Record(fs) => {
                let mut vs = Vec::with_capacity(fs.len());
                for (n, x) in fs {
                    vs.push((*n, self.value(x, env, st)?));
                }
                self.make_record(vs, id)
            }
            ExprKind::Except(f, ups) => {
                let mut f = self.value(f, env, st)?;
                for (path, x) in ups {
                    f = self.except(f, path, x, env, st, e)?;
                }
                Ok(f)
            }
            ExprKind::App(f, args) => {
                let f = self.value(f, env, st)?;
                let k = match args.as_slice() {
                    [a] => self.value(a, env, st)?,
                    many => {
                        let vs = many
                            .iter()
                            .map(|x| self.value(x, env, st))
                            .collect::<R<Vec<_>>>()?;
                        self.make_seq(vs, id)?
                    }
                };
                self.apply(f, k, id)
            }
            ExprKind::Field(r, n) => {
                let r = self.value(r, env, st)?;
                let k = CoreVal::Static(self.string(*n)?);
                self.apply(r, k, id)
            }
            ExprKind::FuncSet(..) | ExprKind::RecordSet(_) | ExprKind::Product(_) => {
                let v = self.static_set(e, env, st)?;
                Ok(CoreVal::Static(v))
            }
            ExprKind::Fresh(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => unsupported("an action-level or temporal form as a value"),
        }
    }

    /// The canonical string of a name the program states, ranked as startup interned it
    pub(super) fn string(&self, n: Name) -> R<CanonValue> {
        let text = self.input.program.names.text(n);
        let Some(name) = self.tree.names().get(text) else {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: format!("the string {text:?} has no rank startup gave it"),
            }));
        };
        self.tree
            .str(name)
            .map_err(|d| Halt::Decline(decline(d, None)))
    }

    fn local(&mut self, slot: LocalSlot, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let Some((b, at)) = lookup(env, slot) else {
            return unsupported("a local name past its frames");
        };
        match b {
            Bound::Val(v) => Ok(v),
            Bound::Lazy(x, xenv) => self.value(x, &xenv, st),
            Bound::Let(def) if def.params.is_empty() => {
                if self.has_effects(&def.body, &at) {
                    return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: format!(
                            "the LET definition {} has effects TLC runs when it is first used",
                            def.name
                        ),
                    }));
                }
                self.unfold(|s| s.value(&def.body, &at, st))
            }
            Bound::Let(_) | Bound::Op(_) => unsupported("an operator used as a value"),
        }
    }

    fn read_var(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Init | Mode::Successor => self.assigned(v, st, e),
            Mode::Next | Mode::State | Mode::Step => {
                let sort = self.var_sort(v);
                Ok(self.b.bind(CoreExpr::ReadVar(v), sort))
            }
        }
    }

    fn read_primed(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Next | Mode::Step | Mode::Successor => self.assigned(v, st, e),
            Mode::Init | Mode::State => unsupported("a primed variable outside an action"),
        }
    }

    /// The value a path gave variable `v`, or TLC's error for one it has not assigned yet
    fn assigned(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match &st.primed[v.index()] {
            Some(x) => Ok(x.clone()),
            None => self.fail(
                FaultCause::UndefinedIdent,
                format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    self.input.program.var_name(v)
                ),
                Some(e.id()),
            ),
        }
    }

    /// Runs `f` one operator call deeper, declining recursion no static argument bounds
    pub(super) fn unfold<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.depth >= MAX_UNFOLD {
            return Err(Halt::Decline(DeclineReason::UnboundedRecursion {
                scc: Vec::new(),
                why: format!("operator calls nest past {MAX_UNFOLD} levels"),
            }));
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    /// The environment of `c`'s body applied to `args`, which are written in `env`
    pub(super) fn call_frame(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
    ) -> R<(&'a Expr, Env<'a>)> {
        let (params, body, outer): (&[u32], &'a Expr, Env<'a>) = match c {
            Callable::Global(id) => {
                let op = &self.input.program.ops[*id];
                if op.rec_fn || op.rec_dom_owner.is_some() {
                    return unsupported(format!("the recursive function {}", op.name));
                }
                (&op.params, &op.body, None)
            }
            Callable::Lambda(l, lenv) => {
                if args.len() != l.params as usize {
                    return unsupported("a LAMBDA applied to the wrong number of arguments");
                }
                let arity = vec![0; l.params as usize];
                return self
                    .arg_slots(&arity, args, env)
                    .map(|slots| (&l.body, push(lenv, slots)));
            }
            Callable::Let(def, fenv) => (&def.params, &def.body, fenv.clone()),
        };
        if params.len() != args.len() {
            return unsupported("an operator applied to the wrong number of arguments");
        }
        let slots = self.arg_slots(params, args, env)?;
        Ok((body, push(&outer, slots)))
    }

    /// How each argument of `args` binds a parameter of arity `params`: an operator for an
    /// operator parameter, otherwise the argument itself, specialized where the body uses it
    fn arg_slots(&mut self, params: &[u32], args: &'a [Expr], env: &Env<'a>) -> R<Vec<Bound<'a>>> {
        params
            .iter()
            .zip(args)
            .map(|(&arity, a)| {
                if arity > 0 {
                    return self.callable(a, env).map(Bound::Op);
                }
                if self.has_effects(a, env) {
                    return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: "an argument with effects, which TLC evaluates where it is first used"
                            .into(),
                    }));
                }
                Ok(Bound::Lazy(a, env.clone()))
            })
            .collect()
    }

    /// The operator an argument of an operator parameter stands for
    fn callable(&mut self, a: &'a Expr, env: &Env<'a>) -> R<Callable<'a>> {
        match &a.kind {
            ExprKind::OpRef(id) => Ok(Callable::Global(*id)),
            ExprKind::Lambda(l) => Ok(Callable::Lambda(l, env.clone())),
            ExprKind::Local(slot) | ExprKind::CallLocal(slot, _) => match lookup(env, *slot) {
                Some((Bound::Op(c), _)) => Ok(c),
                Some((Bound::Let(def), at)) => Ok(Callable::Let(def, at)),
                _ => unsupported("an operator argument that is no operator"),
            },
            _ => unsupported("an operator argument that is no operator"),
        }
    }

    /// The value of `c` applied to `args`
    fn call(&mut self, c: Callable<'a>, args: &'a [Expr], env: &Env<'a>, st: &St) -> R<CoreVal> {
        if let Callable::Global(id) = c
            && args.is_empty()
        {
            match self.input.startup.memos.get(id.index()) {
                Some(Some(Ok(v))) => return Ok(CoreVal::Static(v.clone())),
                Some(Some(Err(err))) => {
                    return Err(admission(self.input.program.ops[id].name.clone(), err));
                }
                _ => {}
            }
        }
        let (body, fenv) = self.call_frame(&c, args, env)?;
        self.unfold(|s| s.value(body, &fenv, st))
    }

    /// Whether specializing `e` in `env` may perform an effect, which TLC's call-by-need runs
    /// once where a call-by-name specialization could run it again
    pub(super) fn has_effects(&self, e: &Expr, env: &Env<'a>) -> bool {
        let mut hit = false;
        self.scan_effects(e, env, Frames::Known, &mut hit, 0);
        hit
    }

    /// Sets `hit` where `e` may perform an effect. A name is resolved in `env` only where no
    /// binder inside the scanned expression opens a frame around it ([`Frames`]); a name that
    /// cannot be resolved, or stands for an operator whose effects are unknown, counts as one
    fn scan_effects(&self, e: &Expr, env: &Env<'a>, frames: Frames, hit: &mut bool, depth: u32) {
        if *hit || depth > MAX_UNFOLD {
            *hit = true;
            return;
        }
        match &e.kind {
            ExprKind::Builtin(b, _) if b.impure() || b.effect_source().is_some() => *hit = true,
            ExprKind::Call(op, _) => *hit |= self.op_effects(*op, depth),
            ExprKind::CallLocal(..) if frames == Frames::Opened => *hit = true,
            ExprKind::CallLocal(slot, _) => match lookup(env, *slot) {
                Some((Bound::Let(def), at)) => {
                    // a definition taking arguments reads frames its call opens
                    let inner = if def.params.is_empty() {
                        Frames::Known
                    } else {
                        Frames::Opened
                    };
                    self.scan_effects(&def.body, &at, inner, hit, depth + 1);
                }
                // a global operator passed through a parameter does what its body does
                Some((Bound::Op(Callable::Global(op)), _)) => *hit |= self.op_effects(op, depth),
                Some((Bound::Op(Callable::Let(def, at)), _)) => {
                    self.scan_effects(&def.body, &at, Frames::Opened, hit, depth + 1);
                }
                Some((Bound::Op(Callable::Lambda(l, lenv)), _)) => {
                    self.scan_effects(&l.body, &lenv, Frames::Opened, hit, depth + 1);
                }
                Some((Bound::Val(_) | Bound::Lazy(..), _)) | None => *hit = true,
            },
            _ => {}
        }
        if !*hit {
            let inner = if opens_frame(&e.kind) {
                Frames::Opened
            } else {
                frames
            };
            e.each_child(&mut |c| self.scan_effects(c, env, inner, hit, depth + 1));
        }
    }

    /// Whether global operator `op` may perform an effect: analysis's summary where it has
    /// one, else a scan of its body, whose parameters' frame the scan does not hold
    fn op_effects(&self, op: warpspec_sema::hir::OpId, depth: u32) -> bool {
        self.analysis
            .op_effects
            .get(op.index())
            .map(|s| s.any())
            .unwrap_or_else(|| self.scan_op(op, depth))
    }

    fn scan_op(&self, op: warpspec_sema::hir::OpId, depth: u32) -> bool {
        let mut hit = false;
        let body = &self.input.program.ops[op].body;
        self.scan_effects(body, &None, Frames::Opened, &mut hit, depth + 1);
        hit
    }

    // Booleans

    /// `v` as a Boolean, TLC's error for a value of another kind
    pub(super) fn boolean(
        &mut self,
        v: CoreVal,
        what: &str,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => match c.node() {
                Node::Bool(_) => Ok(v),
                _ => self.fail(
                    FaultCause::EvalError,
                    format!("A non-boolean expression ({c}) was used as {what}"),
                    id,
                ),
            },
            CoreVal::Dynamic(_, Sort::Bool) => Ok(v),
            CoreVal::Dynamic(..) => unsupported(format!("{what} whose sort is not Boolean")),
        }
    }

    pub(super) fn not(&mut self, v: CoreVal) -> CoreVal {
        match self.static_bool(&v) {
            Some(b) => self.bool(!b),
            None => self.b.bind(CoreExpr::Unary(CoreUnOp::Not, v), Sort::Bool),
        }
    }

    /// `a /\ b` (`and`) or `a \/ b` over Booleans already evaluated, folded where one is known
    pub(super) fn connect(&mut self, and: bool, a: CoreVal, b: CoreVal) -> CoreVal {
        match (self.static_bool(&a), self.static_bool(&b)) {
            (Some(x), _) if x != and => a,
            (Some(_), _) => b,
            (_, Some(y)) if y == and => a,
            (_, Some(_)) => b,
            _ => {
                let op = if and { CoreBinOp::And } else { CoreBinOp::Or };
                self.b.bind(CoreExpr::Binary(op, a, b), Sort::Bool)
            }
        }
    }

    /// Evaluates `f` only where `on` holds: its statements become a [`CoreStmt::If`] arm, whose
    /// bindings a later choice on `on` reads and nothing else does, as its scope closes for CSE
    pub(super) fn arm<T>(&mut self, on: CoreVal, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.arms += 1;
        self.b.open();
        let r = f(self);
        let stmts = self.b.close();
        self.arms -= 1;
        if !stmts.is_empty() {
            self.b.push(CoreStmt::If {
                cond: on,
                then_branch: stmts,
                else_branch: Vec::new(),
            });
        }
        r
    }

    /// `a /\ rest` (`and`) or `a \/ rest`, evaluating `rest` only where `a` does not decide
    /// it, as TLC short-circuits: its checks fire only on that path
    pub(super) fn short(
        &mut self,
        and: bool,
        a: CoreVal,
        rest: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        match self.static_bool(&a) {
            Some(x) if x != and => return Ok(a),
            Some(_) => return rest(self),
            None => {}
        }
        let on = if and { a.clone() } else { self.not(a.clone()) };
        let r = self.arm(on, rest);
        match r {
            Ok(b) => Ok(self.connect(and, a, b)),
            // the rest is unreachable past a failed check, so only `a` deciding is left
            Err(Halt::Fault) => Ok(self.bool(!and)),
            Err(h) => Err(h),
        }
    }

    fn junction(&mut self, and: bool, xs: &'a [Expr], env: &Env<'a>, st: &St) -> R<CoreVal> {
        let what = if and { "a conjunct" } else { "a disjunct" };
        let mut acc = self.bool(and);
        for x in xs {
            acc = self.short(and, acc, |s| {
                let v = s.value(x, env, st)?;
                s.boolean(v, what, Some(x.id()))
            })?;
            if self.static_bool(&acc) == Some(!and) {
                break;
            }
        }
        Ok(acc)
    }

    /// `IF c THEN a ELSE b` over values, each arm evaluated under its path condition
    pub(super) fn cond(
        &mut self,
        c: CoreVal,
        a: impl FnOnce(&mut Self) -> R<CoreVal>,
        b: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        match self.static_bool(&c) {
            Some(true) => return a(self),
            Some(false) => return b(self),
            None => {}
        }
        let x = self.arm(c.clone(), a);
        let nc = self.not(c.clone());
        let y = self.arm(nc, b);
        match (x, y) {
            (Ok(x), Ok(y)) => self.select(c, x, y),
            (Ok(x), Err(Halt::Fault)) => Ok(x),
            (Err(Halt::Fault), Ok(y)) => Ok(y),
            (Err(Halt::Decline(d)), _) | (_, Err(Halt::Decline(d))) => Err(Halt::Decline(d)),
            (Err(Halt::Fault), Err(Halt::Fault)) => Err(Halt::Fault),
        }
    }

    /// A total choice between two values joined to one sort
    pub(super) fn select(&mut self, c: CoreVal, x: CoreVal, y: CoreVal) -> R<CoreVal> {
        if x == y {
            return Ok(x);
        }
        let sort = sorts::join(&sorts::of(&x), &sorts::of(&y));
        if sort == Sort::Dynamic {
            return unsupported("a conditional whose arms have values of different shapes");
        }
        Ok(self.b.bind(
            CoreExpr::Select {
                cond: c,
                then_val: x,
                else_val: y,
            },
            sort,
        ))
    }

    fn case(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let Some(((p, x), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.value(o, env, st),
                None => self.fail(
                    FaultCause::EvalError,
                    "Attempted to evaluate a CASE with no conditions true".into(),
                    Some(e.id()),
                ),
            };
        };
        let c = self.value(p, env, st)?;
        let c = self.boolean(c, "a CASE guard", Some(p.id()))?;
        self.cond(
            c,
            |s| s.value(x, env, st),
            |s| s.case(rest, other, env, st, e),
        )
    }

    // equality and membership

    /// TLC's `a = b`
    pub(super) fn eq(
        &mut self,
        a: CoreVal,
        b: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            return match self.tree.eq(x, y) {
                Ok(r) => Ok(self.bool(r)),
                Err(warpspec_value::canon::CheckError::Tlc(f)) => {
                    self.fail(FaultCause::EvalError, f.to_string(), id)
                }
                Err(warpspec_value::canon::CheckError::Decline(d)) => {
                    Err(Halt::Decline(decline(d, id)))
                }
            };
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        if !comparable(&sa, &sb, self.typed_models) {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: format!(
                    "an equality of a {sa:?} with a {sb:?}, which TLC may answer by receiver"
                ),
            }));
        }
        Ok(self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::Eq, a, b), Sort::Bool))
    }

    fn member(&mut self, x: &'a Expr, s: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let xv = self.value(x, env, st)?;
        self.member_of(xv, s, env, st)
    }

    /// Whether `x` is in the set `s` denotes, tested by the set's definition where the set
    /// is infinite or too large to list, as TLC's lazy sets test it
    pub(super) fn member_of(
        &mut self,
        x: CoreVal,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let id = Some(s.id());
        let xs = sorts::of(&x);
        match &s.kind {
            ExprKind::Builtin(BuiltinId::Nat | BuiltinId::IntSet, args) if args.is_empty() => {
                let nat = matches!(s.kind, ExprKind::Builtin(BuiltinId::Nat, _));
                match (&x, &xs) {
                    (CoreVal::Static(c), _) => match c.node() {
                        Node::Int(i) => Ok(self.bool(!nat || i >= 0)),
                        _ => self.fail(
                            FaultCause::EvalError,
                            format!(
                                "Attempted to check if the value {c} is in {}",
                                if nat { "Nat" } else { "Int" }
                            ),
                            id,
                        ),
                    },
                    (_, Sort::Int) if nat => {
                        let zero = CoreVal::Static(self.tree.int(0));
                        Ok(self
                            .b
                            .bind(CoreExpr::Binary(CoreBinOp::Ge, x, zero), Sort::Bool))
                    }
                    (_, Sort::Int) => Ok(self.bool(true)),
                    _ => unsupported("membership of a non-integer in Nat or Int"),
                }
            }
            ExprKind::Builtin(BuiltinId::Boolean, args) if args.is_empty() && xs == Sort::Bool => {
                Ok(self.bool(true))
            }
            ExprKind::Builtin(BuiltinId::Subset, args)
                if args.len() == 1 && !matches!(x, CoreVal::Static(_)) =>
            {
                let base = self.value(&args[0], env, st)?;
                self.subseteq(x, base, id)
            }
            ExprKind::Builtin(BuiltinId::Range, args) if args.len() == 2 && xs == Sort::Int => {
                let lo = self.value(&args[0], env, st)?;
                let hi = self.value(&args[1], env, st)?;
                let ge = self.compare(CoreBinOp::Ge, x.clone(), lo, id)?;
                let le = self.compare(CoreBinOp::Le, x, hi, id)?;
                Ok(self.connect(true, ge, le))
            }
            ExprKind::FuncSet(d, r) if !matches!(x, CoreVal::Static(_)) => {
                let dom = self.value(d, env, st)?;
                let CoreVal::Static(dom) = dom else {
                    return unsupported("membership in a function set of a run-time domain");
                };
                let Some(keys) = members(&dom) else {
                    return self.fail(
                        FaultCause::EvalError,
                        format!("the domain {dom} of a function set is no set"),
                        id,
                    );
                };
                let have = self.domain(x.clone(), id)?;
                let dom_ok = self.eq(have, CoreVal::Static(dom), id)?;
                self.short(true, dom_ok, |s| {
                    let mut acc = s.bool(true);
                    for k in keys {
                        acc = s.short(true, acc, |s| {
                            let v = s.apply(x.clone(), CoreVal::Static(k), id)?;
                            s.member_of(v, r, env, st)
                        })?;
                    }
                    Ok(acc)
                })
            }
            ExprKind::RecordSet(fs) if !matches!(x, CoreVal::Static(_)) => {
                let mut names = Vec::with_capacity(fs.len());
                for (n, _) in fs {
                    names.push(self.string(*n)?);
                }
                let dom = self.op(
                    ops::set(self.tree, names.clone()),
                    FaultCause::EvalError,
                    id,
                )?;
                let have = self.domain(x.clone(), id)?;
                let dom_ok = self.eq(have, CoreVal::Static(dom), id)?;
                self.short(true, dom_ok, |s| {
                    let mut acc = s.bool(true);
                    for ((_, set), n) in fs.iter().zip(names) {
                        acc = s.short(true, acc, |s| {
                            let v = s.apply(x.clone(), CoreVal::Static(n), id)?;
                            s.member_of(v, set, env, st)
                        })?;
                    }
                    Ok(acc)
                })
            }
            ExprKind::SetFilter(b, p) if !b.tuple && !matches!(x, CoreVal::Static(_)) => {
                let inside = self.member_of(x.clone(), &b.set, env, st)?;
                self.short(true, inside, |s| {
                    let benv = push(env, vec![Bound::Val(x)]);
                    let v = s.value(p, &benv, st)?;
                    s.boolean(v, "a set filter's predicate", Some(p.id()))
                })
            }
            _ => {
                let set = self.value(s, env, st)?;
                self.contains(x, set, id)
            }
        }
    }

    /// `x \in set` for an evaluated set
    pub(super) fn contains(
        &mut self,
        x: CoreVal,
        set: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        match (&x, &set) {
            (CoreVal::Static(a), CoreVal::Static(b)) => {
                let r = ops::mem::<_, warpspec_value::canon::OpError>(self.tree, a, b);
                let r = self.op(r, FaultCause::EvalError, id)?;
                Ok(self.bool(r))
            }
            (_, CoreVal::Static(b)) if members(b).is_some_and(|m| m.is_empty()) => {
                Ok(self.bool(false))
            }
            _ => {
                let es = sorts::elem(&sorts::of(&set));
                if !comparable(&sorts::of(&x), &es, self.typed_models) {
                    return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                        op: None,
                        expr: id,
                        why: "membership of a value of another sort than the set's members".into(),
                    }));
                }
                Ok(self
                    .b
                    .bind(CoreExpr::Binary(CoreBinOp::In, x, set), Sort::Bool))
            }
        }
    }

    pub(super) fn subseteq(
        &mut self,
        a: CoreVal,
        b: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let r = ops::is_subseteq::<_, warpspec_value::canon::OpError>(self.tree, x, y);
            let r = self.op(r, FaultCause::EvalError, id)?;
            return Ok(self.bool(r));
        }
        Ok(self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::SubsetEq, a, b), Sort::Bool))
    }

    /// An integer comparison
    pub(super) fn compare(
        &mut self,
        op: CoreBinOp,
        a: CoreVal,
        b: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        let a = self.integer(a, id)?;
        let b = self.integer(b, id)?;
        if let (Some(x), Some(y)) = (static_int(&a), static_int(&b)) {
            let r = match op {
                CoreBinOp::Lt => x < y,
                CoreBinOp::Le => x <= y,
                CoreBinOp::Gt => x > y,
                CoreBinOp::Ge => x >= y,
                _ => unreachable!("an integer comparison"),
            };
            return Ok(self.bool(r));
        }
        Ok(self.b.bind(CoreExpr::Binary(op, a, b), Sort::Bool))
    }

    /// `v` as an integer, TLC's error for a value of another kind
    pub(super) fn integer(
        &mut self,
        v: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => match c.node() {
                Node::Int(_) => Ok(v),
                _ => self.fail(FaultCause::EvalError, format!("{c} is not an integer"), id),
            },
            CoreVal::Dynamic(_, Sort::Int) => Ok(v),
            CoreVal::Dynamic(..) => unsupported("an arithmetic operand whose sort is not Int"),
        }
    }

    // functions

    /// `DOMAIN f`
    pub(super) fn domain(
        &mut self,
        f: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        match &f {
            CoreVal::Static(c) => {
                let r = ops::domain::<_, warpspec_value::canon::OpError>(self.tree, c);
                self.op(r, FaultCause::EvalError, id).map(CoreVal::Static)
            }
            // a tuple's or record's sort fixes its domain
            CoreVal::Dynamic(_, Sort::Tuple(xs)) => {
                let n = i32::try_from(xs.len()).map_err(|_| {
                    Halt::Decline(DeclineReason::LayoutLimit {
                        var: None,
                        why: "a tuple past 32-bit indices".into(),
                    })
                })?;
                let keys = (1..=n).map(|i| self.tree.int(i)).collect();
                self.op(self.tree.set(keys), FaultCause::EvalError, id)
                    .map(CoreVal::Static)
            }
            CoreVal::Dynamic(_, Sort::Record(fs))
                if fs.keys().all(|n| self.tree.names().get(n).is_some()) =>
            {
                let mut keys = Vec::with_capacity(fs.len());
                for n in fs.keys() {
                    let name = self.tree.names().get(n).expect("checked");
                    keys.push(
                        self.tree
                            .str(name)
                            .map_err(|d| Halt::Decline(decline(d, id)))?,
                    );
                }
                self.op(self.tree.set(keys), FaultCause::EvalError, id)
                    .map(CoreVal::Static)
            }
            CoreVal::Dynamic(_, s) => {
                let dom = match s {
                    Sort::Seq(_) | Sort::Tuple(_) => Sort::Int,
                    Sort::Record(_) => Sort::Str,
                    Sort::Function { dom, .. } => (**dom).clone(),
                    _ => return unsupported("DOMAIN of a value whose sort is no function"),
                };
                Ok(self.b.bind(
                    CoreExpr::Unary(CoreUnOp::Domain, f),
                    Sort::Set(Box::new(dom)),
                ))
            }
        }
    }

    /// `f[k]`, TLC's error outside `DOMAIN f`
    pub(super) fn apply(
        &mut self,
        f: CoreVal,
        k: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(x)) = (&f, &k) {
            let r = ops::apply::<_, warpspec_value::canon::OpError>(self.tree, g, x);
            return self.op(r, FaultCause::EvalError, id).map(CoreVal::Static);
        }
        let fs = sorts::of(&f);
        if !matches!(
            fs,
            Sort::Seq(_) | Sort::Tuple(_) | Sort::Record(_) | Sort::Function { .. }
        ) {
            return unsupported("an application of a value whose sort is no function");
        }
        let dom = self.domain(f.clone(), id)?;
        let inside = self.contains(k.clone(), dom, id)?;
        self.check(
            inside,
            FaultCause::EvalError,
            "Attempted to apply a function to an argument not in its domain".into(),
            id,
        )?;
        let sort = match (&fs, &k) {
            (Sort::Record(fields), CoreVal::Static(n)) => match n.node() {
                Node::Str(s) => fields
                    .get(Reader.str_text(s))
                    .cloned()
                    .unwrap_or(Sort::Dynamic),
                _ => Sort::Dynamic,
            },
            (Sort::Tuple(xs), CoreVal::Static(n)) => match n.node() {
                Node::Int(i) if i >= 1 => xs.get(i as usize - 1).cloned().unwrap_or(Sort::Dynamic),
                _ => Sort::Dynamic,
            },
            _ => sorts::apply(&fs),
        };
        Ok(self.b.bind(CoreExpr::Binary(CoreBinOp::Apply, f, k), sort))
    }

    fn except(
        &mut self,
        f: CoreVal,
        path: &'a [PathEl],
        x: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let Some((first, rest)) = path.split_first() else {
            return unsupported("an EXCEPT with an empty path");
        };
        let k = match first {
            PathEl::Field(n) => CoreVal::Static(self.string(*n)?),
            PathEl::Idx(ix) => {
                let vs = ix
                    .iter()
                    .map(|a| self.value(a, env, st))
                    .collect::<R<Vec<_>>>()?;
                match <[CoreVal; 1]>::try_from(vs) {
                    Ok([v]) => v,
                    Err(vs) => self.make_seq(vs, id)?,
                }
            }
        };
        let at_used = !rest.is_empty() || uses_at(x);
        // `@` is `f[k]`, which TLC reads only where the key is in the domain
        let old = if at_used {
            let dom = self.domain(f.clone(), id)?;
            let inside = self.contains(k.clone(), dom, id)?;
            if self.static_bool(&inside) != Some(true) {
                return unsupported("an EXCEPT reading @ at a key that may be outside the domain");
            }
            Some(self.apply(f.clone(), k.clone(), id)?)
        } else {
            None
        };
        let new = if rest.is_empty() {
            let at = old.clone().unwrap_or_else(|| f.clone());
            let xenv = push(env, vec![Bound::Val(at)]);
            self.value(x, &xenv, st)?
        } else {
            let inner = old.clone().expect("a nested path reads @");
            self.except(inner, rest, x, env, st, e)?
        };
        self.except_one(f, k, new, id)
    }

    /// `[f EXCEPT ![k] = v]` with every part evaluated
    pub(super) fn except_one(
        &mut self,
        f: CoreVal,
        k: CoreVal,
        v: CoreVal,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        match (&f, &k) {
            (CoreVal::Static(g), CoreVal::Static(key)) => {
                // TLC's answer for a key of another kind depends on the form TLC holds the
                // function in, which the canonical operator declines whatever the new value
                let probe = match &v {
                    CoreVal::Static(nv) => nv.clone(),
                    CoreVal::Dynamic(..) => g.clone(),
                };
                let r = ops::except::<_, warpspec_value::canon::OpError>(self.tree, g, key, &probe);
                let built = self.op(r, FaultCause::EvalError, id)?;
                if matches!(v, CoreVal::Static(_)) {
                    return Ok(CoreVal::Static(built));
                }
                let inside = ops::domain::<_, warpspec_value::canon::OpError>(self.tree, g)
                    .ok()
                    .and_then(|d| {
                        ops::mem::<_, warpspec_value::canon::OpError>(self.tree, key, &d).ok()
                    });
                if inside != Some(true) {
                    return Ok(f);
                }
            }
            _ => {
                let fs = sorts::of(&f);
                let ks = sorts::of(&k);
                let open = match &fs {
                    Sort::Function { .. } => false,
                    Sort::Seq(_) | Sort::Tuple(_) => ks != Sort::Int,
                    Sort::Record(_) => ks != Sort::Str,
                    _ => true,
                };
                if open {
                    return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                        op: None,
                        expr: id,
                        why: "an EXCEPT whose key's kind TLC answers by the function's form".into(),
                    }));
                }
            }
        }
        let fsort = sorts::of(&f);
        Ok(self.b.bind(
            CoreExpr::Except {
                base: f,
                key: k,
                value: v,
            },
            fsort,
        ))
    }

    // construction

    pub(super) fn make_set(
        &mut self,
        vs: Vec<CoreVal>,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        if let Some(cs) = all_static(&vs) {
            return self
                .op(self.tree.set(cs), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let sort = sorts::join_all(vs.iter().map(sorts::of));
        if sort == Sort::Dynamic {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "a set of members of different sorts, which TLC normalizes by receiver".into(),
            }));
        }
        Ok(self
            .b
            .bind(CoreExpr::MakeSet(vs), Sort::Set(Box::new(sort))))
    }

    pub(super) fn make_seq(
        &mut self,
        vs: Vec<CoreVal>,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        if let Some(cs) = all_static(&vs) {
            return self
                .op(self.tree.seq(cs), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let ss: Vec<Sort> = vs.iter().map(sorts::of).collect();
        Ok(self.b.bind(CoreExpr::MakeSeq(vs), Sort::Tuple(ss)))
    }

    fn make_record(
        &mut self,
        fs: Vec<(Name, CoreVal)>,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<CoreVal> {
        let mut named = Vec::with_capacity(fs.len());
        for (n, v) in fs {
            let s = self.string(n)?;
            let Node::Str(name) = s.node() else {
                unreachable!("a string")
            };
            named.push((name.clone(), v));
        }
        if named.iter().all(|(_, v)| matches!(v, CoreVal::Static(_))) {
            let cs = named
                .into_iter()
                .map(|(n, v)| match v {
                    CoreVal::Static(c) => (n, c),
                    CoreVal::Dynamic(..) => unreachable!("all static"),
                })
                .collect();
            return self
                .op(self.tree.record(cs), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let mut sorted: Vec<(String, CoreVal)> = named
            .into_iter()
            .map(|(n, v)| (n.as_str().to_owned(), v))
            .collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        if sorted.windows(2).any(|w| w[0].0 == w[1].0) {
            return unsupported("a record that names a field twice");
        }
        let sort = Sort::Record(
            sorted
                .iter()
                .map(|(n, v)| (n.clone(), sorts::of(v)))
                .collect(),
        );
        Ok(self.b.bind(CoreExpr::MakeRecord(sorted), sort))
    }

    // binders

    /// The static sets of `binds`, evaluated in `env` as TLC evaluates them, once for a
    /// bound that shares the set before it
    fn bind_sets(&mut self, binds: &'a [Bind], env: &Env<'a>, st: &St) -> R<Vec<CoreVal>> {
        let mut sets: Vec<CoreVal> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match sets.last() {
                Some(prev) if b.shares_set => prev.clone(),
                _ => self.value(&b.set, env, st)?,
            };
            sets.push(s);
        }
        Ok(sets)
    }

    /// Every binding of `binds` to members of the static `sets`, in TLC's `ContextEnumerator`
    /// order (the first bound varies fastest), each as the frames it pushes
    pub(super) fn bindings(
        &mut self,
        binds: &'a [Bind],
        sets: &[CanonValue],
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<Vec<Vec<Vec<Bound<'a>>>>> {
        let mut dims = Vec::with_capacity(sets.len());
        for s in sets {
            let Some(m) = members(s) else {
                return self.fail(
                    FaultCause::EvalError,
                    format!("{s} is not a set a bound can range over"),
                    id,
                );
            };
            dims.push(m);
        }
        let total = dims
            .iter()
            .try_fold(1usize, |acc, d| acc.checked_mul(d.len()));
        match total {
            Some(n) if n <= MAX_UNROLL => {}
            _ => return unsupported("a bound over more members than the specializer unrolls"),
        }
        if dims.iter().any(Vec::is_empty) {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        let mut at = vec![0usize; dims.len()];
        loop {
            let mut frames = Vec::with_capacity(binds.len());
            for ((b, d), &i) in binds.iter().zip(&dims).zip(&at) {
                frames.push(self.bind_slots(b, &d[i], id)?);
            }
            out.push(frames);
            let mut k = 0;
            loop {
                let Some(i) = at.get_mut(k) else {
                    return Ok(out);
                };
                *i += 1;
                if *i < dims[k].len() {
                    break;
                }
                *i = 0;
                k += 1;
            }
        }
    }

    fn bind_slots(
        &mut self,
        b: &Bind,
        x: &CanonValue,
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> R<Vec<Bound<'a>>> {
        if !b.tuple {
            return Ok(vec![Bound::Val(CoreVal::Static(x.clone()))]);
        }
        match x.node() {
            Node::Seq(xs) if xs.len() == b.n as usize => Ok(xs
                .iter()
                .map(|c| Bound::Val(CoreVal::Static(c.clone())))
                .collect()),
            _ => self.fail(
                FaultCause::EvalError,
                format!("Attempted to bind a tuple of {} names to {x}", b.n),
                id,
            ),
        }
    }

    /// The static values of `sets`, or none when one is known only at run time
    fn static_sets(sets: &[CoreVal]) -> Option<Vec<CanonValue>> {
        all_static(sets)
    }

    fn quant(
        &mut self,
        forall: bool,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let sets = self.bind_sets(binds, env, st)?;
        let Some(statics) = Self::static_sets(&sets) else {
            return self.quant_loop(forall, binds, sets, body, env, st);
        };
        let mut acc = self.bool(forall);
        for frames in self.bindings(binds, &statics, id)? {
            let benv = frames.into_iter().fold(env.clone(), |en, f| push(&en, f));
            acc = self.short(forall, acc, |s| {
                let v = s.value(body, &benv, st)?;
                s.boolean(v, "a quantifier's body", Some(body.id()))
            })?;
            if self.static_bool(&acc) == Some(!forall) {
                break;
            }
        }
        Ok(acc)
    }

    /// A quantifier over sets known only at run time: one loop per bound ([`nest_loops`]), folding into a Boolean accumulator that guards each body
    fn quant_loop(
        &mut self,
        forall: bool,
        binds: &'a [Bind],
        sets: Vec<CoreVal>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        if binds.iter().any(|b| b.tuple) {
            return unsupported("a tuple bound over a set known only at run time");
        }
        let init = self.bool(forall);
        let acc = self.b.declare_mut(Sort::Bool, init);
        let accv = CoreVal::Dynamic(acc, Sort::Bool);
        let elems: Vec<_> = sets
            .iter()
            .map(|s| (self.b.fresh_temp(), sorts::elem(&sorts::of(s))))
            .collect();
        // the innermost loop's body
        let benv = elems.iter().fold(env.clone(), |en, (t, s)| {
            push(&en, vec![Bound::Val(CoreVal::Dynamic(*t, s.clone()))])
        });
        self.b.open();
        // the body runs only while the quantifier is undecided, as TLC stops at the first
        // member that decides it
        let undecided = if forall {
            accv.clone()
        } else {
            self.b
                .bind(CoreExpr::Unary(CoreUnOp::Not, accv.clone()), Sort::Bool)
        };
        let r = self.arm(undecided, |s| {
            s.value(body, &benv, st)
                .and_then(|v| s.boolean(v, "a quantifier's body", Some(body.id())))
        });
        match r {
            Ok(v) => {
                let op = if forall {
                    CoreBinOp::And
                } else {
                    CoreBinOp::Or
                };
                self.b
                    .assign(acc, Sort::Bool, CoreExpr::Binary(op, accv.clone(), v));
            }
            Err(Halt::Fault) => {}
            Err(h) => {
                self.b.close();
                return Err(h);
            }
        }
        let stmts = self.b.close();
        for s in nest_loops(elems, sets, stmts) {
            self.b.push(s);
        }
        Ok(accv)
    }

    fn choose(
        &mut self,
        b: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let set = self.value(&b.set, env, st)?;
        let CoreVal::Static(set) = set else {
            return unsupported("CHOOSE over a set known only at run time");
        };
        let binds = std::slice::from_ref(b);
        let options = self.bindings(binds, std::slice::from_ref(&set), id)?;
        let elems = members(&set).unwrap_or_default();
        // each member's predicate, evaluated only while no earlier member was chosen
        let mut found = self.bool(false);
        let mut picks: Vec<(CoreVal, CanonValue)> = Vec::new();
        for (frames, x) in options.into_iter().zip(elems) {
            let benv = frames.into_iter().fold(env.clone(), |en, f| push(&en, f));
            let before = found.clone();
            let mut p = None;
            found = self.short(false, before, |s| {
                let v = s.value(body, &benv, st)?;
                let v = s.boolean(v, "a CHOOSE predicate", Some(body.id()))?;
                p = Some(v.clone());
                Ok(v)
            })?;
            if let Some(p) = p {
                picks.push((p, x));
            }
            if self.static_bool(&found) == Some(true) {
                break;
            }
        }
        self.check(
            found,
            FaultCause::EvalError,
            "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, but no element of S satisfied P".into(),
            id,
        )?;
        let mut result: Option<CoreVal> = None;
        for (p, x) in picks.into_iter().rev() {
            let xv = CoreVal::Static(x);
            result = Some(match result {
                None => xv,
                Some(r) => {
                    if self.static_bool(&p) == Some(true) {
                        xv
                    } else {
                        self.select(p, xv, r)?
                    }
                }
            });
        }
        match result {
            Some(r) => Ok(r),
            None => Err(Halt::Fault),
        }
    }

    fn filter(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let set = self.value(&b.set, env, st)?;
        let CoreVal::Static(set) = set else {
            return unsupported("a set filter over a set known only at run time");
        };
        let options = self.bindings(std::slice::from_ref(b), std::slice::from_ref(&set), id)?;
        let elems = members(&set).unwrap_or_default();
        let mut kept: Vec<CanonValue> = Vec::new();
        let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
        for (frames, x) in options.into_iter().zip(elems) {
            let benv = frames.into_iter().fold(env.clone(), |en, f| push(&en, f));
            let v = self.value(p, &benv, st)?;
            let v = self.boolean(v, "a set filter's predicate", Some(p.id()))?;
            match self.static_bool(&v) {
                Some(true) => kept.push(x),
                Some(false) => {}
                None => maybe.push((v, x)),
            }
        }
        let base = self.op(self.tree.set(kept), FaultCause::EvalError, id)?;
        let mut acc = CoreVal::Static(base);
        let empty = self.op(self.tree.set(Vec::new()), FaultCause::EvalError, id)?;
        for (c, x) in maybe {
            let one = self.op(self.tree.set(vec![x]), FaultCause::EvalError, id)?;
            let part = self.select(c, CoreVal::Static(one), CoreVal::Static(empty.clone()))?;
            let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
            acc = self
                .b
                .bind(CoreExpr::Binary(CoreBinOp::SetUnion, acc, part), sort);
        }
        Ok(acc)
    }

    fn map(
        &mut self,
        body: &'a Expr,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let sets = self.bind_sets(binds, env, st)?;
        let Some(statics) = Self::static_sets(&sets) else {
            return unsupported("a set map over a set known only at run time");
        };
        let mut vs = Vec::new();
        for frames in self.bindings(binds, &statics, id)? {
            let benv = frames.into_iter().fold(env.clone(), |en, f| push(&en, f));
            vs.push(self.value(body, &benv, st)?);
        }
        self.make_set(vs, id)
    }

    fn func_cons(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let sets = self.bind_sets(binds, env, st)?;
        let Some(statics) = Self::static_sets(&sets) else {
            return unsupported("a function constructor over a domain known only at run time");
        };
        if binds.len() > 1 && binds.iter().any(|b| b.tuple) {
            return unsupported("a function constructor mixing a tuple bound with others");
        }
        let mut keyed = Vec::new();
        for frames in self.bindings(binds, &statics, id)? {
            let key: Vec<CanonValue> = frames
                .iter()
                .flat_map(|f| {
                    f.iter().map(|b| match b {
                        Bound::Val(CoreVal::Static(c)) => c.clone(),
                        _ => unreachable!("static bindings"),
                    })
                })
                .collect();
            let key = if binds.len() == 1 && !binds[0].tuple {
                key.into_iter().next().expect("one key")
            } else {
                // several bounds key the function by the tuple of their members
                self.op(self.tree.seq(key), FaultCause::EvalError, id)?
            };
            let benv = frames.into_iter().fold(env.clone(), |en, f| push(&en, f));
            let v = self.value(body, &benv, st)?;
            keyed.push((key, v));
        }
        if keyed.iter().all(|(_, v)| matches!(v, CoreVal::Static(_))) {
            let graph = keyed
                .into_iter()
                .map(|(k, v)| match v {
                    CoreVal::Static(c) => (k, c),
                    CoreVal::Dynamic(..) => unreachable!("all static"),
                })
                .collect();
            return self
                .op(self.tree.function(graph), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        keyed.sort_by(|a, b| {
            self.tree
                .cmp(&a.0, &b.0)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let ints: Option<Vec<i32>> = keyed
            .iter()
            .map(|(k, _)| match k.node() {
                Node::Int(i) => Some(i),
                _ => None,
            })
            .collect();
        if let Some(ints) = ints
            && ints.iter().enumerate().all(|(i, &k)| k == i as i32 + 1)
        {
            return self.make_seq(keyed.into_iter().map(|(_, v)| v).collect(), id);
        }
        let fields: Option<Vec<(String, CoreVal)>> = keyed
            .iter()
            .map(|(k, v)| match k.node() {
                Node::Str(s) => Some((Reader.str_text(s).to_owned(), v.clone())),
                _ => None,
            })
            .collect();
        if let Some(mut fields) = fields {
            fields.sort_by(|a, b| a.0.cmp(&b.0));
            let sort = Sort::Record(
                fields
                    .iter()
                    .map(|(n, v)| (n.clone(), sorts::of(v)))
                    .collect(),
            );
            return Ok(self.b.bind(CoreExpr::MakeRecord(fields), sort));
        }
        unsupported(
            "a function constructor with run-time values over keys that are neither 1..n nor strings",
        )
    }

    /// A set of functions, records or tuples known at compile time, listed
    fn static_set(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CanonValue> {
        let id = Some(e.id());
        let need = |s: &mut Self, x: &'a Expr| -> R<Vec<CanonValue>> {
            match s.value(x, env, st)? {
                CoreVal::Static(c) => match members(&c) {
                    Some(m) => Ok(m),
                    None => s.fail(FaultCause::EvalError, format!("{c} is not a set"), id),
                },
                CoreVal::Dynamic(..) => {
                    unsupported("a set of functions over a set known only at run time")
                }
            }
        };
        // each choice: a list of (key, candidates)
        let (keys, choices): (Vec<CanonValue>, Vec<Vec<CanonValue>>) = match &e.kind {
            ExprKind::FuncSet(d, r) => {
                let dom = need(self, d)?;
                let rng = need(self, r)?;
                let n = dom.len();
                (dom, vec![rng; n])
            }
            ExprKind::RecordSet(fs) => {
                let mut ks = Vec::new();
                let mut cs = Vec::new();
                for (n, x) in fs {
                    ks.push(self.string(*n)?);
                    cs.push(need(self, x)?);
                }
                (ks, cs)
            }
            ExprKind::Product(xs) => {
                let mut ks = Vec::new();
                let mut cs = Vec::new();
                for (i, x) in xs.iter().enumerate() {
                    ks.push(self.tree.int(i as i32 + 1));
                    cs.push(need(self, x)?);
                }
                (ks, cs)
            }
            _ => unreachable!("a set of functions"),
        };
        let total = choices
            .iter()
            .try_fold(1usize, |acc, c| acc.checked_mul(c.len()));
        if !matches!(total, Some(n) if n <= MAX_UNROLL) {
            return unsupported("a set of functions too large to list");
        }
        let mut out = Vec::new();
        if choices.iter().all(|c| !c.is_empty()) {
            let mut at = vec![0usize; choices.len()];
            loop {
                let graph: Vec<(CanonValue, CanonValue)> = keys
                    .iter()
                    .zip(&choices)
                    .zip(&at)
                    .map(|((k, c), &i)| (k.clone(), c[i].clone()))
                    .collect();
                out.push(self.op(self.tree.function(graph), FaultCause::EvalError, id)?);
                let mut k = 0;
                loop {
                    if k == at.len() {
                        return self.op(self.tree.set(out), FaultCause::EvalError, id);
                    }
                    at[k] += 1;
                    if at[k] < choices[k].len() {
                        break;
                    }
                    at[k] = 0;
                    k += 1;
                }
            }
        }
        self.op(self.tree.set(out), FaultCause::EvalError, id)
    }
}

/// Whether TLC's comparison of values of sorts `a` and `b` is decided by their values alone
/// Whether TLC compares values of sorts `a` and `b` by value alone, with no error a receiver
/// could raise: only where both have one shape, and model values are compared only with model
/// values and only when none can be typed (`A_1`), as typed ones of two types fail to compare
pub(super) fn comparable(a: &Sort, b: &Sort, typed_models: bool) -> bool {
    let j = sorts::join(a, b);
    !matches!(j, Sort::Dynamic) && !(typed_models && contains_model(&j)) && !contains_dynamic(&j)
}

/// Whether a sort holds model values anywhere
fn contains_model(s: &Sort) -> bool {
    match s {
        Sort::Model | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str => false,
        Sort::Set(e) | Sort::Seq(e) => contains_model(e),
        Sort::Tuple(xs) => xs.iter().any(contains_model),
        Sort::Record(fs) => fs.values().any(contains_model),
        Sort::Function { dom, range } => contains_model(dom) || contains_model(range),
    }
}

/// Whether a sort holds values of varying shape anywhere, which compare by receiver
fn contains_dynamic(s: &Sort) -> bool {
    match s {
        Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Model => false,
        Sort::Set(e) | Sort::Seq(e) => contains_dynamic(e),
        Sort::Tuple(xs) => xs.iter().any(contains_dynamic),
        Sort::Record(fs) => fs.values().any(contains_dynamic),
        Sort::Function { dom, range } => contains_dynamic(dom) || contains_dynamic(range),
    }
}

/// The values of `vs` when every one is known at compile time
pub(super) fn all_static(vs: &[CoreVal]) -> Option<Vec<CanonValue>> {
    vs.iter()
        .map(|v| match v {
            CoreVal::Static(c) => Some(c.clone()),
            CoreVal::Dynamic(..) => None,
        })
        .collect()
}

/// The integer `v` is, when known
pub(super) fn static_int(v: &CoreVal) -> Option<i32> {
    match v {
        CoreVal::Static(c) => match c.node() {
            Node::Int(i) => Some(i),
            _ => None,
        },
        CoreVal::Dynamic(..) => None,
    }
}

/// Whether the new value of an EXCEPT reads `@`: the one slot of the frame its value is in,
/// which binders inside it push further out
fn uses_at(x: &Expr) -> bool {
    fn walk(e: &Expr, depth: u32) -> bool {
        match &e.kind {
            ExprKind::Local(s) | ExprKind::CallLocal(s, _) if s.depth == depth && s.idx == 0 => {
                return true;
            }
            ExprKind::Let(g, body) => {
                return g.defs.iter().any(|d| {
                    let inner = if d.params.is_empty() {
                        depth + 1
                    } else {
                        depth + 2
                    };
                    walk(&d.body, inner)
                }) || walk(body, depth + 1);
            }
            ExprKind::Quant(_, bs, body)
            | ExprKind::FuncCons(bs, body)
            | ExprKind::SetMap(body, bs) => {
                return bs.iter().any(|b| walk(&b.set, depth))
                    || walk(body, depth + bs.len() as u32);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                return walk(&b.set, depth) || walk(body, depth + 1);
            }
            ExprKind::Except(g, ups) => {
                return walk(g, depth)
                    || ups.iter().any(|(path, v)| {
                        path.iter().any(|el| match el {
                            PathEl::Idx(ix) => ix.iter().any(|i| walk(i, depth)),
                            PathEl::Field(_) => false,
                        }) || walk(v, depth + 1)
                    });
            }
            ExprKind::Lambda(l) => return walk(&l.body, depth + 1),
            _ => {}
        }
        let mut hit = false;
        e.each_child(&mut |c| hit |= walk(c, depth));
        hit
    }
    walk(x, 0)
}

/// One loop per bound around `body`, the first bound innermost so it varies fastest, as TLC's
/// `ContextEnumerator` enumerates a bound list and as [`Spec::bindings`] unrolls one
pub(super) fn nest_loops(
    elems: Vec<(TempId, Sort)>,
    sets: Vec<CoreVal>,
    body: Vec<CoreStmt>,
) -> Vec<CoreStmt> {
    elems
        .into_iter()
        .zip(sets)
        .fold(body, |body, ((elem, elem_sort), domain)| {
            vec![CoreStmt::Loop {
                elem,
                elem_sort,
                domain,
                body,
            }]
        })
}

/// Whether an effect scan knows the frames around the expression it is at: the scan pushes
/// none for the binders it passes, so past one a local name may name a frame the scan lacks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Frames {
    /// Every frame is in the scan's environment
    Known,
    /// A binder inside the scanned expression, or a call the scan entered, opened a frame
    Opened,
}

/// Whether a node of `kind` opens a frame for some of its children
fn opens_frame(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Lambda(_)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::Except(..)
    )
}
