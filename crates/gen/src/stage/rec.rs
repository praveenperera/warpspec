//! Runtime recursion: a RECURSIVE operator called on values known only at run time, lowered
//! to one runtime loop where its body recurses the way a loop computes
//!
//! Staging unrolls every call, so recursion over a runtime value never bottoms out at
//! generation time: each level stages both arms of the test that would stop it. A body
//! `IF c THEN base ELSE step` (either arm may be the step), under LET definitions, whose step
//! is a tail call `F(a)` or a chain `l1 ⊕ .. ⊕ F(a) ⊕ .. ⊕ rk` of one associative operator
//! (`\o`, `\cup`, or `Append(F(a), e)`, which is `F(a) \o <<e>>`) with that call its only
//! recursion, computes
//!
//! ```text
//! F(x0) = L(x0) ⊕ L(x1) ⊕ .. ⊕ base(xn) ⊕ .. ⊕ R(x1) ⊕ R(x0)
//! ```
//!
//! where `x(i+1) = a(xi)` and `L` and `R` are the chain's operands left and right of the call.
//! The loop carries the varying arguments and the two accumulated sides packed in words, as
//! state variables are, stages one step of the body per iteration, and stops where `c` says
//! the base arm is taken; the base and the accumulated sides then combine once after it.
//! Only structured loops are emitted, so every backend, the GPU's included, runs it
//!
//! The packed types of the loop's values come from the call's arguments, joined with what
//! one step stores, staged again until they stop growing. A check one step raises becomes a
//! flag the loop stops on and the call raises again after it, guarded as the call is, and
//! the loop runs only where the call is reached

use super::*;
use crate::stage::Root;
use crate::univ::Staged;
use warpspec_lir::ir::{BinOp, Int};

/// The most iterations a recursion loop runs: past it the run stops with TLC's error, as
/// TLC's evaluation overflows its stack on recursion that deep
pub(crate) const MAX_ITERS: u64 = 1 << 20;

/// What `rec_loop_in` fails with, inside a memoized staging, to leave a call to unrolling
const UNROLL: &str = "recursion that is no loop";

/// The most stagings of one step the loop's packed types take to stop growing
const MAX_ROUNDS: usize = 24;

/// After this many stagings, an integer that still grows is widened to TLC's 32-bit range
const WIDEN_AFTER: usize = 3;

/// The associative operator a step's chain combines the recursive call's value with
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Acc {
    /// `F(a)` alone
    Tail,
    /// `\o`, with `Append(s, e)` as `s \o <<e>>`
    Concat,
    /// `\cup`
    Union,
}

/// An operand of a step's chain other than the recursive call
#[derive(Clone, Copy, Debug)]
pub(super) enum Part<'a> {
    Expr(&'a Ast),
    /// the element `Append` adds, a one-element sequence
    Elem(&'a Ast),
}

/// What an operator's body evaluates inside before the test that ends its recursion
#[derive(Clone, Copy, Debug)]
pub(super) enum Wrap<'a> {
    /// `LET defs IN ..`
    Let(&'a [Arc<Def>]),
    /// `CASE c -> ..` with one arm and no OTHER, as a recursive function's body tests its
    /// argument is in its domain: where `c` is false TLC fails
    Guard(&'a Ast),
}

/// How a RECURSIVE operator's body recurses, when a loop computes it
#[derive(Debug)]
pub(super) struct Plan<'a> {
    /// LET definitions around the test, outermost first
    lets: Vec<Wrap<'a>>,
    /// Tests on the path to the recursive call, with the non-recursive arm of each
    exits: Vec<Exit<'a>>,
    /// LET definitions around the step's chain, outermost first
    step_lets: Vec<Wrap<'a>>,
    /// the recursive call's arguments
    args: &'a [Ast],
    acc: Acc,
    left: Vec<Part<'a>>,
    right: Vec<Part<'a>>,
}

#[derive(Debug)]
struct Exit<'a> {
    cond: &'a Ast,
    step_when: bool,
    base: &'a Ast,
}

/// Whether `a` names `n`
fn mentions(a: &Ast, n: &str) -> bool {
    match a {
        Ast::Ident(x) | Ast::Apply(x, _) if x == n => true,
        _ => warpspec_syntax::lower::children(a)
            .into_iter()
            .any(|c| mentions(c, n)),
    }
}

/// The operands of a chain of `op` (`Append(s, e)` counting as `s \o <<e>>`), left to right
fn operands<'a>(e: &'a Ast, op: &str, out: &mut Vec<Part<'a>>) {
    match e {
        Ast::Bin(o, a, b) if *o == op => {
            operands(a, op, out);
            operands(b, op, out);
        }
        Ast::Apply(f, xs) if op == "\\o" && f == "Append" && xs.len() == 2 => {
            operands(&xs[0], op, out);
            out.push(Part::Elem(&xs[1]));
        }
        _ => out.push(Part::Expr(e)),
    }
}

impl<'a> Plan<'a> {
    /// Whether a LET around the test or the step defines `n`
    fn binds(&self, n: &str) -> bool {
        self.lets.iter().chain(&self.step_lets).any(|w| match w {
            Wrap::Let(defs) => defs.iter().any(|d| d.name == n),
            Wrap::Guard(_) => false,
        })
    }

    /// The plan of operator `n`'s body, when it recurses as a loop computes
    pub(super) fn of(n: &str, ps: &[String], body: &'a Ast) -> Option<Plan<'a>> {
        // a LET that recurses, or that shadows a parameter, is left to unrolling
        let strip = |mut e: &'a Ast, lets: &mut Vec<Wrap<'a>>| -> Option<&'a Ast> {
            loop {
                match e {
                    Ast::Let(defs, x) => {
                        if defs
                            .iter()
                            .any(|d| d.name == n || ps.contains(&d.name) || mentions(&d.body, n))
                        {
                            return None;
                        }
                        lets.push(Wrap::Let(&defs[..]));
                        e = x;
                    }
                    Ast::Case(arms, None) if arms.len() == 1 && !mentions(&arms[0].0, n) => {
                        lets.push(Wrap::Guard(&arms[0].0));
                        e = &arms[0].1;
                    }
                    _ => return Some(e),
                }
            }
        };
        let mut lets = Vec::new();
        let mut step = strip(body, &mut lets)?;
        let mut exits = Vec::new();
        while let Ast::If(cond, x, y) = step {
            if mentions(cond, n) {
                return None;
            }
            let (step_when, base, next) = match (mentions(x, n), mentions(y, n)) {
                (true, false) => (true, &**y, &**x),
                (false, true) => (false, &**x, &**y),
                _ => return None,
            };
            exits.push(Exit {
                cond,
                step_when,
                base,
            });
            step = next;
        }
        if exits.is_empty() {
            return None;
        }
        let mut step_lets = Vec::new();
        let step = strip(step, &mut step_lets)?;
        let (acc, parts) = match step {
            Ast::Apply(f, _) if f == n => (Acc::Tail, vec![Part::Expr(step)]),
            Ast::Bin("\\cup", ..) => {
                let mut ps = Vec::new();
                operands(step, "\\cup", &mut ps);
                (Acc::Union, ps)
            }
            Ast::Bin("\\o", ..) | Ast::Apply(..) => {
                let mut ps = Vec::new();
                operands(step, "\\o", &mut ps);
                (Acc::Concat, ps)
            }
            _ => return None,
        };
        // exactly one operand recurses, and it is the call itself
        let mut at = None;
        for (i, p) in parts.iter().enumerate() {
            let (Part::Expr(e) | Part::Elem(e)) = p;
            if !mentions(e, n) {
                continue;
            }
            match (p, e, at) {
                (Part::Expr(_), Ast::Apply(f, xs), None)
                    if f == n && xs.len() == ps.len() && !xs.iter().any(|a| mentions(a, n)) =>
                {
                    at = Some((i, &xs[..]));
                }
                _ => return None,
            }
        }
        let (i, args) = at?;
        Some(Plan {
            lets,
            exits,
            step_lets,
            args,
            acc,
            left: parts[..i].to_vec(),
            right: parts[i + 1..].to_vec(),
        })
    }
}

/// A loop value's packed type: a constant it always holds, which is not stored, or a type
#[derive(Clone, Debug, PartialEq)]
enum Lt {
    C(Value),
    T(Ty),
}

/// How the generator stages recursion: the loops calls on runtime values lower to and the
/// definitions that recurse through each other
#[derive(Default)]
pub struct Loops {
    /// The recursive operators, by body, whose loop is being staged
    active: RefCell<Vec<usize>>,
    /// The loops that failed to stage, by operator body, scope and argument types: a call
    /// with the same types unrolls without trying again, and one whose split arguments
    /// have other types, such as an enum where the outer call had an integer, tries again
    failed: RefCell<HashSet<String>>,
    /// The top-level definitions that reach themselves through another definition
    mutual: std::cell::OnceCell<HashSet<String>>,
    /// The region of recursion a call on runtime values is staging (`cycle`)
    pub(super) region: RefCell<Option<super::cycle::Region>>,
    /// The bound each recursive operator's last region of recursion settled on, by body and
    /// scope
    pub(super) bounds: RefCell<HashMap<String, usize>>,
}

impl Loops {
    /// Whether top-level definition `n` calls itself through other definitions, as
    /// `RECURSIVE IsEven(_), IsOdd(_)` do
    pub(super) fn mutual(&self, defs: &HashMap<String, &Def>, n: &str) -> bool {
        self.mutual.get_or_init(|| cycles(defs)).contains(n)
    }
}

/// What the loop carries
#[derive(Clone, Copy, Debug, PartialEq)]
enum Comp {
    /// the operator's parameter at this index
    Param(usize),
    Left,
    Right,
}

/// One step of the loop, staged over its packed state
struct Step {
    stmts: Vec<crate::stage::Stmt>,
    /// whether the base arm is taken
    stop: Root,
    /// each component's next value
    next: Vec<V>,
    /// each check the step raised, in the order TLC evaluates them, with whether it failed
    fails: Vec<(Kind, Root)>,
    /// the next state's words
    words: Vec<Root>,
}

/// What staging a loop body saves of the context around it
struct Outer {
    stmts: crate::stage::Stmts,
    checks: Vec<(Cond, Kind)>,
    check_ix: HashMap<(Root, CheckClass), CheckIx>,
    err_at: Vec<(Cond, usize, usize, usize, usize, Kind, usize)>,
    cut: Vec<Cut>,
    narrowing: Vec<Vec<narrow::Raised>>,
    truncs: usize,
    effects: crate::rt::Effects,
    logs: Vec<Log>,
    conds: Vec<Root>,
    cse: HashMap<(BindTy, StageExpr), Root>,
    cache: HashMap<String, V>,
    memo: BranchMemo,
    guard_tmps: HashMap<Root, Root>,
    check_floor: usize,
    no_merge: bool,
    raised: usize,
    unlogged: usize,
    failed: Option<crate::stage::BranchFailure>,
    failed_check: Option<usize>,
    dead: bool,
    mult: usize,
    pred_scopes: Vec<PredRaise>,
}

impl Outer {
    /// Clears what a loop body must not see or leave behind
    fn enter(cx: &mut Cx) -> Outer {
        let o = Outer {
            stmts: std::mem::take(&mut cx.stmts),
            checks: std::mem::take(&mut cx.checks),
            check_ix: std::mem::take(&mut cx.check_ix),
            err_at: std::mem::take(&mut cx.err_at),
            cut: std::mem::take(&mut cx.cut),
            // a check the body raises names the body's list, not a value an enclosing `ev`
            // stages, which the checks the loop raises again past it witness
            narrowing: std::mem::take(&mut cx.narrowing),
            truncs: cx.truncs,
            effects: std::mem::take(&mut cx.effects),
            logs: std::mem::take(&mut cx.logs),
            conds: std::mem::take(&mut cx.conds),
            cse: cx.cse.clone(),
            cache: cx.cache.clone(),
            memo: cx.memo.clone(),
            guard_tmps: cx.guard_tmps.clone(),
            check_floor: cx.check_floor,
            no_merge: cx.no_merge,
            raised: cx.raised,
            unlogged: cx.unlogged,
            failed: cx.failed.clone(),
            failed_check: cx.failed_check,
            dead: cx.dead,
            mult: cx.mult.len(),
            // the step's checks are raised again past the loop, which maps them by the
            // predicate scope it is in, so the step raises them as they are
            pred_scopes: std::mem::take(&mut cx.pred_scopes),
        };
        cx.check_floor = 0;
        cx.no_merge = false;
        o
    }

    /// Restores the context, returning the body's statements and checks
    fn leave(self, cx: &mut Cx) -> (Vec<crate::stage::Stmt>, Vec<(Cond, Kind)>, bool) {
        let stmts = std::mem::replace(&mut cx.stmts, self.stmts);
        let checks = std::mem::replace(&mut cx.checks, self.checks);
        // a body that ended its branch or forked cannot be a loop's step, nor one that
        // cut a value short at a CONSTRAINT cap or staged a runtime effect, which the loop
        // has no flag for and would run once rather than on every call
        let clean = cx.failed == self.failed
            && cx.dead == self.dead
            && cx.mult.len() == self.mult
            && cx.truncs == self.truncs
            && cx.cut.iter().all(|c| c.why == CutWhy::Witness)
            && cx.effects.run().is_empty()
            && cx.effects.start().is_empty()
            && checks.iter().all(|(_, k)| flags(*k));
        cx.check_ix = self.check_ix;
        cx.err_at = self.err_at;
        cx.cut = self.cut;
        cx.narrowing = self.narrowing;
        cx.truncs = self.truncs;
        cx.effects = self.effects;
        cx.logs = self.logs;
        cx.conds = self.conds;
        cx.cse = self.cse;
        cx.cache = self.cache;
        cx.memo = self.memo;
        cx.guard_tmps = self.guard_tmps;
        cx.check_floor = self.check_floor;
        cx.no_merge = self.no_merge;
        cx.raised = self.raised;
        cx.unlogged = self.unlogged;
        cx.failed = self.failed;
        cx.failed_check = self.failed_check;
        cx.dead = self.dead;
        cx.mult.truncate(self.mult);
        cx.pred_scopes = self.pred_scopes;
        (stmts.into_vec(), checks, clean)
    }
}

/// Whether a loop's flag word holds a check of kind `k`: an error, a false Assert, an
/// overflow at any site, or a constraint. Each kind the step raises takes the next bit, so an
/// overflow re-raised past the loop names its own site, and a false Assert keeps its own, so
/// the run reports TLC's exit for it rather than another error's
fn flags(k: Kind) -> bool {
    matches!(
        k,
        Kind::Error(_) | Kind::Assert | Kind::Overflow(_) | Kind::Constrained
    )
}
/// The flag bit set when the loop runs past `MAX_ITERS`, above every kind's
pub(crate) const DEEP_BIT: u32 = 63;

/// The kinds a loop's flag word holds, one bit each, in the order the step first raises them
fn flag_kinds(ks: impl Iterator<Item = Kind>) -> Vec<Kind> {
    let mut kinds = Vec::new();
    for k in ks {
        if !kinds.contains(&k) {
            kinds.push(k);
        }
    }
    kinds
}

/// Moves every leaf id of `l` past the state's, so a value read from the state is never
/// taken for one already stored in the loop's words
fn offset_ids(l: &mut Lay) {
    const BY: usize = 1 << 40;
    match l {
        Lay::Leaf(p, _) => p.id += BY,
        Lay::Wide(ps, _) => ps.iter_mut().for_each(|p| p.id += BY),
        Lay::Set(_, ps) => ps.iter_mut().for_each(|p| p.id += BY),
        Lay::Sparse(_, n, ps) => std::iter::once(n)
            .chain(ps.iter_mut())
            .for_each(|p| p.id += BY),
        Lay::Rec(fs) => fs.iter_mut().for_each(|(_, l)| offset_ids(l)),
        Lay::Fun(kv) => kv.iter_mut().for_each(|(_, l)| offset_ids(l)),
        Lay::Map { dom, vals, .. } => dom.iter_mut().chain(vals).for_each(|p| p.id += BY),
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// Short-circuit the tests leading to the recursive call. After the loop the
    /// last remaining arm is known, so only the earlier pure tests are needed
    fn rec_guards(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        plan: &Plan<'a>,
        finished: bool,
    ) -> R<(V, Vec<(V, &'a Ast)>)> {
        let mut reached = V::C(Value::Bool(true));
        let mut cases = Vec::new();
        for (i, exit) in plan.exits.iter().enumerate() {
            if matches!(reached, V::C(Value::Bool(false))) {
                break;
            }
            if finished && i + 1 == plan.exits.len() {
                cases.push((reached.clone(), exit.base));
                break;
            }
            let Some(test) =
                self.ev_bool_reached_raising_cuts(cx, env, &reached, true, exit.cond)?
            else {
                return Err(UNROLL.into());
            };
            let step = if exit.step_when {
                test
            } else {
                self.not(cx, test)?
            };
            if finished {
                let taken = self.not(cx, step.clone())?;
                let guard = self.and(cx, reached.clone(), taken)?;
                if !matches!(guard, V::C(Value::Bool(false))) {
                    cases.push((guard, exit.base));
                }
            }
            reached = self.and(cx, reached, step)?;
        }
        Ok((reached, cases))
    }

    /// Calls recursive operator `op`, named `n`, on `args`, some known only at run time, as a
    /// loop; None where its body does not recurse as a loop computes or does not stage as one,
    /// for the caller to unroll it as before
    pub(super) fn rec_loop(&self, cx: &mut Cx, op: &Bind<'a>, n: &str, args: &[V]) -> R<Option<V>> {
        let Bind::Op(ps, _, body, scope) = op else {
            return Ok(None);
        };
        let key = *body as *const Ast as usize;
        // a step that reaches the operator again, through another operator, unrolls
        if self.rec.active.borrow().contains(&key) {
            return Ok(None);
        }
        let Some(plan) = Plan::of(n, ps, body) else {
            return Ok(None);
        };
        // a redefined `\o` or `Append` is the spec's operator, not the one assumed here,
        // whether the operator's scope, a parameter or a LET inside its body defines it
        let redefined = |o: &str| {
            self.op_named(scope, o).is_some() || ps.iter().any(|p| p == o) || plan.binds(o)
        };
        if plan.acc == Acc::Concat && (redefined("\\o") || redefined("Append"))
            || plan.acc == Acc::Union && redefined("\\cup")
        {
            return Ok(None);
        }
        let types: Vec<Option<Lt>> = args.iter().map(|v| self.lt_of(v, false)).collect();
        let sig = format!("{key:x}.{}.{types:?}", op_scope_id(body, scope));
        if self.rec.failed.borrow().contains(&sig) {
            return Ok(None);
        }
        // a call on the same values is staged once per branch, as one with constant
        // arguments is
        let memo = format!("R{key:x}.{}.{args:?}", op_scope_id(body, scope));
        self.rec.active.borrow_mut().push(key);
        let r = self.memo_ev(cx, memo, |cx| {
            self.rec_loop_in(cx, &plan, ps, scope, args)?
                .ok_or_else(|| UNROLL.into())
        });
        self.rec.active.borrow_mut().pop();
        match r {
            Ok(v) => Ok(Some(v)),
            Err(m) if m.message() == UNROLL => {
                if !self.region_dropped() {
                    self.rec.failed.borrow_mut().insert(sig);
                }
                Ok(None)
            }
            Err(m) => Err(m),
        }
    }

    fn rec_loop_in(
        &self,
        cx: &mut Cx,
        plan: &Plan<'a>,
        ps: &'a [String],
        scope: &Env<'a>,
        args: &[V],
    ) -> R<Option<V>> {
        // a parameter passed on unchanged keeps the caller's value, unpacked
        let vary: Vec<bool> = ps
            .iter()
            .zip(plan.args)
            .map(|(p, a)| !matches!(a, Ast::Ident(x) if x == p))
            .collect();
        let mut comps: Vec<Comp> = (0..ps.len())
            .filter(|&i| vary[i])
            .map(Comp::Param)
            .collect();
        if !plan.left.is_empty() {
            comps.push(Comp::Left);
        }
        if !plan.right.is_empty() {
            comps.push(Comp::Right);
        }
        let ident = || match plan.acc {
            Acc::Union => V::C(Value::set_entries(vec![])),
            _ => V::C(Value::tuple_entries(vec![])),
        };
        let init: Vec<V> = comps
            .iter()
            .map(|c| match c {
                Comp::Param(i) => args[*i].clone(),
                _ => ident(),
            })
            .collect();
        let seq = |c: &Comp| plan.acc == Acc::Concat && !matches!(c, Comp::Param(_));
        let mut lts = Vec::new();
        for (c, v) in comps.iter().zip(&init) {
            match self.lt_of(v, seq(c)) {
                Some(t) => lts.push(t),
                None => return Ok(None),
            }
        }
        let mut settled = false;
        for round in 0..MAX_ROUNDS {
            let Some(step) =
                self.rec_step(cx, plan, ps, scope, args, &vary, &comps, &lts, false)?
            else {
                return Ok(None);
            };
            let mut next = lts.clone();
            for (i, v) in step.0.next.iter().enumerate() {
                match self.lt_join(&lts[i], v, seq(&comps[i]), round >= WIDEN_AFTER) {
                    Some(t) => next[i] = t,
                    None => return Ok(None),
                }
            }
            if next == lts {
                settled = true;
                break;
            }
            lts = next;
        }
        if !settled {
            return Ok(None);
        }
        self.rec_emit(cx, plan, ps, scope, args, &vary, &comps, &lts, &init)
    }

    /// The layout of the loop's stored components: those whose type is no constant
    fn rec_layout(&self, comps: &[Comp], lts: &[Lt]) -> R<(Layout, Vec<Option<usize>>)> {
        let mut vars = Vec::new();
        let mut at = Vec::new();
        for (i, (c, t)) in comps.iter().zip(lts).enumerate() {
            match t {
                Lt::C(_) => at.push(None),
                Lt::T(t) => {
                    at.push(Some(vars.len()));
                    vars.push((format!("{c:?}{i}"), t.clone()));
                }
            }
        }
        let mut lay = Layout::build(&vars)?;
        for (_, l) in lay.vars.iter_mut() {
            offset_ids(l);
        }
        Ok((lay, at))
    }

    /// The loop's components read from the words of `src`
    fn rec_read(
        &self,
        cx: &mut Cx,
        src: super::ReadSource,
        lay: &Layout,
        at: &[Option<usize>],
        lts: &[Lt],
    ) -> R<Vec<V>> {
        at.iter()
            .zip(lts)
            .map(|(a, t)| match (a, t) {
                (Some(j), _) => {
                    cx.vars_read.insert(lay.vars[*j].0.clone());
                    self.read_lay(cx, src, &lay.vars[*j].1)
                }
                (None, Lt::C(c)) => Ok(V::C(c.clone())),
                (None, Lt::T(_)) => unreachable!(),
            })
            .collect()
    }

    /// The scope the operator's body sees for the loop's current components
    fn rec_env(
        &self,
        ps: &'a [String],
        scope: &Env<'a>,
        args: &[V],
        comps: &[Comp],
        cur: &[V],
    ) -> Env<'a> {
        let mut env = scope.clone();
        for (i, p) in ps.iter().enumerate() {
            let v = comps
                .iter()
                .position(|c| *c == Comp::Param(i))
                .map_or_else(|| args[i].clone(), |k| cur[k].clone());
            env = self.round.frames.bind(&env, p, Bind::Val(v));
        }
        env
    }

    /// Enters `wraps` around `env`: binds each LET and raises TLC's error where a guard is
    /// false, the rest staged under it; the caller pops the conds pushed
    fn rec_wraps(&self, cx: &mut Cx, mut env: Env<'a>, wraps: &[Wrap<'a>]) -> R<Env<'a>> {
        for w in wraps {
            match w {
                Wrap::Let(defs) => env = self.bind_let(&env, defs),
                Wrap::Guard(c) => match self.ev(cx, &env, c)? {
                    V::C(Value::Bool(true)) => {}
                    V::B(g) => {
                        self.check(cx, g.clone(), Kind::Error(crate::stage::Raise::Core));
                        cx.conds.push(g);
                    }
                    _ => return Err(crate::univ::eval_error("no CASE arm holds".into())),
                },
            }
        }
        Ok(env)
    }

    fn rec_combine(&self, cx: &mut Cx, acc: Acc, a: V, b: V) -> R<V> {
        match acc {
            Acc::Union => self.set_op(cx, "\\cup", a, b),
            _ => self.concat(cx, a, b),
        }
    }

    fn rec_part(&self, cx: &mut Cx, env: &Env<'a>, c: &V, p: Part<'a>) -> R<Option<V>> {
        Ok(match p {
            Part::Expr(e) => self.ev_reached(cx, env, c, true, e)?,
            Part::Elem(e) => self
                .ev_reached(cx, env, c, true, e)?
                .map(|x| V::Tup(vec![x])),
        })
    }

    /// Stages one step of the loop over its packed state, in a context of its own; with
    /// `pack`, also the words of the next state. None where the step does not stage as a
    /// loop's step
    #[allow(clippy::too_many_arguments)]
    fn rec_step(
        &self,
        cx: &mut Cx,
        plan: &Plan<'a>,
        ps: &'a [String],
        scope: &Env<'a>,
        args: &[V],
        vary: &[bool],
        comps: &[Comp],
        lts: &[Lt],
        pack: bool,
    ) -> R<Option<(Step, usize, Layout)>> {
        let (lay, at) = self.rec_layout(comps, lts)?;
        let source = self.fresh_n();
        let src = super::ReadSource::Scratch(source);
        let outer = Outer::enter(cx);
        // a step that uses a runtime operator, such as TLCGet or Print, would run it once
        // rather than once per call, so it is staged with what it registered forgotten
        let ((r, regs), uses_rt) = self.pure_probe(|g| {
            let regs = (g.rt.reads(), g.rt.sets());
            let r = g.rec_step_in(
                cx, plan, ps, scope, args, vary, comps, lts, src, &lay, &at, pack,
            );
            (r, regs != (g.rt.reads(), g.rt.sets()))
        });
        let uses_rt = uses_rt || regs;
        // the step's checks became its flag words, so only its statements stay
        let (stmts, _, clean) = outer.leave(cx);
        let Ok(Some((stop, next, fails, mut words))) = r else {
            return r.map(|_| None).or(Ok(None));
        };
        if !clean || uses_rt {
            return Ok(None);
        }
        if pack && words.is_empty() {
            words.push(Root::u64(0));
        }
        Ok(Some((
            Step {
                stmts,
                stop,
                next,
                fails,
                words,
            },
            source,
            lay,
        )))
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn rec_step_in(
        &self,
        cx: &mut Cx,
        plan: &Plan<'a>,
        ps: &'a [String],
        scope: &Env<'a>,
        args: &[V],
        vary: &[bool],
        comps: &[Comp],
        lts: &[Lt],
        src: super::ReadSource,
        lay: &Layout,
        at: &[Option<usize>],
        pack: bool,
    ) -> R<Option<(Root, Vec<V>, Vec<(Kind, Root)>, Vec<Root>)>> {
        let cur = self.rec_read(cx, src, lay, at, lts)?;
        let env = self.rec_env(ps, scope, args, comps, &cur);
        let env = self.rec_wraps(cx, env, &plan.lets)?;
        let (c, _) = self.rec_guards(cx, &env, plan, false)?;
        let stop = self.not(cx, c.clone())?;
        let stop_code = bv(&stop)?;
        let mut next = cur.clone();
        if !matches!(stop, V::C(Value::Bool(true))) {
            let ok = (|| -> R<Option<()>> {
                // the step's guards hold below; `Outer::leave` drops the conds they push
                if let V::B(cs) = &c {
                    cx.conds.push(cs.clone());
                }
                let env2 = self.rec_wraps(cx, env.clone(), &plan.step_lets)?;
                let mut left = Vec::new();
                for p in &plan.left {
                    let Some(v) = self.rec_part(cx, &env2, &c, *p)? else {
                        return Ok(None);
                    };
                    left.push(v);
                }
                let mut nargs = Vec::new();
                for (i, a) in plan.args.iter().enumerate() {
                    if !vary[i] {
                        continue;
                    }
                    let Some(v) = self.ev_reached(cx, &env2, &c, true, a)? else {
                        return Ok(None);
                    };
                    nargs.push((i, v));
                }
                let mut right = Vec::new();
                for p in &plan.right {
                    let Some(v) = self.rec_part(cx, &env2, &c, *p)? else {
                        return Ok(None);
                    };
                    right.push(v);
                }
                // the accumulated sides grow only where the step is taken
                let guard = match &c {
                    V::B(cs) => Some(cs.clone()),
                    _ => None,
                };
                let combine = |cx: &mut Cx, a: V, b: V| -> R<V> {
                    match &guard {
                        Some(cs) => {
                            Self::under(cx, cs, true, |cx| self.rec_combine(cx, plan.acc, a, b))
                        }
                        None => self.rec_combine(cx, plan.acc, a, b),
                    }
                };
                for (k, comp) in comps.iter().enumerate() {
                    next[k] = match comp {
                        Comp::Param(i) => nargs.iter().find(|(j, _)| j == i).unwrap().1.clone(),
                        Comp::Left => {
                            let mut acc = cur[k].clone();
                            for v in left.drain(..) {
                                acc = combine(cx, acc, v)?;
                            }
                            acc
                        }
                        Comp::Right => {
                            let mut rs = right.drain(..);
                            let mut acc = rs.next().unwrap();
                            for v in rs {
                                acc = combine(cx, acc, v)?;
                            }
                            combine(cx, acc, cur[k].clone())?
                        }
                    };
                }
                Ok(Some(()))
            })()?;
            // a step that fails where it is taken has raised its error; the loop stops on it
            if ok.is_none() {
                next = cur.clone();
            }
        }
        let mut words = Vec::new();
        if pack {
            let mut out = Vec::new();
            for (k, a) in at.iter().enumerate() {
                if let Some(j) = a {
                    self.write_lay(cx, &lay.vars[*j].1, &next[k], Store::Scratch, &mut out)?;
                }
            }
            words = Self::rec_words(lay.words, &out);
        }
        // past the bits below DEEP_BIT the flag word cannot name each kind
        if flag_kinds(cx.checks.iter().map(|(_, k)| *k)).len() >= DEEP_BIT as usize {
            return Ok(None);
        }
        let fails = cx
            .checks
            .iter()
            .map(|(code, kind)| (*kind, Root::from(&code).not()))
            .collect();
        Ok(Some((stop_code, next, fails, words)))
    }

    /// The words of a packed state from the leaves written into it
    fn rec_words(n: usize, out: &[(usize, u32, u32, Root)]) -> Vec<Root> {
        (0..n)
            .map(|w| {
                let parts: Vec<Root> = out
                    .iter()
                    .filter(|(x, _, width, _)| *x == w && *width > 0)
                    .map(|(_, off, width, code)| {
                        Root::from(&code)
                            .cast(Int::U64)
                            .binary(BinOp::BitAnd, Root::from(&mask(*width)))
                            .binary(BinOp::Shl, Root::from(&off))
                    })
                    .collect();
                if parts.is_empty() {
                    Root::u64(0)
                } else {
                    Root::combine(&parts, BinOp::BitOr)
                }
            })
            .collect()
    }

    fn fresh_n(&self) -> usize {
        let n = self.tmp.get();
        self.tmp.set(n + 1);
        n
    }

    /// Emits the loop for settled types, then stages the base arm on the state it ends in
    #[allow(clippy::too_many_arguments)]
    fn rec_emit(
        &self,
        cx: &mut Cx,
        plan: &Plan<'a>,
        ps: &'a [String],
        scope: &Env<'a>,
        args: &[V],
        vary: &[bool],
        comps: &[Comp],
        lts: &[Lt],
        init: &[V],
    ) -> R<Option<V>> {
        let Some((step, src, lay)) =
            self.rec_step(cx, plan, ps, scope, args, vary, comps, lts, true)?
        else {
            return Ok(None);
        };
        let at = self.rec_layout(comps, lts)?.1;
        let saved = cx.clone();
        let r = (|| -> R<V> {
            // the first state's words
            let mut out = Vec::new();
            for (k, a) in at.iter().enumerate() {
                if let Some(j) = a {
                    self.write_lay(cx, &lay.vars[*j].1, &init[k], Store::Scratch, &mut out)?;
                }
            }
            let first = Self::rec_words(lay.words, &out);
            // a loop needs a word to carry even when every value it carries is constant
            let w = lay.words.max(1);
            let first = if first.is_empty() {
                vec![Root::u64(0)]
            } else {
                first
            };
            let n = self.fresh_n();
            let res_temp = crate::stage::temp::Temp(self.fresh_n());
            let res = Root::from(res_temp);
            // only the first check that fails sets its bit, so an Assert TLC meets before
            // an error is the one reported, whichever kind comes first in the flag word
            let kinds = flag_kinds(step.fails.iter().map(|(k, _)| *k));
            let failures = step
                .fails
                .into_iter()
                .map(|(kind, f)| {
                    (
                        StageExpr::from(f),
                        kinds.iter().position(|k| *k == kind).unwrap(),
                    )
                })
                .collect();
            let reach = if cx.conds.is_empty() {
                Root::from(true)
            } else {
                Root::combine(&cx.conds, BinOp::And)
            };
            let guard = (!reach.is_true()).then(|| {
                self.mark_guarded();
                StageExpr::from(reach)
            });
            let op = expr::RuntimeOp::Recur {
                source: src,
                id: n,
                first: first.into_iter().map(StageExpr::from).collect(),
                body: step.stmts,
                failures,
                stop: StageExpr::from(step.stop),
                next: step.words.into_iter().map(StageExpr::from).collect(),
                guard,
            };
            cx.stmts.push(crate::stage::Stmt::impure(
                res_temp,
                BindTy::Words(w + 1),
                StageExpr::runtime(op),
            ));
            let fword = Root::from(&res).index(Root::from(&w));
            for (bit, kind) in kinds.iter().enumerate() {
                self.check(
                    cx,
                    Root::from(&fword)
                        .binary(BinOp::Shr, Root::from(&bit))
                        .binary(BinOp::BitAnd, Root::from(1))
                        .binary(BinOp::Eq, Root::from(0)),
                    *kind,
                );
            }
            self.check(
                cx,
                Root::from(&fword)
                    .binary(BinOp::Shr, Root::from(&DEEP_BIT))
                    .binary(BinOp::BitAnd, Root::from(1))
                    .binary(BinOp::Eq, Root::from(0)),
                Kind::Error(crate::stage::Raise::Core),
            );
            // the base arm and the accumulated sides, where the loop ended cleanly
            let clean = self.t(
                cx,
                BindTy::Bool,
                Root::from(&fword).binary(BinOp::Eq, Root::from(0)),
            );
            let fin = self.rec_read(cx, super::ReadSource::Result(res_temp), &lay, &at, lts)?;
            Self::under(cx, &clean, true, |cx| -> R<V> {
                let n = cx.conds.len();
                let env = self.rec_env(ps, scope, args, comps, &fin);
                let env = self.rec_wraps(cx, env, &plan.lets)?;
                let v = if let [exit] = plan.exits.as_slice() {
                    self.ev(cx, &env, exit.base)
                } else {
                    let (_, cases) = self.rec_guards(cx, &env, plan, true)?;
                    self.select_cases(
                        cx,
                        cases.into_iter(),
                        |_, case| Ok(case),
                        |cx, base| self.ev(cx, &env, base),
                    )
                };
                cx.conds.truncate(n);
                let mut v = v?;
                for (k, c) in comps.iter().enumerate() {
                    match c {
                        Comp::Left => v = self.rec_combine(cx, plan.acc, fin[k].clone(), v)?,
                        Comp::Right => v = self.rec_combine(cx, plan.acc, v, fin[k].clone())?,
                        Comp::Param(_) => {}
                    }
                }
                Ok(v)
            })
        })();
        match r {
            Ok(v) => Ok(Some(v)),
            Err(_) => {
                *cx = saved;
                Ok(None)
            }
        }
    }

    /// The packed type of a loop value; `seq` for a side of a `\o` chain, which is a sequence
    fn lt_of(&self, v: &V, seq: bool) -> Option<Lt> {
        if let V::C(c) = v {
            return Some(Lt::C(c.clone()));
        }
        self.loop_ty(v, seq).map(Lt::T)
    }

    /// `ty_of`, with bitsets of any width, and tuples as sequences where `seq`
    fn loop_ty(&self, v: &V, seq: bool) -> Option<Ty> {
        match v {
            V::Set(u, _) => Some(Ty::Set(u.clone())),
            // a set literal of runtime elements: a bitset over every value they may take
            V::Elems(xs) => {
                let mut all = Vec::new();
                for x in xs {
                    all.extend(Self::listing(&self.loop_ty(x, false)?)?);
                }
                let Value::Set(list) = self.order.tracker.stage_set(all) else {
                    return None;
                };
                Some(Ty::Set(Rc::new(Univ::new(list.to_vec()))))
            }
            V::C(c) => Self::const_ty(std::slice::from_ref(c), seq),
            V::Tup(xs) if seq => {
                let mut elem: Option<Ty> = None;
                for x in xs {
                    let t = self.loop_ty(x, false)?;
                    elem = Some(match elem {
                        None => t,
                        Some(e) => self.ty_join(&e, &t)?,
                    });
                }
                Some(Ty::Seq {
                    elem: Box::new(elem?),
                    cap: Some(xs.len()),
                    cap_c: false,
                })
            }
            V::Rec(fs) => Some(Ty::Rec(
                fs.iter()
                    .map(|(n, x)| Some((n.clone(), self.loop_ty(x, false)?)))
                    .collect::<Option<_>>()?,
            )),
            V::Tup(_) | V::Fun(_) => {
                let g = graph(&self.order, v)?;
                Some(Ty::Fun(
                    g.iter()
                        .map(|(k, x)| Some((k.clone(), self.loop_ty(x, false)?)))
                        .collect::<Option<_>>()?,
                ))
            }
            _ => self.ty_of(v),
        }
    }

    /// Every value of a scalar type, when there are few enough to make a bitset's universe
    fn listing(t: &Ty) -> Option<Vec<Value>> {
        match t {
            Ty::Int {
                lo: Some(lo),
                hi: Some(hi),
                ..
            } if hi - lo < MAX_POSSIBLE as i64 => Some((*lo..=*hi).map(Value::Int).collect()),
            Ty::Bool => Some(vec![Value::Bool(false), Value::Bool(true)]),
            Ty::Enum(u) => Some(u.list.clone()),
            _ => None,
        }
    }

    /// The narrowest packed type of these constants
    fn const_ty(cs: &[Value], seq: bool) -> Option<Ty> {
        if cs.iter().all(|c| matches!(c, Value::Int(_))) {
            let is: Vec<i64> = cs.iter().map(|c| c.as_int().unwrap()).collect();
            return Some(Ty::int_range(*is.iter().min()?, *is.iter().max()?));
        }
        if cs.iter().all(|c| matches!(c, Value::Bool(_))) {
            return Some(Ty::Bool);
        }
        if seq && cs.iter().all(|c| matches!(c, Value::Seq(_, _))) {
            let elems: Vec<Value> = cs
                .iter()
                .flat_map(|c| {
                    if let Value::Seq(x, _) = c {
                        x.to_vec()
                    } else {
                        vec![]
                    }
                })
                .collect();
            let cap = cs
                .iter()
                .map(|c| if let Value::Seq(x, _) = c { x.len() } else { 0 })
                .max()?;
            // no element yet: an element type the first one stored replaces
            let elem = if elems.is_empty() {
                Ty::Enum(Rc::new(Univ::new(vec![])))
            } else {
                Self::const_ty(&elems, false)?
            };
            return Some(Ty::Seq {
                elem: Box::new(elem),
                cap: Some(cap),
                cap_c: false,
            });
        }
        if cs.iter().all(|c| matches!(c, Value::Set(_))) {
            let mut all: Vec<Value> = cs.iter().flat_map(|c| c.elems().unwrap()).collect();
            all.sort();
            all.dedup();
            return Some(Ty::Set(Rc::new(Univ::new(all))));
        }
        let list = Value::canonical_members(cs.to_vec()).ok()?;
        Some(Ty::Enum(Rc::new(Univ::new(list))))
    }

    /// The type of a loop value that held `a` and now may also hold `v`; with `widen`, an
    /// integer that grew takes TLC's whole 32-bit range and a sequence that grew the most
    /// elements its word holds, so the types settle
    fn lt_join(&self, a: &Lt, v: &V, seq: bool, widen: bool) -> Option<Lt> {
        let b = self.lt_of(v, seq)?;
        let j = match (a, &b) {
            (Lt::C(x), Lt::C(y)) if x == y => return Some(a.clone()),
            (Lt::C(x), Lt::C(y)) => Self::const_ty(&[x.clone(), y.clone()], seq)?,
            (Lt::C(x), Lt::T(t)) | (Lt::T(t), Lt::C(x)) => self.join_const(t, x, seq)?,
            (Lt::T(s), Lt::T(t)) => self.join_tys(s, t)?,
        };
        if Lt::T(j.clone()) == *a {
            return Some(a.clone());
        }
        let j = if widen { Self::widen_ty(&j) } else { j };
        Some(Lt::T(j))
    }

    fn join_const(&self, t: &Ty, x: &Value, seq: bool) -> Option<Ty> {
        if self.encode_const(t, x).is_ok() {
            return Some(t.clone());
        }
        match t {
            Ty::Enum(u) => {
                let Value::Set(list) = self
                    .order
                    .tracker
                    .stage_set(u.list.iter().cloned().chain([x.clone()]).collect())
                else {
                    return None;
                };
                Some(Ty::Enum(Rc::new(Univ::new(list.to_vec()))))
            }
            _ => self.join_tys(t, &Self::const_ty(std::slice::from_ref(x), seq)?),
        }
    }

    /// `ty_join`, with bitsets over the union of their universes, and an empty sequence's
    /// placeholder element taking the other side's element type
    fn join_tys(&self, s: &Ty, t: &Ty) -> Option<Ty> {
        match (s, t) {
            (Ty::Set(u), Ty::Set(w)) => {
                let list =
                    Value::canonical_members(u.list.iter().chain(&w.list).cloned().collect())
                        .ok()?;
                Some(Ty::Set(Rc::new(Univ::new(list))))
            }
            (
                Ty::Seq {
                    elem: x,
                    cap: Some(c),
                    ..
                },
                Ty::Seq {
                    elem: y,
                    cap: Some(d),
                    ..
                },
            ) if matches!(&**x, Ty::Enum(u) if u.is_empty())
                || matches!(&**y, Ty::Enum(u) if u.is_empty()) =>
            {
                let elem = if matches!(&**x, Ty::Enum(u) if u.is_empty()) {
                    y
                } else {
                    x
                };
                Some(Ty::Seq {
                    elem: elem.clone(),
                    cap: Some(*c.max(d)),
                    cap_c: false,
                })
            }
            _ => self.ty_join(s, t),
        }
    }

    fn widen_ty(t: &Ty) -> Ty {
        match t {
            Ty::Int { .. } => Ty::int_range(i32::MIN as i64, i32::MAX as i64),
            Ty::Seq { elem, cap, .. } => {
                // the longest sequence of these elements a word holds, or two words once one
                // word is too few
                let fits = |cap: usize, room: u32| {
                    (Ty::Seq {
                        elem: elem.clone(),
                        cap: Some(cap),
                        cap_c: false,
                    })
                    .width()
                    .is_ok_and(|b| b <= room)
                };
                let longest = |room: u32| {
                    let mut c = 1;
                    while fits(c + 1, room) && c < 1024 {
                        c += 1;
                    }
                    c
                };
                let now = cap.unwrap_or(0);
                let one = longest(64);
                let cap = if now < one {
                    one
                } else {
                    longest(128).max(now)
                };
                Ty::Seq {
                    elem: elem.clone(),
                    cap: Some(cap),
                    cap_c: false,
                }
            }
            Ty::Rec(fs) => Ty::Rec(
                fs.iter()
                    .map(|(n, t)| (n.clone(), Self::widen_ty(t)))
                    .collect(),
            ),
            Ty::Fun(kv) => Ty::Fun(
                kv.iter()
                    .map(|(k, t)| (k.clone(), Self::widen_ty(t)))
                    .collect(),
            ),
            t => t.clone(),
        }
    }
}

/// The definitions on a cycle of two or more definitions that call each other: the
/// strongly connected components (Kosaraju) of the graph of names each body mentions
fn cycles(defs: &HashMap<String, &Def>) -> HashSet<String> {
    fn mentions<'d>(a: &'d Ast, defs: &HashMap<String, &Def>, out: &mut Vec<&'d str>) {
        if let Ast::Ident(x) | Ast::Apply(x, _) = a
            && defs.contains_key(x.as_str())
        {
            out.push(x);
        }
        for c in warpspec_syntax::lower::children(a) {
            mentions(c, defs, out);
        }
    }
    let mut names: Vec<&str> = defs.keys().map(String::as_str).collect();
    names.sort_unstable();
    let ix: HashMap<&str, usize> = names.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let mut out = vec![Vec::new(); names.len()];
    let mut back = vec![Vec::new(); names.len()];
    for (i, n) in names.iter().enumerate() {
        let mut ms = Vec::new();
        mentions(&defs[*n].body, defs, &mut ms);
        for m in ms {
            let j = ix[m];
            if j != i {
                out[i].push(j);
                back[j].push(i);
            }
        }
    }
    // the finish order of a depth-first search, kept iterative since a chain of
    // definitions can run deeper than the stack
    let mut seen = vec![false; names.len()];
    let mut order = Vec::with_capacity(names.len());
    for s in 0..names.len() {
        if seen[s] {
            continue;
        }
        seen[s] = true;
        let mut stack = vec![(s, 0)];
        while let Some((v, k)) = stack.pop() {
            if let Some(&w) = out[v].get(k) {
                stack.push((v, k + 1));
                if !seen[w] {
                    seen[w] = true;
                    stack.push((w, 0));
                }
            } else {
                order.push(v);
            }
        }
    }
    let mut comp = vec![usize::MAX; names.len()];
    let mut size = Vec::new();
    for &s in order.iter().rev() {
        if comp[s] != usize::MAX {
            continue;
        }
        let c = size.len();
        size.push(0);
        comp[s] = c;
        let mut stack = vec![s];
        while let Some(v) = stack.pop() {
            size[c] += 1;
            for &w in &back[v] {
                if comp[w] == usize::MAX {
                    comp[w] = c;
                    stack.push(w);
                }
            }
        }
    }
    names
        .iter()
        .enumerate()
        .filter(|&(i, _)| size[comp[i]] > 1)
        .map(|(_, &n)| n.to_string())
        .collect()
}
