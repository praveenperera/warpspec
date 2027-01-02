//! TLCExt's operators that control how their arguments are evaluated: `AssertError`,
//! `TLCCache` and `PickSuccessor`

use std::collections::HashSet;

use warpspec_sema::hir::{Expr, ExprKind, Literal, OpDef};

use crate::error::{Fault, R};
use crate::eval::{Binding, CacheKey, Ctx, Env, Machine, St, lookup};
use crate::level::{self, Level, LevelSemantics, Outer};
use crate::reach::{self, ScopedUse};
use crate::value::Value;

impl<'p> Machine<'p> {
    /// `TLCExt!AssertError(err, exp)`: TLC requires `err` to be a string literal at the call
    /// site (rejecting computed strings before evaluating `exp`), and returns `TRUE` iff
    /// evaluating `exp` raises a TLC evaluation/module/assert error whose message equals `err`.
    pub(super) fn assert_error(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let want = match &args[0].kind {
            ExprKind::Lit(Literal::Str(s)) => self.prog.atom(*s),
            _ => {
                return Err(Fault::eval(
                    "In computing AssertError, a non-string literal expression was used as the err of an AssertError(err, exp).",
                ));
            }
        };
        match self.eval(&args[1], env, cx) {
            Ok(_) => Ok(Value::FALSE),
            Err(
                Fault::Eval(m)
                | Fault::Method(m)
                | Fault::Sourced(m)
                | Fault::Undefined(m)
                | Fault::Module(m)
                | Fault::Arithmetic(_, m)
                | Fault::EmptySequence(m)
                | Fault::Overflow(m)
                | Fault::Assert(m),
            ) => {
                if m == want.as_str() {
                    return Ok(Value::TRUE);
                }
                // not every error the interpreter raises is worded as TLC's, so one that
                // differs from `want` may still be TLC's `want`, which makes it TRUE
                Err(Fault::unsupported(format!(
                    "TLCExt!AssertError over an error the interpreter words as \"{m}\", \
                     which TLC may word as the expected \"{}\"",
                    want.as_str()
                )))
            }
            Err(u) => Err(u),
        }
    }

    /// `TLCExt!TLCCache(expr, delay)`: dispatches on the SANY lexical level of `expr` as TLC does:
    /// - action/temporal level: evaluates `expr` directly without evaluating `delay` or caching;
    /// - constant level: evaluates `delay` in the caller's full context `cx` and caches across
    ///   states, admitting and charging map growth against the memory gate;
    /// - state level: evaluates `delay` against the current state only (rejecting `x'`), then
    ///   evaluates `expr` twice without caching, matching default BFS TLC (`TLCStateMut.setCached`
    ///   returns `null`, causing `Tool.java` to fall back to `TLCCache(e, d) == e`).
    pub(super) fn tlc_cache(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if expr_reaches_cfg_replace(&args[0], env, self.prog.hir.ops.defs()) {
            return Err(Fault::unsupported(
                "TLCExt!TLCCache over an expression referencing a cfg-replaced operator, whose pre-replacement SANY level differs",
            ));
        }
        let key_expr = args[0].id();
        // SANY's level of the expression as written: the definition's parameters and bound
        // names are constants, whatever this run bound them to (`SemanticNode.getLevel`)
        let expr_lvl = *self
            .tlc_cache
            .levels
            .borrow_mut()
            .entry(key_expr)
            .or_insert_with(|| {
                level::expr_level(
                    self.prog.hir.ops.defs(),
                    &args[0],
                    env,
                    LevelSemantics::SanyLexical,
                    Outer::Formal,
                )
            });
        if expr_lvl >= Level::Action {
            return self.eval(&args[0], env, cx);
        }
        if expr_lvl == Level::Constant {
            let closure = self.eval(&args[1], env, cx)?.normalized(self.budget())?;
            return self.once_per_run(CacheKey::Closure(key_expr, closure), || {
                self.eval(&args[0], env, cx)
            });
        }
        // State-level: TLC evaluates the closure against the current state only (no next state),
        // then calls `s0.setCached(key, tool.eval(expr, ...))` which returns `null` on default
        // BFS `TLCStateMut`, causing `Tool.java` to fall back and evaluate `expr` a second time.
        let state_cx = Ctx {
            cur: cx.cur,
            next: St::None,
            primed: false,
            control: cx.control,
        };
        let _closure = self
            .eval(&args[1], env, &state_cx)?
            .normalized(self.budget())?;
        let _first = self.eval(&args[0], env, cx)?;
        self.eval(&args[0], env, cx)
    }

    /// `TLCExt!PickSuccessor(exp)`: mirrors `TLCExt.pickSuccessor`:
    /// - inside `ENABLED`, TLC's `TLCStateFun.fingerPrint()` fails before evaluating `exp`;
    /// - with any unassigned variable in `s1` (when `vars` is non-empty), `TLCStateMut.fingerPrint()`
    ///   fails before evaluating `exp`;
    /// - for a complete successor `s1`, fingerprints `s1` (marking lazy filters listed) and
    ///   returns `TRUE` immediately if already seen; otherwise evaluates `exp` and returns
    ///   `TRUE` if `exp` holds or refuses interactive prompting if `FALSE`.
    pub(super) fn pick_successor(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if matches!(cx.cur, St::None) {
            return Err(Fault::eval(
                "PickSuccessor cannot be evaluated outside a state",
            ));
        }
        if cx.control.is_enabled() {
            return Err(Fault::eval(
                "TLCStateFun.fingerPrint: PickSuccessor cannot fingerprint an ENABLED witness state",
            ));
        }
        let next_vals = if self.prog.hir.vars.is_empty() {
            Vec::new()
        } else {
            self.complete_state(cx.next).ok_or_else(|| {
                Fault::eval("PickSuccessor: successor state is not completely specified")
            })?
        };
        if self.prog.plan.view.is_some() || self.prog.plan.symmetry.is_some() {
            return Err(Fault::unsupported(
                "TLCExt!PickSuccessor with VIEW or SYMMETRY",
            ));
        }
        // TLC calls `s1.fingerPrint()` before checking `theFPSet.contains(...)`, which
        // caches lazy filter enumerations inside `s1` only when PickSuccessor actually runs.
        for v in &next_vals {
            crate::value::fingerprinted(v)?;
        }
        // an ALIAS reads the fingerprint set the search left, where a pruned successor is not
        if self.seen_states.borrow().contains(&next_vals) {
            return Ok(Value::TRUE);
        }
        let guard = self.bool(&args[0], env, cx)?;
        if guard {
            return Ok(Value::TRUE);
        }
        Err(Fault::unsupported(
            "PickSuccessor with a FALSE guard requires interactive successor selection",
        ))
    }
}

/// Whether `e` transitively references any global or local LET operator whose body resolved
/// a cfg replacement/override (so TLC's pre-replacement SANY level can differ).
fn expr_reaches_cfg_replace<'p>(e: &'p Expr, env: &Env<'p>, ops: &[OpDef]) -> bool {
    let any_op = ops.iter().any(|op| op.uses_cfg_replace);
    if !any_op && env.is_none() {
        return false;
    }
    let globals = reach::least(ops.len(), |i, hit| {
        any_op && (ops[i].uses_cfg_replace || reach::reaches_expr(&ops[i].body, hit, |_| false))
    });

    // One existential query needs only one visit per binding. Its frame fixes
    // every outer reference, and a back edge cannot add a new path to a hit.
    fn replaced<'p>(
        e: &'p Expr,
        env: &Env<'p>,
        inner: u32,
        globals: &[bool],
        seen: &mut HashSet<*const Binding<'p>>,
    ) -> bool {
        reach::any_use(e, inner, &mut |usage| match usage {
            ScopedUse::Global(id) => globals[id.index()],
            ScopedUse::Definition(d) => d.uses_cfg_replace,
            ScopedUse::Builtin(_) => false,
            ScopedUse::Outer(slot) => {
                let (binding, frame) = lookup(env, slot);
                let Binding::Let(d, ..) = binding else {
                    return false;
                };
                d.uses_cfg_replace
                    || seen.insert(std::ptr::from_ref(binding))
                        && replaced(
                            &d.body,
                            &Some(frame.clone()),
                            u32::from(!d.params.is_empty()),
                            globals,
                            seen,
                        )
            }
        })
    }
    replaced(e, env, 0, &globals, &mut HashSet::new())
}
