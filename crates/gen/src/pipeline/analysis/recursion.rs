//! How each recursive component of the call graph is compiled, read from the resolved
//! program's structure and startup's values
//!
//! A cycle is accepted only with a proven termination measure that decreases on every
//! recursive edge; the rest is [`RecursionKind::Unsupported`], which the analysis declines.
//! Closed or constant arguments alone are no measure (`F(n) == IF n = 0 THEN 0 ELSE F(n-1)`
//! never ends from `F(-1)`), and neither is a finite domain alone (`f[n \in S] == f[n]`):
//!
//! - [`RecursionKind::FiniteDomain`]: a recursive function of one bound
//!   (`f[n \in S] == ...`) whose domain startup computed and admitted, or a constant
//!   definition's closed domain proven an exact finite set, and every one of whose
//!   applications to itself passes `n - k` for a literal `k >= 1`: each call's argument is a
//!   smaller integer that must still be in the finite domain, so the calls end
//! - [`RecursionKind::LoopFoldable`]: one operator calling itself only in tail position, every
//!   call shrinking the same parameter on one well-founded measure (`Tail(s)`,
//!   `S \ {CHOOSE x \in S : P}`, or `n - k` where a guard bounds `n` below), so the call
//!   lowers to a loop that ends where TLC's recursion ends

use std::collections::BTreeSet;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, LetGroup, Literal, LocalSlot, OpId};
use warpspec_sema::startup::CompilerInput;

use super::callgraph::{CallGraph, refs};
use super::rules::kept_domain;
use crate::pipeline::types::RecursionKind;

/// How the component `scc` is compiled
pub(crate) fn classify(
    input: &CompilerInput<'_>,
    graph: &CallGraph,
    scc: &[OpId],
) -> RecursionKind {
    if !graph.is_cycle(scc) {
        return RecursionKind::NonRecursive;
    }
    let ops = &input.program.ops;
    let [id] = scc else {
        return RecursionKind::Unsupported;
    };
    // a recursive function's cycle runs through its `f!app` helper alone, whose domain
    // owner `f` sits outside it
    if let Some(owner) = ops[*id].rec_dom_owner {
        return match finite_domain(input, owner) && ranked_by_decrement(input, *id) {
            true => RecursionKind::FiniteDomain,
            false => RecursionKind::Unsupported,
        };
    }
    if ops[*id].rec_fn {
        return RecursionKind::Unsupported;
    }
    match loop_foldable(input, *id) {
        true => RecursionKind::LoopFoldable,
        false => RecursionKind::Unsupported,
    }
}

/// Whether every self-application in the body of the one-argument `f!app` helper `app`
/// passes its argument less a literal at least one, through any LET alias of it
fn ranked_by_decrement(input: &CompilerInput<'_>, app: OpId) -> bool {
    let op = &input.program.ops[app];
    let Some(owner) = op.rec_dom_owner else {
        return false;
    };
    // a function of several bounds takes a tuple, which no integer measure ranks
    let single = matches!(&input.program.ops[owner].body.kind,
        ExprKind::FuncCons(binds, _) if matches!(binds.as_slice(), [b] if b.n == 1 && !b.tuple));
    if !single || op.params != [0] {
        return false;
    }
    let aliases = vec![LocalSlot { depth: 0, idx: 0 }];
    decrements(app, &op.body, &aliases)
}

/// Whether every reference to `app` in `e` is a call on an alias of its argument less a
/// literal at least one, where `aliases` are the slots that hold the argument
fn decrements(app: OpId, e: &Expr, aliases: &[LocalSlot]) -> bool {
    let deeper = |extra: u32| -> Vec<LocalSlot> {
        aliases
            .iter()
            .map(|s| LocalSlot {
                depth: s.depth + extra,
                idx: s.idx,
            })
            .collect()
    };
    match &e.kind {
        ExprKind::Call(id, args) if *id == app => match args.as_slice() {
            [a] => match &a.kind {
                ExprKind::Builtin(BuiltinId::Minus, xs) => match xs.as_slice() {
                    [n, k] => {
                        matches!(n.kind, ExprKind::Local(s) if aliases.contains(&s))
                            && lit_int(k).is_some_and(|k| k >= 1)
                    }
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        },
        ExprKind::OpRef(id) if *id == app => false,
        ExprKind::Let(g, body) => {
            let mut inner = deeper(1);
            for (idx, d) in g.defs.iter().enumerate() {
                if !d.params.is_empty() {
                    if !decrements(app, &d.body, &deeper(2)) {
                        return false;
                    }
                    continue;
                }
                if !decrements(app, &d.body, &inner) {
                    return false;
                }
                if matches!(d.body.kind, ExprKind::Local(s) if inner.contains(&s)) {
                    inner.push(LocalSlot {
                        depth: 0,
                        idx: idx as u32,
                    });
                }
            }
            decrements(app, body, &inner)
        }
        // any other binder hides the argument behind a frame the measure does not follow
        ExprKind::Quant(..)
        | ExprKind::Choose(..)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncCons(..)
        | ExprKind::Lambda(_)
        | ExprKind::Except(..) => {
            let mut out = BTreeSet::new();
            refs(e, &mut out);
            !out.contains(&app)
        }
        _ => {
            let mut ok = true;
            e.each_child(&mut |c| ok = ok && decrements(app, c, aliases));
            ok
        }
    }
}

/// A fact a guard establishes on the path to a call: the condition, whether it held, and how
/// many frames deep the operator's parameters were where it was stated
struct Fact<'p> {
    cond: &'p Expr,
    held: bool,
    depth: u32,
}

/// How the self-calls of an operator's body sit
#[derive(Default)]
struct Tail {
    /// Every self-call is in tail position
    ok: bool,
    /// The parameters every self-call so far shrinks, none before the first
    measures: Option<BTreeSet<u32>>,
    /// Self-calls found
    calls: u32,
    /// A path ends without calling itself
    exits: bool,
}

fn loop_foldable(input: &CompilerInput<'_>, id: OpId) -> bool {
    let op = &input.program.ops[id];
    if op.params.is_empty() || op.params.iter().any(|&a| a > 0) {
        return false;
    }
    let mut t = Tail {
        ok: true,
        ..Tail::default()
    };
    let mut facts = Vec::new();
    tail(id, &op.body, &mut Vec::new(), &mut facts, &mut t);
    t.ok && t.calls > 0 && t.exits && t.measures.is_some_and(|m| !m.is_empty())
}

fn calls_self(id: OpId, e: &Expr) -> bool {
    let mut out = BTreeSet::new();
    refs(e, &mut out);
    out.contains(&id)
}

fn tail<'p>(
    id: OpId,
    e: &'p Expr,
    frames: &mut Vec<&'p LetGroup>,
    facts: &mut Vec<Fact<'p>>,
    t: &mut Tail,
) {
    let depth = frames.len() as u32;
    match &e.kind {
        ExprKind::Label(x) => tail(id, x, frames, facts, t),
        ExprKind::And(xs) | ExprKind::Or(xs) => {
            let Some((last, prefix)) = xs.split_last() else {
                t.exits = true;
                return;
            };
            if prefix.iter().any(|x| calls_self(id, x)) {
                t.ok = false;
                return;
            }
            t.exits |= !prefix.is_empty();
            let before = facts.len();
            // an action visits later disjuncts even when an earlier one held
            if matches!(e.kind, ExprKind::And(_)) {
                facts.extend(prefix.iter().map(|cond| Fact {
                    cond,
                    held: true,
                    depth,
                }));
            }
            tail(id, last, frames, facts, t);
            facts.truncate(before);
        }
        ExprKind::If(c, a, b) => {
            if calls_self(id, c) {
                t.ok = false;
                return;
            }
            for (branch, held) in [(a, true), (b, false)] {
                facts.push(Fact {
                    cond: c,
                    held,
                    depth,
                });
                tail(id, branch, frames, facts, t);
                facts.pop();
            }
        }
        ExprKind::Case(arms, other) => {
            for (p, x) in arms {
                if calls_self(id, p) {
                    t.ok = false;
                    return;
                }
                facts.push(Fact {
                    cond: p,
                    held: true,
                    depth,
                });
                tail(id, x, frames, facts, t);
                facts.pop();
            }
            match other {
                Some(o) => tail(id, o, frames, facts, t),
                // no arm matching is TLC's error, a path that ends
                None => t.exits = true,
            }
        }
        ExprKind::Let(g, body) => {
            if g.defs.iter().any(|d| calls_self(id, &d.body)) {
                t.ok = false;
                return;
            }
            frames.push(g);
            tail(id, body, frames, facts, t);
            frames.pop();
        }
        ExprKind::Call(callee, args) if *callee == id => {
            t.calls += 1;
            let shrinks: BTreeSet<u32> = (0..args.len() as u32)
                .filter(|&i| {
                    shrinking(
                        &args[i as usize],
                        LocalSlot { depth, idx: i },
                        facts,
                        frames,
                    )
                })
                .collect();
            // one parameter must shrink on every call, or calls could trade off forever
            t.measures = Some(match t.measures.take() {
                None => shrinks,
                Some(m) => m.intersection(&shrinks).copied().collect(),
            });
            if args.iter().any(|a| calls_self(id, a)) {
                t.ok = false;
            }
        }
        _ => match calls_self(id, e) {
            true => t.ok = false,
            false => t.exits = true,
        },
    }
}

fn is_local(e: &Expr, p: LocalSlot) -> bool {
    matches!(e.kind, ExprKind::Local(s) if s == p)
}

fn lit_int(e: &Expr) -> Option<i64> {
    match e.kind {
        ExprKind::Lit(Literal::Int(i)) => Some(i),
        _ => None,
    }
}

/// Whether `a`, passed for parameter `p`, is strictly smaller than `p` on a well-founded
/// measure under `facts`
fn shrinking(a: &Expr, p: LocalSlot, facts: &[Fact<'_>], frames: &[&LetGroup]) -> bool {
    match &a.kind {
        ExprKind::Builtin(BuiltinId::Tail, xs) => matches!(xs.as_slice(), [s] if is_local(s, p)),
        ExprKind::Builtin(BuiltinId::SetMinus, xs) => match xs.as_slice() {
            [s, one] if is_local(s, p) => match &one.kind {
                ExprKind::SetEnum(ys) => matches!(
                    ys.as_slice(),
                    [y] if chosen_from(y, p, frames)
                ),
                _ => false,
            },
            _ => false,
        },
        ExprKind::Builtin(BuiltinId::Minus, xs) => match xs.as_slice() {
            [n, k] if is_local(n, p) && lit_int(k).is_some_and(|k| k >= 1) => {
                facts.iter().any(|f| bounds_below(f, p.idx))
            }
            _ => false,
        },
        _ => false,
    }
}

/// A successful CHOOSE removes a member of the very set being reduced, including
/// when a LET names it in an enclosing frame
fn chosen_from(y: &Expr, mut p: LocalSlot, frames: &[&LetGroup]) -> bool {
    let choice = if let ExprKind::Local(slot) = y.kind {
        let Some(frame) = frames.iter().rev().nth(slot.depth as usize) else {
            return false;
        };
        let Some(def) = frame.defs.get(slot.idx as usize) else {
            return false;
        };
        if !def.params.is_empty() {
            return false;
        }
        p.depth -= slot.depth;
        &def.body
    } else {
        y
    };
    matches!(&choice.kind, ExprKind::Choose(b, _) if !b.tuple && is_local(&b.set, p))
}

/// Whether a fact bounds the parameter `idx` below by a constant
fn bounds_below(f: &Fact<'_>, idx: u32) -> bool {
    let p = LocalSlot {
        depth: f.depth,
        idx,
    };
    let below = |c: &Expr, held: bool| match &c.kind {
        ExprKind::Builtin(op, xs) => match (xs.as_slice(), op, held) {
            ([x, k], BuiltinId::Gt | BuiltinId::Ge, true)
            | ([x, k], BuiltinId::Lt | BuiltinId::Le, false) => {
                is_local(x, p) && lit_int(k).is_some()
            }
            ([k, x], BuiltinId::Lt | BuiltinId::Le, true)
            | ([k, x], BuiltinId::Gt | BuiltinId::Ge, false) => {
                is_local(x, p) && lit_int(k).is_some()
            }
            _ => false,
        },
        _ => false,
    };
    match &f.cond.kind {
        ExprKind::And(xs) if f.held => xs.iter().any(|x| below(x, true)),
        ExprKind::Or(xs) if !f.held => xs.iter().any(|x| below(x, false)),
        ExprKind::Not(x) => below(x, !f.held),
        _ => below(f.cond, f.held),
    }
}

/// Whether the recursive function `id` ranges over one finite domain TLC keeps, which every
/// evaluation reads alike
fn finite_domain(input: &CompilerInput<'_>, id: OpId) -> bool {
    kept_domain(input, id).is_some()
}
