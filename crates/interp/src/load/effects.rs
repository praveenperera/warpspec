//! Reachability analyses over resolved operators for effects, volatility, state reads, string
//! interning, and random draws

use std::collections::BTreeSet;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative, OpDef, OpId, VarId};
use warpspec_syntax::lower;

use crate::value::Interner;

/// Whether `e` calls or references global operator `target` directly
pub(super) fn expr_calls_op(e: &Expr, target: OpId) -> bool {
    let mut hit = false;
    fn walk(e: &Expr, target: OpId, hit: &mut bool) {
        if *hit {
            return;
        }
        if matches!(&e.kind, ExprKind::Call(id, _) | ExprKind::OpRef(id) if *id == target) {
            *hit = true;
            return;
        }
        e.each_child(&mut |c| walk(c, target, hit));
    }
    walk(e, target, &mut hit);
    hit
}

/// Whether `bi` is an operator with an effect [`op_effects`] looks for
pub(super) fn is_effect_bi(bi: &BuiltinId) -> bool {
    bi.effect_source().is_some_and(|id| id.startup_eager())
}

/// Which operators may print, set TLC's registers, read or write a file, start a process or
/// make a model value when evaluated, directly or through an operator they call or pass on,
/// so a constant definition that prints through a helper is evaluated at startup as one that
/// prints directly
pub(super) fn op_effects(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching(ops, is_effect_bi)
}

/// Whether computing each operator once more may show, as TLC computes a cfg substitution
/// for each module extending the one declaring its constant: it reaches an effect
/// [`op_effects`] finds other than an environment read or a file read unless
/// the spec may write a file or start a process. TLC evaluates nothing but what its
/// definitions without parameters and the `assumes` reach, and the definitions the cfg names
/// are among them
pub(super) fn op_repeat_shows(
    ops: &[OpDef],
    assumes: &[(String, Expr)],
    seeded: bool,
    makes_strings: &[bool],
) -> Vec<bool> {
    let changes = ops_reaching(
        ops,
        |bi| matches!(bi, BuiltinId::Java(j) if j.id().changes_files()),
    );
    let changes_files = ops
        .iter()
        .zip(&changes)
        .any(|(op, &c)| c && op.params.is_empty())
        || assumes.iter().any(|(_, e)| {
            expr_reaches(
                e,
                &changes,
                |bi| matches!(bi, BuiltinId::Java(j) if j.id().changes_files()),
            )
        });
    let mut shows = ops_reaching(ops, |bi| match bi {
        // without -seed, TLC seeds RandomElement at random per run, so discarding an extra
        // draw for an extending module is unobservable unless it also makes strings whose
        // interning order would shift; under -seed an extra draw would shift later draws
        BuiltinId::RandomElement => seeded,
        _ => bi
            .effect_source()
            .is_some_and(|id| id.shows_when_repeated(changes_files)),
    });
    if !seeded {
        let draws = ops_reaching(ops, |bi| matches!(bi, BuiltinId::RandomElement));
        for ((s, &d), &st) in shows.iter_mut().zip(&draws).zip(makes_strings) {
            *s |= d && st;
        }
    }
    shows
}

/// Which definitions may reach an operation the interpreter cannot evaluate
pub(super) fn op_unevaluated(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching_expr(ops, |e| matches!(e.kind, ExprKind::Unsupported(_)))
}

/// Operators evaluated at each use even when their arguments are constant
pub(super) fn op_volatile(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching(ops, |bi| bi.effect_source().is_some_and(|id| id.per_use()))
}

fn direct_effect(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Enabled(_)
        | ExprKind::Temporal(..)
        | ExprKind::Unsupported(_)
        | ExprKind::CallLocal(..) => true,
        ExprKind::Builtin(bi, _) => bi.impure(),
        _ => false,
    }
}

/// Includes effects reached through operators when TLC prints a rejected function
pub(crate) fn diagnostic_has_effects(e: &Expr, ops: &[OpDef]) -> bool {
    reaches_effect(e, &op_effectful(ops))
}

fn reaches_effect(e: &Expr, effectful: &[bool]) -> bool {
    if direct_effect(e) {
        return true;
    }
    if let ExprKind::Call(id, _) | ExprKind::OpRef(id) = &e.kind
        && effectful.get(id.index()).copied().unwrap_or(false)
    {
        return true;
    }
    let mut hit = false;
    e.each_child(&mut |c| {
        if !hit && reaches_effect(c, effectful) {
            hit = true;
        }
    });
    hit
}

/// Only nullary substitutions share a LET cache. Refuse a cached substitution that
/// can reach an effect, register read, or local operator call with [`ExprKind::Unsupported`]:
/// TLC builds a separate `SubstInNode` per instantiated definition rather than sharing one
/// `LET` cache across `I!D` and `I!E`, so sharing an effectful substitution would diverge
pub(super) fn refuse_effectful_let_inst_subs(e: &mut Expr, effectful: &[bool]) {
    if let ExprKind::Let(g, _) = &mut e.kind {
        for d in &mut g.defs {
            if d.instance == lower::InstanceRole::Substitution
                && d.params.is_empty()
                && reaches_effect(&d.body, effectful)
            {
                d.body = Expr::unsupported("an effectful WITH substitution in a LET INSTANCE");
            }
        }
    }
    e.each_child_mut(&mut |c| refuse_effectful_let_inst_subs(c, effectful));
}

/// Which operators may do or read something beyond the states they are evaluated in, or
/// evaluate an ENABLED or a temporal formula, whose value depends on more than the
/// variables those states assign: an effect (`Print`, `TLCSet`, a Java operator that is not
/// pure), `TLCGet`, `RandomElement` or `JavaTime`, directly or through an operator they
/// call or pass on
pub(super) fn op_effectful(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching_expr(ops, |e| match &e.kind {
        ExprKind::Enabled(_) | ExprKind::Temporal(..) | ExprKind::Unsupported(_) => true,
        ExprKind::Builtin(bi, _) => bi.impure(),
        _ => false,
    })
}

/// Which state variables each operator reads (transitively through calls).
pub(super) fn op_read_vars(ops: &[OpDef]) -> Vec<BTreeSet<VarId>> {
    fn direct(e: &Expr, vars: &mut BTreeSet<VarId>, calls: &mut Vec<OpId>) {
        match &e.kind {
            ExprKind::Var(v) | ExprKind::Primed(v) => {
                vars.insert(*v);
            }
            ExprKind::Call(id, args) => {
                calls.push(*id);
                for a in args {
                    direct(a, vars, calls);
                }
            }
            ExprKind::OpRef(id) => calls.push(*id),
            _ => e.each_child(&mut |c| direct(c, vars, calls)),
        }
    }
    let mut vars: Vec<BTreeSet<VarId>> = vec![BTreeSet::new(); ops.len()];
    let mut calls: Vec<Vec<OpId>> = vec![Vec::new(); ops.len()];
    for (i, op) in ops.iter().enumerate() {
        direct(&op.body, &mut vars[i], &mut calls[i]);
    }
    loop {
        let mut changed = false;
        for i in 0..ops.len() {
            let mut add = Vec::new();
            for &callee in &calls[i] {
                for &v in &vars[callee.index()] {
                    if !vars[i].contains(&v) {
                        add.push(v);
                    }
                }
            }
            if !add.is_empty() {
                changed = true;
                vars[i].extend(add);
            }
        }
        if !changed {
            return vars;
        }
    }
}

/// Which operators may make a string when evaluated, as `\o` and `ToString` do, beyond those
/// `interner` holds from the parsed spec, which TLC interns, ranking it, as it makes it: TLC makes the strings of a constant
/// definition as it computes every one at startup, in their order, so a definition that
/// makes one is evaluated at startup too
pub(super) fn op_makes_strings(ops: &[OpDef], interner: &Interner) -> Vec<bool> {
    ops_reaching(ops, |bi| makes_strings_bi(bi, interner))
}

/// Whether `bi` may make a string ([`op_makes_strings`])
pub(super) fn makes_strings_bi(bi: &BuiltinId, interner: &Interner) -> bool {
    bi.may_make_string(|name| interner.get(name).is_some())
}

/// Whether `bi` draws at random
pub(super) fn is_draw_bi(bi: &BuiltinId) -> bool {
    matches!(
        bi,
        BuiltinId::RandomElement
            | BuiltinId::Java(
                JavaNative::RandomSubset
                    | JavaNative::RandomSetOfSubsets
                    | JavaNative::RandomSubsetSet
            )
    )
}

/// Which operators reach a builtin `leaf` picks when evaluated, directly or through an
/// operator they call or pass on
pub(super) fn ops_reaching(ops: &[OpDef], leaf: impl Fn(&BuiltinId) -> bool + Copy) -> Vec<bool> {
    ops_reaching_expr(
        ops,
        |e| matches!(&e.kind, ExprKind::Builtin(bi, _) if leaf(bi)),
    )
}

/// Which operators reach an expression `leaf` picks when evaluated, directly or through an
/// operator they call or pass on
pub(super) fn ops_reaching_expr(ops: &[OpDef], leaf: impl Fn(&Expr) -> bool + Copy) -> Vec<bool> {
    let mut hit = vec![false; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if !hit[i] && reaches_expr(&op.body, &hit, leaf) {
                hit[i] = true;
                changed = true;
            }
        }
        if !changed {
            return hit;
        }
    }
}

/// Whether `e` reaches a builtin `leaf` picks, or an operator `hit` marks
pub(super) fn expr_reaches(
    e: &Expr,
    hit: &[bool],
    leaf: impl Fn(&BuiltinId) -> bool + Copy,
) -> bool {
    reaches_expr(
        e,
        hit,
        |e| matches!(&e.kind, ExprKind::Builtin(bi, _) if leaf(bi)),
    )
}

/// Whether `e` reaches an expression `leaf` picks, or an operator `hit` marks
pub(super) fn reaches_expr(e: &Expr, hit: &[bool], leaf: impl Fn(&Expr) -> bool + Copy) -> bool {
    if leaf(e) {
        return true;
    }
    match &e.kind {
        ExprKind::Call(id, _) | ExprKind::OpRef(id) if hit[id.index()] => true,
        _ => {
            let mut any = false;
            e.each_child(&mut |c| any = any || reaches_expr(c, hit, leaf));
            any
        }
    }
}
