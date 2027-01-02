//! Reachability analyses over resolved operators for effects, volatility, state reads, string
//! interning, and random draws

use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative, OpDef, OpId, VarId};
use warpspec_syntax::lower::{self, Module};

use crate::reach::{ActiveCode, callee, mentions, ops_reach};
pub(super) use crate::reach::{ops_reaching_expr, reaches_expr};
use crate::value::Interner;

/// Whether `e` calls or references global operator `target` directly
pub(super) fn expr_calls_op(e: &Expr, target: OpId) -> bool {
    mentions(e, |node| callee(node) == Some(target))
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

/// Whether computing each operator once more may show: it reaches an effect [`op_effects`] finds
/// other than an environment read, or a file read unless code that runs may write a file or start
/// a process
pub(super) fn op_repeat_shows(
    active: &ActiveCode<'_>,
    seeded: bool,
    makes_strings: &[bool],
) -> Vec<bool> {
    let ops = active.ops();
    let changes_files = active.bodies().any(|e| {
        mentions(
            e,
            |node| matches!(&node.kind, ExprKind::Builtin(bi, _) if is_writer_bi(bi)),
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

/// Whether `bi` may write a file or start a process
pub(super) fn is_writer_bi(bi: &BuiltinId) -> bool {
    matches!(bi, BuiltinId::Java(j) if j.id().changes_files())
}

/// Which definitions may reach an operation the interpreter cannot evaluate
pub(super) fn op_unevaluated(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching_expr(ops, |e| matches!(e.kind, ExprKind::Unsupported(_)))
}

/// The names of `modules` whose evaluation may reach a builtin `leaf` picks or a name nothing
/// loaded defines, before any occurrence is bound: each name stands for every definition of it,
/// and for the definitions in `replaced` the cfg puts in its place. TLC computes some of what a
/// `library` module defines in Java
pub(super) fn names_reaching<'m>(
    modules: &'m [Module],
    library: &HashSet<String>,
    replaced: &HashMap<String, Vec<String>>,
    leaf: impl Fn(&BuiltinId) -> bool,
) -> HashSet<&'m str> {
    let declared: HashSet<&str> = modules
        .iter()
        .flat_map(|m| m.constants.iter().chain(&m.variables))
        .map(String::as_str)
        .collect();
    let mut reads: HashMap<&str, HashSet<String>> = HashMap::new();
    let mut found: HashSet<&str> = HashSet::new();
    for (m, d) in modules
        .iter()
        .flat_map(|m| m.defs.iter().map(move |d| (m, d)))
    {
        let (module, name) = warpspec_sema::scoped::written_as(m, d);
        match JavaNative::of(&module, &name).filter(|_| library.contains(&module)) {
            Some((java, _)) => {
                reads.entry(&d.name).or_default();
                if leaf(&BuiltinId::Java(java)) {
                    found.insert(&d.name);
                }
            }
            None => reads
                .entry(&d.name)
                .or_default()
                .extend(lower::free_names_of(d)),
        }
    }
    let shows = |n: &str| {
        !reads.contains_key(n)
            && !declared.contains(n)
            && match super::bindings::builtin(warpspec_sema::resolve::unqualified(n)) {
                Some((bi, _)) => leaf(&bi),
                None => !super::is_symbol(n),
            }
    };
    let with_replaced = |n: &String, hit: &dyn Fn(&str) -> bool| {
        hit(n) || (replaced.get(n).into_iter().flatten()).any(|by| hit(by))
    };
    found.extend(
        (reads.iter())
            .filter(|(_, ns)| ns.iter().any(|n| with_replaced(n, &shows)))
            .map(|(&d, _)| d),
    );
    loop {
        let reached: Vec<&str> = (reads.iter())
            .filter(|(d, _)| !found.contains(*d))
            .filter(|(_, ns)| (ns.iter()).any(|n| with_replaced(n, &|n| found.contains(n))))
            .map(|(&d, _)| d)
            .collect();
        if reached.is_empty() {
            return found;
        }
        found.extend(reached);
    }
}

/// Operators evaluated at each use even when their arguments are constant
pub(super) fn op_volatile(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching(ops, |bi| bi.effect_source().is_some_and(|id| id.per_use()))
}

fn direct_effect(e: &Expr) -> bool {
    match e.kind {
        ExprKind::Enabled(_) | ExprKind::Temporal(..) | ExprKind::Unsupported(_) => true,
        ExprKind::Builtin(bi, _) => bi.impure(),
        _ => false,
    }
}

/// Includes effects reached through operators when TLC prints a rejected function
pub(crate) fn diagnostic_has_effects(e: &Expr, ops: &[OpDef]) -> bool {
    reaches_effect(e, &op_effectful(ops))
}

fn reaches_effect(e: &Expr, effectful: &[bool]) -> bool {
    // A local call is conservative at the substitution site only.
    mentions(e, |node| {
        direct_effect(node)
            || matches!(node.kind, ExprKind::CallLocal(..))
            || callee(node).is_some_and(|id| effectful.get(id.index()) == Some(&true))
    })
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
    ops_reaching_expr(ops, direct_effect)
}

/// Which state variables each operator reads (transitively through calls).
pub(super) fn op_read_vars(ops: &[OpDef]) -> Vec<BTreeSet<VarId>> {
    ops_reach(ops, |e| match e.kind {
        ExprKind::Var(v) | ExprKind::Primed(v) => BTreeSet::from([v]),
        _ => BTreeSet::new(),
    })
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
    matches!(bi, BuiltinId::RandomElement) || is_random_subset(bi)
}

pub(super) fn is_random_subset(bi: &BuiltinId) -> bool {
    matches!(
        bi,
        BuiltinId::Java(
            JavaNative::RandomSubset | JavaNative::RandomSetOfSubsets | JavaNative::RandomSubsetSet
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
