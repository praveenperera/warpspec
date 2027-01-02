//! Variables Init fixes and no step changes, and expressions closed over constants

use std::collections::HashSet;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpId, PathEl};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::{CanonValue, Node};

/// Set/function shape properties inspected directly from action-captured canonical values
#[derive(Clone, Copy, Debug)]
pub(crate) struct ConstProps {
    /// Contains no sets at any depth (every set inside is vacuously a `SetEnumValue`)
    pub(super) enum_sets: bool,
    /// Contains no sets and no functions/sequences at any depth (scalars only)
    pub(super) listed: bool,
    /// Contains no empty functions at any depth (so `toRcd()` provenance cannot be lost)
    pub(super) non_interval: bool,
}

impl ConstProps {
    pub(super) fn of(vals: &[&CanonValue]) -> Self {
        let mut out = Self {
            enum_sets: true,
            listed: true,
            non_interval: true,
        };
        for v in vals {
            let p = Self::of_value(v);
            out.enum_sets &= p.enum_sets;
            out.listed &= p.listed;
            out.non_interval &= p.non_interval;
        }
        out
    }

    pub(super) fn of_value(v: &CanonValue) -> Self {
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => Self {
                enum_sets: true,
                listed: true,
                non_interval: true,
            },
            Node::Set(xs) | Node::Unsorted(xs) => Self {
                enum_sets: false,
                listed: false,
                non_interval: xs.iter().all(|x| Self::of_value(x).non_interval),
            },
            Node::Unlisted(_) => Self {
                enum_sets: false,
                listed: false,
                non_interval: false,
            },
            Node::Seq(xs) => Self {
                enum_sets: xs.iter().all(|x| Self::of_value(x).enum_sets),
                listed: false,
                non_interval: !xs.is_empty() && xs.iter().all(|x| Self::of_value(x).non_interval),
            },
            Node::Rec(fs) => Self {
                enum_sets: fs.iter().all(|(_, x)| Self::of_value(x).enum_sets),
                // canonical fields alone do not identify the constructor
                listed: false,
                non_interval: fs.iter().all(|(_, x)| Self::of_value(x).non_interval),
            },
            Node::Fun(kv) => Self {
                enum_sets: kv
                    .iter()
                    .all(|(k, x)| Self::of_value(k).enum_sets && Self::of_value(x).enum_sets),
                listed: false,
                non_interval: !kv.is_empty()
                    && kv.iter().all(|(k, x)| {
                        Self::of_value(k).non_interval && Self::of_value(x).non_interval
                    }),
            },
        }
    }
}

/// Records top-level unconditional `v = rhs` Init bindings for frozen variables when `rhs`
/// reads no state variables or local slots
pub(super) fn collect_top_init_eqs<'a>(
    input: &'a CompilerInput<'a>,
    e: &'a Expr,
    frozen: &[bool],
    init_site_counts: &[usize],
    seen_ops: &mut [bool],
    out: &mut [Option<&'a Expr>],
) {
    match &e.kind {
        ExprKind::Label(x) => {
            collect_top_init_eqs(input, x, frozen, init_site_counts, seen_ops, out);
        }
        ExprKind::And(xs) => {
            for x in xs {
                collect_top_init_eqs(input, x, frozen, init_site_counts, seen_ops, out);
            }
        }
        ExprKind::Call(op, args) if args.is_empty() && !seen_ops[op.index()] => {
            let def = &input.program.ops[*op];
            if !def.recursive && !def.rec_fn && def.params.is_empty() {
                seen_ops[op.index()] = true;
                collect_top_init_eqs(input, &def.body, frozen, init_site_counts, seen_ops, out);
            }
        }
        ExprKind::Eq(l, r) => {
            if let ExprKind::Var(v) = l.kind
                && frozen.get(v.index()).copied().unwrap_or(false)
                && init_site_counts.get(v.index()).copied().unwrap_or(0) == 1
                && is_closed_const_expr(input, r, 0)
                && !has_fingerprint_mutated_lazy_form(input, r)
            {
                out[v.index()] = Some(r);
            }
        }
        _ => {}
    }
}

/// Whether `e` contains a `SetFilter`, `Intersect`, or `SetMinus`: TLC's state fingerprinting
/// normalizes a `SetPredValue` in place unless `VIEW` omits the variable, and compiled search
/// declines stored lazy `\cap`/`\` sets rather than replaying their deferred errors
fn has_fingerprint_mutated_lazy_form(input: &CompilerInput<'_>, e: &Expr) -> bool {
    let mut seen = HashSet::new();
    lazy_state_walk(input, e, &mut seen)
}

fn lazy_state_walk(input: &CompilerInput<'_>, e: &Expr, seen: &mut HashSet<OpId>) -> bool {
    match &e.kind {
        ExprKind::SetFilter(..)
        | ExprKind::Builtin(BuiltinId::Intersect | BuiltinId::SetMinus, _) => true,
        ExprKind::Call(op, args) => {
            if args.iter().any(|a| lazy_state_walk(input, a, seen)) {
                return true;
            }
            if !seen.insert(*op) {
                return false;
            }
            lazy_state_walk(input, &input.program.ops[*op].body, seen)
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| {
                if !found && lazy_state_walk(input, c, seen) {
                    found = true;
                }
            });
            found
        }
    }
}

/// Whether `e` reads no state variable and no free local slot outside its own binders
fn is_closed_const_expr(input: &CompilerInput<'_>, e: &Expr, local_depth: u32) -> bool {
    let mut seen = HashSet::new();
    closed_walk(input, e, local_depth, &mut seen)
}

fn closed_walk(
    input: &CompilerInput<'_>,
    e: &Expr,
    local_depth: u32,
    seen: &mut HashSet<OpId>,
) -> bool {
    match &e.kind {
        ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => false,
        ExprKind::Local(slot) => slot.depth < local_depth,
        ExprKind::CallLocal(slot, args) => {
            slot.depth < local_depth
                && args
                    .iter()
                    .all(|a| closed_walk(input, a, local_depth, seen))
        }
        ExprKind::Call(op, args) => {
            let args_ok = args
                .iter()
                .all(|a| closed_walk(input, a, local_depth, seen));
            if !args_ok {
                return false;
            }
            if !seen.insert(*op) {
                return true;
            }
            let def = &input.program.ops[*op];
            let body_depth = u32::from(!def.params.is_empty());
            closed_walk(input, &def.body, body_depth, seen)
        }
        ExprKind::OpRef(op) => {
            if !seen.insert(*op) {
                return true;
            }
            let def = &input.program.ops[*op];
            let body_depth = u32::from(!def.params.is_empty());
            closed_walk(input, &def.body, body_depth, seen)
        }
        ExprKind::Let(g, body) => {
            let inner = local_depth + 1;
            let defs_ok = g.defs.iter().all(|d| {
                let d_depth = inner + u32::from(!d.params.is_empty());
                closed_walk(input, &d.body, d_depth, seen)
            });
            defs_ok && closed_walk(input, body, inner, seen)
        }
        ExprKind::Quant(_, binds, body)
        | ExprKind::SetMap(body, binds)
        | ExprKind::FuncCons(binds, body) => {
            let sets_ok = binds
                .iter()
                .all(|b| closed_walk(input, &b.set, local_depth, seen));
            sets_ok && closed_walk(input, body, local_depth + binds.len() as u32, seen)
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            closed_walk(input, &b.set, local_depth, seen)
                && closed_walk(input, body, local_depth + 1, seen)
        }
        ExprKind::Lambda(l) => closed_walk(input, &l.body, local_depth + 1, seen),
        ExprKind::Except(f, ups) => {
            closed_walk(input, f, local_depth, seen)
                && ups.iter().all(|(path, x)| {
                    path.iter().all(|el| match el {
                        PathEl::Field(_) => true,
                        PathEl::Idx(ix) => {
                            ix.iter().all(|i| closed_walk(input, i, local_depth, seen))
                        }
                    }) && closed_walk(input, x, local_depth + 1, seen)
                })
        }
        _ => {
            let mut ok = true;
            e.each_child(&mut |c| {
                if ok {
                    ok = closed_walk(input, c, local_depth, seen);
                }
            });
            ok
        }
    }
}
