//! How often a body reads its parameters, and how many operands a definition is written with

use crate::hir::{BuiltinId, ChildScope, Expr, ExprKind, LetDef, LocalSlot};
use crate::overrides::OverrideEffect;
use warpspec_syntax::lower::{Ast, Def, InstanceRole};

/// How many operands SANY gives the outer operator the definition `d` is written with, or none
/// where its body is no operator application: a LET, a labeled expression, or a body an INSTANCE
/// substitutes in. TLC sizes a SYMMETRY by these (`Tool.getSymmetryPerms`), casting the body to an
/// application. A cfg value replaces a whole application, so only the source tells `P(1)` from
/// `P` after resolution
pub fn written_operands(d: &Def) -> Option<usize> {
    if d.instance == InstanceRole::SubstitutedCopy {
        return None;
    }
    Some(match &d.body {
        Ast::Let(..) | Ast::LetInstance(..) | Ast::Label(_) | Ast::Lambda(..) => return None,
        Ast::Num(_) | Ast::Str(_) => return None,
        Ast::Ident(_) | Ast::Bool(_) | Ast::At => 0,
        Ast::Apply(_, xs)
        | Ast::Intrinsic(_, xs)
        | Ast::SetEnum(xs)
        | Ast::Tuple(xs)
        | Ast::Product(xs)
        | Ast::And(xs)
        | Ast::Or(xs)
        | Ast::Temporal(_, xs, _) => xs.len(),
        Ast::Record(fields) | Ast::RecordSet(fields) => fields.len(),
        Ast::Prime(_) | Ast::Unchanged(_) | Ast::Not(_) | Ast::Neg(_) | Ast::Prefix(..) => 1,
        // a bound is no operand of the constructor or quantifier it binds for
        Ast::Quant(..)
        | Ast::Choose(..)
        | Ast::SetFilter(..)
        | Ast::SetMap(..)
        | Ast::FuncCons(..) => 1,
        // an application's operands are the function and its argument, a field's the record
        // and the name
        Ast::Bin(..) | Ast::FuncSet(..) | Ast::App(..) | Ast::Field(..) | Ast::BoxAction(..) => 2,
        Ast::If(..) => 3,
        Ast::Case(arms, other) => arms.len() + usize::from(other.is_some()),
        Ast::Except(_, updates) => 1 + updates.len(),
    })
}

/// For each of a definition's parameters, of the arities `params`, whether evaluating its
/// body `body` as an expression reads that parameter at most once: a value parameter the body
/// names once, outside any binder, LET definition, LAMBDA, ENABLED, `[A]_v`, `<<A>>_v` or
/// temporal formula, each of which may evaluate what it holds again. Its argument needs no
/// kept value, as TLC's `LazyValue` keeps one only for a later read
pub fn read_once(body: &Expr, params: &[u32]) -> Vec<bool> {
    let mut reads = vec![0u8; params.len()];
    count_reads(body, 0, false, &mut reads);
    reads
        .iter()
        .zip(params)
        .map(|(&n, &arity)| arity == 0 && n <= 1)
        .collect()
}

/// Which of the `slots` names of the frame `depth` frames out `e` reads
pub fn frame_reads(e: &Expr, depth: u32, slots: usize) -> Vec<bool> {
    let mut reads = vec![0u8; slots];
    count_reads(e, depth, false, &mut reads);
    reads.into_iter().map(|n| n > 0).collect()
}

/// Whether the new value `x` of an `EXCEPT` update names `@`, which its frame binds
pub fn names_old_value(x: &Expr) -> bool {
    let mut reads = [0];
    count_reads(x, 0, false, &mut reads);
    reads != [0]
}

/// Adds to `reads` the reads `e` makes of the parameters of the frame `depth` frames out, two
/// for each read where `again` (one that may be evaluated more than once)
fn count_reads(e: &Expr, depth: u32, again: bool, reads: &mut [u8]) {
    if let ExprKind::Local(s) | ExprKind::CallLocal(s, _) = &e.kind
        && s.depth == depth
        && let Some(n) = reads.get_mut(s.idx as usize)
    {
        *n = n.saturating_add(if again { 2 } else { 1 });
    }
    e.kind.scoped_children(|child, scope| {
        count_reads(
            child,
            depth + scope.frames(),
            again || matches!(scope, ChildScope::Repeated(_)),
            reads,
        );
    });
}

impl LetDef {
    /// Whether a fixed current state and the given stable local bindings determine the value
    pub fn memo_with(&self, stable: impl Fn(LocalSlot) -> bool) -> bool {
        self.params.is_empty() && !reads_beyond_values(&self.body, 0, &stable)
    }
}

/// Whether `e` may read a primed variable or a local that is not a plain value of a frame
/// inside `e`, so its value can differ between two evaluations in one frame. `depth` counts
/// the frames `e` opened around the point reached
fn reads_beyond_values(e: &Expr, depth: u32, stable: &dyn Fn(LocalSlot) -> bool) -> bool {
    match &e.kind {
        ExprKind::Primed(_)
        | ExprKind::Fresh(_)
        | ExprKind::Prime(_)
        | ExprKind::Unchanged(_)
        | ExprKind::Enabled(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Temporal(..)
        | ExprKind::Builtin(
            BuiltinId::TlcGet
            | BuiltinId::TlcSet
            | BuiltinId::RandomElement
            | BuiltinId::Print
            | BuiltinId::PrintT
            | BuiltinId::JavaTime,
            _,
        ) => true,
        ExprKind::Builtin(BuiltinId::Java(op), _) if op.reach() != OverrideEffect::Pure => true,
        // a local of a frame outside `e` may be a lazy argument, or a LET definition
        ExprKind::Local(s) if s.depth >= depth => !stable(LocalSlot {
            depth: s.depth - depth,
            idx: s.idx,
        }),
        ExprKind::CallLocal(s, _) if s.depth >= depth => true,
        // a global operator's level is not known here
        ExprKind::Call(..) | ExprKind::OpRef(_) => true,
        _ => {
            let mut any = false;
            e.kind.scoped_children(|child, scope| {
                any = any || reads_beyond_values(child, depth + scope.frames(), stable);
            });
            any
        }
    }
}
