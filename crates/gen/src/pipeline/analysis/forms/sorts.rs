//! The sort of a value read from a state slot, a name or a part of either. A slot of a set sort
//! holds nothing but sets, which the syntax of its assignments does not say

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, Literal, VarId};
use warpspec_value::canon::Node;

use super::{Forms, Origin, ShapeFrames};
use crate::pipeline::schema::StateSchema;
use crate::pipeline::types::Sort;

/// The sorts of the values a path has given the variables
pub(crate) trait AssignedSorts {
    fn assigned_sort(&self, v: VarId) -> Option<Sort>;
}

/// Where a variable's value is read from
#[derive(Clone, Copy)]
pub(crate) enum SlotSorts<'v> {
    /// No layout is settled yet, or the read gives no value
    Unknown,
    /// A packed state, whose slots hold values of their sorts only
    Stored(&'v StateSchema),
    Assigned(&'v dyn AssignedSorts),
}

impl SlotSorts<'_> {
    fn of(self, v: VarId) -> Option<Sort> {
        match self {
            SlotSorts::Unknown => None,
            SlotSorts::Stored(schema) => schema.vars.get(v.index()).map(|x| x.sort.clone()),
            SlotSorts::Assigned(values) => values.assigned_sort(v),
        }
    }
}

/// The sort every one of `sorts` has
fn shared(mut sorts: impl Iterator<Item = Sort>) -> Option<Sort> {
    let first = sorts.next()?;
    sorts.try_fold(first, |a, b| match (a, b) {
        (a, b) if a == b => Some(a),
        (Sort::Set(_), Sort::Set(_)) => Some(Sort::Set(Box::new(Sort::Dynamic))),
        _ => None,
    })
}

impl<'a> Forms<'a, '_> {
    /// Whether `e` names a product, each member of which TLC makes as a tuple whatever its parts
    /// are
    pub(super) fn is_product<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        match self.follow(e, frames) {
            Some((body, inner)) => self.is_product(body, &inner, next),
            None => matches!(e.kind, ExprKind::Product(_)),
        }
    }

    /// Whether the sort of what `e` reads admits nothing but sets
    pub(super) fn only_sets<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        matches!(self.sort_of(e, frames, depth), Some(Sort::Set(_)))
    }

    fn sort_of<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> Option<Sort> {
        let next = self.next(depth)?;
        let of = |x: &'a Expr| self.sort_of(x, frames, next);
        match &e.kind {
            ExprKind::Var(v) => self.vars.plain.of(*v),
            ExprKind::Primed(v) => self.vars.next.of(*v),
            ExprKind::Local(slot) => match frames.sort(*slot) {
                Some(sort) => Some(sort),
                None => match frames.alias(*slot) {
                    Some((x, at)) => self.sort_of(x, &at, next),
                    None => match frames.origin(*slot) {
                        // a tuple pattern takes no set apart
                        Origin::MemberOf(set, at) => self
                            .member_sort(set, &at, next)
                            .filter(|sort| matches!(sort, Sort::Set(_))),
                        Origin::ValueOf(x, at) => self.sort_of(x, &at, next),
                        Origin::Unknown
                        | Origin::Settled
                        | Origin::Constant(_)
                        | Origin::PartOf(..)
                        | Origin::Parameter(..) => None,
                    },
                },
            },
            ExprKind::App(f, args) => match (of(f)?, args.as_slice()) {
                (Sort::Seq(x), [_]) | (Sort::Function { range: x, .. }, _) => Some(*x),
                (Sort::Tuple(xs), [at]) => match &at.kind {
                    ExprKind::Lit(Literal::Int(n)) => {
                        xs.get(usize::try_from(*n).ok()?.checked_sub(1)?).cloned()
                    }
                    _ => shared(xs.into_iter()),
                },
                (Sort::Record(fields), [_]) => shared(fields.into_values()),
                _ => None,
            },
            ExprKind::Field(r, name) => {
                let name = self.input.program.names.text(*name);
                match of(r)? {
                    Sort::Record(mut fields) => fields.remove(name),
                    Sort::Variants(all) => {
                        shared(all.into_iter().filter_map(|mut x| x.remove(name)))
                    }
                    _ => None,
                }
            }
            ExprKind::SetEnum(xs) => {
                let sorts: Option<Vec<Sort>> = xs.iter().map(of).collect();
                let member = sorts.and_then(|xs| shared(xs.into_iter()));
                Some(Sort::Set(Box::new(member.unwrap_or(Sort::Dynamic))))
            }
            ExprKind::Record(fields) => Some(Sort::Record(
                fields
                    .iter()
                    .map(|(name, x)| {
                        let name = self.input.program.names.text(*name).to_owned();
                        (name, of(x).unwrap_or(Sort::Dynamic))
                    })
                    .collect(),
            )),
            ExprKind::Tuple(xs) => Some(Sort::Tuple(
                xs.iter().map(|x| of(x).unwrap_or(Sort::Dynamic)).collect(),
            )),
            ExprKind::SetMap(..)
            | ExprKind::FuncSet(..)
            | ExprKind::RecordSet(_)
            | ExprKind::Product(_) => Some(Sort::Set(Box::new(Sort::Dynamic))),
            ExprKind::Const(c) => {
                let value = self.input.startup.cfg.get(c.index())?.as_ref().ok()?;
                matches!(value.node(), Node::Set(_)).then(|| Sort::Set(Box::new(Sort::Dynamic)))
            }
            ExprKind::SetFilter(b, _) => of(&b.set),
            ExprKind::Choose(b, _) if !b.tuple => self.member_sort(&b.set, frames, next),
            ExprKind::Builtin(BuiltinId::Head, args) => match args.as_slice() {
                [q] => match of(q)? {
                    Sort::Seq(x) => Some(*x),
                    Sort::Tuple(xs) => xs.into_iter().next(),
                    _ => None,
                },
                _ => None,
            },
            _ => {
                let (x, at) = self.follow(e, frames)?;
                self.sort_of(x, &at, next)
            }
        }
    }

    fn member_sort<F: ShapeFrames<'a>>(
        &self,
        set: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> Option<Sort> {
        match self.sort_of(set, frames, depth)? {
            Sort::Set(x) => Some(*x),
            _ => None,
        }
    }
}
