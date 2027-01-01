//! Walks over the direct subexpressions of a lowered expression

use super::tree::{Ast, Bound, Def, Instance, PathEl};
use std::sync::Arc;

/// The direct subexpressions of `a`, in evaluation order: for a binder, the bounds' sets
/// before the body
pub fn children(a: &Ast) -> Vec<&Ast> {
    match a {
        Ast::Num(_) | Ast::Str(_) | Ast::Bool(_) | Ast::Ident(_) | Ast::At => vec![],
        Ast::Lambda(_, x) => vec![x],
        Ast::Apply(_, v)
        | Ast::Intrinsic(_, v)
        | Ast::And(v)
        | Ast::Or(v)
        | Ast::Product(v)
        | Ast::SetEnum(v)
        | Ast::Tuple(v)
        | Ast::Temporal(_, v, _) => v.iter().collect(),
        Ast::Label(x)
        | Ast::Prime(x)
        | Ast::Unchanged(x)
        | Ast::Not(x)
        | Ast::Neg(x)
        | Ast::Prefix(_, x)
        | Ast::Field(x, _) => vec![x],
        Ast::Bin(_, x, y) | Ast::FuncSet(x, y) | Ast::BoxAction(x, y) => vec![x, y],
        Ast::If(c, x, y) => vec![c, x, y],
        Ast::Case(arms, other) => {
            let mut v: Vec<&Ast> = arms.iter().flat_map(|(p, e)| [p, e]).collect();
            v.extend(other.as_deref());
            v
        }
        Ast::Let(defs, body) => {
            let mut v: Vec<&Ast> = defs.iter().map(|d| &d.body).collect();
            v.push(body);
            v
        }
        Ast::LetInstance(inst, body) => {
            let mut v: Vec<&Ast> = inst.subs.iter().map(|(_, e)| e).collect();
            v.push(body);
            v
        }
        Ast::Quant(_, bounds, body) | Ast::FuncCons(bounds, body) | Ast::SetMap(body, bounds) => {
            let mut v: Vec<&Ast> = bounds.iter().map(|b| &b.set).collect();
            v.push(body);
            v
        }
        Ast::Choose(bound, body) | Ast::SetFilter(bound, body) => vec![&bound.set, body],
        Ast::Record(fields) | Ast::RecordSet(fields) => fields.iter().map(|(_, e)| e).collect(),
        Ast::Except(f, updates) => {
            let mut v = vec![&**f];
            for (path, e) in updates {
                for el in path {
                    if let PathEl::Idx(ix) = el {
                        v.extend(ix.iter());
                    }
                }
                v.push(e);
            }
            v
        }
        Ast::App(f, args) => {
            let mut v = vec![&**f];
            v.extend(args.iter());
            v
        }
    }
}

/// `a` with each direct subexpression (those [`children`] lists) replaced by `f` of it, and
/// everything else, including bound names and LET definitions' names and parameters, kept
///
/// `f` sees the subexpressions in [`children`]'s order, except that `{e : x \in S}` maps `e`
/// before `S`
pub fn map_children(a: &Ast, f: &mut dyn FnMut(&Ast) -> Ast) -> Ast {
    let b = |x: Ast| Box::new(x);
    let bounds = |bs: &[Bound], f: &mut dyn FnMut(&Ast) -> Ast| -> Vec<Bound> {
        bs.iter()
            .map(|x| Bound {
                names: x.names.clone(),
                tuple: x.tuple,
                set: f(&x.set),
                shares_set: x.shares_set,
            })
            .collect()
    };
    let bound = |x: &Bound, f: &mut dyn FnMut(&Ast) -> Ast| -> Box<Bound> {
        Box::new(Bound {
            names: x.names.clone(),
            tuple: x.tuple,
            set: f(&x.set),
            shares_set: x.shares_set,
        })
    };
    let all = |v: &[Ast], f: &mut dyn FnMut(&Ast) -> Ast| -> Vec<Ast> { v.iter().map(f).collect() };
    match a {
        Ast::Num(_) | Ast::Str(_) | Ast::Bool(_) | Ast::Ident(_) | Ast::At => a.clone(),
        Ast::Lambda(ps, x) => Ast::Lambda(ps.clone(), b(f(x))),
        Ast::Apply(n, v) => Ast::Apply(n.clone(), all(v, f)),
        Ast::Intrinsic(op, v) => Ast::Intrinsic(*op, all(v, f)),
        Ast::And(v) => Ast::And(all(v, f)),
        Ast::Or(v) => Ast::Or(all(v, f)),
        Ast::Product(v) => Ast::Product(all(v, f)),
        Ast::SetEnum(v) => Ast::SetEnum(all(v, f)),
        Ast::Tuple(v) => Ast::Tuple(all(v, f)),
        Ast::Temporal(k, v, site) => Ast::Temporal(k, all(v, f), *site),
        Ast::Label(x) => Ast::Label(b(f(x))),
        Ast::Prime(x) => Ast::Prime(b(f(x))),
        Ast::Unchanged(x) => Ast::Unchanged(b(f(x))),
        Ast::Not(x) => Ast::Not(b(f(x))),
        Ast::Neg(x) => Ast::Neg(b(f(x))),
        Ast::Prefix(k, x) => Ast::Prefix(k, b(f(x))),
        Ast::Field(x, n) => Ast::Field(b(f(x)), n.clone()),
        Ast::Bin(k, x, y) => {
            let x = f(x);
            Ast::Bin(k, b(x), b(f(y)))
        }
        Ast::FuncSet(x, y) => {
            let x = f(x);
            Ast::FuncSet(b(x), b(f(y)))
        }
        Ast::BoxAction(x, y) => {
            let x = f(x);
            Ast::BoxAction(b(x), b(f(y)))
        }
        Ast::If(c, x, y) => {
            let c = f(c);
            let x = f(x);
            Ast::If(b(c), b(x), b(f(y)))
        }
        Ast::Case(arms, other) => {
            let arms = arms
                .iter()
                .map(|(p, e)| {
                    let p = f(p);
                    (p, f(e))
                })
                .collect();
            Ast::Case(arms, other.as_deref().map(|x| b(f(x))))
        }
        Ast::Let(defs, body) => {
            let defs = defs
                .iter()
                .map(|d| {
                    Arc::new(Def {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body: f(&d.body),
                        in_recursive: d.in_recursive,
                        instance: d.instance,
                        origin: d.origin.clone(),
                    })
                })
                .collect();
            Ast::Let(defs, b(f(body)))
        }
        Ast::LetInstance(inst, body) => {
            let subs = inst.subs.iter().map(|(x, e)| (x.clone(), f(e))).collect();
            Ast::LetInstance(
                Box::new(Instance {
                    subs,
                    ..(**inst).clone()
                }),
                b(f(body)),
            )
        }
        Ast::Quant(k, bs, body) => {
            let bs = bounds(bs, f);
            Ast::Quant(*k, bs, b(f(body)))
        }
        Ast::FuncCons(bs, body) => {
            let bs = bounds(bs, f);
            Ast::FuncCons(bs, b(f(body)))
        }
        Ast::SetMap(body, bs) => {
            // the body is mapped before the sets, as tla-mc's `map_children` maps them
            let body = f(body);
            Ast::SetMap(b(body), bounds(bs, f))
        }
        Ast::Choose(bd, body) => {
            let bd = bound(bd, f);
            Ast::Choose(bd, b(f(body)))
        }
        Ast::SetFilter(bd, body) => {
            let bd = bound(bd, f);
            Ast::SetFilter(bd, b(f(body)))
        }
        Ast::Record(fs) => Ast::Record(fs.iter().map(|(n, e)| (n.clone(), f(e))).collect()),
        Ast::RecordSet(fs) => Ast::RecordSet(fs.iter().map(|(n, e)| (n.clone(), f(e))).collect()),
        Ast::Except(g, updates) => {
            let g = f(g);
            let updates = updates
                .iter()
                .map(|(path, e)| {
                    let path = path
                        .iter()
                        .map(|el| match el {
                            PathEl::Idx(ix) => PathEl::Idx(all(ix, f)),
                            PathEl::Field(n) => PathEl::Field(n.clone()),
                        })
                        .collect();
                    (path, f(e))
                })
                .collect();
            Ast::Except(b(g), updates)
        }
        Ast::App(g, args) => {
            let g = f(g);
            Ast::App(b(g), all(args, f))
        }
    }
}
