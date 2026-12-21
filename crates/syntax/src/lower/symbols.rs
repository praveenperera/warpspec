//! The applications of operator symbols a spec binds itself
//!
//! `a + b` lowers to [`Ast::Bin`] and `-a` to [`Ast::Neg`], which name TLA+'s and the standard
//! modules' operators, which an evaluator computes itself. Where the spec binds the symbol
//! instead, by a definition or constant in scope, an operator parameter such as `-. _` or
//! `_ ++ _`, or a LET definition, its application is the call [`Ast::Apply`] of the symbol,
//! which resolves by name like any other operator's. SANY lets a module bind a standard
//! symbol only where the standard module's is not in scope, so the two never meet in one scope

use std::sync::Arc;

use super::{Ast, Def, Name, map_children};

/// The prefix operator `-e` applies, in [`spelling`](super::spelling)'s spelling
const NEG: &str = "-.";

/// `a` with each application of an operator symbol that `user` says the spec binds, or that a
/// parameter or LET definition inside `a` binds, made a call of the symbol
pub fn resolve_symbols(a: &Ast, user: &dyn Fn(&str) -> bool) -> Ast {
    walk(a, user, &mut Vec::new())
}

/// The definition `d` with [`resolve_symbols`] applied to its body, where its parameters bind
/// their symbols too
pub fn resolve_def_symbols(d: &Def, user: &dyn Fn(&str) -> bool) -> Def {
    def(d, user, &mut Vec::new())
}

fn def(d: &Def, user: &dyn Fn(&str) -> bool, bound: &mut Vec<String>) -> Def {
    let n = bound.len();
    bound.extend(d.params.iter().cloned());
    let body = walk(&d.body, user, bound);
    bound.truncate(n);
    Def {
        name: d.name.clone(),
        params: d.params.clone(),
        op_arity: d.op_arity.clone(),
        body,
        in_recursive: d.in_recursive,
        instance: d.instance,
        origin: d.origin.clone(),
    }
}

fn walk(a: &Ast, user: &dyn Fn(&str) -> bool, bound: &mut Vec<String>) -> Ast {
    let binds = |op: &str, bound: &[String]| bound.iter().any(|b| b == op) || user(op);
    match a {
        Ast::Bin(op, l, r) if binds(op, bound) => {
            let l = walk(l, user, bound);
            Ast::Apply(Name::new(*op), vec![l, walk(r, user, bound)])
        }
        Ast::Neg(x) if binds(NEG, bound) => Ast::Apply(Name::new(NEG), vec![walk(x, user, bound)]),
        Ast::Let(defs, body) => {
            let n = bound.len();
            bound.extend(defs.iter().map(|d| d.name.clone()));
            let defs = defs.iter().map(|d| Arc::new(def(d, user, bound))).collect();
            let body = walk(body, user, bound);
            bound.truncate(n);
            Ast::Let(defs, Box::new(body))
        }
        Ast::LetInstance(inst, body) => {
            let n = bound.len();
            bound.extend(inst.params.iter().map(|(name, _)| name.clone()));
            let subs = inst
                .subs
                .iter()
                .map(|(x, e)| (x.clone(), walk(e, user, bound)))
                .collect();
            bound.truncate(n);
            let body = walk(body, user, bound);
            Ast::LetInstance(
                Box::new(super::Instance {
                    subs,
                    ..(**inst).clone()
                }),
                Box::new(body),
            )
        }
        _ => map_children(a, &mut |c| walk(c, user, bound)),
    }
}
