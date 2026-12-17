//! The compiler sort ([`Sort`]) of a canonical value and of an operator's result, which a
//! dynamic temporary carries beside its id

use std::collections::BTreeMap;

use warpspec_value::canon::{CanonValue, Node, Read, Reader};

use super::super::types::{CoreVal, Sort};

/// The sort of a canonical value
pub fn of_value(v: &CanonValue) -> Sort {
    match v.node() {
        Node::Bool(_) => Sort::Bool,
        Node::Int(_) => Sort::Int,
        Node::Str(_) => Sort::Str,
        Node::Model(_) => Sort::Model,
        Node::Set(xs) => Sort::Set(Box::new(join_all(xs.iter().map(of_value)))),
        Node::Seq(xs) => {
            let sorts: Vec<Sort> = xs.iter().map(of_value).collect();
            match sorts.split_first() {
                None => Sort::Seq(Box::new(Sort::Bottom)),
                Some((first, rest)) if rest.iter().all(|s| s == first) => {
                    Sort::Seq(Box::new(first.clone()))
                }
                Some(_) => Sort::Tuple(sorts),
            }
        }
        Node::Rec(fs) => Sort::Record(
            fs.iter()
                .map(|(n, x)| (Reader.str_text(n).to_owned(), of_value(x)))
                .collect::<BTreeMap<_, _>>(),
        ),
        Node::Fun(kv) => Sort::Function {
            dom: Box::new(join_all(kv.iter().map(|(k, _)| of_value(k)))),
            range: Box::new(join_all(kv.iter().map(|(_, x)| of_value(x)))),
        },
    }
}

/// The sort of an operand
pub fn of(v: &CoreVal) -> Sort {
    match v {
        CoreVal::Static(c) => of_value(c),
        CoreVal::Dynamic(_, s) => s.clone(),
    }
}

/// The least sort both `a` and `b` belong to: `Dynamic` where their shapes differ
pub fn join(a: &Sort, b: &Sort) -> Sort {
    match (a, b) {
        (Sort::Bottom, x) | (x, Sort::Bottom) => x.clone(),
        (x, y) if x == y => x.clone(),
        (Sort::Set(x), Sort::Set(y)) => Sort::Set(Box::new(join(x, y))),
        (Sort::Seq(x), Sort::Seq(y)) => Sort::Seq(Box::new(join(x, y))),
        (Sort::Tuple(xs), Sort::Tuple(ys)) if xs.len() == ys.len() => {
            Sort::Tuple(xs.iter().zip(ys).map(|(x, y)| join(x, y)).collect())
        }
        (Sort::Record(xs), Sort::Record(ys)) if xs.keys().eq(ys.keys()) => Sort::Record(
            xs.iter()
                .zip(ys.values())
                .map(|((n, x), y)| (n.clone(), join(x, y)))
                .collect(),
        ),
        (Sort::Function { dom: d1, range: r1 }, Sort::Function { dom: d2, range: r2 }) => {
            Sort::Function {
                dom: Box::new(join(d1, d2)),
                range: Box::new(join(r1, r2)),
            }
        }
        _ => Sort::Dynamic,
    }
}

/// The join of every sort of `sorts`, `Bottom` for none
pub fn join_all(sorts: impl Iterator<Item = Sort>) -> Sort {
    sorts.fold(Sort::Bottom, |acc, s| join(&acc, &s))
}

/// The sort of `f[x]` for `f` of sort `f`
pub fn apply(f: &Sort) -> Sort {
    match f {
        Sort::Seq(e) => (**e).clone(),
        Sort::Function { range, .. } => (**range).clone(),
        Sort::Tuple(xs) => join_all(xs.iter().cloned()),
        Sort::Record(fs) => join_all(fs.values().cloned()),
        _ => Sort::Dynamic,
    }
}

/// The sort of the members of a set of sort `s`
pub fn elem(s: &Sort) -> Sort {
    match s {
        Sort::Set(e) => (**e).clone(),
        _ => Sort::Dynamic,
    }
}

/// Whether a sort holds values of varying shape anywhere, which TLC compares by receiver and
/// no layout places
pub fn has_dynamic(s: &Sort) -> bool {
    match s {
        Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Model => false,
        Sort::Set(e) | Sort::Seq(e) => has_dynamic(e),
        Sort::Tuple(xs) => xs.iter().any(has_dynamic),
        Sort::Record(fs) => fs.values().any(has_dynamic),
        Sort::Function { dom, range } => has_dynamic(dom) || has_dynamic(range),
    }
}
