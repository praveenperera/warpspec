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
        Node::Set(xs) => set(join_all(xs.iter().map(of_value))),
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
        Node::Fun(kv) => function(
            join_all(kv.iter().map(|(k, _)| of_value(k))),
            join_all(kv.iter().map(|(_, x)| of_value(x))),
        ),
    }
}

/// The sort of the sets of members of sort `elem`. No register lists members of varying shape,
/// so such a set is held whole
pub fn set(elem: Sort) -> Sort {
    match has_dynamic(&elem) {
        true => Sort::Dynamic,
        false => Sort::Set(Box::new(elem)),
    }
}

/// The sort of the functions from `dom` to `range`, held whole on keys of varying shape
pub fn function(dom: Sort, range: Sort) -> Sort {
    match has_dynamic(&dom) {
        true => Sort::Dynamic,
        false => Sort::Function {
            dom: Box::new(dom),
            range: Box::new(range),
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
    combine(a, b, false)
}

/// Joins a closed list after the layout has proved that every model value is untyped
pub fn listed(values: &[CanonValue], symbols: bool) -> Sort {
    values
        .iter()
        .fold(Sort::Bottom, |a, v| combine(&a, &of_value(v), symbols))
}

fn combine(a: &Sort, b: &Sort, symbols: bool) -> Sort {
    let join = |a: &Sort, b: &Sort| combine(a, b, symbols);
    match (a, b) {
        (Sort::Symbol, Sort::Str | Sort::Model) | (Sort::Str | Sort::Model, Sort::Symbol) => {
            Sort::Symbol
        }
        (Sort::Str, Sort::Model) | (Sort::Model, Sort::Str) if symbols => Sort::Symbol,
        (Sort::Bottom, x) | (x, Sort::Bottom) => x.clone(),
        (x, y) if x == y => x.clone(),
        (Sort::Set(x), Sort::Set(y)) => set(join(x, y)),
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
        (Sort::Record(_) | Sort::Variants(_), Sort::Record(_) | Sort::Variants(_)) => {
            // one row per field-name set, rows on the same names joined field by field, so
            // the join is the same in either order
            let mut cases: Vec<BTreeMap<String, Sort>> = Vec::new();
            for rows in [rows(a), rows(b)] {
                for row in rows {
                    match cases.iter_mut().find(|c| c.keys().eq(row.keys())) {
                        Some(case) => {
                            for (field, x) in case.iter_mut() {
                                if let Some(y) = row.get(field) {
                                    *x = join(x, y);
                                }
                            }
                        }
                        None => cases.push(row.clone()),
                    }
                }
            }
            cases.sort_by(|x, y| x.keys().cmp(y.keys()));
            match <[_; 1]>::try_from(cases) {
                Ok([row]) => Sort::Record(row),
                Err(cases) => Sort::Variants(cases),
            }
        }
        // a tuple is a sequence of one length, of elements of one sort where its positions agree
        (Sort::Seq(e), Sort::Tuple(xs)) | (Sort::Tuple(xs), Sort::Seq(e)) => {
            match xs.iter().fold((**e).clone(), |all, x| join(&all, x)) {
                all if has_dynamic(&all) => Sort::Dynamic,
                all => Sort::Seq(Box::new(all)),
            }
        }
        // the empty function is a sequence and a function on any keys, and TLC compares it
        // with either by its size before any key
        (Sort::Seq(e), f @ Sort::Function { .. }) | (f @ Sort::Function { .. }, Sort::Seq(e))
            if **e == Sort::Bottom =>
        {
            f.clone()
        }
        (Sort::Function { dom: d1, range: r1 }, Sort::Function { dom: d2, range: r2 }) => {
            function(join(d1, d2), join(r1, r2))
        }
        _ => Sort::Dynamic,
    }
}

/// The record rows of a record or variant sort, none for another sort
pub fn rows(s: &Sort) -> &[BTreeMap<String, Sort>] {
    match s {
        Sort::Variants(rows) => rows,
        Sort::Record(row) => std::slice::from_ref(row),
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Set(_)
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Function { .. }
        | Sort::Dynamic => &[],
    }
}

/// The join of every sort of `sorts`, `Bottom` for none
pub fn join_all(sorts: impl Iterator<Item = Sort>) -> Sort {
    sorts.fold(Sort::Bottom, |acc, s| join(&acc, &s))
}

/// The sort of the keys in `DOMAIN f` for `f` of sort `f`
pub fn domain(f: &Sort) -> Sort {
    match f {
        Sort::Seq(_) | Sort::Tuple(_) => Sort::Int,
        Sort::Record(_) | Sort::Variants(_) => Sort::Str,
        Sort::Function { dom, .. } => (**dom).clone(),
        _ => Sort::Dynamic,
    }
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

/// Whether a sort holds values whose operations require an arena
pub fn has_dynamic(s: &Sort) -> bool {
    contains(s, &Sort::Dynamic)
}

/// Whether a sort is packed values or record alternatives of them, with no alternatives inside a
/// field: comparing rows of rows costs a branch for every pair at every level
pub fn plain_rows(s: &Sort) -> bool {
    fn packed(s: &Sort) -> bool {
        match s {
            Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => true,
            Sort::Dynamic | Sort::Variants(_) => false,
            Sort::Set(e) | Sort::Seq(e) => packed(e),
            Sort::Tuple(xs) => xs.iter().all(packed),
            Sort::Record(fs) => fs.values().all(packed),
            Sort::Function { dom, range } => packed(dom) && packed(range),
        }
    }
    match s {
        Sort::Variants(rows) => rows.iter().all(|fs| fs.values().all(packed)),
        s => packed(s),
    }
}

/// Whether a sort includes the given leaf, including within a record alternative
pub fn contains(s: &Sort, leaf: &Sort) -> bool {
    let has = |part: &Sort| contains(part, leaf);
    match s {
        Sort::Dynamic
        | Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model => s == leaf,
        Sort::Set(e) | Sort::Seq(e) => has(e),
        Sort::Tuple(xs) => xs.iter().any(has),
        Sort::Record(fs) => fs.values().any(has),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(has)),
        Sort::Function { dom, range } => has(dom) || has(range),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(fields: &[(&str, Sort)]) -> BTreeMap<String, Sort> {
        fields
            .iter()
            .map(|(n, s)| ((*n).to_owned(), s.clone()))
            .collect()
    }

    #[test]
    fn variant_rows_on_one_field_set_join_field_by_field_in_either_order() {
        let empty = Sort::Set(Box::new(Sort::Bottom));
        let ints = Sort::Set(Box::new(Sort::Int));
        let variants = Sort::Variants(vec![
            row(&[("a", empty.clone())]),
            row(&[("a", Sort::Int), ("b", Sort::Str)]),
        ]);
        let record = Sort::Record(row(&[("a", ints.clone())]));
        let want = Sort::Variants(vec![
            row(&[("a", ints.clone())]),
            row(&[("a", Sort::Int), ("b", Sort::Str)]),
        ]);
        assert_eq!(join(&variants, &record), want);
        assert_eq!(join(&record, &variants), want);
        // two records on other field sets make the variants, the same in either order
        let other = Sort::Record(row(&[("a", Sort::Int), ("b", Sort::Str)]));
        let pair = Sort::Variants(vec![
            row(&[("a", ints.clone())]),
            row(&[("a", Sort::Int), ("b", Sort::Str)]),
        ]);
        assert_eq!(join(&record, &other), pair);
        assert_eq!(join(&other, &record), pair);
        // two variants on the same field sets join row by row
        let merged = join(
            &Sort::Variants(vec![row(&[("a", empty)]), row(&[("b", Sort::Int)])]),
            &Sort::Variants(vec![row(&[("a", ints.clone())]), row(&[("b", Sort::Int)])]),
        );
        assert_eq!(
            merged,
            Sort::Variants(vec![row(&[("a", ints)]), row(&[("b", Sort::Int)])])
        );
    }
}
