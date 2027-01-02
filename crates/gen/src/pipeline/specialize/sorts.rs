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
        // no register lists a set that cannot be listed
        Node::Unsorted(_) => Sort::Dynamic,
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

/// Why a register holds the values of two sorts as handles into the run's arena
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhyInterned {
    /// The values of one of the two are handles already
    Held,
    /// No packed register tells the values of the two kinds apart, such as an integer and a
    /// model value
    Kinds,
    /// A string and a model value, where the layout has not proved that every model value is
    /// untyped. TLC may fail to compare the two
    TypedAtoms,
    /// Tuples of two lengths, or a tuple and a sequence or function that no array of one
    /// element form holds
    Lengths,
    /// The members of a set or the keys of a function would be handles, which no packed
    /// register lists
    Members,
}

/// The register sort of the values of two sorts
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Joined {
    /// A sort both belong to. Parts of a tuple, record, sequence or function range may still
    /// be handles
    Shared(Sort),
    Interned(WhyInterned),
}

impl Joined {
    pub fn sort(self) -> Sort {
        match self {
            Self::Shared(sort) => sort,
            Self::Interned(_) => Sort::Dynamic,
        }
    }

    /// `sort`, whose members or keys are listed in a register
    fn listing(sort: Sort) -> Self {
        match sort {
            Sort::Dynamic => Self::Interned(WhyInterned::Members),
            sort => Self::Shared(sort),
        }
    }
}

/// The least sort both `a` and `b` belong to: `Dynamic` where a register holds the two only as
/// handles
pub fn join(a: &Sort, b: &Sort) -> Sort {
    joined(a, b, false).sort()
}

/// Joins a closed list after the layout has proved that every model value is untyped
pub fn listed(values: &[CanonValue], symbols: bool) -> Sort {
    values.iter().fold(Sort::Bottom, |a, v| {
        joined(&a, &of_value(v), symbols).sort()
    })
}

/// The one rule for the sort two values share, `symbols` where every model value is proved
/// untyped
pub fn joined(a: &Sort, b: &Sort, symbols: bool) -> Joined {
    let join = |a: &Sort, b: &Sort| joined(a, b, symbols).sort();
    Joined::Shared(match (a, b) {
        (Sort::Dynamic, _) | (_, Sort::Dynamic) => return Joined::Interned(WhyInterned::Held),
        (Sort::Bottom, x) | (x, Sort::Bottom) => x.clone(),
        (x, y) if x == y => x.clone(),
        (Sort::Symbol, Sort::Str | Sort::Model) | (Sort::Str | Sort::Model, Sort::Symbol) => {
            Sort::Symbol
        }
        (Sort::Str, Sort::Model) | (Sort::Model, Sort::Str) => match symbols {
            true => Sort::Symbol,
            false => return Joined::Interned(WhyInterned::TypedAtoms),
        },
        (Sort::Set(x), Sort::Set(y)) => return Joined::listing(set(join(x, y))),
        (Sort::Seq(x), Sort::Seq(y)) => Sort::Seq(Box::new(join(x, y))),
        (Sort::Tuple(xs), Sort::Tuple(ys)) => match xs.len() == ys.len() {
            true => Sort::Tuple(xs.iter().zip(ys).map(|(x, y)| join(x, y)).collect()),
            false => return Joined::Interned(WhyInterned::Lengths),
        },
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
                all if has_dynamic(&all) => return Joined::Interned(WhyInterned::Lengths),
                all => Sort::Seq(Box::new(all)),
            }
        }
        // the empty function is a sequence and a function on any keys, and TLC compares it
        // with either by its size before any key
        (Sort::Seq(e), f @ Sort::Function { .. }) | (f @ Sort::Function { .. }, Sort::Seq(e)) => {
            match **e == Sort::Bottom {
                true => f.clone(),
                false => return Joined::Interned(WhyInterned::Lengths),
            }
        }
        (Sort::Tuple(_), Sort::Function { .. }) | (Sort::Function { .. }, Sort::Tuple(_)) => {
            return Joined::Interned(WhyInterned::Lengths);
        }
        (Sort::Function { dom: d1, range: r1 }, Sort::Function { dom: d2, range: r2 }) => {
            return Joined::listing(function(join(d1, d2), join(r1, r2)));
        }
        (
            Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Model
            | Sort::Symbol
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. },
            Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Model
            | Sort::Symbol
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. },
        ) => return Joined::Interned(WhyInterned::Kinds),
    })
}

/// The record rows of a record or variant sort, none for another sort
/// Whether `v` has the sort `s` as it is
pub fn admits(s: &Sort, v: &CanonValue) -> bool {
    match (s, v.node()) {
        (Sort::Int, Node::Int(_)) | (Sort::Bool, Node::Bool(_)) | (Sort::Str, Node::Str(_)) => true,
        _ => join(s, &of_value(v)) == *s,
    }
}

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
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Set(_)
        | Sort::Dynamic => Sort::Dynamic,
    }
}

/// The sort of `f[x]` for `f` of sort `f`
pub fn apply(f: &Sort) -> Sort {
    match f {
        Sort::Seq(e) => (**e).clone(),
        Sort::Function { range, .. } => (**range).clone(),
        Sort::Tuple(xs) => join_all(xs.iter().cloned()),
        Sort::Record(fs) => join_all(fs.values().cloned()),
        // which row a key reads depends on the value
        Sort::Variants(_)
        | Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Set(_)
        | Sort::Dynamic => Sort::Dynamic,
    }
}

/// The sort of the members of a set of sort `s`
pub fn elem(s: &Sort) -> Sort {
    match s {
        Sort::Set(e) => (**e).clone(),
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. }
        | Sort::Dynamic => Sort::Dynamic,
    }
}

/// The kinds TLC never compares a value of with one of another
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Bool,
    Int,
    Str,
    Set,
    Function,
}

/// The kind `v` is of as far as it tells, also where no sort covers the members of a set or
/// function of values of several kinds
pub fn kind_of(v: &CoreVal) -> Option<Kind> {
    match v {
        CoreVal::Static(v) => kind_of_value(v),
        CoreVal::Dynamic(_, sort) => kind(sort),
    }
}

/// The kind `v` is of, none for a model value
pub fn kind_of_value(v: &CanonValue) -> Option<Kind> {
    match v.node() {
        Node::Bool(_) => Some(Kind::Bool),
        Node::Int(_) => Some(Kind::Int),
        Node::Str(_) => Some(Kind::Str),
        Node::Set(_) | Node::Unsorted(_) => Some(Kind::Set),
        Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => Some(Kind::Function),
        Node::Model(_) => None,
    }
}

/// The kind every value of sort `s` is of, none for a model value, which compares with others,
/// or where the sort does not tell
pub fn kind(s: &Sort) -> Option<Kind> {
    match s {
        Sort::Bool => Some(Kind::Bool),
        Sort::Int => Some(Kind::Int),
        Sort::Str => Some(Kind::Str),
        Sort::Set(_) => Some(Kind::Set),
        Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. } => Some(Kind::Function),
        Sort::Bottom | Sort::Model | Sort::Symbol | Sort::Dynamic => None,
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

/// Runs `f` on the sort of each part of a value of sort `s`, those of its parts left out
pub fn each_part(s: &Sort, f: &mut dyn FnMut(&Sort)) {
    match s {
        Sort::Dynamic
        | Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model => {}
        Sort::Set(e) | Sort::Seq(e) => f(e),
        Sort::Tuple(xs) => xs.iter().for_each(f),
        Sort::Record(fs) => fs.values().for_each(f),
        Sort::Variants(rows) => rows.iter().flat_map(|fs| fs.values()).for_each(f),
        Sort::Function { dom, range } => {
            f(dom);
            f(range);
        }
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
    fn two_sorts_share_one_or_say_why_no_register_holds_both() {
        use WhyInterned::{Held, Kinds, Lengths, Members, TypedAtoms};
        let set = |elem: Sort| Sort::Set(Box::new(elem));
        let seq = |elem: Sort| Sort::Seq(Box::new(elem));
        let map = |dom: Sort| Sort::Function {
            dom: Box::new(dom),
            range: Box::new(Sort::Int),
        };
        let ints = |n: usize| Sort::Tuple(vec![Sort::Int; n]);
        let interned = |why| Joined::Interned(why);
        let cases = [
            (Sort::Int, Sort::Model, true, interned(Kinds)),
            (Sort::Int, Sort::Str, true, interned(Kinds)),
            (set(Sort::Int), seq(Sort::Int), true, interned(Kinds)),
            (Sort::Str, Sort::Model, false, interned(TypedAtoms)),
            (Sort::Str, Sort::Model, true, Joined::Shared(Sort::Symbol)),
            (Sort::Str, Sort::Symbol, false, Joined::Shared(Sort::Symbol)),
            (Sort::Int, Sort::Dynamic, true, interned(Held)),
            (ints(2), ints(3), true, interned(Lengths)),
            (ints(2), seq(Sort::Str), true, interned(Lengths)),
            (ints(2), map(Sort::Int), true, interned(Lengths)),
            (seq(Sort::Int), map(Sort::Int), true, interned(Lengths)),
            (set(Sort::Int), set(Sort::Model), true, interned(Members)),
            (map(Sort::Int), map(Sort::Model), true, interned(Members)),
            (
                set(Sort::Str),
                set(Sort::Model),
                true,
                Joined::Shared(set(Sort::Symbol)),
            ),
            (
                seq(Sort::Bottom),
                map(Sort::Str),
                true,
                Joined::Shared(map(Sort::Str)),
            ),
            (
                ints(2),
                seq(Sort::Int),
                true,
                Joined::Shared(seq(Sort::Int)),
            ),
            (
                seq(Sort::Int),
                seq(Sort::Model),
                true,
                Joined::Shared(seq(Sort::Dynamic)),
            ),
        ];
        for (a, b, symbols, want) in cases {
            assert_eq!(joined(&a, &b, symbols), want, "{a:?} with {b:?}");
            assert_eq!(joined(&b, &a, symbols), want, "{b:?} with {a:?}");
        }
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
