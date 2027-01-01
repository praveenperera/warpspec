//! What is known of a temporary's value: integer bounds, string and model universes and the
//! most entries of each collection, as [`ValInfo`] joins them

use std::collections::BTreeMap;

use warpspec_value::canon::{CanonValue, Node, OpError, Tree, ops};

use super::{Kind, MAX_UNIVERSE, Universes};
use crate::pipeline::core_ir::Sort;
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::{INT_SET, VarRepr};

/// Sound abstract value bounds used to size temporary sequence capacities and element ranges
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::pipeline::lower) enum ValInfo {
    /// Empty container (`<<>>`, `{}`): identity element for [`Self::join`]
    Bottom,
    /// Value whose length or integer range is not statically bounded
    Unknown,
    Bool,
    Int {
        min: i64,
        max: i64,
    },
    Atom(Option<Vec<CanonValue>>),
    Seq {
        max_len: Option<u32>,
        elem: Box<ValInfo>,
    },
    Tuple(Vec<ValInfo>),
    Record(BTreeMap<String, ValInfo>),
    Set(Box<ValInfo>),
    Fun(Box<ValInfo>),
}

impl ValInfo {
    pub(in crate::pipeline::lower) fn from_repr(sort: &Sort, repr: &VarRepr) -> Self {
        match repr {
            VarRepr::Bool => Self::Bool,
            VarRepr::Int { min, max, .. } => Self::Int {
                min: *min,
                max: *max,
            },
            VarRepr::Enum { values, .. } => {
                if values.is_empty() {
                    Self::Unknown
                } else {
                    values.iter().fold(Self::Bottom, |acc, v| {
                        acc.join(&Self::from_const_as(sort, v))
                    })
                }
            }
            VarRepr::BitSet { universe, .. } => {
                let elem_sort = sorts::elem(sort);
                let elem = universe.iter().fold(Self::Bottom, |acc, v| {
                    acc.join(&Self::from_const_as(&elem_sort, v))
                });
                Self::Set(Box::new(elem))
            }
            VarRepr::SparseSet { elem, .. } => {
                Self::Set(Box::new(Self::from_repr(&sorts::elem(sort), elem)))
            }
            VarRepr::Seq { max_len, elem, .. } => {
                let elem_sort = sorts::apply(sort);
                let elem_info = if *max_len == 0 || elem_sort == Sort::Bottom {
                    Self::Bottom
                } else {
                    Self::from_repr(&elem_sort, elem)
                };
                Self::Seq {
                    max_len: Some(*max_len),
                    elem: Box::new(elem_info),
                }
            }
            VarRepr::Tuple(rs) => match sort {
                Sort::Tuple(ts) if ts.len() == rs.len() => Self::Tuple(
                    ts.iter()
                        .zip(rs)
                        .map(|(t, r)| Self::from_repr(t, r))
                        .collect(),
                ),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. }
                | Sort::Dynamic => {
                    let elem = sorts::apply(sort);
                    Self::Tuple(rs.iter().map(|r| Self::from_repr(&elem, r)).collect())
                }
            },
            VarRepr::Record(rs) => match sort {
                Sort::Record(fs) => {
                    let mut map = BTreeMap::new();
                    for (name, r) in rs {
                        let v = fs
                            .get(name)
                            .map_or(Self::Unknown, |s| Self::from_repr(s, r));
                        map.insert(name.clone(), v);
                    }
                    Self::Record(map)
                }
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Variants(_)
                | Sort::Function { .. }
                | Sort::Dynamic => {
                    let elem = sorts::apply(sort);
                    let mut map = BTreeMap::new();
                    for (name, r) in rs {
                        map.insert(name.clone(), Self::from_repr(&elem, r));
                    }
                    Self::Record(map)
                }
            },
            VarRepr::Function { range, .. } | VarRepr::Map { range, .. } => {
                Self::Fun(Box::new(Self::from_repr(&sorts::apply(sort), range)))
            }
            VarRepr::Interned => Self::Unknown,
        }
    }

    pub(in crate::pipeline::lower) fn from_const_as(sort: &Sort, c: &CanonValue) -> Self {
        match (sort, c.node()) {
            (_, Node::Bool(_)) => Self::Bool,
            (_, Node::Int(i)) => Self::Int {
                min: i64::from(i),
                max: i64::from(i),
            },
            (_, Node::Str(_) | Node::Model(_)) => Self::Atom(Some(vec![c.clone()])),
            (Sort::Tuple(ts), Node::Seq(xs)) if ts.len() == xs.len() => Self::Tuple(
                ts.iter()
                    .zip(xs)
                    .map(|(t, x)| Self::from_const_as(t, x))
                    .collect(),
            ),
            (Sort::Seq(elem), Node::Seq(xs)) => {
                let joined = xs.iter().fold(Self::Bottom, |acc, x| {
                    acc.join(&Self::from_const_as(elem, x))
                });
                Self::Seq {
                    max_len: Some(u32::try_from(xs.len()).unwrap_or(u32::MAX)),
                    elem: Box::new(joined),
                }
            }
            (_, Node::Seq(xs)) => Self::Tuple(
                xs.iter()
                    .map(|x| Self::from_const_as(&sorts::of_value(x), x))
                    .collect(),
            ),
            (Sort::Record(fs), Node::Rec(xs)) => {
                let mut map = BTreeMap::new();
                for (name, x) in xs {
                    let s = fs
                        .get(name.as_str())
                        .cloned()
                        .unwrap_or_else(|| sorts::of_value(x));
                    map.insert(name.as_str().to_owned(), Self::from_const_as(&s, x));
                }
                Self::Record(map)
            }
            (_, Node::Rec(xs)) => Self::Record(
                xs.iter()
                    .map(|(name, x)| {
                        (
                            name.as_str().to_owned(),
                            Self::from_const_as(&sorts::of_value(x), x),
                        )
                    })
                    .collect(),
            ),
            (Sort::Set(elem), Node::Set(xs)) => {
                let joined = xs.iter().fold(Self::Bottom, |acc, x| {
                    acc.join(&Self::from_const_as(elem, x))
                });
                Self::Set(Box::new(joined))
            }
            (_, Node::Set(xs)) => {
                let joined = xs.iter().fold(Self::Bottom, |acc, x| {
                    acc.join(&Self::from_const_as(&sorts::of_value(x), x))
                });
                Self::Set(Box::new(joined))
            }
            (Sort::Function { range, .. }, Node::Fun(kvs)) => {
                let joined = kvs.iter().fold(Self::Bottom, |acc, (_, v)| {
                    acc.join(&Self::from_const_as(range, v))
                });
                Self::Fun(Box::new(joined))
            }
            (_, Node::Fun(kvs)) => {
                let joined = kvs.iter().fold(Self::Bottom, |acc, (_, v)| {
                    acc.join(&Self::from_const_as(&sorts::of_value(v), v))
                });
                Self::Fun(Box::new(joined))
            }
        }
    }

    pub(in crate::pipeline::lower) fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Bool, Self::Bool) => Self::Bool,
            (
                Self::Int {
                    min: a_lo,
                    max: a_hi,
                },
                Self::Int {
                    min: b_lo,
                    max: b_hi,
                },
            ) => Self::Int {
                min: (*a_lo).min(*b_lo),
                max: (*a_hi).max(*b_hi),
            },
            (Self::Atom(Some(a)), Self::Atom(Some(b))) => {
                let mut merged = a.clone();
                for v in b {
                    if !merged.contains(v) {
                        merged.push(v.clone());
                    }
                }
                if merged.len() <= 16 {
                    Self::Atom(Some(merged))
                } else {
                    Self::Atom(None)
                }
            }
            (Self::Atom(_), Self::Atom(_)) => Self::Atom(None),
            (
                Self::Seq {
                    max_len: la,
                    elem: ea,
                },
                Self::Seq {
                    max_len: lb,
                    elem: eb,
                },
            ) => Self::Seq {
                max_len: la.zip(*lb).map(|(a, b)| a.max(b)),
                elem: Box::new(ea.join(eb)),
            },
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                Self::Tuple(xs.iter().zip(ys).map(|(x, y)| x.join(y)).collect())
            }
            (Self::Tuple(xs), Self::Tuple(ys)) => {
                let max_len = u32::try_from(xs.len().max(ys.len())).unwrap_or(u32::MAX);
                let joined = xs
                    .iter()
                    .chain(ys.iter())
                    .fold(Self::Bottom, |acc, x| acc.join(x));
                Self::Seq {
                    max_len: Some(max_len),
                    elem: Box::new(joined),
                }
            }
            (Self::Tuple(xs), Self::Seq { max_len, elem })
            | (Self::Seq { max_len, elem }, Self::Tuple(xs)) => {
                let tlen = u32::try_from(xs.len()).unwrap_or(u32::MAX);
                let joined_elem = xs.iter().fold((**elem).clone(), |acc, x| acc.join(x));
                Self::Seq {
                    max_len: max_len.map(|n| n.max(tlen)),
                    elem: Box::new(joined_elem),
                }
            }
            (Self::Tuple(xs), Self::Fun(r)) | (Self::Fun(r), Self::Tuple(xs)) => {
                let joined = xs.iter().fold((**r).clone(), |acc, x| acc.join(x));
                Self::Fun(Box::new(joined))
            }
            (Self::Seq { elem, .. }, Self::Fun(r)) | (Self::Fun(r), Self::Seq { elem, .. }) => {
                Self::Fun(Box::new(elem.join(r)))
            }
            (Self::Record(fs), Self::Record(gs)) => {
                // A successful field read draws only from rows that have the field.
                let mut fields = fs.clone();
                for (key, value) in gs {
                    let entry = fields.entry(key.clone()).or_insert(Self::Bottom);
                    *entry = entry.join(value);
                }
                Self::Record(fields)
            }
            (Self::Set(a), Self::Set(b)) => Self::Set(Box::new(a.join(b))),
            (Self::Fun(a), Self::Fun(b)) => Self::Fun(Box::new(a.join(b))),
            _ => Self::Unknown,
        }
    }

    /// Enumerate a bounded superset. Every runtime insertion still checks its position.
    pub(in crate::pipeline::lower) fn finite(
        &self,
        sort: &Sort,
        u: &Universes,
        tree: &Tree,
    ) -> Option<Vec<CanonValue>> {
        fn product(
            columns: &[Vec<CanonValue>],
        ) -> Option<impl Iterator<Item = Vec<CanonValue>> + '_> {
            let factors = columns.iter().map(Vec::as_slice).collect();
            ops::product_rows(factors, INT_SET, "a temporary set universe").ok()
        }
        match (sort, self) {
            (_, Self::Bottom) => Some(Vec::new()),
            (Sort::Bool, _) => Some(u.bools.clone()),
            (Sort::Int, Self::Int { min, max }) => {
                let lo = i32::try_from(*min).ok()?;
                let hi = i32::try_from(*max).ok()?;
                (lo <= hi && hi.abs_diff(lo) < INT_SET as u32)
                    .then(|| (lo..=hi).map(|i| tree.int(i)).collect())
            }
            (Sort::Model | Sort::Str, Self::Atom(Some(values))) => Some(values.clone()),
            (Sort::Model | Sort::Str, _) => {
                let values = u.values(Kind::of(sort)?);
                (values.len() <= INT_SET).then(|| values.to_vec())
            }
            (Sort::Seq(t), Self::Tuple(xs)) => {
                let columns = xs
                    .iter()
                    .map(|x| x.finite(t, u, tree))
                    .collect::<Option<Vec<_>>>()?;
                product(&columns)?.map(|row| tree.seq(row).ok()).collect()
            }
            (Sort::Tuple(ts), Self::Tuple(xs)) if ts.len() == xs.len() => {
                let columns = ts
                    .iter()
                    .zip(xs)
                    .map(|(t, x)| x.finite(t, u, tree))
                    .collect::<Option<Vec<_>>>()?;
                product(&columns)?.map(|row| tree.seq(row).ok()).collect()
            }
            (Sort::Record(fs), Self::Record(xs)) => {
                let names = fs
                    .keys()
                    .map(|n| tree.names().get(n))
                    .collect::<Option<Vec<_>>>()?;
                let columns = fs
                    .iter()
                    .map(|(n, t)| xs.get(n)?.finite(t, u, tree))
                    .collect::<Option<Vec<_>>>()?;
                product(&columns)?
                    .map(|row| tree.record(names.iter().cloned().zip(row).collect()).ok())
                    .collect()
            }
            (Sort::Variants(rows), Self::Record(_)) => {
                let mut values = Vec::new();
                for row in rows {
                    values.extend(self.finite(&Sort::Record(row.clone()), u, tree)?);
                    if values.len() > INT_SET {
                        return None;
                    }
                }
                Some(values)
            }
            (
                Sort::Seq(t),
                Self::Seq {
                    max_len: Some(n),
                    elem,
                },
            ) if (*n as usize) < INT_SET => {
                let elems = elem.finite(t, u, tree)?;
                let mut values = Vec::new();
                for len in 0..=*n as usize {
                    let rows = ops::product_rows(
                        vec![elems.as_slice(); len],
                        INT_SET - values.len(),
                        "a temporary sequence universe",
                    )
                    .ok()?;
                    for row in rows {
                        values.push(tree.seq(row).ok()?);
                    }
                }
                Some(values)
            }
            (Sort::Set(t), Self::Set(elem)) => {
                let members = elem.finite(t, u, tree)?;
                if members.len() > INT_SET.ilog2() as usize {
                    return None;
                }
                let base = tree.set(members).ok()?;
                let subsets = ops::subset::<_, OpError>(tree, &base).ok()?;
                let Node::Set(values) = subsets.node() else {
                    return None;
                };
                Some(values.to_vec())
            }
            (Sort::Function { dom, range }, Self::Fun(info)) => {
                let keys = u.keys(u.keys_of(dom)?);
                if keys.len() > MAX_UNIVERSE {
                    return None;
                }
                let mut cells = vec![None];
                cells.extend(info.finite(range, u, tree)?.into_iter().map(Some));
                let rows = ops::product_rows(
                    vec![cells.as_slice(); keys.len()],
                    INT_SET,
                    "a temporary function universe",
                )
                .ok()?;
                rows.map(|row| {
                    let entries = keys
                        .iter()
                        .zip(row)
                        .filter_map(|(k, v)| v.map(|v| (k.clone(), v)))
                        .collect();
                    tree.function(entries).ok()
                })
                .collect()
            }
            _ => None,
        }
    }

    pub(in crate::pipeline::lower) fn seq_len(&self) -> Option<u32> {
        match self {
            Self::Bottom => Some(0),
            Self::Seq { max_len, .. } => *max_len,
            Self::Tuple(xs) => Some(u32::try_from(xs.len()).unwrap_or(u32::MAX)),
            Self::Unknown
            | Self::Bool
            | Self::Int { .. }
            | Self::Atom(_)
            | Self::Record(_)
            | Self::Set(_)
            | Self::Fun(_) => None,
        }
    }

    pub(in crate::pipeline::lower) fn seq_elem(&self) -> Self {
        match self {
            Self::Bottom => Self::Bottom,
            Self::Seq { elem, .. } => (**elem).clone(),
            Self::Tuple(xs) => xs.iter().fold(Self::Bottom, |acc, x| acc.join(x)),
            Self::Unknown
            | Self::Bool
            | Self::Int { .. }
            | Self::Atom(_)
            | Self::Record(_)
            | Self::Set(_)
            | Self::Fun(_) => Self::Unknown,
        }
    }

    pub(in crate::pipeline::lower) fn set_elem(&self) -> Self {
        match self {
            Self::Bottom => Self::Bottom,
            Self::Set(e) => (**e).clone(),
            Self::Unknown
            | Self::Bool
            | Self::Int { .. }
            | Self::Atom(_)
            | Self::Seq { .. }
            | Self::Tuple(_)
            | Self::Record(_)
            | Self::Fun(_) => Self::Unknown,
        }
    }
}
