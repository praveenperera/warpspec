//! The form two values of one sort share, where an operation needs both alike

use std::collections::BTreeMap;
use std::fmt;

use warpspec_value::canon::Tree;

use super::super::stop::LR;
use super::collect::variant_domain;
use super::sequence::SeqSpec;
use super::{Kind, Rep, Universes, index, join};
use crate::pipeline::types::{DeclineReason, DeclineRule};

/// Two register forms that no third one holds the values of
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct NoCommonForm {
    left: Rep,
    right: Rep,
}

impl fmt::Display for NoCommonForm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { left, right } = self;
        write!(f, "no register form holds both {left:?} and {right:?}")
    }
}

impl From<NoCommonForm> for DeclineReason {
    fn from(why: NoCommonForm) -> Self {
        DeclineRule::IncompatibleRegisterForm.with_detail(why.to_string())
    }
}

impl Rep {
    pub(super) fn form(&self, u: &Universes) -> join::Form {
        use join::Form;
        match self {
            Rep::Handle => Form::Handle,
            Rep::Bool => Form::Scalar(Kind::Bool),
            Rep::Int => Form::Scalar(Kind::Int),
            Rep::Atom(k) => Form::Scalar(*k),
            Rep::Set(k) => Form::Bits(*k, u32::try_from(u.values(*k).len()).unwrap_or(u32::MAX)),
            Rep::Mask(id) => Form::Mask(u.universe(*id).len()),
            Rep::Members(_, cap) => Form::Members(*cap),
            Rep::Seq(_, spec) => Form::Sequence(spec.cap),
            Rep::Tuple(_) => Form::Tuple,
            Rep::Record(_) | Rep::Variants(_) => Form::Record,
            Rep::Fun(..) | Rep::Graph(..) => Form::Function,
        }
    }
}

/// A common register form that can hold either operand without narrowing.
pub(in crate::pipeline::lower) fn meet_rep(
    u: &Universes,
    tree: &Tree,
    ra: Rep,
    rb: Rep,
) -> LR<Rep> {
    use join::Join;
    let meet = |a, b| meet_rep(u, tree, a, b);
    let none = NoCommonForm {
        left: ra.clone(),
        right: rb.clone(),
    };
    let incompatible = || DeclineReason::from(none.clone());
    let elem = |r| match r {
        Rep::Mask(id) => Ok(u.universe(id).rep().clone()),
        Rep::Members(e, _) | Rep::Seq(e, _) => Ok(*e),
        Rep::Set(Kind::Bool) => Ok(Rep::Bool),
        Rep::Set(Kind::Int) => Ok(Rep::Int),
        Rep::Set(k @ (Kind::Str | Kind::Model | Kind::Symbol)) => Ok(Rep::Atom(k)),
        Rep::Handle
        | Rep::Bool
        | Rep::Int
        | Rep::Atom(_)
        | Rep::Tuple(_)
        | Rep::Record(_)
        | Rep::Variants(_)
        | Rep::Fun(..)
        | Rep::Graph(..) => super::super::stop::bug("missing element form for comparison"),
    };
    let decision = match (&ra, &rb) {
        (Rep::Mask(a), Rep::Mask(b)) if a == b => return Ok(ra),
        (Rep::Mask(a), Rep::Mask(b)) => {
            join::masks(u.universe(*a).values(), u.universe(*b).values())
        }
        _ => join::decide(ra.form(u), rb.form(u), u.has_arena()),
    };
    match decision {
        Join::Left => return Ok(ra),
        Join::Right => return Ok(rb),
        Join::Incompatible => return Err(incompatible().into()),
        _ if ra == rb => return Ok(ra),
        Join::Members(cap) => {
            return Ok(Rep::Members(
                Box::new(meet(elem(ra)?, elem(rb)?)?),
                index(cap)?,
            ));
        }
        Join::Sequence(cap) => {
            return Ok(Rep::Seq(
                Box::new(meet(elem(ra)?, elem(rb)?)?),
                SeqSpec::unpacked(cap),
            ));
        }
        Join::Structural => {}
    }
    Ok(match (ra, rb) {
        (Rep::Fun(k, x), Rep::Fun(l, y)) if k == l => Rep::Fun(k, Box::new(meet(*x, *y)?)),
        (Rep::Graph(k, x, m), Rep::Graph(l, y, n)) if k == l => {
            Rep::Graph(k, Box::new(meet(*x, *y)?), m.max(n))
        }
        // any function has room in the list for as many keys as it has slots
        (Rep::Graph(k, entry, m), Rep::Fun(l, y)) | (Rep::Fun(l, y), Rep::Graph(k, entry, m))
            if k == l =>
        {
            let (key, value) = Rep::entry(&entry).ok_or_else(incompatible)?;
            let value = meet(value.clone(), *y)?;
            let entry = Rep::Tuple(vec![key.clone(), value]);
            Rep::Graph(k, Box::new(entry), m.max(index(u.keys(l).len())?))
        }
        (Rep::Tuple(ts), Rep::Seq(e, spec)) | (Rep::Seq(e, spec), Rep::Tuple(ts)) => {
            let cap = spec.cap.max(index(ts.len())?);
            let mut items = ts.into_iter();
            let first = if spec.cap == 0 {
                items.next().ok_or_else(incompatible)?
            } else {
                *e
            };
            let elem = items.try_fold(first, meet)?;
            Rep::Seq(Box::new(elem), SeqSpec::unpacked(cap))
        }
        (Rep::Tuple(xs), Rep::Tuple(ys)) if xs.len() == ys.len() => Rep::Tuple(
            xs.into_iter()
                .zip(ys)
                .map(|(x, y)| meet(x, y))
                .collect::<LR<_>>()?,
        ),
        (Rep::Record(xs), Rep::Record(ys))
            if xs.len() == ys.len() && xs.iter().zip(&ys).all(|((a, _), (b, _))| a == b) =>
        {
            Rep::Record(
                xs.into_iter()
                    .zip(ys)
                    .map(|((n, x), (_, y))| Ok((n, meet(x, y)?)))
                    .collect::<LR<_>>()?,
            )
        }
        (a @ (Rep::Record(_) | Rep::Variants(_)), b @ (Rep::Record(_) | Rep::Variants(_))) => {
            let rows = |r| {
                if let Rep::Variants(rows) = r {
                    rows
                } else {
                    vec![r]
                }
            };
            let mut cases = BTreeMap::new();
            for row in rows(a).into_iter().chain(rows(b)) {
                let Rep::Record(fields) = &row else {
                    return super::super::stop::bug("a variant without a record");
                };
                let key = variant_domain(
                    fields
                        .iter()
                        .map(|(name, _)| tree.names().get(name).map(|n| n.rank())),
                )?;
                let merged = match cases.remove(&key) {
                    Some(prev) => meet(prev, row)?,
                    None => row,
                };
                cases.insert(key, merged);
            }
            Rep::Variants(cases.into_values().collect())
        }
        _ => return Err(incompatible().into()),
    })
}
