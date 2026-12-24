//! The domains of functions and the possible members of sets known before the search runs,
//! which a sort leaves out
//!
//! A variable whose layout is a function on fixed keys holds one on those keys in every state,
//! and an `EXCEPT` never changes a domain. The specializer reads these domains to leave out a
//! test it can answer, and the verifier derives the same ones to check that it may

use std::collections::HashMap;
use std::rc::Rc;

use warpspec_value::canon::{CanonValue, Node, Read, Reader};

use super::{CoreBinOp, CoreExpr, CoreVal, Domain, TempId};
use crate::pipeline::types::{Collect, LayoutPlan, SetOp, SetSource, VarRepr};

/// The function domains of one value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Domains {
    /// A function on exactly these keys
    Function {
        keys: Rc<[CanonValue]>,
        range: Option<Rc<Domains>>,
    },
    /// A set of some of these members
    Set(Rc<[CanonValue]>),
    /// The parts of a tuple
    Tuple(Vec<Option<Rc<Domains>>>),
    /// The fields of a record
    Record(Vec<(String, Option<Rc<Domains>>)>),
}

impl Domains {
    fn of(r: &VarRepr) -> Option<Rc<Domains>> {
        Some(Rc::new(match r {
            VarRepr::Function { keys, range } => Domains::Function {
                keys: keys.clone().into(),
                range: Self::of(range),
            },
            VarRepr::Tuple(xs) => Domains::Tuple(xs.iter().map(Self::of).collect()),
            VarRepr::Record(fs) => {
                Domains::Record(fs.iter().map(|(n, x)| (n.clone(), Self::of(x))).collect())
            }
            VarRepr::BitSet { universe, .. } => Domains::Set(universe.clone().into()),
            VarRepr::SparseSet { elem, .. } => match &**elem {
                VarRepr::Enum { values, .. } => Domains::Set(values.clone().into()),
                VarRepr::Bool
                | VarRepr::Int { .. }
                | VarRepr::BitSet { .. }
                | VarRepr::SparseSet { .. }
                | VarRepr::Seq { .. }
                | VarRepr::Map { .. }
                | VarRepr::Tuple(_)
                | VarRepr::Record(_)
                | VarRepr::Function { .. }
                | VarRepr::Interned => return None,
            },
            VarRepr::Bool
            | VarRepr::Int { .. }
            | VarRepr::Enum { .. }
            | VarRepr::Seq { .. }
            | VarRepr::Map { .. }
            | VarRepr::Interned => return None,
        }))
    }

    /// The domains each variable of `layout` has in every state
    pub fn of_layout(layout: &LayoutPlan) -> Vec<Option<Rc<Domains>>> {
        (layout.schema.vars.iter())
            .map(|v| Self::of(&v.repr))
            .collect()
    }

    fn part(&self, key: &CoreVal) -> Option<Rc<Domains>> {
        match self {
            Domains::Function { range, .. } => range.clone(),
            Domains::Set(_) => None,
            Domains::Tuple(xs) => xs.get(position(key)?)?.clone(),
            Domains::Record(fs) => {
                let name = name(key)?;
                fs.iter().find(|(n, _)| n == name)?.1.clone()
            }
        }
    }

    /// The domains with the part at `key` replaced by a value of domains `value`
    fn replaced(&self, key: &CoreVal, value: Option<Rc<Domains>>) -> Domains {
        let mut out = self.clone();
        match &mut out {
            Domains::Set(_) => {}
            Domains::Function { range, .. } => {
                if *range != value {
                    *range = None;
                }
            }
            Domains::Tuple(xs) => match position(key).and_then(|i| xs.get_mut(i)) {
                Some(x) => *x = value,
                None => xs.fill(None),
            },
            Domains::Record(fs) => {
                let name = name(key);
                match fs.iter_mut().find(|(n, _)| Some(n.as_str()) == name) {
                    Some((_, x)) => *x = value,
                    None => fs.iter_mut().for_each(|(_, x)| *x = None),
                }
            }
        }
        out
    }
}

/// The place a constant index names in a tuple
fn position(key: &CoreVal) -> Option<usize> {
    let CoreVal::Static(key) = key else {
        return None;
    };
    let Node::Int(i) = key.node() else {
        return None;
    };
    usize::try_from(i).ok()?.checked_sub(1)
}

/// The field a constant string names in a record
fn name(key: &CoreVal) -> Option<&str> {
    let CoreVal::Static(key) = key else {
        return None;
    };
    let Node::Str(s) = key.node() else {
        return None;
    };
    Some(Reader.str_text(s))
}

/// The domains of the temporaries bound so far
#[derive(Debug, Default)]
pub struct KnownDomains {
    vars: Vec<Option<Rc<Domains>>>,
    temps: HashMap<TempId, Rc<Domains>>,
}

impl KnownDomains {
    /// No temporary bound yet, in a program whose variables have the domains `vars`
    pub fn new(vars: Vec<Option<Rc<Domains>>>) -> Self {
        KnownDomains {
            vars,
            temps: HashMap::new(),
        }
    }

    /// The domains each variable has in every state
    pub fn vars(&self) -> &[Option<Rc<Domains>>] {
        &self.vars
    }

    /// Records the domains of the value of `e`, which `dst` binds
    pub fn bind(&mut self, dst: TempId, e: &CoreExpr) {
        if let Some(d) = self.of_expr(e) {
            self.temps.insert(dst, d);
        }
    }

    /// The keys of the function `v` when they are known
    pub fn keys(&self, v: &CoreVal) -> Option<&Rc<[CanonValue]>> {
        let CoreVal::Dynamic(t, _) = v else {
            return None;
        };
        match &**self.temps.get(t)? {
            Domains::Function { keys, .. } => Some(keys),
            Domains::Set(_) | Domains::Tuple(_) | Domains::Record(_) => None,
        }
    }

    /// Every member the set `v` may hold when they are known
    pub fn members(&self, v: &CoreVal) -> Option<&Rc<[CanonValue]>> {
        let CoreVal::Dynamic(t, _) = v else {
            return None;
        };
        match &**self.temps.get(t)? {
            Domains::Set(members) => Some(members),
            Domains::Function { .. } | Domains::Tuple(_) | Domains::Record(_) => None,
        }
    }

    fn of_val(&self, v: &CoreVal) -> Option<Rc<Domains>> {
        match v {
            CoreVal::Dynamic(t, _) => self.temps.get(t).cloned(),
            CoreVal::Static(_) => None,
        }
    }

    /// A set taken out of another holds only members of that one
    fn of_source(&self, source: &SetSource) -> Option<Rc<Domains>> {
        match source {
            SetSource::Combine(SetOp::Intersect, from, CoreVal::Static(kept)) => {
                let Node::Set(kept) = kept.node() else {
                    return None;
                };
                let from = self.of_set(from)?;
                let Domains::Set(members) = &*from else {
                    return None;
                };
                let both = members.iter().filter(|x| kept.contains(x)).cloned();
                Some(Rc::new(Domains::Set(both.collect())))
            }
            SetSource::Combine(SetOp::Intersect | SetOp::Difference, from, _) => self.of_set(from),
            SetSource::Comprehension {
                kind: Collect::Filter,
                plan,
                ..
            } => match &plan.bounds[..] {
                [bound] => match &bound.domain {
                    Domain::Set(from) => self.of_set(from),
                    Domain::Interval { .. } => None,
                },
                _ => None,
            },
            SetSource::Combine(SetOp::Union, ..)
            | SetSource::Comprehension {
                kind: Collect::Map, ..
            }
            | SetSource::Listed(_)
            | SetSource::Flatten(_)
            | SetSource::Power(_) => None,
        }
    }

    /// The domains of the set `v`, none for a value of another kind
    fn of_set(&self, v: &CoreVal) -> Option<Rc<Domains>> {
        self.of_val(v).filter(|d| matches!(**d, Domains::Set(_)))
    }

    fn of_expr(&self, e: &CoreExpr) -> Option<Rc<Domains>> {
        match e {
            CoreExpr::Val(v) => self.of_val(v),
            CoreExpr::ReadVar(x) | CoreExpr::ReadPrime(x) => self.vars.get(x.index())?.clone(),
            CoreExpr::Binary(CoreBinOp::Apply, f, k) => self.of_val(f)?.part(k),
            CoreExpr::Except { base, key, value } => Some(Rc::new(
                self.of_val(base)?.replaced(key, self.of_val(value)),
            )),
            CoreExpr::Set(set) => self.of_source(&set.source),
            CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::First(_)
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
            | CoreExpr::Insert { .. }
            | CoreExpr::InternOp { .. } => None,
        }
    }
}
