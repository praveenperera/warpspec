//! How TLC holds the sets a state variable stores inside its records, tuples and functions.
//! TLC keeps a `SubsetValue` or another lazy set as the action built it wherever it sits in
//! the state, so `m \notin s.a` raises TLC's error testing a model value against
//! `SUBSET {1}` stored in a record field. The state's packed layout lists every set, so each
//! place a set is stored is followed from the values Init and Next store to the values a
//! read decodes, and a read that cannot follow the place stops

use super::{Gen, SetX, V, VarSetRep};
use crate::univ::{R, Value};
use std::collections::HashMap;

/// How TLC holds the sets stored at one place of a state variable's value and the places
/// inside it, joined over every value the staged Init and Next store there
/// (`Gen::branch_set_reps`, `Gen::tag_nested_sets`)
#[derive(Clone, Debug, Default)]
pub(crate) enum NestedReps {
    /// No value stored at this place has been seen yet, so joining leaves the other side
    #[default]
    Unwritten,
    /// Every set stored at this place or inside it is listed
    Listed,
    /// Sets are stored at this place, held as the rep says; their own members are not
    /// followed, as a read binds them from the set's listed universe
    Set(VarSetRep),
    /// A record, tuple or function over constant keys: each key's place, sorted by key
    Keys(Vec<(Value, NestedReps)>),
    /// Places the generator does not follow, such as a function's images at runtime keys,
    /// where a set TLC holds otherwise than listed may be stored
    Unknown,
}

impl NestedReps {
    /// The reps of a place that stores the values of `self` and of `other`
    pub(crate) fn join(self, other: NestedReps) -> NestedReps {
        use NestedReps::*;
        match (self, other) {
            (Unwritten, x) | (x, Unwritten) => x,
            (Unknown, _) | (_, Unknown) => Unknown,
            (Listed, Listed) => Listed,
            // a listed write is evidence against every lazy form stored here, so a read never
            // replaces or tags the decoded value as another write held it
            (Listed, Set(r)) | (Set(r), Listed) => Set(r.join(VarSetRep::Enum)),
            (Listed, Keys(ks)) | (Keys(ks), Listed) => {
                Keys(ks.into_iter().map(|(k, r)| (k, r.join(Listed))).collect())
            }
            (Set(a), Set(b)) => Set(a.join(b)),
            (Keys(a), Keys(b)) => {
                // a key one side leaves out is a place that side holds listed
                let at = |ks: &[(Value, NestedReps)], k: &Value| {
                    ks.binary_search_by(|(x, _)| x.cmp(k))
                        .map_or(Listed, |i| ks[i].1.clone())
                };
                let mut keys: Vec<Value> = a.iter().chain(&b).map(|(k, _)| k.clone()).collect();
                keys.sort();
                keys.dedup();
                Keys(
                    keys.into_iter()
                        .map(|k| {
                            let r = at(&a, &k).join(at(&b, &k));
                            (k, r)
                        })
                        .collect(),
                )
            }
            // a place stores a set in one value and a record or function in another
            (Set(_), Keys(_)) | (Keys(_), Set(_)) => Unknown,
        }
    }

    /// Whether every set stored at this place or inside it is listed, so a read stages it
    /// as the packed layout decodes it
    pub(crate) fn is_listed(&self) -> bool {
        match self {
            NestedReps::Unwritten | NestedReps::Listed => true,
            NestedReps::Set(r) => matches!(r, VarSetRep::Empty | VarSetRep::Enum),
            NestedReps::Keys(ks) => ks.iter().all(|(_, r)| r.is_listed()),
            NestedReps::Unknown => false,
        }
    }

    /// Whether a read of a place held as `self` stages as one held as `other`
    pub(crate) fn reads_as(&self, other: &NestedReps) -> bool {
        use NestedReps::*;
        if self.is_listed() || other.is_listed() {
            return self.is_listed() && other.is_listed();
        }
        match (self, other) {
            (Set(a), Set(b)) => a.reads_as(b),
            (Keys(a), Keys(b)) => {
                let at = |ks: &[(Value, NestedReps)], k: &Value| {
                    ks.iter()
                        .find(|(x, _)| x == k)
                        .map_or(NestedReps::Listed, |(_, r)| r.clone())
                };
                a.iter().chain(b).all(|(k, _)| at(a, k).reads_as(&at(b, k)))
            }
            (Unknown, Unknown) => true,
            _ => false,
        }
    }

    /// How many places this tree follows, which bounds how often the reps settling move
    pub(crate) fn places(&self) -> usize {
        match self {
            NestedReps::Keys(ks) => ks.iter().map(|(_, r)| r.places()).sum::<usize>().max(1),
            _ => 1,
        }
    }

    /// The place at key `k` of this record, tuple or function's places
    fn at(&self, k: &Value) -> &NestedReps {
        const LISTED: NestedReps = NestedReps::Listed;
        match self {
            NestedReps::Keys(ks) => ks
                .binary_search_by(|(x, _)| x.cmp(k))
                .map_or(&LISTED, |i| &ks[i].1),
            _ => &LISTED,
        }
    }
}

/// Whether constant `c` holds, inside a record, tuple or function, a set TLC holds otherwise
/// than listed, found without allocating so the common listed value costs a walk
fn cv_nests_lazy(c: &Value) -> bool {
    match c {
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| cv_place_lazy(x)),
        Value::Seq(xs, _) => xs.iter().any(cv_place_lazy),
        Value::Fun(kv, _) => kv.iter().any(|(_, x)| cv_place_lazy(x)),
        _ => false,
    }
}

/// Whether constant `c`, stored at a place, is or holds a set TLC holds otherwise than listed
fn cv_place_lazy(c: &Value) -> bool {
    matches!(c, Value::Lazy(_)) || cv_nests_lazy(c)
}

/// Whether `v` is a set value, whose own members a nested place does not follow
fn is_set_value(v: &V) -> bool {
    matches!(
        v,
        V::Set(..) | V::C(Value::Set(_) | Value::Lazy(_)) | V::Elems(_) | V::Sparse(..) | V::X(_)
    )
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// How TLC holds the sets inside the value `v` state variable `var` stores, place by
    /// place; the set `v` itself is `stored_set_rep`'s
    pub(crate) fn nested_set_reps(&self, var: &str, v: &V) -> NestedReps {
        let keyed = |parts: Vec<(Value, NestedReps)>| {
            let mut ks: Vec<(Value, NestedReps)> =
                parts.into_iter().filter(|(_, r)| !r.is_listed()).collect();
            if ks.is_empty() {
                return NestedReps::Listed;
            }
            ks.sort_by(|a, b| a.0.cmp(&b.0));
            NestedReps::Keys(ks)
        };
        match v {
            V::C(c) => self.nested_set_reps_cv(var, c),
            V::Rec(fs) | V::Var(_, _, fs) => keyed(
                fs.iter()
                    .map(|(n, x)| (self.order.string(n.clone()), self.place_set_reps(var, x)))
                    .collect(),
            ),
            V::Tup(xs) => keyed(
                (1..)
                    .zip(xs)
                    .map(|(i, x)| (Value::Int(i), self.place_set_reps(var, x)))
                    .collect(),
            ),
            V::Fun(kv) => keyed(
                kv.iter()
                    .map(|(k, x)| (k.clone(), self.place_set_reps(var, x)))
                    .collect(),
            ),
            V::Map { keys, vals, .. } => keyed(
                keys.list
                    .iter()
                    .zip(vals)
                    .map(|(k, x)| (k.clone(), self.place_set_reps(var, x)))
                    .collect(),
            ),
            // images at keys known only at run time: one place for all of them, which a
            // read cannot follow where it holds a set TLC holds otherwise than listed
            V::RtFun(f) => {
                let all = f.images().fold(NestedReps::Unwritten, |acc, x| {
                    acc.join(self.place_set_reps(var, x))
                });
                if all.is_listed() {
                    NestedReps::Listed
                } else {
                    NestedReps::Unknown
                }
            }
            // an enum leaf is one of its universe's values
            V::E(u, _) => u.list.iter().fold(NestedReps::Unwritten, |acc, c| {
                acc.join(self.nested_set_reps_cv(var, c))
            }),
            _ => NestedReps::Listed,
        }
    }

    /// The reps of the place holding `x`: a set's own, or those of the places inside it
    fn place_set_reps(&self, var: &str, x: &V) -> NestedReps {
        if let V::E(u, _) = x {
            return u.list.iter().fold(NestedReps::Unwritten, |acc, c| {
                acc.join(self.place_set_reps_cv(var, c))
            });
        }
        if is_set_value(x) {
            return NestedReps::Set(self.stored_set_rep(var, x));
        }
        self.nested_set_reps(var, x)
    }

    /// `nested_set_reps` of a constant
    fn nested_set_reps_cv(&self, var: &str, c: &Value) -> NestedReps {
        if !cv_nests_lazy(c) {
            return NestedReps::Listed;
        }
        let parts: Vec<(Value, NestedReps)> = match c {
            Value::Rec(fs, _) => fs
                .iter()
                .map(|(n, x)| (Value::Str(n.clone()), self.place_set_reps_cv(var, x)))
                .collect(),
            Value::Seq(xs, _) => (1..)
                .zip(xs)
                .map(|(i, x)| (Value::Int(i), self.place_set_reps_cv(var, x)))
                .collect(),
            Value::Fun(kv, _) => kv
                .iter()
                .map(|(k, x)| (k.clone(), self.place_set_reps_cv(var, x)))
                .collect(),
            _ => return NestedReps::Listed,
        };
        let mut ks: Vec<(Value, NestedReps)> =
            parts.into_iter().filter(|(_, r)| !r.is_listed()).collect();
        ks.sort_by(|a, b| a.0.cmp(&b.0));
        NestedReps::Keys(ks)
    }

    /// `place_set_reps` of a constant
    fn place_set_reps_cv(&self, var: &str, c: &Value) -> NestedReps {
        match c {
            Value::Set(_) | Value::Lazy(_) => {
                NestedReps::Set(self.stored_set_rep(var, &V::C(c.clone())))
            }
            _ => self.nested_set_reps_cv(var, c),
        }
    }

    /// The reps inside the members of a set `var \in S` stores one per initial state,
    /// joined over every member
    pub(crate) fn members_nested_reps(&self, var: &str, members: &[Value]) -> NestedReps {
        let reps = members
            .iter()
            .filter(|c| cv_nests_lazy(c))
            .fold(NestedReps::Unwritten, |acc, c| {
                acc.join(self.nested_set_reps_cv(var, c))
            });
        // a listed member is a write too, which the lazy forms other members store must join;
        // joining it once stands for every listed member
        if members.iter().all(cv_nests_lazy) {
            reps
        } else {
            reps.join(NestedReps::Listed)
        }
    }

    /// How TLC holds the sets inside state variable `x`, as `Gen::settle_var_set_reps`
    /// last set it; unwritten, which reads as listed, before then
    pub(crate) fn var_nested_reps(&self, x: &str) -> NestedReps {
        self.var_nested_reps
            .borrow()
            .get(x)
            .cloned()
            .unwrap_or_default()
    }

    /// Tags each set read from state variable `var` inside its records, tuples and
    /// functions with how TLC holds it, as `tag_state_set` tags the variable's own set;
    /// stops where a place holding a set TLC holds otherwise than listed reads as a value
    /// whose parts the generator does not follow
    pub(crate) fn tag_nested_sets(&self, var: &str, x: V) -> R<V> {
        let reps = self.var_nested_reps(var);
        if reps.is_listed() {
            return Ok(x);
        }
        self.tag_nested(var, x, &reps)
    }

    fn tag_nested(&self, var: &str, x: V, reps: &NestedReps) -> R<V> {
        if reps.is_listed() {
            return Ok(x);
        }
        let opaque = |x: &V| -> R<V> {
            Err(format!(
                "state variable {var} stores a set TLC holds otherwise than listed inside a \
                 value read as {:.120}, whose parts the generator does not follow",
                format!("{x:?}")
            )
            .into())
        };
        match reps {
            NestedReps::Unwritten | NestedReps::Listed => Ok(x),
            NestedReps::Unknown => opaque(&x),
            NestedReps::Set(rep) => {
                if !matches!(
                    x,
                    V::Set(..) | V::C(Value::Set(_)) | V::Sparse(..) | V::E(..)
                ) {
                    return opaque(&x);
                }
                if let VarSetRep::ConstLazy(val) = rep {
                    // every value stored here is this constant, so it is the value read
                    return Ok((**val).clone());
                }
                Ok(match rep.tag() {
                    Some(rep) => V::X(Box::new(SetX::Tagged {
                        set: Box::new(x),
                        rep,
                    })),
                    None => x,
                })
            }
            NestedReps::Keys(_) => match x {
                V::Rec(fs) => Ok(V::Rec(self.tag_fields(var, fs, reps)?)),
                V::Var(u, c, fs) => Ok(V::Var(u, c, self.tag_fields(var, fs, reps)?)),
                V::Tup(xs) => Ok(V::Tup(
                    (1..)
                        .zip(xs)
                        .map(|(i, x)| self.tag_nested(var, x, reps.at(&Value::Int(i))))
                        .collect::<R<_>>()?,
                )),
                V::Fun(kv) => Ok(V::updated(
                    &kv,
                    kv.iter()
                        .cloned()
                        .map(|(k, x)| {
                            let x = self.tag_nested(var, x, reps.at(&k))?;
                            Ok((k, x))
                        })
                        .collect::<R<_>>()?,
                )),
                V::Map {
                    keys,
                    dom,
                    vals,
                    repr,
                } => {
                    let vals = keys
                        .list
                        .iter()
                        .zip(vals)
                        .map(|(k, x)| self.tag_nested(var, x, reps.at(k)))
                        .collect::<R<_>>()?;
                    Ok(V::Map {
                        keys,
                        dom,
                        vals,
                        repr,
                    })
                }
                // a value with no state in it: its parts, each a constant
                V::C(c @ (Value::Rec(_, _) | Value::Seq(_, _) | Value::Fun(_, _))) => {
                    let parts = match c {
                        Value::Rec(fs, _) => V::Rec(
                            fs.into_iter()
                                .map(|(n, x)| (n.to_string(), V::C(x)))
                                .collect(),
                        ),
                        Value::Seq(xs, _) => V::Tup(xs.into_iter().map(V::C).collect()),
                        Value::Fun(kv, _) => {
                            V::updated(&kv, kv.iter().cloned().map(|(k, x)| (k, V::C(x))).collect())
                        }
                        _ => unreachable!(),
                    };
                    self.tag_nested(var, parts, reps)
                }
                x => opaque(&x),
            },
        }
    }

    fn tag_fields(
        &self,
        var: &str,
        fs: Vec<(String, V)>,
        reps: &NestedReps,
    ) -> R<Vec<(String, V)>> {
        fs.into_iter()
            .map(|(n, x)| {
                let x = self.tag_nested(var, x, reps.at(&self.order.string(n.clone())))?;
                Ok((n, x))
            })
            .collect()
    }
}

/// Joins the nested reps `r` of variable `var` into `all`
pub(crate) fn join_nested(all: &mut HashMap<String, NestedReps>, var: &str, r: NestedReps) {
    let now = match all.remove(var) {
        Some(o) => o.join(r),
        None => r,
    };
    all.insert(var.to_string(), now);
}
