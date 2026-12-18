//! TLA+'s `x \in S` as TLC evaluates it. TLC stops on comparing `x` with a member of `S` of
//! a kind it cannot compare, such as an integer with a string, also inside tuples, records
//! and sets, and on testing a value against a described set it has no shape for, such as a
//! record against a product. `Gen::mem` raises these errors wherever TLC does; `Gen::holds`
//! is the same test without them, for the generator's own case splits, such as which member
//! of a universe a value is, which TLC never makes
//!
//! TLC searches a listed set's members in an order the generator does not always know: the
//! order a literal lists them in, or the order it sorts them in. Where every member TLC may
//! compare `x` with stops it, TLC stops whatever the order; where none does, it never stops.
//! Anything between depends on that order, and the run stops as one it cannot reproduce.
//! A set TLC tests as it was just built, by a literal or `Permutations`, it searches member
//! by member, asking each member (see [`Search`])

use super::{
    Clash, Cx, Gen, IntDomain, Kind, TlcOrder, Top, V, Why, bv, clash, clash_error, cv_tlc_eq,
    holds_map, sort_stops, top, top_cv,
};
use crate::stage::Raise;
use crate::univ::Staged;
use crate::univ::{
    Lazy, R, Value, demote_module_err, eval_error, model_type, module_error, raise_of,
};

impl super::Frames {
    /// Bind a projected member without losing the work owed by its source
    pub(super) fn bind_member<'a>(
        &self,
        env: &super::Env<'a>,
        name: &str,
        member: super::Carried<V>,
    ) -> super::Env<'a> {
        self.bind_with_meta(
            env,
            name,
            member.map(super::Bind::Val),
            super::OriginTree::default(),
            super::BindingForm::default(),
            super::InstanceRole::Plain,
        )
    }
}

/// Whether `x` is an untyped model value, which TLC finds outside any set of another kind
/// rather than stopping
pub(crate) fn untyped(x: &Value) -> bool {
    matches!(x, Value::Model(m) if model_type(m).is_none())
}

/// Whether a listed set of constants `xs` has the same membership result regardless of the
/// order TLC searches its elements in: 0 or 1 element, all untyped model values, all typed
/// model values of one type, or all of one comparable scalar/aggregate `Shape`
pub(crate) fn uniform_set(xs: &[Value]) -> bool {
    if xs.len() <= 1 || xs.iter().all(untyped) {
        return true;
    }
    if let Some(Value::Model(first)) = xs.first()
        && let Some(ty) = model_type(first)
        && xs
            .iter()
            .all(|c| matches!(c, Value::Model(m) if model_type(m) == Some(ty)))
    {
        return true;
    }
    Shape::common(xs).is_some()
}

/// What TLC tests of a record against a record set: both field lists sorted in its order of
/// field names, then each position's name and value together, stopping at the first whose
/// names differ or whose value is outside its set
pub(crate) struct FieldTests<T, S> {
    /// Each value with its field's set, in the order TLC tests them, up to the first
    /// position whose names differ
    pub(crate) pairs: Vec<(T, S)>,
    /// Whether TLC reaches a position whose names differ, or finds the field counts differ
    /// before testing anything, so the record is outside once every pair is inside
    pub(crate) differs: bool,
}

/// `FieldTests` of record fields `rf` against record set fields `fs`, each in any order;
/// an error where TLC's order of the names is not known (`TlcOrder::fields`)
pub(crate) fn field_tests<T, S>(
    ord: &TlcOrder,
    rf: Vec<(String, T)>,
    fs: Vec<(String, S)>,
) -> R<FieldTests<T, S>> {
    if rf.len() != fs.len() {
        return Ok(FieldTests {
            pairs: Vec::new(),
            differs: true,
        });
    }
    fn sorted<X>(ord: &TlcOrder, xs: Vec<(String, X)>) -> R<Vec<(String, X)>> {
        let names: Vec<&str> = xs.iter().map(|(n, _)| n.as_str()).collect();
        let order = ord.fields(&names).ok_or_else(|| {
            format!("record fields {names:?}, whose order TLC compares them in is not known")
        })?;
        let mut slots: Vec<Option<(String, X)>> = xs.into_iter().map(Some).collect();
        Ok(order.into_iter().filter_map(|i| slots[i].take()).collect())
    }
    let mut pairs = Vec::new();
    for ((a, v), (b, s)) in sorted(ord, rf)?.into_iter().zip(sorted(ord, fs)?) {
        if a != b {
            return Ok(FieldTests {
                pairs,
                differs: true,
            });
        }
        pairs.push((v, s));
    }
    Ok(FieldTests {
        pairs,
        differs: false,
    })
}

/// The components of `x` as TLC converts it to a tuple: a tuple, or a function on 1..n.
/// None for anything else, which TLC cannot test against a product or `Seq(S)`
fn tuple_items(x: &Value) -> Option<Vec<Value>> {
    match x {
        Value::Seq(xs, _) => Some(xs.to_vec()),
        Value::Fun(kv, _)
            if kv
                .iter()
                .enumerate()
                .all(|(i, (k, _))| *k == Value::Int(i as i64 + 1)) =>
        {
            Some(kv.iter().map(|(_, v)| v.clone()).collect())
        }
        _ => None,
    }
}

/// The kinds a constant holds all the way down, where TLC compares any two values of one
/// shape without stopping: scalars, and sets, tuples, records and uniform functions of such
/// shapes. Model values and described sets have none, as do sets mixing shapes
#[derive(Clone, PartialEq, Eq)]
enum Shape {
    Int,
    Bool,
    Str,
    /// a set and the shape its members share, none for the empty set
    Set(Option<Box<Shape>>),
    Tup(Vec<Shape>),
    /// tuples of varying lengths whose elements all share one shape
    Seq(Option<Box<Shape>>),
    Rec(Vec<(String, Shape)>),
    /// a function whose domain keys share one shape and whose values share one shape
    Fun(Option<Box<Shape>>, Option<Box<Shape>>),
}

impl Shape {
    fn of(c: &Value) -> Option<Shape> {
        Some(match c {
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Int(_) => Shape::Int,
            Value::Bool(_) => Shape::Bool,
            Value::Str(_) => Shape::Str,
            Value::Set(xs) => Shape::Set(Shape::common(xs)?.map(Box::new)),
            Value::Seq(xs, _) => Shape::Tup(xs.iter().map(Shape::of).collect::<Option<_>>()?),
            Value::Rec(fs, _) => Shape::Rec(
                fs.iter()
                    .map(|(f, v)| Some((f.to_string(), Shape::of(v)?)))
                    .collect::<Option<_>>()?,
            ),
            Value::Fun(kv, _) => {
                let ks: Vec<Value> = kv.iter().map(|(k, _)| k.clone()).collect();
                let vs: Vec<Value> = kv.iter().map(|(_, v)| v.clone()).collect();
                Shape::Fun(
                    Shape::common(&ks)?.map(Box::new),
                    Shape::common(&vs)?.map(Box::new),
                )
            }
            Value::Model(_) | Value::Lazy(_) => return None,
        })
    }

    /// The shape every one of `xs` has, `Some(None)` for no members
    fn common(xs: &[Value]) -> Option<Option<Shape>> {
        let mut acc: Option<Shape> = None;
        for x in xs {
            let s = Shape::of(x)?;
            acc = Some(match acc {
                None => s,
                Some(a) => a.join(s)?,
            });
        }
        Some(acc)
    }

    /// The one shape two values have, where an empty set or function takes the other's shape
    fn join(self, o: Shape) -> Option<Shape> {
        let join_opt =
            |a: Option<Box<Shape>>, b: Option<Box<Shape>>| -> Option<Option<Box<Shape>>> {
                match (a, b) {
                    (None, x) | (x, None) => Some(x),
                    (Some(a), Some(b)) => Some(Some(Box::new(a.join(*b)?))),
                }
            };
        match (self, o) {
            (Shape::Set(None), s @ Shape::Set(_)) | (s @ Shape::Set(_), Shape::Set(None)) => {
                Some(s)
            }
            (Shape::Set(Some(a)), Shape::Set(Some(b))) => {
                Some(Shape::Set(Some(Box::new(a.join(*b)?))))
            }
            (Shape::Tup(a), Shape::Tup(b)) if a.len() == b.len() => Some(Shape::Tup(
                a.into_iter()
                    .zip(b)
                    .map(|(p, q)| p.join(q))
                    .collect::<Option<_>>()?,
            )),
            (Shape::Tup(a), Shape::Tup(b)) => {
                let mut acc: Option<Shape> = None;
                for s in a.into_iter().chain(b) {
                    acc = Some(match acc {
                        None => s,
                        Some(p) => p.join(s)?,
                    });
                }
                Some(Shape::Seq(acc.map(Box::new)))
            }
            (Shape::Seq(s), Shape::Tup(xs)) | (Shape::Tup(xs), Shape::Seq(s)) => {
                let mut acc = s.map(|b| *b);
                for x in xs {
                    acc = Some(match acc {
                        None => x,
                        Some(p) => p.join(x)?,
                    });
                }
                Some(Shape::Seq(acc.map(Box::new)))
            }
            (Shape::Seq(a), Shape::Seq(b)) => Some(Shape::Seq(join_opt(a, b)?)),
            (Shape::Rec(a), Shape::Rec(b))
                if a.len() == b.len() && a.iter().zip(&b).all(|(p, q)| p.0 == q.0) =>
            {
                Some(Shape::Rec(
                    a.into_iter()
                        .zip(b)
                        .map(|((f, p), (_, q))| Some((f, p.join(q)?)))
                        .collect::<Option<_>>()?,
                ))
            }
            (Shape::Fun(k1, v1), Shape::Fun(k2, v2)) => {
                Some(Shape::Fun(join_opt(k1, k2)?, join_opt(v1, v2)?))
            }
            (a, b) => (a == b).then_some(a),
        }
    }
}

/// How TLC searches a listed set for `x` (`SetEnumValue.member`): one it has not normalized
/// member by member, asking each member (`e.equals(x)`), and a normalized one by binary
/// search, asking `x` (`x.compareTo(e)`). The two can differ, as a function on `1..2` is
/// unequal to a record while the record stops TLC comparing itself with the function
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Search {
    /// The set as an expression TLC evaluates in place just built it: a literal or
    /// `Permutations` of a nonempty set, which TLC leaves unnormalized
    AsBuilt,
    /// TLC normalized a cached constant during startup
    Normalized,
    /// A set TLC may have normalized first, such as a constant definition's, which TLC
    /// normalizes when it evaluates it once, or a state's, normalized for its fingerprint
    Either,
}

/// A set prepared for testing many values against it, as `\subseteq` and SUBSET do: the
/// shape a listed set's members share, found once, so a value of that shape is searched
/// for in the sorted members, as no comparison with any of them stops TLC
pub(crate) struct Members<'c> {
    s: &'c Value,
    search: Search,
    shape: std::cell::OnceCell<Option<Option<Shape>>>,
}

impl<'c> Members<'c> {
    pub(crate) fn new(s: &'c Value) -> Self {
        Self::searched(s, Search::Either)
    }

    /// `s`, which TLC searches as `search` says
    pub(crate) fn searched(s: &'c Value, search: Search) -> Self {
        Members {
            s,
            search,
            shape: std::cell::OnceCell::new(),
        }
    }

    /// Test membership using the function domain retained on the constant
    pub(crate) fn test(&self, x: &Value, ord: &TlcOrder) -> R<Option<bool>> {
        match self.s {
            Value::Set(_) if self.search == Search::Normalized => ord
                .tlc(|b| warpspec_tlc_value::member(x, self.s, b))
                .map(Some),
            Value::Set(xs) => {
                let shape = || {
                    self.shape
                        .get_or_init(|| Shape::common(xs))
                        .as_ref()
                        .map(|s| s.as_ref())
                };
                listed_mem(x, xs, shape, self.search, ord)
            }
            s => cv_tlc_mem(x, s, ord),
        }
    }
}

/// TLC's `x \in s` of two constants: `Some` of its value, None where whether TLC stops
/// depends on the order it searches a listed set in, and an evaluation error where TLC
/// stops whatever the order
pub(crate) fn cv_tlc_mem(x: &Value, s: &Value, ord: &TlcOrder) -> R<Option<bool>> {
    match s {
        Value::Set(xs) => listed_mem(x, xs, || None, Search::Either, ord),
        Value::Lazy(sym) => sym_mem(x, s, sym, ord),
        _ => x.member(s, ord).map(Some),
    }
}

/// Each `(v, s)` in order, stopping at the first `v` outside its `s`, as TLC tests the
/// components of a tuple, a record or a function against a described set
fn all_in<'c>(
    pairs: impl IntoIterator<Item = (&'c Value, &'c Value)>,
    ord: &TlcOrder,
) -> R<Option<bool>> {
    for (v, s) in pairs {
        match cv_tlc_mem(v, s, ord)? {
            Some(true) => {}
            other => return Ok(other),
        }
    }
    Ok(Some(true))
}

/// Each of `items` in order against the one set `s`, stopping at the first outside
fn all_in_set<'c>(
    items: impl IntoIterator<Item = &'c Value>,
    s: &Value,
    ord: &TlcOrder,
) -> R<Option<bool>> {
    let m = Members::new(s);
    for v in items {
        match m.test(v, ord)? {
            Some(true) => {}
            other => return Ok(other),
        }
    }
    Ok(Some(true))
}

/// `all_in_set` where TLC's order of `items` is not known: inside where all are, outside
/// where one is and none stops TLC, TLC's error where one stops it and none is outside, and
/// None where whether TLC stops depends on that order
fn any_order_in_set<'c>(
    items: impl IntoIterator<Item = &'c Value>,
    s: &Value,
    ord: &TlcOrder,
) -> R<Option<bool>> {
    let m = Members::new(s);
    let (mut stop, mut out, mut odd) = (None, false, false);
    for v in items {
        match m.test(v, ord) {
            Ok(Some(true)) => {}
            Ok(Some(false)) => out = true,
            Ok(None) => odd = true,
            Err(e) if e.is_tlc_error() => {
                stop.get_or_insert(e);
            }
            Err(e) => return Err(e),
        }
    }
    match stop {
        _ if odd => Ok(None),
        Some(_) if out => Ok(None),
        Some(e) => Err(e),
        None => Ok(Some(!out)),
    }
}

/// Whether `x` is a function whose keys are all integers, which TLC finds outside a
/// product where it is no tuple, rather than stopping (`SetOfTuplesValue.member`)
pub(crate) fn int_keyed(x: &Value) -> bool {
    x.stage_graph()
        .is_some_and(|g| g.iter().all(|(k, _)| matches!(k, Value::Int(_))))
}

/// TLC's `x \subseteq b` (and `x \in SUBSET b` for a set `x`) on two constants: TLC
/// normalizes a listed `x` first, stopping on two incomparable elements whatever `b` holds,
/// then tests each element in its normalized order up to the first outside `b`
pub(crate) fn cv_subset_in(x: &Value, b: &Value, ord: &TlcOrder) -> R<Option<bool>> {
    cv_subset_in_as(x, b, ord)
}

fn cv_subset_in_as(x: &Value, b: &Value, ord: &TlcOrder) -> R<Option<bool>> {
    // an interval past -maxSetSize is walked in its order, as TLC walks it, never listed
    if matches!(x, Value::Lazy(s) if matches!(**s, Lazy::Interval(..))) {
        return x.subseteq_in(b, Some(ord)).map(Some);
    }
    let xs = x.elems()?;
    if matches!(x, Value::Set(_)) && sort_stops(&xs, ord) {
        return Err(eval_error(format!(
            "{x} \\subseteq {b}, whose left side TLC cannot sort"
        )));
    }
    if let Some(sorted) = ord.sort(&xs) {
        return all_in_set(&sorted, b, ord).map_err(demote_module_err);
    }
    let m = Members::new(b);
    let (mut first_err, mut ambig, mut out) = (None, false, false);
    for e in &xs {
        match m.test(e, ord).map_err(demote_module_err) {
            Ok(Some(true)) => {}
            Ok(Some(false)) => out = true,
            Ok(None) => ambig = true,
            Err(msg) if msg.is_tlc_error() => {
                first_err.get_or_insert(msg);
            }
            Err(msg) => return Err(msg),
        }
    }
    if !out
        && !ambig
        && let Some(msg) = first_err
    {
        return Err(msg);
    }
    if ambig || (first_err.is_some() && out) {
        return Ok(None);
    }
    Ok(Some(!out))
}

/// `x` against a listed set's members `xs`, which TLC compares with `x` until one equals it,
/// searching the set as `search` says
fn listed_mem<'s>(
    x: &Value,
    xs: &[Value],
    shape: impl FnOnce() -> Option<Option<&'s Shape>>,
    search: Search,
    ord: &TlcOrder,
) -> R<Option<bool>> {
    let (Some(lo), Some(hi)) = (xs.first(), xs.last()) else {
        return Ok(Some(false));
    };
    // TLC compares the value with the members it searches, and an interval of more than
    // 2^31 - 1 members stops it when sized, which the search here does not model
    if x.holds_unsized_interval() || xs.iter().any(Value::holds_unsized_interval) {
        return Err(format!(
            "membership of {x} in a set holding {lo}, which compares an interval TLC cannot size"
        )
        .into());
    }
    // a set sorts by kind first, so one whose ends are scalars of one kind holds only those
    let (k, kx) = (top_cv(lo), top_cv(x));
    if k == top_cv(hi) && matches!(k, Top::Int | Top::Bool | Top::Str) {
        match clash(kx, k) {
            None => return Ok(Some(xs.binary_search(x).is_ok())),
            Some(Clash::Unequal) => return Ok(Some(false)),
            Some(Clash::Error) => {
                return Err(clash_error(&V::C(lo.clone()), &V::C(x.clone())));
            }
        }
    }
    let found = xs.binary_search(x).is_ok();
    // members of one shape with x compare without stopping, so the search is TLC's answer
    if let Some(common) = shape()
        && let Some(sx) = Shape::of(x)
        && common.is_none_or(|c| c.clone().join(sx).is_some())
    {
        return Ok(Some(found));
    }
    let (mut all, mut any, mut found, mut first) = (true, false, false, None);
    for e in xs {
        // TLC asks the member (`e.equals(x)`) searching a literal, and x (`x.compareTo(e)`)
        // searching a sorted set
        let lin = cv_tlc_eq(e, x, ord);
        if lin == Ok(true) && e != x {
            let _ = ord.cmp(e, x);
        }
        let bin = match search {
            Search::AsBuilt | Search::Normalized => lin.clone(),
            Search::Either => cv_tlc_eq(x, e, ord),
        };
        for r in [&lin, &bin] {
            if let Err(m) = r
                && !m.is_tlc_error()
            {
                return Err(m.clone());
            }
        }
        all &= lin.is_err() && bin.is_err();
        any |= lin.is_err() || bin.is_err();
        found |= lin == Ok(true) || bin == Ok(true);
        if first.is_none()
            && let Err(m) = lin
        {
            first = Some(m);
        }
    }
    match first {
        Some(m) if all => Err(m),
        _ if any => Ok(None),
        _ => Ok(Some(found)),
    }
}

/// `x` against a described set, as TLC's set of that kind tests it
fn sym_mem(x: &Value, s: &Value, sym: &Lazy, ord: &TlcOrder) -> R<Option<bool>> {
    let shapeless = |what: &str| -> R<Option<bool>> {
        if untyped(x) {
            Ok(Some(false))
        } else {
            Err(eval_error(format!(
                "Attempted to check if the {what} {x} is an element of {s}"
            )))
        }
    };
    // Nat, Int, STRING and Seq(S) are UserObj module sets whose member() throws EvalException
    // directly (exit 255 in Next), whereas composite set values wrap inner exceptions in
    // FingerprintException (exit 75 in Next)
    let shapeless_module = |what: &str| -> R<Option<bool>> {
        if untyped(x) {
            Ok(Some(false))
        } else {
            Err(module_error(format!(
                "Attempted to check if the {what} {x} is an element of {s}"
            )))
        }
    };
    // empty function conversion depends on its original domain
    if matches!(x, Value::Seq(xs, _) if xs.is_empty())
        && matches!(
            sym,
            Lazy::Seq(_) | Lazy::Product(_) | Lazy::RecSet(_) | Lazy::FunSet(..)
        )
    {
        return x.member(s, ord).map(Some);
    }
    match sym {
        warpspec_tlc_value::Lazy::Cap(..)
        | warpspec_tlc_value::Lazy::Filter(_)
        | warpspec_tlc_value::Lazy::FailedFilter(..)
        | warpspec_tlc_value::Lazy::Unreduced(..) => unreachable!("not constructed during staging"),
        Lazy::Seq(e) => match tuple_items(x) {
            Some(items) => all_in_set(&items, e, ord),
            None => shapeless_module("non-sequence"),
        },
        Lazy::Product(ss) => match tuple_items(x) {
            Some(items) if items.len() == ss.len() => {
                all_in(items.iter().zip(ss), ord).map_err(demote_module_err)
            }
            Some(_) => Ok(Some(false)),
            // a function on integers that is no tuple is outside (`SetOfTuplesValue.member`)
            None if int_keyed(x) => Ok(Some(false)),
            None => shapeless("non-tuple"),
        },
        Lazy::RecSet(fs) => {
            let Some(rf) = x.record_fields() else {
                return shapeless("non-record");
            };
            let tests = field_tests(
                ord,
                rf,
                fs.iter().map(|(n, v)| (n.to_string(), v.clone())).collect(),
            )?;
            match all_in(tests.pairs.iter().map(|(v, s)| (v, s)), ord).map_err(demote_module_err)? {
                Some(true) if tests.differs => Ok(Some(false)),
                other => Ok(other),
            }
        }
        Lazy::FunSet(d, c) => {
            let Some(g) = x.stage_graph() else {
                return x.outside_fn_set().map(Some);
            };
            // TLC compares the domains first, which stops as any comparison of sets may
            let dom = ord
                .tracker
                .stage_set(g.iter().map(|(k, _)| k.clone()).collect());
            let d_cmp = if matches!(d, Value::Lazy(s) if matches!(**s, Lazy::Interval(..)))
                && let Ok(ks) = d.walk()
            {
                std::borrow::Cow::Owned(ord.tracker.stage_set(ks))
            } else {
                std::borrow::Cow::Borrowed(d)
            };
            if !cv_tlc_eq(&d_cmp, &dom, ord).map_err(demote_module_err)? {
                return Ok(Some(false));
            }
            // TLC normalizes the function first, testing its values in its order of the keys
            let keys: Vec<&Value> = g.iter().map(|(k, _)| k).collect();
            match ord.members(&keys) {
                Some(order) => all_in_set(order.into_iter().map(|i| &g[i].1), c, ord)
                    .map_err(demote_module_err),
                None => {
                    any_order_in_set(g.iter().map(|(_, v)| v), c, ord).map_err(demote_module_err)
                }
            }
        }
        // TLC stops on anything but a set, a model value included
        Lazy::Subset(b) => match x {
            Value::Set(_) | Value::Lazy(_) => cv_subset_in(x, b, ord).map_err(demote_module_err),
            _ => Err(eval_error(format!(
                "Attempted to check if the non-enumerable value {x} is an element of {s}"
            ))),
        },
        union @ (Lazy::Cup(..) | Lazy::Union(_)) => {
            let ss = crate::univ::union_parts(union);
            for s in ss {
                match cv_tlc_mem(x, s, ord).map_err(demote_module_err)? {
                    Some(false) => {}
                    other => return Ok(other),
                }
            }
            Ok(Some(false))
        }
        Lazy::Diff(a, b) => match cv_tlc_mem(x, a, ord).map_err(demote_module_err)? {
            Some(true) => Ok(cv_tlc_mem(x, b, ord)
                .map_err(demote_module_err)?
                .map(|o| !o)),
            other => Ok(other),
        },
        // TLC tests these for an integer or a string, and stops with a module error on any
        // other value but an untyped model value
        Lazy::Nat | Lazy::Int => match x {
            Value::Int(_) => x.member(s, ord).map(Some),
            _ => shapeless_module("value"),
        },
        Lazy::Strings => match x {
            Value::Str(_) => Ok(Some(true)),
            _ => shapeless_module("value"),
        },
        // an interval past -maxSetSize tests an integer by its bounds, as TLC does
        Lazy::Interval(..) => x.member(s, ord).map(Some),
        // TLC tests membership in a lazy set without listing it
        Lazy::Held(_, inner) => cv_tlc_mem(x, inner, ord),
        Lazy::Perms(_) | Lazy::Any => x.member(s, ord).map(Some),
    }
}

/// Whether TLC compares runtime `x` with constant `e` without stopping, in either
/// direction, whatever `x` holds, decided from their shapes alone; false where it cannot
/// tell, which `Gen::pair_stops` then stages. `tx` is `top(x)`, found once for a set's
/// many members, as it scans an enum's universe
fn surely_comparable(x: &V, tx: Option<Top>, e: &Value, ord: &TlcOrder) -> bool {
    let scalar = |t: Top| matches!(t, Top::Int | Top::Bool | Top::Str | Top::Model(_));
    match (x, e) {
        (V::C(c), _) => {
            crate::univ::flat_comparable(c, e)
                || cv_tlc_eq(c, e, ord).is_ok() && cv_tlc_eq(e, c, ord).is_ok()
        }
        (V::Rec(fs), Value::Rec(gs, _)) if fs.len() == gs.len() => {
            // TLC compares the names first, and the values only of records of one shape
            fs.iter().zip(gs).any(|((a, _), (b, _))| a != b)
                || fs
                    .iter()
                    .zip(gs)
                    .all(|((_, v), (_, c))| surely_comparable(v, top(v), c, ord))
        }
        (V::Rec(_), Value::Rec(_, _)) => true,
        // a variant record is one of its shapes: a model value, compared as one, or a
        // record of that shape's fields
        (V::Var(u, _, fs), Value::Rec(_, _)) => u.list.iter().all(|sh| match sh {
            Value::Set(names) => {
                let view: Vec<(String, V)> = fs
                    .iter()
                    .filter(|(n, _)| names.contains(&ord.string(n.clone())))
                    .cloned()
                    .collect();
                view.len() == names.len()
                    && surely_comparable(&V::Rec(view), Some(Top::Fcn), e, ord)
            }
            atom => cv_tlc_eq(atom, e, ord).is_ok() && cv_tlc_eq(e, atom, ord).is_ok(),
        }),
        (V::Tup(xs), Value::Seq(ys, _)) if xs.len() == ys.len() => xs
            .iter()
            .zip(ys)
            .all(|(v, c)| surely_comparable(v, top(v), c, ord)),
        (V::Tup(_), Value::Seq(_, _)) => true,
        _ => match (tx, top_cv(e)) {
            (Some(a), b) => match clash(a, b) {
                Some(Clash::Unequal) => true,
                Some(Clash::Error) => false,
                None => scalar(a),
            },
            (None, _) => false,
        },
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// `x \in s` without the errors TLC raises testing it, for a case split of the
    /// generator's own, such as which of a universe's members a value is
    pub(crate) fn holds(&self, cx: &mut Cx, x: &V, s: &V) -> R<V> {
        let was = self.quiet_mem.replace(true);
        let r = self.mem(cx, x, s);
        self.quiet_mem.set(was);
        r
    }

    /// Whether membership tests raise TLC's errors, outside `holds`
    pub(crate) fn raising(&self) -> bool {
        !self.quiet_mem.get()
    }

    /// TLC's `x \in s` of two constants, `s` prepared for many tests, its errors raised: an
    /// evaluation error where TLC stops, and a check that stops the run where its stopping
    /// depends on its order
    pub(crate) fn cv_mem_in(&self, cx: &mut Cx, x: &Value, m: &Members) -> R<bool> {
        if !self.raising() {
            return x.holds_in(m.s, &self.order);
        }
        match m.test(x, &self.order)? {
            Some(b) => Ok(b),
            None => {
                self.check(
                    cx,
                    false.into(),
                    self.round.sites.overflow(
                        Why::Form,
                        "\\in",
                        "a set TLC may search in either order",
                    ),
                );
                x.holds_in(m.s, &self.order)
            }
        }
    }

    /// Whether TLC stops comparing `x` with member `e`: in both directions and in either,
    /// as TLC compares the two one way searching a literal and the other searching a sorted
    /// set, and only the first way searching a set as `Search::AsBuilt`
    fn pair_stops(&self, cx: &mut Cx, x: &V, tx: Option<Top>, e: &V, search: Search) -> R<(V, V)> {
        let no = || V::C(Value::Bool(false));
        let yes = || V::C(Value::Bool(true));
        let scalar = |t: Top| matches!(t, Top::Int | Top::Bool | Top::Str | Top::Model(_));
        match e {
            V::C(c) if surely_comparable(x, tx, c, &self.order) => return Ok((no(), no())),
            V::C(c) if let V::C(xc) = x => {
                let lin = if search == Search::Normalized {
                    cv_tlc_eq(xc, c, &self.order)
                } else {
                    cv_tlc_eq(c, xc, &self.order)
                };
                let bin = match search {
                    Search::AsBuilt | Search::Normalized => lin.clone(),
                    Search::Either => cv_tlc_eq(xc, c, &self.order),
                };
                for r in [&lin, &bin] {
                    if let Err(m) = r
                        && !m.is_tlc_error()
                    {
                        return Err(m.clone());
                    }
                }
                let both = V::C(Value::Bool(lin.is_err() && bin.is_err()));
                return Ok((both, V::C(Value::Bool(lin.is_err() || bin.is_err()))));
            }
            _ => {}
        }
        if let (Some(a), Some(b)) = (tx, top(e)) {
            match clash(a, b) {
                Some(Clash::Error) => return Ok((yes(), yes())),
                Some(Clash::Unequal) => return Ok((no(), no())),
                None if scalar(a) => return Ok((no(), no())),
                None => {}
            }
        }
        let lin = if search == Search::Normalized {
            self.tri(cx, x, e)?.err
        } else {
            self.tri(cx, e, x)?.err
        };
        let bin = match search {
            Search::AsBuilt | Search::Normalized => lin.clone(),
            Search::Either => self.tri(cx, x, e)?.err,
        };
        let both = self.and(cx, lin.clone(), bin.clone())?;
        let either = self.or(cx, lin, bin)?;
        Ok((both, either))
    }

    /// TLC's errors testing runtime `x` against a listed set TLC searches as `search` says:
    /// `items` pairs each member with whether the set holds it. An evaluation error where
    /// TLC stops however it searches the set, checks where that holds at run time, and a
    /// check that stops the run where whether TLC stops depends on its order
    pub(crate) fn listed_stops(
        &self,
        cx: &mut Cx,
        x: &V,
        items: &[(V, V)],
        search: Search,
    ) -> R<()> {
        use V::C;
        if !self.raising() {
            return Ok(());
        }
        let (mut all, mut any, mut some) = (
            C(Value::Bool(true)),
            C(Value::Bool(false)),
            C(Value::Bool(false)),
        );
        let mut first = None;
        let tx = top(x);
        for (held, e) in items {
            if matches!(held, C(Value::Bool(false))) {
                continue;
            }
            let (both, either) = self.pair_stops(cx, x, tx, e, search)?;
            if first.is_none() && matches!(both, C(Value::Bool(true))) {
                first = Some(clash_error(e, x));
            }
            some = self.or(cx, some, held.clone())?;
            let absent = self.not(cx, held.clone())?;
            let stops = self.or(cx, absent, both)?;
            all = self.and(cx, all, stops)?;
            let hit = self.and(cx, held.clone(), either)?;
            any = self.or(cx, any, hit)?;
            if matches!(all, C(Value::Bool(false))) && matches!(any, C(Value::Bool(true))) {
                break;
            }
        }
        // a pair stopping TLC in both orders stops it in either, so TLC stops nowhere where
        // no held member can stop it at all; the guards below would only restate that
        if matches!(any, C(Value::Bool(false))) {
            return Ok(());
        }
        let all = self.and(cx, all, some)?;
        match &all {
            C(Value::Bool(true)) => {
                return Err(first.unwrap_or_else(|| clash_error(x, x)));
            }
            C(_) => {}
            a => {
                let ok = self.not(cx, a.clone())?;
                self.check(cx, bv(&ok)?, Kind::Error(Raise::Core));
            }
        }
        let rest = self.not(cx, all)?;
        let odd = self.and(cx, any, rest)?;
        if !matches!(odd, C(Value::Bool(false))) {
            let ok = self.not(cx, odd)?;
            self.check(
                cx,
                bv(&ok)?,
                self.round.sites.overflow(
                    Why::Form,
                    "\\in",
                    "a set TLC may search in either order",
                ),
            );
        }
        Ok(())
    }

    /// TLC's errors testing runtime `x` against the members `list` of a listed set TLC
    /// searches as `search` says, where `held(i)` holds when the set holds `list[i]`
    pub(crate) fn listed_set_stops(
        &self,
        cx: &mut Cx,
        x: &V,
        list: &[Value],
        held: impl Fn(&Self, &mut Cx, usize) -> V,
        search: Search,
    ) -> R<()> {
        use V::C;
        let (Some(lo), Some(hi)) = (list.first(), list.last()) else {
            return Ok(());
        };
        if !self.raising() || holds_map(x) {
            return Ok(());
        }
        // a set sorts by kind first, so one whose ends are scalars of one kind holds only
        // those, which x clashes with all or none of
        let k = top_cv(lo);
        if k == top_cv(hi)
            && matches!(k, Top::Int | Top::Bool | Top::Str)
            && let Some(a) = top(x)
        {
            if clash(a, k) != Some(Clash::Error) {
                return Ok(());
            }
            let mut some = C(Value::Bool(false));
            for i in 0..list.len() {
                let h = held(self, cx, i);
                some = self.or(cx, some, h)?;
                if matches!(some, C(Value::Bool(true))) {
                    break;
                }
            }
            return match some {
                C(Value::Bool(true)) => Err(clash_error(&C(lo.clone()), x)),
                C(_) => Ok(()),
                v => {
                    let ok = self.not(cx, v)?;
                    self.check(cx, bv(&ok)?, Kind::Error(Raise::Core));
                    Ok(())
                }
            };
        }
        // TLC stops nowhere where `x` compares with every member without stopping, which
        // their shapes tell without staging which members the set holds, one bit each
        let tx = top(x);
        if list
            .iter()
            .all(|e| surely_comparable(x, tx, e, &self.order))
        {
            return Ok(());
        }
        let mut items = Vec::with_capacity(list.len());
        for (i, e) in list.iter().enumerate() {
            items.push((held(self, cx, i), C(e.clone())));
        }
        self.listed_stops(cx, x, &items, search)
    }

    /// Whether testing `x \subseteq y` member by member may stop TLC, which the generator
    /// cannot tell from the kinds of their members alone
    pub(crate) fn subset_may_stop(&self, x: &V, y: &V) -> bool {
        if !self.raising() {
            return false;
        }
        // a set sorts by kind first, so one whose ends are scalars of one kind holds only those
        let kind = |xs: &[Value]| -> Option<Option<Top>> {
            let (lo, hi) = (xs.first()?, xs.last()?);
            let k = top_cv(lo);
            Some((k == top_cv(hi) && matches!(k, Top::Int | Top::Bool | Top::Str)).then_some(k))
        };
        let of = |v: &V| -> Option<Option<Option<Top>>> {
            Some(match v {
                V::C(c) => kind(&c.elems().ok()?),
                V::Set(u, _) => kind(&u.list),
                V::Elems(xs) => {
                    let first = xs.first().map(top)?;
                    Some(
                        (xs.iter().all(|v| top(v) == first)
                            && matches!(first, Some(Top::Int | Top::Bool | Top::Str)))
                        .then_some(first)
                        .flatten(),
                    )
                }
                _ => return None,
            })
        };
        match (of(x), of(y)) {
            // no member on one side, so nothing is compared
            (Some(None), _) | (_, Some(None)) => false,
            (Some(Some(Some(a))), Some(Some(Some(b)))) => clash(a, b) == Some(Clash::Error),
            _ => true,
        }
    }

    /// TLC's errors testing that every value of `members` held (each with whether it is) is
    /// in `y`, as `\subseteq` and SUBSET test a set. TLC tests them in its order and stops at
    /// the first outside: where its order is known, follow it; otherwise a member that stops
    /// TLC is its error where no held member is plainly outside, and where one is, whether
    /// TLC reaches the stop depends on that order
    pub(crate) fn subset_stops(&self, cx: &mut Cx, members: &[(Value, V)], y: &V) -> R<()> {
        use V::C;
        if !self.raising() {
            return Ok(());
        }
        let prepared = match y {
            C(yc) => Some(Members::new(yc)),
            _ => None,
        };
        let mut first = None;
        let eval_one =
            |cx: &mut Cx, e: &Value, first: &mut Option<crate::univ::Fault>| -> R<(V, V, V)> {
                match &prepared {
                    Some(m) => match m.test(e, &self.order) {
                        Ok(Some(b)) => Ok((
                            C(Value::Bool(b)),
                            C(Value::Bool(false)),
                            C(Value::Bool(false)),
                        )),
                        Ok(None) => Ok((
                            C(Value::Bool(false)),
                            C(Value::Bool(false)),
                            C(Value::Bool(true)),
                        )),
                        Err(m) if m.is_tlc_error() => {
                            first.get_or_insert(m);
                            Ok((
                                C(Value::Bool(false)),
                                C(Value::Bool(true)),
                                C(Value::Bool(false)),
                            ))
                        }
                        Err(m) => Err(m),
                    },
                    None => {
                        let ev = C(e.clone());
                        let (v, err, ambig) =
                            self.stops_apart(cx, |cx| match self.mem(cx, &ev, y) {
                                Ok(v) => Ok(Some(v)),
                                Err(m) if m.is_tlc_error() => {
                                    first.get_or_insert(m);
                                    Ok(None)
                                }
                                Err(m) => Err(m),
                            })?;
                        match v {
                            Some(v) => Ok((v, err, ambig)),
                            None => Ok((
                                C(Value::Bool(false)),
                                C(Value::Bool(true)),
                                C(Value::Bool(false)),
                            )),
                        }
                    }
                }
            };
        let keys: Vec<&Value> = members.iter().map(|(e, _)| e).collect();
        let (raised, odd) = if let Some(order) = self.order.members(&keys) {
            let (mut reached, mut raised, mut odd) = (
                C(Value::Bool(true)),
                C(Value::Bool(false)),
                C(Value::Bool(false)),
            );
            for i in order {
                let (e, held) = &members[i];
                if matches!(held, C(Value::Bool(false))) {
                    continue;
                }
                let (inside, err, ambig) = eval_one(cx, e, &mut first)?;
                let active = self.and(cx, reached.clone(), held.clone())?;
                let hit_err = self.and(cx, active.clone(), err.clone())?;
                raised = self.or(cx, raised, hit_err)?;
                let hit_ambig = self.and(cx, active, ambig.clone())?;
                odd = self.or(cx, odd, hit_ambig)?;
                let stops = self.or(cx, err, ambig)?;
                let ok = self.or(cx, inside, stops)?;
                let outside = self.not(cx, ok)?;
                let outside = self.and(cx, held.clone(), outside)?;
                let cont = self.not(cx, outside)?;
                reached = self.and(cx, reached, cont)?;
                if matches!(reached, C(Value::Bool(false))) {
                    break;
                }
            }
            let no_err = self.not(cx, raised.clone())?;
            let odd = self.and(cx, odd, no_err)?;
            (raised, odd)
        } else {
            let (mut stop, mut ambig_any, mut out) = (
                C(Value::Bool(false)),
                C(Value::Bool(false)),
                C(Value::Bool(false)),
            );
            for (e, held) in members {
                if matches!(held, C(Value::Bool(false))) {
                    continue;
                }
                let (inside, err, ambig) = eval_one(cx, e, &mut first)?;
                let here = self.and(cx, held.clone(), err.clone())?;
                stop = self.or(cx, stop, here)?;
                let here_ambig = self.and(cx, held.clone(), ambig.clone())?;
                ambig_any = self.or(cx, ambig_any, here_ambig)?;
                let stops = self.or(cx, err, ambig)?;
                let ok = self.or(cx, inside, stops)?;
                let outside = self.not(cx, ok)?;
                let outside = self.and(cx, held.clone(), outside)?;
                out = self.or(cx, out, outside)?;
            }
            let none_out = self.not(cx, out.clone())?;
            let no_ambig = self.not(cx, ambig_any.clone())?;
            let clear = self.and(cx, none_out, no_ambig)?;
            let raised = self.and(cx, stop.clone(), clear)?;
            let order_odd = self.and(cx, stop, out)?;
            let odd = self.or(cx, ambig_any, order_odd)?;
            let no_err = self.not(cx, raised.clone())?;
            let odd = self.and(cx, odd, no_err)?;
            (raised, odd)
        };
        match &raised {
            C(Value::Bool(true)) => {
                return Err(first.unwrap_or_else(|| {
                    eval_error(format!(
                        "TLC stops testing the members of a set against {y:?}"
                    ))
                }));
            }
            C(_) => {}
            r => {
                let ok = self.not(cx, r.clone())?;
                self.check(cx, bv(&ok)?, Kind::Error(Raise::Core));
            }
        }
        if !matches!(odd, C(Value::Bool(false))) {
            let ok = self.not(cx, odd)?;
            self.check(
                cx,
                bv(&ok)?,
                self.round.sites.overflow(
                    Why::Form,
                    "\\subseteq",
                    "members TLC may test in either order",
                ),
            );
        }
        Ok(())
    }

    /// `V::Elems(xs) \subseteq y` as TLC evaluates it after sorting `xs` (caller already
    /// checked `sort_stop`): each element tested against `y`, and an element's error is
    /// raised only where no element TLC sorts before it is plainly outside `y`
    pub(crate) fn elems_subseteq(&self, cx: &mut Cx, xs: &[V], y: &V) -> R<V> {
        use V::C;
        if !self.raising() || xs.len() <= 1 {
            let mut acc = C(Value::Bool(true));
            for e in xs {
                let inside = self.mem(cx, e, y)?;
                acc = self.and(cx, acc, inside)?;
            }
            return Ok(acc);
        }
        let mut inside = Vec::with_capacity(xs.len());
        let mut errs = Vec::with_capacity(xs.len());
        let mut ambigs = Vec::with_capacity(xs.len());
        let mut first = None;
        for e in xs {
            let (v, err, ambig) = self.stops_apart(cx, |cx| match self.mem(cx, e, y) {
                Ok(v) => Ok(Some(v)),
                Err(m) if m.is_tlc_error() => {
                    first.get_or_insert(m);
                    Ok(None)
                }
                Err(m) => Err(m),
            })?;
            match v {
                Some(v) => {
                    inside.push(v);
                    errs.push(err);
                    ambigs.push(ambig);
                }
                None => {
                    inside.push(C(Value::Bool(false)));
                    errs.push(C(Value::Bool(true)));
                    ambigs.push(C(Value::Bool(false)));
                }
            }
        }
        let mut acc = C(Value::Bool(true));
        for v in &inside {
            acc = self.and(cx, acc, v.clone())?;
        }
        let any_stop = errs
            .iter()
            .chain(&ambigs)
            .any(|v| !matches!(v, C(Value::Bool(false))));
        if !any_stop {
            return Ok(acc);
        }
        let mut outside = Vec::with_capacity(xs.len());
        for i in 0..xs.len() {
            let stop = self.or(cx, errs[i].clone(), ambigs[i].clone())?;
            let ok = self.or(cx, inside[i].clone(), stop)?;
            outside.push(self.not(cx, ok)?);
        }
        let (mut raised, mut odd) = (C(Value::Bool(false)), C(Value::Bool(false)));
        for i in 0..xs.len() {
            let has_err = !matches!(errs[i], C(Value::Bool(false)));
            let has_ambig = !matches!(ambigs[i], C(Value::Bool(false)));
            if !has_err && !has_ambig {
                continue;
            }
            let (mut sure_blocked, mut maybe_blocked) =
                (C(Value::Bool(false)), C(Value::Bool(false)));
            for j in 0..xs.len() {
                if i == j || matches!(outside[j], C(Value::Bool(false))) {
                    continue;
                }
                match self.tlc_lt(cx, &xs[j], &xs[i])? {
                    Some(lt) => {
                        let b = self.and(cx, lt, outside[j].clone())?;
                        sure_blocked = self.or(cx, sure_blocked, b)?;
                    }
                    None => {
                        maybe_blocked = self.or(cx, maybe_blocked, outside[j].clone())?;
                    }
                }
            }
            let not_sure = self.not(cx, sure_blocked)?;
            let not_maybe = self.not(cx, maybe_blocked.clone())?;
            if has_err {
                let clear = self.and(cx, not_sure.clone(), not_maybe)?;
                let hit = self.and(cx, errs[i].clone(), clear)?;
                raised = self.or(cx, raised, hit)?;
                let amb = self.and(cx, not_sure.clone(), maybe_blocked)?;
                let hit_odd = self.and(cx, errs[i].clone(), amb)?;
                odd = self.or(cx, odd, hit_odd)?;
            }
            if has_ambig {
                let hit_ambig = self.and(cx, ambigs[i].clone(), not_sure)?;
                odd = self.or(cx, odd, hit_ambig)?;
            }
        }
        match &raised {
            C(Value::Bool(true)) => {
                return Err(first.unwrap_or_else(|| {
                    eval_error(format!(
                        "TLC stops testing the members of a set against {y:?}"
                    ))
                }));
            }
            C(_) => {}
            r => {
                let ok = self.not(cx, r.clone())?;
                self.check(cx, bv(&ok)?, Kind::Error(Raise::Core));
            }
        }
        let no_err = self.not(cx, raised)?;
        let odd = self.and(cx, odd, no_err)?;
        if !matches!(odd, C(Value::Bool(false))) {
            let ok = self.not(cx, odd)?;
            self.check(
                cx,
                bv(&ok)?,
                self.round.sites.overflow(
                    Why::Form,
                    "\\subseteq",
                    "members TLC may test in either order",
                ),
            );
        }
        Ok(acc)
    }

    /// TLC's stop looking up EXCEPT key `key`, where it is an untyped model value, in a
    /// function whose domain `dom` is a run of consecutive integers built as `how` says. TLC
    /// stops on such a key in a function built on an interval `a..b`, and finds it outside
    /// the same integers built any other way, such as `{0, 1}`; where the generator does not
    /// know which, the run stops as one it cannot reproduce
    pub(crate) fn interval_stops<'c>(
        &self,
        cx: &mut Cx,
        key: &V,
        dom: impl Iterator<Item = &'c Value>,
        how: IntDomain,
    ) -> R<()> {
        let kind = match how {
            IntDomain::Listed | IntDomain::Record => return Ok(()),
            IntDomain::Interval => Kind::Error(Raise::Core),
            IntDomain::Unknown => self.round.sites.overflow(
                Why::Form,
                "EXCEPT",
                "a key a function built on an interval takes for an integer",
            ),
        };
        let ints: Option<Vec<i64>> = dom
            .map(|d| match d {
                Value::Int(i) => Some(*i),
                _ => None,
            })
            .collect();
        let Some(ints) = ints.filter(|is| !is.is_empty()) else {
            return Ok(());
        };
        let (lo, hi) = (ints.iter().min().copied(), ints.iter().max().copied());
        let (Some(lo), Some(hi)) = (lo, hi) else {
            return Ok(());
        };
        if hi.checked_sub(lo).and_then(|w| usize::try_from(w).ok()) != Some(ints.len() - 1) {
            return Ok(());
        }
        let models: Vec<Value> = match key {
            V::C(c) => vec![c.clone()],
            k => match top(k) {
                Some(Top::Model(None)) | None => super::possible(self, k).unwrap_or_default(),
                _ => Vec::new(),
            },
        };
        let mut hit = V::C(Value::Bool(false));
        for m in models.into_iter().filter(untyped) {
            let h = self.holds(cx, key, &V::C(Value::set_entries(vec![m])))?;
            hit = self.or(cx, hit, h)?;
        }
        let ok = self.not(cx, hit)?;
        if !matches!(ok, V::C(Value::Bool(true))) {
            self.check(cx, bv(&ok)?, kind);
        }
        Ok(())
    }

    /// Runtime `x`, which holds no value of the shape a described set tests for, against
    /// that set: outside it, and TLC's error where it is reached, unless membership is quiet
    /// or `x` is an untyped model value, which TLC finds outside any such set
    pub(crate) fn shapeless(&self, cx: &mut Cx, x: &V) -> V {
        self.shapeless_raising(cx, x, Raise::Core)
    }

    /// As [`Self::shapeless`], raising `raise` (`Raise::Module` for `Nat`, `Int`, `STRING`,
    /// and `Seq(S)`)
    pub(crate) fn shapeless_raising(&self, cx: &mut Cx, x: &V, raise: Raise) -> V {
        if self.raising() && !matches!(x, V::C(c) if untyped(c)) {
            self.check(cx, false.into(), Kind::Error(raise));
        }
        V::C(Value::Bool(false))
    }

    /// Runtime `x`, which holds no set, against `SUBSET`: outside it, and TLC's error where
    /// it is reached, unless membership is quiet; unlike other described sets, TLC stops on
    /// an untyped model value here too
    pub(crate) fn non_set(&self, cx: &mut Cx) -> V {
        if self.raising() {
            self.check(cx, false.into(), Kind::Error(Raise::Core));
        }
        V::C(Value::Bool(false))
    }

    /// Runtime `x`, an index into the members of universe `u`, against described set `s`:
    /// in it where the member it holds is, with TLC's error (preserving core vs module class)
    /// where testing that member stops TLC and a stop where whether it does depends on TLC's
    /// order
    pub(crate) fn enum_mem(&self, cx: &mut Cx, x: &V, u: &[Value], s: &Value) -> R<V> {
        let (mut inside, mut stop_core, mut stop_module, mut odd) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let m = Members::new(s);
        for v in u {
            let r = if self.raising() {
                m.test(v, &self.order)
            } else {
                v.holds_in(s, &self.order).map(Some)
            };
            match r {
                Ok(Some(true)) => inside.push(v.clone()),
                Ok(Some(false)) => {}
                Ok(None) => odd.push(v.clone()),
                Err(m) if m.is_tlc_error() => match raise_of(&m) {
                    Raise::Module => stop_module.push(v.clone()),
                    _ => stop_core.push(v.clone()),
                },
                Err(m) => return Err(m),
            }
        }
        for (vs, kind) in [
            (stop_core, Kind::Error(Raise::Core)),
            (stop_module, Kind::Error(Raise::Module)),
            (
                odd,
                self.round.sites.overflow(
                    Why::Form,
                    "\\in",
                    "a set TLC may search in either order",
                ),
            ),
        ] {
            if vs.is_empty() {
                continue;
            }
            let hit = self.holds(cx, x, &V::C(Value::stage_listed(vs)))?;
            let ok = self.not(cx, hit)?;
            if !matches!(ok, V::C(Value::Bool(true))) {
                self.check(cx, bv(&ok)?, kind);
            }
        }
        self.holds(cx, x, &V::C(Value::stage_listed(inside)))
    }
}
