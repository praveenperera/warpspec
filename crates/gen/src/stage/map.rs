//! Functions whose domain is known only at run time (`V::Map`, `Ty::Map`)
//!
//! A map is a function over a finite universe of keys whose domain is a runtime bitset over
//! that universe, with one value per key. A value means nothing where its key's bit is clear,
//! so every operation reads a value only under its bit, and packing writes zero bits there,
//! which keeps equal maps equal as words

use super::{
    Bind, Cx, Env, Gen, Intv, Kind, Repr, TlcOrder, Top, V, Why, bv, cv_tlc_eq, graph, map_dom,
    mask, possible, rec_fields, stops, top, top_cv, tops, unknown_form,
};
use crate::stage::BindTy;
use crate::stage::Root;
use crate::ty::{Lay, Ty};
use crate::univ::Staged;
use crate::univ::{Lazy, R, Univ, Value, eval_error, model_type};
use std::collections::BTreeMap;
use std::rc::Rc;
use warpspec_lir::ir::ArenaFn;
use warpspec_lir::ir::{BinOp, Int};
use warpspec_syntax::lower::Ast;

/// A map's domain words: each word's code and the bits it may set
pub type DomWords = Vec<(Root, u64)>;

/// A map's domain words and its values, one per key
pub type MapParts = (DomWords, Vec<V>);

/// A sequence's length and its elements, each with whether it lies within that length
type SeqItems = (V, Vec<(V, V)>);

/// A runtime key as its index among the sorted values it may take
struct IndexedKey {
    keys: Rc<Univ>,
    /// The index, as a `u64` temp
    idx: Root,
}

/// What a value whose key is never in the domain holds; operations never read it
fn absent() -> V {
    V::C(Value::Bool(false))
}

/// The may-mask bit of key index `i`
fn may(dom: &[(Root, u64)], i: usize) -> bool {
    dom[i / 64].1 >> (i % 64) & 1 == 1
}
fn const_word(code: &Root) -> Option<u64> {
    code.constant_word()
}

/// The words of a constant domain over `keys`
fn const_words(keys: &Univ, present: impl IntoIterator<Item = usize>) -> Vec<(Root, u64)> {
    let mut ws = vec![0u64; keys.words()];
    for i in present {
        ws[i / 64] |= 1 << (i % 64);
    }
    ws.into_iter().map(|w| (Root::u64(w), w)).collect()
}

/// The sorted union of two key lists
fn union(a: Vec<Value>, b: Vec<Value>) -> Rc<Univ> {
    let Value::Set(list) = Value::stage_listed(a.into_iter().chain(b).collect()) else {
        unreachable!()
    };
    Rc::new(Univ::new(list.to_vec()))
}

/// TLC's `a.equals(b)` of two constants, None where it stops on values it cannot compare
/// (`stage::cv_tlc_eq`), which is directional: a record against a tuple stops TLC, while a
/// tuple against a record is unequal
pub(super) fn tlc_eq(a: &Value, b: &Value, ord: &TlcOrder) -> R<Option<bool>> {
    match cv_tlc_eq(a, b, ord) {
        Ok(e) => Ok(Some(e)),
        Err(m) if m.is_tlc_error() => Ok(None),
        Err(m) => Err(m),
    }
}

/// Whether TLC may stop ordering `a` against `b` in either direction, as sorting a set
/// compares its members both ways. A record takes the other side as a record whatever the
/// sizes, so a function on a key that is no string stops it; a function on an interval
/// tests each key of one as large an integer; otherwise sizes come first, then the keys and
/// then the values in order up to the first pair that differs
pub(super) fn order_stops(a: &Value, b: &Value) -> bool {
    let (ca, cb) = (top_cv(a), top_cv(b));
    if stops(ca, cb) {
        return true;
    }
    if ca != cb {
        return false;
    }
    // Some(stop) once a pair stops TLC or differs, None where every pair is equal
    let first = |xs: &[&Value], ys: &[&Value]| -> Option<bool> {
        xs.iter().zip(ys).find_map(|(x, y)| {
            if order_stops(x, y) {
                Some(true)
            } else {
                (x != y).then_some(false)
            }
        })
    };
    match (a, b) {
        _ if ca == Top::Fcn => {
            let (Some(ga), Some(gb)) = (a.stage_graph(), b.stage_graph()) else {
                return false;
            };
            let all = |g: &[(Value, Value)], f: fn(&Value) -> bool| g.iter().all(|(k, _)| f(k));
            let named = |g: &[(Value, Value)]| all(g, |k| matches!(k, Value::Str(_)));
            if !ga.is_empty() && !gb.is_empty() && named(&ga) != named(&gb) {
                return true;
            }
            if ga.len() != gb.len() {
                return false;
            }
            let ints = |g: &[(Value, Value)]| all(g, |k| matches!(k, Value::Int(_)));
            if ints(&ga) != ints(&gb) {
                return true;
            }
            let (ka, va): (Vec<&Value>, Vec<&Value>) = ga.iter().map(|(k, v)| (k, v)).unzip();
            let (kb, vb): (Vec<&Value>, Vec<&Value>) = gb.iter().map(|(k, v)| (k, v)).unzip();
            first(&ka, &kb).unwrap_or_else(|| first(&va, &vb).unwrap_or(false))
        }
        (Value::Set(xs), Value::Set(ys)) => {
            let xs: Vec<&Value> = xs.iter().collect();
            let ys: Vec<&Value> = ys.iter().collect();
            xs.len() == ys.len() && first(&xs, &ys).unwrap_or(false)
        }
        _ => false,
    }
}

/// The kinds of values two of which TLC compares without error, such as two functions on keys
/// of one kind whose values are again of one shape
#[derive(PartialEq, Eq, Debug)]
enum Shape {
    Plain(Top),
    Fun(Top, Box<Shape>),
}

/// The shape every value `v` may hold has, when they share one: scalars of one class, or maps
/// over keys of one scalar class whose possible values share one shape
fn shape(v: &V) -> Option<Shape> {
    let scalar = |c: Top| matches!(c, Top::Bool | Top::Int | Top::Str | Top::Model(_));
    match v {
        V::Map {
            keys, dom, vals, ..
        } => {
            let mut kc = keys.list.iter().map(top_cv);
            let k = kc.next()?;
            if !scalar(k) || kc.any(|c| c != k) {
                return None;
            }
            let mut vs = (0..vals.len())
                .filter(|&i| may(dom, i))
                .map(|i| shape(&vals[i]));
            let first = vs.next()??;
            vs.all(|s| s.as_ref() == Some(&first))
                .then(|| Shape::Fun(k, Box::new(first)))
        }
        _ => top(v).filter(|&c| scalar(c)).map(Shape::Plain),
    }
}

/// The words of bitset `ws` holding only the members at indices `ix`
fn select(ws: &[(Root, u64)], ix: &[usize]) -> Vec<(Root, u64)> {
    let mut sel = vec![0u64; ws.len()];
    for &i in ix {
        sel[i / 64] |= 1 << (i % 64);
    }
    ws.iter()
        .zip(sel)
        .map(|((p, m), s)| match m & s {
            0 => (Root::u64(0), 0),
            k => (Root::from(&p).binary(BinOp::BitAnd, Root::u64(s)), k),
        })
        .collect()
}

/// What decides whether TLC can compare two values: their classes, and the shapes of the
/// members it compares in order. Two values of shapes that `may_clash` rejects compare
/// without error, whatever they hold
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Form {
    Scalar(Top),
    Tup(Vec<Form>),
    Rec(Vec<(String, Form)>),
    Fun(Vec<(Form, Form)>),
    /// a set whose members share one form, None when it is empty
    Set(Option<Box<Form>>),
    /// anything else, which is compared value by value
    Other,
}

fn form(c: &Value) -> Form {
    match c {
        Value::Seq(xs, _) => Form::Tup(xs.iter().map(form).collect()),
        Value::Rec(fs, _) => Form::Rec(fs.iter().map(|(n, x)| (n.to_string(), form(x))).collect()),
        Value::Fun(kv, _) => Form::Fun(kv.iter().map(|(k, x)| (form(k), form(x))).collect()),
        Value::Set(xs) => {
            let mut fs = xs.iter().map(form);
            match fs.next() {
                None => Form::Set(None),
                Some(f) if fs.all(|g| g == f) => Form::Set(Some(Box::new(f))),
                Some(_) => Form::Other,
            }
        }
        Value::Lazy(_) => Form::Other,
        _ => Form::Scalar(top_cv(c)),
    }
}

/// Whether two values of forms `a` and `b` may stop TLC comparing them: tuples of two
/// lengths, records with other fields and sets one of which is empty are unequal before any
/// member is compared, and members are compared in order, each pair of one form compared
/// without error
fn may_clash(a: &Form, b: &Form) -> bool {
    fn any<'f>(mut xs: impl Iterator<Item = (&'f Form, &'f Form)>) -> bool {
        xs.any(|(x, y)| may_clash(x, y))
    }
    match (a, b) {
        (Form::Scalar(x), Form::Scalar(y)) => stops(*x, *y),
        (Form::Tup(xs), Form::Tup(ys)) => xs.len() == ys.len() && any(xs.iter().zip(ys)),
        (Form::Rec(fs), Form::Rec(gs)) => {
            fs.len() == gs.len()
                && fs.iter().zip(gs).all(|((n, _), (m, _))| n == m)
                && any(fs.iter().zip(gs).map(|((_, x), (_, y))| (x, y)))
        }
        (Form::Fun(kv), Form::Fun(kw)) => {
            kv.len() == kw.len()
                && (any(kv.iter().zip(kw).map(|((k, _), (j, _))| (k, j)))
                    || any(kv.iter().zip(kw).map(|((_, x), (_, y))| (x, y))))
        }
        (Form::Set(Some(x)), Form::Set(Some(y))) => may_clash(x, y),
        (Form::Set(_), Form::Set(_)) => false,
        _ => true,
    }
}

/// Whether two values of forms `a` and `b` may stop TLC ordering them in either direction
/// (`order_stops`): as `may_clash`, except that a record takes any other function as a
/// record, and a function on an interval tests each key of one as large an integer
fn may_misorder(a: &Form, b: &Form) -> bool {
    fn any<'f>(mut xs: impl Iterator<Item = (&'f Form, &'f Form)>) -> bool {
        xs.any(|(x, y)| may_misorder(x, y))
    }
    let ints = |kv: &[(Form, Form)]| kv.iter().all(|(k, _)| *k == Form::Scalar(Top::Int));
    match (a, b) {
        (Form::Scalar(x), Form::Scalar(y)) => stops(*x, *y),
        (Form::Tup(xs), Form::Tup(ys)) => xs.len() == ys.len() && any(xs.iter().zip(ys)),
        (Form::Rec(fs), Form::Rec(gs)) => {
            fs.len() == gs.len()
                && fs.iter().zip(gs).all(|((n, _), (m, _))| n == m)
                && any(fs.iter().zip(gs).map(|((_, x), (_, y))| (x, y)))
        }
        (Form::Fun(kv), Form::Fun(kw)) => {
            kv.len() == kw.len()
                && (ints(kv) != ints(kw)
                    || any(kv.iter().zip(kw).map(|((k, _), (j, _))| (k, j)))
                    || any(kv.iter().zip(kw).map(|((_, x), (_, y))| (x, y))))
        }
        (Form::Set(Some(x)), Form::Set(Some(y))) => may_misorder(x, y),
        (Form::Set(_), Form::Set(_)) => false,
        _ => true,
    }
}

/// How TLC compares two keys: testing the first for equality with the second, testing the
/// second with the first, as `f @@ g` looks each key of g up among f's, or ordering them as a
/// sort does
#[derive(Clone, Copy)]
enum Cmp {
    Eq,
    Found,
    Order,
}

impl Cmp {
    /// Whether two keys of forms `a` and `b` may stop TLC
    fn forms(self, a: &Form, b: &Form) -> bool {
        match self {
            Cmp::Eq | Cmp::Found => may_clash(a, b),
            Cmp::Order => may_misorder(a, b),
        }
    }

    /// Whether keys `a` and `b` stop TLC
    fn stops(self, a: &Value, b: &Value, ord: &TlcOrder) -> R<bool> {
        Ok(match self {
            Cmp::Eq => tlc_eq(a, b, ord)?.is_none(),
            Cmp::Found => tlc_eq(b, a, ord)?.is_none(),
            Cmp::Order => order_stops(a, b),
        })
    }
}

/// The members at indices `yi` of universe `u` that TLC cannot compare with each member at
/// indices `xi` as `cmp` compares them, listing only the members with one. Members are
/// grouped by form, so only pairs of forms that may clash are compared; past a limit the
/// generator refuses rather than leave a clash unchecked
fn clash_pairs(
    u: &Univ,
    xi: &[usize],
    yi: &[usize],
    cmp: Cmp,
    ord: &TlcOrder,
) -> R<Vec<(usize, Vec<usize>)>> {
    /// The most pairs of members of two forms the generator compares
    const MAX_PAIRS: usize = 1 << 20;
    let group = |ix: &[usize]| -> BTreeMap<Form, Vec<usize>> {
        let mut by: BTreeMap<Form, Vec<usize>> = BTreeMap::new();
        for &i in ix {
            by.entry(form(&u.list[i])).or_default().push(i);
        }
        by
    };
    let (gx, gy) = (group(xi), group(yi));
    let mut work = 0usize;
    let mut out: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (fx, xs) in &gx {
        for (fy, ys) in &gy {
            if !cmp.forms(fx, fy) {
                continue;
            }
            work += xs.len() * ys.len();
            if work > MAX_PAIRS {
                return Err(format!(
                    "comparing {} functions or sets with {} of other shapes",
                    xi.len(),
                    yi.len()
                )
                .into());
            }
            for &i in xs {
                let mut js = Vec::new();
                for &j in ys {
                    if cmp.stops(&u.list[i], &u.list[j], ord)? {
                        js.push(j);
                    }
                }
                if !js.is_empty() {
                    out.entry(i).or_default().extend(js);
                }
            }
        }
    }
    Ok(out.into_iter().collect())
}

/// The classes of the keys a domain over `keys` may hold, each with the indices holding it
fn key_classes(keys: &Univ) -> BTreeMap<Top, Vec<usize>> {
    let mut by: BTreeMap<Top, Vec<usize>> = BTreeMap::new();
    for (i, k) in keys.list.iter().enumerate() {
        by.entry(top_cv(k)).or_default().push(i);
    }
    by
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// Whether a bitset holds any of the members at indices `ix`
    fn holds_any(&self, cx: &mut Cx, ws: &[(Root, u64)], ix: &[usize]) -> V {
        let mut sel = vec![0u64; ws.len()];
        for &i in ix {
            sel[i / 64] |= 1 << (i % 64);
        }
        let parts: Vec<Root> = ws
            .iter()
            .zip(&sel)
            .filter(|((_, m), s)| *m & **s != 0)
            .map(|((p, m), s)| {
                Root::from(&p)
                    .binary(BinOp::BitAnd, Root::u64(m & s))
                    .binary(BinOp::Ne, Root::from(0))
            })
            .collect();
        if parts.is_empty() {
            return V::C(Value::Bool(false));
        }
        V::B(self.t(cx, BindTy::Bool, Root::combine(&parts, BinOp::BitOr)))
    }

    /// A bitset's member count, as Rust
    fn count_code(ws: &[(Root, u64)]) -> Root {
        let parts: Vec<Root> = ws
            .iter()
            .filter(|(_, m)| *m != 0)
            .map(|(p, _)| Root::from(&p).cast(Int::U64).count_ones())
            .collect();
        if parts.is_empty() {
            Root::u32(0)
        } else {
            Root::combine(&parts, BinOp::Add)
        }
    }

    /// TLC's error comparing two sets of keys, bitsets `xa` and `xb` over `keys`, as a sure
    /// part and a part whose order the run does not follow. Sets of one size compare member
    /// by member in order, stopping at the first pair that differs, and a pair it cannot
    /// compare stops it. Each set TLC builds holds keys of one class besides untyped model
    /// values, as building one compares its members, so two sets whose classes clash stop it
    /// at their first members. TLC orders untyped model values before any value that is no
    /// model value, so the other members are compared only where both hold the same ones.
    /// Among model values it orders them in an order the run does not know, so where the sets
    /// also hold untyped ones and differ in a typed model value that may meet a value it
    /// cannot be compared with, the run stops; with no untyped one, their least members meet
    /// first. An earlier pair where two functions or sets of one class clash only within may
    /// also end the comparison, unless each set holds that one key
    pub(super) fn keys_clash(
        &self,
        cx: &mut Cx,
        keys: &Univ,
        xa: &[(Root, u64)],
        xb: &[(Root, u64)],
    ) -> R<(V, V)> {
        let no = || V::C(Value::Bool(false));
        let by = key_classes(keys);
        let untyped: Vec<usize> = by.get(&Top::Model(None)).cloned().unwrap_or_default();
        let rest: Vec<usize> = by
            .iter()
            .filter(|(c, _)| !matches!(c, Top::Model(_)))
            .flat_map(|(_, ix)| ix.iter().copied())
            .collect();
        let one_code =
            Root::from(&Self::count_code(&select(xa, &rest))).binary(BinOp::Eq, Root::from(1));
        // class clashes, apart for those with a typed model value, whose order differs
        let (mut plain, mut models) = (no(), no());
        let (mut unsure, mut typed) = (no(), no());
        for (x, xi) in &by {
            for (y, yi) in &by {
                if stops(*x, *y) {
                    let pa = self.holds_any(cx, xa, xi);
                    let pb = self.holds_any(cx, xb, yi);
                    let both = self.and(cx, pa, pb)?;
                    if matches!(x, Top::Model(_)) || matches!(y, Top::Model(_)) {
                        models = self.or(cx, models, both)?;
                    } else {
                        plain = self.or(cx, plain, both)?;
                    }
                } else if x == y && matches!(x, Top::Fcn | Top::Set) {
                    let held = |ws: &[(Root, u64)], ix: &[usize]| -> Vec<usize> {
                        ix.iter().copied().filter(|&i| may(ws, i)).collect()
                    };
                    let pairs =
                        clash_pairs(keys, &held(xa, xi), &held(xb, yi), Cmp::Eq, &self.order)?;
                    for (i, js) in pairs {
                        let pa = self.dom_bit(cx, xa, i);
                        let pb = self.holds_any(cx, xb, &js);
                        let both = self.and(cx, pa, pb)?;
                        // sets of one key past the model values compare that pair alone
                        let one = V::B(self.t(cx, BindTy::Bool, one_code.clone()));
                        let lone = self.and(cx, both.clone(), one.clone())?;
                        plain = self.or(cx, plain, lone)?;
                        let many = self.not(cx, one)?;
                        let both = self.and(cx, both, many)?;
                        unsure = self.or(cx, unsure, both)?;
                    }
                }
            }
            // a typed model value one set holds and the other lacks, where it may meet a
            // value of a class it cannot be compared with
            if let Top::Model(Some(_)) = x {
                let foes: Vec<usize> = by
                    .iter()
                    .filter(|(c, _)| stops(*x, **c))
                    .flat_map(|(_, ix)| ix.iter().copied())
                    .collect();
                let differ = self.masks_eq(cx, &select(xa, xi), &select(xb, xi))?;
                let differ = self.not(cx, differ)?;
                let fa = self.holds_any(cx, xa, &foes);
                let fb = self.holds_any(cx, xb, &foes);
                let foe = self.or(cx, fa, fb)?;
                let hit = self.and(cx, differ, foe)?;
                typed = self.or(cx, typed, hit)?;
            }
        }
        if [&plain, &models, &unsure, &typed]
            .iter()
            .all(|c| matches!(c, V::C(Value::Bool(false))))
        {
            return Ok((no(), no()));
        }
        let count = V::B(self.t(
            cx,
            BindTy::Bool,
            Root::from(&Self::count_code(xa)).binary(BinOp::Eq, Root::from(&Self::count_code(xb))),
        ));
        // the members past the untyped model values meet only where both hold the same
        // ones, or where each set holds one member, which is compared alone; a typed model
        // value meets the other set's least member only where neither holds an untyped one
        let (untyped_same, none_untyped) = if untyped.is_empty() {
            (V::C(Value::Bool(true)), V::C(Value::Bool(true)))
        } else {
            let same = self.masks_eq(cx, &select(xa, &untyped), &select(xb, &untyped))?;
            let ua = self.holds_any(cx, xa, &untyped);
            let ub = self.holds_any(cx, xb, &untyped);
            let some = self.or(cx, ua, ub)?;
            (same, self.not(cx, some)?)
        };
        let both_one = {
            let x1 = V::B(self.t(
                cx,
                BindTy::Bool,
                Root::from(&Self::count_code(xa)).binary(BinOp::Eq, Root::from(1)),
            ));
            self.and(cx, count.clone(), x1)?
        };
        let past = self.or(cx, untyped_same.clone(), both_one.clone())?;
        let plain = self.and(cx, plain, past)?;
        let first = self.or(cx, none_untyped.clone(), both_one.clone())?;
        let models = self.and(cx, models, first)?;
        let sure = self.or(cx, plain, models)?;
        let sure = self.and(cx, sure, count.clone())?;
        let unsure = self.and(cx, unsure, count.clone())?;
        let unsure = self.and(cx, unsure, untyped_same)?;
        let lone = self.not(cx, both_one)?;
        let typed = self.and(cx, typed, count)?;
        let typed = self.and(cx, typed, lone)?;
        let open = self.not(cx, none_untyped)?;
        let typed = self.and(cx, typed, open)?;
        let unsure = self.or(cx, unsure, typed)?;
        Ok((sure, unsure))
    }

    /// `a = b` where TLC compares them: once `reached` holds, where values it cannot compare
    /// are its error
    fn eq_reached(&self, cx: &mut Cx, reached: &V, a: &V, b: &V) -> R<V> {
        self.raise_clash(cx, reached, a, b)?;
        self.test_reached(cx, reached, |cx| self.eq(cx, a, b))
    }

    /// Raises TLC's error where comparing `a` with `b` is reached and stops on values it
    /// cannot compare; looking into them raises nothing where it is not reached
    fn raise_clash(&self, cx: &mut Cx, reached: &V, a: &V, b: &V) -> R<()> {
        let clash = match reached {
            V::C(Value::Bool(false)) => return Ok(()),
            V::C(Value::Bool(true)) => self.cmp_clash(cx, a, b)?,
            r => Self::under(cx, &bv(r)?, true, |cx| self.cmp_clash(cx, a, b))?,
        };
        let stop = self.and(cx, reached.clone(), clash)?;
        if !matches!(stop, V::C(Value::Bool(false))) {
            let ok = self.not(cx, stop)?;
            self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
        }
        Ok(())
    }

    /// A map's membership in a set literal `{y1, y2, ...}`, which TLC searches in the order
    /// the spec writes it, stopping at the first equal element, so comparing an element is
    /// reached only where every earlier one differs
    pub(super) fn map_in_elems(&self, cx: &mut Cx, x: &V, ys: &[V]) -> R<V> {
        let mut found = V::C(Value::Bool(false));
        for y in ys {
            let reached = self.not(cx, found.clone())?;
            let same = self.eq_reached(cx, &reached, y, x)?;
            found = self.or(cx, found, same)?;
            if matches!(found, V::C(Value::Bool(true))) {
                break;
            }
        }
        Ok(found)
    }

    /// A map's membership in a runtime set, a bitset `ws` over `u`. TLC searches the set's
    /// sorted members in an order their values decide, comparing only members it holds, so
    /// the search is unordered over the members present
    pub(super) fn map_in_bits(&self, cx: &mut Cx, x: &V, u: &Univ, ws: &[(Root, u64)]) -> R<V> {
        let items: Vec<(Value, V)> = (0..u.len())
            .filter(|&i| may(ws, i))
            .map(|i| (u.list[i].clone(), self.dom_bit(cx, ws, i)))
            .collect();
        self.search_unordered(cx, false, items, |cx, y, g| {
            self.test_reached(cx, g, |cx| self.eq(cx, &V::C(y.clone()), x))
        })
    }

    /// Raises TLC's error where `sure` holds and stops the run where `unsure` does
    pub(super) fn raise_sure(&self, cx: &mut Cx, (sure, unsure): (V, V)) -> R<()> {
        let unsure_kind = self
            .round
            .sites
            .overflow(Why::EvalUncertain, "function", "its keys");
        for (c, kind) in [
            (sure, Kind::Error(crate::stage::Raise::Core)),
            (unsure, unsure_kind),
        ] {
            if !matches!(c, V::C(Value::Bool(false))) {
                let ok = self.not(cx, c)?;
                self.check(cx, bv(&ok)?, kind);
            }
        }
        Ok(())
    }

    /// Where comparing `a` with `b` stops TLC on values it cannot compare, taking each value
    /// an enum may hold apart. A function of a fixed domain, such as a tuple, a record or a
    /// sequence, is looked into element by element; a map's contents are compared where it
    /// is compared
    pub(super) fn cmp_clash(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        /// The most pairs of enum members the generator compares
        const MAX_PAIRS: usize = 1 << 12;
        let flat = |v: &V| matches!(v, V::C(_) | V::E(..));
        if !(flat(a) && flat(b)) {
            if let (Some(g), Some(h)) = (graph(&self.order, a), graph(&self.order, b)) {
                return self.items_clash(cx, V::C(Value::Bool(true)), &g, &h);
            }
            if let Some(c) = self.seq_clash(cx, a, b)? {
                return Ok(c);
            }
        }
        let members = |v: &V| -> Option<(Vec<Value>, Option<Root>)> {
            match v {
                V::C(x) => Some((vec![x.clone()], None)),
                V::E(u, c) => Some((u.list.clone(), Some(c.clone()))),
                _ => None,
            }
        };
        let at = |code: &Option<Root>, i: usize| match code {
            None => Root::from(true),
            Some(c) => Root::from(&c).binary(BinOp::Eq, Root::from(&i)),
        };
        let conds: Vec<Root> = match (members(a), members(b)) {
            (Some((xs, ca)), Some((ys, cb))) => {
                if xs.len() * ys.len() > MAX_PAIRS {
                    return Err(
                        format!("comparing values of {} and {} kinds", xs.len(), ys.len()).into(),
                    );
                }
                let mut out = Vec::new();
                for (i, x) in xs.iter().enumerate() {
                    for (j, y) in ys.iter().enumerate() {
                        if tlc_eq(x, y, &self.order)?.is_none() {
                            out.push(match (at(&ca, i), at(&cb, j)) {
                                (p, q) if p.is_true() => q,
                                (p, q) if q.is_true() => p,
                                (p, q) => Root::from(&p).binary(BinOp::And, Root::from(&q)),
                            });
                        }
                    }
                }
                out
            }
            (Some((xs, c)), None) | (None, Some((xs, c))) => {
                let other = if members(a).is_some() { b } else { a };
                let Some(ks) = tops(other) else {
                    return Err(format!("comparing {a:?} with {b:?}").into());
                };
                // a member stops TLC where it stops against every kind the other may hold;
                // against only some, which one the other holds decides, which is refused
                let mut out = Vec::new();
                for (i, x) in xs.iter().enumerate() {
                    let n = ks.iter().filter(|&&k| stops(top_cv(x), k)).count();
                    if n == ks.len() {
                        out.push(at(&c, i));
                    } else if n > 0 {
                        return Err(format!("comparing {a:?} with {b:?}").into());
                    }
                }
                out
            }
            // each side may hold several kinds, as a variant record that may be a model value
            // instead does: TLC stops where every pair of them stops it
            (None, None) => match (tops(a), tops(b)) {
                (Some(xs), Some(ys)) => {
                    let n = xs
                        .iter()
                        .flat_map(|&x| ys.iter().map(move |&y| stops(x, y)))
                        .filter(|&s| s)
                        .count();
                    if n == xs.len() * ys.len() {
                        vec![Root::from(true)]
                    } else if n == 0 {
                        vec![Root::from(false)]
                    } else {
                        return Err(format!("comparing {a:?} with {b:?}").into());
                    }
                }
                _ => return Err(format!("comparing {a:?} with {b:?}").into()),
            },
        };
        Ok(
            if conds.is_empty() || conds.iter().all(|c| c.boolean() == Some(false)) {
                V::C(Value::Bool(false))
            } else if conds.iter().any(Root::is_true) {
                V::C(Value::Bool(true))
            } else {
                V::B(self.t(cx, BindTy::Bool, Root::combine(&conds, BinOp::Or)))
            },
        )
    }

    /// Where TLC stops comparing two functions of fixed domains, graphs `g` and `h`, once
    /// `reached` holds: their domains key by key in order, then their values, each stopping at
    /// the first pair that differs
    fn items_clash(&self, cx: &mut Cx, reached: V, g: &[(Value, V)], h: &[(Value, V)]) -> R<V> {
        let no = V::C(Value::Bool(false));
        if g.len() != h.len() {
            return Ok(no);
        }
        for ((k, _), (j, _)) in g.iter().zip(h) {
            match tlc_eq(k, j, &self.order)? {
                None => return Ok(reached),
                Some(false) => return Ok(no),
                Some(true) => {}
            }
        }
        let xs: Vec<(V, V, V)> = g
            .iter()
            .zip(h)
            .map(|((_, x), (_, y))| (V::C(Value::Bool(true)), x.clone(), y.clone()))
            .collect();
        self.pairs_clash(cx, reached, &xs)
    }

    /// Where TLC stops comparing pairs in order, each `(inside, x, y)` compared once `reached`
    /// holds, `inside` holds and every earlier pair inside is equal
    fn pairs_clash(&self, cx: &mut Cx, mut reached: V, xs: &[(V, V, V)]) -> R<V> {
        let mut clash = V::C(Value::Bool(false));
        for (inside, x, y) in xs {
            if matches!(reached, V::C(Value::Bool(false))) {
                break;
            }
            let here = self.and(cx, reached.clone(), inside.clone())?;
            let c = self.cmp_clash(cx, x, y)?;
            let c = self.and(cx, here.clone(), c)?;
            clash = self.or(cx, clash, c)?;
            let same = self.test_reached(cx, &here, |cx| self.eq(cx, x, y))?;
            let out = self.not(cx, inside.clone())?;
            let go = self.or(cx, out, same)?;
            reached = self.and(cx, reached, go)?;
        }
        Ok(clash)
    }

    /// Where TLC stops comparing a sequence with a sequence or a function on 1..n: lengths
    /// first, then elements in order. None when neither is a runtime sequence
    fn seq_clash(&self, cx: &mut Cx, a: &V, b: &V) -> R<Option<V>> {
        let items = |cx: &mut Cx, v: &V| -> R<Option<SeqItems>> {
            Ok(Some(match v {
                V::Seq(t, c, _) => {
                    let Ty::Seq { cap, .. } = &**t else {
                        unreachable!()
                    };
                    let len = self.seq_len(cx, t, c);
                    let mut xs = Vec::new();
                    for k in 1..=cap.unwrap_or(0) as i64 {
                        let inside = self.arith(cx, "<=", V::C(Value::Int(k)), len.clone())?;
                        xs.push((inside, self.seq_at(cx, t, c, &V::C(Value::Int(k)))?));
                    }
                    (len, xs)
                }
                _ => match super::seq_graph(&self.order, v) {
                    Some(g) => (
                        V::C(Value::Int(g.len() as i64)),
                        g.into_iter()
                            .map(|(_, x)| (V::C(Value::Bool(true)), x))
                            .collect(),
                    ),
                    None => return Ok(None),
                },
            }))
        };
        if !matches!(a, V::Seq(..)) && !matches!(b, V::Seq(..)) {
            return Ok(None);
        }
        let (Some((la, xa)), Some((lb, xb))) = (items(cx, a)?, items(cx, b)?) else {
            return Ok(None);
        };
        let same = self.eq(cx, &la, &lb)?;
        let xs: Vec<(V, V, V)> = xa
            .into_iter()
            .zip(xb)
            .map(|((p, x), (_, y))| (p, x, y))
            .collect();
        Ok(Some(self.pairs_clash(cx, same, &xs)?))
    }

    /// [`Self::clash_with`] looked into only where `reached` holds, as TLC compares the pair
    /// only there: an arena comparison made elsewhere would ask about values TLC never
    /// compares, and a decline there leaves the run with no answer
    fn clash_where(&self, cx: &mut Cx, reached: &V, a: &V, b: &Value) -> R<(V, V)> {
        let no = || V::C(Value::Bool(false));
        let (s, u) = match reached {
            V::C(Value::Bool(false)) => return Ok((no(), no())),
            V::C(Value::Bool(true)) => self.clash_with(cx, a, b)?,
            r => Self::under(cx, &bv(r)?, true, |cx| self.clash_with(cx, a, b))?,
        };
        Ok((
            self.and(cx, reached.clone(), s)?,
            self.and(cx, reached.clone(), u)?,
        ))
    }

    /// Where TLC stops comparing `a` with the constant `b`, as (sure, unsure). Two tuples of
    /// one length compare element by element up to the first that differs, and two records
    /// of one field set field by field in TLC's order of their names, so a clash within one
    /// is reached only where every earlier element is equal; any other runtime function or
    /// set is looked into only where it is compared, so a clash inside one is unsure
    pub(super) fn clash_with(&self, cx: &mut Cx, a: &V, b: &Value) -> R<(V, V)> {
        let no = || V::C(Value::Bool(false));
        if let (V::Rec(_) | V::Fun(_), Value::Rec(_, _) | Value::Fun(_, _)) = (a, b)
            && let (Some(xs), Some(ys)) = (
                rec_fields(&self.order, a),
                rec_fields(&self.order, &V::C(b.clone())),
            )
        {
            let ys: Vec<(String, Value)> = ys
                .into_iter()
                .map(|(n, y)| match y {
                    V::C(c) => (n, c),
                    _ => unreachable!("a constant's fields are constants"),
                })
                .collect();
            // records of other field names are unequal before any field is compared
            if xs.len() != ys.len() || xs.iter().zip(&ys).any(|(x, y)| x.0 != y.0) {
                return Ok((no(), no()));
            }
            let names: Vec<Value> = xs
                .iter()
                .map(|(n, _)| self.order.string(n.clone()))
                .collect();
            let names: Vec<&Value> = names.iter().collect();
            let pairs: Vec<(V, Value)> = match self.order.members(&names) {
                Some(order) => order
                    .into_iter()
                    .map(|i| (xs[i].1.clone(), ys[i].1.clone()))
                    .collect(),
                // fields compared in an order not known make any clash in them unsure
                None => {
                    let mut unsure = no();
                    for ((_, x), (_, y)) in xs.iter().zip(&ys) {
                        let (s, u) = self.clash_with(cx, x, y)?;
                        let c = self.or(cx, s, u)?;
                        unsure = self.or(cx, unsure, c)?;
                    }
                    return Ok((no(), unsure));
                }
            };
            return self.ordered_clash(cx, V::C(Value::Bool(true)), &pairs);
        }
        match (a, b) {
            // the arena compares as TLC does, so TLC stops exactly where its equality fails
            (V::H(h), _) => {
                let c = self.h_const(b)?;
                let t = self.h_try(cx, ArenaFn::Eq, [h.clone(), c.clone()]);
                Ok((
                    V::B(self.t(cx, BindTy::Bool, Root::from(&t).field(1).not())),
                    no(),
                ))
            }
            (V::C(_) | V::E(..), _) => Ok((self.cmp_clash(cx, a, &V::C(b.clone()))?, no())),
            (V::Tup(_) | V::Fun(_), Value::Seq(ys, _))
                if super::seq_graph(&self.order, a).is_some_and(|g| g.len() == ys.len()) =>
            {
                let pairs: Vec<(V, Value)> = graph(&self.order, a)
                    .unwrap_or_default()
                    .into_iter()
                    .zip(ys)
                    .map(|((_, x), y)| (x, y.clone()))
                    .collect();
                self.ordered_clash(cx, V::C(Value::Bool(true)), &pairs)
            }
            // a sequence compares with a tuple as a tuple of its length does, so one of
            // another length is unequal before any element is compared
            (V::Seq(t, c, _), Value::Seq(ys, _))
                if matches!(&**t, Ty::Seq { cap: Some(_), .. }) =>
            {
                let Ty::Seq { cap: Some(cap), .. } = &**t else {
                    unreachable!()
                };
                if ys.len() > *cap {
                    return Ok((no(), no()));
                }
                let len = self.seq_len(cx, t, c);
                let at = self.eq(cx, &len, &V::C(Value::Int(ys.len() as i64)))?;
                let mut pairs = Vec::new();
                for (i, y) in ys.iter().enumerate() {
                    let x = self.seq_at(cx, t, c, &V::C(Value::Int(i as i64 + 1)))?;
                    pairs.push((x, y.clone()));
                }
                self.ordered_clash(cx, at, &pairs)
            }
            // functions on 1..n of two lengths are unequal before any element is compared
            (V::Tup(_) | V::Fun(_), Value::Seq(_, _))
                if super::seq_graph(&self.order, a).is_some() =>
            {
                Ok((no(), no()))
            }
            (V::Set(..), Value::Set(_)) => {
                let c = V::C(b.clone());
                let Some(w) = self.join_univ(a, &c) else {
                    return Err(format!("comparing {a:?} with {b}").into());
                };
                let x = self.to_mask(cx, a, &w)?;
                let y = self.to_mask(cx, &c, &w)?;
                self.set_clash(cx, &w, &x, &y)
            }
            _ => {
                let Some(ks) = tops(a) else {
                    return Err(format!("comparing {a:?} with {b}").into());
                };
                let c = top_cv(b);
                let n = ks.iter().filter(|&&k| stops(k, c)).count();
                if n == ks.len() {
                    Ok((V::C(Value::Bool(true)), no()))
                } else if n > 0
                    || ks
                        .iter()
                        .any(|&k| k == c && matches!(k, Top::Fcn | Top::Set))
                {
                    // whether TLC stops depends on the kind a holds, or on what two functions
                    // or sets hold
                    Ok((no(), V::C(Value::Bool(true))))
                } else {
                    Ok((no(), no()))
                }
            }
        }
    }

    /// Where TLC stops comparing values pairwise in order, as (sure, unsure): each pair is
    /// compared only where `reached` holds and every earlier pair is equal
    fn ordered_clash(&self, cx: &mut Cx, mut reached: V, pairs: &[(V, Value)]) -> R<(V, V)> {
        let no = || V::C(Value::Bool(false));
        let (mut sure, mut unsure) = (no(), no());
        for (x, y) in pairs {
            if matches!(reached, V::C(Value::Bool(false))) {
                break;
            }
            let (s, u) = self.clash_where(cx, &reached, x, y)?;
            sure = self.or(cx, sure, s)?;
            unsure = self.or(cx, unsure, u)?;
            let same = self.test_reached(cx, &reached, |cx| self.eq(cx, x, &V::C(y.clone())))?;
            reached = self.and(cx, reached, same)?;
        }
        Ok((sure, unsure))
    }

    /// Raises TLC's error comparing two sets, bitsets `x` and `y` over `u`, where it compares
    /// members it cannot (`set_clash`)
    pub(super) fn set_eq_clash(
        &self,
        cx: &mut Cx,
        u: &Univ,
        x: &[(Root, u64)],
        y: &[(Root, u64)],
    ) -> R<()> {
        let r = self.set_clash(cx, u, x, y)?;
        self.raise_sure(cx, r)
    }

    /// Where TLC stops comparing two sets, bitsets `x` and `y` over `u`, on members it cannot
    /// compare, as (sure, unsure): sets of one size compare their members in order, as two
    /// maps' domains do (`keys_clash`). Nothing is looked into unless members of clashing
    /// kinds may meet, so sets of one scalar kind cost nothing
    fn set_clash(&self, cx: &mut Cx, u: &Univ, x: &[(Root, u64)], y: &[(Root, u64)]) -> R<(V, V)> {
        let by = key_classes(u);
        let held = |ws: &[(Root, u64)], ix: &[usize]| -> Vec<usize> {
            ix.iter().copied().filter(|&i| may(ws, i)).collect()
        };
        let mut meet = false;
        for (a, ai) in &by {
            let xi = held(x, ai);
            if xi.is_empty() {
                continue;
            }
            for (b, bi) in &by {
                let yi = held(y, bi);
                if yi.is_empty() {
                    continue;
                }
                meet |= stops(*a, *b)
                    || matches!(a, Top::Model(Some(_)))
                    || (a == b
                        && matches!(a, Top::Fcn | Top::Set)
                        && !clash_pairs(u, &xi, &yi, Cmp::Eq, &self.order)?.is_empty());
            }
        }
        if !meet {
            return Ok((V::C(Value::Bool(false)), V::C(Value::Bool(false))));
        }
        self.keys_clash(cx, u, x, y)
    }

    /// Whether key `i` is in the domain, as a boolean
    pub(super) fn dom_bit(&self, cx: &mut Cx, dom: &[(Root, u64)], i: usize) -> V {
        let (code, m) = &dom[i / 64];
        if m >> (i % 64) & 1 == 0 {
            return V::C(Value::Bool(false));
        }
        if let Some(w) = const_word(code) {
            return V::C(Value::Bool(w >> (i % 64) & 1 == 1));
        }
        self.bit(cx, code, (i % 64) as u32)
    }

    /// Every key a function-like value may have in its domain, when it is one
    fn keys_of(&self, v: &V) -> Option<Vec<Value>> {
        Some(match v {
            V::Map { keys, .. } => keys.list.clone(),
            V::Seq(t, _, _) => {
                let Ty::Seq { cap, .. } = &**t else {
                    unreachable!()
                };
                (1..=cap.unwrap_or(0) as i64).map(Value::Int).collect()
            }
            V::E(u, _) => {
                let mut all = Vec::new();
                for x in &u.list {
                    all.extend(x.stage_graph()?.into_iter().map(|(k, _)| k));
                }
                all
            }
            V::Var(_, _, fs) => fs
                .iter()
                .map(|(n, _)| self.order.string(n.clone()))
                .collect(),
            _ => graph(&self.order, v)?.into_iter().map(|(k, _)| k).collect(),
        })
    }

    /// DOMAIN normalizes the selected receiver even if nobody enumerates the result
    pub(super) fn enum_domain(&self, cx: &mut Cx, v: &V) -> R<Option<V>> {
        if let V::E(u, c) = v {
            let mut valid = Vec::new();
            let mut keys = Vec::new();
            for (i, x) in u.list.iter().enumerate() {
                match self.order.tlc(|b| x.domain(b)) {
                    Ok(domain) => {
                        valid.push((i, i));
                        keys.extend(domain.elems()?);
                    }
                    Err(e) if e.is_tlc_error() => {}
                    Err(e) => return Err(e),
                }
            }
            if valid.is_empty() {
                return Err(eval_error("DOMAIN has no defined receiver".into()));
            }
            let keys = union(keys, vec![]);
            let held = self.match_codes(cx, c, valid);
            self.check(cx, held.clone(), Kind::Error(crate::stage::Raise::Core));
            return Self::under(cx, &held, true, |cx| {
                Ok(self
                    .as_map(cx, v, &keys)?
                    .map(|(dom, _)| map_dom(&keys, &dom)))
            });
        }
        let Some(keys) = self.keys_of(v) else {
            return Ok(None);
        };
        let keys = union(keys, vec![]);
        Ok(self.as_map(cx, v, &keys)?.map(|(dom, _)| V::Set(keys, dom)))
    }

    /// A universe holding every key of two function-like values, one of them a map; None when
    /// either is no function
    pub(super) fn map_keys(&self, a: &V, b: &V) -> Option<Rc<Univ>> {
        match (a, b) {
            (V::Map { keys: k, .. }, V::Map { keys: j, .. }) if k == j => Some(k.clone()),
            _ => Some(union(self.keys_of(a)?, self.keys_of(b)?)),
        }
    }

    /// A function-like value as a map over `keys`: its domain's words and a value per key.
    /// A key it may hold outside `keys` cannot be packed, which is checked, and requests
    /// that an inferred universe widen. None when the value is no function
    pub(super) fn as_map(&self, cx: &mut Cx, v: &V, keys: &Rc<Univ>) -> R<Option<MapParts>> {
        Ok(Some(match v {
            V::Map {
                keys: k2,
                dom,
                vals,
                ..
            } => {
                if k2 == keys {
                    (dom.clone(), vals.clone())
                } else {
                    let ws = self.to_mask(cx, &V::Set(k2.clone(), dom.clone()), keys)?;
                    let vs = keys
                        .list
                        .iter()
                        .map(|k| Ok(k2.code_of(k)?.map_or_else(absent, |i| vals[i].clone())))
                        .collect::<R<_>>()?;
                    (ws, vs)
                }
            }
            V::Seq(t, c, _) => {
                let Ty::Seq { cap, .. } = &**t else {
                    unreachable!()
                };
                let len = self.seq_len(cx, t, c);
                let mut bits = vec![V::C(Value::Bool(false)); keys.len()];
                let mut vs = vec![absent(); keys.len()];
                for k in 1..=cap.unwrap_or(0) as i64 {
                    let inside = self.arith(cx, "<=", V::C(Value::Int(k)), len.clone())?;
                    match keys.int_code(k) {
                        Some(i) => {
                            bits[i] = inside;
                            vs[i] = self.seq_at(cx, t, c, &V::C(Value::Int(k)))?;
                        }
                        None => {
                            self.round.feedback.want(keys, &Value::Int(k));
                            let ok = self.not(cx, inside)?;
                            if !matches!(ok, V::C(Value::Bool(true))) {
                                let k = self.round.sites.overflow(
                                    Why::EncodingLimit,
                                    "function",
                                    "its keys",
                                );
                                self.check(cx, bv(&ok)?, k);
                            }
                        }
                    }
                }
                let V::Set(_, ws) = self.bits_to_set(cx, keys.clone(), bits)? else {
                    unreachable!()
                };
                (ws, vs)
            }
            V::E(u, c) => {
                // one of several constant functions: each one's map, chosen by which it is; a
                // member with a key outside `keys`, or one that is no function, such as a model
                // value standing for none, stops the run only where it is the one held
                if u.list.iter().all(|x| x.stage_graph().is_none()) {
                    return Ok(None);
                }
                let mut acc: Option<V> = None;
                for (i, x) in u.list.iter().enumerate().rev() {
                    let cs = Root::from(&c).binary(BinOp::Eq, Root::from(&i));
                    let hit = V::B(self.t(cx, BindTy::Bool, cs.clone()));
                    let one =
                        Self::under(cx, &cs, true, |cx| self.as_map(cx, &V::C(x.clone()), keys))?;
                    let Some((d, vs)) = one else {
                        let k =
                            self.round
                                .sites
                                .overflow(Why::EncodingLimit, "function", "its keys");
                        self.check(cx, Root::from(&c).binary(BinOp::Ne, Root::from(&i)), k);
                        continue;
                    };
                    let m = V::Map {
                        keys: keys.clone(),
                        dom: d,
                        vals: vs,
                        repr: self.untracked_repr(),
                    };
                    acc = Some(match acc {
                        None => m,
                        Some(rest) => self.map_select(cx, &hit, m, rest)?,
                    });
                }
                match acc {
                    Some(V::Map { dom, vals, .. }) => (dom, vals),
                    _ => return Ok(None),
                }
            }
            V::Var(u, c, fs) => {
                // a variant record: each field in the domain where its field set has it. An
                // untyped model value it may be instead is no function, which stops the run
                // where it is the one held, as for an enum's members
                if let Some(rec) = self.is_record(cx, v)
                    && !matches!(rec, V::C(Value::Bool(true)))
                {
                    let k = self.round.sites.overflow(
                        Why::EncodingLimit,
                        "function",
                        "records of its field sets",
                    );
                    self.check(cx, bv(&rec)?, k);
                }
                let shape = V::E(u.clone(), c.clone());
                let mut bits = vec![V::C(Value::Bool(false)); keys.len()];
                let mut vs = vec![absent(); keys.len()];
                for (n, x) in fs {
                    let has = self.has_field(cx, &shape, n)?;
                    let k = self.order.string(n.clone());
                    match keys.code_of(&k)? {
                        Some(i) => {
                            bits[i] = has;
                            vs[i] = x.clone();
                        }
                        None => {
                            self.round.feedback.want(keys, &k);
                            let ok = self.not(cx, has)?;
                            if !matches!(ok, V::C(Value::Bool(true))) {
                                let k = self.round.sites.overflow(
                                    Why::EncodingLimit,
                                    "function",
                                    "its keys",
                                );
                                self.check(cx, bv(&ok)?, k);
                            }
                        }
                    }
                }
                let V::Set(_, ws) = self.bits_to_set(cx, keys.clone(), bits)? else {
                    unreachable!()
                };
                (ws, vs)
            }
            _ => {
                let Some(g) = graph(&self.order, v) else {
                    return Ok(None);
                };
                let mut present = Vec::new();
                let mut vs = vec![absent(); keys.len()];
                for (k, x) in g {
                    match keys.code_of(&k)? {
                        Some(i) => {
                            present.push(i);
                            vs[i] = x;
                        }
                        None => {
                            self.round.feedback.want(keys, &k);
                            let k = self.round.sites.overflow(
                                Why::EncodingLimit,
                                "function",
                                "its keys",
                            );
                            self.check(cx, false.into(), k);
                        }
                    }
                }
                (const_words(keys, present), vs)
            }
        }))
    }

    /// Whether two function-like values, one of them a map, are equal: the same domain, and
    /// the same value at each key in it
    pub(super) fn map_eq(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        // an untyped model value a variant record may hold is unequal to any function, so
        // the functions are compared, and their errors raised, only where both are records
        let mut recs = V::C(Value::Bool(true));
        for v in [a, b] {
            if let Some(r) = self.is_record(cx, v) {
                recs = self.and(cx, recs, r)?;
            }
        }
        match recs {
            V::C(Value::Bool(true)) => self.fns_eq(cx, a, b),
            V::C(_) => Ok(V::C(Value::Bool(false))),
            recs => {
                let cs = bv(&recs)?;
                let eq = Self::under(cx, &cs, true, |cx| self.fns_eq(cx, a, b))?;
                self.and(cx, recs, eq)
            }
        }
    }

    /// [`Gen::map_eq`] where neither side is an untyped model value
    fn fns_eq(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        let Some(keys) = self.map_keys(a, b) else {
            self.not_fn_error(cx, a, b);
            return Ok(V::C(Value::Bool(false)));
        };
        let (Some((da, va)), Some((db, vb))) =
            (self.as_map(cx, a, &keys)?, self.as_map(cx, b, &keys)?)
        else {
            self.not_fn_error(cx, a, b);
            return Ok(V::C(Value::Bool(false)));
        };
        // a fixed operand can still carry the deferred sort failure of an override.
        // for a runtime domain only the keys present in this state participate
        let sort_stops = |spec: warpspec_tlc_value::FcnSpec, keys: Vec<&Value>| {
            self.order.stops(|b| spec.sort_stops(&keys, b))
        };
        let fixed_stops = |c: &Value| {
            let Value::Fun(kv, _) = c else { return false };
            sort_stops(
                crate::univ::fcn_spec_of(c),
                kv.iter().map(|(k, _)| k).collect(),
            )
        };
        for (v, dom) in [(a, &da), (b, &db)] {
            let stops = match v {
                V::C(c) => fixed_stops(c),
                V::Fun(kv) => sort_stops(super::repr_of(v), kv.iter().map(|(k, _)| k).collect()),
                V::E(u, index) => {
                    // each alternative retains its own normalization state
                    let failed: Vec<_> = u
                        .list
                        .iter()
                        .enumerate()
                        .filter_map(|(i, c)| fixed_stops(c).then_some(i))
                        .collect();
                    let hit = self.one_of(cx, index, &failed);
                    self.raise_if(cx, hit, Kind::Error(super::Raise::Core))?;
                    continue;
                }
                V::Map { .. } => {
                    self.check_sortable(cx, &keys, dom)?;
                    continue;
                }
                _ => continue,
            };
            if stops {
                self.check(cx, false.into(), Kind::Error(super::Raise::Core));
                return Ok(V::C(Value::Bool(false)));
            }
        }
        // TLC compares the domains before any value
        let (mut sure, mut unsure) = self.keys_clash(cx, &keys, &da, &db)?;
        // a function on an interval of integers, such as a tuple, compares its domain with
        // one as large by testing that each key is an integer, so a model value stops TLC
        // there, while a function on the same integers listed as a set finds a model value
        // only unequal; a tuple (written out, from a sequence operator or built on an
        // interval) is the former, any other value may be either
        let models: Vec<usize> = (0..keys.len())
            .filter(|&i| matches!(&keys.list[i], Value::Model(m) if model_type(m).is_none()))
            .collect();
        if !models.is_empty() {
            let ints = |v: &V| {
                self.keys_of(v)
                    .is_some_and(|ks| ks.iter().all(|k| matches!(k, Value::Int(_))))
            };
            for (v, other) in [(a, &db), (b, &da)] {
                if !ints(v) {
                    continue;
                }
                let count = V::B(
                    self.t(
                        cx,
                        BindTy::Bool,
                        Root::from(&Self::count_code(&da))
                            .binary(BinOp::Eq, Root::from(&Self::count_code(&db))),
                    ),
                );
                let held = self.holds_any(cx, other, &models);
                let hit = self.and(cx, count, held)?;
                if matches!(v, V::Tup(_)) {
                    sure = self.or(cx, sure, hit)?;
                } else {
                    unsure = self.or(cx, unsure, hit)?;
                }
            }
        }
        // a record on the left calls `b.toRcd()` before comparing lengths, stopping on any
        // interval-domain function (even empty) or any non-string key in `b`; a non-record on
        // the left calls `FcnRcdValue.equals`, which compares lengths first and only stops via
        // `keys_clash` / `models` above when the two domains have equal size
        let non_empty_rec = |v: &V| match v {
            V::Rec(fs) => !fs.is_empty(),
            V::C(Value::Rec(fs, _)) => !fs.is_empty(),
            V::Var(..) => true,
            _ => false,
        };
        if non_empty_rec(a) {
            let b_intv = self.fcn_repr(b).interval();
            let ix: Vec<usize> = (0..keys.len())
                .filter(|&i| !matches!(keys.list[i], Value::Str(_)))
                .collect();
            let non_str = self.holds_any(cx, &db, &ix);
            let bad = match &b_intv {
                Intv::Unknown => {
                    let empty = self.masks_eq(cx, &db, &const_words(&keys, []))?;
                    if !matches!(empty, V::C(Value::Bool(false))) {
                        return Err(unknown_form("when comparing with a record").into());
                    }
                    non_str
                }
                Intv::No => non_str,
                Intv::Yes => V::C(Value::Bool(true)),
                Intv::Cond(c) => self.or(cx, V::B(c.clone()), non_str)?,
            };
            sure = self.or(cx, sure, bad)?;
        }
        self.raise_sure(cx, (sure, unsure))?;
        let mut acc = self.masks_eq(cx, &da, &db)?;
        for i in 0..keys.len() {
            if matches!(acc, V::C(Value::Bool(false))) {
                break;
            }
            // a key only one side may hold is settled by the domains
            if !may(&da, i) || !may(&db, i) {
                continue;
            }
            // TLC compares values in key order only once the domains match, stopping at the
            // first that differs, so an error comparing this pair is raised only then
            let bit = self.dom_bit(cx, &da, i);
            let reached = self.and(cx, acc.clone(), bit)?;
            let same = self.eq_reached(cx, &reached, &va[i], &vb[i])?;
            if matches!(same, V::C(Value::Bool(true))) {
                continue;
            }
            let bit = self.dom_bit(cx, &da, i);
            let out = self.not(cx, bit)?;
            let ok = self.or(cx, out, same)?;
            acc = self.and(cx, acc, ok)?;
        }
        Ok(acc)
    }

    /// TLC's error comparing a function with a value that is no function, such as an integer,
    /// a Boolean, a set or a typed model value; an untyped model value is only unequal to it
    fn not_fn_error(&self, cx: &mut Cx, a: &V, b: &V) {
        if [a, b]
            .iter()
            .any(|v| top(v).is_some_and(|c| stops(Top::Fcn, c)))
        {
            self.check(cx, false.into(), Kind::Error(crate::stage::Raise::Core));
        }
    }

    /// `k :> v` for a runtime key: a map over every key `k` may be, holding `v` at the one
    /// it is. None when what `k` may be is unknown or too many to list
    pub(super) fn map_single(&self, cx: &mut Cx, k: &V, v: V) -> R<Option<V>> {
        let (keys, dom) = match self.indexed_key(cx, k) {
            // a key that is an index into its sorted values sets its one bit directly, with
            // no comparison against the values of other kinds it might have been
            Some(IndexedKey { keys, idx }) => {
                let dom = self.dom_one_hot(cx, &idx, keys.len());
                (keys, dom)
            }
            None => {
                let Some(ps) = possible(self, k) else {
                    return Ok(None);
                };
                let keys = union(ps, vec![]);
                let dom = self.to_mask(cx, &V::Elems(vec![k.clone()]), &keys)?;
                (keys, dom)
            }
        };
        let vals = vec![v; keys.len()];
        Ok(Some(V::Map {
            keys,
            dom,
            vals,
            repr: Repr::Listed,
        }))
    }

    /// A runtime key held as its index among the sorted values it may take: an enum's
    /// member, a Boolean or an integer of a small known range
    fn indexed_key(&self, cx: &mut Cx, k: &V) -> Option<IndexedKey> {
        let (list, idx) = match k {
            V::E(u, c) => (u.list.clone(), Root::from(&c).cast(Int::U64)),
            V::B(c) => (
                vec![Value::Bool(false), Value::Bool(true)],
                Root::from(&c).cast(Int::U64),
            ),
            V::I(c) => {
                let (lo, hi) = self.irange(k)?;
                if hi.checked_sub(lo)? >= super::MAX_POSSIBLE as i64 {
                    return None;
                }
                (
                    (lo..=hi).map(Value::Int).collect(),
                    Root::from(&c)
                        .binary(BinOp::Sub, Root::i64(lo))
                        .cast(Int::U64),
                )
            }
            _ => return None,
        };
        let keys = Rc::new(Univ::new(list));
        (!keys.is_empty()).then(|| IndexedKey {
            idx: self.t(cx, BindTy::U64, idx),
            keys,
        })
    }

    /// The domain words over `len` keys holding the one key at index `idx`
    fn dom_one_hot(&self, cx: &mut Cx, idx: &Root, len: usize) -> DomWords {
        let nw = len.div_ceil(64);
        (0..nw)
            .map(|w| {
                let m = mask((len - 64 * w).min(64) as u32);
                let code = if nw == 1 {
                    Root::u64(1).binary(BinOp::Shl, Root::from(&idx))
                } else {
                    Root::from(&idx)
                        .binary(BinOp::Shr, Root::from(6))
                        .binary(BinOp::Eq, Root::from(&w))
                        .select(
                            Root::u64(1).binary(
                                BinOp::Shl,
                                Root::from(&idx).binary(BinOp::BitAnd, Root::from(63)),
                            ),
                            Root::u64(0),
                        )
                };
                (self.t(cx, BindTy::U64, code), m)
            })
            .collect()
    }

    /// `f @@ g` for function-like values, one of them held at runtime: the union of their
    /// domains, holding f's value where f has the key and g's elsewhere. None when either is
    /// no function
    pub(super) fn map_merge(&self, cx: &mut Cx, f: &V, g: &V) -> R<Option<V>> {
        let (Some(kf), Some(kg)) = (self.keys_of(f), self.keys_of(g)) else {
            return Ok(None);
        };
        // a function with no key adds none, so a sequence or map is the result as it is held,
        // and `<<>> @@ s` stays a sequence that Len, Head and Append take. Anything else, such
        // as a record or a value that may be a model value, goes through `as_map`, which TLC's
        // function check and its function comparisons come from, as TLC's result is a function
        // `CombineFcn` (`@@`) always builds `FcnRcdValue(domain, values)` with `intv == null`,
        // so even a fast-path identity merge gives the listed form
        let clear_intv = |v: &V| match v {
            V::Map {
                keys, dom, vals, ..
            } => V::Map {
                keys: keys.clone(),
                dom: dom.clone(),
                vals: vals.clone(),
                repr: Repr::Listed,
            },
            V::Seq(t, c, _) => V::Seq(t.clone(), c.clone(), Repr::Listed),
            _ => v.clone(),
        };
        let held = |v: &V| matches!(v, V::Seq(..) | V::Map { .. });
        if kf.is_empty() && held(g) {
            return Ok(Some(clear_intv(g)));
        }
        if kg.is_empty() && held(f) {
            return Ok(Some(clear_intv(f)));
        }
        let Some(keys) = self.map_keys(f, g) else {
            return Ok(None);
        };
        let (Some((df, vf)), Some((dg, vg))) =
            (self.as_map(cx, f, &keys)?, self.as_map(cx, g, &keys)?)
        else {
            return Ok(None);
        };
        self.merge_clash(cx, &keys, &df, &dg)?;
        let mut dom = Vec::new();
        for ((p, m), (q, n)) in df.iter().zip(&dg) {
            dom.push(match (p.constant_word(), q.constant_word()) {
                _ if m | n == 0 => (Root::u64(0), 0),
                (_, Some(0)) => (p.clone(), *m),
                (Some(0), _) => (q.clone(), *n),
                _ if p == q => (p.clone(), m | n),
                _ => (
                    self.t(
                        cx,
                        BindTy::U64,
                        Root::from(&p).binary(BinOp::BitOr, Root::from(&q)),
                    ),
                    m | n,
                ),
            });
        }
        let mut vals = Vec::new();
        for (i, (x, y)) in vf.into_iter().zip(vg).enumerate() {
            vals.push(match (may(&df, i), may(&dg, i)) {
                // one word for both: g holds the key exactly where f does, so f's value is
                // the one taken
                (true, true) if df[i / 64].0 == dg[i / 64].0 => x,
                (true, true) => match self.dom_bit(cx, &df, i) {
                    // converting g's value is reached only where the key is in the result,
                    // which it lacks where neither holds it
                    has @ V::B(_) => match self.dom_bit(cx, &dom, i) {
                        V::B(inside) => {
                            Self::under(cx, &inside, true, |cx| self.select(cx, &has, x, y))?
                        }
                        _ => self.select(cx, &has, x, y)?,
                    },
                    has => self.select(cx, &has, x, y)?,
                },
                (true, false) => x,
                (false, true) => y,
                (false, false) => absent(),
            });
        }
        Ok(Some(V::Map {
            keys,
            dom,
            vals,
            repr: Repr::Listed,
        }))
    }

    /// TLC's error building `f @@ g`, whose domains are bitsets `df` and `dg` over `keys`: it
    /// compares each key of g with f's keys in turn until one is equal, so a key of g meets
    /// every key of f where f lacks it, and a pair TLC cannot compare stops it. A key of f's
    /// domain holds no key of a class clashing with another of its keys, as building it
    /// would have compared them, so a key of g clashing in class with one of f's is never in
    /// f's domain. Two functions or sets of one class that clash within meet where f lacks
    /// g's key, and a key that clashes with itself, such as `{TRUE, 0}`, always meets itself;
    /// where f holds g's key and it is another, TLC's order of f's keys decides whether they
    /// meet, which the run does not know, so it stops. Keys whose classes never clash raise
    /// nothing. Each test is g's key's `equals` on f's, as TLC calls it
    fn merge_clash(
        &self,
        cx: &mut Cx,
        keys: &Univ,
        df: &[(Root, u64)],
        dg: &[(Root, u64)],
    ) -> R<()> {
        let no = || V::C(Value::Bool(false));
        let held = |ws: &[(Root, u64)], ix: &[usize]| -> Vec<usize> {
            ix.iter().copied().filter(|&i| may(ws, i)).collect()
        };
        let by = key_classes(keys);
        let (mut sure, mut unsure) = (no(), no());
        for (x, xi) in &by {
            let xf = held(df, xi);
            if xf.is_empty() {
                continue;
            }
            for (y, yi) in &by {
                let yg = held(dg, yi);
                if yg.is_empty() {
                    continue;
                }
                if stops(*x, *y) {
                    let pf = self.any_bit(cx, df, &xf);
                    let pg = self.any_bit(cx, dg, &yg);
                    let both = self.and(cx, pf, pg)?;
                    sure = self.or(cx, sure, both)?;
                } else if x == y && matches!(x, Top::Fcn | Top::Set) {
                    for (i, js) in clash_pairs(keys, &xf, &yg, Cmp::Found, &self.order)? {
                        for j in js {
                            let pf = self.dom_bit(cx, df, i);
                            let pg = self.dom_bit(cx, dg, j);
                            let pair = self.and(cx, pf, pg)?;
                            // g's key meets itself among f's keys: no key of f equals it
                            // before it does, so TLC compares the two whatever its order
                            if i == j {
                                sure = self.or(cx, sure, pair)?;
                                continue;
                            }
                            let also = self.dom_bit(cx, df, j);
                            let met = self.and(cx, pair.clone(), also.clone())?;
                            unsure = self.or(cx, unsure, met)?;
                            let lacks = self.not(cx, also)?;
                            let met = self.and(cx, pair, lacks)?;
                            sure = self.or(cx, sure, met)?;
                        }
                    }
                }
            }
        }
        self.raise_sure(cx, (sure, unsure))
    }

    /// Whether a bitset holds any of the members at indices `ix`, decided when generating
    /// where each of their words is a constant
    fn any_bit(&self, cx: &mut Cx, ws: &[(Root, u64)], ix: &[usize]) -> V {
        let mut acc = false;
        for &i in ix {
            match const_word(&ws[i / 64].0) {
                Some(w) => acc |= w >> (i % 64) & 1 == 1,
                None => return self.holds_any(cx, ws, ix),
            }
        }
        V::C(Value::Bool(acc))
    }

    /// IF c THEN a ELSE b for function-like values, one of them a map
    pub(super) fn map_select(&self, cx: &mut Cx, c: &V, a: V, b: V) -> R<V> {
        let cs = bv(c)?;
        let keys = self
            .map_keys(&a, &b)
            .ok_or_else(|| format!("cannot select between {a:?} and {b:?}"))?;
        let pa = Self::under(cx, &cs, true, |cx| self.as_map(cx, &a, &keys))?;
        let pb = Self::under(cx, &cs, false, |cx| self.as_map(cx, &b, &keys))?;
        let (Some((da, va)), Some((db, vb))) = (pa, pb) else {
            return Err(format!("cannot select between {a:?} and {b:?}").into());
        };
        let mut dom = Vec::new();
        for ((p, m), (q, n)) in da.iter().zip(&db) {
            dom.push(if m | n == 0 {
                (Root::u64(0), 0)
            } else {
                (
                    self.t(
                        cx,
                        BindTy::U64,
                        Root::from(&cs).select(Root::from(&p), Root::from(&q)),
                    ),
                    m | n,
                )
            });
        }
        let mut vals = Vec::new();
        for (i, (x, y)) in va.into_iter().zip(vb).enumerate() {
            vals.push(match (may(&da, i), may(&db, i)) {
                (true, true) => self.select(cx, c, x, y)?,
                (true, false) => x,
                (false, true) => y,
                (false, false) => absent(),
            });
        }
        let repr = self.select_fcn_repr(cx, c, &a, &b)?;
        Ok(V::Map {
            keys,
            dom,
            vals,
            repr,
        })
    }

    /// f[k] for a map: a key outside the domain is TLC's error
    pub(super) fn map_apply(
        &self,
        cx: &mut Cx,
        keys: &Rc<Univ>,
        dom: &[(Root, u64)],
        vals: &[V],
        k: &V,
    ) -> R<V> {
        if let V::C(kc) = k {
            let Some(i) = keys.code_of(kc)? else {
                return Err(eval_error(format!("{kc} outside the domain")));
            };
            match self.dom_bit(cx, dom, i) {
                V::C(Value::Bool(false)) => {
                    return Err(eval_error(format!("{kc} outside the domain")));
                }
                V::C(Value::Bool(true)) => {}
                b => self.check(cx, bv(&b)?, Kind::Error(crate::stage::Raise::Core)),
            }
            return Ok(vals[i].clone());
        }
        let inside = self.holds(cx, k, &map_dom(keys, dom))?;
        match &inside {
            V::C(Value::Bool(false)) => {
                return Err(eval_error(format!("{k:?} outside the domain")));
            }
            V::C(Value::Bool(true)) => {}
            b => self.check(cx, bv(b)?, Kind::Error(crate::stage::Raise::Core)),
        }
        let mut acc: Option<V> = None;
        for i in (0..keys.len()).rev() {
            if !may(dom, i) {
                continue;
            }
            let hit = self.eq(cx, k, &V::C(keys.list[i].clone()))?;
            if matches!(hit, V::C(Value::Bool(false))) {
                continue;
            }
            acc = Some(match acc {
                None => vals[i].clone(),
                Some(rest) => self.select(cx, &hit, vals[i].clone(), rest)?,
            });
        }
        acc.ok_or_else(|| eval_error(format!("{k:?} outside the domain")))
    }

    /// [f EXCEPT ![k]... = e] for a map: each key `k` may be is rewritten under the test that
    /// it is `k` and in the domain; a key outside the domain leaves f as it is, and TLC then
    /// does not evaluate e
    #[allow(clippy::too_many_arguments)]
    pub(super) fn map_except(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        keys: Rc<Univ>,
        dom: Vec<(Root, u64)>,
        mut vals: Vec<V>,
        repr: Repr,
        key: &V,
        rest: &[V],
        e: &'a Ast,
        how: super::IntDomain,
        rest_doms: &[super::ExceptDom],
    ) -> R<V> {
        use super::IntDomain;
        // TLC looks a key up in a function built on an interval as an integer and in a
        // record as a string, stopping on any other key, even where the function is empty
        // (`FcnRcdValue.select`, `RecordValue.select`); it looks one up in a function on
        // a listed set by comparing it with the domain's keys
        match how {
            IntDomain::Interval => self.key_stops(cx, key, |t| t != Top::Int)?,
            IntDomain::Record => self.key_stops(cx, key, |t| t != Top::Str)?,
            IntDomain::Listed | IntDomain::Unknown => {
                self.listed_key_stops(cx, &keys, &dom, key, how == IntDomain::Unknown)?
            }
        }
        let listed = matches!(how, IntDomain::Listed | IntDomain::Unknown);
        for i in 0..keys.len() {
            if !may(&dom, i) {
                continue;
            }
            let bit = self.dom_bit(cx, &dom, i);
            let hit = match key {
                // a key read from the arena that TLC cannot compare with this one stopped it
                // above where this one is in the domain, and is no hit elsewhere; the arena
                // compares them only there, as TLC does
                V::H(h) if listed => {
                    let c = self.h_const(&keys.list[i])?;
                    let eq = |cx: &mut Cx| self.h_try(cx, ArenaFn::Eq, [h.clone(), c.clone()]);
                    let t = match &bit {
                        V::C(Value::Bool(false)) => continue,
                        V::C(Value::Bool(true)) => eq(cx),
                        b => Self::under(cx, &bv(b)?, true, eq),
                    };
                    V::B(self.t(cx, BindTy::Bool, Root::from(&t).field(0)))
                }
                _ => self.eq(cx, key, &V::C(keys.list[i].clone()))?,
            };
            if matches!(hit, V::C(Value::Bool(false))) {
                continue;
            }
            let hit = self.and(cx, hit, bit)?;
            let old = vals[i].clone();
            // TLC evaluates the replacement only where the key is in the domain
            vals[i] = self.except_where(cx, env, &hit, old, rest, e, rest_doms)?;
        }
        Ok(V::Map {
            keys,
            dom,
            vals,
            repr,
        })
    }

    /// TLC's stops looking EXCEPT key `key` up in a function on a listed set whose keys
    /// are those of `keys` in `dom`: it compares the key with them and stops on one it cannot
    /// compare with them. Where how the function was built is `unknown`, it may instead be
    /// a tuple or a function on an interval, which stop on a key that is no integer, so the
    /// run stops where TLC's result turns on which
    fn listed_key_stops(
        &self,
        cx: &mut Cx,
        keys: &Rc<Univ>,
        dom: &[(Root, u64)],
        key: &V,
        unknown: bool,
    ) -> R<()> {
        // a key that may be of several kinds is taken apart by the kind it holds
        let kinds: Vec<(Top, V)> = match (top(key), key) {
            (Some(c), _) => vec![(c, V::C(Value::Bool(true)))],
            (None, V::E(u, _)) => {
                let mut by: BTreeMap<Top, V> = BTreeMap::new();
                for x in &u.list {
                    let is = self.eq(cx, key, &V::C(x.clone()))?;
                    let was = by.remove(&top_cv(x)).unwrap_or(V::C(Value::Bool(false)));
                    by.insert(top_cv(x), self.or(cx, was, is)?);
                }
                by.into_iter().collect()
            }
            // a key read from the arena is of a kind known only at run time, and all that is
            // asked of it below is whether it is an integer
            (None, V::H(_)) => Vec::new(),
            (None, _) => return Err(format!("an EXCEPT key {key:?} of no known kind").into()),
        };
        let mut other = V::C(Value::Bool(false));
        for (c, is) in &kinds {
            if *c != Top::Int {
                other = self.or(cx, other, is.clone())?;
            }
        }
        if let V::H(h) = key {
            let t = self.h_try(cx, ArenaFn::GetInt, h);
            other = V::B(self.t(cx, BindTy::Bool, Root::from(&t).field(1).not()));
        }
        // the domain's keys compare with one another without error, so a key equal to one
        // never clashes with another, and the order TLC looks them up in does not matter
        let mut sure = V::C(Value::Bool(false));
        let mut unsure = V::C(Value::Bool(false));
        for (i, k) in keys.list.iter().enumerate() {
            if !may(dom, i) {
                continue;
            }
            let bit = self.dom_bit(cx, dom, i);
            let (s, u) = self.clash_where(cx, &bit, key, k)?;
            sure = self.or(cx, sure, s)?;
            unsure = self.or(cx, unsure, u)?;
        }
        self.raise_sure(cx, (sure, unsure))?;
        if !unknown {
            return Ok(());
        }
        // on an empty domain TLC stops for such a key on the tuple <<>> but not on a function
        // built empty, and on a domain of integers it stops for an untyped model value in a
        // function built on an interval but not in one on a listed set
        if !matches!(other, V::C(Value::Bool(false))) {
            let empty = self.masks_eq(cx, dom, &const_words(keys, []))?;
            let both = self.and(cx, other, empty)?;
            if !matches!(both, V::C(Value::Bool(false))) {
                let ok = self.not(cx, both)?;
                let k = self
                    .round
                    .sites
                    .overflow(Why::EvalUncertain, "function", "its keys");
                self.check(cx, bv(&ok)?, k);
            }
        }
        self.interval_stops(cx, key, keys.list.iter(), super::IntDomain::Unknown)
    }

    /// A map packed as the sequence type `t`, where its domain is 1..n: its length, then its
    /// values, zero past it so equal sequences pack equal. A domain that is no such range
    /// stops the run, and so does one longer than the type holds, unless a CONSTRAINT bounds
    /// that length, which then prunes the state as TLC does
    pub(super) fn map_to_seq(
        &self,
        cx: &mut Cx,
        t: &Ty,
        keys: &Rc<Univ>,
        dom: &[(Root, u64)],
        vals: &[V],
    ) -> R<Root> {
        let Ty::Seq { elem, cap_c, .. } = t else {
            unreachable!()
        };
        let (lw, ew, cap) = Self::seq_parts(t);
        let wd = super::Word::of(&self.round.words, t);
        let at = |k: usize| keys.int_code(k as i64);
        // every key that is no positive integer is absent, and each that is follows the one
        // before it; one past the type's length is a sequence too long for it
        let mut ok = V::C(Value::Bool(true));
        let mut long = V::C(Value::Bool(false));
        let mut graph = Vec::new();
        for (i, k) in keys.list.iter().enumerate() {
            if !may(dom, i) {
                continue;
            }
            graph.push((k.clone(), vals[i].clone()));
            let bit = self.dom_bit(cx, dom, i);
            let fine = match k {
                Value::Int(n) if *n >= 1 => {
                    if *n > cap as i64 {
                        long = self.or(cx, long, bit.clone())?;
                    }
                    if *n == 1 {
                        continue;
                    }
                    match usize::try_from(*n - 1).ok().and_then(at) {
                        Some(j) => {
                            let prev = self.dom_bit(cx, dom, j);
                            let out = self.not(cx, bit)?;
                            self.or(cx, out, prev)?
                        }
                        None => self.not(cx, bit)?,
                    }
                }
                _ => self.not(cx, bit)?,
            };
            ok = self.and(cx, ok, fine)?;
        }
        // a domain that may be no 1..n, such as one `k :> v` or `@@` builds with an integer
        // key, keeps every key the map may hold, so the next round types a map over them
        if !matches!(ok, V::C(Value::Bool(true))) {
            self.widen_to_map(elem, 0, &graph);
            let k = self
                .round
                .sites
                .overflow(Why::EncodingLimit, "function", "its keys");
            self.check(cx, bv(&ok)?, k);
        }
        let long = self.and(cx, ok, long)?;
        if !matches!(long, V::C(Value::Bool(false))) {
            let fits = self.not(cx, long)?;
            let kind = if *cap_c {
                Kind::Constrained
            } else {
                self.round.sites.overflow(
                    Why::SeqLen,
                    "sequence",
                    format!("at most {cap} elements"),
                )
            };
            self.check(cx, bv(&fits)?, kind);
        }
        let mut held = Vec::new();
        let mut parts = Vec::new();
        for k in 1..=cap {
            let Some(i) = at(k).filter(|&i| may(dom, i)) else {
                continue;
            };
            held.push(i);
            let bit = self.dom_bit(cx, dom, i);
            let e = match &bit {
                V::C(Value::Bool(false)) => continue,
                V::C(_) => wd.up(&self.encode(cx, elem, &vals[i])?),
                V::B(g) => {
                    let e = Self::under(cx, g, true, |cx| self.encode(cx, elem, &vals[i]))?;
                    Root::from(&g).select(Root::from(&wd.up(&e)), Root::from(&wd.zero()))
                }
                _ => unreachable!(),
            };
            if ew > 0 {
                parts.push(wd.shl(&e, lw + ew * (k as u32 - 1)));
            }
        }
        let len = Self::count_code(&select(dom, &held));
        parts.insert(0, wd.up(&Root::from(&len).cast(Int::U64)));
        Ok(Root::from(&wd.or_all(&parts)))
    }

    /// `[x \in S |-> e]` over a domain known only at run time: each key S may hold, in it when
    /// its membership test holds, with e evaluated under that test. A key whose e TLC could not
    /// evaluate is TLC's error when it is a member, and is left out
    pub(super) fn map_cons(
        &self,
        cx: &mut Cx,
        picked: Vec<(Value, V, Env<'a>)>,
        body: &'a Ast,
        repr: Repr,
    ) -> R<V> {
        let mut by_key: BTreeMap<Value, (V, V)> = BTreeMap::new();
        for (k, g, e2) in picked {
            if matches!(g, V::C(Value::Bool(false))) {
                continue;
            }
            if let Some(v) = self.member_ev(cx, &e2, &g, body)? {
                by_key.insert(k, (g, v));
            }
        }
        if by_key
            .values()
            .all(|(g, _)| matches!(g, V::C(Value::Bool(true))))
        {
            return self.fixed_function(
                cx,
                by_key.into_iter().map(|(k, (_, v))| (k, v)).collect(),
                repr,
            );
        }
        let keys = Rc::new(Univ::new(by_key.keys().cloned().collect()));
        let (bits, vals): (Vec<V>, Vec<V>) = by_key.into_values().unzip();
        let V::Set(_, dom) = self.bits_to_set(cx, keys.clone(), bits)? else {
            unreachable!()
        };
        Ok(V::Map {
            keys,
            dom,
            vals,
            repr,
        })
    }

    /// A map's membership in a listed set: per domain the listed functions have, the map's
    /// domain is that one and its values are one of theirs, each key tested on its own where
    /// those functions are every combination of their values. TLC compares the members in an
    /// order the generator does not follow and stops at the first equal one, so an error
    /// comparing one, such as with a member that is no function, is TLC's where no member
    /// equals the map, and stops the run where one does
    pub(super) fn map_in_listed(
        &self,
        cx: &mut Cx,
        keys: &Rc<Univ>,
        dom: &[(Root, u64)],
        vals: &[V],
        intv: &Intv,
        xs: Vec<Value>,
    ) -> R<V> {
        let mut groups: BTreeMap<Vec<Value>, Vec<Vec<Value>>> = BTreeMap::new();
        let mut err = V::C(Value::Bool(false));
        let mut has_rec = false;
        for x in xs {
            if matches!(&x, Value::Rec(fs, _) if !fs.is_empty()) {
                has_rec = true;
            }
            match x.stage_graph() {
                Some(g) => {
                    let (ks, vs): (Vec<Value>, Vec<Value>) = g.into_iter().unzip();
                    groups.entry(ks).or_default().push(vs);
                }
                None if stops(Top::Fcn, top_cv(&x)) => err = V::C(Value::Bool(true)),
                None => {}
            }
        }
        // a non-empty record in the set calls `map.toRcd()` before comparing sizes, stopping
        // whenever `map` is an interval-domain function (even empty) or holds a non-string key
        if has_rec {
            let non_str_ix: Vec<usize> = (0..keys.len())
                .filter(|&i| !matches!(keys.list[i], Value::Str(_)))
                .collect();
            let non_str = self.holds_any(cx, dom, &non_str_ix);
            let non_rec = match intv {
                Intv::Unknown => {
                    let empty = self.masks_eq(cx, dom, &const_words(keys, []))?;
                    if !matches!(empty, V::C(Value::Bool(false))) {
                        return Err(
                            unknown_form("when testing set membership against a record").into()
                        );
                    }
                    non_str
                }
                Intv::No => non_str,
                Intv::Yes => V::C(Value::Bool(true)),
                Intv::Cond(c) => self.or(cx, V::B(c.clone()), non_str)?,
            };
            err = self.or(cx, err, non_rec)?;
        }
        let mut acc = V::C(Value::Bool(false));
        // an error whose order with the others the run does not follow
        let mut unsure = V::C(Value::Bool(false));
        for (ks, rows) in groups {
            // a listed function on as many keys, which TLC cannot compare with the map's
            let (sure, maybe) = self.domain_clash(
                cx,
                keys,
                dom,
                &V::C(self.order.tracker.stage_set(ks.clone())),
            )?;
            err = self.or(cx, err, sure)?;
            unsure = self.or(cx, unsure, maybe)?;
            let Some(ix) = keys.codes_of(ks.iter())? else {
                continue;
            };
            let same = self.masks_eq(cx, dom, &const_words(keys, ix.iter().copied()))?;
            // the values compare only once the domains match
            if matches!(same, V::C(Value::Bool(false))) {
                continue;
            }
            let (ok, gerr) = self.errors_apart(cx, |cx| {
                self.test_reached(cx, &same, |cx| self.listed_values(cx, vals, &ix, &rows))
            })?;
            err = self.or(cx, err, gerr)?;
            let hit = self.and(cx, same, ok)?;
            acc = self.or(cx, acc, hit)?;
        }
        if !matches!(err, V::C(Value::Bool(false))) {
            let missed = self.not(cx, acc.clone())?;
            let raised = self.and(cx, err.clone(), missed)?;
            let raised = self.not(cx, raised)?;
            self.check(cx, bv(&raised)?, Kind::Error(crate::stage::Raise::Core));
            let unordered = self.and(cx, err, acc.clone())?;
            unsure = self.or(cx, unsure, unordered)?;
        }
        // where the map always both equals a member and stops on another, which TLC meets
        // first only the order the spec wrote the set in decides
        if matches!(unsure, V::C(Value::Bool(true))) {
            return Err(
                "a function \\in a set of functions and records: whether TLC meets a member equal to it before one it stops on depends on the order the spec wrote the set in, which the generator does not keep"
                    .into(),
            );
        }
        if !matches!(unsure, V::C(Value::Bool(false))) {
            let ok = self.not(cx, unsure)?;
            let k = self
                .round
                .sites
                .overflow(Why::EvalUncertain, "function", "its keys");
            self.check(cx, bv(&ok)?, k);
        }
        Ok(acc)
    }

    /// Whether a map's values at key indices `ix` are one of `rows`, the values listed
    /// functions on those keys hold
    fn listed_values(&self, cx: &mut Cx, vals: &[V], ix: &[usize], rows: &[Vec<Value>]) -> R<V> {
        /// The most value tests a domain whose functions are no product unrolls into
        const MAX_ROWS: usize = 1 << 14;
        let cols: Vec<Vec<Value>> = (0..ix.len())
            .map(|j| {
                let Value::Set(c) = self
                    .order
                    .tracker
                    .stage_set(rows.iter().map(|r| r[j].clone()).collect())
                else {
                    unreachable!()
                };
                c.to_vec()
            })
            .collect();
        let full = cols
            .iter()
            .try_fold(1usize, |a, c| a.checked_mul(c.len()))
            .is_some_and(|n| n == rows.len());
        // TLC compares the values in key order and stops at the first that differs; where
        // the rows are every combination of their columns, a value is compared with each of
        // its column's once every earlier one is in its own
        if full {
            let mut ok = V::C(Value::Bool(true));
            for (j, &i) in ix.iter().enumerate() {
                if matches!(ok, V::C(Value::Bool(false))) {
                    break;
                }
                let mut inside = V::C(Value::Bool(false));
                for c in &cols[j] {
                    let e = self.eq_reached(cx, &ok, &vals[i], &V::C(c.clone()))?;
                    inside = self.or(cx, inside, e)?;
                }
                ok = self.and(cx, ok, inside)?;
            }
            return Ok(ok);
        }
        if rows.len() * ix.len().max(1) > MAX_ROWS {
            return Err(format!(
                "membership of a function whose domain varies in a listed set of {} functions on one domain",
                rows.len()
            ).into());
        }
        let mut any = V::C(Value::Bool(false));
        for r in rows {
            let mut all = V::C(Value::Bool(true));
            for (j, &i) in ix.iter().enumerate() {
                if matches!(all, V::C(Value::Bool(false))) {
                    break;
                }
                let e = self.eq_reached(cx, &all, &vals[i], &V::C(r[j].clone()))?;
                all = self.and(cx, all, e)?;
            }
            any = self.or(cx, any, all)?;
        }
        Ok(any)
    }

    /// A map's membership in a function set whose domain is `d` and whose values lie in the
    /// set for each key `vals_in` gives
    fn map_in_fns(
        &self,
        cx: &mut Cx,
        keys: &Rc<Univ>,
        dom: &[(Root, u64)],
        vals: &[V],
        d: &V,
        vals_in: impl Fn(&Value) -> Option<V>,
    ) -> R<V> {
        // TLC compares the domains first, stopping on keys it cannot compare, which
        // `domain_clash` raises with `d` as the receiver, so the comparison itself is quiet
        let clash = self.domain_clash(cx, keys, dom, d)?;
        self.raise_sure(cx, clash)?;
        let same = self.same(cx, &map_dom(keys, dom), d)?;
        let mut acc = same;
        // TLC tests the values in its order of the keys once it normalizes the function
        let all: Vec<&Value> = keys.list.iter().collect();
        let order = match self.order.members(&all) {
            Some(order) => order,
            None if (0..keys.len()).filter(|&i| may(dom, i)).count() < 2 => {
                (0..keys.len()).collect()
            }
            None => {
                return Err(format!(
                    "a function on {all:?}, whose values TLC tests in an order not known here"
                )
                .into());
            }
        };
        for i in order {
            if matches!(acc, V::C(Value::Bool(false))) {
                break;
            }
            // a key outside the set's domain makes the domains differ, which `same` settles
            let (true, Some(s)) = (may(dom, i), vals_in(&keys.list[i])) else {
                continue;
            };
            let bit = self.dom_bit(cx, dom, i);
            let inside = self.mem_reached(cx, &acc, &bit, &vals[i], &s)?;
            let out = self.not(cx, bit)?;
            let ok = self.or(cx, out, inside)?;
            acc = self.and(cx, acc, ok)?;
        }
        Ok(acc)
    }

    /// `x \in s` where TLC tests it: once `acc`, every test before it, holds and `bit`, its
    /// key being in the domain, does too
    fn mem_reached(&self, cx: &mut Cx, acc: &V, bit: &V, x: &V, s: &V) -> R<V> {
        let reached = self.and(cx, acc.clone(), bit.clone())?;
        // TLC stops comparing x with the members of a set of numbers, or of a listed set of
        // one class of scalars, that it cannot compare it with
        let rep = match s {
            V::C(Value::Lazy(sym)) if matches!(**sym, Lazy::Nat | Lazy::Int) => Some(Value::Int(0)),
            V::C(Value::Set(xs)) => xs
                .first()
                .filter(|f| {
                    let c = top_cv(f);
                    matches!(c, Top::Bool | Top::Int | Top::Str | Top::Model(Some(_)))
                        && xs.iter().all(|y| top_cv(y) == c)
                })
                .cloned(),
            _ => None,
        };
        if let Some(rep) = rep {
            self.raise_clash(cx, &reached, x, &V::C(rep))?;
        }
        self.test_reached(cx, &reached, |cx| self.mem(cx, x, s))
    }

    /// TLC's error comparing a map's domain with the set `d`, as `keys_clash` decides it.
    /// `SetOfFcnsValue.member` asks `d` whether it equals the domain of a function it lists,
    /// so `d` is the receiver: `{[a |-> 1]}` stops on the domain `{<<1, 2>>}`, while
    /// `{<<1, 2>>}` is only unequal to `{[a |-> 1]}`. A function on an interval asks its
    /// interval instead, but its integer keys stop on the same members either way
    fn domain_clash(&self, cx: &mut Cx, keys: &Rc<Univ>, dom: &[(Root, u64)], d: &V) -> R<(V, V)> {
        match d {
            V::C(c) => {
                let ds = c.elems()?;
                let all = union(keys.list.clone(), ds.clone());
                let da = self.as_map_dom(keys, dom, &all)?;
                let ix = ds.iter().map(|x| all.code(x)).collect::<R<Vec<usize>>>()?;
                let db = const_words(&all, ix);
                self.keys_clash(cx, &all, &db, &da)
            }
            V::Set(u, ws) => {
                let all = union(keys.list.clone(), u.list.clone());
                let da = self.as_map_dom(keys, dom, &all)?;
                let db = self.as_map_dom(u, ws, &all)?;
                self.keys_clash(cx, &all, &db, &da)
            }
            // elements of one class no key clashes with. Two functions or two sets share a
            // class yet may still stop TLC, as a record asked about a tuple does, and which
            // ones meet is known only at run time
            _ if self.elem_class(d).is_some_and(|c| {
                key_classes(keys)
                    .keys()
                    .all(|&k| !stops(k, c) && !(k == c && matches!(c, Top::Fcn | Top::Set)))
            }) =>
            {
                Ok((V::C(Value::Bool(false)), V::C(Value::Bool(false))))
            }
            _ => Err(format!(
                "membership of a function whose domain varies in a function set whose domain {d:?} may hold keys of another kind"
            ).into()),
        }
    }

    /// The class every element of a set holds, when they share one and it is known
    fn elem_class(&self, s: &V) -> Option<Top> {
        let cs: Vec<Top> = match s {
            V::Elems(xs) => xs.iter().map(top).collect::<Option<_>>()?,
            _ => return None,
        };
        let first = *cs.first()?;
        cs.iter().all(|&c| c == first).then_some(first)
    }

    /// A bitset over `from` as a bitset over `to`, a universe holding every member of `from`
    fn as_map_dom(&self, from: &Univ, ws: &[(Root, u64)], to: &Univ) -> R<Vec<(Root, u64)>> {
        if from == to {
            return Ok(ws.to_vec());
        }
        let mut parts: Vec<Vec<Root>> = vec![Vec::new(); to.words()];
        let mut masks = vec![0u64; to.words()];
        for (i, x) in from.list.iter().enumerate() {
            let (p, m) = &ws[i / 64];
            if m >> (i % 64) & 1 == 0 {
                continue;
            }
            let j = to.code(x)?;
            masks[j / 64] |= 1 << (j % 64);
            parts[j / 64].push(
                Root::from(&p)
                    .binary(BinOp::Shr, Root::from(&i % 64))
                    .binary(BinOp::BitAnd, Root::from(1))
                    .binary(BinOp::Shl, Root::from(&j % 64)),
            );
        }
        Ok(parts
            .into_iter()
            .zip(masks)
            .map(|(ps, m)| {
                if ps.is_empty() {
                    (Root::u64(0), 0)
                } else {
                    (Root::combine(&ps, BinOp::BitOr), m)
                }
            })
            .collect())
    }

    /// A map's membership in a described constant set: `[D -> C]`, `S1 \X ... \X Sn`,
    /// `[f1 : S1, ...]` and `Seq(S)` test its domain and values; it is in no other
    pub(super) fn map_in_sym(&self, cx: &mut Cx, x: &V, sym: &Lazy) -> R<V> {
        let V::Map {
            keys,
            dom,
            vals,
            repr,
        } = x
        else {
            unreachable!()
        };
        let intv = &repr.interval();
        let set = |c: &Value| V::C(c.clone());
        Ok(match sym {
            warpspec_tlc_value::Lazy::Cap(..)
            | warpspec_tlc_value::Lazy::Filter(_)
            | warpspec_tlc_value::Lazy::FailedFilter(..)
            | warpspec_tlc_value::Lazy::Unreduced(..) => {
                unreachable!("not constructed during staging")
            }
            Lazy::FunSet(d, c) => self.demote_module(cx, |cx| {
                let d = self.materialize_small_interval(d.clone());
                self.map_in_fns(cx, keys, dom, vals, &V::C(d), |_| Some(set(c)))
            })?,
            Lazy::Product(ss) => self.demote_module(cx, |cx| {
                let parts: Vec<V> = ss.iter().map(set).collect();
                self.map_in_product(cx, keys, dom, vals, &parts)
            })?,
            Lazy::RecSet(fs) => self.demote_module(cx, |cx| {
                let fs: Vec<(String, V)> =
                    fs.iter().map(|(n, c)| (n.to_string(), set(c))).collect();
                self.map_in_rec(cx, keys, dom, vals, intv, &fs)
            })?,
            Lazy::Seq(e) => {
                // a sequence's domain is 1..n for some n: one of the prefixes of the keys
                // 1, 2, ... the universe holds
                let mut prefix = Vec::new();
                let mut any = self.masks_eq(cx, dom, &const_words(keys, []))?;
                while let Some(i) = keys.int_code(prefix.len() as i64 + 1) {
                    prefix.push(i);
                    let hit = self.masks_eq(cx, dom, &const_words(keys, prefix.iter().copied()))?;
                    any = self.or(cx, any, hit)?;
                }
                // TLC stops on a function that is no sequence rather than finding it outside,
                // Sequences' membership test raising it as the module's error
                if !matches!(any, V::C(Value::Bool(true))) {
                    self.check(cx, bv(&any)?, Kind::Error(crate::stage::Raise::Module));
                }
                let mut acc = any;
                for &i in &prefix {
                    if matches!(acc, V::C(Value::Bool(false))) {
                        break;
                    }
                    let bit = self.dom_bit(cx, dom, i);
                    let inside = self.mem_reached(cx, &acc, &bit, &vals[i], &set(e))?;
                    let out = self.not(cx, bit)?;
                    let ok = self.or(cx, out, inside)?;
                    acc = self.and(cx, acc, ok)?;
                }
                acc
            }
            // TLC tests the parts in order up to the first that holds the map
            union @ (Lazy::Cup(..) | Lazy::Union(_)) => self.demote_module(cx, |cx| {
                let ss = crate::univ::union_parts(union);
                let mut acc = V::C(Value::Bool(false));
                for s in ss {
                    let reached = self.not(cx, acc.clone())?;
                    let inside =
                        self.test_reached(cx, &reached, |cx| self.mem(cx, x, &V::C(s.clone())))?;
                    acc = self.or(cx, acc, inside)?;
                }
                Ok(acc)
            })?,
            // and tests `b` only where `a` holds it
            Lazy::Diff(a, b) => self.demote_module(cx, |cx| {
                let inside = self.mem(cx, x, &V::C(a.clone()))?;
                let t = V::C(Value::Bool(true));
                let out = self.mem_reached(cx, &inside, &t, x, &V::C(b.clone()))?;
                let out = self.not(cx, out)?;
                self.and(cx, inside, out)
            })?,
            // as for any runtime value, which the generator cannot test against bijections
            // it does not list
            Lazy::Perms(_) => {
                return Err(format!(
                    "membership of a runtime value in {}, which is too large to list",
                    self.order.tracker.describe(sym.clone())
                )
                .into());
            }
            Lazy::Any => V::C(Value::Bool(true)),
            // a lazy set TLC tests membership in without listing it, which its members decide
            Lazy::Held(_, inner) => self.mem(cx, x, &V::C(inner.clone()))?,
            // TLC stops on a function tested against a set of numbers, strings or sets
            Lazy::Nat | Lazy::Int | Lazy::Strings => {
                self.shapeless_raising(cx, x, crate::stage::Raise::Module)
            }
            Lazy::Interval(..) => self.shapeless(cx, x),
            Lazy::Subset(_) => self.non_set(cx),
        })
    }

    /// A map's membership in a described runtime set
    pub(super) fn map_in_x(&self, cx: &mut Cx, x: &V, sx: &super::SetX) -> R<V> {
        use super::SetX;
        let V::Map {
            keys,
            dom,
            vals,
            repr,
        } = x
        else {
            unreachable!()
        };
        let intv = &repr.interval();
        Ok(match sx {
            SetX::FuncSet(d, c, _) => {
                self.map_in_fns(cx, keys, dom, vals, d, |_| Some(c.clone()))?
            }
            SetX::Product(ss) => self.map_in_product(cx, keys, dom, vals, ss)?,
            SetX::RecSet(fs) => self.map_in_rec(cx, keys, dom, vals, intv, fs)?,
            SetX::Subset(_) => self.non_set(cx),
            SetX::Guarded(_) => return self.mem_guarded(cx, x, sx),
            SetX::Cap(..) | SetX::Diff(..) | SetX::Cup(..) | SetX::Union(_) => {
                unreachable!("handled in mem_x before map_in_x")
            }
            SetX::Filter(base, filtered) => {
                let in_base = self.mem(cx, x, base)?;
                let in_filt = self.test_reached(cx, &in_base, |cx| self.holds(cx, x, filtered))?;
                self.and(cx, in_base, in_filt)?
            }
            SetX::Tagged { set, rep } => self.mem_tagged(cx, x, set, *rep)?,
        })
    }

    /// A map's membership in the product `S1 \X ... \X Sn`, as TLC tests it: a function
    /// that is no tuple is outside it, and stops TLC where its domain holds a key that is no
    /// integer; a tuple of n elements is tested element by element, up to the first outside
    /// its set
    fn map_in_product(
        &self,
        cx: &mut Cx,
        keys: &Univ,
        dom: &[(Root, u64)],
        vals: &[V],
        parts: &[V],
    ) -> R<V> {
        let odd: Vec<usize> = (0..keys.len())
            .filter(|&i| !matches!(keys.list[i], Value::Int(_)))
            .collect();
        let bad = self.holds_any(cx, dom, &odd);
        if !matches!(bad, V::C(Value::Bool(false))) {
            let ok = self.not(cx, bad)?;
            self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
        }
        let Some(ix) = (1..=parts.len() as i64)
            .map(|k| keys.int_code(k))
            .collect::<Option<Vec<usize>>>()
        else {
            return Ok(V::C(Value::Bool(false)));
        };
        let mut acc = self.masks_eq(cx, dom, &const_words(keys, ix.iter().copied()))?;
        let t = V::C(Value::Bool(true));
        for (&i, s) in ix.iter().zip(parts) {
            if matches!(acc, V::C(Value::Bool(false))) {
                break;
            }
            let inside = self.mem_reached(cx, &acc, &t, &vals[i], s)?;
            acc = self.and(cx, acc, inside)?;
        }
        Ok(acc)
    }

    /// A map's membership in the record set `[f1 : S1, ...]`. TLC compares the numbers of
    /// fields, then tests the set's fields in the order the spec writes them, each one the map
    /// lacks or whose value is outside its set deciding it. The generator keeps them sorted,
    /// so an error testing a value is TLC's only where no other field decides it
    fn map_in_rec(
        &self,
        cx: &mut Cx,
        keys: &Univ,
        dom: &[(Root, u64)],
        vals: &[V],
        intv: &Intv,
        fs: &[(String, V)],
    ) -> R<V> {
        self.record_check(cx, keys, dom, intv)?;
        let size = V::B(self.t(
            cx,
            BindTy::Bool,
            Root::from(&Self::count_code(dom)).binary(BinOp::Eq, Root::from(&fs.len())),
        ));
        let items: Vec<((Option<usize>, V), V)> = fs
            .iter()
            .map(|(n, s)| {
                let at = keys.code_of(&self.order.string(n.clone()))?;
                Ok(((at, s.clone()), V::C(Value::Bool(true))))
            })
            .collect::<R<_>>()?;
        let all = self.test_reached(cx, &size.clone(), |cx| {
            self.search_unordered(cx, true, items, |cx, (at, s), _| {
                let Some(i) = at.filter(|&i| may(dom, i)) else {
                    return Ok(V::C(Value::Bool(false)));
                };
                let bit = self.dom_bit(cx, dom, i);
                let t = V::C(Value::Bool(true));
                let inside = self.mem_reached(cx, &bit, &t, &vals[i], s)?;
                self.and(cx, bit, inside)
            })
        })?;
        self.and(cx, size, all)
    }

    /// TLC's error testing a function that is no record against a record set: one whose
    /// `toRcd()` returns null, i.e., an interval-domain `FcnRcdValue` (even when empty) or
    /// one whose domain holds a key that is no string
    pub(super) fn record_check(
        &self,
        cx: &mut Cx,
        keys: &Univ,
        dom: &[(Root, u64)],
        intv: &Intv,
    ) -> R<()> {
        let mut ok = match intv {
            Intv::Unknown => {
                let empty = self.masks_eq(cx, dom, &const_words(keys, []))?;
                if !matches!(empty, V::C(Value::Bool(false))) {
                    return Err(unknown_form("when testing membership in a record set").into());
                }
                V::C(Value::Bool(true))
            }
            Intv::No => V::C(Value::Bool(true)),
            Intv::Yes => V::C(Value::Bool(false)),
            Intv::Cond(c) => self.not(cx, V::B(c.clone()))?,
        };
        for (i, k) in keys.list.iter().enumerate() {
            if matches!(k, Value::Str(_)) || !may(dom, i) {
                continue;
            }
            let bit = self.dom_bit(cx, dom, i);
            let out = self.not(cx, bit)?;
            ok = self.and(cx, ok, out)?;
        }
        if !matches!(ok, V::C(Value::Bool(true))) {
            self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
        }
        Ok(())
    }

    // ---- packing --------------------------------------------------------------------

    /// A map packed in one word: the domain's bits, then each key's value
    pub(super) fn decode_map(&self, cx: &mut Cx, keys: &Rc<Univ>, val: &Ty, raw: &Root) -> R<V> {
        let n = keys.len() as u32;
        let vw = val.width()?;
        let dom = vec![(
            self.t(
                cx,
                BindTy::U64,
                Root::from(&raw).binary(BinOp::BitAnd, Root::from(&mask(n))),
            ),
            mask(n),
        )];
        let mut vals = Vec::new();
        for i in 0..n {
            let sub = if vw == 0 {
                Root::u64(0)
            } else {
                self.t(
                    cx,
                    BindTy::U64,
                    Root::from(&raw)
                        .binary(BinOp::Shr, Root::from(n + vw * i))
                        .binary(BinOp::BitAnd, Root::from(&mask(vw))),
                )
            };
            vals.push(self.decode(cx, val, &sub)?);
        }
        Ok(V::Map {
            keys: keys.clone(),
            dom,
            vals,
            repr: self.untracked_repr(),
        })
    }

    /// Raises TLC's error storing a map whose domain, bitset `ws` over `keys`, holds keys TLC
    /// cannot sort, as it sorts a function's domain before the state holding it is kept: keys
    /// of two classes it cannot compare, two of which any sort compares, are its error, while
    /// two functions or sets TLC may not order (`order_stops`), such as a record and a tuple,
    /// stop the run, as a sort need not compare that pair, nor in a known direction
    pub(super) fn check_sortable(&self, cx: &mut Cx, keys: &Univ, ws: &[(Root, u64)]) -> R<()> {
        let (sure, unsure) = self.unsortable(cx, keys, ws)?;
        self.raise_sure(cx, (sure, unsure))
    }

    /// Where TLC's sort stops on the members bitset `ws` over `u` holds (`check_sortable`):
    /// where it surely stops, then where it may
    pub(super) fn unsortable(&self, cx: &mut Cx, keys: &Univ, ws: &[(Root, u64)]) -> R<(V, V)> {
        let by = key_classes(keys);
        let mut sure = V::C(Value::Bool(false));
        let mut unsure = V::C(Value::Bool(false));
        for (x, xi) in &by {
            for (y, yi) in &by {
                if x < y && stops(*x, *y) {
                    let a = self.holds_any(cx, ws, xi);
                    let b = self.holds_any(cx, ws, yi);
                    let both = self.and(cx, a, b)?;
                    sure = self.or(cx, sure, both)?;
                }
            }
            if matches!(x, Top::Fcn | Top::Set) {
                let held: Vec<usize> = xi.iter().copied().filter(|&i| may(ws, i)).collect();
                for (i, js) in clash_pairs(keys, &held, &held, Cmp::Order, &self.order)? {
                    let a = self.dom_bit(cx, ws, i);
                    let b = self.holds_any(cx, ws, &js);
                    let both = self.and(cx, a, b)?;
                    unsure = self.or(cx, unsure, both)?;
                }
            }
        }
        Ok((sure, unsure))
    }

    /// The bits of a map value in a map type's universe: its domain, and each value present,
    /// zero where it is absent
    fn map_codes(
        &self,
        cx: &mut Cx,
        keys: &Rc<Univ>,
        val: &Ty,
        v: &V,
    ) -> R<(DomWords, Vec<Option<Root>>)> {
        let Some((dom, vals)) = self.as_map(cx, v, keys)? else {
            return Err(format!("expected a function, got {v:?}").into());
        };
        self.check_sortable(cx, keys, &dom)?;
        let mut codes = Vec::new();
        for (i, x) in vals.iter().enumerate() {
            codes.push(match self.dom_bit(cx, &dom, i) {
                V::C(Value::Bool(false)) => None,
                V::C(Value::Bool(true)) => Some(self.encode(cx, val, x)?),
                b => {
                    let cs = bv(&b)?;
                    let e = Self::under(cx, &cs, true, |cx| self.encode(cx, val, x))?;
                    Some(Root::from(&cs).select(Root::from(&e), Root::u64(0)))
                }
            });
        }
        Ok((dom, codes))
    }

    pub(super) fn encode_map(&self, cx: &mut Cx, keys: &Rc<Univ>, val: &Ty, v: &V) -> R<Root> {
        let n = keys.len() as u32;
        let vw = val.width()?;
        let (dom, codes) = self.map_codes(cx, keys, val, v)?;
        let mut parts = vec![dom[0].0.clone()];
        for (i, c) in codes.into_iter().enumerate() {
            if let Some(c) = c
                && vw > 0
            {
                parts.push(Root::from(&c).binary(BinOp::Shl, Root::from(n + vw * i as u32)));
            }
        }
        Ok(Root::combine(&parts, BinOp::BitOr))
    }

    pub(super) fn encode_map_const(&self, keys: &Univ, val: &Ty, v: &Value) -> R<u128> {
        let n = keys.len() as u32;
        let vw = val.width()?;
        // a map inside another value packs whole, so it must fit the widest packed value
        if n + vw * n > 128 {
            return Err(format!(
                "a function on {n} keys of {vw}-bit values packed inside another value takes over 128 bits"
            ).into());
        }
        let g = v
            .stage_graph()
            .ok_or_else(|| format!("initial value {v} is no function"))?;
        let mut m = 0u128;
        for (k, x) in g {
            let i = keys
                .code_of(&k)?
                .ok_or_else(|| format!("initial value {v} has {k} outside its keys"))?;
            m |= 1 << i;
            // a zero-bit value still has to be the one value its type holds, and may sit at
            // bit 128, past where a shift is defined
            let bits = self.encode_const(val, &x)?;
            if vw > 0 {
                m |= bits << (n + vw * i as u32);
            }
        }
        Ok(m)
    }

    pub(super) fn pack_map_const(&self, lay: &Lay, v: &Value, words: &mut [u64]) -> R<()> {
        let Lay::Map {
            keys,
            dom,
            vals,
            val,
        } = lay
        else {
            unreachable!()
        };
        let g = v
            .stage_graph()
            .ok_or_else(|| format!("initial value {v} is no function"))?;
        for (k, x) in g {
            let i = keys
                .code_of(&k)?
                .ok_or_else(|| format!("initial value {v} has {k} outside its keys"))?;
            let p = dom[i / 64];
            words[p.w] |= 1 << (p.off + (i % 64) as u32);
            // a zero-bit value still has to be the one value its type holds
            let bits = self.encode_const(val, &x)?;
            let p = vals[i];
            if p.width > 0 {
                // each value is one leaf, so it fits a word
                let bits = u64::try_from(bits)
                    .map_err(|_| format!("initial value {x} is wider than a word"))?;
                words[p.w] |= bits << p.off;
            }
        }
        Ok(())
    }

    pub(super) fn read_map(&self, cx: &mut Cx, src: super::ReadSource, lay: &Lay) -> R<V> {
        let Lay::Map {
            keys,
            dom,
            vals,
            val,
        } = lay
        else {
            unreachable!()
        };
        let mut ws = Vec::new();
        for p in dom {
            let c = self.read_leaf(cx, src, p);
            self.reads.borrow_mut().insert(c.clone(), (src, p.id));
            ws.push((c, mask(p.width)));
        }
        let mut vs = Vec::new();
        for p in vals {
            if p.width == 0 {
                vs.push(self.decode(cx, val, &Root::u64(0))?);
                continue;
            }
            let raw = self.read_leaf(cx, src, p);
            let v = self.decode(cx, val, &raw)?;
            if let V::I(c) | V::B(c) | V::E(_, c) | V::Seq(_, c, _) = &v {
                self.reads.borrow_mut().insert(c.clone(), (src, p.id));
            }
            vs.push(v);
        }
        Ok(V::Map {
            keys: keys.clone(),
            dom: ws,
            vals: vs,
            repr: self.untracked_repr(),
        })
    }

    pub(super) fn write_map(
        &self,
        cx: &mut Cx,
        lay: &Lay,
        v: &V,
        out: &mut Vec<(usize, u32, u32, Root)>,
    ) -> R<()> {
        let Lay::Map {
            keys,
            dom,
            vals,
            val,
        } = lay
        else {
            unreachable!()
        };
        // a value that is no function, such as `NULL`, makes a map inferred from Init an
        // enum of every value
        if let Some(path) = super::map_path(keys) {
            self.round.feedback.widen_leaf(path, v);
        }
        let Some((ws, vs)) = self.as_map(cx, v, keys)? else {
            return Err(format!("expected a function, got {v:?}").into());
        };
        self.check_sortable(cx, keys, &ws)?;
        let mut dom_same = true;
        for ((code, _), p) in ws.iter().zip(dom) {
            if !self.is_read(code, p.id) {
                dom_same = false;
                out.push((p.w, p.off, p.width, code.clone()));
            }
        }
        for (i, (x, p)) in vs.iter().zip(vals).enumerate() {
            // a value read from this leaf under an unchanged domain is still in place
            if dom_same
                && let V::I(c) | V::B(c) | V::E(_, c) | V::Seq(_, c, _) = x
                && self.is_read(c, p.id)
            {
                continue;
            }
            let code = match self.dom_bit(cx, &ws, i) {
                V::C(Value::Bool(false)) => Root::u64(0),
                V::C(Value::Bool(true)) => self.encode(cx, val, x)?,
                b => {
                    let cs = bv(&b)?;
                    let e = Self::under(cx, &cs, true, |cx| self.encode(cx, val, x))?;
                    Root::from(&cs).select(Root::from(&e), Root::u64(0))
                }
            };
            // a zero-bit value is encoded only for the checks that it is the one value
            // its type holds
            if p.width > 0 {
                out.push((p.w, p.off, p.width, code));
            }
        }
        Ok(())
    }

    // ---- sets of runtime values -------------------------------------------------------

    /// x \in a set of guarded runtime members: some present member equals x. TLC compares
    /// x with them in an order the generator does not follow and stops at an equal one, so
    /// an error comparing with one is TLC's only where none equals x
    pub(super) fn mem_guarded(&self, cx: &mut Cx, x: &V, sx: &super::SetX) -> R<V> {
        let super::SetX::Guarded(ms) = sx else {
            unreachable!()
        };
        // TLC may sort the set first, which the run cannot follow when that may stop it
        self.guarded_norm(cx, ms, false)?;
        self.search_unordered(cx, false, ms.clone(), |cx, m, g| {
            self.test_reached(cx, g, |cx| self.tlc_eq(cx, x, m))
        })
    }

    /// TLC's errors sorting a set of guarded runtime members, which compares pairs of them:
    /// two present members of classes it cannot compare are its error wherever `sorted`, the
    /// set being sorted, is certain, and comparing two functions, which may stop it on keys
    /// or values it cannot compare, depends on which pairs the sort compares, so it stops the
    /// run unless the sort has the one pair of two members to compare
    pub(super) fn guarded_norm(&self, cx: &mut Cx, ms: &[(V, V)], sorted: bool) -> R<()> {
        /// The most members whose pairs the generator compares
        const MAX_PAIRS: usize = 64;
        let ms: Vec<&(V, V)> = ms
            .iter()
            .filter(|(_, g)| !matches!(g, V::C(Value::Bool(false))))
            .collect();
        if ms.len() < 2 {
            return Ok(());
        }
        // members of one shape compare without error, whichever pairs the sort compares
        let first = shape(&ms[0].0);
        if first.is_some() && ms.iter().all(|(m, _)| shape(m) == first) {
            return Ok(());
        }
        if ms.len() > MAX_PAIRS {
            return Err(format!(
                "a set of {} runtime members, such as functions whose domain varies, over the {MAX_PAIRS} whose order the generator checks",
                ms.len()
            ).into());
        }
        for (i, (a, ga)) in ms.iter().enumerate() {
            for (b, gb) in &ms[i + 1..] {
                let both = self.and(cx, ga.clone(), gb.clone())?;
                // a variant record, which may be a model value instead, is compared with
                // another function by value, which finds where TLC stops
                let fcn = |v: &V| top(v) == Some(Top::Fcn) || matches!(v, V::Var(..));
                match (top(a), top(b)) {
                    (Some(x), Some(y)) if stops(x, y) => {
                        let ok = self.not(cx, both)?;
                        let kind = if sorted {
                            Kind::Error(crate::stage::Raise::Core)
                        } else {
                            self.round
                                .sites
                                .overflow(Why::Form, "comparison", "values it orders")
                        };
                        self.check(cx, bv(&ok)?, kind);
                    }
                    (Some(Top::Set), Some(Top::Set)) => {
                        // comparing even unequal sizes normalizes both sets. A lone
                        // member, or a member of the other arm, is never compared
                        let (stop, inner) = self.errors_apart(cx, |cx| {
                            self.test_reached(cx, &both, |cx| {
                                self.check_set_sort(cx, a)?;
                                self.check_set_sort(cx, b)?;
                                self.sort_stop(cx, &V::Elems(vec![a.clone(), b.clone()]))
                            })
                        })?;
                        // membership can stop before reaching the bad inner set
                        let compared = self.and(cx, both, stop)?;
                        let fails = self.or(cx, inner, compared)?;
                        let ok = self.not(cx, fails)?;
                        let kind = if sorted {
                            Kind::Error(crate::stage::Raise::Core)
                        } else {
                            self.round
                                .sites
                                .overflow(Why::Form, "comparison", "values it orders")
                        };
                        self.check(cx, bv(&ok)?, kind);
                    }
                    _ if fcn(a) && fcn(b) => {
                        let (_, err) = self.errors_apart(cx, |cx| {
                            self.test_reached(cx, &both, |cx| self.eq(cx, a, b))
                        })?;
                        if !matches!(err, V::C(Value::Bool(false))) {
                            // sorting two members compares that pair alone
                            let kind = if sorted && ms.len() == 2 {
                                Kind::Error(crate::stage::Raise::Core)
                            } else {
                                self.round.sites.overflow(
                                    Why::Form,
                                    "comparison",
                                    "values it orders",
                                )
                            };
                            let ok = self.not(cx, err)?;
                            self.check(cx, bv(&ok)?, kind);
                        }
                    }
                    (Some(_), Some(_)) => {}
                    _ => {
                        return Err(format!(
                            "a set of runtime members whose kinds are not known, such as {a:?}, compared as TLC sorts it"
                        ).into());
                    }
                }
            }
        }
        Ok(())
    }

    /// TLC's error sorting the set literal `xs` of runtime members, as it does before it
    /// ranges over the set: two members of classes TLC cannot compare, such as an integer
    /// and a string, stop it wherever they are both members. A member whose class the run
    /// decides, a universe index of mixed classes, is tested against each class it may take
    pub(super) fn elems_norm(&self, cx: &mut Cx, xs: &[V]) -> R<()> {
        if xs.len() < 2 {
            return Ok(());
        }
        let mut classes = Vec::with_capacity(xs.len());
        for x in xs {
            classes.push(self.class_conds(cx, x)?);
        }
        let mut clash = Vec::new();
        for (i, a) in classes.iter().enumerate() {
            for b in &classes[i + 1..] {
                for (ca, ga) in a {
                    for (cb, gb) in b {
                        if super::stops(*ca, *cb) {
                            clash.push(self.and(cx, ga.clone(), gb.clone())?);
                        }
                    }
                }
            }
        }
        let clash = self.any(cx, clash)?;
        if !matches!(clash, V::C(Value::Bool(false))) {
            let ok = self.not(cx, clash)?;
            self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
        }
        Ok(())
    }

    /// Each kind a value `v` may hold, with the condition that it holds one of that kind;
    /// none for a value whose kind is known only to the arena (`V::H`), which sorts it itself
    fn class_conds(&self, cx: &mut Cx, v: &V) -> R<Vec<(Top, V)>> {
        if let Some(c) = super::top(v) {
            return Ok(vec![(c, V::C(Value::Bool(true)))]);
        }
        let V::E(u, _) = v else {
            return Ok(vec![]);
        };
        let mut by: Vec<(Top, Vec<V>)> = Vec::new();
        for m in &u.list {
            let hit = self.eq(cx, v, &V::C(m.clone()))?;
            let c = super::top_cv(m);
            match by.iter_mut().find(|(k, _)| *k == c) {
                Some((_, hits)) => hits.push(hit),
                None => by.push((c, vec![hit])),
            }
        }
        let mut out = Vec::with_capacity(by.len());
        for (c, hits) in by {
            out.push((c, self.any(cx, hits)?));
        }
        Ok(out)
    }

    /// Binds `name` to each member of a set of guarded runtime members, with its guard
    pub(super) fn guarded_bindings(
        &self,
        env: &Env<'a>,
        name: &str,
        ms: super::Carried<&[(V, V)]>,
    ) -> Vec<(Env<'a>, V)> {
        ms.value()
            .iter()
            .map(|(m, g)| {
                (
                    self.round
                        .frames
                        .bind_member(env, name, ms.as_ref().map(|_| m.clone())),
                    g.clone(),
                )
            })
            .collect()
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// A map as a record (`rec`) or function on the fixed domain `ks`, for storing where the
    /// type fixes the domain; a map whose domain is another one cannot be encoded there, which
    /// is checked. None when its domain is never `ks`
    pub(super) fn map_fixed(&self, cx: &mut Cx, ks: &[Value], rec: bool, v: &V) -> R<Option<V>> {
        let V::Map {
            keys, dom, vals, ..
        } = v
        else {
            unreachable!()
        };
        let same = match keys.codes_of(ks.iter())? {
            Some(ix) => (
                self.masks_eq(cx, dom, &const_words(keys, ix.iter().copied()))?,
                ix,
            ),
            None => (V::C(Value::Bool(false)), vec![]),
        };
        let ix = match same {
            (V::C(Value::Bool(true)), ix) => ix,
            (V::C(Value::Bool(false)), _) => {
                let k = self
                    .round
                    .sites
                    .overflow(Why::EncodingLimit, "function", "its keys");
                self.check(cx, false.into(), k);
                return Ok(None);
            }
            (b, ix) => {
                let k = self
                    .round
                    .sites
                    .overflow(Why::EncodingLimit, "function", "its keys");
                self.check(cx, bv(&b)?, k);
                ix
            }
        };
        let kv = ks.iter().cloned().zip(ix.iter().map(|&i| vals[i].clone()));
        Ok(Some(if rec {
            V::Rec(
                kv.map(|(k, x)| match k {
                    Value::Str(n) => (n.to_string(), x),
                    _ => unreachable!(),
                })
                .collect(),
            )
        } else {
            V::fun(kv.collect())
        }))
    }
}

/// Whether a value is a map or an aggregate holding one
pub(super) fn holds_map(v: &V) -> bool {
    match v {
        V::Map { .. } => true,
        V::Rec(fs) => fs.iter().any(|(_, x)| holds_map(x)),
        V::Fun(kv) => kv.iter().any(|(_, x)| holds_map(x)),
        V::Tup(xs) => xs.iter().any(holds_map),
        _ => false,
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// The key a function constructor's bounds name in `env`: the bound value, or the tuple of
    /// them for several names
    pub(super) fn bound_key(
        &self,
        env: &Env<'a>,
        bounds: &[warpspec_syntax::lower::Bound],
    ) -> Value {
        let val = |n: &String| match super::lookup(env, n) {
            Some(Bind::Val(V::C(x))) => x.clone(),
            _ => unreachable!(),
        };
        // a tuple bound `<<x, y>> \in S` names one component, the tuple it binds
        let mut key = Vec::new();
        for b in bounds {
            if b.tuple {
                key.push(Value::tuple_entries(b.names.iter().map(val).collect()));
            } else {
                key.extend(b.names.iter().map(val));
            }
        }
        if key.len() == 1 {
            key.pop().unwrap()
        } else {
            Value::tuple_entries(key)
        }
    }
}
