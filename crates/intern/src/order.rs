//! TLC's equality and total order on values
//!
//! As TLC's `compareTo`: Booleans FALSE before TRUE, integers by value, strings and model
//! values by the arena's `NameOrder`, sets by size then member by member, and sequences,
//! records and functions against one another as functions, by domain size, then the domains key by
//! key, then the values. An untyped model value comes before any other value; a typed one
//! (a name like `a_1`, typed by its first letter) compares only with model values of its
//! type or untyped ones. Any other pair of kinds, such as an integer and a string, is an
//! error, as in TLC. Equality follows TLC's `equals`: values of one kind are compared part
//! by part, so `{1} = {"a"}` is an error while `{1} = {"a", "b"}` is FALSE by size
//!
//! TLC orders strings and model values by when it first interned each name. An arena
//! follows the order a generated model gives it (`NameOrder`), and ranks names it was not
//! given after those, by when it first interns each

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::HashSet;

use crate::arena::InternArena;
use crate::error::{Rt, RtError};
use crate::value::{ArenaVal, Handle, ModelId, StrId};

/// A function's graph viewed without building it: a sequence keys `1..n`, a record its
/// field names
#[derive(Clone, Copy, Debug)]
pub(crate) enum Fcn<'a> {
    Seq(&'a [Handle]),
    Rec(&'a [(StrId, Handle)]),
    Func(&'a [(Handle, Handle)]),
}

/// A key of a function's graph
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum KeyV {
    Int(i32),
    Str(StrId),
    H(Handle),
}

impl<'a> Fcn<'a> {
    pub(crate) fn of(v: &'a ArenaVal) -> Option<Self> {
        match v {
            ArenaVal::Seq(xs) => Some(Fcn::Seq(xs)),
            ArenaVal::Record(fs) => Some(Fcn::Rec(fs)),
            ArenaVal::Func(kv) => Some(Fcn::Func(kv)),
            _ => None,
        }
    }

    pub(crate) fn len(self) -> usize {
        match self {
            Fcn::Seq(xs) => xs.len(),
            Fcn::Rec(fs) => fs.len(),
            Fcn::Func(kv) => kv.len(),
        }
    }

    pub(crate) fn key(self, i: usize) -> KeyV {
        match self {
            Fcn::Seq(_) => KeyV::Int(i as i32 + 1),
            Fcn::Rec(fs) => KeyV::Str(fs[i].0),
            Fcn::Func(kv) => KeyV::H(kv[i].0),
        }
    }

    pub(crate) fn val(self, i: usize) -> Handle {
        match self {
            Fcn::Seq(xs) => xs[i],
            Fcn::Rec(fs) => fs[i].1,
            Fcn::Func(kv) => kv[i].1,
        }
    }
}

/// Runs a fallible comparison sort: stable, and stopping at the first comparison that
/// fails. A run already in order costs one comparison per neighbour pair
pub(crate) fn try_sort<T: Copy>(
    v: &mut [T],
    cmp: &mut impl FnMut(&T, &T) -> Rt<Ordering>,
) -> Rt<()> {
    let mut sorted = true;
    for w in v.windows(2) {
        if cmp(&w[0], &w[1])? == Ordering::Greater {
            sorted = false;
            break;
        }
    }
    if sorted {
        return Ok(());
    }
    let mut buf = v.to_vec();
    merge_sort(v, &mut buf, cmp)
}

fn merge_sort<T: Copy>(
    v: &mut [T],
    buf: &mut [T],
    cmp: &mut impl FnMut(&T, &T) -> Rt<Ordering>,
) -> Rt<()> {
    let n = v.len();
    if n <= 12 {
        for i in 1..n {
            let mut j = i;
            while j > 0 && cmp(&v[j - 1], &v[j])? == Ordering::Greater {
                v.swap(j - 1, j);
                j -= 1;
            }
        }
        return Ok(());
    }
    let mid = n / 2;
    merge_sort(&mut v[..mid], &mut buf[..mid], cmp)?;
    merge_sort(&mut v[mid..], &mut buf[mid..], cmp)?;
    if cmp(&v[mid - 1], &v[mid])? != Ordering::Greater {
        return Ok(());
    }
    buf[..n].copy_from_slice(v);
    let (mut i, mut j) = (0, mid);
    for slot in v.iter_mut() {
        let take_left = j == n || (i < mid && cmp(&buf[i], &buf[j])? != Ordering::Greater);
        if take_left {
            *slot = buf[i];
            i += 1;
        } else {
            *slot = buf[j];
            j += 1;
        }
    }
    Ok(())
}

impl InternArena {
    /// The type of a typed model value: TLC types a name longer than two characters with
    /// `_` second, such as `a_1`, by its first character
    pub fn model_type(&self, m: ModelId) -> Option<char> {
        let mut cs = self.model_name(m).chars();
        match (cs.next(), cs.next(), cs.next()) {
            (Some(c), Some('_'), Some(_)) => Some(c),
            _ => None,
        }
    }

    fn incomparable(&self, op: &'static str, a: &ArenaVal, b: &ArenaVal) -> RtError {
        RtError::Incomparable {
            op,
            a: self.fmt_val_string(a),
            b: self.fmt_val_string(b),
        }
    }

    /// Orders two strings as TLC does, by the arena's `NameOrder`
    pub(crate) fn str_cmp(&self, a: StrId, b: StrId) -> Ordering {
        if a == b {
            Ordering::Equal
        } else {
            self.str_rank(a).cmp(&self.str_rank(b))
        }
    }

    /// TLC's order on two values (`compareTo`), which sorts sets and decides `CHOOSE`
    pub fn rt_cmp(&self, a: Handle, b: Handle) -> Rt<Ordering> {
        if a == b {
            return Ok(Ordering::Equal);
        }
        self.cmp_val(self.get(a), self.get(b))
    }

    pub(crate) fn cmp_val(&self, a: &ArenaVal, b: &ArenaVal) -> Rt<Ordering> {
        use ArenaVal as V;
        match (a, b) {
            (V::Model(x), V::Model(y)) => match (self.model_type(*x), self.model_type(*y)) {
                (Some(p), Some(q)) if p != q => Err(self.incomparable("compare", a, b)),
                _ => Ok(self.model_rank(*x).cmp(&self.model_rank(*y))),
            },
            (V::Model(x), _) => match self.model_type(*x) {
                Some(_) => Err(self.incomparable("compare", a, b)),
                None => Ok(Ordering::Less),
            },
            (_, V::Model(y)) => match self.model_type(*y) {
                Some(_) => Err(self.incomparable("compare", a, b)),
                None => Ok(Ordering::Greater),
            },
            (V::Bool(x), V::Bool(y)) => Ok(x.cmp(y)),
            (V::Int(x), V::Int(y)) => Ok(x.cmp(y)),
            (V::Str(x), V::Str(y)) => Ok(self.str_cmp(*x, *y)),
            (V::Set(xs), V::Set(ys)) | (V::Seq(xs), V::Seq(ys)) => {
                let o = xs.len().cmp(&ys.len());
                if o.is_ne() {
                    return Ok(o);
                }
                for (&x, &y) in xs.iter().zip(ys.iter()) {
                    let o = self.rt_cmp(x, y)?;
                    if o.is_ne() {
                        return Ok(o);
                    }
                }
                Ok(Ordering::Equal)
            }
            _ => match (Fcn::of(a), Fcn::of(b)) {
                (Some(f), Some(g)) => self.cmp_fcn(f, g),
                _ => Err(self.incomparable("compare", a, b)),
            },
        }
    }

    /// Two functions in TLC's order: domain size, then the domains key by key, then the
    /// values
    fn cmp_fcn(&self, f: Fcn<'_>, g: Fcn<'_>) -> Rt<Ordering> {
        let o = f.len().cmp(&g.len());
        if o.is_ne() {
            return Ok(o);
        }
        for i in 0..f.len() {
            let o = self.cmp_key(f.key(i), g.key(i))?;
            if o.is_ne() {
                return Ok(o);
            }
        }
        for i in 0..f.len() {
            let o = self.rt_cmp(f.val(i), g.val(i))?;
            if o.is_ne() {
                return Ok(o);
            }
        }
        Ok(Ordering::Equal)
    }

    fn key_val(&self, k: KeyV) -> Cow<'_, ArenaVal> {
        match k {
            KeyV::Int(i) => Cow::Owned(ArenaVal::Int(i)),
            KeyV::Str(s) => Cow::Owned(ArenaVal::Str(s)),
            KeyV::H(h) => Cow::Borrowed(self.get(h)),
        }
    }

    pub(crate) fn cmp_key(&self, a: KeyV, b: KeyV) -> Rt<Ordering> {
        match (a, b) {
            (KeyV::H(x), KeyV::H(y)) => self.rt_cmp(x, y),
            (KeyV::Int(x), KeyV::Int(y)) => Ok(x.cmp(&y)),
            (KeyV::Str(x), KeyV::Str(y)) => Ok(self.str_cmp(x, y)),
            _ => self.cmp_val(&self.key_val(a), &self.key_val(b)),
        }
    }

    pub(crate) fn eq_key(&self, a: KeyV, b: KeyV) -> Rt<bool> {
        match (a, b) {
            (KeyV::H(x), KeyV::H(y)) => self.rt_eq(x, y),
            (KeyV::Int(x), KeyV::Int(y)) => Ok(x == y),
            (KeyV::Str(x), KeyV::Str(y)) => Ok(x == y),
            _ => self.eq_val(&self.key_val(a), &self.key_val(b)),
        }
    }

    /// TLC's equality (`=`): TRUE or FALSE for comparable values, an error for values TLC
    /// cannot compare, such as `1 = "a"`
    pub fn rt_eq(&self, a: Handle, b: Handle) -> Rt<bool> {
        if a == b {
            return Ok(true);
        }
        self.eq_val(self.get(a), self.get(b))
    }

    pub(crate) fn eq_val(&self, a: &ArenaVal, b: &ArenaVal) -> Rt<bool> {
        use ArenaVal as V;
        const OP: &str = "check equality of";
        match (a, b) {
            (V::Model(x), V::Model(y)) => match (self.model_type(*x), self.model_type(*y)) {
                (Some(p), Some(q)) if p != q => Err(self.incomparable(OP, a, b)),
                _ => Ok(x == y),
            },
            (V::Model(m), _) | (_, V::Model(m)) => match self.model_type(*m) {
                Some(_) => Err(self.incomparable(OP, a, b)),
                None => Ok(false),
            },
            (V::Bool(x), V::Bool(y)) => Ok(x == y),
            (V::Int(x), V::Int(y)) => Ok(x == y),
            (V::Str(x), V::Str(y)) => Ok(x == y),
            (V::Set(xs), V::Set(ys)) | (V::Seq(xs), V::Seq(ys)) => {
                if xs.len() != ys.len() {
                    return Ok(false);
                }
                for (&x, &y) in xs.iter().zip(ys.iter()) {
                    if !self.rt_eq(x, y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => match (Fcn::of(a), Fcn::of(b)) {
                // the domains before any value, as TLC compares two functions, so functions
                // on different domains are unequal whatever their values
                (Some(f), Some(g)) => {
                    if f.len() != g.len() {
                        return Ok(false);
                    }
                    for i in 0..f.len() {
                        if !self.eq_key(f.key(i), g.key(i))? {
                            return Ok(false);
                        }
                    }
                    for i in 0..f.len() {
                        if !self.rt_eq(f.val(i), g.val(i))? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                _ => Err(self.incomparable(OP, a, b)),
            },
        }
    }

    /// Whether `keys` are in the order the runtime stores a set's members or a function's
    /// keys: no two equal and none after a later one it compares with. Neighbours may not
    /// compare at all, as `a_1` and `1` in `{a_1, z, 1} \ {z}`, so the check cannot ask
    /// that each be less than the next; the order holds anyway, since where TLC's order is
    /// defined it agrees with one total order, model values before all other values
    pub(crate) fn in_stored_order(&self, keys: impl Iterator<Item = Handle> + Clone) -> bool {
        let mut seen = HashSet::new();
        let distinct = keys.clone().all(|k| seen.insert(k));
        let mut next = keys.clone();
        next.next();
        distinct
            && keys
                .zip(next)
                .all(|(x, y)| !matches!(self.rt_cmp(x, y), Ok(Ordering::Equal | Ordering::Greater)))
    }

    /// Sorts a set's members in TLC's order and drops duplicates
    pub(crate) fn sort_set(&self, xs: &mut Vec<Handle>) -> Rt<()> {
        try_sort(xs, &mut |a, b| self.rt_cmp(*a, *b))?;
        // equal in TLC's order means one canonical value
        xs.dedup();
        Ok(())
    }

    /// Sorts a graph by key in TLC's order, keeping pairs with one key in input order
    pub(crate) fn sort_by_key(&self, kv: &mut [(Handle, Handle)]) -> Rt<()> {
        try_sort(kv, &mut |a, b| self.rt_cmp(a.0, b.0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn try_sort_sorts_stably_and_stops_on_error() {
        let mut v: Vec<(u32, u32)> = (0..200u32).map(|i| ((i * 37) % 50, i)).collect();
        try_sort(&mut v, &mut |a, b| Ok(a.0.cmp(&b.0))).unwrap();
        assert!(
            v.windows(2)
                .all(|w| w[0].0 < w[1].0 || (w[0].0 == w[1].0 && w[0].1 < w[1].1))
        );
        let mut w = vec![3, 1, 2];
        let err = try_sort(&mut w, &mut |a: &i32, b: &i32| {
            if *a == 2 || *b == 2 {
                Err(RtError::ChooseEmpty)
            } else {
                Ok(a.cmp(b))
            }
        });
        assert_eq!(err, Err(RtError::ChooseEmpty));
    }
}
