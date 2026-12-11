//! TLA+ operators on interned values, with TLC's semantics and errors
//!
//! Every operator takes and returns handles, builds its result in canonical form and
//! fails where TLC's evaluation fails: an operand of the wrong kind, `Head(<<>>)`, an
//! index or `SubSeq` bound outside the sequence, a function applied outside its domain,
//! `CHOOSE` over the empty set, integer overflow and values TLC cannot compare

use std::cmp::Ordering;

use crate::arena::{InternArena, MAX_SUBSET_BASE};
use crate::error::{Rt, RtError};
use crate::order::{Fcn, KeyV};
use crate::value::{ArenaVal, Handle, Key, StrId};

impl InternArena {
    fn mismatch(&self, op: &'static str, expected: &'static str, h: Handle) -> RtError {
        RtError::TypeMismatch {
            op,
            expected,
            got: self.rt_fmt_tlc(h),
        }
    }

    /// The members of a set
    pub fn set_members(&self, h: Handle, op: &'static str) -> Rt<&[Handle]> {
        match self.get(h) {
            ArenaVal::Set(xs) => Ok(xs),
            _ => Err(self.mismatch(op, "a set", h)),
        }
    }

    /// The elements of a sequence
    pub fn seq_elems(&self, h: Handle, op: &'static str) -> Rt<&[Handle]> {
        match self.get(h) {
            ArenaVal::Seq(xs) => Ok(xs),
            _ => Err(self.mismatch(op, "a sequence", h)),
        }
    }

    fn fcn(&self, h: Handle, op: &'static str) -> Rt<Fcn<'_>> {
        Fcn::of(self.get(h)).ok_or_else(|| self.mismatch(op, "a function", h))
    }

    /// The integer a handle holds
    pub fn rt_int(&self, h: Handle) -> Rt<i32> {
        match self.get(h) {
            ArenaVal::Int(i) => Ok(*i),
            _ => Err(self.mismatch("an integer operator", "an integer", h)),
        }
    }

    /// The Boolean a handle holds
    pub fn rt_bool(&self, h: Handle) -> Rt<bool> {
        match self.get(h) {
            ArenaVal::Bool(b) => Ok(*b),
            _ => Err(self.mismatch("a Boolean operator", "a Boolean", h)),
        }
    }

    fn int_op(
        &self,
        a: Handle,
        b: Handle,
        sym: &str,
        f: impl Fn(i32, i32) -> Option<i32>,
    ) -> Rt<Handle> {
        let (x, y) = (self.rt_int(a)?, self.rt_int(b)?);
        let r = f(x, y).ok_or_else(|| RtError::IntOverflow {
            expr: format!("{x} {sym} {y}"),
        })?;
        self.intern_key(Key::Int(r))
    }

    /// `a + b`, failing on 32-bit overflow as TLC does
    pub fn rt_add(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.int_op(a, b, "+", i32::checked_add)
    }

    /// `a - b`, failing on 32-bit overflow as TLC does
    pub fn rt_sub(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.int_op(a, b, "-", i32::checked_sub)
    }

    /// `a * b`, failing on 32-bit overflow as TLC does
    pub fn rt_mul(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.int_op(a, b, "*", i32::checked_mul)
    }

    // sequences

    /// The string a handle holds, when it holds one: TLC's `Len`, `Tail`, `SubSeq` and `\o`
    /// also take strings, as sequences of characters
    fn as_str(&self, h: Handle) -> Option<&str> {
        match self.get(h) {
            ArenaVal::Str(s) => Some(self.str(*s)),
            _ => None,
        }
    }

    /// `Len(s)`, of a sequence or a string
    pub fn rt_len(&self, s: Handle) -> Rt<usize> {
        if let Some(text) = self.as_str(s) {
            return Ok(text.chars().count());
        }
        Ok(self.seq_elems(s, "Len")?.len())
    }

    /// `Head(s)`, an error on `<<>>`
    pub fn rt_head(&self, s: Handle) -> Rt<Handle> {
        self.seq_elems(s, "Head")?
            .first()
            .copied()
            .ok_or(RtError::EmptySeq { op: "Head" })
    }

    /// `Tail(s)`, of a sequence or a string, an error on `<<>>` or `""`
    pub fn rt_tail(&self, s: Handle) -> Rt<Handle> {
        if let Some(text) = self.as_str(s) {
            let mut cs = text.chars();
            return match cs.next() {
                None => Err(RtError::EmptySeq { op: "Tail" }),
                Some(_) => self.intern_str(cs.as_str()),
            };
        }
        match self.seq_elems(s, "Tail")? {
            [] => Err(RtError::EmptySeq { op: "Tail" }),
            [_, rest @ ..] => self.intern_seq(rest),
        }
    }

    /// `Append(s, x)`
    pub fn rt_append(&self, s: Handle, x: Handle) -> Rt<Handle> {
        let xs = self.seq_elems(s, "Append")?;
        let mut out = Vec::with_capacity(xs.len() + 1);
        out.extend_from_slice(xs);
        out.push(x);
        self.intern_seq(&out)
    }

    /// `s \o t`, of two sequences or two strings
    pub fn rt_concat(&self, s: Handle, t: Handle) -> Rt<Handle> {
        if let Some(a) = self.as_str(s) {
            let b = self
                .as_str(t)
                .ok_or_else(|| self.mismatch("\\o", "a string after a string", t))?;
            return self.intern_str(&format!("{a}{b}"));
        }
        let (xs, ys) = (self.seq_elems(s, "\\o")?, self.seq_elems(t, "\\o")?);
        if ys.is_empty() {
            return Ok(s);
        }
        if xs.is_empty() {
            return Ok(t);
        }
        let mut out = Vec::with_capacity(xs.len() + ys.len());
        out.extend_from_slice(xs);
        out.extend_from_slice(ys);
        self.intern_seq(&out)
    }

    /// `SubSeq(s, m, n)`, of a sequence or a string: `<<>>` (or `""`) when `m > n`,
    /// otherwise both bounds must lie in `1..Len(s)`
    pub fn rt_subseq(&self, s: Handle, m: i64, n: i64) -> Rt<Handle> {
        if let Some(text) = self.as_str(s) {
            if m > n {
                return self.intern_str("");
            }
            let len = text.chars().count();
            for b in [m, n] {
                if b < 1 || b > len as i64 {
                    return Err(RtError::IndexOutOfBounds { index: b, len });
                }
            }
            let sub: String = text
                .chars()
                .skip(m as usize - 1)
                .take((n - m + 1) as usize)
                .collect();
            return self.intern_str(&sub);
        }
        let xs = self.seq_elems(s, "SubSeq")?;
        if m > n {
            return Ok(self.consts.empty_seq);
        }
        let len = xs.len();
        for b in [m, n] {
            if b < 1 || b > len as i64 {
                return Err(RtError::IndexOutOfBounds { index: b, len });
            }
        }
        self.intern_seq(&xs[m as usize - 1..n as usize])
    }

    /// `s[i]`, 1-based, an error outside `1..Len(s)`
    pub fn rt_index(&self, s: Handle, i: i64) -> Rt<Handle> {
        let xs = self.seq_elems(s, "sequence index")?;
        if i < 1 || i > xs.len() as i64 {
            return Err(RtError::IndexOutOfBounds {
                index: i,
                len: xs.len(),
            });
        }
        Ok(xs[i as usize - 1])
    }

    /// `SelectSeq(s, Test)`: the elements for which `test` holds, in order
    pub fn rt_select_seq(&self, s: Handle, mut test: impl FnMut(Handle) -> Rt<bool>) -> Rt<Handle> {
        let xs = self.seq_elems(s, "SelectSeq")?;
        let mut out = Vec::with_capacity(xs.len());
        for &x in xs {
            if test(x)? {
                out.push(x);
            }
        }
        if out.len() == xs.len() {
            return Ok(s);
        }
        self.intern_seq(&out)
    }

    // sets

    /// Where `x` is, or would go, among `n` keys sorted in TLC's order. TLC's order is not
    /// transitive across kinds: an untyped model value sorts before every value and by name
    /// among model values, so `{a_1, z, 1}` is sorted though `a_1` and `1` do not compare.
    /// When the search meets such a pair, a key equal to `x` is still found, and only a
    /// missing one is an error. TLC's result there depends on which members its binary
    /// search happens to compare: `a_1 \in {a_1, a_2, z, 1, 2, 3}` is TRUE in TLC, but
    /// `1 \in {a_1, a_2, a_3, a_4, z, 1}` is an error. This search does not follow that
    /// luck: both are TRUE
    fn search(
        &self,
        n: usize,
        key: impl Fn(usize) -> Handle,
        x: Handle,
    ) -> Rt<Result<usize, usize>> {
        let (mut lo, mut hi) = (0, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.rt_cmp(key(mid), x) {
                Ok(Ordering::Less) => lo = mid + 1,
                Ok(Ordering::Greater) => hi = mid,
                Ok(Ordering::Equal) => return Ok(Ok(mid)),
                // handles are canonical, so equal values are equal handles
                Err(e) => return (0..n).find(|&i| key(i) == x).map(Ok).ok_or(e),
            }
        }
        Ok(Err(lo))
    }

    /// `x \in s`
    pub fn rt_mem(&self, x: Handle, s: Handle) -> Rt<bool> {
        let xs = self.set_members(s, "\\in")?;
        Ok(self.search(xs.len(), |i| xs[i], x)?.is_ok())
    }

    /// Merges two sorted sets, keeping the members `keep` selects: whether a member of only
    /// the first, of only the second, and of both is kept
    fn merge(&self, a: Handle, b: Handle, op: &'static str, keep: [bool; 3]) -> Rt<Handle> {
        let (xs, ys) = (self.set_members(a, op)?, self.set_members(b, op)?);
        let mut out = Vec::with_capacity(xs.len() + ys.len());
        let (mut i, mut j) = (0, 0);
        while i < xs.len() && j < ys.len() {
            match self.rt_cmp(xs[i], ys[j])? {
                Ordering::Less => {
                    if keep[0] {
                        out.push(xs[i]);
                    }
                    i += 1;
                }
                Ordering::Greater => {
                    if keep[1] {
                        out.push(ys[j]);
                    }
                    j += 1;
                }
                Ordering::Equal => {
                    if keep[2] {
                        out.push(xs[i]);
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        if keep[0] {
            out.extend_from_slice(&xs[i..]);
        }
        if keep[1] {
            out.extend_from_slice(&ys[j..]);
        }
        if out[..] == xs[..] {
            return Ok(a);
        }
        self.intern_sorted_set(&out)
    }

    /// `a \cup b`
    pub fn rt_union(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.merge(a, b, "\\cup", [true, true, true])
    }

    /// `a \cap b`
    pub fn rt_intersect(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.merge(a, b, "\\cap", [false, false, true])
    }

    /// `a \ b`
    pub fn rt_diff(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.merge(a, b, "\\", [true, false, false])
    }

    /// `a \subseteq b`
    pub fn rt_is_subseteq(&self, a: Handle, b: Handle) -> Rt<bool> {
        let xs = self.set_members(a, "\\subseteq")?;
        // TLC's EnumerableValue.isSubsetEq and SubsetValue.member walk `a` first, so an empty
        // `a` succeeds vacuously without inspecting `b` (`{} \subseteq 1`, `{} \in SUBSET 1`)
        if xs.is_empty() {
            return Ok(true);
        }
        let ys = self.set_members(b, "\\subseteq")?;
        // member by member even when `a` is larger, as TLC tests it, so a member that does
        // not compare with `b`'s is an error
        for &x in xs {
            if self.search(ys.len(), |i| ys[i], x)?.is_err() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Cardinality(s)`
    pub fn rt_cardinality(&self, s: Handle) -> Rt<usize> {
        Ok(self.set_members(s, "Cardinality")?.len())
    }

    /// `SUBSET s`, listed, for a set of at most [`MAX_SUBSET_BASE`] members
    pub fn rt_subset(&self, s: Handle) -> Rt<Handle> {
        let xs = self.set_members(s, "SUBSET")?.to_vec();
        let n = xs.len();
        if n > MAX_SUBSET_BASE {
            return Err(RtError::TooLarge {
                what: "SUBSET of a set",
                size: n,
            });
        }
        // by size, then member by member: subsets of one size in lexicographic order of
        // their members' positions, as the members are sorted
        let mut out = Vec::with_capacity(1 << n);
        let mut pick: Vec<Handle> = Vec::with_capacity(n);
        for k in 0..=n {
            let mut idx: Vec<usize> = (0..k).collect();
            loop {
                pick.clear();
                pick.extend(idx.iter().map(|&i| xs[i]));
                out.push(self.intern_key(Key::Set(&pick))?);
                let Some(i) = (0..k).rev().find(|&i| idx[i] < n - k + i) else {
                    break;
                };
                idx[i] += 1;
                for j in i + 1..k {
                    idx[j] = idx[j - 1] + 1;
                }
            }
        }
        self.intern_sorted_set(&out)
    }

    /// `UNION s`, for a set of sets
    pub fn rt_big_union(&self, s: Handle) -> Rt<Handle> {
        let mut all = Vec::new();
        for &x in self.set_members(s, "UNION")? {
            all.extend_from_slice(self.set_members(x, "UNION")?);
        }
        self.intern_set(all)
    }

    /// `{x \in s : p(x)}`
    pub fn rt_filter(&self, s: Handle, mut p: impl FnMut(Handle) -> Rt<bool>) -> Rt<Handle> {
        let xs = self.set_members(s, "set filter")?;
        let mut out = Vec::with_capacity(xs.len());
        for &x in xs {
            if p(x)? {
                out.push(x);
            }
        }
        if out.len() == xs.len() {
            return Ok(s);
        }
        self.intern_sorted_set(&out)
    }

    /// `{f(x) : x \in s}`
    pub fn rt_map(&self, s: Handle, mut f: impl FnMut(Handle) -> Rt<Handle>) -> Rt<Handle> {
        let xs = self.set_members(s, "set map")?;
        let out = xs.iter().map(|&x| f(x)).collect::<Rt<Vec<_>>>()?;
        self.intern_set(out)
    }

    /// `CHOOSE x \in s : TRUE`, the least member in TLC's order; an error on `{}`
    pub fn rt_choose_min(&self, s: Handle) -> Rt<Handle> {
        self.set_members(s, "CHOOSE")?
            .first()
            .copied()
            .ok_or(RtError::ChooseEmpty)
    }

    /// `CHOOSE x \in s : p(x)`, the least member in TLC's order that satisfies `p`; an
    /// error when none does
    pub fn rt_choose(&self, s: Handle, mut p: impl FnMut(Handle) -> Rt<bool>) -> Rt<Handle> {
        for &x in self.set_members(s, "CHOOSE")? {
            if p(x)? {
                return Ok(x);
            }
        }
        Err(RtError::ChooseEmpty)
    }

    // functions and records

    fn key_handle(&self, k: KeyV) -> Rt<Handle> {
        match k {
            KeyV::Int(i) => self.intern_key(Key::Int(i)),
            KeyV::Str(s) => self.intern_key(Key::Str(s)),
            KeyV::H(h) => Ok(h),
        }
    }

    /// `DOMAIN f`
    pub fn rt_domain(&self, f: Handle) -> Rt<Handle> {
        let g = self.fcn(f, "DOMAIN")?;
        let keys = (0..g.len())
            .map(|i| self.key_handle(g.key(i)))
            .collect::<Rt<Vec<_>>>()?;
        // keys are stored in TLC's order
        self.intern_sorted_set(&keys)
    }

    /// The position of key `x` in `f`'s graph, or none outside its domain. A sequence takes
    /// only an integer and a record only a string, as in TLC
    fn find(&self, f: Handle, g: Fcn<'_>, x: Handle, op: &'static str) -> Rt<Option<usize>> {
        match g {
            Fcn::Seq(xs) => match self.get(x) {
                ArenaVal::Int(i) if *i >= 1 && (*i as usize) <= xs.len() => {
                    Ok(Some(*i as usize - 1))
                }
                ArenaVal::Int(_) => Ok(None),
                _ => Err(RtError::TypeMismatch {
                    op,
                    expected: "an integer argument for a sequence",
                    got: format!("{} applied to {}", self.rt_fmt_tlc(f), self.rt_fmt_tlc(x)),
                }),
            },
            Fcn::Rec(fs) => match self.get(x) {
                ArenaVal::Str(s) => Ok(self.find_field(fs, *s)),
                _ => Err(RtError::TypeMismatch {
                    op,
                    expected: "a string argument for a record",
                    got: format!("{} applied to {}", self.rt_fmt_tlc(f), self.rt_fmt_tlc(x)),
                }),
            },
            Fcn::Func(kv) => Ok(self.search(kv.len(), |i| kv[i].0, x)?.ok()),
        }
    }

    fn find_field(&self, fs: &[(StrId, Handle)], s: StrId) -> Option<usize> {
        fs.binary_search_by(|(n, _)| self.str_cmp(*n, s)).ok()
    }

    /// `f[x]`, an error outside `DOMAIN f`
    pub fn rt_apply(&self, f: Handle, x: Handle) -> Rt<Handle> {
        let g = self.fcn(f, "function application")?;
        match self.find(f, g, x, "function application")? {
            Some(i) => Ok(g.val(i)),
            None => Err(RtError::NotInDomain {
                arg: self.rt_fmt_tlc(x),
                func: self.rt_fmt_tlc(f),
            }),
        }
    }

    /// `r.name`, which TLC evaluates as `r["name"]`, so it also applies a function whose
    /// domain holds the string among other values; an error outside the domain
    pub fn rt_field(&self, r: Handle, name: StrId) -> Rt<Handle> {
        match self.get(r) {
            // the receiver's kind is checked before the name is interned, so a full arena
            // reports the receiver's error rather than running out of room
            ArenaVal::Func(_) => self.rt_apply(r, self.intern_str_id(name)?),
            ArenaVal::Record(fs) => match self.find_field(fs, name) {
                Some(i) => Ok(fs[i].1),
                None => Err(RtError::NotInDomain {
                    arg: crate::fmt::str_lit(self.str(name)),
                    func: self.rt_fmt_tlc(r),
                }),
            },
            _ => Err(self.mismatch("record field access", "a record or function", r)),
        }
    }

    /// `Range(f)` of the CommunityModules: `{f[x] : x \in DOMAIN f}`
    pub fn rt_range(&self, f: Handle) -> Rt<Handle> {
        let g = self.fcn(f, "Range")?;
        self.intern_set((0..g.len()).map(|i| g.val(i)).collect())
    }

    /// `[f EXCEPT ![x] = v]`; with `x` outside `DOMAIN f` the result is `f`, as TLA+
    /// defines it
    pub fn rt_except(&self, f: Handle, x: Handle, v: Handle) -> Rt<Handle> {
        let g = self.fcn(f, "EXCEPT")?;
        let Some(i) = self.find(f, g, x, "EXCEPT")? else {
            return Ok(f);
        };
        if g.val(i) == v {
            return Ok(f);
        }
        match g {
            Fcn::Seq(xs) => {
                let mut out = xs.to_vec();
                out[i] = v;
                self.intern_seq(&out)
            }
            Fcn::Rec(fs) => {
                let mut out = fs.to_vec();
                out[i].1 = v;
                self.intern_key(Key::Record(&out))
            }
            Fcn::Func(kv) => {
                let mut out = kv.to_vec();
                out[i].1 = v;
                self.intern_key(Key::Func(&out))
            }
        }
    }

    /// `f @@ g`: on `DOMAIN f \cup DOMAIN g`, `f`'s value where `f` is defined and `g`'s
    /// elsewhere
    pub fn rt_func_merge(&self, f: Handle, g: Handle) -> Rt<Handle> {
        let (a, b) = (self.fcn(f, "@@")?, self.fcn(g, "@@")?);
        if b.len() == 0 {
            return Ok(f);
        }
        if a.len() == 0 {
            return Ok(g);
        }
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match self.cmp_key(a.key(i), b.key(j))? {
                Ordering::Less => {
                    out.push((a.key(i), a.val(i)));
                    i += 1;
                }
                Ordering::Greater => {
                    out.push((b.key(j), b.val(j)));
                    j += 1;
                }
                Ordering::Equal => {
                    out.push((a.key(i), a.val(i)));
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend((i..a.len()).map(|i| (a.key(i), a.val(i))));
        out.extend((j..b.len()).map(|j| (b.key(j), b.val(j))));
        let kv = out
            .into_iter()
            .map(|(k, v)| Ok((self.key_handle(k)?, v)))
            .collect::<Rt<Vec<_>>>()?;
        self.intern_sorted_graph(&kv)
    }

    /// `x :> v`, the function on `{x}`
    pub fn rt_override(&self, x: Handle, v: Handle) -> Rt<Handle> {
        self.intern_sorted_graph(&[(x, v)])
    }
}
