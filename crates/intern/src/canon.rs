//! The arena as a store of canonical values, and TLC's operators on its handles
//!
//! `warpspec-value` defines TLC's order, equality, printing and operators once over any
//! [`Store`] of canonical values; the arena is the store whose values are handles. The `rt_*`
//! methods here only name those definitions for the arena's callers

use std::cmp::Ordering;
use std::fmt::{self, Write};

use warpspec_value::canon::{
    self, Build, Held, Node, Read, ResourceStop, Sealed, SortId, Sorts, Store, Told, held_node, ops,
};

use crate::arena::{InternArena, Scalar};
use crate::error::{Rt, RtError};
use crate::value::{ArenaVal, Handle, Key, ModelId, StrId};

/// A node of the arena's form, as a [`Node`] of any store with the arena's parts: the arena
/// itself, or a snapshot being restored
pub(crate) fn node_of<'s, S>(v: &'s ArenaVal) -> Node<'s, S>
where
    S: Read<Child = Handle, Str = StrId, Model = ModelId> + ?Sized + 's,
{
    match v {
        ArenaVal::Bool(b) => Node::Bool(*b),
        ArenaVal::Int(i) => Node::Int(*i),
        ArenaVal::Str(s) => Node::Str(s),
        ArenaVal::Model(m) => Node::Model(m),
        ArenaVal::Set(xs) => Node::Set(xs),
        ArenaVal::Unsorted(xs) => held_node(xs),
        ArenaVal::Seq(xs) => Node::Seq(xs),
        ArenaVal::Record(fs) => Node::Rec(fs),
        ArenaVal::Func(kv) => Node::Fun(kv),
    }
}

impl Read for InternArena {
    type Ref<'s> = Handle;
    type Child = Handle;
    type Str = StrId;
    type Model = ModelId;

    fn node(&self, v: Handle) -> Node<'_, Self> {
        node_of(self.get(v))
    }

    fn child(&self, c: &Handle) -> Handle {
        *c
    }

    fn shorten<'a: 'b, 'b>(v: Handle) -> Handle {
        v
    }

    fn same(&self, a: Handle, b: Handle) -> bool {
        a == b && self.owns(a)
    }

    // hash-consing gives each value one handle
    fn identical(&self, a: Handle, b: Handle) -> bool {
        self.same(a, b)
    }

    fn str_text<'s>(&'s self, s: &'s StrId) -> &'s str {
        self.str(*s)
    }

    fn model_name<'s>(&'s self, m: &'s ModelId) -> &'s str {
        InternArena::model_name(self, *m)
    }

    fn made_string(&self, s: &StrId) -> bool {
        self.made_name(*s)
    }

    fn note_name_order(&self, _: &StrId) {
        self.uncertain_order();
    }

    fn str_rank(&self, s: &StrId) -> u32 {
        InternArena::str_rank(self, *s)
    }

    fn model_rank(&self, m: &ModelId) -> u32 {
        InternArena::model_rank(self, *m)
    }
}

impl Store for InternArena {
    fn sorts(&self) -> &Sorts {
        &self.sorts
    }

    fn sort(&self, v: Handle) -> SortId {
        InternArena::node(self, v).sort
    }

    fn owns(&self, v: Handle) -> bool {
        self.try_get(v).is_some()
    }

    fn owns_str(&self, s: &StrId) -> bool {
        self.strs.try_get(s.0).is_some()
    }
}

impl Build for InternArena {
    fn own(&self, v: Handle) -> Handle {
        v
    }

    fn make_bool(&self, b: bool) -> Result<Handle, ResourceStop> {
        let value = if b { self.consts.tru } else { self.consts.fls };
        if value.is_failed() {
            return Err(ResourceStop::Capacity {
                table: "intern arena's value",
            });
        }
        Ok(value)
    }

    fn make_int(&self, i: i32) -> Result<Handle, ResourceStop> {
        self.store_atom(Scalar::Int(i))
    }

    fn make_str(&self, text: &str) -> Result<Handle, ResourceStop> {
        let id = self.store_str(text)?;
        self.store_atom(Scalar::Str(id))
    }

    fn make_field(&self, s: &StrId) -> Result<Handle, ResourceStop> {
        if !self.owns_str(s) {
            return Err(ResourceStop::Encoding("unknown arena field".into()));
        }
        self.store_atom(Scalar::Str(*s))
    }

    fn store_set(&self, xs: &[Handle], sort: SortId, _: Sealed) -> Result<Handle, ResourceStop> {
        self.store_key(Key::Set(xs), sort)
    }

    fn store_unsorted(&self, xs: &[Handle], _: Sealed) -> Result<Handle, ResourceStop> {
        self.store_key(Key::Unsorted(xs), SortId::UNSORTED_SET)
    }

    fn store_seq(&self, xs: &[Handle], sort: SortId, _: Sealed) -> Result<Handle, ResourceStop> {
        self.store_key(Key::Seq(xs), sort)
    }

    fn store_rec(
        &self,
        fs: &[(StrId, Handle)],
        sort: SortId,
        _: Sealed,
    ) -> Result<Handle, ResourceStop> {
        self.store_key(Key::Record(fs), sort)
    }

    fn store_fun(
        &self,
        kv: &[(Handle, Handle)],
        sort: SortId,
        _: Sealed,
    ) -> Result<Handle, ResourceStop> {
        self.store_key(Key::Func(kv), sort)
    }
}

impl InternArena {
    /// The type of a typed model value: TLC types a name longer than two characters with `_`
    /// second, such as `a_1`, by its first character
    pub fn model_type(&self, m: ModelId) -> Option<char> {
        Read::model_type(self, &m)
    }

    /// TLC's order on two values (`compareTo`), which sorts sets and decides `CHOOSE`: TLC's
    /// error for values of kinds TLC never compares, declined where not otherwise proven
    pub fn rt_cmp(&self, a: Handle, b: Handle) -> Rt<Ordering> {
        Ok(canon::cmp(self, self.checked(a)?, self.checked(b)?)?)
    }

    /// TLC's equality (`=`): TRUE or FALSE for comparable values, TLC's error for values of
    /// kinds TLC never compares, such as `1 = "a"`, and declined for others not proven
    /// comparable, such as a record and a tuple
    pub fn rt_eq(&self, a: Handle, b: Handle) -> Rt<bool> {
        Ok(canon::eq(self, self.checked(a)?, self.checked(b)?)?)
    }

    /// Whether the canonical graph on these strings prints with record fields
    pub fn prints_as_record(&self, fields: &[(StrId, Handle)]) -> bool {
        canon::prints_as_record(self, fields)
    }

    /// Format an external handle only after resolving it in this arena
    pub fn try_fmt_tlc(&self, h: Handle) -> Rt<String> {
        Ok(self.rt_fmt_tlc(self.checked(h)?))
    }

    /// The value as TLC prints it in a trace
    pub fn rt_fmt_tlc(&self, h: Handle) -> String {
        canon::to_tlc_string(self, h)
    }

    /// Writes the value as TLC prints it in a trace
    pub fn fmt_tlc(&self, h: Handle, out: &mut impl Write) -> fmt::Result {
        self.resolve(h).map_err(|_| fmt::Error)?;
        canon::write_tlc(self, h, out)
    }

    /// The members of a set
    pub fn set_members(&self, h: Handle, op: &'static str) -> Rt<&[Handle]> {
        Ok(ops::set_members(self, self.checked(h)?, op)?)
    }

    /// The elements of a sequence
    pub fn seq_elems(&self, h: Handle, op: &'static str) -> Rt<&[Handle]> {
        Ok(ops::seq_elems(self, self.checked(h)?, op)?)
    }

    /// The integer a handle holds
    pub fn rt_int(&self, h: Handle) -> Rt<i32> {
        Ok(ops::as_int(self, self.checked(h)?)?)
    }

    /// The Boolean a handle holds
    pub fn rt_bool(&self, h: Handle) -> Rt<bool> {
        Ok(ops::as_bool(self, self.checked(h)?)?)
    }

    /// `a + b`, failing on 32-bit overflow as TLC does
    pub fn rt_add(&self, a: Handle, b: Handle) -> Rt<Handle> {
        ops::add(self, self.checked(a)?, self.checked(b)?)
    }

    /// `a - b`, failing on 32-bit overflow as TLC does
    pub fn rt_sub(&self, a: Handle, b: Handle) -> Rt<Handle> {
        ops::sub(self, self.checked(a)?, self.checked(b)?)
    }

    /// `a * b`, failing on 32-bit overflow as TLC does
    pub fn rt_mul(&self, a: Handle, b: Handle) -> Rt<Handle> {
        ops::mul(self, self.checked(a)?, self.checked(b)?)
    }

    /// `Len(s)`, of a sequence or a string
    pub fn rt_len(&self, s: Handle) -> Rt<usize> {
        Ok(ops::len(self, self.checked(s)?)?)
    }

    /// `Head(s)`, an error on `<<>>`
    pub fn rt_head(&self, s: Handle) -> Rt<Handle> {
        ops::head(self, self.checked(s)?)
    }

    /// `Tail(s)`, of a sequence or a string, an error on `<<>>` or `""`
    pub fn rt_tail(&self, s: Handle) -> Rt<Handle> {
        ops::tail(self, self.checked(s)?)
    }

    /// `Append(s, x)`
    pub fn rt_append(&self, s: Handle, x: Handle) -> Rt<Handle> {
        ops::append(self, self.checked(s)?, self.checked(x)?)
    }

    /// `s \o t`, of two sequences or two strings
    pub fn rt_concat(&self, s: Handle, t: Handle) -> Rt<Handle> {
        ops::concat(self, self.checked(s)?, self.checked(t)?)
    }

    /// `SubSeq(s, m, n)`, of a sequence or a string: `<<>>` (or `""`) when `m > n`, otherwise
    /// both bounds must lie in `1..Len(s)`
    pub fn rt_subseq(&self, s: Handle, m: i64, n: i64) -> Rt<Handle> {
        ops::subseq(self, self.checked(s)?, m, n)
    }

    /// `s[i]`, 1-based, an error outside `1..Len(s)`
    pub fn rt_index(&self, s: Handle, i: i64) -> Rt<Handle> {
        ops::index(self, self.checked(s)?, i)
    }

    /// `SelectSeq(s, Test)`: the elements for which `test` holds, in order
    pub fn rt_select_seq(&self, s: Handle, test: impl FnMut(Handle) -> Rt<bool>) -> Rt<Handle> {
        ops::select_seq(self, self.checked(s)?, test)
    }

    /// `x \in s`
    pub fn rt_mem(&self, x: Handle, s: Handle) -> Rt<bool> {
        self.holding(Held::ANY).mem(x, s)
    }

    /// `a \cup b`
    pub fn rt_union(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).union(a, b)
    }

    /// `a \cap b`
    pub fn rt_intersect(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).intersect(a, b)
    }

    /// `a \ b`
    pub fn rt_diff(&self, a: Handle, b: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).diff(a, b)
    }

    /// `a \subseteq b`
    pub fn rt_is_subseteq(&self, a: Handle, b: Handle) -> Rt<bool> {
        self.holding(Held::ANY).is_subseteq(a, b)
    }

    /// `Cardinality(s)`
    pub fn rt_cardinality(&self, s: Handle) -> Rt<usize> {
        Ok(ops::cardinality(self, self.checked(s)?)?)
    }

    /// `SUBSET s`, listed, for a set of at most [`crate::MAX_SUBSET_BASE`] members
    pub fn rt_subset(&self, s: Handle) -> Rt<Handle> {
        ops::subset(self, self.checked(s)?)
    }

    /// What TLC holds for a set of functions, records, tuples or subsets made of `part`, a set it
    /// fails to sort ([`Node::Unlisted`]), and `{}` where it sorts `part`
    pub fn rt_unlisted(&self, part: Handle) -> Rt<Handle> {
        match ops::unlisted::<_, RtError>(self, self.checked(part)?)? {
            Some(set) => Ok(set),
            None => ops::set(self, Vec::new()),
        }
    }

    /// `UNION s`, for a set of sets
    pub fn rt_big_union(&self, s: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).big_union(s)
    }

    /// `{x \in s : p(x)}`
    pub fn rt_filter(&self, s: Handle, p: impl FnMut(Handle) -> Rt<bool>) -> Rt<Handle> {
        ops::filter(self, self.checked(s)?, p)
    }

    /// `{f(x) : x \in s}`
    pub fn rt_map(&self, s: Handle, mut f: impl FnMut(Handle) -> Rt<Handle>) -> Rt<Handle> {
        ops::map(self, self.checked(s)?, |x| self.checked(f(x)?))
    }

    /// `CHOOSE x \in s : TRUE`, the least member in TLC's order; an error on `{}`
    pub fn rt_choose_min(&self, s: Handle) -> Rt<Handle> {
        ops::choose_min(self, self.checked(s)?)
    }

    /// `CHOOSE x \in s : p(x)`, the least member in TLC's order that satisfies `p`; an error
    /// when none does
    pub fn rt_choose(&self, s: Handle, p: impl FnMut(Handle) -> Rt<bool>) -> Rt<Handle> {
        ops::choose(self, self.checked(s)?, p)
    }

    /// `DOMAIN f`
    pub fn rt_domain(&self, f: Handle) -> Rt<Handle> {
        ops::domain(self, self.checked(f)?)
    }

    /// `f[x]`, an error outside `DOMAIN f`
    pub fn rt_apply(&self, f: Handle, x: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).apply(f, x)
    }

    /// `r.name`, which TLC evaluates as `r["name"]`, so it also applies a function whose
    /// domain holds the string among other values; an error outside the domain
    pub fn rt_field(&self, r: Handle, name: StrId) -> Rt<Handle> {
        ops::field(self, self.checked(r)?, &name)
    }

    /// `Range(f)` of the CommunityModules: `{f[x] : x \in DOMAIN f}`
    pub fn rt_range(&self, f: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).range(f)
    }

    /// `[f EXCEPT ![x] = v]`; with `x` outside `DOMAIN f` the result is `f`, as TLA+ defines
    /// it
    pub fn rt_except(&self, f: Handle, x: Handle, v: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).except(f, x, v)
    }

    /// `f @@ g`: on `DOMAIN f \cup DOMAIN g`, `f`'s value where `f` is defined and `g`'s
    /// elsewhere
    pub fn rt_func_merge(&self, f: Handle, g: Handle) -> Rt<Handle> {
        self.holding(Held::ANY).func_merge(f, g)
    }

    /// `x :> v`, the function on `{x}`
    pub fn rt_override(&self, x: Handle, v: Handle) -> Rt<Handle> {
        ops::single(self, self.checked(x)?, self.checked(v)?)
    }
}

/// The arena beside what is known of the operands of one operation that compares values
pub struct Holding<'a> {
    arena: &'a InternArena,
    held: Held,
}

impl InternArena {
    /// Operations on values `held` is true of
    pub fn holding(&self, held: Held) -> Holding<'_> {
        Holding { arena: self, held }
    }
}

impl Holding<'_> {
    fn told(&self) -> Told<'_, InternArena> {
        Told::new(self.arena, self.held)
    }

    fn one(&self, x: Handle) -> Rt<Handle> {
        self.arena.checked(x)
    }

    /// TLC's `a = b`
    pub fn eq(&self, a: Handle, b: Handle) -> Rt<bool> {
        Ok(canon::eq(&self.told(), self.one(a)?, self.one(b)?)?)
    }

    /// `x \in s`
    pub fn mem(&self, x: Handle, s: Handle) -> Rt<bool> {
        ops::mem(&self.told(), self.one(x)?, self.one(s)?)
    }

    /// `a \cup b`
    pub fn union(&self, a: Handle, b: Handle) -> Rt<Handle> {
        ops::union(&self.told(), self.one(a)?, self.one(b)?)
    }

    /// `a \cap b`
    pub fn intersect(&self, a: Handle, b: Handle) -> Rt<Handle> {
        ops::intersect(&self.told(), self.one(a)?, self.one(b)?)
    }

    /// `a \ b`
    pub fn diff(&self, a: Handle, b: Handle) -> Rt<Handle> {
        ops::diff(&self.told(), self.one(a)?, self.one(b)?)
    }

    /// `a \subseteq b`
    pub fn is_subseteq(&self, a: Handle, b: Handle) -> Rt<bool> {
        ops::is_subseteq(&self.told(), self.one(a)?, self.one(b)?)
    }

    /// `IsInjective(f)`
    pub fn is_injective(&self, f: Handle) -> Rt<bool> {
        ops::is_injective(&self.told(), self.one(f)?)
    }

    /// `UNION s`
    pub fn big_union(&self, s: Handle) -> Rt<Handle> {
        ops::big_union(&self.told(), self.one(s)?)
    }

    /// `f[x]`
    pub fn apply(&self, f: Handle, x: Handle) -> Rt<Handle> {
        ops::apply(&self.told(), self.one(f)?, self.one(x)?)
    }

    /// `Range(f)`
    pub fn range(&self, f: Handle) -> Rt<Handle> {
        ops::range(&self.told(), self.one(f)?)
    }

    /// `[f EXCEPT ![x] = v]`
    pub fn except(&self, f: Handle, x: Handle, v: Handle) -> Rt<Handle> {
        ops::except(&self.told(), self.one(f)?, self.one(x)?, self.one(v)?)
    }

    /// `f @@ g`
    pub fn func_merge(&self, f: Handle, g: Handle) -> Rt<Handle> {
        ops::merge_fcn(&self.told(), self.one(f)?, self.one(g)?)
    }

    /// The set of `xs`
    pub fn set(&self, xs: Vec<Handle>) -> Rt<Handle> {
        // a mixed-sort diagnostic can print the entire set, including later operands
        for &x in &xs {
            self.one(x)?;
        }
        ops::set(&self.told(), xs)
    }

    /// The function with this graph
    pub fn func(&self, kv: Vec<(Handle, Handle)>) -> Rt<Handle> {
        for &(k, v) in &kv {
            self.one(k)?;
            self.one(v)?;
        }
        ops::function(&self.told(), kv)
    }
}
