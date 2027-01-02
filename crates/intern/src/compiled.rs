//! The arena a compiled model calls: one owner of the protocol `warpspec_lir`'s arena calls
//! (`ArenaFn`) follow, which Cranelift's trampolines and the Rust `warpspec_lir::rust_emit`
//! writes both reach
//!
//! A [`CompiledArena`] holds the model's [`gm::Model`] with the seed it replays, the sets it
//! tests lazily and its SYMMETRY's permutations. Each operation has the signature the
//! compiled call has: a handle is a `u32`, an integer an `i64` that must be one of TLC's
//! 32-bit integers, a fallible result a pair with its success flag, and the members of a set
//! or the elements of a sequence a slice named by the value's handle and its length, which
//! [`CompiledArena::at`] reads. A set, sequence, record or function literal is built in a
//! buffer the calling thread owns, named by a token from [`CompiledArena::vec_new`] until a
//! `*_of_vec` call consumes it

use std::cell::RefCell;
use std::sync::OnceLock;

use crate::arena::{ArenaConfig, InternArena};
use crate::error::Unanswered;
use crate::gm::{self, FAILED, Lazy};
use crate::symmetry::Perm;
use crate::value::{ArenaVal, Handle};
use crate::{CheckpointError, Decline, RestoreError, Rt, RunOccupancy, Snapshot};

/// What a compiled model's arena starts from, as the generator seeded its own: every handle
/// the code names as a constant is one this seed gives
#[derive(Clone, Debug, Default)]
pub struct Seed {
    /// The names TLC interns, in its order, which orders strings and model values
    pub order: Vec<String>,
    /// The seed's steps ([`gm::encode_seed`])
    pub steps: Vec<u32>,
    /// The strings the seed's steps name by index
    pub strs: Vec<String>,
    /// The sets [`CompiledArena::mem_lazy`] and [`CompiledArena::subseteq_lazy`] test, by index
    pub lazies: Vec<Lazy>,
    /// The SYMMETRY group's elements [`CompiledArena::permute`] applies, by index, each as the
    /// model values it maps to others
    pub perms: Vec<Vec<(String, String)>>,
}

/// A compiled model's interned-value arena, seeded on first use
pub struct CompiledArena {
    model: gm::Model,
    lazies: Vec<Lazy>,
    permutations: Vec<Vec<(String, String)>>,
    perms: OnceLock<Rt<Vec<Perm>>>,
}

/// Receives an interned value a handle names, depth first, as a counterexample trace decodes
/// it ([`CompiledArena::try_visit`])
pub trait Visit<'a> {
    fn int(&mut self, v: i64);
    fn boolean(&mut self, v: bool);
    fn string(&mut self, s: &'a str);
    fn model_value(&mut self, name: &'a str);
    /// Starts a compound value; a function's members follow as key, then value
    fn open(&mut self, k: Kind);
    /// Names the record field whose value follows
    fn field(&mut self, name: &'a str);
    /// Ends the innermost compound value
    fn close(&mut self);
}

/// The kind of a compound value [`Visit::open`] starts
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Set,
    Seq,
    Rec,
    Fun,
}

impl CompiledArena {
    /// The arena `seed` describes, seeded the first time it is reached
    pub fn new(seed: Seed) -> CompiledArena {
        Self::with_config(seed, ArenaConfig::default())
    }

    /// Build with an explicit table layout, including a smaller capacity for bounded runs
    pub fn with_config(seed: Seed, config: ArenaConfig) -> Self {
        Self {
            model: gm::Model::new(seed.order, seed.steps, seed.strs, config),
            lazies: seed.lazies,
            permutations: seed.perms,
            perms: OnceLock::new(),
        }
    }

    /// The arena, seeded the first time it is reached
    #[inline]
    pub fn get(&self) -> &InternArena {
        self.model.get()
    }

    /// The arena's contents for another run of the model, refused where the arena never held
    /// the seed or could not answer an operation
    pub fn checkpoint(&self) -> Result<Snapshot, CheckpointError> {
        self.model.checkpoint()
    }

    /// What the run's arena holds, or none before it is seeded
    pub fn occupancy(&self) -> Option<RunOccupancy> {
        self.model.occupancy()
    }

    /// Restore a checkpoint only if it extends this model's seed and layout
    pub fn try_install(&self, bytes: &[u8]) -> Result<(), RestoreError> {
        self.model.install(bytes)
    }

    /// The generated Rust runner's string error boundary
    pub fn install(&self, bytes: &[u8]) -> Result<(), String> {
        self.try_install(bytes).map_err(|e| e.to_string())
    }

    /// Seed on the first check after recovery and report any unanswered operation
    pub fn unanswered(&self) -> Option<&Unanswered> {
        self.get().unanswered()
    }

    fn perms(&self) -> Option<&[Perm]> {
        self.perms
            .get_or_init(|| {
                let a = self.get();
                self.permutations
                    .iter()
                    .map(|p| {
                        let pairs: Vec<(&str, &str)> =
                            p.iter().map(|(x, y)| (x.as_str(), y.as_str())).collect();
                        gm::perm_named(a, &pairs)
                    })
                    .collect()
            })
            .as_deref()
            .inspect_err(|e| self.get().note(e))
            .ok()
    }

    pub fn boolean(&self, b: bool) -> u32 {
        gm::boolean(self.get(), b)
    }

    pub fn int(&self, i: i64) -> (u32, bool) {
        gm::int(self.get(), i)
    }

    pub fn interval(&self, lo: i64, hi: i64) -> (u32, bool) {
        gm::interval(self.get(), lo, hi)
    }

    pub fn get_int(&self, x: u32) -> (i64, bool) {
        tlc_int(gm::get_int(self.get(), x))
    }

    pub fn get_bool(&self, x: u32) -> (bool, bool) {
        gm::get_bool(self.get(), x)
    }

    /// Test the counts of a function without converting its range to a set
    pub fn is_a_bag(&self, x: u32) -> (bool, bool) {
        gm::is_a_bag(self.get(), x)
    }

    pub fn eq(&self, x: u32, y: u32, held: u32) -> (bool, bool) {
        gm::eq(self.get(), x, y, held)
    }

    pub fn mem(&self, x: u32, s: u32, held: u32) -> (bool, bool) {
        gm::mem(self.get(), x, s, held)
    }

    pub fn union(&self, x: u32, y: u32, held: u32) -> (u32, bool) {
        gm::union(self.get(), x, y, held)
    }

    pub fn inter(&self, x: u32, y: u32, held: u32) -> (u32, bool) {
        gm::inter(self.get(), x, y, held)
    }

    pub fn diff(&self, x: u32, y: u32, held: u32) -> (u32, bool) {
        gm::diff(self.get(), x, y, held)
    }

    pub fn subseteq(&self, x: u32, y: u32, held: u32) -> (bool, bool) {
        gm::subseteq(self.get(), x, y, held)
    }

    pub fn is_injective(&self, f: u32, held: u32) -> (bool, bool) {
        gm::is_injective(self.get(), f, held)
    }

    pub fn card(&self, s: u32) -> (i64, bool) {
        tlc_int(gm::card(self.get(), s))
    }

    pub fn big_union(&self, s: u32, held: u32) -> (u32, bool) {
        gm::big_union(self.get(), s, held)
    }

    pub fn powerset(&self, s: u32) -> (u32, bool) {
        gm::powerset(self.get(), s)
    }

    pub fn unlisted(&self, part: u32) -> (u32, bool) {
        gm::unlisted(self.get(), part)
    }

    pub fn len(&self, s: u32) -> (i64, bool) {
        tlc_int(gm::len(self.get(), s))
    }

    pub fn head(&self, s: u32) -> (u32, bool) {
        gm::head(self.get(), s)
    }

    pub fn tail(&self, s: u32) -> (u32, bool) {
        gm::tail(self.get(), s)
    }

    pub fn append(&self, s: u32, x: u32) -> (u32, bool) {
        gm::append(self.get(), s, x)
    }

    pub fn concat(&self, s: u32, t: u32) -> (u32, bool) {
        gm::concat(self.get(), s, t)
    }

    pub fn subseq(&self, s: u32, m: i64, n: i64) -> (u32, bool) {
        gm::subseq(self.get(), s, m, n)
    }

    /// Whether `x` is a tuple of exactly `n` elements; a length past `usize` is none
    pub fn is_tuple(&self, x: u32, n: u64) -> bool {
        usize::try_from(n).is_ok_and(|n| gm::is_tuple(self.get(), x, n))
    }

    pub fn apply(&self, f: u32, x: u32, held: u32) -> (u32, bool) {
        gm::apply(self.get(), f, x, held)
    }

    pub fn field(&self, r: u32, name: u32) -> (u32, bool) {
        gm::field(self.get(), r, name)
    }

    pub fn except(&self, f: u32, x: u32, v: u32, held: u32) -> (u32, bool) {
        gm::except(self.get(), f, x, v, held)
    }

    pub fn range(&self, f: u32, held: u32) -> (u32, bool) {
        gm::range(self.get(), f, held)
    }

    pub fn domain(&self, f: u32) -> (u32, bool) {
        gm::domain(self.get(), f)
    }

    pub fn func_merge(&self, f: u32, g: u32, held: u32) -> (u32, bool) {
        gm::func_merge(self.get(), f, g, held)
    }

    pub fn single(&self, x: u32, v: u32) -> (u32, bool) {
        gm::single(self.get(), x, v)
    }

    fn entry<'a, T>(&self, table: &'a [T], name: &str, k: u32) -> Option<&'a T> {
        let item = table.get(k as usize);
        if item.is_none() {
            self.get()
                .note(&Decline::Layout(format!("unknown {name} index {k}")).into());
        }
        item
    }

    /// `x \in L` for the lazily tested set `k`
    pub fn mem_lazy(&self, x: u32, k: u32) -> (bool, bool) {
        self.entry(&self.lazies, "lazy set", k)
            .map_or((false, false), |l| gm::mem_lazy(self.get(), x, l))
    }

    /// `s \subseteq L` for the lazily tested set `k`
    pub fn subseteq_lazy(&self, s: u32, k: u32) -> (bool, bool) {
        self.entry(&self.lazies, "lazy set", k)
            .map_or((false, false), |l| gm::subseteq_lazy(self.get(), s, l))
    }

    /// `x` under permutation `k` of the SYMMETRY group
    pub fn permute(&self, x: u32, k: u32) -> u32 {
        self.perms()
            .and_then(|ps| self.entry(ps, "permutation", k))
            .map_or(FAILED, |p| gm::permute(self.get(), x, p))
    }

    /// Whether every image of `x` under the SYMMETRY group compares ([`gm::orbit_ok`])
    pub fn orbit_ok(&self, x: u32) -> (bool, bool) {
        self.perms()
            .map_or((false, false), |ps| gm::orbit_ok(self.get(), x, ps))
    }

    pub fn sym_less(&self, x: u32, y: u32) -> bool {
        gm::sym_less(self.get(), x, y)
    }

    /// A set's members in TLC's order, as the slice `(s, len)`
    pub fn members(&self, s: u32) -> ((u32, u64), bool) {
        slice(s, gm::members(self.get(), s))
    }

    /// A sequence's elements, head first, as the slice `(s, len)`
    pub fn elems(&self, s: u32) -> ((u32, u64), bool) {
        slice(s, gm::elems(self.get(), s))
    }

    /// Member or element `i` of the set or sequence `s` a slice names, [`FAILED`] past its
    /// end or for a value of another kind, neither of which a loop over the slice reaches
    pub fn at(&self, s: u32, i: u64) -> u32 {
        let xs = match gm::lookup(self.get(), s) {
            Some(ArenaVal::Set(xs) | ArenaVal::Seq(xs)) => xs,
            _ => return FAILED,
        };
        usize::try_from(i)
            .ok()
            .and_then(|i| xs.get(i))
            .map_or(FAILED, |x| x.raw())
    }

    /// A new buffer for a literal's parts, named by a token the calling thread owns until a
    /// `*_of_vec` call consumes it
    pub fn vec_new(&self) -> u64 {
        Bufs::with(Bufs::new_buf)
    }

    /// Adds a handle to buffer `v`
    pub fn vec_push(&self, v: u64, x: u32) {
        Bufs::with(|b| b.buf(v).one.push(x));
    }

    /// Adds a pair to buffer `v`, for a record's (field id, value) or a function's (key, value)
    pub fn vec_push2(&self, v: u64, x: u32, y: u32) {
        Bufs::with(|b| b.buf(v).two.push((x, y)));
    }

    /// The set of buffer `v`'s handles, consuming it
    pub fn set_of_vec(&self, v: u64, held: u32) -> (u32, bool) {
        Bufs::consume(v, |b| gm::set_of(self.get(), &b.one, held))
    }

    /// The sequence of buffer `v`'s handles, consuming it
    pub fn seq_of_vec(&self, v: u64) -> (u32, bool) {
        Bufs::consume(v, |b| gm::seq_of(self.get(), &b.one))
    }

    /// The record of buffer `v`'s (field id, value) pairs, consuming it
    pub fn rec_of_vec(&self, v: u64) -> (u32, bool) {
        Bufs::consume(v, |b| gm::rec_of(self.get(), &b.two))
    }

    /// The function of buffer `v`'s (key, value) pairs, consuming it
    pub fn fun_of_vec(&self, v: u64, held: u32) -> (u32, bool) {
        Bufs::consume(v, |b| gm::fun_of(self.get(), &b.two, held))
    }

    /// Reject an invalid state handle before sending any part of it to the visitor
    pub fn try_visit<'a>(&'a self, x: u32, v: &mut impl Visit<'a>) -> Rt<()> {
        let a = self.get();
        match gm::get(a, x)? {
            ArenaVal::Bool(b) => v.boolean(*b),
            ArenaVal::Int(i) => v.int(i64::from(*i)),
            ArenaVal::Str(s) => v.string(gm::str_of(a, *s)),
            ArenaVal::Model(m) => v.model_value(gm::model_name(a, *m)),
            ArenaVal::Set(xs) | ArenaVal::Unsorted(xs) => self.visit_all(Kind::Set, xs, v)?,
            ArenaVal::Seq(xs) => self.visit_all(Kind::Seq, xs, v)?,
            ArenaVal::Record(fs) => {
                let record = a.prints_as_record(fs);
                v.open(if record { Kind::Rec } else { Kind::Fun });
                for (n, x) in fs.iter() {
                    let key = gm::str_of(a, *n);
                    if record {
                        v.field(key);
                    } else {
                        v.string(key);
                    }
                    self.try_visit(x.raw(), v)?;
                }
                v.close();
            }
            ArenaVal::Func(kv) => {
                v.open(Kind::Fun);
                for (k, x) in kv.iter() {
                    self.try_visit(k.raw(), v)?;
                    self.try_visit(x.raw(), v)?;
                }
                v.close();
            }
        }
        Ok(())
    }

    fn visit_all<'a>(&'a self, k: Kind, xs: &[Handle], v: &mut impl Visit<'a>) -> Rt<()> {
        v.open(k);
        for x in xs {
            self.try_visit(x.raw(), v)?;
        }
        v.close();
        Ok(())
    }
}

/// An integer result as one of TLC's 32-bit integers: a count past them (a set of 2^31
/// members, which no arena holds) fails
fn tlc_int((v, ok): (i64, bool)) -> (i64, bool) {
    match i32::try_from(v) {
        Ok(_) => (v, ok),
        Err(_) => (0, false),
    }
}

/// A slice of value `s` with its length, failing for a length past `u32`, which no arena holds
fn slice(s: u32, (xs, ok): (&[u32], bool)) -> ((u32, u64), bool) {
    match u32::try_from(xs.len()) {
        Ok(n) => ((s, u64::from(n)), ok),
        Err(_) => ((s, 0), false),
    }
}

/// One literal's handles, or its pairs for a record or function
#[derive(Default)]
struct Buf {
    one: Vec<u32>,
    two: Vec<(u32, u32)>,
}

/// The calling thread's buffers, by token, and the tokens free for reuse
#[derive(Default)]
struct Bufs {
    bufs: Vec<Buf>,
    free: Vec<usize>,
}

thread_local! {
    static BUFS: RefCell<Bufs> = RefCell::new(Bufs::default());
}

impl Bufs {
    fn with<T>(f: impl FnOnce(&mut Bufs) -> T) -> T {
        BUFS.with(|b| f(&mut b.borrow_mut()))
    }

    /// Buffer `v`
    ///
    /// # Panics
    ///
    /// On a token this thread's `vec_new` never gave, which compiled code never passes
    fn buf(&mut self, v: u64) -> &mut Buf {
        &mut self.bufs[v as usize]
    }

    fn new_buf(&mut self) -> u64 {
        let k = match self.free.pop() {
            Some(k) => k,
            None => {
                self.bufs.push(Buf::default());
                self.bufs.len() - 1
            }
        };
        k as u64
    }

    /// Builds a value from buffer `k` and frees it, keeping its storage for the next literal;
    /// the arena call runs with the buffers released, so it may not reenter them
    fn consume<T>(k: u64, f: impl FnOnce(&Buf) -> T) -> T {
        let k = k as usize;
        let buf = Bufs::with(|b| std::mem::take(&mut b.bufs[k]));
        let r = f(&buf);
        let Buf { mut one, mut two } = buf;
        one.clear();
        two.clear();
        Bufs::with(|b| {
            b.bufs[k] = Buf { one, two };
            b.free.push(k);
        });
        r
    }
}

/// Define the checked handle reader for a trace value type. Standalone models
/// borrow names from their static arena, while embedded runners own the text
#[macro_export]
macro_rules! arena_reader {
    ($name:ident, $val:ident, $life:lifetime, $text:expr) => {
        fn $name(a: &$life $crate::InternArena, id: u32) -> $crate::Rt<$val> {
            use $crate::{ArenaVal, Handle, Rt, gm};
            let each = |xs: &[Handle]| xs.iter().map(|x| $name(a, x.raw())).collect::<Rt<_>>();
            Ok(match gm::get(a, id)? {
                ArenaVal::Bool(b) => $val::Bool(*b),
                ArenaVal::Int(i) => $val::Int(i64::from(*i)),
                ArenaVal::Str(s) => $val::Str(($text)(gm::str_of(a, *s))),
                ArenaVal::Model(m) => $val::Model(($text)(gm::model_name(a, *m))),
                ArenaVal::Set(xs) | ArenaVal::Unsorted(xs) => $val::Set(each(xs)?),
                ArenaVal::Seq(xs) => $val::Seq(each(xs)?),
                ArenaVal::Record(fs) if !a.prints_as_record(fs) => $val::Fun(
                    fs.iter().map(|(n,x)| Ok(($val::Str(($text)(gm::str_of(a,*n))), $name(a,x.raw())?))).collect::<Rt<_>>()?
                ),
                ArenaVal::Record(fs) => $val::Rec(
                    fs.iter().map(|(n,x)| Ok((($text)(gm::str_of(a,*n)), $name(a,x.raw())?))).collect::<Rt<_>>()?
                ),
                ArenaVal::Func(kv) => $val::Fun(
                    kv.iter().map(|(k,x)| Ok(($name(a,k.raw())?, $name(a,x.raw())?))).collect::<Rt<_>>()?
                ),
            })
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every class TLC may hold an operand in
    const ANY: u32 = warpspec_value::canon::Held::ANY.bits();

    #[derive(Default)]
    struct Text(String);

    impl Visit<'_> for Text {
        fn int(&mut self, v: i64) {
            self.0 += &format!("{v} ");
        }
        fn boolean(&mut self, v: bool) {
            self.0 += &format!("{v} ");
        }
        fn string(&mut self, s: &str) {
            self.0 += &format!("{s:?} ");
        }
        fn model_value(&mut self, name: &str) {
            self.0 += &format!("{name} ");
        }
        fn open(&mut self, k: Kind) {
            self.0 += &format!("{k:?}( ");
        }
        fn field(&mut self, name: &str) {
            self.0 += &format!("{name}= ");
        }
        fn close(&mut self) {
            self.0 += ") ";
        }
    }

    #[test]
    fn literals_slices_and_failures_follow_the_compiled_protocol() {
        let a = CompiledArena::new(Seed::default());
        let one = a.int(1).0;
        let two = a.int(2).0;
        let v = a.vec_new();
        a.vec_push(v, two);
        a.vec_push(v, one);
        a.vec_push(v, two);
        let (s, ok) = a.set_of_vec(v, ANY);
        assert!(ok);
        assert_eq!(a.members(s), ((s, 2), true));
        assert_eq!([a.at(s, 0), a.at(s, 1), a.at(s, 2)], [one, two, FAILED]);
        assert_eq!(a.card(s), (2, true));
        // the buffer's token is free again, and the next literal starts empty
        let w = a.vec_new();
        assert_eq!(w, v);
        let (empty, ok) = a.seq_of_vec(w);
        assert!(ok);
        assert_eq!(a.len(empty), (0, true));

        // a failed operation gives the failed handle, never FALSE, and its slice is empty
        let (failed, ok) = a.head(empty);
        assert_eq!((failed, ok), (FAILED, false));
        assert_ne!(failed, a.boolean(false));
        assert_eq!(a.members(failed), ((FAILED, 0), false));
        assert_eq!(a.at(failed, 0), FAILED);
        assert_eq!(a.get_bool(failed), (false, false));
        assert!(!a.is_tuple(failed, 0));
        assert!(a.unanswered().is_none());

        let mut t = Text::default();
        a.try_visit(s, &mut t).unwrap();
        assert_eq!(t.0, "Set( 1 2 ) ");
    }

    #[test]
    fn a_count_past_tlcs_integers_fails() {
        assert_eq!(tlc_int((i64::from(i32::MAX) + 1, true)), (0, false));
        assert_eq!(tlc_int((-5, true)), (-5, true));
    }

    #[test]
    fn a_compiled_set_records_an_unknown_name_comparison() {
        use warpspec_value::canon::{Decline, MadeStrings};
        let arena = CompiledArena::new(Seed {
            order: vec!["a".into(), "z".into(), "1".into()],
            ..Seed::default()
        });
        let name = |s| arena.get().intern_str(s).unwrap().raw();
        let (a, z, one) = (name("a"), name("z"), name("1"));
        assert_eq!(arena.get().made_strings(), MadeStrings::None);
        let (a1, ok) = arena.concat(a, one);
        assert!(ok);
        assert_eq!(arena.get().made_strings(), MadeStrings::Some);
        let make_set = |x, y| {
            let v = arena.vec_new();
            arena.vec_push(v, x);
            arena.vec_push(v, y);
            assert!(arena.set_of_vec(v, ANY).1);
        };
        make_set(a1, a1);
        make_set(a1, z);
        assert_eq!(arena.unanswered(), None);
        let (z1, ok) = arena.concat(z, one);
        assert!(ok);
        make_set(a1, z1);
        assert!(matches!(
            arena.unanswered(),
            Some(Unanswered::Declined(Decline::NameOrder(_)))
        ));
    }

    #[test]
    fn seeded_names_and_functions_keep_their_canonical_order() {
        use crate::NameOrder;
        use gm::SeedOp;

        let source = InternArena::new().with_order(NameOrder::new(["z", "a"]));
        let mut ops = vec![];
        let mut step = |op| {
            let id = gm::seed_op(&source, &op).unwrap();
            ops.push((op, id));
            id
        };
        let a = step(SeedOp::Str("a".into()));
        let z = step(SeedOp::Str("z".into()));
        let names = step(SeedOp::Set(vec![a, z, a]));
        let field = step(SeedOp::Field("z".into()));
        let record = step(SeedOp::Rec(vec![(field, names)]));
        let (steps, strs) = gm::encode_seed(&ops);
        let arena = CompiledArena::new(Seed {
            order: vec!["z".into(), "a".into()],
            steps,
            strs,
            ..Seed::default()
        });
        let v = arena.vec_new();
        arena.vec_push(v, z);
        arena.vec_push(v, a);
        assert_eq!(arena.set_of_vec(v, ANY), (names, true));
        assert_eq!([arena.at(names, 0), arena.at(names, 1)], [z, a]);
        assert_eq!(arena.single(z, names), (record, true));
        assert_eq!(arena.field(record, field), (names, true));
        assert_eq!(arena.get().len(), source.len());
    }

    /// The compiler knows which classes the program builds, and so the order of keys whose
    /// comparison depends on them. The arena takes the constant as the compiler lists it
    #[test]
    fn a_seed_keeps_constants_as_the_program_lists_them() {
        use gm::SeedOp;

        let source = InternArena::new();
        let mut ops = vec![];
        let mut step = |op| {
            let id = gm::seed_op(&source, &op).unwrap();
            ops.push((op, id));
            id
        };
        let one = step(SeedOp::Int(1));
        let text = step(SeedOp::Str("a".into()));
        let empty = step(SeedOp::Seq(vec![]));
        let field = step(SeedOp::Field("a".into()));
        let record = step(SeedOp::Rec(vec![(field, one)]));
        assert!(
            source
                .intern_func(vec![
                    (gm::h(empty), gm::h(one)),
                    (gm::h(record), gm::h(one))
                ])
                .is_err()
        );
        let graph = step(SeedOp::Func(vec![(empty, one), (record, one)]));
        let listed = step(SeedOp::Set(vec![empty, record]));
        let unsorted = step(SeedOp::Unsorted(vec![one, text]));
        let (steps, strs) = gm::encode_seed(&ops);
        let arena = CompiledArena::new(Seed {
            steps,
            strs,
            ..Seed::default()
        });
        assert_eq!(arena.unanswered(), None);
        for id in [graph, listed, unsorted] {
            assert_eq!(arena.get().decode(gm::h(id)), source.decode(gm::h(id)));
        }
        // keys out of order, or that TLC never sorts, are still refused
        for keys in [[record, empty], [one, text]] {
            let graph = SeedOp::Func(keys.map(|k| (k, one)).to_vec());
            assert!(gm::seed_op(&source, &graph).is_err());
        }
        assert!(gm::seed_op(&source, &SeedOp::Unsorted(vec![one])).is_err());
    }

    #[test]
    fn exhaustion_never_aliases_a_value_or_loses_the_first_stop() {
        use crate::{ResourceStop, RtError};
        let layout = ArenaConfig {
            shard_bits: 0,
            shard_capacity: 5,
        };
        let a = CompiledArena::with_config(Seed::default(), layout);
        let (one, ok) = a.int(1);
        assert!(ok);
        assert_eq!(one, 4);
        let full = ResourceStop::Capacity {
            table: "intern arena's value",
        };
        assert_eq!(a.get().intern_int(2), Err(RtError::Stop(full.clone())));
        assert_eq!(a.int(2), (FAILED, false));
        assert_eq!(a.eq(FAILED, FAILED, ANY), (false, false));
        assert_eq!(a.append(a.get().empty_seq().raw(), FAILED), (FAILED, false));
        assert_eq!(a.int(1), (one, true));
        assert_eq!(a.get().len(), 5);
        assert_eq!(a.orbit_ok(FAILED), (false, false));
        assert_eq!(a.permute(FAILED, 0), FAILED);
        assert_eq!(a.unanswered(), Some(&Unanswered::Stopped(full.clone())));

        let seed = Seed {
            steps: vec![1, 4, 1, 1, 5, 2],
            ..Seed::default()
        };
        let stopped = CompiledArena::with_config(seed, layout);
        assert_eq!(stopped.int(1), (FAILED, false));
        assert_eq!(stopped.boolean(false), FAILED);
        assert_eq!(stopped.interval(1, 0), (FAILED, false));
        assert_eq!(stopped.unanswered(), Some(&Unanswered::Stopped(full)));
    }

    #[test]
    fn failed_seed_cannot_construct_booleans() {
        use crate::{DynVal, ResourceStop, RtError};
        use warpspec_value::canon::Build;

        let model = CompiledArena::with_config(
            Seed::default(),
            ArenaConfig {
                shard_bits: 0,
                shard_capacity: 3,
            },
        );
        let arena = model.get();
        let full = ResourceStop::Capacity {
            table: "intern arena's value",
        };
        for b in [false, true] {
            assert_eq!(arena.intern_bool(b), Err(RtError::Stop(full.clone())));
            assert_eq!(arena.make_bool(b), Err(full.clone()));
            assert_eq!(
                gm::seed_op(arena, &gm::SeedOp::Bool(b)),
                Err(RtError::Stop(full.clone()))
            );
            assert_eq!(
                arena.intern(&DynVal::Bool(b)),
                Err(RtError::Stop(full.clone()))
            );
        }
        assert_eq!(model.unanswered(), Some(&Unanswered::Stopped(full)));
    }

    #[test]
    fn unregistered_permutation_image_stops_before_comparison() {
        use crate::{Decline, ModelId, Perm};

        let model = CompiledArena::new(Seed::default());
        let a = model.get();
        let x = a.intern_model_named("x").unwrap();
        let id = a.model_id("x").unwrap();
        let missing = ModelId::from_raw(1);
        let swap = Perm::new(&[(id, missing), (missing, id)]).unwrap();
        assert_eq!(
            gm::orbit_ok(a, x.raw(), &[Perm::identity(), swap]),
            (false, false)
        );
        assert!(matches!(
            model.unanswered(),
            Some(Unanswered::Declined(Decline::Layout(_)))
        ));
    }

    #[test]
    fn missing_compiled_entries_decline_the_layout() {
        let arena = || CompiledArena::new(Seed::default());
        let declined = |a: &CompiledArena| {
            assert!(matches!(
                a.unanswered(),
                Some(Unanswered::Declined(Decline::Layout(_)))
            ));
        };
        let a = arena();
        assert_eq!(a.mem_lazy(a.boolean(true), 0), (false, false));
        declined(&a);
        let a = arena();
        assert_eq!(
            a.subseteq_lazy(a.get().empty_set().raw(), 0),
            (false, false)
        );
        declined(&a);
        let a = arena();
        assert_eq!(a.permute(a.boolean(false), 0), FAILED);
        declined(&a);
    }

    #[test]
    fn symmetry_rejects_a_failed_state_handle() {
        let arena = || {
            CompiledArena::new(Seed {
                perms: vec![vec![]],
                ..Seed::default()
            })
        };
        let bad = Unanswered::InvalidHandle(Handle::FAILED);
        let a = arena();
        assert_eq!(a.orbit_ok(FAILED), (false, false));
        assert_eq!(a.unanswered(), Some(&bad));
        let a = arena();
        assert_eq!(a.permute(FAILED, 0), FAILED);
        assert_eq!(a.unanswered(), Some(&bad));
    }

    #[test]
    fn bad_operands_never_reach_a_visitor_or_an_operator_shortcut() {
        use crate::{Perm, RtError};
        for raw in [FAILED, FAILED - 1, 0xbad0_0000] {
            let a = CompiledArena::new(Seed {
                lazies: vec![Lazy::Any],
                perms: vec![vec![]],
                ..Seed::default()
            });
            let h = Handle::from_raw(raw);
            let bad = RtError::InvalidHandle(h);
            let mut t = Text::default();
            assert_eq!(a.try_visit(raw, &mut t), Err(bad.clone()));
            assert_eq!(t.0, "");
            assert_eq!(a.unanswered(), Some(&Unanswered::InvalidHandle(h)));
            assert_eq!(a.eq(raw, raw, ANY), (false, false));
            assert_eq!(a.mem_lazy(raw, 0), (false, false));
            assert_eq!(a.orbit_ok(raw), (false, false));
            assert_eq!(a.permute(raw, 0), FAILED);
            assert_eq!(a.at(raw, 0), FAILED);
            let arena = a.get();
            let empty = arena.empty_set();
            assert_eq!(arena.rt_eq(h, h), Err(bad.clone()));
            assert_eq!(arena.rt_cmp(h, h), Err(bad.clone()));
            assert_eq!(arena.rt_mem(h, empty), Err(bad.clone()));
            assert_eq!(
                arena.rt_except(arena.empty_seq(), empty, h),
                Err(bad.clone())
            );
            assert_eq!(
                arena.rt_permute_handle(h, &Perm::identity()),
                Err(bad.clone())
            );
            assert_eq!(
                arena.intern_set(vec![empty, arena.intern_bool(true).unwrap(), h]),
                Err(bad)
            );
            assert!(!a.sym_less(raw, raw));
            assert_eq!(a.unanswered(), Some(&Unanswered::InvalidHandle(h)));
        }
    }

    #[test]
    fn compiled_restore_requires_the_exact_seed_and_shard_layout() {
        let config = ArenaConfig {
            shard_bits: 0,
            shard_capacity: 16,
        };
        let seed = Seed {
            order: vec!["unused".into()],
            steps: vec![1, 4, 7],
            ..Seed::default()
        };
        let source = CompiledArena::with_config(seed.clone(), config);
        assert_eq!(source.int(8), (5, true));
        let bytes = source.checkpoint().unwrap().to_bytes();
        for wrong in [
            Seed {
                steps: vec![1, 4, 8],
                ..seed.clone()
            },
            Seed {
                steps: vec![1, 4, 7, 1, 5, 8],
                ..seed.clone()
            },
            Seed {
                order: vec!["other".into()],
                ..seed.clone()
            },
            Seed::default(),
        ] {
            let other = CompiledArena::with_config(wrong, config);
            assert_eq!(
                other.try_install(&bytes),
                Err(RestoreError::IdentityMismatch)
            );
        }
        let target = CompiledArena::with_config(seed, config);
        let (raw, name) = (
            crate::InternArena::with_config(config),
            crate::NameOrder::default(),
        );
        assert_eq!(
            target.try_install(&raw.export_arena().to_bytes()),
            Err(RestoreError::IdentityMismatch)
        );
        assert!(InternArena::import_arena(&Snapshot::from_bytes(&bytes).unwrap(), name).is_err());
        let mut altered = Snapshot::from_bytes(&bytes).unwrap();
        altered.config.shard_capacity += 1;
        assert_eq!(
            target.try_install(&altered.to_bytes()),
            Err(RestoreError::IdentityMismatch)
        );
        altered.config = config;
        altered.vals[0].swap(4, 5);
        assert_eq!(
            target.try_install(&altered.to_bytes()),
            Err(RestoreError::IdentityMismatch)
        );
        altered.vals[0].swap(4, 5);
        for h in [Handle::FAILED, Handle::from_raw(99)] {
            altered.vals[0][5] = ArenaVal::Seq(vec![h].into());
            assert!(matches!(
                target.try_install(&altered.to_bytes()),
                Err(RestoreError::Invalid(_))
            ));
        }
        target.try_install(&bytes).unwrap();
        assert_eq!(target.checkpoint().unwrap().to_bytes(), bytes);
        assert_eq!(target.get_int(5), (8, true));
        assert_eq!(target.try_install(&bytes), Err(RestoreError::InUse));
    }
}
