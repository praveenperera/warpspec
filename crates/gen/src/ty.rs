//! Types of state variables and their packed layout
//!
//! A type comes from the set a TypeOK-style invariant puts the variable in, evaluated
//! with the cfg's constants. Integer and sequence bounds the type leaves open come
//! from CONSTRAINT conjuncts (a value past them is constrained, so it is generated but
//! not explored) or from invariant conjuncts. Every explored state is inside an
//! invariant's integer bounds, so they are widened to what one step of Next reaches
//! past them, and a successor there is encoded and reported as violating the invariant
//! (see `Edge::Invariant`); a sequence longer than an invariant's length bound cannot be
//! encoded and is reported as overflow. Every scalar becomes a leaf of a fixed bit
//! width, and leaves are packed into u64 words first-fit-decreasing, never straddling a
//! word. A sequence wider than a word, up to `MAX_SEQ_WORDS` words, is held in generated
//! code as a u128 (two words) or a `[u64; n]` and stored as one leaf per word: every word
//! but the last fills a word of the state, and the rest is placed like any leaf

use crate::univ::Staged;
use crate::univ::{IntRoom, Lazy, R, Univ, Value};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// How a generation types a leaf whose values are many records and untyped model values,
/// such as `NULL`: as a variant record, which takes fewer of the operations an enum does but
/// does not unroll them per value, or as that enum
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Nullable {
    /// A variant record where one fits, none typed yet
    #[default]
    Variant,
    /// A variant record, at least one leaf typed so
    Used,
    /// An enum, as a generation with variant records failed
    Enum,
}

/// The most tuples of different lengths typed as an enum rather than packed sequences
const MAX_SEQ_ENUM: usize = 64;

#[derive(Clone, Copy)]
enum MemberUse {
    SparseKey,
    Quantifier,
}

/// Whether a shape of a `Ty::Var` is a model value the record may be instead, rather than a
/// set of field names
pub fn is_atom_shape(shape: &Value) -> bool {
    !matches!(shape, Value::Set(_))
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    /// `lo_e` / `hi_e`: where each bound came from, which decides what crossing it means
    Int {
        lo: Option<i64>,
        hi: Option<i64>,
        lo_e: Edge,
        hi_e: Edge,
    },
    Bool,
    /// one of a finite set of constants, stored as its index
    Enum(Rc<Univ>),
    Rec(Vec<(String, Ty)>),
    /// a function with a constant domain, one type per argument so bounds can differ
    Fun(Vec<(Value, Ty)>),
    /// a subset of a finite universe, as a bitset
    Set(Rc<Univ>),
    /// a subset of a universe too wide for a bitset (over `MAX_SET_BITS` values, or infinite
    /// in its integers, which `close` gives bits): at most `cap` members, each packed as
    /// `elem` and stored as its order key (`key_segments`), sorted ascending in the first
    /// slots with the rest zero, so equal sets pack the same, then the member count
    Sparse {
        elem: Box<Ty>,
        cap: Option<usize>,
    },
    /// a sequence of at most `cap` elements, packed as a length then the elements, head first
    Seq {
        elem: Box<Ty>,
        cap: Option<usize>,
        cap_c: bool,
    },
    /// a record whose fields differ between values, such as one of several message kinds:
    /// packed as the index of its field set in `shapes` (each a set of field names), then
    /// every field any shape has, sorted, a field the value lacks packed as zero bits. A
    /// shape that is no set is an untyped model value the leaf may hold instead of a record,
    /// such as `NULL`, which has no fields (see [`is_atom_shape`])
    Var {
        shapes: Rc<Univ>,
        fields: Vec<(String, Ty)>,
    },
    /// a function whose domain varies between values, such as a bag or a zero-based sequence:
    /// packed as its domain, a bitset over the finite universe `keys`, then one value per key
    /// in universe order. A key outside the domain packs as zero bits, so equal functions
    /// pack equally
    Map {
        keys: Rc<Univ>,
        val: Box<Ty>,
    },
    /// any value, as a 32-bit handle into the model's interned arena (`warpspec_intern::gm`):
    /// a variable whose values have no packed shape, such as a set over too many values to
    /// list or records whose fields have no small range. The model then runs on the CPU only
    Dyn,
}

/// Where an integer bound came from, which decides what a value past it means
#[derive(Clone, Debug)]
pub enum Edge {
    /// The encoding's own limit, from Init's values or `--int-bits` slack: a value past it
    /// stops the run as an overflow
    Encoding,
    /// A CONSTRAINT: a state past it is generated but not explored
    Constraint,
    /// A bound taken from Init's values for a leaf no invariant types: crossing it stops the
    /// run as an overflow, as `Encoding` does, but a successor staged to store a value of
    /// another kind files that value under `leaf` (`ctx::Feedback::widen`), and the next round types
    /// the leaf again from it (see `Ty::infer`). With `reopen`, which an explicit `--int-bits`
    /// sets, a value staged to fall below the lower bound is filed the same way; it is off by
    /// default because interval analysis cannot see guards such as `t & d = d` that keep a
    /// difference in range, and widening every such leaf would cost bits and error checks
    Inferred { leaf: Rc<str>, reopen: bool },
    /// The `--int-bits` room `Ty::infer` gives each side of Init's values for a leaf Next steps
    /// below them: crossing it stops the run as an overflow
    Slack,
    /// A conjunct of an INVARIANT, a TypeOK set or an inequality, so every explored state is
    /// inside it. A successor past it violates that invariant, which TLC reports, so the
    /// encoding is widened past it to what one step of Next reaches (see `widen`). The string
    /// names the leaf that requests to widen it are filed under (`stage::REACH`)
    Invariant(Rc<str>),
}

impl Edge {
    pub fn is_constraint(&self) -> bool {
        matches!(self, Edge::Constraint)
    }

    /// Whether the bound is only a guess from Init's values, which any CONSTRAINT or invariant
    /// bound replaces, looser or not
    pub fn is_guess(&self) -> bool {
        matches!(self, Edge::Inferred { .. } | Edge::Slack)
    }
}

/// Edges compare by what crossing them does to a run, as types compare by what they store and
/// mean: a CONSTRAINT edge prunes, while crossing either other edge stops the run, so types
/// that differ only in the leaf an invariant edge names, or in whether a bound came from the
/// encoding or an invariant, store and check values alike
impl PartialEq for Edge {
    fn eq(&self, o: &Self) -> bool {
        self.is_constraint() == o.is_constraint()
    }
}

/// How far one step of Next was staged to reach past one side of an invariant bound
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Past {
    /// to this value
    To(i64),
    /// to a value whose bounds staging does not know
    Unknown,
}

impl Past {
    /// The farther of two reaches below a bound
    fn below(self, o: Past) -> Past {
        match (self, o) {
            (Past::To(a), Past::To(b)) => Past::To(a.min(b)),
            _ => Past::Unknown,
        }
    }

    /// The farther of two reaches above a bound
    fn above(self, o: Past) -> Past {
        match (self, o) {
            (Past::To(a), Past::To(b)) => Past::To(a.max(b)),
            _ => Past::Unknown,
        }
    }
}

/// How far one step of Next reaches past one leaf's invariant bounds, by side; None where it
/// stays inside
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Reach {
    pub below: Option<Past>,
    pub above: Option<Past>,
}

impl Reach {
    pub fn join(&mut self, o: Reach) {
        self.below = match (self.below, o.below) {
            (Some(a), Some(b)) => Some(a.below(b)),
            (a, b) => a.or(b),
        };
        self.above = match (self.above, o.above) {
            (Some(a), Some(b)) => Some(a.above(b)),
            (a, b) => a.or(b),
        };
    }
}

/// The length of the first value when it is a nonempty tuple, else 0, so an empty tuple never
/// counts as a fixed-length one
fn first_len(vals: &[Value]) -> usize {
    match vals.first() {
        Some(Value::Seq(x, _)) => x.len(),
        _ => 0,
    }
}

/// Normalizes mixed-length interval-domain sequences inside a TypeOK set (such as
/// `UNION {[1..n -> Vals] : n \in 0..k}` or records holding such a field) to tuple form,
/// returning `(members, changed)` so `TypeOK` keeps its exact forms unless a spec stores
/// runtime tuples (`<<>>`/`Append`/`SubSeq`) into that variable
fn typeok_tuple_seqs(xs: Vec<Value>) -> (Vec<Value>, bool) {
    let is_mixed_seq_slice = |vs: &[Value]| {
        !vs.is_empty()
            && vs.iter().all(|x| matches!(x, Value::Seq(_, _)))
            && vs.iter().any(
                |x| !matches!(x, Value::Seq(t, _) if !t.is_empty() && t.len() == first_len(vs)),
            )
    };
    let is_non_tuple_seq = |v: &Value| {
        matches!(
            v,
            Value::Seq(
                _,
                warpspec_tlc_value::Dom::Interval | warpspec_tlc_value::Dom::Listed
            )
        )
    };
    let to_tuple = |v: Value| match v {
        Value::Seq(t, warpspec_tlc_value::Dom::Interval | warpspec_tlc_value::Dom::Listed) => {
            Value::tuple_entries(t.to_vec())
        }
        other => other,
    };
    if is_mixed_seq_slice(&xs) {
        let changed = xs.iter().any(is_non_tuple_seq);
        return if changed {
            (xs.into_iter().map(to_tuple).collect(), true)
        } else {
            (xs, false)
        };
    }
    if let Some(Value::Rec(f0, warpspec_tlc_value::RecordForm::Record)) = xs.first() {
        let names: Vec<_> = f0.iter().map(|(n, _)| n.clone()).collect();
        let all_same_rec = xs.iter().all(|x| {
            matches!(
                x,
                Value::Rec(f, warpspec_tlc_value::RecordForm::Record)
                    if f.len() == names.len() && f.iter().zip(&names).all(|((a, _), b)| a == b)
            )
        });
        if all_same_rec {
            let mixed_fields: Vec<bool> = (0..names.len())
                .map(|i| {
                    let col: Vec<Value> = xs
                        .iter()
                        .map(|x| match x {
                            Value::Rec(f, _) => f[i].1.clone(),
                            _ => unreachable!(),
                        })
                        .collect();
                    is_mixed_seq_slice(&col) && col.iter().any(is_non_tuple_seq)
                })
                .collect();
            if mixed_fields.iter().any(|&m| m) {
                return (
                    xs.into_iter()
                        .map(|x| match x {
                            Value::Rec(f, warpspec_tlc_value::RecordForm::Record) => {
                                let fields = f
                                    .iter()
                                    .enumerate()
                                    .map(|(i, (n, v))| {
                                        let v = if mixed_fields[i] {
                                            to_tuple(v.clone())
                                        } else {
                                            v.clone()
                                        };
                                        (n.clone(), v)
                                    })
                                    .collect();
                                Value::record_entries(fields)
                            }
                            _ => unreachable!(),
                        })
                        .collect(),
                    true,
                );
            }
        }
    }
    (xs, false)
}

impl Ty {
    /// Whether this TypeOK type holds a mixed-length sequence universe whose members have
    /// non-tuple (`Interval` or `Listed`) domain forms
    pub(crate) fn has_typeok_non_tuple_seqs(&self) -> bool {
        match self {
            Ty::Enum(u) | Ty::Set(u) => typeok_tuple_seqs(u.list.clone()).1,
            Ty::Rec(fs) => fs.iter().any(|(_, t)| t.has_typeok_non_tuple_seqs()),
            Ty::Fun(kv) => kv.iter().any(|(_, t)| t.has_typeok_non_tuple_seqs()),
            Ty::Var { fields, .. } => fields.iter().any(|(_, t)| t.has_typeok_non_tuple_seqs()),
            Ty::Sparse { elem, .. } | Ty::Seq { elem, .. } => elem.has_typeok_non_tuple_seqs(),
            Ty::Map { val, .. } => val.has_typeok_non_tuple_seqs(),
            Ty::Int { .. } | Ty::Bool | Ty::Dyn => false,
        }
    }

    /// Normalizes mixed-length non-tuple sequence universes inside this TypeOK type to tuple
    /// form while `Univ::code_of` still enforces `same_runtime_identity` on every stored value
    pub(crate) fn normalize_typeok_tuple_seqs(&mut self) {
        match self {
            Ty::Enum(u) | Ty::Set(u) => {
                let (xs, changed) = typeok_tuple_seqs(u.list.clone());
                if changed {
                    *u = Rc::new(Univ::new(xs));
                }
            }
            Ty::Rec(fs) => {
                for (_, t) in fs {
                    t.normalize_typeok_tuple_seqs();
                }
            }
            Ty::Fun(kv) => {
                for (_, t) in kv {
                    t.normalize_typeok_tuple_seqs();
                }
            }
            Ty::Var { fields, .. } => {
                for (_, t) in fields {
                    t.normalize_typeok_tuple_seqs();
                }
            }
            Ty::Sparse { elem, .. } | Ty::Seq { elem, .. } => elem.normalize_typeok_tuple_seqs(),
            Ty::Map { val, .. } => val.normalize_typeok_tuple_seqs(),
            Ty::Int { .. } | Ty::Bool | Ty::Dyn => {}
        }
    }
}

/// The widest bitset a state variable may pack, in elements; a set over a wider universe
/// packs as a `Ty::Sparse` list of its members
pub const MAX_SET_BITS: usize = 4096;

/// The most values a SUBSET's base is listed with; past this, listing it to type its members
/// could exhaust memory, so its type comes from its description
const MAX_LISTED_BASE: u128 = 1 << 20;

/// The most words a packed sequence spans; its elements still fit a word each
pub const MAX_SEQ_WORDS: u32 = 16;

/// The widest packed sequence, in bits
pub const MAX_SEQ_BITS: u32 = 64 * MAX_SEQ_WORDS;

/// The fewest elements an unbounded sequence is encoded with when two words can hold them;
/// below that a sequence holds what one word fits
const MIN_UNBOUNDED_SEQ: usize = 8;

/// The suffix of the path under which a staged Next files that it stores a sequence of a
/// runtime length into a variable Init gives tuples of one length, so the next round types
/// the variable as a sequence
pub const SEQ_TAG: &str = "[seq]";

/// A stored function can have a domain other than 1..n
pub const MAP_TAG: &str = "[map]";

/// Where a value is stored, which bounds how wide a sequence there may grow
#[derive(Clone, Copy, PartialEq, Eq)]
enum Room {
    /// its own leaves, so a sequence may take several words
    Leaves,
    /// inside one leaf, a sequence's element or a variant record's field
    OneWord,
}

/// The longest sequence of `ew`-bit elements, length field included, that `bits` hold
pub fn seq_fit(ew: u32, bits: u32) -> usize {
    (1..=bits as usize)
        .rev()
        .find(|c| u64::from(clog2(*c as u128 + 1)) + *c as u64 * u64::from(ew) <= u64::from(bits))
        .unwrap_or(0)
}

/// The most elements a packed sequence may hold, whatever its elements' width, which matters
/// for zero-width elements, as wider ones meet `MAX_SEQ_BITS` first: it keeps every cap the
/// staging computes in u32, a temporary's cap plus one or two caps summed included, and every
/// cap times element width of a layout that fits, below 2^26
pub const MAX_SEQ_LEN: usize = 1 << 24;

/// The members a sparse set holds when no `Cardinality(v) <= k` bound gives its capacity
pub const DEFAULT_SET_CAP: usize = 16;

/// The most slots one sparse set may have, so its slot loops stay small: a `Cardinality(v) <= 64`
/// bound and the one member a successor may grow past it
pub const MAX_SET_CAP: usize = 65;

/// The error for a type `bits` wide, past any layout
fn too_wide(bits: u64) -> crate::univ::Fault {
    if bits == u64::MAX {
        "a value needs more bits than any state layout holds".into()
    } else {
        format!("a value needs {bits} bits, more than any state layout holds").into()
    }
}

pub fn clog2(n: u128) -> u32 {
    if n <= 1 {
        0
    } else {
        128 - (n - 1).leading_zeros()
    }
}

impl Ty {
    /// Whether a value of this type may hold a sequence, at its top or inside one of its
    /// parts; a universe's constants may be tuples, so an enum or bitset set may
    pub fn holds_seq(&self) -> bool {
        match self {
            Ty::Int { .. } | Ty::Bool => false,
            Ty::Seq { .. } | Ty::Dyn | Ty::Enum(_) | Ty::Set(_) => true,
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => fs.iter().any(|(_, t)| t.holds_seq()),
            Ty::Fun(ps) => ps.iter().any(|(_, t)| t.holds_seq()),
            Ty::Sparse { elem, .. } => elem.holds_seq(),
            Ty::Map { val, .. } => val.holds_seq(),
        }
    }
    pub fn int_range(lo: i64, hi: i64) -> Ty {
        Ty::Int {
            lo: Some(lo),
            hi: Some(hi),
            lo_e: Edge::Encoding,
            hi_e: Edge::Encoding,
        }
    }

    /// Whether this is a sequence too wide for one word, held as a u128 in generated code
    pub fn is_wide(&self) -> bool {
        matches!(self, Ty::Seq { .. }) && self.width().is_ok_and(|w| w > 64)
    }

    /// Packed width in bits. Computed in u64 with checked arithmetic, so a type too wide
    /// for any layout, such as a sequence a `Len(s) <= 2^30` bound caps, is an error rather
    /// than a width that wrapped to one that fits
    pub fn width(&self) -> R<u32> {
        let w = self.width_u64()?;
        u32::try_from(w).map_err(|_| too_wide(w))
    }

    fn width_u64(&self) -> R<u64> {
        fn sum<'t>(ts: impl Iterator<Item = &'t Ty>) -> R<u64> {
            ts.into_iter().try_fold(0u64, |acc, t| {
                acc.checked_add(t.width_u64()?)
                    .ok_or_else(|| too_wide(u64::MAX))
            })
        }
        // a count of elements times their width, plus the length field
        let packed = |n: usize, each: u64, len_field: bool| -> R<u64> {
            let len = if len_field {
                u64::from(clog2(n as u128 + 1))
            } else {
                0
            };
            (n as u64)
                .checked_mul(each)
                .and_then(|b| b.checked_add(len))
                .ok_or_else(|| too_wide(u64::MAX))
        };
        Ok(match self {
            Ty::Int {
                lo: Some(lo),
                hi: Some(hi),
                ..
            } => u64::from(clog2((i128::from(*hi) - i128::from(*lo) + 1).max(1) as u128)),
            Ty::Int { .. } => return Err("integer without bounds".into()),
            Ty::Bool => 1,
            Ty::Enum(u) => u64::from(clog2(u.len() as u128)),
            Ty::Rec(fs) => sum(fs.iter().map(|(_, t)| t))?,
            Ty::Var { shapes, fields } => u64::from(clog2(shapes.len() as u128))
                .checked_add(sum(fields.iter().map(|(_, t)| t))?)
                .ok_or_else(|| too_wide(u64::MAX))?,
            Ty::Fun(kv) => sum(kv.iter().map(|(_, t)| t))?,
            Ty::Set(u) => u.len() as u64,
            Ty::Sparse {
                elem, cap: Some(c), ..
            } => packed(*c, u64::from(elem.key_width()?), true)?,
            Ty::Sparse { .. } => return Err("a sparse set without a capacity".into()),
            Ty::Seq { cap: Some(c), .. } if *c > MAX_SEQ_LEN => {
                return Err(format!(
                    "a sequence of up to {c} elements, past the {MAX_SEQ_LEN} a packed sequence holds"
                ).into());
            }
            Ty::Seq {
                elem, cap: Some(c), ..
            } => packed(*c, elem.width_u64()?, true)?,
            Ty::Seq { .. } => return Err("sequence without a length bound".into()),
            Ty::Map { keys, val } => packed(
                keys.len(),
                val.width_u64()?
                    .checked_add(1)
                    .ok_or_else(|| too_wide(u64::MAX))?,
                false,
            )?,
            Ty::Dyn => 32,
        })
    }

    /// The type of the elements of a constant set
    pub fn of_set(order: &crate::stage::TlcOrder, s: &Value) -> R<Ty> {
        if let Value::Lazy(sym) = s {
            return Ok(match &**sym {
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Nat => Ty::Int {
                    lo: Some(0),
                    hi: None,
                    lo_e: Edge::Encoding,
                    hi_e: Edge::Encoding,
                },
                Lazy::Int => Ty::Int {
                    lo: None,
                    hi: None,
                    lo_e: Edge::Encoding,
                    hi_e: Edge::Encoding,
                },
                Lazy::Interval(lo, hi) => Ty::Int {
                    lo: Some(*lo),
                    hi: Some(*hi),
                    lo_e: Edge::Encoding,
                    hi_e: Edge::Encoding,
                },
                Lazy::Strings => return Err("STRING has no finite encoding".into()),
                Lazy::Seq(e) => Ty::Seq {
                    elem: Box::new(Ty::of_set(order, e)?),
                    cap: None,
                    cap_c: false,
                },
                Lazy::FunSet(d, c) => {
                    let ct = Ty::of_set(order, c)?;
                    Ty::Fun(d.walk()?.into_iter().map(|k| (k, ct.clone())).collect())
                }
                // sets of sets too many for a bitset, as SUBSET of a described SUBSET, and
                // bases too wide to list, as a record set whose fields multiply to millions:
                // a sparse set typed from the base itself, never listing its members. Any
                // other base is listed, and `sparsify` types a wide one from its members
                Lazy::Subset(b)
                    if b.count().is_some_and(|n| {
                        n > MAX_LISTED_BASE
                            || n > MAX_SET_BITS as u128
                                && matches!(b, Value::Lazy(x) if matches!(**x, Lazy::Subset(_)))
                    }) =>
                {
                    let elem = Ty::of_set(order, b).map_err(|m| {
                        format!("SUBSET {b} is too wide to list and its members have no packed type: {m}")
                    })?;
                    elem.key_segments()?;
                    Ty::Sparse {
                        elem: Box::new(elem),
                        cap: None,
                    }
                }
                // a base infinite only in its integers, such as messages with a field
                // `sv : Nat`, has no universe to list: a sparse set whose members' open
                // integers `close` gives `--int-bits` bits, as it gives a scalar's, so a
                // member past them stops the run as an overflow
                Lazy::Subset(b)
                    if b.is_finite_shape() == Some(false)
                        && b.infinite_in_ints()
                        && let Ok(elem) = Ty::of_set(order, b) =>
                {
                    Ty::Sparse {
                        elem: Box::new(elem),
                        cap: None,
                    }
                }
                Lazy::Subset(b) => Ty::Set(Rc::new(Univ::new(b.elems()?))),
                Lazy::RecSet(fs) => {
                    let mut out = Vec::new();
                    for (n, s) in fs {
                        out.push((n.to_string(), Ty::of_set(order, s)?));
                    }
                    order.sort_fields(&mut out);
                    Ty::Rec(out)
                }
                // a union of record sets, such as message kinds, holds records of each kind
                // any other union keeps the error that sends the caller back to inferring
                // the type from Init, as `{NULL} \cup Int` does, and so does one whose records
                // hold a SUBSET infinite in its integers, which Init's values typed before
                // such a SUBSET had a type
                Lazy::Held(_, x) => return Ty::of_set(order, x),
                union @ (Lazy::Cup(..) | Lazy::Union(_)) => {
                    let mut ss = crate::univ::union_parts(union);
                    let joined = ss.try_fold(None::<Ty>, |acc, x| {
                        let t = Ty::of_set(order, x).ok()?;
                        Some(Some(match acc {
                            None => t,
                            Some(a) => a.union(order, &t)?,
                        }))
                    });
                    match joined {
                        Some(Some(t @ (Ty::Rec(_) | Ty::Var { .. }))) if !t.holds_open_sparse() => {
                            t
                        }
                        _ => {
                            return Err(format!(
                                "{s} mixes an infinite set with other values and has no encoding of its own"
                            ).into());
                        }
                    }
                }
                Lazy::Diff(..) => {
                    return Err(format!(
                        "{s} mixes an infinite set with other values and has no encoding of its own"
                    )
                    .into());
                }
                Lazy::Product(ss) => {
                    let mut out = Vec::new();
                    for (i, s) in ss.iter().enumerate() {
                        out.push((Value::Int(i as i64 + 1), Ty::of_set(order, s)?));
                    }
                    Ty::Fun(out)
                }
                // a bijection on b is a function from b to b
                Lazy::Perms(b) => {
                    let ct = Ty::of_set(order, b)?;
                    Ty::Fun(b.elems()?.into_iter().map(|k| (k, ct.clone())).collect())
                }
                Lazy::Any => return Err("Any has no finite encoding".into()),
            });
        }
        // a listed SUBSET encodes as one, a bitset over its members
        if let Some(b) = s.powerset_base() {
            return Ok(Ty::Set(Rc::new(Univ::new(b))));
        }
        let xs = s.elems()?;
        if xs.is_empty() {
            return Err("the empty set has no element type".into());
        }
        if xs.iter().all(|x| matches!(x, Value::Int(_))) {
            let lo = xs.iter().map(|x| x.as_int().unwrap()).min().unwrap();
            let hi = xs.iter().map(|x| x.as_int().unwrap()).max().unwrap();
            return Ok(Ty::int_range(lo, hi));
        }
        if xs.iter().all(|x| matches!(x, Value::Bool(_))) {
            return Ok(Ty::Bool);
        }
        // every sequence up to some length over a set of elements, such as a cfg's bounded
        // Seq(S): sequences up to that length; tuples of different lengths that leave some
        // out, such as Edges \cup {<<>>}, stay an enum of just those values, unless there are
        // so many that an enum's operations, which unroll per value, would not fit the code
        if xs.iter().all(|x| matches!(x, Value::Seq(_, _)))
            && xs.iter().any(
                |x| !matches!(x, Value::Seq(t, _) if !t.is_empty() && t.len() == first_len(&xs)),
            )
        {
            let mut cap = 0;
            let mut elems = Vec::new();
            for x in &xs {
                if let Value::Seq(t, _) = x {
                    cap = cap.max(t.len());
                    elems.extend(t.iter().cloned());
                }
            }
            let elems = order.tracker.stage_set(elems);
            let e = elems.elems()?.len();
            let full =
                (0..=cap as u32).try_fold(0usize, |acc, n| acc.checked_add(e.checked_pow(n)?));
            // {<<>>} has no element to type, so keep its exact tuple in the enum below
            if cap != 0 && (full == Some(xs.len()) || xs.len() > MAX_SEQ_ENUM) {
                return Ok(Ty::Seq {
                    elem: Box::new(Ty::of_set(order, &elems)?),
                    cap: Some(cap),
                    cap_c: false,
                });
            }
            return Ok(Ty::Enum(Rc::new(Univ::new(xs))));
        }
        // records with one field set: a record type whose fields range over the values seen
        if let Value::Rec(f0, _) = &xs[0] {
            let names: Vec<&warpspec_tlc_value::Atom> = f0.iter().map(|(n, _)| n).collect();
            let same = xs.iter().all(|x| matches!(x, Value::Rec(f, _) if f.iter().map(|(n, _)| n).collect::<Vec<_>>() == names));
            if same {
                let mut out = Vec::new();
                for (i, n) in names.iter().enumerate() {
                    let vals = order.tracker.stage_set(
                        xs.iter()
                            .map(|x| {
                                if let Value::Rec(f, _) = x {
                                    f[i].1.clone()
                                } else {
                                    unreachable!()
                                }
                            })
                            .collect(),
                    );
                    out.push((n.to_string(), Ty::of_set(order, &vals)?));
                }
                return Ok(Ty::Rec(out));
            }
        }
        if xs.iter().all(|x| matches!(x, Value::Set(_))) {
            let all = order
                .tracker
                .stage_set(xs.iter().flat_map(|x| x.elems().unwrap()).collect());
            return Ok(Ty::Set(Rc::new(Univ::new(all.elems()?))));
        }
        if xs.iter().all(|x| matches!(x, Value::Fun(_, _))) {
            let d0: Vec<Value> = xs[0]
                .stage_graph()
                .unwrap()
                .into_iter()
                .map(|(k, _)| k)
                .collect();
            if xs.iter().all(|x| {
                x.stage_graph()
                    .unwrap()
                    .into_iter()
                    .map(|(k, _)| k)
                    .collect::<Vec<_>>()
                    == d0
            }) {
                let mut out = Vec::new();
                for k in &d0 {
                    let vals = order
                        .tracker
                        .stage_set(xs.iter().filter_map(|x| x.image_of(k)).collect());
                    out.push((k.clone(), Ty::of_set(order, &vals)?));
                }
                return Ok(Ty::Fun(out));
            }
        }
        // functions whose domains differ, such as the zero-based sequences up to some length:
        // a map over every key any of them has, unless they are few enough for an enum
        if xs.len() > MAX_SEQ_ENUM
            && xs
                .iter()
                .all(|x| matches!(x, Value::Fun(_, _) | Value::Seq(_, _)))
        {
            let (mut keys, mut vals) = (Vec::new(), Vec::new());
            for x in &xs {
                for (k, v) in x.stage_graph().unwrap() {
                    keys.push(k);
                    vals.push(v);
                }
            }
            if let Value::Set(keys) = order.tracker.stage_set(keys)
                && !keys.is_empty()
            {
                return Ok(Ty::Map {
                    keys: Rc::new(Univ::new(keys.to_vec())),
                    val: Box::new(Ty::of_set(order, &order.tracker.stage_set(vals))?),
                });
            }
        }
        // strings, model values and anything mixed: an index into the listed set
        Ok(Ty::Enum(Rc::new(Univ::new(xs))))
    }

    /// A type holding the values of both, when they have a common encoding: integer bounds
    /// widen (an open side stays open), finite universes merge, and records with different
    /// fields become a variant record
    pub fn union(&self, order: &crate::stage::TlcOrder, other: &Ty) -> Option<Ty> {
        let names = |fs: &[(String, Ty)]| {
            Value::stage_listed(fs.iter().map(|(n, _)| order.string(n.clone())).collect())
        };
        let merge = |u: &Univ, w: &Univ| {
            let Value::Set(list) =
                Value::stage_listed(u.list.iter().chain(&w.list).cloned().collect())
            else {
                unreachable!()
            };
            Rc::new(Univ::new(list.to_vec()))
        };
        // every field of either side, each typed to hold both sides' values
        let fields = |a: &[(String, Ty)], b: &[(String, Ty)]| -> Option<Vec<(String, Ty)>> {
            let mut out: Vec<(String, Ty)> = a.to_vec();
            for (n, t) in b {
                match out.iter_mut().find(|(m, _)| m == n) {
                    Some((_, s)) => *s = s.union(order, t)?,
                    None => out.push((n.clone(), t.clone())),
                }
            }
            order.sort_fields(&mut out);
            Some(out)
        };
        let var = |shapes: Rc<Univ>, fields: Vec<(String, Ty)>| {
            if shapes.len() == 1 {
                Ty::Rec(fields)
            } else {
                Ty::Var { shapes, fields }
            }
        };
        Some(match (self, other) {
            (Ty::Int { lo: a, hi: b, .. }, Ty::Int { lo: c, hi: d, .. }) => Ty::Int {
                lo: a.zip(*c).map(|(x, y)| x.min(y)),
                hi: b.zip(*d).map(|(x, y)| x.max(y)),
                lo_e: Edge::Encoding,
                hi_e: Edge::Encoding,
            },
            (Ty::Bool, Ty::Bool) => Ty::Bool,
            (Ty::Enum(u), Ty::Enum(w)) if u.tag.is_none() && w.tag.is_none() => {
                Ty::Enum(merge(u, w))
            }
            (Ty::Set(u), Ty::Set(w)) if u.tag.is_none() && w.tag.is_none() => Ty::Set(merge(u, w)),
            (
                Ty::Sparse {
                    elem: x, cap: c, ..
                },
                Ty::Sparse {
                    elem: y, cap: d, ..
                },
            ) => Ty::Sparse {
                elem: Box::new(x.union(order, y)?),
                cap: c.zip(*d).map(|(c, d)| c.max(d)),
            },
            (Ty::Fun(x), Ty::Fun(y))
                if x.len() == y.len() && x.iter().zip(y).all(|((k, _), (j, _))| k == j) =>
            {
                Ty::Fun(
                    x.iter()
                        .zip(y)
                        .map(|((k, s), (_, t))| Some((k.clone(), s.union(order, t)?)))
                        .collect::<Option<_>>()?,
                )
            }
            (
                Ty::Seq {
                    elem: x, cap: c, ..
                },
                Ty::Seq {
                    elem: y, cap: d, ..
                },
            ) => Ty::Seq {
                elem: Box::new(x.union(order, y)?),
                cap: c.zip(*d).map(|(c, d)| c.max(d)),
                cap_c: false,
            },
            (Ty::Rec(x), Ty::Rec(y)) => {
                let u = merge(&Univ::new(vec![names(x)]), &Univ::new(vec![names(y)]));
                var(u, fields(x, y)?)
            }
            (Ty::Var { shapes, fields: x }, Ty::Rec(y))
            | (Ty::Rec(y), Ty::Var { shapes, fields: x }) => {
                var(merge(shapes, &Univ::new(vec![names(y)])), fields(x, y)?)
            }
            (
                Ty::Var {
                    shapes: u,
                    fields: x,
                },
                Ty::Var {
                    shapes: w,
                    fields: y,
                },
            ) => var(merge(u, w), fields(x, y)?),
            _ => return None,
        })
    }

    /// Whether the path reads a field of a variant record, which a value may lack: TLC stops
    /// on reading it there, so a bound on it is no bound on the packed field
    pub fn reads_variant(&self, path: &[Step]) -> bool {
        let Some((first, rest)) = path.split_first() else {
            return false;
        };
        match (self, first) {
            (Ty::Var { .. }, Step::Field(_)) => true,
            (Ty::Fun(kv), Step::Key(k)) => kv
                .iter()
                .find(|(d, _)| d == k)
                .is_some_and(|(_, t)| t.reads_variant(rest)),
            (Ty::Rec(fs), Step::Field(f)) => fs
                .iter()
                .find(|(n, _)| n == f)
                .is_some_and(|(_, t)| t.reads_variant(rest)),
            _ => false,
        }
    }

    /// The type at a path of constant keys and field names
    pub fn at_mut(&mut self, path: &[Step]) -> R<&mut Ty> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(self);
        };
        let next = match (self, first) {
            (Ty::Fun(kv), Step::Key(k)) => kv
                .iter_mut()
                .find(|(d, _)| d == k)
                .map(|(_, t)| t)
                .ok_or_else(|| format!("{k} outside a function's domain"))?,
            (Ty::Rec(fs) | Ty::Var { fields: fs, .. }, Step::Field(f)) => fs
                .iter_mut()
                .find(|(n, _)| n == f)
                .map(|(_, t)| t)
                .ok_or_else(|| format!("no field {f}"))?,
            (t, s) => return Err(format!("path step {s:?} into {t:?}").into()),
        };
        next.at_mut(rest)
    }

    /// A type for a variable TypeOK does not describe, from the constants Init gives it.
    /// Finite universes are tagged with their path and grow by `extra`, the values later
    /// generation rounds found Next storing; an integer starts at its least initial value
    /// with no upper bound, so `close` adds slack and the overflow check guards the rest.
    /// With `slack`, the `--int-bits` given explicitly, an integer Next steps below that start
    /// gets `slack` bits of room below it as well. One Next also gives values of other kinds
    /// becomes an enum of all of them, unless `promote` keeps it an integer
    pub fn infer(
        order: &crate::stage::TlcOrder,
        nullable: &Cell<Nullable>,
        path: &str,
        vals: &[Value],
        extra: &BTreeMap<String, BTreeSet<Value>>,
        slack: Option<u32>,
        promote: &mut Promotion,
    ) -> R<Ty> {
        let more = |t: &str| {
            extra
                .get(t)
                .into_iter()
                .flatten()
                .cloned()
                .collect::<Vec<_>>()
        };
        // `2^bits - 1` values of room past each side of the integers Init's members hold, the
        // slack `--int-bits` gives an integer leaf: a member listed from a runtime value's
        // range widens the universe past it, and a universe that creeps on past it from its
        // own members, as arithmetic such as a token's `q + counter` stored into a bag's keys
        // does each round the keys widen, is held to it, so it settles (see
        // `ctx::Feedback::past_room`)
        let held = promote.held.clone();
        let room = |t: &str, init: &[Value]| {
            let span = (1i64 << slack.unwrap_or(crate::DEFAULT_INT_BITS)) - 1;
            let (lo, hi) = init
                .iter()
                .filter_map(Value::int_extent)
                .fold((0, 0), |(l, h), (m, k)| (l.min(m), h.max(k)));
            IntRoom {
                span: (lo - span, hi + span),
                slack: span,
                open: !held.contains(t),
            }
        };
        let atoms = |t: &str, xs: Vec<Value>| {
            let r = room(t, &xs);
            let mut all: Vec<Value> = xs.into_iter().chain(more(t)).collect();
            all.sort();
            all.dedup();
            Ty::Enum(Rc::new(Univ::roomed(all, t.to_string(), r)))
        };
        // a tuple of another length or a record with other fields that Next stores types the
        // path as Init's values would if Init gave it too: a sequence or an enum of records
        let shaped: Vec<Value>;
        let vals = match more(&crate::stage::shape_tag(path)) {
            stored if stored.is_empty() => vals,
            stored => {
                let mut all = vals.to_vec();
                all.extend(stored.into_iter().filter(|s| !vals.contains(s)));
                shaped = all;
                &shaped
            }
        };
        // an empty function has no initial images, so Next must supply their type below
        let needs_map = extra.contains_key(&format!("{path}{MAP_TAG}"))
            && !promote.stay.contains(&Widening::Map(path.into()))
            && vals.iter().any(|v| match v {
                Value::Seq(xs, _) => !xs.is_empty(),
                Value::Fun(kv, _) => !kv.is_empty(),
                Value::Rec(fs, _) => !fs.is_empty(),
                _ => false,
            });
        let Some(first) = vals.first() else {
            return Err(format!("{path}: Init gives it no value").into());
        };
        if matches!(first, Value::Fun(_, _) | Value::Seq(_, _))
            && !promote.stay.contains(&Widening::Enum(path.into()))
            && more(path).iter().any(|v| v.stage_graph().is_none())
        {
            // Next stores a value that is no function, such as `NULL`, where Init gives
            // functions: an enum of every value, which widens like any other
            promote.made.insert(Widening::Enum(path.into()));
            return Ok(atoms(path, vals.to_vec()));
        }
        Ok(match first {
            Value::Int(_) if vals.iter().all(|v| matches!(v, Value::Int(_))) => {
                let stored = more(path);
                if !promote.stay.contains(&Widening::Enum(path.into())) && stored.iter().any(|v| !matches!(v, Value::Int(_))) {
                    // Next stores values of other kinds too, such as a string standing for
                    // no value: an enum of every value, which widens like any other
                    promote.made.insert(Widening::Enum(path.into()));
                    return Ok(atoms(path, vals.to_vec()));
                }
                let ints = || vals.iter().map(|v| v.as_int().unwrap());
                // a counter that starts above zero may count back down to it
                let m = ints().min().unwrap().min(0);
                if let Some(slack) = slack
                    && stored.iter().any(|v| v.as_int().is_ok_and(|x| x < m))
                {
                    // Next steps below it too: `2^slack - 1` values of room past Init's
                    // values on each side
                    let span = (1i64 << slack) - 1;
                    let top = ints().max().unwrap().max(m);
                    Ty::Int { lo: Some(tlc_side(m - span, m)), hi: Some(tlc_side(top + span, top)), lo_e: Edge::Slack, hi_e: Edge::Slack }
                } else {
                    let e = Edge::Inferred { leaf: path.into(), reopen: slack.is_some() };
                    Ty::Int { lo: Some(m), hi: None, lo_e: e.clone(), hi_e: e }
                }
            }
            Value::Bool(_) if vals.iter().all(|v| matches!(v, Value::Bool(_))) => Ty::Bool,
            Value::Set(_) if vals.iter().all(|v| matches!(v, Value::Set(_))) => {
                let t = format!("{path}{{}}");
                let init: Vec<Value> = vals.iter().flat_map(|v| v.elems().unwrap()).collect();
                let r = room(&t, &init);
                let mut all: Vec<Value> = init.into_iter().chain(more(&t)).collect();
                all.sort();
                all.dedup();
                Ty::Set(Rc::new(Univ::roomed(all, t, r)))
            }
            // records of one shape; a record of other fields Next stores, filed under the
            // record's path, makes it an enum of the records stored, as one Init gives does
            Value::Rec(fs, _)
                if !needs_map && vals.iter().chain(&more(path)).all(|v| matches!(v, Value::Rec(g, _) if g.iter().map(|x| &x.0).eq(fs.iter().map(|x| &x.0)))) =>
            {
                let mut out = Vec::new();
                for (i, (n, _)) in fs.iter().enumerate() {
                    let col: Vec<Value> = vals.iter().map(|v| if let Value::Rec(g, _) = v { g[i].1.clone() } else { unreachable!() }).collect();
                    out.push((n.to_string(), Ty::infer(order, nullable, &format!("{path}.{n}"), &col, extra, slack, promote)?));
                }
                Ty::Rec(out)
            }
            // a tuple that is empty, whose length differs between initial states, or into
            // which Next stores a sequence of a length known only at run time is a sequence;
            // its elements' type widens from what Next appends, and its length is bounded by
            // an invariant or CONSTRAINT, or else by what one word holds
            Value::Seq(_, _)
                if !needs_map && vals.iter().all(|v| matches!(v, Value::Seq(_, _)))
                    && (vals.iter().any(|v| !matches!(v, Value::Seq(x, _) if !x.is_empty() && x.len() == first_len(vals)))
                        || !more(&format!("{path}{SEQ_TAG}")).is_empty()) =>
            {
                let t = format!("{path}[_]");
                let elems: Vec<Value> = vals.iter().flat_map(|v| if let Value::Seq(x, _) = v { x.clone() } else { unreachable!() }).collect();
                // with no element in Init, the records Next stores type the elements, as a
                // record in Init would; other values, sets included, widen an enum of exactly
                // those values, so a constant set takes one member's bits rather than a bit
                // per element, and a union with a runtime element works on it as a bitset
                let stored = more(&t);
                // a non-sequence function Next stores, such as a bag's first key, makes it a
                // map over the keys Next stores, its values typed by what Next stores
                let keys = more(&format!("{path}[dom]"));
                if elems.is_empty() && !keys.is_empty() && !stored.is_empty() {
                    let mut keys = keys;
                    keys.sort();
                    keys.dedup();
                    let val = Ty::infer(order, nullable, &t, &stored, extra, slack, promote)?;
                    let dom = format!("{path}[dom]");
                    let r = room(&dom, &[]);
                    return Ok(Ty::Map { keys: Rc::new(Univ::roomed(keys, dom, r)), val: Box::new(val) });
                }
                let elem = if !elems.is_empty() {
                    Ty::infer(order, nullable, &t, &elems, extra, slack, promote)?
                } else if stored.iter().any(|v| matches!(v, Value::Rec(_, _))) {
                    Ty::infer(order, nullable, &t, &stored, extra, slack, promote)?
                } else {
                    atoms(&t, vec![])
                };
                Ty::Seq { elem: Box::new(elem), cap: None, cap_c: false }
            }
            Value::Fun(_, _) | Value::Seq(_, _) | Value::Rec(_, _) if needs_map || !matches!(first, Value::Rec(_, _)) => {
                // a function (or 1..n tuple) with the same domain in every initial state; all
                // its values share one inferred type, so a value any key gets widens them all
                let graphs: Vec<Vec<(Value, Value)>> = vals.iter().map(|v| v.stage_graph().ok_or_else(|| format!("{path}: mixed initial values").into())).collect::<R<_>>()?;
                let dom: Vec<Value> = graphs[0].iter().map(|(k, _)| k.clone()).collect();
                let varying = graphs.iter().any(|g| !g.iter().map(|(k, _)| k).eq(dom.iter()));
                if needs_map && (!varying || vals.iter().all(|v| matches!(v, Value::Seq(_, _) | Value::Rec(_, _)))) {
                    promote.made.insert(Widening::Map(path.into()));
                }
                if needs_map || varying {
                    // domains that differ between initial states, as a bag's or a zero-based
                    // sequence's do: a map over every key Init gives, widened by the keys Next
                    // stores, its values sharing one inferred type
                    let t = format!("{path}[dom]");
                    let init: Vec<Value> = graphs.iter().flat_map(|g| g.iter().map(|(k, _)| k.clone())).collect();
                    let r = room(&t, &init);
                    let mut keys: Vec<Value> = init.into_iter().chain(more(&t)).collect();
                    keys.sort();
                    keys.dedup();
                    let col: Vec<Value> = graphs.iter().flat_map(|g| g.iter().map(|(_, v)| v.clone())).collect();
                    if col.is_empty() {
                        return Err(format!("{path}: Init gives only empty functions; give it a TypeOK conjunct").into());
                    }
                    let val = Ty::infer(order, nullable, &format!("{path}[_]"), &col, extra, slack, promote)?;
                    return Ok(Ty::Map { keys: Rc::new(Univ::roomed(keys, t, r)), val: Box::new(val) });
                }
                if dom.is_empty() {
                    return Err(format!("{path}: Init gives an empty function or sequence; give it a TypeOK conjunct").into());
                }
                let col: Vec<Value> = graphs.iter().flat_map(|g| g.iter().map(|(_, v)| v.clone())).collect();
                let t = Ty::infer(order, nullable, &format!("{path}[_]"), &col, extra, slack, promote)?;
                Ty::Fun(dom.into_iter().map(|k| (k, t.clone())).collect())
            }
            Value::Lazy(_) => return Err(format!("{path}: Init gives it a set with no finite listing").into()),
            _ if vals.iter().all(|v| !matches!(v, Value::Int(_) | Value::Bool(_) | Value::Set(_) | Value::Fun(_, _) | Value::Seq(_, _) | Value::Lazy(_))) => {
                let mut all: Vec<Value> = vals.iter().cloned().chain(more(path)).collect();
                all.sort();
                all.dedup();
                match Ty::variant(order, nullable, path, &all, extra, slack, promote)? {
                    Some(t) => t,
                    None => atoms(path, vals.to_vec()),
                }
            }
            _ => return Err(format!("{path}: Init gives it values of different kinds").into()),
        })
    }

    /// The path `Ty::infer` typed this leaf under, for a leaf inferred from Init's values
    pub fn inferred_path(&self) -> Option<&str> {
        match self {
            Ty::Enum(u) => u.tag.as_deref(),
            Ty::Set(u) => u.tag.as_deref()?.strip_suffix("{}"),
            Ty::Int {
                hi_e: Edge::Inferred { leaf, .. },
                ..
            } => Some(leaf),
            _ => None,
        }
    }

    /// The path `Ty::infer` typed a record of fields `fs` under, read off a field typed from
    /// Init's values, whose path is the record's then `.field`; None for a record an
    /// invariant typed
    pub fn rec_path(fs: &[(String, Ty)]) -> Option<String> {
        fs.iter().find_map(|(n, t)| {
            let p = match t {
                Ty::Rec(inner) => Ty::rec_path(inner)?,
                t => t.inferred_path()?.to_string(),
            };
            p.strip_suffix(&format!(".{n}")).map(str::to_string)
        })
    }

    /// A variant record for a leaf whose values are records and untyped model values, such as
    /// a PlusCal variable that starts at `NULL` and later holds records, when there are more
    /// of them than an enum's operations, which unroll per value, should list: its shapes are
    /// the model values and the records' field sets, and each field is typed from the values
    /// the records give it, an integer with room past them as Init's values get. None for any
    /// other values, which stay an enum, as do these after a generation with variant records
    /// failed ([`Nullable`])
    fn variant(
        order: &crate::stage::TlcOrder,
        nullable: &Cell<Nullable>,
        path: &str,
        all: &[Value],
        extra: &BTreeMap<String, BTreeSet<Value>>,
        slack: Option<u32>,
        promote: &mut Promotion,
    ) -> R<Option<Ty>> {
        let untyped =
            |x: &Value| matches!(x, Value::Model(m) if crate::univ::model_type(m).is_none());
        if all.len() <= MAX_SEQ_ENUM
            || !all.iter().any(|x| matches!(x, Value::Rec(_, _)))
            || !all.iter().any(untyped)
            || !all
                .iter()
                .all(|x| matches!(x, Value::Rec(_, _)) || untyped(x))
            || nullable.get() == Nullable::Enum
        {
            return Ok(None);
        }
        let mut shapes = Vec::new();
        let mut names: Vec<&warpspec_tlc_value::Atom> = Vec::new();
        for x in all {
            match x {
                Value::Rec(fs, _) => {
                    shapes.push(Value::stage_listed(
                        fs.iter().map(|(n, _)| Value::Str(n.clone())).collect(),
                    ));
                    names.extend(fs.iter().map(|(n, _)| n));
                }
                atom => shapes.push(atom.clone()),
            }
        }
        // the fields in the order every record keeps them
        names.sort_by(|a, b| order.cmp_names(a, b));
        names.dedup();
        shapes.sort();
        shapes.dedup();
        let bits = slack.unwrap_or(crate::DEFAULT_INT_BITS);
        let mut fields = Vec::new();
        for n in names {
            let col: Vec<Value> = all
                .iter()
                .filter_map(|x| match x {
                    Value::Rec(fs, _) => fs.iter().find(|(m, _)| m == n).map(|(_, v)| v.clone()),
                    _ => None,
                })
                .collect();
            let fpath = format!("{path}.{n}");
            // a field whose values have no one type, such as integers and Booleans, leaves
            // the records an enum
            let Ok(mut t) = Ty::infer(order, nullable, &fpath, &col, extra, slack, promote) else {
                return Ok(None);
            };
            t.fit_init(
                bits,
                &fpath,
                &col.iter().collect::<Vec<_>>(),
                &mut Vec::new(),
            );
            fields.push((n.to_string(), t));
        }
        nullable.set(Nullable::Used);
        Ok(Some(Ty::Var {
            shapes: Rc::new(Univ::tagged(shapes, path.to_string())),
            fields,
        }))
    }

    /// Marks every integer bound of a type an invariant conjunct gives, such as TypeOK's
    /// `v \in S`, as coming from that invariant, naming each leaf by its path from `path`
    pub fn claimed(&mut self, path: &str) {
        match self {
            Ty::Int { lo, hi, lo_e, hi_e } => {
                let leaf: Rc<str> = path.into();
                if lo.is_some() {
                    *lo_e = Edge::Invariant(leaf.clone());
                }
                if hi.is_some() {
                    *hi_e = Edge::Invariant(leaf);
                }
            }
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => fs
                .iter_mut()
                .for_each(|(n, t)| t.claimed(&format!("{path}.{n}"))),
            Ty::Fun(kv) => kv
                .iter_mut()
                .for_each(|(k, t)| t.claimed(&format!("{path}[{k}]"))),
            Ty::Seq { elem, .. } => elem.claimed(&format!("{path}[_]")),
            Ty::Map { val, .. } => val.claimed(&format!("{path}[_]")),
            Ty::Bool | Ty::Enum(_) | Ty::Set(_) | Ty::Sparse { .. } | Ty::Dyn => {}
        }
    }

    /// Turns every invariant bound back into a plain encoding bound, so it is neither widened
    /// nor moved out to Init's values and a value past it stops the run as an overflow
    pub fn unclaim(&mut self) {
        match self {
            Ty::Int { lo_e, hi_e, .. } => {
                for e in [lo_e, hi_e] {
                    if matches!(e, Edge::Invariant(_)) {
                        *e = Edge::Encoding;
                    }
                }
            }
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => {
                fs.iter_mut().for_each(|(_, t)| t.unclaim())
            }
            Ty::Fun(kv) => kv.iter_mut().for_each(|(_, t)| t.unclaim()),
            Ty::Seq { elem, .. } => elem.unclaim(),
            Ty::Map { val, .. } => val.unclaim(),
            Ty::Bool | Ty::Enum(_) | Ty::Set(_) | Ty::Sparse { .. } | Ty::Dyn => {}
        }
    }

    /// Moves each invariant bound past which one step of Next was staged to reach (`reach`,
    /// by leaf) out to that value, so a successor that violates the invariant there is
    /// encoded, checked and reported as a violation. A reach staging could not bound, or one
    /// farther than `slack` bits of values past the bound, moves it `2^slack - 1` past, and a
    /// value beyond that still stops the run as an overflow. A sequence's elements widen only
    /// within their bit width, so every packed sequence and the room a word leaves an Append
    /// stay the same; past that a violation there still stops the run as an overflow
    pub fn widen(&mut self, slack: u32, reach: &BTreeMap<Rc<str>, Reach>, notes: &mut Vec<String>) {
        match self {
            Ty::Int { lo, hi, lo_e, hi_e } => {
                let span = (1i64 << slack) - 1;
                // the bound one side moves to; it stays where nothing reaches past it
                let side = |bound: Option<i64>, edge: &Edge, below: bool| -> Option<i64> {
                    let (Some(b), Edge::Invariant(leaf)) = (bound, edge) else {
                        return bound;
                    };
                    let past = reach
                        .get(leaf)
                        .and_then(|r| if below { r.below } else { r.above });
                    let far = if below {
                        b.checked_sub(span).map(|f| tlc_side(f, b))
                    } else {
                        b.checked_add(span).map(|f| tlc_side(f, b))
                    };
                    let (Some(p), Some(far)) = (past, far) else {
                        return bound;
                    };
                    Some(match (p, below) {
                        (Past::To(x), true) => x.max(far).min(b),
                        (Past::To(x), false) => x.min(far).max(b),
                        (Past::Unknown, _) => far,
                    })
                };
                let (new_lo, new_hi) = (side(*lo, lo_e, true), side(*hi, hi_e, false));
                let wide = Ty::Int {
                    lo: new_lo,
                    hi: new_hi,
                    lo_e: lo_e.clone(),
                    hi_e: hi_e.clone(),
                };
                let fits = match (new_lo, new_hi) {
                    (Some(l), Some(h)) => h.checked_sub(l).is_some_and(|d| d < i64::MAX),
                    _ => true,
                };
                if (new_lo, new_hi) == (*lo, *hi) || !fits {
                    return;
                }
                let leaf = match (&*lo_e, &*hi_e) {
                    (Edge::Invariant(n), _) | (_, Edge::Invariant(n)) => n.to_string(),
                    _ => unreachable!("only an invariant edge widens"),
                };
                let show = |x: Option<i64>| x.map_or("?".into(), |x| x.to_string());
                notes.push(format!(
                    "{leaf}: Next steps past the invariant's {}..{}; encoded as {}..{} so the violation is checked",
                    show(*lo),
                    show(*hi),
                    show(new_lo),
                    show(new_hi)
                ));
                *self = wide;
            }
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => fs
                .iter_mut()
                .for_each(|(_, t)| t.widen(slack, reach, notes)),
            Ty::Fun(kv) => kv
                .iter_mut()
                .for_each(|(_, t)| t.widen(slack, reach, notes)),
            Ty::Seq { elem, .. } => {
                // a wider element leaves an Append or `\o` less room in a word, and where
                // that room runs out a CONSTRAINT cap prunes a successor that a later Tail
                // would have trimmed back in range
                let mut wide = elem.clone();
                let mut said = Vec::new();
                wide.widen(slack, reach, &mut said);
                if matches!((wide.width(), elem.width()), (Ok(a), Ok(b)) if a == b) {
                    *elem = wide;
                    notes.extend(said);
                }
            }
            // a map's values are decoded and encoded again wherever they move, so unlike a
            // sequence's elements they may widen past their bit width
            Ty::Map { val, .. } => val.widen(slack, reach, notes),
            Ty::Bool | Ty::Enum(_) | Ty::Set(_) | Ty::Sparse { .. } | Ty::Dyn => {}
        }
    }

    /// Before `close`: an invariant bound, or a sequence length bound no CONSTRAINT gave, is
    /// moved out to the values Init gives that leaf, as an initial state past it violates the
    /// invariant, which TLC reports. An integer bound the type leaves open, which `close`
    /// would place a fixed span from the other bound or from zero, is moved past the extreme
    /// value Init gives that leaf when that value would not fit, keeping the same span beyond it
    pub fn fit_init(&mut self, slack: u32, path: &str, vals: &[&Value], notes: &mut Vec<String>) {
        if vals.is_empty() || !self.fits_from_init() {
            return;
        }
        match self {
            Ty::Int { lo, hi, lo_e, hi_e } => {
                let ints: Vec<i64> = vals.iter().filter_map(|v| v.as_int().ok()).collect();
                let (Some(&min), Some(&max)) = (ints.iter().min(), ints.iter().max()) else {
                    return;
                };
                if let (Some(l), Edge::Invariant(_)) = (*lo, &*lo_e)
                    && min < l
                {
                    notes.push(format!("{path}: an initial value {min} is below the invariant's bound {l}; encoded down to it so the violation is checked"));
                    *lo = Some(min);
                }
                if let (Some(h), Edge::Invariant(_)) = (*hi, &*hi_e)
                    && max > h
                {
                    notes.push(format!("{path}: an initial value {max} is above the invariant's bound {h}; encoded up to it so the violation is checked"));
                    *hi = Some(max);
                }
                let span = (1i64 << slack) - 1;
                // a stated lower bound that replaced the one guessed from Init leaves the
                // open upper side its room past Init's values, not past the stated bound
                let guess = min.min(0);
                if let (Some(l), None, true) = (*lo, *hi, hi_e.is_guess())
                    && l < guess
                {
                    *hi = Some(tlc_side(
                        if max > guess + span {
                            max + span
                        } else {
                            guess + span
                        },
                        max,
                    ));
                }
                let (dlo, dhi) = match (*lo, *hi) {
                    (Some(_), Some(_)) => return,
                    (Some(l), None) => (l, l + span),
                    (None, Some(h)) => (h - span, h),
                    (None, None) => (-(1 << (slack - 1)), (1 << (slack - 1)) - 1),
                };
                if min >= dlo && max <= dhi {
                    return;
                }
                let (l, h) = (
                    tlc_side(dlo.min(min - if lo.is_none() { span } else { 0 }), min),
                    tlc_side(dhi.max(max + if hi.is_none() { span } else { 0 }), max),
                );
                notes.push(format!("{path}: Init's values reach {min}..{max}; encoded as {l}..{h} (overflow is detected)"));
                *lo = Some(lo.unwrap_or(l));
                *hi = Some(hi.unwrap_or(h));
            }
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => {
                for (n, t) in fs {
                    let sub: Vec<Value> = vals.iter().filter_map(|v| v.field_of(n)).collect();
                    t.fit_init(slack, &format!("{path}.{n}"), &refs(&sub), notes);
                }
            }
            Ty::Fun(kv) => {
                for (k, t) in kv {
                    let sub: Vec<Value> = vals.iter().filter_map(|v| v.image_of(k)).collect();
                    t.fit_init(slack, &format!("{path}[{k}]"), &refs(&sub), notes);
                }
            }
            Ty::Seq { elem, cap, cap_c } => {
                let graphs: Vec<Vec<(Value, Value)>> =
                    vals.iter().filter_map(|v| v.stage_graph()).collect();
                // a length bound no CONSTRAINT gave is an invariant's or TypeOK's, so a longer
                // initial sequence violates it
                if let (Some(c), Some(n), false) = (*cap, graphs.iter().map(Vec::len).max(), *cap_c)
                    && n > c
                {
                    notes.push(format!("{path}: an initial sequence of length {n} is past the invariant's length bound {c}; encoded up to it so the violation is checked"));
                    *cap = Some(n);
                }
                let sub: Vec<Value> = graphs.into_iter().flatten().map(|(_, x)| x).collect();
                elem.fit_init(slack, &format!("{path}[_]"), &refs(&sub), notes);
            }
            Ty::Map { val, .. } => {
                let sub: Vec<Value> = vals
                    .iter()
                    .filter_map(|v| v.stage_graph())
                    .flatten()
                    .map(|(_, x)| x)
                    .collect();
                val.fit_init(slack, &format!("{path}[_]"), &refs(&sub), notes);
            }
            // an invariant's set of values, or of members, that leaves out an initial value:
            // the universe takes it in so the initial state is encoded and its violation checked
            Ty::Enum(u) => {
                let out: Vec<Value> = vals
                    .iter()
                    .filter(|v| !u.lists(v))
                    .map(|v| (*v).clone())
                    .collect();
                widen_univ(u, out, path, "value", notes);
            }
            Ty::Set(u) => {
                let out: Vec<Value> = vals
                    .iter()
                    .filter_map(|v| v.elems().ok())
                    .flatten()
                    .filter(|x| !u.lists(x))
                    .collect();
                widen_univ(u, out, path, "member", notes);
            }
            // a member's open integer side, as a scalar's, moves out to Init's members
            Ty::Sparse { elem, .. } => {
                let sub: Vec<Value> = vals
                    .iter()
                    .filter_map(|v| v.elems().ok())
                    .flatten()
                    .collect();
                elem.fit_init(slack, &format!("{path}{{_}}"), &refs(&sub), notes);
            }
            Ty::Bool | Ty::Dyn => {}
        }
    }

    /// Whether [`Self::fit_init`] can change this type: only an integer's bounds, a universe's
    /// values and a sequence's length bound take in Init's values, so a type with none of them
    /// beneath it skips gathering Init's values for each of its parts
    fn fits_from_init(&self) -> bool {
        match self {
            Ty::Int { .. } | Ty::Enum(_) | Ty::Set(_) | Ty::Seq { .. } => true,
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => fs.iter().any(|(_, t)| t.fits_from_init()),
            Ty::Fun(kv) => kv.iter().any(|(_, t)| t.fits_from_init()),
            Ty::Map { val, .. } => val.fits_from_init(),
            Ty::Sparse { elem, .. } => elem.fits_from_init(),
            Ty::Bool | Ty::Dyn => false,
        }
    }

    /// Fills integer bounds the type and constraints left open: `slack` bits counted from
    /// the known side, or centred on zero when neither side is known. A sequence without a
    /// length bound gets the elements `seq_words` words hold, when given; a sparse set without
    /// a Cardinality bound gets `set_cap` members (default `DEFAULT_SET_CAP`)
    pub fn close(
        &mut self,
        slack: u32,
        seq_words: Option<u32>,
        set_cap: Option<u32>,
        path: &str,
        notes: &mut Vec<String>,
    ) -> R<()> {
        self.close_in(slack, seq_words, set_cap, path, notes, Room::Leaves)
    }

    fn close_in(
        &mut self,
        slack: u32,
        seq_words: Option<u32>,
        set_cap: Option<u32>,
        path: &str,
        notes: &mut Vec<String>,
        room: Room,
    ) -> R<()> {
        match self {
            Ty::Int { lo, hi, .. } => {
                let span = (1i64 << slack) - 1;
                match (*lo, *hi) {
                    (Some(_), Some(_)) => {}
                    (Some(l), None) => {
                        let h = tlc_side(l + span, l);
                        *hi = Some(h);
                        notes.push(format!(
                            "{path}: no upper bound; encoded up to {h} (overflow is detected)"
                        ));
                    }
                    (None, Some(h)) => {
                        let l = tlc_side(h - span, h);
                        *lo = Some(l);
                        notes.push(format!(
                            "{path}: no lower bound; encoded down to {l} (overflow is detected)"
                        ));
                    }
                    (None, None) => {
                        *lo = Some(-(1 << (slack - 1)));
                        *hi = Some((1 << (slack - 1)) - 1);
                        notes.push(format!("{path}: unbounded; encoded as {slack}-bit signed (overflow is detected)"));
                    }
                }
                Ok(())
            }
            Ty::Rec(fs) => fs.iter_mut().try_for_each(|(n, t)| {
                t.close_in(
                    slack,
                    seq_words,
                    set_cap,
                    &format!("{path}.{n}"),
                    notes,
                    room,
                )
            }),
            // every field shares the one word the shape index takes its bits from, so a
            // sequence with no length bound gets the room the other fields leave, split
            // evenly between such sequences
            Ty::Var { shapes, fields } => {
                let mut open = Vec::new();
                for (i, (n, t)) in fields.iter_mut().enumerate() {
                    let p = format!("{path}.{n}");
                    match t {
                        Ty::Seq {
                            elem, cap: None, ..
                        } => {
                            elem.close_in(
                                slack,
                                seq_words,
                                set_cap,
                                &format!("{p}[_]"),
                                notes,
                                Room::OneWord,
                            )?;
                            open.push(i);
                        }
                        t => t.close_in(slack, seq_words, set_cap, &p, notes, Room::OneWord)?,
                    }
                }
                if open.is_empty() {
                    return Ok(());
                }
                let mut used = clog2(shapes.len() as u128);
                for (i, (_, t)) in fields.iter().enumerate() {
                    if !open.contains(&i) {
                        used = used.saturating_add(t.width()?);
                    }
                }
                let share = 64u32.saturating_sub(used) / open.len() as u32;
                for i in open {
                    let (n, t) = &mut fields[i];
                    let Ty::Seq { elem, cap, .. } = t else {
                        unreachable!()
                    };
                    let ew = elem.width()?;
                    let fit = seq_fit(ew, share);
                    if fit == 0 {
                        return Err(format!(
                            "{path}.{n}: a sequence needs a length bound, such as `Len(...) <= k` in an invariant or CONSTRAINT; the record's other fields leave its {ew}-bit elements no room in a word"
                        ).into());
                    }
                    *cap = Some(fit);
                    notes.push(format!(
                        "{path}.{n}: no length bound; encoded up to length {fit} (overflow is detected)"
                    ));
                }
                Ok(())
            }
            Ty::Fun(kv) => kv.iter_mut().try_for_each(|(k, t)| {
                t.close_in(
                    slack,
                    seq_words,
                    set_cap,
                    &format!("{path}[{k}]"),
                    notes,
                    room,
                )
            }),
            Ty::Seq { elem, cap, .. } => {
                let nested = matches!(&**elem, Ty::Seq { cap: None, .. });
                elem.close_in(
                    slack,
                    seq_words,
                    set_cap,
                    &format!("{path}[_]"),
                    notes,
                    Room::OneWord,
                )?;
                if cap.is_none() {
                    // like an unbounded int: the longest sequence one word holds, or two
                    // words when one holds too few to be likely enough, or the words
                    // `--seq-words` gives, with Append's overflow check stopping a run that
                    // outgrows it
                    let ew = elem.width()?;
                    let mut fit = seq_fit(ew, 64);
                    if ew <= 64 && room == Room::Leaves {
                        match seq_words {
                            Some(n) => fit = seq_fit(ew, 64 * n.clamp(1, MAX_SEQ_WORDS)),
                            None if fit < MIN_UNBOUNDED_SEQ => fit = fit.max(seq_fit(ew, 128)),
                            None => {}
                        }
                    }
                    // a sequence of unbounded sequences that holds one of them overflows
                    // on its second Append, so it is refused like one that holds none
                    if fit == 0 || (fit == 1 && nested) {
                        return Err(format!(
                            "{path}: a sequence needs a length bound, such as `Len(...) <= k` in an invariant or CONSTRAINT; its {ew}-bit elements leave no room for one in a word"
                        ).into());
                    }
                    *cap = Some(fit);
                    notes.push(format!(
                        "{path}: no length bound; encoded up to length {fit} (overflow is detected)"
                    ));
                }
                Ok(())
            }
            Ty::Map { val, .. } => {
                val.close(slack, seq_words, set_cap, &format!("{path}[_]"), notes)
            }
            Ty::Sparse { elem, cap, .. } => {
                elem.close(slack, seq_words, set_cap, &format!("{path}{{_}}"), notes)?;
                if cap.is_none() {
                    let chosen = set_cap
                        .map(|n| (n as usize).min(MAX_SET_CAP - 1))
                        .unwrap_or(DEFAULT_SET_CAP);
                    *cap = Some(chosen);
                    notes.push(format!(
                        "{path}: no Cardinality bound; encoded up to {chosen} members (overflow is detected)"
                    ));
                }
                Ok(())
            }
            Ty::Bool | Ty::Enum(_) | Ty::Set(_) | Ty::Dyn => Ok(()),
        }
    }
}

impl Ty {
    /// Whether a sparse set in this type has members with an integer bound still open, as
    /// `of_set` leaves a `SUBSET` infinite in its integers for `close` to give bits
    pub fn holds_open_sparse(&self) -> bool {
        fn open(t: &Ty, member: bool) -> bool {
            match t {
                Ty::Int { lo, hi, .. } => member && (lo.is_none() || hi.is_none()),
                Ty::Sparse { elem, .. } => open(elem, true),
                Ty::Rec(fs) | Ty::Var { fields: fs, .. } => fs.iter().any(|(_, t)| open(t, member)),
                Ty::Fun(kv) => kv.iter().any(|(_, t)| open(t, member)),
                Ty::Seq { elem, .. } => open(elem, member),
                Ty::Map { val, .. } => open(val, member),
                Ty::Bool | Ty::Enum(_) | Ty::Set(_) | Ty::Dyn => false,
            }
        }
        open(self, false)
    }

    /// Whether a sparse set is part of this type
    pub fn holds_sparse(&self) -> bool {
        match self {
            Ty::Sparse { .. } => true,
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => fs.iter().any(|(_, t)| t.holds_sparse()),
            Ty::Fun(kv) => kv.iter().any(|(_, t)| t.holds_sparse()),
            Ty::Seq { elem, .. } => elem.holds_sparse(),
            Ty::Map { val, .. } => val.holds_sparse(),
            Ty::Int { .. } | Ty::Bool | Ty::Enum(_) | Ty::Set(_) | Ty::Dyn => false,
        }
    }

    /// Turns every bitset over a universe wider than `MAX_SET_BITS` into a sparse set of its
    /// members, typed by `elem_of`
    pub fn sparsify(&mut self, order: &crate::stage::TlcOrder, path: &str) -> R<()> {
        match self {
            Ty::Set(u) if u.len() > MAX_SET_BITS => {
                let elem = Ty::elem_of(order, &u.list).map_err(|m| {
                    format!(
                        "{path}: a set over {} values is too wide for a bitset (limit {MAX_SET_BITS}), and its members have no packed type for a sparse set: {m}",
                        u.len()
                    )
                })?;
                *self = Ty::Sparse {
                    elem: Box::new(elem),
                    cap: None,
                };
                Ok(())
            }
            Ty::Rec(fs) | Ty::Var { fields: fs, .. } => fs
                .iter_mut()
                .try_for_each(|(n, t)| t.sparsify(order, &format!("{path}.{n}"))),
            Ty::Fun(kv) => kv
                .iter_mut()
                .try_for_each(|(k, t)| t.sparsify(order, &format!("{path}[{k}]"))),
            _ => Ok(()),
        }
    }

    /// A packed type holding every value of a universe, whose order keys follow value order:
    /// integers, Booleans and enums, records with one field set, and tuples of one length,
    /// each built from those
    pub fn elem_of(order: &crate::stage::TlcOrder, list: &[Value]) -> R<Ty> {
        Self::member_type(order, list, MemberUse::SparseKey)
    }

    /// The type for decoding packed set members by position, including fixed-domain functions
    pub(crate) fn quant_member_type(order: &crate::stage::TlcOrder, list: &[Value]) -> R<Ty> {
        Self::member_type(order, list, MemberUse::Quantifier)
    }

    fn member_type(order: &crate::stage::TlcOrder, list: &[Value], usage: MemberUse) -> R<Ty> {
        let Some(first) = list.first() else {
            return Err("an empty universe".into());
        };
        let column = |f: &dyn Fn(&Value) -> Option<Value>| -> R<Ty> {
            let vals: Option<Vec<Value>> = list.iter().map(f).collect();
            let vals = vals.ok_or("members of different shapes")?;
            let Value::Set(vals) = Value::stage_listed(vals) else {
                unreachable!()
            };
            Self::member_type(order, &vals, usage)
        };
        let t = match first {
            Value::Int(_) if list.iter().all(|x| matches!(x, Value::Int(_))) => {
                let lo = list.iter().map(|x| x.as_int().unwrap()).min().unwrap();
                let hi = list.iter().map(|x| x.as_int().unwrap()).max().unwrap();
                Ty::int_range(lo, hi)
            }
            Value::Bool(_) if list.iter().all(|x| matches!(x, Value::Bool(_))) => Ty::Bool,
            Value::Rec(_, _) if list.iter().all(|x| matches!(x, Value::Rec(_, _))) => {
                // records of several field sets: each set's records typed alone, joined
                let mut groups: Vec<(Vec<String>, Vec<Value>)> = Vec::new();
                for x in list {
                    let Value::Rec(fs, _) = x else { unreachable!() };
                    let names: Vec<String> = fs.iter().map(|(n, _)| n.to_string()).collect();
                    match groups.iter_mut().find(|(m, _)| *m == names) {
                        Some((_, xs)) => xs.push(x.clone()),
                        None => groups.push((names, vec![x.clone()])),
                    }
                }
                if groups.len() == 1 {
                    Self::rec_of(order, list, usage)?
                } else {
                    let mut acc: Option<Ty> = None;
                    for (_, xs) in groups {
                        let Value::Set(xs) = Value::stage_listed(xs) else {
                            unreachable!()
                        };
                        let t = Self::rec_of(order, &xs, usage)?;
                        acc = Some(match acc {
                            None => t,
                            Some(a) => a
                                .union(order, &t)
                                .ok_or("records whose fields' types differ")?,
                        });
                    }
                    acc.unwrap()
                }
            }
            // the cursor follows the universe in TLC order, independent of the function code
            Value::Fun(first, _) if matches!(usage, MemberUse::Quantifier) && !first.is_empty() => {
                let mut out = Vec::new();
                for (i, (key, _)) in first.iter().enumerate() {
                    let t = column(&|x| match x {
                        Value::Fun(kv, _) if kv.len() == first.len() && kv[i].0 == *key => {
                            Some(kv[i].1.clone())
                        }
                        _ => None,
                    })?;
                    out.push((key.clone(), t));
                }
                Ty::Fun(out)
            }
            Value::Seq(t0, _) if !t0.is_empty() => {
                let mut out = Vec::new();
                for i in 0..t0.len() {
                    let t = column(&|x| match x {
                        Value::Seq(t, _) if t.len() == t0.len() => Some(t[i].clone()),
                        _ => None,
                    })?;
                    out.push((Value::Int(i as i64 + 1), t));
                }
                Ty::Fun(out)
            }
            Value::Str(_) | Value::Model(_)
                if list
                    .iter()
                    .all(|x| matches!(x, Value::Str(_) | Value::Model(_))) =>
            {
                Ty::Enum(Rc::new(Univ::new(list.to_vec())))
            }
            // sets as bitsets over every member any of them holds
            Value::Set(_) if list.iter().all(|x| matches!(x, Value::Set(_))) => {
                let mut all = Vec::new();
                for x in list {
                    all.extend(x.elems()?);
                }
                let Value::Set(all) = Value::stage_listed(all) else {
                    unreachable!()
                };
                Ty::Set(Rc::new(Univ::new(all.to_vec())))
            }
            _ => return Err(format!("{first} and its kind of members").into()),
        };
        t.key_segments()?;
        Ok(t)
    }

    /// The record type holding every record of `list`, which share one field set
    fn rec_of(order: &crate::stage::TlcOrder, list: &[Value], usage: MemberUse) -> R<Ty> {
        let Some(Value::Rec(f0, _)) = list.first() else {
            unreachable!()
        };
        let column = |f: &dyn Fn(&Value) -> Option<Value>| -> R<Ty> {
            let vals: Option<Vec<Value>> = list.iter().map(f).collect();
            let vals = vals.ok_or("members of different shapes")?;
            let Value::Set(vals) = Value::stage_listed(vals) else {
                unreachable!()
            };
            Self::member_type(order, &vals, usage)
        };
        let mut out = Vec::new();
        for (n, _) in f0 {
            let t = column(&|x| match x {
                Value::Rec(fs, _) if fs.len() == f0.len() => {
                    fs.iter().find(|(m, _)| m == n).map(|(_, v)| v.clone())
                }
                _ => None,
            })?;
            out.push((n.to_string(), t));
        }
        order.sort_fields(&mut out);
        Ok(Ty::Rec(out))
    }

    /// The leaves of a packed value in its encoding, most significant first in TLC's value
    /// order: a record's fields by name, a function's values by key, so comparing the
    /// concatenated keys of the leaves compares the values. An integer's code counts up
    /// from its least value, a Boolean's is FALSE then TRUE, an enum's is its index in a
    /// universe listed in value order, and a bitset's bits follow that order too
    pub fn key_segments(&self) -> R<Vec<KeySeg>> {
        fn walk(t: &Ty, base: u32, out: &mut Vec<KeySeg>) -> R<()> {
            match t {
                Ty::Int { .. } | Ty::Bool | Ty::Enum(_) => {
                    let w = t.width()?;
                    if w > 0 {
                        out.push(KeySeg::Bits { off: base, w });
                    }
                }
                Ty::Set(u) => {
                    if !u.is_empty() {
                        out.push(KeySeg::Set {
                            off: base,
                            n: u.len() as u32,
                        });
                    }
                }
                Ty::Rec(_) | Ty::Fun(_) | Ty::Var { .. } => {
                    let mut off = base;
                    let kids: Vec<(Option<&Value>, &Ty)> = match t {
                        Ty::Rec(fs) => fs.iter().map(|(_, t)| (None, t)).collect(),
                        Ty::Fun(kv) => kv.iter().map(|(k, t)| (Some(k), t)).collect(),
                        // the field set's index first, as records of fewer fields and then
                        // of lesser field names come first, then the fields; two records of
                        // one field set lack the same fields, which are zero in both
                        Ty::Var { shapes, fields } => {
                            let w = clog2(shapes.len() as u128);
                            if w > 0 {
                                out.push(KeySeg::Bits { off, w });
                            }
                            off += w;
                            fields.iter().map(|(_, t)| (None, t)).collect()
                        }
                        _ => unreachable!(),
                    };
                    let mut placed = Vec::new();
                    for (k, ft) in kids {
                        placed.push((k, ft, off));
                        off += ft.width()?;
                    }
                    placed.sort_by(|a, b| a.0.cmp(&b.0));
                    for (_, ft, off) in placed {
                        walk(ft, off, out)?;
                    }
                }
                Ty::Sparse { .. } => {
                    return Err(format!(
                        "a set whose members are sets over more than {MAX_SET_BITS} values"
                    )
                    .into());
                }
                _ => return Err(format!("{t:?} has no order-preserving packing").into()),
            }
            Ok(())
        }
        // first, so the walk's offsets stay within the word
        if self.width()? > 64 {
            return Err(format!("{} bits do not fit one word", self.width()?).into());
        }
        let mut out = Vec::new();
        walk(self, 0, &mut out)?;
        let kw: u32 = out.iter().map(KeySeg::width).sum();
        if kw > 64 {
            return Err(format!("an order key of {kw} bits does not fit one word").into());
        }
        Ok(out)
    }

    /// Each leaf of a member's order key with the key offset it lands at, the first leaf
    /// in the key's top bits
    pub fn key_perm(&self) -> R<Vec<(KeySeg, u32)>> {
        let segs = self.key_segments()?;
        let total: u32 = segs.iter().map(KeySeg::width).sum();
        let mut out = Vec::new();
        let mut used = 0;
        for seg in segs {
            used += seg.width();
            out.push((seg, total - used));
        }
        Ok(out)
    }

    /// The width of a member's order key in a sparse set's slot
    pub fn key_width(&self) -> R<u32> {
        Ok(self.key_segments()?.iter().map(KeySeg::width).sum())
    }
}

/// One leaf of a packed value as it is placed in an order key (`Ty::key_segments`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeySeg {
    /// `w` bits at `off`, which compare as an unsigned number
    Bits { off: u32, w: u32 },
    /// A bitset of `n` members at `off`. TLC orders sets by size, then by the least member
    /// in which they differ, the set holding it first, so its key is the member count over
    /// the complement of the bits reversed: of two sets of one size, the one holding the
    /// least differing member then has the lower key
    Set { off: u32, n: u32 },
}

impl KeySeg {
    /// The bits this leaf takes in the key
    pub fn width(&self) -> u32 {
        match *self {
            KeySeg::Bits { w, .. } => w,
            KeySeg::Set { n, .. } => clog2(n as u128 + 1) + n,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    Key(Value),
    Field(String),
}

/// Where one scalar leaf lives: word, bit offset, width
#[derive(Clone, Copy, Debug)]
pub struct Pos {
    pub id: usize,
    pub w: usize,
    pub off: u32,
    pub width: u32,
}

/// A variable's type with every leaf placed
#[derive(Clone, Debug)]
pub enum Lay {
    /// Int, Bool, Enum or Seq, stored whole in one leaf
    Leaf(Pos, Ty),
    /// a sequence wider than a word, one leaf per word from the lowest: each but the last
    /// fills a word, and the last holds the rest
    Wide(Vec<Pos>, Ty),
    /// a bitset split into chunks of at most 64 elements
    Set(Rc<Univ>, Vec<Pos>),
    /// a sparse set (`Ty::Sparse`): its member count, then one leaf per member slot
    Sparse(Rc<Ty>, Pos, Vec<Pos>),
    Rec(Vec<(String, Lay)>),
    Fun(Vec<(Value, Lay)>),
    /// a map's domain as bitset chunks over `keys`, then each key's value in one leaf of
    /// type `val`, zero where the key is outside the domain
    Map {
        keys: Rc<Univ>,
        dom: Vec<Pos>,
        vals: Vec<Pos>,
        val: Ty,
    },
}

pub struct Layout {
    pub vars: Vec<(String, Lay)>,
    pub words: usize,
    /// one line per leaf, for the generated file's header
    pub table: Vec<String>,
    /// Why the model computes values in the interned arena though no variable holds one: a
    /// runtime set whose members have no packed type, which the state never stores
    pub arena_temps: Option<String>,
}

impl Lay {
    /// Whether a leaf under this node holds an interned handle (`Ty::Dyn`)
    pub fn holds_dyn(&self) -> bool {
        match self {
            Lay::Leaf(_, t) => matches!(t, Ty::Dyn),
            Lay::Wide(..) | Lay::Set(..) | Lay::Sparse(..) | Lay::Map { .. } => false,
            Lay::Rec(xs) => xs.iter().any(|(_, l)| l.holds_dyn()),
            Lay::Fun(xs) => xs.iter().any(|(_, l)| l.holds_dyn()),
        }
    }

    /// Whether a sparse set (`Ty::Sparse`) lies under this node
    pub fn holds_sparse(&self) -> bool {
        match self {
            Lay::Sparse(..) => true,
            Lay::Leaf(..) | Lay::Wide(..) | Lay::Set(..) | Lay::Map { .. } => false,
            Lay::Rec(xs) => xs.iter().any(|(_, l)| l.holds_sparse()),
            Lay::Fun(xs) => xs.iter().any(|(_, l)| l.holds_sparse()),
        }
    }

    /// The set elements under this node: how many values its bitsets range over, or slots
    /// its sparse sets hold, which is what a set operation over it unrolls per
    pub fn set_bits(&self) -> usize {
        match self {
            Lay::Leaf(..) | Lay::Wide(..) => 0,
            Lay::Set(u, _) => u.len(),
            Lay::Sparse(_, _, ps) => ps.len(),
            Lay::Map { keys, .. } => keys.len(),
            Lay::Rec(xs) => xs.iter().map(|(_, l)| l.set_bits()).sum(),
            Lay::Fun(xs) => xs.iter().map(|(_, l)| l.set_bits()).sum(),
        }
    }

    /// Raises every leaf id under this node by `by`, for a layout built apart from the state's
    /// whose ids must not repeat the state's
    pub fn shift_ids(&mut self, by: usize) {
        match self {
            Lay::Leaf(p, _) => p.id += by,
            Lay::Wide(ps, _) => ps.iter_mut().for_each(|p| p.id += by),
            Lay::Set(_, ps) => ps.iter_mut().for_each(|p| p.id += by),
            Lay::Sparse(_, n, ps) => {
                n.id += by;
                ps.iter_mut().for_each(|p| p.id += by);
            }
            Lay::Map { dom, vals, .. } => dom.iter_mut().chain(vals).for_each(|p| p.id += by),
            Lay::Rec(xs) => xs.iter_mut().for_each(|(_, l)| l.shift_ids(by)),
            Lay::Fun(xs) => xs.iter_mut().for_each(|(_, l)| l.shift_ids(by)),
        }
    }
    /// Every leaf position under this node
    pub fn positions(&self, out: &mut Vec<Pos>) {
        match self {
            Lay::Leaf(p, _) => out.push(*p),
            Lay::Wide(ps, _) => out.extend(ps.iter().copied()),
            Lay::Set(_, ps) => out.extend(ps.iter().copied()),
            Lay::Sparse(_, n, ps) => {
                out.push(*n);
                out.extend(ps.iter().copied());
            }
            Lay::Rec(xs) => xs.iter().for_each(|(_, l)| l.positions(out)),
            Lay::Fun(xs) => xs.iter().for_each(|(_, l)| l.positions(out)),
            Lay::Map { dom, vals, .. } => out.extend(dom.iter().chain(vals).copied()),
        }
    }
}

impl Layout {
    /// Whether the model's code reads or writes the interned arena, for a variable or a
    /// temporary
    pub fn uses_arena(&self) -> bool {
        self.arena_temps.is_some() || self.vars.iter().any(|(_, l)| l.holds_dyn())
    }

    /// The used bits of a state that packs into one word of its own, which is then its own
    /// visited-set key (`DENSE_KEY_BITS`): None for a state of several words or of none, one
    /// whose word is full, or one holding an interned handle or a sparse set, whose words a
    /// dense search does not take as keys
    pub fn dense_key_bits(&self) -> Option<u32> {
        if self.words != 1 || self.uses_arena() || self.vars.iter().any(|(_, l)| l.holds_sparse()) {
            return None;
        }
        Some(self.used_bits(0)).filter(|b| (1..64).contains(b))
    }

    /// The number of bits used in word `w`
    pub fn used_bits(&self, w: usize) -> u32 {
        let mut ps = Vec::new();
        self.vars.iter().for_each(|(_, l)| l.positions(&mut ps));
        ps.iter()
            .filter(|p| p.w == w)
            .map(|p| p.off + p.width)
            .max()
            .unwrap_or(0)
    }

    pub fn build(vars: &[(String, Ty)]) -> R<Layout> {
        // first pass: shape and leaf widths, with placeholder positions
        let mut leaves: Vec<(u32, String)> = Vec::new();
        fn shape(t: &Ty, path: String, leaves: &mut Vec<(u32, String)>) -> R<Lay> {
            Ok(match t {
                Ty::Rec(fs) => Lay::Rec(
                    fs.iter()
                        .map(|(n, t)| Ok((n.clone(), shape(t, format!("{path}.{n}"), leaves)?)))
                        .collect::<R<_>>()?,
                ),
                Ty::Fun(kv) => Lay::Fun(
                    kv.iter()
                        .map(|(k, t)| Ok((k.clone(), shape(t, format!("{path}[{k}]"), leaves)?)))
                        .collect::<R<_>>()?,
                ),
                Ty::Map { keys, val } => {
                    if keys.len() > MAX_SET_BITS {
                        return Err(format!(
                            "{path}: a function over a universe of {} keys is too wide to pack (limit {MAX_SET_BITS})",
                            keys.len()
                        ).into());
                    }
                    let vw = val.width()?;
                    if vw > 64 {
                        return Err(format!(
                            "{path}: a function whose domain varies, with {vw}-bit values that do not fit one word"
                        ).into());
                    }
                    let mut dom = Vec::new();
                    for c in 0..keys.words() {
                        let width = (keys.len() - 64 * c).min(64) as u32;
                        dom.push(Pos {
                            id: leaves.len(),
                            w: 0,
                            off: 0,
                            width,
                        });
                        leaves.push((
                            width,
                            format!(
                                "{path} (domain bits {}..{})",
                                64 * c,
                                64 * c + width as usize
                            ),
                        ));
                    }
                    let mut vals = Vec::new();
                    for k in &keys.list {
                        vals.push(Pos {
                            id: leaves.len(),
                            w: 0,
                            off: 0,
                            width: vw,
                        });
                        leaves.push((vw, format!("{path}[{k}]")));
                    }
                    Lay::Map {
                        keys: keys.clone(),
                        dom,
                        vals,
                        val: (**val).clone(),
                    }
                }
                Ty::Set(u) => {
                    if u.len() > MAX_SET_BITS {
                        return Err(format!(
                            "{path}: a set over a universe of {} values is too wide to pack as a bitset (limit {MAX_SET_BITS})",
                            u.len()
                        ).into());
                    }
                    let mut ps = Vec::new();
                    for c in 0..u.words() {
                        let width = (u.len() - 64 * c).min(64) as u32;
                        ps.push(Pos {
                            id: leaves.len(),
                            w: 0,
                            off: 0,
                            width,
                        });
                        leaves.push((
                            width,
                            format!("{path} (set bits {}..{})", 64 * c, 64 * c + width as usize),
                        ));
                    }
                    Lay::Set(u.clone(), ps)
                }
                Ty::Seq { elem, .. } if t.is_wide() => {
                    let width = t.width()?;
                    if width > MAX_SEQ_BITS {
                        return Err(format!(
                            "{path}: a sequence of {width} bits does not fit {MAX_SEQ_WORDS} words"
                        )
                        .into());
                    }
                    let ew = elem.width()?;
                    if ew > 64 {
                        return Err(format!(
                            "{path}: a sequence of {ew}-bit elements, which do not fit one word"
                        )
                        .into());
                    }
                    let mut part = |from: u32, to: u32| {
                        let p = Pos {
                            id: leaves.len(),
                            w: 0,
                            off: 0,
                            width: to - from,
                        };
                        leaves.push((to - from, format!("{path} (bits {from}..{to})")));
                        p
                    };
                    let ps = (0..width.div_ceil(64))
                        .map(|k| part(64 * k, (64 * k + 64).min(width)))
                        .collect();
                    Lay::Wide(ps, t.clone())
                }
                Ty::Sparse { elem, cap, .. } => {
                    let cap =
                        cap.ok_or_else(|| format!("{path}: a sparse set without a capacity"))?;
                    if cap > MAX_SET_CAP {
                        return Err(format!(
                            "{path}: a sparse set of {cap} slots is over the {MAX_SET_CAP} one may have, a `Cardinality` bound of at most {}",
                            MAX_SET_CAP - 1
                        ).into());
                    }
                    // a slot holds a member's order key, which key_segments fits in a word
                    let ew = elem.key_width().map_err(|m| format!("{path}: {m}"))?;
                    let mut leaf = |width: u32, what: String| {
                        let p = Pos {
                            id: leaves.len(),
                            w: 0,
                            off: 0,
                            width,
                        };
                        leaves.push((width, what));
                        p
                    };
                    let n = leaf(clog2(cap as u128 + 1), format!("{path} (member count)"));
                    let ps = (0..cap)
                        .map(|i| leaf(ew, format!("{path} (member {i})")))
                        .collect();
                    Lay::Sparse(Rc::new(t.clone()), n, ps)
                }
                _ => {
                    let width = t.width()?;
                    if width > 64 {
                        return Err(format!("{path}: {width} bits do not fit one word").into());
                    }
                    let p = Pos {
                        id: leaves.len(),
                        w: 0,
                        off: 0,
                        width,
                    };
                    leaves.push((width, path));
                    Lay::Leaf(p, t.clone())
                }
            })
        }
        let mut lays = Vec::new();
        for (n, t) in vars {
            lays.push((n.clone(), shape(t, n.clone(), &mut leaves)?));
        }

        // first-fit decreasing; zero-width leaves hold a constant and take no space
        let mut order: Vec<usize> = (0..leaves.len()).collect();
        order.sort_by(|a, b| leaves[*b].0.cmp(&leaves[*a].0).then(a.cmp(b)));
        let mut used: Vec<u32> = Vec::new();
        let mut place = vec![(0usize, 0u32); leaves.len()];
        for i in order {
            let width = leaves[i].0;
            if width == 0 {
                continue;
            }
            let w = match used.iter().position(|u| u + width <= 64) {
                Some(w) => w,
                None => {
                    used.push(0);
                    used.len() - 1
                }
            };
            place[i] = (w, used[w]);
            used[w] += width;
        }
        fn fix(l: &mut Lay, place: &[(usize, u32)]) {
            match l {
                Lay::Leaf(p, _) => (p.w, p.off) = place[p.id],
                Lay::Wide(ps, _) => ps.iter_mut().for_each(|p| (p.w, p.off) = place[p.id]),
                Lay::Set(_, ps) => ps.iter_mut().for_each(|p| (p.w, p.off) = place[p.id]),
                Lay::Sparse(_, n, ps) => {
                    (n.w, n.off) = place[n.id];
                    ps.iter_mut().for_each(|p| (p.w, p.off) = place[p.id]);
                }
                Lay::Rec(fs) => fs.iter_mut().for_each(|(_, l)| fix(l, place)),
                Lay::Fun(kv) => kv.iter_mut().for_each(|(_, l)| fix(l, place)),
                Lay::Map { dom, vals, .. } => dom
                    .iter_mut()
                    .chain(vals.iter_mut())
                    .for_each(|p| (p.w, p.off) = place[p.id]),
            }
        }
        for (_, l) in &mut lays {
            fix(l, &place);
        }
        let mut table: Vec<(usize, u32, String)> = leaves
            .iter()
            .enumerate()
            .filter(|(_, (w, _))| *w > 0)
            .map(|(i, (w, p))| (place[i].0, place[i].1, format!("{p}: {w} bits")))
            .collect();
        table.sort();
        Ok(Layout {
            vars: lays,
            words: used.len().max(1),
            table: table
                .into_iter()
                .map(|(w, o, s)| format!("word {w} bit {o:2}: {s}"))
                .collect(),
            arena_temps: None,
        })
    }
}

/// A change of representation that can make other operations impossible to stage
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Widening {
    /// A leaf also assigned values of other kinds
    Enum(String),
    /// A tuple or sequence assigned a function with a runtime domain
    Map(String),
}

/// Representation changes by inferred path such as `r.val` or `f[_]`
#[derive(Clone, Debug, Default)]
pub struct Promotion {
    /// Changes that failed to generate, leaving the original runtime checks in force
    pub stay: BTreeSet<Widening>,
    /// Changes made in this pass
    pub made: BTreeSet<Widening>,
    /// Inferred universes, by tag, held to the integer room Init gives them (see `univ::IntRoom`)
    pub held: BTreeSet<String>,
}

/// A bound `far` placed past `from` for an open side, kept within TLC's 32-bit integers but
/// never short of `from`: no value past them reaches a state, since computing one is TLC's
/// overflow error, which the model raises first
fn tlc_side(far: i64, from: i64) -> i64 {
    let (lo, hi) = (i64::from(i32::MIN), i64::from(i32::MAX));
    if far >= from {
        far.min(hi).max(from)
    } else {
        far.max(lo).min(from)
    }
}

/// Each of `xs`, borrowed
/// Takes the initial `out` values (or set members, as `what` says) outside the declared
/// universe `u` into it, so an initial state outside an invariant's set is encoded and the
/// violation TLC reports is checked. An inferred universe holds Init's values already
fn widen_univ(u: &mut Rc<Univ>, out: Vec<Value>, path: &str, what: &str, notes: &mut Vec<String>) {
    let Some(first) = out.first() else { return };
    if u.tag.is_some() {
        return;
    }
    notes.push(format!(
        "{path}: an initial {what} {first} is outside the invariant's set; encoded with it so the violation is checked"
    ));
    let mut list = u.list.clone();
    list.extend(out);
    *u = Rc::new(Univ::new(list));
}

fn refs(xs: &[Value]) -> Vec<&Value> {
    xs.iter().collect()
}
