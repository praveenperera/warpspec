//! Constant TLA+ values, known when the model is generated
//!
//! Sets are kept sorted and deduplicated, records sorted by field name, a function whose
//! domain is 1..n is stored as a tuple, and one whose domain is a nonempty set of strings
//! as a record, so derived equality is TLA+ equality as TLC decides it.
//! Infinite or large sets that are only ever tested for membership stay symbolic
//!
//! Values are ordered as TLC orders them, which decides `CHOOSE` and the order sets are
//! listed and ranged over: tuples, records, functions and sets by size first, then
//! element by element (a record's names before its values, a function's domain before
//! its values), and tuples, records and functions against each other as functions. An
//! untyped model value comes before any other value. Strings, record names and model
//! values stay in lexicographic order where TLC uses the order it first saw them in, and
//! values of other different kinds, which TLC stops on comparing, keep a fixed order

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CV {
    Bool(bool),
    Int(i64),
    Str(String),
    /// a model value from the cfg
    Model(String),
    /// a sequence, or any function with domain 1..n
    Tup(Vec<CV>),
    Rec(Vec<(String, CV)>),
    Fun(Vec<(CV, CV)>),
    Set(Vec<CV>),
    Sym(Box<Sym>),
}

/// A set described rather than listed
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sym {
    Nat,
    Int,
    Str,
    Seq(CV),
    FuncSet(CV, CV),
    Subset(CV),
    RecSet(Vec<(String, CV)>),
    Product(Vec<CV>),
    /// a union with an infinite operand, such as `Int \cup {NULL}`: two or more sets, none of
    /// them itself a union, which is only ever tested for membership
    Cup(Vec<CV>),
    /// `a \ b` with `a` infinite and `b` listed, such as `Nat \ {0}`, which is only ever
    /// tested for membership, as TLC tests it: in `a` and not in `b`
    Diff(CV, CV),
    /// `Permutations(b)` of a listed set too large to list its bijections, which is only
    /// tested for membership and counted
    Perms(CV),
    /// TLC's `Any`, which every value is a member of and which is never enumerated
    Any,
}

pub type R<T> = Result<T, String>;

/// How TLC holds a set, which the value alone does not show: a listed set may be a
/// `SetEnumValue`, an `IntervalValue`, or a set TLC keeps lazily and the generator lists,
/// such as a small SUBSET. It decides how `\cup` joins two sets (`OPCODE_cup`) and how a
/// function built on the set looks a key up (`FcnRcdValue` on an interval or listed)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetRep {
    /// `a..b`, an `IntervalValue`
    Interval,
    /// A literal, a set map, a filter or a `\cap` or `\` of a reducible set, or a union
    /// of two reducible sets: a `SetEnumValue`
    Enum,
    /// Any other set, such as SUBSET, a product, a function or record set or a union with
    /// a lazy part, which TLC tests with the set's own membership test
    Lazy,
}

impl SetRep {
    /// The representation a constant's form gives it where the expression that built it
    /// is not known: a listed set as a literal, a described one lazy
    pub fn of(c: &CV) -> SetRep {
        match c {
            CV::Sym(s) if matches!(**s, Sym::Perms(_)) => SetRep::Enum,
            CV::Sym(_) => SetRep::Lazy,
            _ => SetRep::Enum,
        }
    }

    /// Whether TLC merges this set with another reducible one in a union (`Reducible`)
    pub fn reducible(self) -> bool {
        matches!(self, SetRep::Interval | SetRep::Enum)
    }

    /// The representation of `a \cup b`: TLC merges two reducible sets into a literal,
    /// unless the left one is empty, which gives the right one itself, and holds a union
    /// with a lazy operand lazily (an empty reducible operand gives the lazy one itself).
    /// None where an operand's representation, or whether a reducible left one is empty
    /// beside an interval right one, is not known
    pub fn cup(a: Option<SetRep>, a_empty: Option<bool>, b: Option<SetRep>) -> Option<SetRep> {
        match (a?, b?) {
            (a, SetRep::Enum) if a.reducible() => Some(SetRep::Enum),
            (a, b) if a.reducible() && b.reducible() => {
                Some(if a_empty? { b } else { SetRep::Enum })
            }
            _ => Some(SetRep::Lazy),
        }
    }
}

/// The most elements a set may have for its SUBSET to be listed
pub const MAX_SUBSET_BASE: usize = 20;

/// The most elements a set may have for its SUBSET to be held listed rather than as `SUBSET b`:
/// each powerset then has one form, so equal sets compare, dedup and test membership as equal
pub const LISTED_SUBSET_BASE: usize = 12;

/// The most members a described finite set may have for a SUBSET of it to list it as its base
const MAX_LISTED_BASE: u128 = 1 << 16;

/// The most members a function, record or tuple set described rather than listed may have to
/// be listed: past this its members would not fit in memory, so it is refused before any is
/// built rather than exhausting memory building them
pub const MAX_LISTED: u128 = 1 << 24;

/// The start of a message for an error TLC's evaluation reports too, such as applying a
/// function outside its domain, as opposed to something the generator cannot lower
pub const EVAL_ERROR: &str = "evaluation error: ";

/// Which TLC exception class an evaluation error corresponds to, for `tla-gpu-gen --explain-error`
/// when classifying a pruned-successor invariant error in BFS: TLC's call-stack replay catches
/// `EvalException` separately from `FingerprintException`/`Throwable`, giving exit 14 for a
/// false `Assert`, exit 255 for module `EvalException`s (such as `\div`, integer overflow,
/// `Head`/`Tail`), and exit 75 for core `Tool`/`Value` errors
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalErrorKind {
    /// Core `Tool`/`Value` error (`FingerprintException` / `TLCRuntimeException`, exit 75)
    Core,
    /// Java module override `EvalException` (`Integers`, `Sequences`, `FiniteSets`, etc., exit 255)
    Module,
    /// `TLC!Assert(FALSE, _)` (`EvalException(2132)`, exit 14)
    Assert,
}

impl EvalErrorKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Module => "module",
            Self::Assert => "assert",
        }
    }
}

thread_local! {
    static LAST_EVAL_ERROR_KIND: std::cell::Cell<EvalErrorKind> =
        const { std::cell::Cell::new(EvalErrorKind::Core) };
}

pub fn eval_error(m: String) -> String {
    LAST_EVAL_ERROR_KIND.with(|k| k.set(EvalErrorKind::Core));
    format!("{EVAL_ERROR}{m}")
}

pub fn module_eval_error(m: String) -> String {
    LAST_EVAL_ERROR_KIND.with(|k| k.set(EvalErrorKind::Module));
    format!("{EVAL_ERROR}{m}")
}

pub fn last_eval_error_kind() -> EvalErrorKind {
    LAST_EVAL_ERROR_KIND.with(|k| k.get())
}

/// The type of a typed model value: TLC types a model value whose name is longer than two
/// characters with `_` second, such as `a_1`, by its first character, and stops when it
/// compares one with a value of another type
pub fn model_type(m: &str) -> Option<char> {
    let mut cs = m.chars();
    match (cs.next(), cs.next(), cs.next()) {
        (Some(c), Some('_'), Some(_)) => Some(c),
        _ => None,
    }
}

impl CV {
    /// A value that is no function tested against a set of functions: TLC holds an untyped
    /// model value outside, as it holds one outside any set, and stops on anything else rather
    /// than calling it outside, which a negation would turn into a pass
    pub(crate) fn outside_fn_set(&self) -> R<bool> {
        match self {
            CV::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if the value {self} is an element of a set of functions"
            ))),
        }
    }

    /// A value that is no tuple tested against a Cartesian product, as TLC's
    /// `SetOfTuplesValue.member` tests it: an untyped model value and a function on integers
    /// other than `1..n` are outside, and anything else stops TLC rather than being outside
    pub(crate) fn outside_product(&self) -> R<bool> {
        match self {
            CV::Model(m) if model_type(m).is_none() => Ok(false),
            CV::Model(m) => Err(eval_error(format!(
                "Attempted to check if the typed model value {m} is an element of a set of tuples"
            ))),
            CV::Fun(g) if g.iter().all(|(k, _)| matches!(k, CV::Int(_))) => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if non-tuple\n{self}\nis in the set of tuples"
            ))),
        }
    }

    /// The rank of a value's kind, which orders values of different kinds: an untyped model
    /// value first, as TLC orders it before any other value, tuples, records and functions
    /// as one kind, since TLC compares them as functions, and listed and described finite
    /// sets as one kind, since TLC compares them by their members
    pub(crate) fn kind(&self) -> u8 {
        match self {
            CV::Model(_) => 0,
            CV::Bool(_) => 1,
            CV::Int(_) => 2,
            CV::Str(_) => 3,
            CV::Tup(_) | CV::Rec(_) | CV::Fun(_) => 4,
            CV::Set(_) => 5,
            CV::Sym(_) if self.count().is_some() => 5,
            CV::Sym(_) => 6,
        }
    }

    /// How many members a finite set has, counted from its description without listing it;
    /// none for an infinite set or a count past `u128`
    pub fn count(&self) -> Option<u128> {
        fn product<'a>(mut xs: impl Iterator<Item = &'a CV>) -> Option<u128> {
            xs.try_fold(1u128, |acc, x| acc.checked_mul(x.count()?))
        }
        match self {
            CV::Set(xs) => Some(xs.len() as u128),
            CV::Sym(s) => match &**s {
                // the one function on an empty domain, whatever the codomain
                Sym::FuncSet(d, c) => match d.count()? {
                    0 => Some(1),
                    n => c.count()?.checked_pow(u32::try_from(n).ok()?),
                },
                Sym::RecSet(fs) => product(fs.iter().map(|(_, s)| s)),
                Sym::Product(ss) => product(ss.iter()),
                Sym::Subset(b) => 1u128.checked_shl(u32::try_from(b.count()?).ok()?),
                Sym::Perms(b) => (1..=b.count()?).try_fold(1u128, |acc, k| acc.checked_mul(k)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Which representation of a function a value is, to break a tie between two of them
    fn fun_form(&self) -> u8 {
        match self {
            CV::Tup(_) => 0,
            CV::Rec(_) => 1,
            _ => 2,
        }
    }

    /// The set of `xs`; a powerset of more than `LISTED_SUBSET_BASE` elements takes its
    /// `SUBSET b` form, the one `CV::powerset` gives it
    pub fn set(xs: Vec<CV>) -> CV {
        let s = CV::listed(xs);
        match s.powerset_base() {
            Some(b) if b.len() > LISTED_SUBSET_BASE => CV::Sym(Box::new(Sym::Subset(CV::Set(b)))),
            _ => s,
        }
    }

    /// The set of `xs`, listed whatever it is
    pub fn listed(mut xs: Vec<CV>) -> CV {
        xs.sort();
        xs.dedup();
        CV::Set(xs)
    }

    /// `SUBSET b`, listed when `b` is listed with at most `LISTED_SUBSET_BASE` elements and
    /// held as `SUBSET b` otherwise, so the two forms never hold the same value
    pub fn powerset(b: CV) -> CV {
        // a finite base held as a description, such as [a : {1}], is listed first, so equal
        // powersets share one base
        let b = match b {
            CV::Sym(_) if b.count().is_some_and(|n| n <= MAX_LISTED_BASE) => {
                b.elems().map(CV::Set).unwrap_or(b)
            }
            b => b,
        };
        let small = matches!(&b, CV::Set(xs) if xs.len() <= LISTED_SUBSET_BASE);
        let sub = CV::Sym(Box::new(Sym::Subset(b)));
        if !small {
            return sub;
        }
        match sub.elems() {
            Ok(xs) => CV::Set(xs),
            Err(_) => sub,
        }
    }

    /// The members of `b` when this listed set is `SUBSET b`: its members are sets, and there
    /// are 2^n of them for the n values they hold between them
    pub fn powerset_base(&self) -> Option<Vec<CV>> {
        let CV::Set(xs) = self else { return None };
        if !xs.len().is_power_of_two() {
            return None;
        }
        let mut all = Vec::new();
        for x in xs {
            let CV::Set(ys) = x else { return None };
            all.extend(ys.iter().cloned());
        }
        let CV::Set(b) = CV::listed(all) else {
            unreachable!()
        };
        (b.len() < usize::BITS as usize && xs.len() == 1 << b.len()).then_some(b)
    }

    /// TLC's `SetCupValue` of two constant sets, which tests `first` and then `second`:
    /// kept described when either is infinite, so membership follows that order, and
    /// listed when both are finite. The caller (`Gen::cup_cv`) decides which operand TLC
    /// tests first and whether TLC merges them into one listed set instead
    pub fn cup(first: CV, second: CV) -> R<CV> {
        if let (Ok(x), Ok(y)) = (first.elems(), second.elems()) {
            return Ok(CV::set(x.into_iter().chain(y).collect()));
        }
        let mut parts = Vec::new();
        for s in [first, second] {
            match s {
                CV::Sym(sym) => match *sym {
                    Sym::Cup(xs) => parts.extend(xs),
                    sym => parts.push(CV::Sym(Box::new(sym))),
                },
                CV::Set(_) => parts.push(s),
                _ => return Err(format!("union of a non-set {s}")),
            }
        }
        let mut deduped = Vec::with_capacity(parts.len());
        for p in parts {
            if !deduped.contains(&p) {
                deduped.push(p);
            }
        }
        if deduped.len() == 1 {
            return Ok(deduped.pop().unwrap());
        }
        Ok(CV::Sym(Box::new(Sym::Cup(deduped))))
    }

    pub fn rec(mut fs: Vec<(String, CV)>) -> CV {
        fs.sort_by(|a, b| a.0.cmp(&b.0));
        CV::Rec(fs)
    }

    /// A function from its graph; domain 1..n (or empty) becomes a tuple, and a nonempty
    /// domain of strings a record, as TLC makes them equal
    pub fn fun(mut kv: Vec<(CV, CV)>) -> CV {
        kv.sort_by(|a, b| a.0.cmp(&b.0));
        kv.dedup_by(|a, b| a.0 == b.0);
        let is_seq = kv
            .iter()
            .enumerate()
            .all(|(i, (k, _))| *k == CV::Int(i as i64 + 1));
        if is_seq {
            return CV::Tup(kv.into_iter().map(|(_, v)| v).collect());
        }
        if kv.iter().all(|(k, _)| matches!(k, CV::Str(_))) {
            return CV::Rec(
                kv.into_iter()
                    .map(|(k, v)| match k {
                        CV::Str(n) => (n, v),
                        _ => unreachable!(),
                    })
                    .collect(),
            );
        }
        CV::Fun(kv)
    }

    pub fn as_int(&self) -> R<i64> {
        match self {
            CV::Int(i) => Ok(*i),
            _ => Err(format!("expected an integer, got {self}")),
        }
    }

    /// The least and greatest integers anywhere in the value, through records, tuples,
    /// functions and sets; None when it holds none
    pub fn int_extent(&self) -> Option<(i64, i64)> {
        let join = |a: Option<(i64, i64)>, b: Option<(i64, i64)>| match (a, b) {
            (Some((l, h)), Some((m, k))) => Some((l.min(m), h.max(k))),
            (a, b) => a.or(b),
        };
        match self {
            CV::Int(i) => Some((*i, *i)),
            CV::Tup(xs) | CV::Set(xs) => xs.iter().map(CV::int_extent).fold(None, join),
            CV::Rec(fs) => fs.iter().map(|(_, x)| x.int_extent()).fold(None, join),
            CV::Fun(kv) => kv
                .iter()
                .map(|(k, x)| join(k.int_extent(), x.int_extent()))
                .fold(None, join),
            CV::Bool(_) | CV::Str(_) | CV::Model(_) | CV::Sym(_) => None,
        }
    }

    pub fn as_bool(&self) -> R<bool> {
        match self {
            CV::Bool(b) => Ok(*b),
            _ => Err(format!("expected a boolean, got {self}")),
        }
    }

    /// The function's graph, viewing a tuple as a function on 1..n
    pub fn graph(&self) -> Option<Vec<(CV, CV)>> {
        match self {
            CV::Fun(kv) => Some(kv.clone()),
            CV::Tup(xs) => Some(
                xs.iter()
                    .enumerate()
                    .map(|(i, v)| (CV::Int(i as i64 + 1), v.clone()))
                    .collect(),
            ),
            CV::Rec(fs) => Some(
                fs.iter()
                    .map(|(k, v)| (CV::Str(k.clone()), v.clone()))
                    .collect(),
            ),
            _ => None,
        }
    }

    pub fn apply(&self, arg: &CV) -> R<CV> {
        match (self, arg) {
            (CV::Tup(xs), CV::Int(i)) if *i >= 1 && (*i as usize) <= xs.len() => {
                Ok(xs[*i as usize - 1].clone())
            }
            (CV::Rec(fs), CV::Str(k)) => fs
                .iter()
                .find(|(n, _)| n == k)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| eval_error(format!("no field {k}"))),
            (CV::Fun(kv), _) => kv
                .iter()
                .find(|(k, _)| k == arg)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| eval_error(format!("{arg} not in the domain of {self}"))),
            _ => Err(eval_error(format!("cannot apply {self} to {arg}"))),
        }
    }

    pub fn field(&self, f: &str) -> R<CV> {
        match self {
            CV::Rec(fs) => fs
                .iter()
                .find(|(n, _)| n == f)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| eval_error(format!("no field {f} in {self}"))),
            // TLC's error, as selecting a field is applying the record to its name
            _ => Err(eval_error(format!("field {f} of a non-record {self}"))),
        }
    }

    /// The elements of a finite set, enumerating symbolic sets when they are finite
    pub fn elems(&self) -> R<Vec<CV>> {
        match self {
            CV::Set(xs) => Ok(xs.clone()),
            CV::Sym(s) => match &**s {
                // listed one at a time by `members`, in value order
                Sym::FuncSet(..) | Sym::RecSet(_) | Sym::Product(_) => {
                    let CV::Set(xs) = CV::set(self.members()?.collect()) else {
                        unreachable!()
                    };
                    Ok(xs)
                }
                Sym::Subset(s) => {
                    let base = s.elems()?;
                    if base.len() > MAX_SUBSET_BASE {
                        return Err(format!(
                            "SUBSET of {} elements is too large to enumerate",
                            base.len()
                        ));
                    }
                    let mut out = Vec::new();
                    for m in 0u64..(1 << base.len()) {
                        out.push(CV::set(
                            base.iter()
                                .enumerate()
                                .filter(|(i, _)| m >> i & 1 == 1)
                                .map(|(_, v)| v.clone())
                                .collect(),
                        ));
                    }
                    let CV::Set(xs) = CV::listed(out) else {
                        unreachable!()
                    };
                    Ok(xs)
                }
                Sym::Perms(b) => Err(format!(
                    "Permutations of {} elements is too large to list",
                    b.elems()?.len()
                )),
                Sym::Nat | Sym::Int | Sym::Str | Sym::Seq(_) | Sym::Cup(_) | Sym::Diff(..) => {
                    Err(format!("cannot enumerate the infinite set {self}"))
                }
                // TLC stops on any use of Any that lists it, such as its emptiness
                Sym::Any => Err(eval_error("Shouldn't enumerate the value ANY".into())),
            },
            _ => Err(format!("expected a set, got {self}")),
        }
    }
}

/// TLC's outer `Enumerable` value-class classification (`val instanceof Enumerable` in
/// `SetCapValue$Enumerator`), independent of whether enumerating inner operands succeeds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlcEnumerableClass {
    /// Implements `tlc2.value.impl.Enumerable` (`SetEnumValue`, `IntervalValue`, `SetCapValue`,
    /// `SetDiffValue`, `SetCupValue`, `SetPredValue`, `SetOfTuplesValue`, `SetOfFcnsValue`,
    /// `SetOfRcdsValue`, `SubsetValue`, `UnionValue`)
    Enumerable,
    /// Does not implement `Enumerable` (`UserValue` such as `Int`, `Nat`, `STRING`, `Seq(S)`,
    /// `ANY`, and non-set values)
    NonEnumerable,
    /// Outer `Enumerable` class varies across runtime values and cannot be fixed statically
    Unknown,
}

/// Which operand TLC's `SetCapValue$Enumerator` enumerates
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapSide {
    Left,
    Right,
}

/// Chooses which operand TLC's `SetCapValue$Enumerator` lists, matching
/// `if (set1 instanceof Enumerable) ... else if (set2 instanceof Enumerable) ...`
pub fn cap_enumerated_side(left: TlcEnumerableClass, right: TlcEnumerableClass) -> R<CapSide> {
    match (left, right) {
        (TlcEnumerableClass::Enumerable, _) => Ok(CapSide::Left),
        (TlcEnumerableClass::NonEnumerable, TlcEnumerableClass::Enumerable) => Ok(CapSide::Right),
        (TlcEnumerableClass::NonEnumerable, TlcEnumerableClass::NonEnumerable) => {
            Err("cannot enumerate intersection when neither operand is Enumerable in TLC".into())
        }
        (TlcEnumerableClass::Unknown, _)
        | (TlcEnumerableClass::NonEnumerable, TlcEnumerableClass::Unknown) => {
            Err("cannot determine whether intersection operand implements Enumerable in TLC".into())
        }
    }
}

impl CV {
    /// Whether TLC's outer value class for this constant implements `Enumerable`
    pub fn tlc_enumerable_class(&self) -> TlcEnumerableClass {
        match self {
            CV::Set(_) => TlcEnumerableClass::Enumerable,
            CV::Sym(sym) => match &**sym {
                Sym::Nat | Sym::Int | Sym::Str | Sym::Seq(_) | Sym::Any => {
                    TlcEnumerableClass::NonEnumerable
                }
                Sym::Product(_)
                | Sym::FuncSet(..)
                | Sym::RecSet(_)
                | Sym::Subset(_)
                | Sym::Perms(_)
                | Sym::Cup(_)
                | Sym::Diff(..) => TlcEnumerableClass::Enumerable,
            },
            CV::Int(_)
            | CV::Bool(_)
            | CV::Str(_)
            | CV::Model(_)
            | CV::Tup(_)
            | CV::Rec(_)
            | CV::Fun(_) => TlcEnumerableClass::NonEnumerable,
        }
    }

    /// Whether this is TLC's `Any`
    pub fn is_any(&self) -> bool {
        matches!(self, CV::Sym(s) if matches!(**s, Sym::Any))
    }

    /// The members of a finite set one at a time, in the value order `elems` lists them, a
    /// described function, record or tuple set's built as they are taken rather than listed
    /// first: a filter over millions of records holds only those it keeps
    pub fn members(&self) -> R<Box<dyn Iterator<Item = CV>>> {
        let CV::Sym(s) = self else {
            return Ok(Box::new(self.elems()?.into_iter()));
        };
        if matches!(&**s, Sym::FuncSet(..) | Sym::RecSet(_) | Sym::Product(_)) && self.too_many()? {
            return Err(match self.count() {
                Some(n) => format!(
                    "{} has {} members, too many to enumerate",
                    self.brief(),
                    grouped(n)
                ),
                None => format!(
                    "{} has more than 2^128 members, too many to enumerate",
                    self.brief()
                ),
            });
        }
        // each choice of one member per part, the last part stepping first, comes in value
        // order: its parts' members are, and the sets' members compare part by part, a
        // record's in the order of its sorted field names
        Ok(match &**s {
            Sym::FuncSet(d, c) => {
                let d = d.elems()?;
                // [{} -> C] is {<<>>} whatever C is, an infinite C included
                let c = if d.is_empty() { Vec::new() } else { c.elems()? };
                Box::new(
                    Choices::new(vec![c; d.len()])
                        .map(move |vs| CV::fun(d.iter().cloned().zip(vs).collect())),
                )
            }
            Sym::RecSet(fs) => {
                let mut fs = fs.clone();
                fs.sort_by(|a, b| a.0.cmp(&b.0));
                let mut parts = Vec::new();
                for (_, s) in &fs {
                    parts.push(s.elems()?);
                }
                let names: Vec<String> = fs.into_iter().map(|(n, _)| n).collect();
                Box::new(
                    Choices::new(parts)
                        .map(move |vs| CV::rec(names.iter().cloned().zip(vs).collect())),
                )
            }
            Sym::Product(ss) => {
                let mut parts = Vec::new();
                for s in ss {
                    parts.push(s.elems()?);
                }
                Box::new(Choices::new(parts).map(CV::Tup))
            }
            _ => Box::new(self.elems()?.into_iter()),
        })
    }

    /// Whether this finite described set has more than `MAX_LISTED` members, counted past
    /// `u128` too; false for an infinite one, which `elems` refuses for that instead
    fn too_many(&self) -> R<bool> {
        Ok(match self.count() {
            Some(n) => n > MAX_LISTED,
            None => self.finite()?,
        })
    }

    /// The set written short for a message, as TLC writes an interval: `a..b` for a run of
    /// consecutive integers, and a long listed set by its first members and its size
    pub fn brief(&self) -> String {
        let all = |xs: &[CV], sep: &str| xs.iter().map(CV::brief).collect::<Vec<_>>().join(sep);
        match self {
            CV::Set(xs)
                if xs.len() > 2
                    && xs.iter().enumerate().all(|(i, x)| match (x, &xs[0]) {
                        (CV::Int(x), CV::Int(lo)) => *x == lo + i as i64,
                        _ => false,
                    }) =>
            {
                format!("{}..{}", xs[0], xs[xs.len() - 1])
            }
            CV::Set(xs) if xs.len() > 8 => {
                format!("{{{}, ... ({} members)}}", all(&xs[..3], ", "), xs.len())
            }
            CV::Set(xs) => format!("{{{}}}", all(xs, ", ")),
            CV::Sym(s) => match &**s {
                Sym::Nat => "Nat".into(),
                Sym::Int => "Int".into(),
                Sym::Str => "STRING".into(),
                Sym::Any => "ANY".into(),
                Sym::Seq(e) => format!("Seq({})", e.brief()),
                Sym::FuncSet(d, c) => format!("[{} -> {}]", d.brief(), c.brief()),
                Sym::Subset(b) => format!("SUBSET {}", b.brief()),
                Sym::RecSet(fs) => format!(
                    "[{}]",
                    fs.iter()
                        .map(|(n, x)| format!("{n} : {}", x.brief()))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Sym::Product(xs) => all(xs, " \\X "),
                Sym::Cup(xs) => all(xs, " \\cup "),
                Sym::Diff(a, b) => format!("{} \\ {}", a.brief(), b.brief()),
                Sym::Perms(b) => format!("Permutations({})", b.brief()),
            },
            _ => self.to_string(),
        }
    }

    /// Whether a constant set is finite, as TLC's IsFiniteSet
    pub fn finite(&self) -> R<bool> {
        Ok(match self {
            CV::Set(_) => true,
            CV::Sym(sym) => match &**sym {
                Sym::Nat | Sym::Int | Sym::Str | Sym::Any => false,
                // only <<>> is a sequence over the empty set
                Sym::Seq(e) => e.elems().is_ok_and(|x| x.is_empty()),
                Sym::FuncSet(d, c) => {
                    let empty = |x: &CV| x.elems().is_ok_and(|x| x.is_empty());
                    empty(d) || empty(c) || (d.finite()? && c.finite()?)
                }
                Sym::Subset(b) => b.finite()?,
                Sym::RecSet(fs) => {
                    let mut all = true;
                    for (_, x) in fs {
                        if x.elems().is_ok_and(|x| x.is_empty()) {
                            return Ok(true);
                        }
                        all &= x.finite()?;
                    }
                    all
                }
                Sym::Product(xs) => {
                    let mut all = true;
                    for x in xs {
                        if x.elems().is_ok_and(|x| x.is_empty()) {
                            return Ok(true);
                        }
                        all &= x.finite()?;
                    }
                    all
                }
                Sym::Cup(xs) => {
                    let mut all = true;
                    for x in xs {
                        all &= x.finite()?;
                    }
                    all
                }
                // an infinite set less finitely many elements
                Sym::Diff(..) => false,
                Sym::Perms(_) => true,
            },
            _ => return Err(eval_error(format!("IsFiniteSet of a non-set {self}"))),
        })
    }

    /// Membership in a constant set, symbolic or listed
    pub fn member(&self, s: &CV) -> R<bool> {
        match s {
            // TLC compares the value with the members, which stops on Any on either side
            CV::Set(xs) if !xs.is_empty() && (self.is_any() || xs.iter().any(CV::is_any)) => {
                Err(eval_error(format!(
                    "Attempted to compare ANY with the value\n{}",
                    if self.is_any() { &xs[0] } else { self }
                )))
            }
            CV::Set(xs) => Ok(xs.binary_search(self).is_ok()),
            CV::Sym(sym) => match &**sym {
                Sym::Any => Ok(true),
                // TLC compares a model value with anything, and stops on any other value of
                // the wrong kind
                Sym::Nat | Sym::Int | Sym::Str => match (&**sym, self) {
                    (Sym::Nat, CV::Int(i)) => Ok(*i >= 0),
                    (Sym::Int, CV::Int(_)) | (Sym::Str, CV::Str(_)) => Ok(true),
                    (_, CV::Model(_)) => Ok(false),
                    _ => Err(eval_error(format!(
                        "{self} compared with the members of {s}"
                    ))),
                },
                Sym::Seq(e) => match self {
                    CV::Tup(xs) => {
                        for x in xs {
                            if !x.member(e)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    _ => Ok(false),
                },
                Sym::FuncSet(d, c) => {
                    let Some(g) = self.graph() else {
                        return self.outside_fn_set();
                    };
                    let dom = CV::set(g.iter().map(|(k, _)| k.clone()).collect());
                    if !set_eq(&dom, d)? {
                        return Ok(false);
                    }
                    for (_, v) in &g {
                        if !v.member(c)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Sym::Subset(b) => match self {
                    CV::Set(xs) => {
                        for x in xs {
                            if !x.member(b)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    // a described set, such as SUBSET (1..13), by its members, refused when it
                    // has too many to list
                    CV::Sym(_) => {
                        for x in self.elems()? {
                            if !x.member(b)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    _ => Ok(false),
                },
                Sym::RecSet(fs) => match self {
                    CV::Rec(rf) => {
                        if rf.len() != fs.len() {
                            return Ok(false);
                        }
                        let mut sorted = fs.clone();
                        sorted.sort_by(|a, b| a.0.cmp(&b.0));
                        for ((n, v), (m, s)) in rf.iter().zip(&sorted) {
                            if n != m || !v.member(s)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    _ => Ok(false),
                },
                Sym::Cup(ss) => {
                    for s in ss {
                        if self.member(s)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Sym::Diff(a, b) => Ok(self.member(a)? && !self.member(b)?),
                // a bijection on b: its domain is b and its values are b, each once
                Sym::Perms(b) => {
                    let Some(g) = self.graph() else {
                        return Ok(false);
                    };
                    let dom = CV::set(g.iter().map(|(k, _)| k.clone()).collect());
                    let range = CV::set(g.iter().map(|(_, v)| v.clone()).collect());
                    Ok(set_eq(&dom, b)? && set_eq(&range, b)?)
                }
                Sym::Product(ss) => match self {
                    CV::Tup(xs) if xs.len() == ss.len() => {
                        for (x, s) in xs.iter().zip(ss) {
                            if !x.member(s)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    CV::Tup(_) => Ok(false),
                    _ => self.outside_product(),
                },
            },
            _ => Err(format!("membership in a non-set {s}")),
        }
    }
}

/// Compares two functions as TLC does: by domain size, then the domains element by
/// element, then the values; `key` and `val` compare the `i`th key and value
fn cmp_fun(
    n: usize,
    m: usize,
    key: impl Fn(usize) -> Ordering,
    val: impl Fn(usize) -> Ordering,
) -> Ordering {
    n.cmp(&m)
        .then_with(|| {
            (0..n)
                .map(&key)
                .find(|o| o.is_ne())
                .unwrap_or(Ordering::Equal)
        })
        .then_with(|| {
            (0..n)
                .map(&val)
                .find(|o| o.is_ne())
                .unwrap_or(Ordering::Equal)
        })
}

impl Ord for CV {
    fn cmp(&self, o: &Self) -> Ordering {
        match (self, o) {
            (CV::Bool(a), CV::Bool(b)) => a.cmp(b),
            (CV::Int(a), CV::Int(b)) => a.cmp(b),
            (CV::Str(a), CV::Str(b)) | (CV::Model(a), CV::Model(b)) => a.cmp(b),
            (CV::Tup(a), CV::Tup(b)) | (CV::Set(a), CV::Set(b)) => {
                a.len().cmp(&b.len()).then_with(|| a.cmp(b))
            }
            (CV::Rec(a), CV::Rec(b)) => cmp_fun(
                a.len(),
                b.len(),
                |i| a[i].0.cmp(&b[i].0),
                |i| a[i].1.cmp(&b[i].1),
            ),
            (CV::Fun(a), CV::Fun(b)) => cmp_fun(
                a.len(),
                b.len(),
                |i| a[i].0.cmp(&b[i].0),
                |i| a[i].1.cmp(&b[i].1),
            ),
            // a tuple, record and function compare as functions, by their graphs; two
            // representations never hold one graph, as a function on 1..n is a tuple and one
            // on strings a record, but the tie still breaks one way so the order stays total
            (CV::Tup(_) | CV::Rec(_) | CV::Fun(_), CV::Tup(_) | CV::Rec(_) | CV::Fun(_)) => {
                let (a, b) = (self.graph().unwrap(), o.graph().unwrap());
                cmp_fun(
                    a.len(),
                    b.len(),
                    |i| a[i].0.cmp(&b[i].0),
                    |i| a[i].1.cmp(&b[i].1),
                )
                .then_with(|| self.fun_form().cmp(&o.fun_form()))
            }
            // values of different kinds order by kind before any form compares them, so two
            // descriptions, one finite and one not, cannot order apart from their kinds
            _ if self.kind() != o.kind() => self.kind().cmp(&o.kind()),
            _ if self.kind() == 5 => cmp_sets(self, o),
            (CV::Sym(a), CV::Sym(b)) => a.cmp(b),
            _ => self.kind().cmp(&o.kind()),
        }
    }
}

/// The most members two finite sets of one size may have for their order to list them
const MAX_ORDER_LIST: u128 = 1 << 16;

thread_local! {
    /// The first pair of sets compared whose order TLC decides but this order cannot
    /// follow: two of one size too large to list, or one set held in two forms. The
    /// generator refuses a model once this is set
    pub static UNDECIDED_ORDER: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Records that `a` and `b` were ordered without TLC's order, keeping the first pair
fn undecided(a: &CV, b: &CV) {
    UNDECIDED_ORDER.with(|u| {
        let mut u = u.borrow_mut();
        if u.is_none() {
            let short = |v: &CV| {
                let s = v.to_string();
                match s.char_indices().nth(120) {
                    Some((i, _)) => format!("{}...", &s[..i]),
                    None => s,
                }
            };
            *u = Some(format!("{} and {}", short(a), short(b)));
        }
    });
}

/// The members of a finite set of `n` members in order, when few enough to list
fn listing(s: &CV, n: u128) -> Option<Vec<CV>> {
    match s {
        CV::Set(xs) => Some(xs.clone()),
        _ if n <= MAX_ORDER_LIST => s.elems().ok(),
        _ => None,
    }
}

/// Two finite sets, either listed or described, in TLC's order: by size, then member by
/// member in order. The order is total on the key (size, listed before unlisted, members,
/// form), so sorting stays consistent; where that key departs from TLC, between sets of
/// one size that cannot both be listed or one set held in two forms, the pair is recorded
/// in `UNDECIDED_ORDER`
fn cmp_sets(a: &CV, b: &CV) -> Ordering {
    let (x, y) = (a.count().unwrap(), b.count().unwrap());
    x.cmp(&y).then_with(|| {
        if a == b {
            return Ordering::Equal;
        }
        let form = || match (a, b) {
            (CV::Set(p), CV::Set(q)) => p.cmp(q),
            (CV::Sym(p), CV::Sym(q)) => p.cmp(q),
            (CV::Set(_), _) => Ordering::Less,
            _ => Ordering::Greater,
        };
        // decided when both list and their members differ, as equal members are one set
        let (o, decided) = match (listing(a, x), listing(b, y)) {
            (Some(p), Some(q)) => {
                let o = p.cmp(&q);
                (o, o.is_ne())
            }
            (Some(_), None) => (Ordering::Less, false),
            (None, Some(_)) => (Ordering::Greater, false),
            (None, None) => (Ordering::Equal, false),
        };
        if !decided {
            undecided(a, b);
        }
        o.then_with(form)
    })
}

impl PartialOrd for CV {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// Set equality where either side may be symbolic but finite
pub fn set_eq(a: &CV, b: &CV) -> R<bool> {
    // TLC's Any compares with nothing, itself included; Any against another value fails
    // below, as the generator cannot list Any
    if let (CV::Sym(x), CV::Sym(y)) = (a, b)
        && matches!((&**x, &**y), (Sym::Any, Sym::Any))
    {
        return Err(eval_error(
            "Attempted to compare ANY with the value\nANY".into(),
        ));
    }
    if a == b {
        return Ok(true);
    }
    Ok(a.elems()? == b.elems()?)
}

/// Every choice of one item from each of `parts`, one at a time, the first part varying
/// slowest; none when a part is empty, and one empty choice of no parts
struct Choices<T> {
    parts: Vec<Vec<T>>,
    /// The item of each part the next choice takes, none once every choice is taken
    at: Option<Vec<usize>>,
}

impl<T> Choices<T> {
    fn new(parts: Vec<Vec<T>>) -> Self {
        let at = (!parts.iter().any(Vec::is_empty)).then(|| vec![0; parts.len()]);
        Choices { parts, at }
    }
}

impl<T: Clone> Iterator for Choices<T> {
    type Item = Vec<T>;

    fn next(&mut self) -> Option<Vec<T>> {
        let at = self.at.as_mut()?;
        let out = at
            .iter()
            .zip(&self.parts)
            .map(|(&i, p)| p[i].clone())
            .collect();
        // the last part steps first, carrying into the ones before it
        let mut k = at.len();
        loop {
            if k == 0 {
                self.at = None;
                break;
            }
            k -= 1;
            at[k] += 1;
            if at[k] < self.parts[k].len() {
                break;
            }
            at[k] = 0;
        }
        Some(out)
    }
}

/// `n` with its digits grouped in threes, as `25,937,424,601`
fn grouped(n: u128) -> String {
    let d = n.to_string();
    let mut out = String::new();
    for (i, c) in d.chars().enumerate() {
        if i > 0 && (d.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

impl fmt::Display for CV {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            CV::Bool(b) => write!(f, "{}", if *b { "TRUE" } else { "FALSE" }),
            CV::Int(i) => write!(f, "{i}"),
            CV::Str(s) => write!(f, "\"{s}\""),
            CV::Model(s) => write!(f, "{s}"),
            CV::Tup(xs) => write!(
                f,
                "<<{}>>",
                xs.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            CV::Rec(fs) => write!(
                f,
                "[{}]",
                fs.iter()
                    .map(|(k, v)| format!("{k} |-> {v}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            CV::Fun(kv) => write!(
                f,
                "({})",
                kv.iter()
                    .map(|(k, v)| format!("{k} :> {v}"))
                    .collect::<Vec<_>>()
                    .join(" @@ ")
            ),
            CV::Set(xs) => write!(
                f,
                "{{{}}}",
                xs.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            CV::Sym(s) => write!(f, "{s:?}"),
        }
    }
}

/// The integers an inferred universe's members listed from a runtime value's possible values
/// may hold (see `stage::want_listed`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IntRoom {
    /// Init's integers, with `slack` values past each side
    pub span: (i64, i64),
    /// The encoding's slack, `2^bits - 1`
    pub slack: i64,
    /// Whether members past `span` still widen the universe: a finite set Next builds from
    /// other values, as `s' = {x + 100}` lists, widens it, but a universe that creeps on past
    /// `span` from its own members is held to `span` (see `stage::PAST_ROOM`)
    pub open: bool,
}

/// A finite universe of constants with an index, for enums and bitsets
pub struct Univ {
    /// The members in value order, so that ranging over a bitset's members, and `CHOOSE`
    /// taking the first that fits, follow TLC's order
    pub list: Vec<CV>,
    pub idx: BTreeMap<CV, usize>,
    /// For a universe inferred from Init rather than declared by TypeOK, the name that
    /// a request to widen it is filed under (see `stage::WIDEN`)
    pub tag: Option<String>,
    /// For an inferred universe, the integers a member listed from a runtime value's possible
    /// values may hold for it to widen the universe (see `stage::want_listed`)
    pub room: Option<IntRoom>,
    /// a 128-bit digest of `list`, taken when first asked for
    digest: std::cell::OnceCell<(u64, u64)>,
}

thread_local! {
    /// Whether `Univ`'s Debug renders the digest of its members rather than the members
    static UNIV_DIGESTS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` with every universe rendered by Debug as a digest of its members: a key of
/// values that hold enums of a large universe, as a ledger of records does, then stays
/// short, and equal universes still render alike
pub fn with_univ_digests<T>(f: impl FnOnce() -> T) -> T {
    let was = UNIV_DIGESTS.replace(true);
    let r = f();
    UNIV_DIGESTS.set(was);
    r
}

impl fmt::Debug for Univ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if UNIV_DIGESTS.get() {
            let (a, b) = self.digest.get_or_init(|| {
                use std::hash::{Hash, Hasher};
                // two hashers seeded apart
                let mut h = [
                    std::hash::DefaultHasher::new(),
                    std::hash::DefaultHasher::new(),
                ];
                h[1].write_u8(1);
                for h in &mut h {
                    self.list.hash(h);
                }
                (h[0].finish(), h[1].finish())
            });
            return write!(f, "Univ#{a:016x}{b:016x}{:?}{:?}", self.tag, self.room);
        }
        f.debug_struct("Univ")
            .field("list", &self.list)
            .field("idx", &self.idx)
            .field("tag", &self.tag)
            .field("room", &self.room)
            .finish()
    }
}

impl Univ {
    /// A universe of `list`'s members, sorted and deduplicated
    pub fn new(mut list: Vec<CV>) -> Self {
        list.sort();
        list.dedup();
        let idx = list
            .iter()
            .enumerate()
            .map(|(i, v)| (v.clone(), i))
            .collect();
        Univ {
            list,
            idx,
            tag: None,
            room: None,
            digest: Default::default(),
        }
    }

    pub fn tagged(list: Vec<CV>, tag: String) -> Self {
        Univ {
            tag: Some(tag),
            ..Univ::new(list)
        }
    }

    /// An inferred universe of `list`'s members whose listed members keep their integers
    /// within `room`
    pub fn roomed(list: Vec<CV>, tag: String, room: IntRoom) -> Self {
        Univ {
            room: Some(room),
            ..Univ::tagged(list, tag)
        }
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn words(&self) -> usize {
        self.list.len().div_ceil(64)
    }
}

impl PartialEq for Univ {
    fn eq(&self, o: &Self) -> bool {
        self.list == o.list
    }
}
