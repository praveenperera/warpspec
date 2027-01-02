//! Writing a value as TLC prints it, and as JSON

use serde_json::Value as Json;
use serde_json::json;
use std::fmt;
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use warpspec_value::error::Fault;
use warpspec_value::error::R;
use warpspec_value::text::write_str_lit;

use super::budget::Budget;
use super::classify::{finite, is_unlisted, tlc_enumerable};
use super::convert::{Listing, materialize};
use super::lazy::{Lazy, LazySet, Origin};
use super::size::{tlc_is_empty, tlc_size};
use super::{RecordForm, Value};

impl Value {
    /// The value as TLC prints it in a message, a trace or `Print`, where a set TLC cannot
    /// list prints as written
    pub fn write_tla(&self, out: &mut String) {
        // diagnostic writing has no step that fails
        let written = self.write_as(out, Writing::Diagnostic);
        debug_assert!(written.is_ok(), "diagnostic writing failed: {written:?}");
    }

    /// The value as TLC's `ToString` writes it: TLC lists a set it holds described before it
    /// writes it, and fails where listing or counting it fails (`ToString(Nat \ {0})`), where
    /// [`Value::write_tla`] writes such a set as an expression instead
    pub fn to_tla_string(&self, budget: Budget<'_>) -> R<String> {
        let mut s = String::new();
        self.write_as(&mut s, Writing::Strict(budget))?;
        Ok(s)
    }

    /// The value as `ToString`, `Print` and `PrintT` write it (`toStringUnchecked`), where the error
    /// listing a filter raises is theirs
    pub fn unchecked_text(&self, budget: Budget<'_>) -> R<String> {
        let mut s = String::new();
        self.write_as(&mut s, Writing::Unchecked(budget))?;
        Ok(s)
    }

    /// Java module diagnostics use Value.toString(), not the ToString operator
    pub fn argument_text(&self, budget: Budget<'_>) -> R<String> {
        let mut s = String::new();
        self.write_as(&mut s, Writing::Argument(budget))?;
        Ok(s)
    }

    fn write_as(&self, out: &mut String, mode: Writing<'_>) -> R<()> {
        // `ToString` writes a string as large as the value, so in strict writing the text
        // keeps room for the next leaf or delimiter, admitted as it grows; a message is
        // written unadmitted, as it must not fail
        let room = |out: &mut String, n: usize| match mode {
            Writing::Strict(budget) | Writing::Unchecked(budget) | Writing::Argument(budget) => {
                budget.reserve_str(out, WRITE_SLACK.saturating_add(n))
            }
            Writing::Diagnostic => Ok(()),
        };
        // an escaped character takes at most two bytes per byte
        let leaf = match self {
            Value::Str(s) => s.as_str().len().saturating_mul(2),
            Value::Model(s) => s.as_str().len(),
            _ => 0,
        };
        room(out, leaf)?;
        let list = |out: &mut String, open: &str, xs: &[Value], close: &str| -> R<()> {
            out.push_str(open);
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                x.write_as(out, mode)?;
                room(out, 0)?;
            }
            out.push_str(close);
            Ok(())
        };
        match self {
            Value::Bool(b) => out.push_str(if *b { "TRUE" } else { "FALSE" }),
            Value::Int(i) => out.push_str(itoa::Buffer::new().format(*i)),
            Value::Str(s) => {
                let _ = write_str_lit(out, s.as_str());
            }
            Value::Model(m) => out.push_str(m.as_str()),
            Value::Misread(m) => m.look().write_as(out, mode)?,
            Value::Set(xs) => list(out, "{", xs, "}")?,
            Value::Seq(xs, _) => list(out, "<<", xs, ">>")?,
            Value::Rec(fs, form)
                if *form == RecordForm::Record
                    || fs
                        .iter()
                        .all(|(n, _)| warpspec_value::text::is_name(n.as_str())) =>
            {
                out.push('[');
                for (i, (n, v)) in crate::order::fields_in_tlc_order(fs).enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    room(out, n.as_str().len())?;
                    out.push_str(n.as_str());
                    out.push_str(" |-> ");
                    v.write_as(out, mode)?;
                    room(out, 0)?;
                }
                out.push(']');
            }
            Value::Rec(fs, _) => {
                out.push('(');
                for (i, (n, v)) in crate::order::fields_in_tlc_order(fs).enumerate() {
                    if i > 0 {
                        out.push_str(" @@ ");
                    }
                    Value::Str(n.clone()).write_as(out, mode)?;
                    room(out, 0)?;
                    out.push_str(" :> ");
                    v.write_as(out, mode)?;
                    room(out, 0)?;
                }
                out.push(')');
            }
            Value::Fun(kv, _) => {
                // duplicate names can still print as a record before normalization fails
                let record = self.sort_fault().is_some()
                    && kv.iter().all(
                        |(k, _)| matches!(k, Value::Str(n) if warpspec_value::text::is_name(n.as_str())),
                    );
                out.push(if record { '[' } else { '(' });
                for (i, (k, v)) in self
                    .print_entries(kv, !matches!(mode, Writing::Diagnostic))?
                    .enumerate()
                {
                    if i > 0 {
                        out.push_str(if record { ", " } else { " @@ " });
                    }
                    if record && let Value::Str(n) = k {
                        room(out, n.as_str().len())?;
                        out.push_str(n.as_str());
                        out.push_str(" |-> ");
                    } else {
                        k.write_as(out, mode)?;
                        room(out, 0)?;
                        out.push_str(" :> ");
                    }
                    v.write_as(out, mode)?;
                    room(out, 0)?;
                }
                out.push(if record { ']' } else { ')' });
            }
            Value::LazyFun(id) => match mode {
                // `FcnLambdaValue.toString` writes the constructor where an entry fails
                Writing::Strict(budget)
                | Writing::Unchecked(budget)
                | Writing::Argument(budget) => {
                    let eval = budget.lazy_eval()?;
                    match eval.fun_for_message(*id)? {
                        Some(graph) => graph.write_as(out, mode)?,
                        None => match (eval.fun_source(*id)?, mode) {
                            (Some(source), _) => out.push_str(&source),
                            (None, Writing::Strict(_) | Writing::Unchecked(_)) => {
                                return Err(Fault::unsupported(
                                    "text of a function with a failing entry, whose constructor is not in the spec",
                                ));
                            }
                            (None, _) => out.push_str(&self.to_string()),
                        },
                    }
                }
                Writing::Diagnostic => out.push_str("<function>"),
            },
            Value::Lazy(l) => match &**l {
                // TLC prints an empty interval as the empty set
                Lazy::Interval(a, b) if b < a => out.push_str("{}"),
                Lazy::Interval(a, b) => {
                    let _ = write!(out, "{a}..{b}");
                }
                Lazy::Any => out.push_str("ANY"),
                Lazy::Perms(base) if matches!(mode, Writing::Diagnostic) => {
                    out.push_str("Permutations(");
                    base.write_as(out, mode)?;
                    out.push(')');
                }
                Lazy::Nat => out.push_str("Nat"),
                Lazy::Int => out.push_str("Int"),
                Lazy::Strings => out.push_str("STRING"),
                Lazy::Seq(s) => {
                    out.push_str("Seq(");
                    s.write_as(out, mode)?;
                    room(out, 0)?;
                    out.push(')');
                }
                _ => match mode {
                    Writing::Strict(budget)
                    | Writing::Unchecked(budget)
                    | Writing::Argument(budget) => write_strict_lazy(out, l, budget, mode)?,
                    // an unlisted set prints as written, since listing it fails and its
                    // failure prints the set
                    Writing::Diagnostic if let Some(expr) = l.subset_expression() => {
                        expr.write_unlisted(out)
                    }
                    Writing::Diagnostic if is_unlisted(l) => l.write_unlisted(out),
                    Writing::Diagnostic => match materialize(l, Budget::DIAGNOSTIC) {
                        Ok(v) => v.write_tla(out),
                        Err(_) => l.write_unlisted(out),
                    },
                },
            },
        }
        Ok(())
    }

    /// The value as the runner's JSON: sets and sequences as arrays, records as objects, a
    /// function as an object when its keys are all numbers, all strings, all model values or
    /// all Booleans, and as `[key, value]` pairs otherwise
    pub fn to_json(&self) -> Json {
        match self {
            Value::Bool(b) => json!(b),
            Value::Int(i) => json!(i),
            Value::Str(s) | Value::Model(s) => json!(s.as_str()),
            Value::Misread(m) => m.look().to_json(),
            Value::Set(xs) | Value::Seq(xs, _) => {
                Json::Array(xs.iter().map(Value::to_json).collect())
            }
            Value::Rec(fs, _) => Json::Object(
                crate::order::fields_in_tlc_order(fs)
                    .map(|(n, v)| (n.as_str().to_string(), v.to_json()))
                    .collect(),
            ),
            Value::Fun(kv, _) => {
                let key = |k: &Value| match k {
                    Value::Int(i) => Some((0, i.to_string())),
                    Value::Bool(b) => Some((1, if *b { "TRUE" } else { "FALSE" }.to_string())),
                    Value::Str(s) => Some((2, s.as_str().to_string())),
                    Value::Model(s) => Some((3, s.as_str().to_string())),
                    _ => None,
                };
                let keyed: Option<Vec<(u8, String)>> = kv.iter().map(|(k, _)| key(k)).collect();
                let keys = keyed
                    .filter(|ks| ks.iter().all(|(c, _)| *c == ks[0].0))
                    .map(|ks| ks.into_iter().map(|(_, k)| k).collect::<Vec<_>>());
                match keys {
                    Some(keys) => Json::Object(
                        keys.into_iter()
                            .zip(kv.iter())
                            .map(|(k, (_, v))| (k, v.to_json()))
                            .collect(),
                    ),
                    None => Json::Array(
                        kv.iter()
                            .map(|(k, v)| json!([k.to_json(), v.to_json()]))
                            .collect(),
                    ),
                }
            }
            Value::LazyFun(_) => json!("<function>"),
            Value::Lazy(l) if l.subset_expression().is_some() => json!(self.to_string()),
            Value::Lazy(l) => match materialize(l, Budget::DIAGNOSTIC) {
                Ok(v) => v.to_json(),
                Err(_) => {
                    let mut s = String::new();
                    self.write_tla(&mut s);
                    json!(s)
                }
            },
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = String::new();
        self.write_tla(&mut s);
        f.write_str(&s)
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.sign_minus() {
            // ordinary TLC printing hides the receiver and domain order; 128-bit digest
            let mut h1 = std::hash::DefaultHasher::new();
            let mut h2 = std::hash::DefaultHasher::new();
            0u64.hash(&mut h1);
            0x9e37_79b9_7f4a_7c15u64.hash(&mut h2);
            self.hash_runtime_identity(&mut h1);
            self.hash_runtime_identity(&mut h2);
            return write!(f, "Value#{:016x}{:016x}", h1.finish(), h2.finish());
        }
        fmt::Display::fmt(self, f)
    }
}

/// How a value is written: as TLC's `ToString` writes it, failing where TLC fails, or as TLC
/// writes it in a message, a trace or `Print`, where it swallows a failure to list a set and
/// writes the set as an expression
#[derive(Clone, Copy)]
enum Writing<'a> {
    /// Listing under the evaluation's budget, for the text a run keeps
    Strict(Budget<'a>),
    /// As `ToString`, which does not swallow the error listing a filter
    Unchecked(Budget<'a>),
    /// A module error can show a set operation whose result it cannot list
    Argument(Budget<'a>),
    Diagnostic,
}

/// The room strict writing keeps for the delimiters and the number or name written next,
/// beyond a string or name's own length
const WRITE_SLACK: usize = 64;

/// TLC's `enumBound`: TLC lists a set of functions, records or tuples it writes when it has
/// fewer members than this, and writes it as an expression otherwise
const TLC_ENUM_BOUND: u64 = 2000;

/// TLC lists `SUBSET S` it writes when `S` has fewer members than this, and writes it as
/// `SUBSET S` otherwise
pub const TLC_LISTED_SUBSET_BASE: u64 = 7;

/// The lazy set `l`, other than an interval, `Nat`, `Int`, `STRING` or `Seq(S)`, as TLC's
/// `ToString` writes it, with TLC's sizes deciding whether it is listed and TLC's syntax for
/// the expression it writes otherwise
fn write_strict_lazy(
    out: &mut String,
    set: &LazySet,
    budget: Budget<'_>,
    mode: Writing<'_>,
) -> R<()> {
    set.receive(budget, || Ok(write_received_lazy(out, set, budget, mode)?))
}

fn write_received_lazy(
    out: &mut String,
    set: &LazySet,
    budget: Budget<'_>,
    mode: Writing<'_>,
) -> R<()> {
    let l = set.as_ref();
    let listed = |out: &mut String| materialize(set, budget)?.write_as(out, mode);
    // as in `Value::write_as`, the text keeps room for the delimiter after each part
    let written = |v: &Value, out: &mut String| {
        v.write_as(out, mode)?;
        budget.reserve_str(out, WRITE_SLACK)
    };
    // whether the set was written listed, where `small` says TLC tries to. An argument swallows
    // the failure to size or list the set, not an evaluator resource stop
    let expanded = |out: &mut String, small: R<bool>| {
        let start = out.len();
        let written = small.and_then(|small| {
            if small {
                listed(out)?;
            }
            Ok(small)
        });
        match (mode, written) {
            (Writing::Argument(_), Err(f)) if f.is_tlc_error() => {
                out.truncate(start);
                Ok(false)
            }
            (_, written) => written,
        }
    };
    match l {
        // TLC normalizes the set to write it, which -maxSetSize bounds; `UnionValue.toString`
        // lists the set without falling back to an expression, so an unlisted union fails
        Lazy::Unreduced(_, _, Origin::Enum) => {
            written(&Listing::ValueOperation.list(set, budget)?, out)
        }
        Lazy::Unreduced(..) | Lazy::Perms(_) => listed(out),
        // only the outer UnionValue owns the source on the enumeration failure
        Lazy::Union(_) => listed(out).map_err(|f| match f {
            Fault::Sourced(message) => Fault::eval(message),
            other => other,
        }),
        Lazy::Any => {
            out.push_str("ANY");
            Ok(())
        }
        Lazy::Held(xs, _) => written(&Value::Set(xs.clone()), out),
        Lazy::FailedFilter(_, _, err) => Err(err.raise(budget)),
        // TLC lists a union, intersection or difference to write it, which fails when a side
        // it must list is infinite
        Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
            let start = out.len();
            let result = if finite(l, budget)? {
                listed(out)
            } else {
                Err(Fault::eval(format!(
                    "Attempted to enumerate {}, which TLC cannot list, to compute ToString",
                    Value::Lazy(LazySet::new(l.clone()))
                )))
            };
            if !matches!(mode, Writing::Argument(_))
                || !matches!(&result, Err(e) if e.is_tlc_error())
            {
                return result;
            }
            // SetCupValue and its siblings swallow a failed expansion, not a
            // failure to print either operand or an evaluator resource stop
            out.truncate(start);
            let op = match l {
                Lazy::Cup(..) => " \\cup ",
                Lazy::Cap(..) => " \\cap ",
                _ => " \\ ",
            };
            for (prefix, operand) in [("", a), (op, b)] {
                out.push_str(prefix);
                let group = tlc_enumerable(operand);
                if group {
                    out.push('(');
                }
                written(operand, out)?;
                if group {
                    out.push(')');
                }
            }
            Ok(())
        }
        Lazy::Filter(id) => match budget.lazy_eval()?.filter_materialize(*id) {
            Ok(v) => v.write_as(out, mode),
            Err(f @ (Fault::EffectRequired | Fault::Unsupported(_))) => Err(f),
            Err(f) if matches!(mode, Writing::Unchecked(_)) => Err(f),
            Err(f) => {
                let source = match mode {
                    Writing::Argument(_) if f.is_tlc_error() => {
                        budget.lazy_eval()?.filter_source(*id)?
                    }
                    _ => None,
                };
                let source = source.ok_or_else(|| {
                    Fault::unsupported(
                        "ToString of an infinite lazy filter, which TLC writes in its AST form",
                    )
                })?;
                budget.reserve_str(out, WRITE_SLACK.saturating_add(source.len()))?;
                out.push_str(&source);
                Ok(())
            }
        },
        Lazy::Subset(s) => {
            if expanded(out, tlc_size(s, budget).map(|n| n < TLC_LISTED_SUBSET_BASE))? {
                return Ok(());
            }
            match s {
                Value::Lazy(b) if b.parenthesized_base() => {
                    out.push_str("SUBSET (");
                    written(s, out)?;
                    out.push(')');
                }
                // TLC parenthesizes a base it holds as a difference or an intersection,
                // which the interpreter lists as it builds it, so how TLC writes this set
                // is not known here
                _ if s.listed().is_some() => {
                    return Err(Fault::unsupported(
                        "ToString of SUBSET S for a listed S of 7 or more members, which TLC writes as it built S",
                    ));
                }
                _ => {
                    out.push_str("SUBSET ");
                    written(s, out)?;
                }
            }
            Ok(())
        }
        Lazy::FunSet(d, r) => {
            // only the decision to list the set depends on this count
            let count = || {
                if tlc_is_empty(d, budget)? {
                    return Ok(1);
                }
                let (dn, rn) = (tlc_size(d, budget)?, tlc_size(r, budget)?);
                if rn <= 1 {
                    return Ok(rn);
                }
                let mut n = 1u64;
                for _ in 0..dn {
                    if n >= TLC_ENUM_BOUND {
                        break;
                    }
                    n = n.saturating_mul(rn);
                }
                Ok(n)
            };
            if expanded(out, count().map(|n| n < TLC_ENUM_BOUND))? {
                return Ok(());
            }
            out.push('[');
            written(d, out)?;
            out.push_str(" -> ");
            written(r, out)?;
            out.push(']');
            Ok(())
        }
        Lazy::RecSet(fs) => {
            let n = strict_product_len(fs.iter().map(|(_, s)| s), budget);
            if expanded(out, n.map(|n| n < TLC_ENUM_BOUND))? {
                return Ok(());
            }
            out.push('[');
            for (i, (n, s)) in fs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                budget.reserve_str(out, WRITE_SLACK.saturating_add(n.as_str().len()))?;
                out.push_str(n.as_str());
                out.push_str(": ");
                written(s, out)?;
            }
            out.push(']');
            Ok(())
        }
        Lazy::Product(ss) => {
            let n = strict_product_len(ss.iter(), budget);
            if expanded(out, n.map(|n| n < TLC_ENUM_BOUND))? {
                return Ok(());
            }
            out.push('(');
            for (i, s) in ss.iter().enumerate() {
                if i > 0 {
                    out.push_str(" \\X ");
                }
                written(s, out)?;
            }
            out.push(')');
            Ok(())
        }
        Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
            unreachable!("Value::write_as writes these sets itself")
        }
    }
}

/// TLC's count of a set of records or tuples as its `ToString` takes it: 0 at the first empty
/// part, and otherwise a count sufficient to decide whether to enumerate
fn strict_product_len<'a>(parts: impl Iterator<Item = &'a Value>, budget: Budget<'_>) -> R<u64> {
    let mut n = 1u64;
    for s in parts {
        let k = tlc_size(s, budget)?;
        if k == 0 {
            return Ok(0);
        }
        if n < TLC_ENUM_BOUND {
            n = n.saturating_mul(k);
        }
    }
    Ok(n)
}

impl Lazy {
    /// TLC's ParenthesizedSubset marker follows the original lazy set through normalization
    fn parenthesized_base(&self) -> bool {
        match self {
            Self::Held(_, Value::Lazy(base)) => base.parenthesized_base(),
            Self::Interval(..)
            | Self::Cup(..)
            | Self::Cap(..)
            | Self::Diff(..)
            | Self::Unreduced(_, _, Origin::Cap(..) | Origin::Diff(..)) => true,
            _ => false,
        }
    }

    /// Fingerprinting lists a powerset but TLC still prints its original expression
    fn subset_expression(&self) -> Option<&Lazy> {
        let original = match self {
            Lazy::Held(_, Value::Lazy(held)) => &**held,
            _ => self,
        };
        match original {
            Lazy::Subset(s)
                if tlc_size(s, Budget::DIAGNOSTIC).is_ok_and(|n| n >= TLC_LISTED_SUBSET_BASE) =>
            {
                Some(original)
            }
            _ => None,
        }
    }

    /// The set as an expression, without listing it
    pub(super) fn write_unlisted(&self, out: &mut String) {
        let infix = |out: &mut String, xs: &[&Value], op: &str| {
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(op);
                }
                x.write_tla(out);
            }
        };
        match self {
            Lazy::Subset(s) => {
                out.push_str("SUBSET ");
                if matches!(s, Value::Lazy(b) if b.parenthesized_base()) {
                    out.push('(');
                    s.write_tla(out);
                    out.push(')');
                } else {
                    s.write_tla(out);
                }
            }
            Lazy::FunSet(d, r) => {
                out.push('[');
                infix(out, &[d, r], " -> ");
                out.push(']');
            }
            Lazy::RecSet(fs) => {
                out.push('[');
                for (i, (n, s)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(n.as_str());
                    out.push_str(" : ");
                    s.write_tla(out);
                }
                out.push(']');
            }
            Lazy::Product(ss) => infix(out, &ss.iter().collect::<Vec<_>>(), " \\X "),
            Lazy::Cup(a, b, _) => infix(out, &[a, b], " \\cup "),
            Lazy::Cap(a, b) => infix(out, &[a, b], " \\cap "),
            Lazy::Diff(a, b) => infix(out, &[a, b], " \\ "),
            Lazy::Union(s) => {
                out.push_str("UNION ");
                s.write_tla(out);
            }
            Lazy::Filter(_) => out.push_str("<filter>"),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => Value::Set(xs.clone()).write_tla(out),
            Lazy::FailedFilter(base, _, _) => {
                out.push_str("{x \\in ");
                base.write_tla(out);
                out.push_str(" : ...}");
            }
            l => Value::Lazy(LazySet::new(l.clone())).write_tla(out),
        }
    }
}
