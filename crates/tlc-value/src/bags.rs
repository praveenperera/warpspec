//! TLC Bags and BagsExt operations on function snapshots
use crate::{
    Budget, Dom, Normalization, RecordForm, Value, check_diagnostic, eq, fun_sorted,
    module_argument, tlc_enumerable,
};
use warpspec_value::{Fault, R};

use crate::diagnostic::{Method, Position, argument};
use crate::order::Order;
use crate::vect::{ValueVec, Vect};

type Graph = Vec<(Value, Value)>;

fn graph(op: &str, v: &Value, b: Budget<'_>) -> R<Graph> {
    v.fcn_entries(b)?
        .ok_or_else(|| module_argument(op, "a function with a finite domain", v, b))
}

// both conversions precede the first argument check in the Java methods
fn operands(
    op: Method,
    left: &Value,
    right: &Value,
    b: Budget<'_>,
) -> R<(Graph, Graph, Normalization)> {
    let lhs = left.to_fcn_rcd(b)?;
    let rhs = right.fcn_entries(b)?;
    let invalid = |pos, v: &Value| {
        if matches!(op, Method::BagDiff) {
            argument(pos, "(-)", "bag", v, b)
        } else {
            module_argument("\\sqsubseteq", "a function with a finite domain", v, b)
        }
    };
    let lhs = lhs.ok_or_else(|| invalid(Position::First, left))?;
    Ok((
        lhs.snapshot(b)?.expect("converted function has a graph"),
        rhs.ok_or_else(|| invalid(Position::Second, right))?,
        lhs.normalization(),
    ))
}

/// The count of a bag entry
fn integer(v: &Value) -> R<i64> {
    v.as_int()
}

/// Subtract bag counts with the selected module semantics
fn subtract(x: i64, y: i64, b: Budget<'_>) -> R<i64> {
    match b.integers {
        warpspec_sema::IntegerPolicy::Math => b.integers.subtract(x, y),
        warpspec_sema::IntegerPolicy::Tlc32 => Ok(i64::from((x as i32).wrapping_sub(y as i32))),
    }
}

fn cast_count(method: Method, v: &Value) -> R<i64> {
    match v {
        Value::Int(_) => integer(v),
        _ => Err(method.cast(v)),
    }
}

/// Whether TLC certainly visits the entries of `bag` in the order its graph lists them. A domain
/// TLC normalized or listed sorted is certain, while a later comparison may have moved the
/// entries of one it holds as written, and it lists an unbuilt one only when it needs it
pub fn ordered_domain(bag: &Value) -> bool {
    match bag {
        // RecordValue.toFcnRcd normalizes the fields before making the graph
        Value::Rec(_, RecordForm::Record) => true,
        Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => match bag.domain_form() {
            Some(Dom::Tuple | Dom::Interval) => true,
            Some(Dom::Listed) => bag.order().is_some_and(Order::is_sorted),
            Some(Dom::Unbuilt) | None => false,
        },
        _ => false,
    }
}

fn uncertain_order(bag: &Value, entries: &Graph) -> bool {
    entries.len() > 1 && !ordered_domain(bag)
}

fn has_uncast_count(entries: &[(Value, Value)]) -> bool {
    entries.iter().any(|(_, v)| !matches!(v, Value::Int(_)))
}

/// The function BagUnion and BagOfAll make of the entries they copied. Forcing a count here
/// would report a fingerprint error before TLC has counted the successor
fn copied(entries: ValueVec<(Value, Value)>, b: Budget<'_>) -> R<Value> {
    let entries = entries.into_entries();
    if entries.iter().any(|(_, n)| check_diagnostic(n).is_err()) {
        return Err(Fault::unsupported(
            "copying a bag count that fails during fingerprinting",
        ));
    }
    Value::insertion_function(entries, b)
}

fn valid(kv: &Graph) -> bool {
    kv.iter().all(|(_, v)| matches!(v, Value::Int(1..)))
}

/// EmptyBag retains a listed function domain
pub fn empty_bag() -> Value {
    Value::Seq(crate::Items::empty(), Dom::Listed)
}

/// IsABag tests the range after converting the operand to a function
pub fn is_a_bag(v: &Value, b: Budget<'_>) -> R<bool> {
    Ok(v.fcn_entries(b)?.as_ref().is_some_and(valid))
}

/// BagCardinality validates each count immediately before adding it
pub fn bag_cardinality(v: &Value, b: Budget<'_>) -> R<Value> {
    let mut total = 0i64;
    for (_, count) in graph("BagCardinality", v, b)? {
        b.tick()?;
        if !matches!(count, Value::Int(n) if n > 0) {
            return Err(module_argument("BagCardinality", "a bag", v, b));
        }
        let n = integer(&count)?;
        total = b.integers.add(total, n)?;
    }
    Ok(Value::Int(total))
}

fn lookup(method: Method, op: &str, key: &Value, v: &Value, b: Budget<'_>) -> R<i64> {
    // the Java override dereferences null before it can format an invalid operand
    let entries = v
        .fcn_entries(b)?
        .ok_or_else(|| method.null(r#"Cannot read field "values" because "fcn" is null"#))?;
    for (k, count) in entries {
        b.tick()?;
        if eq(key, &k, b)? {
            if !matches!(count, Value::Int(_)) {
                return Err(argument(Position::Second, op, "bag", v, b));
            }
            return integer(&count);
        }
    }
    Ok(0)
}

/// CopiesIn reads only the first matching count, even if it is negative
pub fn copies_in(key: &Value, v: &Value, b: Budget<'_>) -> R<Value> {
    lookup(Method::CopiesIn, "CopiesIn", key, v, b).map(Value::Int)
}

/// BagIn tests for a strictly positive count
pub fn bag_in(key: &Value, v: &Value, b: Budget<'_>) -> R<bool> {
    Ok(lookup(Method::BagIn, "BagIn", key, v, b)? > 0)
}

/// Insert a mapped key, adding counts only when two keys coincide
fn accumulate(
    method: Method,
    out: &mut ValueVec<(Value, Value)>,
    key: Value,
    count: Value,
    b: Budget<'_>,
) -> R<()> {
    for (k, n) in out.entries_mut() {
        b.tick()?;
        if eq(&key, k, b)? {
            *n = Value::Int(
                b.integers
                    .add(cast_count(method, n)?, cast_count(method, &count)?)?,
            );
            return Ok(());
        }
    }
    out.push((key, count), b)
}

/// BagCup compares each right key with the original left keys and grows a plain `Vect`,
/// so `-maxSetSize` does not bound it
pub fn bag_cup(left: &Value, right: &Value, b: Budget<'_>) -> R<Value> {
    let a = left.fcn_entries(b)?;
    let c = right.fcn_entries(b)?;
    let checked = |entries: Option<Graph>, v: &Value, pos| {
        let entries = entries.ok_or_else(|| {
            Method::BagCup
                .null(r#"Cannot invoke "tlc2.value.impl.Value.toFcnRcd()" because "b" is null"#)
        })?;
        if !valid(&entries) {
            return Err(Method::BagCup.wrap(argument(pos, "(+)", "bag", v, b)));
        }
        Ok(entries)
    };
    let lhs = checked(a, left, Position::First)?;
    let rhs = checked(c, right, Position::Second)?;
    let len = lhs.len();
    let mut out = Vect::from_entries(lhs);
    'right: for (k, v) in rhs {
        for (key, count) in &mut out.entries_mut()[..len] {
            b.tick()?;
            if eq(&k, key, b)? {
                *count = Value::Int(b.integers.add(integer(count)?, integer(&v)?)?);
                continue 'right;
            }
        }
        out.push((k, v), b)?;
    }
    Value::insertion_function(out.into_entries(), b)
}

fn difference(method: Method, key: &Value, count: &Value, rhs: &Graph, b: Budget<'_>) -> R<i64> {
    let n = cast_count(method, count)?;
    for (k, v) in rhs {
        b.tick()?;
        if eq(key, k, b)? {
            return subtract(n, cast_count(method, v)?, b);
        }
    }
    Ok(n)
}

/// An earlier match or positive difference can skip a later key clash, so every pair of keys
/// must compare where the order of either operand is uncertain
fn refuse_uncertain_clash(lhs: &Graph, rhs: &Graph, b: Budget<'_>) -> R<()> {
    for (key, _) in lhs {
        for (other, _) in rhs {
            b.tick()?;
            if let Err(e) = eq(key, other, b) {
                return Err(if e.is_tlc_error() {
                    Fault::unsupported("bag comparison with unknown key comparison order")
                } else {
                    e
                });
            }
        }
    }
    Ok(())
}

/// BagDiff retains positive differences in the left operand's order
pub fn bag_diff(left: &Value, right: &Value, b: Budget<'_>) -> R<Value> {
    let (lhs, rhs, order) = operands(Method::BagDiff, left, right, b)?;
    if uncertain_order(right, &rhs) {
        refuse_uncertain_clash(&lhs, &rhs, b)?;
    }
    let mut out = b.vec(lhs.len())?;
    for (k, v) in lhs {
        b.tick()?;
        let n = difference(Method::BagDiff, &k, &v, &rhs, b)?;
        if n > 0 {
            out.push((k, Value::Int(n)))
        }
    }
    if order == Normalization::Normalized {
        fun_sorted(out, Dom::Listed, b)
    } else {
        Value::insertion_function(out, b)
    }
}

/// SqSubseteq stops at the first positive Java int difference, including absent keys
pub fn sq_subseteq(left: &Value, right: &Value, b: Budget<'_>) -> R<bool> {
    let (lhs, rhs, _) = operands(Method::SqSubseteq, left, right, b)?;
    let uncertain_left = uncertain_order(left, &lhs);
    if uncertain_left && (has_uncast_count(&lhs) || has_uncast_count(&rhs)) {
        return Err(Fault::unsupported(
            "subbag comparison with unknown count cast order",
        ));
    }
    if uncertain_left || uncertain_order(right, &rhs) {
        refuse_uncertain_clash(&lhs, &rhs, b)?;
    }
    for (k, v) in lhs {
        b.tick()?;
        if difference(Method::SqSubseteq, &k, &v, &rhs, b)? > 0 {
            return Ok(false);
        }
    }
    Ok(true)
}

fn listed(op: &str, s: &Value, b: Budget<'_>) -> R<crate::Items<Value>> {
    if !tlc_enumerable(s) {
        return Err(module_argument(op, "a finite enumerable set", s, b));
    }
    s.normalized_members(b)
}

/// BagUnion normalizes the outer set and returns a singleton's member verbatim
pub fn bag_union(set: &Value, b: Budget<'_>) -> R<Value> {
    let xs = listed("BagUnion", set, b)?;
    let Some((first, rest)) = xs.split_first() else {
        return Ok(empty_bag());
    };
    if rest.is_empty() {
        return Ok(first.clone());
    }
    let snapshot = |x: &Value| {
        x.fcn_entries(b)?.ok_or_else(|| match set.to_tla_string(b) {
            Ok(text) => Fault::module(format!("Attempted to apply BagUnion to the following set, whose\nelement is not a bag:\n{}",crate::formats::ppr(&text))),
            Err(f) => f,
        })
    };
    let mut out = ValueVec::from_entries(snapshot(first)?, b)?;
    for bag in rest {
        b.tick()?;
        let entries = snapshot(bag)?;
        if !out.entries().is_empty()
            && uncertain_order(bag, &entries)
            && (has_uncast_count(&entries) || has_uncast_count(out.entries()))
        {
            return Err(Fault::unsupported(
                "BagUnion with unknown order of count casts and additions",
            ));
        }
        for (k, v) in entries {
            accumulate(Method::BagUnion, &mut out, k, v, b)?
        }
    }
    copied(out, b)
}

/// BagOfAll applies the operator once per key, coalescing equal results
pub fn bag_of_all(bag: &Value, b: Budget<'_>, mut op: impl FnMut(&Value) -> R<Value>) -> R<Value> {
    let mut out = ValueVec::new();
    let entries = bag.fcn_entries(b)?.ok_or_else(|| {
        argument(
            Position::Second,
            "BagOfAll",
            "function with a finite domain",
            bag,
            b,
        )
    })?;
    if uncertain_order(bag, &entries) {
        return Err(Fault::unsupported(
            "BagOfAll with unknown domain insertion order",
        ));
    }
    for (k, v) in entries {
        b.tick()?;
        accumulate(Method::BagOfAll, &mut out, op(&k)?, v, b)?;
    }
    copied(out, b)
}

/// BagToSet returns the domain without inspecting multiplicities
pub fn bag_to_set(bag: &Value, b: Budget<'_>) -> R<Value> {
    let bag = bag
        .to_fcn_rcd(b)?
        .ok_or_else(|| module_argument("BagToSet", "a function with a finite domain", bag, b))?;
    if bag.normalization() == Normalization::Insertion {
        bag.normalize_keys(b)?;
        let entries = bag.graph(b)?.expect("converted function has a graph");
        return Ok(Value::set_sorted(
            b.items_from(entries.len(), entries.into_iter().map(|(k, _)| k))?,
        ));
    }
    bag.domain(b)
}

/// SetToBag lists and normalizes the set, whatever its form, and gives each member one copy
pub fn set_to_bag(set: &Value, b: Budget<'_>) -> R<Value> {
    // TLC's SetToBag uses the BagToSet diagnostic
    if !tlc_enumerable(set) {
        return Err(module_argument(
            "BagToSet",
            "a function with a finite domain",
            set,
            b,
        ));
    }
    let xs = set.normalized_members(b)?;
    let ones = xs.iter().cloned().map(|k| (k, Value::Int(1)));
    fun_sorted(b.collect(ones)?, Dom::Listed, b)
}
