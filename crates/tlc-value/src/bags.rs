//! TLC Bags and BagsExt operations on function snapshots
use crate::{Budget, Dom, Normalization, Value, eq, fun_sorted, module_argument, tlc_enumerable};
use warpspec_value::{Fault, R};

use crate::diagnostic::{Method, Position, argument};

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

/// A bag count must fit TLC's signed Java integer before arithmetic
pub fn integer(v: &Value) -> R<i32> {
    i32::try_from(v.as_int()?)
        .map_err(|_| Fault::unsupported("bag multiplicity outside TLC's integers"))
}

fn cast_count(method: Method, v: &Value) -> R<i32> {
    match v {
        Value::Int(_) => integer(v),
        _ => Err(method.cast(v)),
    }
}

fn add(x: i32, y: i32) -> R<Value> {
    x.checked_add(y)
        .map(|n| Value::Int(n.into()))
        .ok_or_else(|| Fault::integer_overflow(&format!("{x}+{y}")))
}

fn valid(kv: &Graph) -> bool {
    kv.iter()
        .all(|(_, v)| matches!(v, Value::Int(1..=2147483647)))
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
    let mut total = 0i32;
    for (_, count) in graph("BagCardinality", v, b)? {
        b.tick()?;
        if !matches!(count, Value::Int(n) if n > 0) {
            return Err(module_argument("BagCardinality", "a bag", v, b));
        }
        let n = integer(&count)?;
        total = total
            .checked_add(n)
            .ok_or_else(|| Fault::integer_overflow(&format!("{total}+{n}")))?;
    }
    Ok(Value::Int(total.into()))
}

fn lookup(method: Method, op: &str, key: &Value, v: &Value, b: Budget<'_>) -> R<i32> {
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
    lookup(Method::CopiesIn, "CopiesIn", key, v, b).map(|n| Value::Int(n.into()))
}

/// BagIn tests for a strictly positive count
pub fn bag_in(key: &Value, v: &Value, b: Budget<'_>) -> R<bool> {
    Ok(lookup(Method::BagIn, "BagIn", key, v, b)? > 0)
}

/// Insert a mapped key, adding counts only when two keys coincide
fn accumulate(method: Method, out: &mut Graph, key: Value, count: Value, b: Budget<'_>) -> R<()> {
    for (k, n) in out.iter_mut() {
        b.tick()?;
        if eq(&key, k, b)? {
            *n = add(cast_count(method, n)?, cast_count(method, &count)?)?;
            return Ok(());
        }
    }
    b.check_set_size(out.len() as u64 + 1)?;
    b.push(out, (key, count))
}

/// BagCup compares each right key with the original left keys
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
    let mut out = checked(a, left, Position::First)?;
    let rhs = checked(c, right, Position::Second)?;
    let len = out.len();
    'right: for (k, v) in rhs {
        for (key, count) in &mut out[..len] {
            b.tick()?;
            if eq(&k, key, b)? {
                *count = add(integer(count)?, integer(&v)?)?;
                continue 'right;
            }
        }
        b.check_set_size(out.len() as u64 + 1)?;
        b.push(&mut out, (k, v))?;
    }
    Value::insertion_function(out, b)
}

fn difference(method: Method, key: &Value, count: &Value, rhs: &Graph, b: Budget<'_>) -> R<i32> {
    let n = cast_count(method, count)?;
    for (k, v) in rhs {
        b.tick()?;
        if eq(key, k, b)? {
            return Ok(n.wrapping_sub(cast_count(method, v)?));
        }
    }
    Ok(n)
}

/// BagDiff retains positive differences in the left operand's order
pub fn bag_diff(left: &Value, right: &Value, b: Budget<'_>) -> R<Value> {
    let (lhs, rhs, order) = operands(Method::BagDiff, left, right, b)?;
    let mut out = b.vec(lhs.len())?;
    for (k, v) in lhs {
        b.tick()?;
        let n = difference(Method::BagDiff, &k, &v, &rhs, b)?;
        if n > 0 {
            out.push((k, Value::Int(n.into())))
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
    let mut out = snapshot(first)?;
    b.check_set_size(out.len() as u64)?;
    for bag in rest {
        b.tick()?;
        for (k, v) in snapshot(bag)? {
            accumulate(Method::BagUnion, &mut out, k, v, b)?
        }
    }
    Value::insertion_function(out, b)
}

/// BagOfAll applies the operator once per key, coalescing equal results
pub fn bag_of_all(bag: &Value, b: Budget<'_>, mut op: impl FnMut(&Value) -> R<Value>) -> R<Value> {
    let mut out = Vec::new();
    let entries = bag.fcn_entries(b)?.ok_or_else(|| {
        argument(
            Position::Second,
            "BagOfAll",
            "function with a finite domain",
            bag,
            b,
        )
    })?;
    for (k, v) in entries {
        b.tick()?;
        accumulate(Method::BagOfAll, &mut out, op(&k)?, v, b)?;
    }
    Value::insertion_function(out, b)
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

/// SetToBag converts a normalized set enumeration to unit counts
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
    fun_sorted(
        b.collect(xs.iter().cloned().map(|k| (k, Value::Int(1))))?,
        Dom::Listed,
        b,
    )
}

/// FoldBag calls the operator with the accumulator first, in snapshot order
pub fn fold_bag(
    bag: &Value,
    mut acc: Value,
    b: Budget<'_>,
    mut op: impl FnMut(Value, &Value) -> R<Value>,
) -> R<Value> {
    let entries = bag
        .fcn_entries(b)?
        .ok_or_else(|| argument(Position::Third, "FoldBag", "bag", bag, b))?;
    for (k, n) in entries {
        if !matches!(n, Value::Int(i) if i > 0) {
            let count = crate::formats::ppr(&n.to_tla_string(b)?);
            let key = crate::formats::ppr(&k.to_tla_string(b)?);
            return Err(Fault::module(format!(
                "Applying FoldBag to the following value,\nwhich is not an element of Nat:\n{count} (in: {key}:>{count})"
            )));
        }
        for _ in 0..integer(&n)? {
            b.tick()?;
            acc = op(acc, &k)?
        }
    }
    Ok(acc)
}
