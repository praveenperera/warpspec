//! Pure standard operators with caller-supplied TLA+ operator arguments
use std::collections::HashSet;

use crate::diagnostic::{Method, Position, argument};
use crate::vect::ValueVec;
use crate::{Budget, Dom, Lazy, Value, eq, fun_sorted, member};
use warpspec_value::{Fault, R};

/// All permutations of a finite set as sequences
pub fn set_to_seqs(set: &Value, b: Budget<'_>) -> R<Value> {
    if !crate::tlc_enumerable(set) {
        return Err(crate::module_argument("SetToSeqs", "a finite set", set, b));
    }
    permutations(set, true, b)
}

pub(crate) fn permutations(set: &Value, sequences: bool, b: Budget<'_>) -> R<Value> {
    let xs = set.members(b)?;
    let n = xs.len();
    let count = (1..=n)
        .try_fold(1usize, usize::checked_mul)
        .filter(|c| *c as u64 <= warpspec_value::LIST_LIMIT)
        .ok_or_else(|| Fault::unsupported("too many permutations to list"))?;
    let mut out = b.vec(count)?;
    let mut p = b.collect(0..n)?;
    loop {
        b.tick()?;
        let values = p.iter().map(|&j| xs[j].clone());
        let v = if sequences && n != 0 {
            Value::tuple(b.items_from(n, values)?)
        } else {
            fun_sorted(b.collect(xs.iter().cloned().zip(values))?, Dom::Listed, b)?
        };
        out.push(v);
        let Some(i) = (1..n).rev().find(|&i| p[i - 1] < p[i]) else {
            break;
        };
        let j = (i..n)
            .rev()
            .find(|&j| p[i - 1] < p[j])
            .expect("increasing pair");
        p.swap(i - 1, j);
        p[i..].reverse();
    }
    Ok(Value::set_sorted(b.items(out)?))
}

// a normalized SetEnumValue searches the lexicographic permutation at each
// midpoint. Unrank just that function instead of allocating n! functions
pub(crate) fn search_permutations(x: &Value, base: &Value, b: Budget<'_>) -> R<bool> {
    let domain = base.members(b)?;
    let n = domain.len();
    let count = (1..=n)
        .try_fold(1usize, usize::checked_mul)
        .ok_or_else(|| Fault::unsupported("permutation count exceeds the address space"))?;
    let (mut lo, mut hi) = (0, count);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let mut rank = mid;
        let mut block = count;
        let mut available = b.vec_of(&domain)?;
        let mut graph = b.vec(n)?;
        for key in domain.iter() {
            b.tick()?;
            block /= available.len();
            graph.push((key.clone(), available.remove(rank / block)));
            rank %= block;
        }
        let f = fun_sorted(graph, Dom::Listed, b)?;
        match crate::cmp(x, &f, b)? {
            std::cmp::Ordering::Less => hi = mid,
            std::cmp::Ordering::Greater => lo = mid + 1,
            std::cmp::Ordering::Equal => return Ok(true),
        }
    }
    Ok(false)
}

pub(crate) fn is_permutation(
    candidate: &Value,
    kv: Vec<(Value, Value)>,
    base: &Value,
    b: Budget<'_>,
) -> R<bool> {
    if kv.len() as u64 != crate::tlc_size(base, b)? {
        return Ok(false);
    }
    let domain = base.members(b)?;
    for ((key, _), expected) in kv.iter().zip(domain.iter()) {
        b.tick()?;
        candidate.check_interval_key(expected, crate::val::IntervalCheck::Equality, b)?;
        if !eq(expected, key, b)? {
            return Ok(false);
        }
    }
    // once no permutation matches this prefix, TLC never compares the remaining values
    let mut used = b.vec(domain.len())?;
    used.resize(domain.len(), false);
    'entry: for (_, v) in kv {
        for (taken, candidate) in used.iter_mut().zip(domain.iter()) {
            b.tick()?;
            if !*taken && eq(candidate, &v, b)? {
                *taken = true;
                continue 'entry;
            }
        }
        return Ok(false);
    }
    Ok(true)
}

/// TLC's UNION retains a UnionValue unless both levels are enumerations
pub fn union(s: Value, b: Budget<'_>) -> R<Value> {
    if !crate::is_set_enum(&s) {
        return Ok(Value::Lazy(Lazy::Union(s).into()));
    }
    let enumeration = |v: &Value| match crate::set_enum_items(v) {
        Some(xs) => Ok(xs.clone()),
        None => v.members(b),
    };
    let outer = enumeration(&s)?;
    if !outer.iter().all(crate::is_set_enum) {
        return Ok(Value::Lazy(Lazy::Union(s).into()));
    }
    let mut out = ValueVec::new();
    for inner in outer.iter() {
        for x in enumeration(inner)?.iter() {
            b.tick()?;
            if !contains(out.entries(), x, b)? {
                out.push(x.clone(), b)?;
            }
        }
    }
    Value::enumeration(out.into_entries(), b)
}

fn contains(xs: &[Value], x: &Value, b: Budget<'_>) -> R<bool> {
    for y in xs {
        b.tick()?;
        if eq(y, x, b).map_err(b.on_source(Fault::demote_module))? {
            return Ok(true);
        }
    }
    Ok(false)
}

pub use crate::val::ModelUpdate;

/// Binary union dispatches to the first reducible operand
pub fn cup(mut a: Value, mut c: Value, b: Budget<'_>) -> R<Value> {
    if !crate::is_reducible(&a) && crate::is_reducible(&c) {
        std::mem::swap(&mut a, &mut c)
    }
    if crate::is_empty_reducible(&a) {
        return Ok(c);
    }
    if !crate::is_reducible(&c) {
        return Ok(Value::Lazy(Lazy::cup(a, c).into()));
    }
    // SetEnumValue.cup copies the left vector as written and only calls elements on the right
    let left = match crate::set_enum_items(&a) {
        Some(xs) => xs.clone(),
        None => a.members_for_enum(b)?,
    };
    b.check_set_size(left.len() as u64)?;
    let right = c.members_for_enum(b)?;
    if let [x] = &right[..]
        && let Some(result) = ModelUpdate::Add.apply(&a, x, b)?
    {
        return Ok(result);
    }
    // a listed prefix and a compatible singleton need only one allocation
    if matches!(a, Value::Set(_))
        && let [x] = &right[..]
        && crate::val::concrete(x)
        && left.iter().all(crate::val::concrete)
    {
        let Err(at) =
            crate::val::search_set(x, &left, b).map_err(b.on_source(Fault::demote_module))?
        else {
            return Ok(a);
        };
        b.check_set_size(left.len() as u64 + 1)?;
        let entries = left[..at]
            .iter()
            .chain(std::iter::once(x))
            .chain(&left[at..]);
        return Ok(Value::set_sorted(
            b.items_from(left.len() + 1, entries.cloned())?,
        ));
    }
    let maps = model_maps(&left, &right);
    let mut xs = ValueVec::from_entries(b.vec_of(&left)?, b)?;
    for (i, x) in right.iter().enumerate() {
        b.tick()?;
        let held = match &maps {
            // the first search leaves the set as TLC's does, and no later one changes it
            Some(maps) if i > 0 => model_map(x).is_some_and(|x| maps.contains(&x)),
            _ => member(x, &a, b).map_err(b.on_source(Fault::demote_module))?,
        };
        if !held {
            xs.push(x.clone(), b)?
        }
    }
    Value::enumeration(xs.into_entries(), b)
}

/// The fewest comparisons a union makes one by one before [`model_maps`] is worth its memory
const MANY_COMPARISONS: usize = 1 << 16;

/// The members of `left` by what they map, where there are many on both sides and each is a
/// function from untyped model values to untyped model values, as the sets of permutations a
/// SYMMETRY unites are. Comparing two of those never fails, so looking one up gives what
/// comparing it with every member does
fn model_maps(left: &[Value], right: &[Value]) -> Option<HashSet<ModelMap>> {
    if left.len().saturating_mul(right.len()) < MANY_COMPARISONS
        || !right.iter().all(|x| model_map(x).is_some())
    {
        return None;
    }
    left.iter().map(model_map).collect()
}

/// A function between untyped model values, by their ranks in the order of its keys
type ModelMap = Vec<(usize, usize)>;

fn model_map(x: &Value) -> Option<ModelMap> {
    let untyped = |x: &Value| match x {
        Value::Model(m) if crate::model_type(m).is_none() => Some(m.rank()),
        _ => None,
    };
    let Value::Fun(entries, _) = x else {
        return None;
    };
    let pairs = entries
        .iter()
        .map(|(k, v)| Some((untyped(k)?, untyped(v)?)));
    let mut map: ModelMap = pairs.collect::<Option<_>>()?;
    map.sort_unstable();
    Some(map)
}

/// Left-biased function override, preserving construction order for subsequent folds
pub fn override_function(left: &Value, right: &Value, b: Budget<'_>) -> R<Value> {
    let lhs = left.fcn_entries(b)?;
    let rhs = right.fcn_entries(b)?;
    let lhs = lhs.ok_or_else(|| argument(Position::First, "@@", "function", left, b))?;
    let rhs = rhs.ok_or_else(|| argument(Position::Second, "@@", "function", right, b))?;
    Value::insertion_function(override_entries(lhs, rhs, b)?, b)
}

/// The graph `TLC.CombineFcn` builds from two snapshots: every left entry in order, then each
/// right entry whose key, as the receiver of `equals`, matches no left key. Images are carried
/// unread
fn override_entries(
    lhs: Vec<(Value, Value)>,
    rhs: Vec<(Value, Value)>,
    b: Budget<'_>,
) -> R<Vec<(Value, Value)>> {
    let len = lhs.len();
    let mut out = ValueVec::from_entries(lhs, b)?;
    'rhs: for (k, v) in rhs {
        for (existing, _) in &out.entries()[..len] {
            b.tick()?;
            if eq(&k, existing, b)? {
                continue 'rhs;
            }
        }
        out.push((k, v), b)?;
    }
    Ok(out.into_entries())
}

/// FiniteSets checks Enumerable before it calls size
pub fn cardinality(v: &Value, b: Budget<'_>) -> R<Value> {
    if !crate::tlc_enumerable(v) {
        let value = crate::formats::ppr(
            &v.argument_text(b)
                .map_err(|f| Method::Cardinality.wrap(f))?,
        );
        return Err(Fault::module(format!(
            "Attempted to compute cardinality of the value\n{value}"
        )));
    }
    // MethodValue reports an exception from size() at the call site, without
    // the set's source chain that would make TLC replay further initial states
    let n = crate::tlc_size(v, b).map_err(|f| match f {
        Fault::Sourced(m) => Fault::Method(m),
        other => other,
    })?;
    b.integers
        .checked(i64::try_from(n).ok(), || "Cardinality".into())
        .map(Value::Int)
}

/// IsFiniteSet calls isFinite even on tuples, records and functions
pub fn is_finite_set(v: &Value, b: Budget<'_>) -> R<bool> {
    match v {
        _ if v.runtime_class() == crate::RuntimeClass::FcnLambda => {
            // caching the graph does not change which Java isFinite method is called
            let text = v.argument_text(b)?;
            Err(Method::IsFiniteSet.core(&format!(
                "Attempted to check if the function:\n{}\nis a finite set.",
                crate::formats::ppr(&text)
            )))
        }
        _ if v.is_fcn() => Ok(true),
        _ if v.is_set() => crate::finite_val(v, b),
        _ => Err(Method::IsFiniteSet.core(&format!(
            "Attempted to check if the {} {v} is a finite set.",
            v.describe()
        ))),
    }
}

/// SetToSeq lists a set in TLC order
pub fn set_to_seq(set: &Value, b: Budget<'_>) -> R<Value> {
    if !crate::tlc_enumerable(set) {
        return Err(Method::SetToSeq.null(r#"Cannot invoke "tlc2.value.impl.Value.normalize()" because the return value of "tlc2.value.impl.Value.toSetEnum()" is null"#));
    }
    set.members(b).map(Value::tuple)
}

fn remove_matching(
    seq: &Value,
    b: Budget<'_>,
    op: &'static str,
    mut predicate: impl FnMut(&Value) -> R<bool>,
) -> R<Value> {
    let xs = seq
        .tuple_items(b)?
        .ok_or_else(|| argument(Position::First, op, "sequence", seq, b))?;
    for (i, x) in xs.iter().enumerate() {
        b.tick()?;
        if predicate(x)? {
            let mut out = b.vec_of(&xs)?;
            out.remove(i);
            return Ok(Value::tuple(b.items(out)?));
        }
    }
    Ok(Value::tuple(xs))
}

/// LongestCommonPrefix of a nonempty set of tuples or strings
///
/// Refuses a string prefix if Java indexes past the end of a shorter operand
/// or the result would contain half of a UTF-16 surrogate pair
pub fn longest_common_prefix(s: &Value, interner: &crate::Interner, b: Budget<'_>) -> R<Value> {
    let invalid = |kind| {
        Method::LongestCommonPrefix.wrap(argument(
            Position::Only,
            "LongestCommonPrefix",
            kind,
            s,
            b,
        ))
    };
    if !crate::tlc_enumerable(s) {
        return Err(invalid("non-empty set"));
    }
    let xs = s.members(b)?;
    let (first, rest) = xs.split_first().ok_or_else(|| invalid("non-empty set"))?;
    if let Value::Str(text) = first {
        // Java compares UTF-16 code units against the first interned string
        let mut prefix = b.collect(text.as_str().encode_utf16())?;
        for v in rest {
            if prefix.is_empty() {
                break;
            }
            let Value::Str(other) = v else {
                return Err(Fault::eval("expected a string"));
            };
            let mut units = other.as_str().encode_utf16();
            for (i, &unit) in prefix.iter().enumerate() {
                b.tick()?;
                let next = units.next().ok_or_else(|| {
                    Fault::unsupported("prefix length depends on TLC string interning order")
                })?;
                if next != unit {
                    prefix.truncate(i);
                    break;
                }
            }
        }
        let text = String::from_utf16(&prefix)
            .map_err(|_| Fault::unsupported("prefix ends within a surrogate pair"))?;
        return Ok(Value::Str(interner.atom(&text)));
    }
    let sequence = |v: &Value| v.tuple_items(b)?.ok_or_else(|| invalid("sequence"));
    let first = sequence(first)?;
    let mut n = first.len();
    for v in rest {
        let ys = sequence(v)?;
        n = n.min(ys.len());
        for i in 0..n {
            b.tick()?;
            if !eq(&first[i], &ys[i], b)? {
                if i == 0 {
                    return Ok(Value::empty_seq());
                }
                n = i;
                break;
            }
        }
    }
    Ok(Value::tuple(b.items_of(&first[..n])?))
}

/// Bitwise Java overrides with the operands used by each operation
#[derive(Clone, Copy, Debug)]
pub enum Bitwise {
    And(i32, i32),
    Or(i32, i32),
    Xor(i32, i32),
    Not(i32),
    ShiftRight(i32, i32),
}
impl Bitwise {
    /// Evaluate with Java int shift masking and logical right shift
    pub fn eval(self) -> Value {
        let v = match self {
            Self::And(a, b) => a & b,
            Self::Or(a, b) => a | b,
            Self::Xor(a, b) => a ^ b,
            Self::Not(x) => !x & (i32::MAX >> (x.leading_zeros().wrapping_sub(1) & 31)),
            Self::ShiftRight(x, n) => {
                (x.cast_unsigned().wrapping_shr(n.cast_unsigned())).cast_signed()
            }
        };
        Value::Int(v.into())
    }
}

// Arrays.sort starts with a natural run, then binary-inserts the remaining
// elements of a short array. An incoming lambda can fail only as receiver
fn sort_images<T>(values: &mut [T], image: impl Fn(&T) -> &Value, b: Budget<'_>) -> R<()> {
    if values.len() < 2 {
        return Ok(());
    }
    let compare = |a: &T, c: &T| {
        b.tick()?;
        crate::cmp(image(a), image(c), b)
    };
    let descending = compare(&values[1], &values[0])?.is_lt();
    let mut end = 2;
    while end < values.len() && compare(&values[end], &values[end - 1])?.is_lt() == descending {
        end += 1;
    }
    if descending {
        values[..end].reverse();
    }
    if end == values.len() {
        return Ok(());
    }
    if values.len() >= 32 {
        if !values.iter().all(|x| crate::val::concrete(image(x)))
            && !values.iter().all(|x| crate::val::untyped_model(image(x)))
        {
            return Err(Fault::unsupported(
                "sorting multiple Java runs of deferred function images",
            ));
        }
        return crate::try_sort_by(values, b, compare);
    }
    for at in end..values.len() {
        let (mut lo, mut hi) = (0, at);
        while lo < hi {
            let mid = (lo + hi) / 2;
            if compare(&values[at], &values[mid])?.is_lt() {
                hi = mid
            } else {
                lo = mid + 1
            }
        }
        values[lo..=at].rotate_right(1);
    }
    Ok(())
}

/// Functions!IsInjective sorts only a private tuple conversion
pub fn is_injective(v: &Value, budget: Budget<'_>) -> R<bool> {
    let function = v.to_fcn_rcd(budget)?;
    let f = function.as_ref().unwrap_or(v);
    if let Value::Seq(xs, _) = f
        && !matches!(v, Value::Seq(_, Dom::Tuple | Dom::Interval))
    {
        let mut values = budget.vec_of(xs)?;
        sort_images(&mut values, |x| x, budget)?;
        for pair in values.windows(2) {
            budget.tick()?;
            if eq(&pair[0], &pair[1], budget)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    let values = match f {
        Value::Seq(xs, _) => budget.collect(xs.iter())?,
        Value::Rec(fs, _) => budget.collect(fs.snapshot_iter().map(|(_, x)| x))?,
        Value::Fun(kv, _) => budget.collect(kv.snapshot_iter().map(|(_, x)| x))?,
        Value::Lazy(l) if let Lazy::RecSet(fs) = &**l => {
            budget.collect(fs.iter().map(|(_, s)| s))?
        }
        _ => {
            return Err(argument(
                Position::Only,
                "IsInjective",
                "function",
                v,
                budget,
            ));
        }
    };
    for (i, a) in values.iter().enumerate() {
        for b in &values[i + 1..] {
            budget.tick()?;
            if eq(a, b, budget)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// A clock host in the Java map's key representation
pub fn clock_key<'a>(host: &'a Value, budget: Budget<'_>) -> R<warpspec_modules::fp64::Key<'a>> {
    use warpspec_modules::fp64::Key;
    match host {
        Value::Str(s) => Ok(Key::Str(s.as_str())),
        Value::Int(n) => budget
            .java_int(*n, || {
                Fault::module(format!("TLC can't handle a number this big.\n{n}"))
            })
            .map(Key::Int),
        _ => Err(Fault::unsupported(format!(
            "VectorClocks!CausalOrder with a host {host} that is neither a string nor an integer"
        ))),
    }
}

/// Contains compares the sequence elements from left to right
pub fn contains_in_seq(seq: &Value, x: &Value, b: Budget<'_>) -> R<bool> {
    for v in seq
        .tuple_items(b)?
        .ok_or_else(|| argument(Position::Only, "Contains", "sequence", seq, b))?
        .iter()
    {
        b.tick()?;
        if eq(v, x, b)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// RemoveFirst drops only the first equal element
pub fn remove_first(seq: &Value, x: &Value, b: Budget<'_>) -> R<Value> {
    remove_matching(seq, b, "RemoveFirst", |v| eq(v, x, b))
}

/// IsPrefix compares only the required prefix, after checking the lengths
pub fn is_prefix(prefix: &Value, seq: &Value, b: Budget<'_>) -> R<bool> {
    if let (Value::Str(p), Value::Str(s)) = (prefix, seq) {
        return Ok(s.as_str().starts_with(p.as_str()));
    }
    let convert = |v: &Value| v.tuple_items(b).map_err(|f| Method::IsPrefix.wrap(f));
    let p = convert(prefix)?;
    let xs = convert(seq)?;
    let null = |slot| {
        Method::IsPrefix.null(&format!(
            r#"Cannot invoke "tlc2.value.impl.TupleValue.size()" because "<local{slot}>" is null"#
        ))
    };
    let p = p.ok_or_else(|| null(2))?;
    let xs = xs.ok_or_else(|| null(3))?;
    if p.len() > xs.len() {
        return Ok(false);
    }
    for (x, y) in p.iter().zip(xs.iter()) {
        b.tick()?;
        if !eq(x, y, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Suffixes includes the empty tuple
pub fn suffixes(seq: &Value, b: Budget<'_>) -> R<Value> {
    let xs = seq
        .tuple_items(b)?
        .ok_or_else(|| argument(Position::Only, "Suffixes", "sequence", seq, b))?;
    let mut out = Vec::new();
    for i in (0..=xs.len()).rev() {
        b.tick()?;
        b.push(&mut out, Value::tuple(b.items_of(&xs[i..])?))?
    }
    Ok(Value::set_sorted(b.items(out)?))
}

/// AllSubSeqs preserves element order while removing arbitrary positions
pub fn all_sub_seqs(seq: &Value, b: Budget<'_>) -> R<Value> {
    let xs = seq
        .tuple_items(b)?
        .ok_or_else(|| argument(Position::Only, "AllSubSeqs", "sequence", seq, b))?;
    if xs.len() > warpspec_value::MAX_SUBSET_BASE {
        return Err(Fault::unsupported("too many subsequences to list"));
    }
    let mut out = Vec::new();
    for mask in 0..1usize << xs.len() {
        b.tick()?;
        let items = xs
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, x)| x.clone());
        b.push(
            &mut out,
            Value::tuple(b.items_from(mask.count_ones() as usize, items)?),
        )?;
    }
    Value::enumeration(out, b)
}

/// String overrides of ReplaceFirstSubSeq and ReplaceAllSubSeqs
pub use warpspec_sema::overrides::replace_string;

/// AntiFunction chooses the first preimage in normalized domain order
pub fn anti_function(f: &Value, b: Budget<'_>) -> R<Value> {
    f.normalize_order_in(b)?;
    let entries = f
        .graph(b)?
        .ok_or_else(|| argument(Position::Only, "AntiFunction", "functions", f, b))?;
    // stable sorting keeps the first preimage in domain order for each image
    let mut inverse = b.collect(entries.into_iter().map(|(k, v)| (v, k)))?;
    sort_images(&mut inverse, |x| &x.0, b)?;
    let mut out: Vec<(Value, Value)> = b.vec(inverse.len())?;
    for (image, key) in inverse {
        b.tick()?;
        if let Some((prior, _)) = out.last()
            && eq(&image, prior, b)?
        {
            continue;
        }
        out.push((image, key));
    }
    fun_sorted(out, Dom::Listed, b)
}

/// Evaluate pure CommunityModules methods that take only TLA+ values
pub fn community_method(
    op: warpspec_sema::overrides::JavaOverride,
    args: &[Value],
    b: Budget<'_>,
) -> Option<R<Value>> {
    use warpspec_sema::overrides::JavaOverride as Id;
    Some(match (op, args) {
        (Id::AllSubSeqs, [seq]) => all_sub_seqs(seq, b),
        (Id::AntiFunction, [f]) => anti_function(f, b),
        (Id::SetToSeqs, [set]) => set_to_seqs(set, b),
        (Id::Contains, [seq, x]) => contains_in_seq(seq, x, b).map(Value::Bool),
        (Id::RemoveFirst, [seq, x]) => remove_first(seq, x, b),
        (Id::Suffixes, [seq]) => suffixes(seq, b),
        (Id::IsPrefix, [prefix, seq]) => is_prefix(prefix, seq, b).map(Value::Bool),
        (Id::IsInjective, [f]) => is_injective(f, b).map(Value::Bool),
        _ => return None,
    })
}
