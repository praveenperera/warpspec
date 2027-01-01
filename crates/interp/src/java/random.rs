//! Randomization's operators, drawn without the run's Java generator, so an explicit seed
//! refuses them

use warpspec_abi::effect_gate::{EffectEvent, Observation};
use warpspec_sema::hir::JavaNative;
use warpspec_tlc_value::draw::DrawCall;

use super::Call;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::value::{Budget, Dom, Lazy, Value, fun_sorted};

impl<'p> Machine<'p> {
    /// The draw a [`super::Reach::Random`] operator makes, recorded for the finalizer that
    /// repeats it
    pub(super) fn draw_at_random(&self, call: &Call<'_>) -> R<Value> {
        match (call.op(), call.vals) {
            (JavaNative::RandomSubset, [k, s]) => {
                self.record_draw(DrawCall::RandomSubset(k, s), self.random_subset(k, s)?)
            }
            (JavaNative::RandomSetOfSubsets, [k, n, s]) => self.record_draw(
                DrawCall::RandomSetOfSubsets(k, n, s),
                self.random_set_of_subsets(k, n, s)?,
            ),
            (JavaNative::RandomSubsetSet, [k, p, s]) => self.record_draw(
                DrawCall::RandomSubsetSet(k, p, s),
                self.random_subset_set(k, p, s)?,
            ),
            _ => Err(call.rejected()),
        }
    }

    /// Ensures Randomization draws only run unseeded (matching `BuiltinId::RandomElement`'s seeded
    /// soundness contract: an explicit `-seed` depends on TLC's Java `RandomGenerator`).
    fn check_randomization_allowed(&self, op: &str) -> R<()> {
        if self.prog.seed.is_some() {
            return Err(Fault::unsupported(format!(
                "{op}, which TLC computes from its Java RandomGenerator (seeded)"
            )));
        }
        Ok(())
    }

    /// Randomization requires a finite EnumerableValue before it attempts a draw
    fn random_domain(&self, s: &Value) -> R<()> {
        if !warpspec_tlc_value::tlc_enumerable(s)
            || !warpspec_tlc_value::finite_val(s, self.budget())?
        {
            return Err(Value::module_fault(
                s,
                format!("Expected a finite enumerable set, got {s}"),
            ));
        }
        Ok(())
    }

    /// `Randomization!RandomSubset(k, S)`: draws `k` elements of finite set `S` without
    /// replacement (or all of `S` if `k >= Cardinality(S)`), sampling lazily over intervals,
    /// Cartesian products, function sets, record sets, and power sets without enumerating them.
    fn random_subset(&self, k: &Value, s: &Value) -> R<Value> {
        self.check_randomization_allowed("Randomization!RandomSubset")?;
        let Value::Int(k) = k else {
            return Err(Value::module_fault(
                k,
                format!("RandomSubset of {k}, which is no integer"),
            ));
        };
        self.random_domain(s)?;
        // RandomSubset passes negative integers to the sampler, which throws at runtime
        if *k < 0 {
            return Err(Fault::eval(format!(
                "Attempted to apply the operator overridden by the Java method\n\
                 public static tlc2.value.impl.Value tlc2.module.Randomization.RandomSubset(tlc2.value.impl.Value,tlc2.value.impl.Value),\n\
                 but it produced the following error:\n\
                 {k}"
            )));
        }
        let budget = self.budget();
        let k_usize = *k as usize;
        if let Some(sampled) = self.lazy_random_subset(k_usize, s, budget)? {
            return Ok(sampled);
        }
        let mut xs: Vec<Value> = s.members(budget)?.iter().cloned().collect();
        let take = k_usize.min(xs.len());
        for i in 0..take {
            budget.tick()?;
            let j = i + self.draw_below((xs.len() - i) as u64) as usize;
            xs.swap(i, j);
        }
        xs.truncate(take);
        Value::set(xs, budget, false)
    }

    /// Lazy exact uniform sampling without replacement of `k` elements from `s`, returning
    /// `Ok(None)` when `s` should fall back to concrete enumeration.
    fn lazy_random_subset(&self, k: usize, s: &Value, budget: Budget<'_>) -> R<Option<Value>> {
        let Value::Lazy(l) = s else {
            return Ok(None);
        };
        if !matches!(
            **l,
            Lazy::Interval(..)
                | Lazy::Product(_)
                | Lazy::FunSet(..)
                | Lazy::RecSet(_)
                | Lazy::Subset(_)
        ) {
            return Ok(None);
        }
        // even a zero draw constructs the enumerator. Product samplers
        // can use a big integer for the product, but list its factors
        if crate::value::tlc_is_empty(s, budget)? {
            return Ok(Some(Value::empty_set()));
        }
        let size = |v: &Value| crate::value::tlc_size(v, budget).map(|_| ());
        match &**l {
            Lazy::Subset(_) | Lazy::Interval(..) => size(s)?,
            Lazy::FunSet(d, r) => {
                size(d)?;
                size(r)?;
            }
            Lazy::RecSet(fields) => fields.iter().try_for_each(|(_, v)| size(v))?,
            Lazy::Product(sets) => sets.iter().try_for_each(size)?,
            _ => return Ok(None),
        }
        let reserve = |take: usize| {
            if take as u64 > self.prog.max_set_size {
                return Err(Fault::eval(format!(
                    "Attempted to construct a set with too many elements (>{}).",
                    self.prog.max_set_size
                )));
            }
            Ok(Vec::with_capacity(take))
        };
        let out = match lazy_card(s, budget)? {
            LazyCard::Unknown => return Ok(None),
            LazyCard::Exact(n) => {
                let take = (k as u128).min(n) as usize;
                let mut out = reserve(take)?;
                // Floyd's algorithm: exact uniform sample of `take` distinct indices in `0..n`.
                let mut chosen = std::collections::HashSet::with_capacity(take);
                for j in (n - take as u128)..n {
                    budget.tick()?;
                    let t = self.draw_below_u128(j + 1);
                    if !chosen.insert(t) {
                        chosen.insert(j);
                    }
                }
                for idx in chosen {
                    budget.tick()?;
                    budget.push(&mut out, self.sample(s, Sample::Rank(idx), budget)?)?;
                }
                out
            }
            LazyCard::Huge => {
                let mut out = reserve(k)?;
                // |S| >= 2^128, so independent uniform draws collide with negligible probability.
                'draw: while out.len() < k {
                    budget.tick()?;
                    let v = self.sample(s, Sample::Draw, budget)?;
                    for existing in &out {
                        if crate::value::eq(existing, &v, budget)? {
                            continue 'draw;
                        }
                    }
                    budget.push(&mut out, v)?;
                }
                out
            }
        };
        Value::set(out, budget, false).map(Some)
    }

    /// The first component consumes the least significant digit of a rank.
    /// For sets too large to rank, draw independently at the same leaves.
    fn sample(&self, s: &Value, mut pick: Sample, budget: Budget<'_>) -> R<Value> {
        let listed = |xs: &[Value]| match pick {
            Sample::Rank(i) => Ok(xs[i as usize].clone()),
            Sample::Draw if xs.is_empty() => Err(Fault::eval("RandomSubset of an empty set")),
            Sample::Draw => Ok(xs[self.draw_below(xs.len() as u64) as usize].clone()),
        };
        let lazy = match s {
            Value::Set(xs) => return listed(xs),
            Value::Lazy(l) => &**l,
            _ => {
                return Err(Fault::eval(format!(
                    "RandomSubset of {s}, which is not a set"
                )));
            }
        };
        match lazy {
            Lazy::Interval(lo, hi) if hi >= lo => {
                let offset = match pick {
                    Sample::Rank(i) => i,
                    Sample::Draw => self.draw_below_u128(u128::from(hi.abs_diff(*lo)) + 1),
                };
                Ok(Value::Int((*lo as i128 + offset as i128) as i64))
            }
            Lazy::Product(sets) => {
                let mut elems = Vec::with_capacity(sets.len());
                for set in sets {
                    budget.tick()?;
                    let part = pick.parts(set, "component", budget)?();
                    elems.push(self.sample(set, part, budget)?);
                }
                Ok(Value::tuple(budget.items(elems)?))
            }
            Lazy::RecSet(fields) => {
                let mut pairs = Vec::with_capacity(fields.len());
                for (name, set) in fields {
                    budget.tick()?;
                    let part = pick.parts(set, "field set", budget)?();
                    pairs.push((name.clone(), self.sample(set, part, budget)?));
                }
                Value::rec(pairs, budget)
            }
            Lazy::FunSet(dom, range) => {
                let keys = dom.members(budget)?;
                if keys.is_empty() {
                    return fun_sorted(Vec::new(), Dom::of(dom), budget);
                }
                let mut next = pick.parts(range, "codomain", budget)?;
                let mut pairs = Vec::with_capacity(keys.len());
                for key in keys.iter() {
                    budget.tick()?;
                    pairs.push((key.clone(), self.sample(range, next(), budget)?));
                }
                Value::fun(pairs, Dom::of(dom), budget)
            }
            Lazy::Subset(inner) => {
                let elems = inner.members(budget)?;
                let mut out = Vec::new();
                for (i, x) in elems.iter().enumerate() {
                    let bit = match pick {
                        Sample::Rank(rank) => (rank >> i) & 1,
                        Sample::Draw => {
                            budget.tick()?;
                            u128::from(self.draw_u64() >> 63)
                        }
                    };
                    if bit == 1 {
                        out.push(x.clone());
                    }
                }
                Value::set(out, budget, false)
            }
            _ => listed(&s.members(budget)?),
        }
    }

    /// `Randomization!RandomSetOfSubsets(k, n, S)`: draws `k` subsets of `S`, each including
    /// every element independently with probability `n / Cardinality(S)`.
    fn random_set_of_subsets(&self, k: &Value, n: &Value, s: &Value) -> R<Value> {
        let op = "RandomSetOfSubsets";
        self.check_randomization_allowed(&format!("Randomization!{op}"))?;
        // TLC checks both type and sign before moving to the next argument
        let natural = |arg: &Value| match arg {
            Value::Int(n @ 0..) => Ok(*n),
            _ => Err(Value::module_fault(
                arg,
                format!("{op} expects a natural number, got {arg}"),
            )),
        };
        let (k, n) = (natural(k)?, natural(n)?);
        self.random_domain(s)?;
        let budget = self.budget();
        let xs = s.members(budget)?;
        if xs.len() < 63 && (k as u128) > (1u128 << xs.len()) {
            return Err(Fault::module(format!(
                "{op} of {k} picks from the {} subsets of {s}",
                1u128 << xs.len()
            )));
        }
        if (n as usize) > xs.len() {
            return Err(Fault::module(format!(
                "{op} of {n} out of {} elements",
                xs.len()
            )));
        }
        let mut out = Vec::with_capacity((k as usize).min(1024));
        let len = xs.len() as u64;
        for _ in 0..k {
            budget.tick()?;
            let mut sub = Vec::new();
            for x in xs.iter() {
                if len > 0 && self.draw_below(len) < (n as u64) {
                    sub.push(x.clone());
                }
            }
            budget.push(&mut out, Value::set(sub, budget, false)?)?;
        }
        Value::set(out, budget, false)
    }

    /// `Randomization!RandomSubsetSet(k, p, S)`: draws `k` subsets of `S`, each including
    /// every element independently with probability `p` (a string double in `[0, 1]`).
    fn random_subset_set(&self, k: &Value, p: &Value, s: &Value) -> R<Value> {
        // unlike the other draws, the finalizer cannot replay RandomSubsetSet
        self.observe(EffectEvent::Observe(Observation::Nondeterministic))?;
        self.check_randomization_allowed("Randomization!RandomSubsetSet")?;
        let Value::Int(k) = k else {
            return Err(Value::module_fault(
                k,
                format!("RandomSubsetSet of {k}, which is no integer"),
            ));
        };
        if *k < 0 {
            return Err(Fault::module(format!("RandomSubsetSet of {k} subsets")));
        }
        let Value::Str(ps) = p else {
            return Err(Value::module_fault(
                p,
                format!("RandomSubsetSet probability {p} is not a string"),
            ));
        };
        let prob: f64 = ps.as_str().trim().parse().map_err(|_| {
            Fault::module(format!(
                "RandomSubsetSet probability \"{}\" is not a number",
                ps.as_str()
            ))
        })?;
        if !(0.0..=1.0).contains(&prob) {
            return Err(Fault::module(format!(
                "RandomSubsetSet probability {prob} is outside [0, 1]"
            )));
        }
        self.random_domain(s)?;
        let budget = self.budget();
        let xs = s.members(budget)?;
        if xs.len() < 63 && (*k as u128) > (1u128 << xs.len()) {
            return Err(Fault::module(format!(
                "RandomSubsetSet of {k} picks from SUBSET {s}"
            )));
        }
        let mut out = Vec::with_capacity((*k as usize).min(1024));
        for _ in 0..*k {
            budget.tick()?;
            let mut sub = Vec::new();
            for x in xs.iter() {
                if self.draw_f64() < prob {
                    sub.push(x.clone());
                }
            }
            budget.push(&mut out, Value::set(sub, budget, false)?)?;
        }
        Value::set(out, budget, false)
    }
}

#[derive(Clone, Copy)]
enum Sample {
    Rank(u128),
    Draw,
}

impl Sample {
    /// Split off successive digits for a factor. A function uses the same radix
    /// for every key, so determine it only once, before walking the domain.
    fn parts(&mut self, set: &Value, what: &str, budget: Budget<'_>) -> R<impl FnMut() -> Self> {
        let mut digits = match self {
            Self::Draw => None,
            Self::Rank(rank) => {
                let LazyCard::Exact(size) = lazy_card(set, budget)? else {
                    return Err(Fault::eval(format!(
                        "RandomSubset: {what} cardinality unavailable"
                    )));
                };
                Some((rank, size))
            }
        };
        Ok(move || match digits {
            None => Self::Draw,
            Some((ref mut rank, size)) => {
                let digit = **rank % size;
                **rank /= size;
                Self::Rank(digit)
            }
        })
    }
}

/// Unknown requests enumeration. Huge still permits drawing without listing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LazyCard {
    Exact(u128),
    Huge,
    Unknown,
}

fn lazy_card(s: &Value, budget: Budget<'_>) -> R<LazyCard> {
    use LazyCard::{Exact, Huge, Unknown};
    fn product<'a>(sets: impl Iterator<Item = &'a Value>, budget: Budget<'_>) -> R<LazyCard> {
        let mut size = Exact(1);
        for set in sets {
            budget.tick()?;
            size = match (size, lazy_card(set, budget)?) {
                (_, Exact(0)) => return Ok(Exact(0)),
                (Unknown, _) | (_, Unknown) => Unknown,
                (Huge, _) | (_, Huge) => Huge,
                (Exact(a), Exact(b)) => a.checked_mul(b).map_or(Huge, Exact),
            };
        }
        Ok(size)
    }

    let lazy = match s {
        Value::Set(xs) => return Ok(Exact(xs.len() as u128)),
        Value::Lazy(l) => &**l,
        _ => return Ok(Unknown),
    };
    Ok(match lazy {
        Lazy::Interval(lo, hi) if hi < lo => Exact(0),
        Lazy::Interval(lo, hi) => Exact(u128::from(hi.abs_diff(*lo)) + 1),
        Lazy::Product(sets) => return product(sets.iter(), budget),
        Lazy::RecSet(fields) => return product(fields.iter().map(|(_, set)| set), budget),
        Lazy::FunSet(dom, range) => {
            // Evaluate the range first. The empty domain always has one function.
            match (lazy_card(range, budget)?, lazy_card(dom, budget)?) {
                (_, Exact(0)) => Exact(1),
                (Exact(0), Unknown)
                    if matches!(dom, Value::Lazy(d) if matches!(
                        **d, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) | Lazy::Subset(_)
                    )) =>
                {
                    Exact(0)
                }
                (Unknown, _) | (_, Unknown) => Unknown,
                (r @ Exact(0 | 1), _) => r,
                (Huge, _) | (_, Huge) => Huge,
                (Exact(r), Exact(d)) => u32::try_from(d)
                    .ok()
                    .and_then(|exp| r.checked_pow(exp))
                    .map_or(Huge, Exact),
            }
        }
        Lazy::Subset(inner) => match lazy_card(inner, budget)? {
            Unknown => Unknown,
            Exact(n) if n < 128 => Exact(1u128 << n),
            Exact(_) | Huge => Huge,
        },
        _ => Unknown,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    use crate::value::LazySet;
    use LazyCard::{Exact, Huge, Unknown};

    fn lazy(set: Lazy) -> Value {
        Value::Lazy(LazySet::new(set))
    }

    #[test]
    fn an_empty_factor_decides_even_an_unknown_or_overflowed_product() {
        let card = |s| lazy_card(&lazy(s), Budget::TLC32_TEST).unwrap();
        let wide = lazy(Lazy::Interval(i64::MIN, i64::MAX));
        let huge = lazy(Lazy::Product(vec![wide.clone(), wide.clone()]));
        let nat = lazy(Lazy::Nat);
        let empty = Value::empty_set();
        assert_eq!(card(Lazy::Product(vec![wide])), Exact(1u128 << 64));
        assert_eq!(card(Lazy::Product(vec![huge.clone()])), Huge);
        assert_eq!(
            card(Lazy::Product(vec![huge.clone(), nat.clone()])),
            Unknown
        );
        assert_eq!(
            card(Lazy::Product(vec![huge, nat.clone(), empty.clone()])),
            Exact(0)
        );
        assert_eq!(card(Lazy::FunSet(empty.clone(), nat.clone())), Exact(1));
        assert_eq!(card(Lazy::FunSet(nat, empty)), Exact(0));
        assert_eq!(
            card(Lazy::Subset(lazy(Lazy::Interval(1, 127)))),
            Exact(1u128 << 127)
        );
        assert_eq!(card(Lazy::Subset(lazy(Lazy::Interval(1, 128)))), Huge);
    }

    #[test]
    fn a_rank_varies_the_first_component_fastest() {
        let budget = Budget::TLC32_TEST;
        let mut rank = Sample::Rank(17);
        let two = lazy(Lazy::Interval(1, 2));
        let three = lazy(Lazy::Interval(1, 3));
        assert!(matches!(
            rank.parts(&two, "component", budget).unwrap()(),
            Sample::Rank(1)
        ));
        let mut next = rank.parts(&three, "codomain", budget).unwrap();
        assert!(matches!(next(), Sample::Rank(2)));
        assert!(matches!(next(), Sample::Rank(2)));
        assert!(matches!(next(), Sample::Rank(0)));
    }

    #[test]
    fn sampling_and_enumeration_use_opposite_product_orders() {
        use crate::load::{LoadMode, Options, load};
        use crate::value::{Items, member};

        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Bfs,
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let budget = m.budget();
        let two = lazy(Lazy::Interval(1, 2));
        let product = lazy(Lazy::Product(vec![two.clone(), lazy(Lazy::Interval(4, 6))]));
        let pair = |y| Value::tuple(Items::small(vec![Value::Int(2), Value::Int(y)]));
        assert_eq!(
            m.sample(&product, Sample::Rank(3), budget).unwrap(),
            pair(5)
        );
        let all = crate::eval::Members::of(&product, budget).unwrap();
        assert_eq!(all.get(3, budget).unwrap(), pair(4));

        // A function with 128 binary entries cannot be indexed by its cardinality.
        let functions = lazy(Lazy::FunSet(lazy(Lazy::Interval(1, 128)), two));
        let sample = m
            .lazy_random_subset(2, &functions, budget)
            .unwrap()
            .unwrap();
        let drawn = sample.members(budget).unwrap();
        assert_eq!(drawn.len(), 2);
        assert!(drawn.iter().all(|f| member(f, &functions, budget).unwrap()));
    }
}
