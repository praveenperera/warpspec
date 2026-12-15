//! The standard modules' operators, evaluated natively as TLC's Java does

use warpspec_abi::effect_gate::EffectEvent;
use warpspec_value::LazySet;
use warpspec_value::draw::DrawCall;
use warpspec_value::integer::{Division, power};
use warpspec_value::stdlib::ModelUpdate;

use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Effects, Env, Machine, Members, Register, lookup};
use crate::ir::{Bi, Expr};
use crate::value::{
    self, Dom, Items, Lazy, Origin, Value, is_empty_reducible, is_reducible, is_unlisted,
};

/// TLC's integers are 32-bit, and leaving that range raises TLC's module `EvalException`,
/// whose text names the operation as `Integers.java` writes it (`2147483647+1`), which
/// `TLCExt!AssertError` compares
fn int(n: i64, op: impl FnOnce() -> String) -> R<Value> {
    if n < i64::from(i32::MIN) || n > i64::from(i32::MAX) {
        return Err(overflow(op()));
    }
    Ok(Value::Int(n))
}

/// TLC's overflow error for the operation written `op`
fn overflow(op: String) -> Fault {
    Fault::integer_overflow(&op)
}

/// The integer value of `v` for a standard-module operator, raising TLC's module `EvalException`
pub(crate) fn mod_int(v: &Value) -> R<i64> {
    v.as_int().map_err(|f| match f {
        Fault::Eval(m) => Fault::Module(m),
        other => other,
    })
}

/// The integer value of `v` as an argument of the TLC override `method` of `Integers`, whose
/// Java parameters are `IntValue`s: any other value fails the cast as TLC calls the method,
/// a runtime exception (exit 75 computing a successor) rather than a module `EvalException`
fn cast_int(v: &Value, method: impl FnOnce() -> String) -> R<i32> {
    match v {
        Value::Int(i) => i32::try_from(*i)
            .map_err(|_| Fault::unsupported(format!("integer operand {i} outside TLC's range"))),
        // the signature is spelled out only on the error path, as every arithmetic step
        // passes through here
        v => Err(Fault::eval(format!(
            "Attempted to apply the operator overridden by the Java method\n{},\nbut it produced the following error:\nCannot cast the {} {v} to an integer",
            method(),
            v.describe()
        ))),
    }
}

/// The Java signature of the `Integers` override `name` taking `arity` integers to `ret`
fn int_method(ret: &str, name: &str, arity: usize) -> String {
    let params = vec!["tlc2.value.impl.IntValue"; arity].join(",");
    format!("public static tlc2.value.impl.{ret} tlc2.module.Integers.{name}({params})")
}

/// The size `n` of a set as TLC's 32-bit integer, which TLC fails to compute past `i32::MAX`
/// however large `n` is, `u64::MAX` too
fn count(n: u64, what: &str) -> R<Value> {
    i32::try_from(n).map(|n| Value::Int(n.into())).map_err(|_| {
        Fault::eval(format!(
            "Overflow when computing the value of {what}: TLC's integers are 32-bit"
        ))
    })
}

/// `r`, a step of listing `what`, an intersection or difference: TLC lists one with a
/// `Reducible` operand as it builds it, raising its errors, and keeps any other lazy, listing
/// it only where it must, so an error the interpreter meets listing that one may be one TLC
/// never raises
fn listing<T>(r: R<T>, reducible: bool, what: &str) -> R<T> {
    if reducible {
        return r;
    }
    r.map_err(|f| match f {
        Fault::Eval(why)
        | Fault::Sourced(why)
        | Fault::Undefined(why)
        | Fault::Module(why)
        | Fault::Arithmetic(_, why)
        | Fault::Overflow(why)
        | Fault::Assert(why) => Fault::maybe_eval(format!(
            "listing {what}, which TLC lists only when it must: {why}"
        )),
        u => u,
    })
}

use warpspec_value::tlc_enumerable;

/// SubSeq's first argument: a string's UTF-16 units, or a sequence's members
enum Chars {
    Str(Vec<u16>),
    Seq(Items<Value>),
}

impl Machine<'_> {
    /// Field `name` of `TLCGet("config")`, the settings of TLC's breadth-first run: its
    /// mode, deadlock check and workers, and its seed and fingerprint polynomial where the
    /// command line gives them, as TLC picks them at random otherwise. TLC's installation
    /// directory, any other field and the record as a whole are refused, as tier 0 does not
    /// know every field's value
    pub(crate) fn config_field(&self, name: &str) -> R<Value> {
        if self.splitting_actions.get() {
            return Err(Fault::eval("TLCGet(config) was undefined."));
        }
        match self.effects.get() {
            Effects::Run => {}
            Effects::Deferred(at) => {
                return Err(Fault::unsupported(format!(
                    "TLCGet(\"config\") in {}",
                    at.site()
                )));
            }
        }
        let i = &self.prog.interner;
        // TLC reports its seed and polynomial as the Java longs they are
        let long = |v: i64| Value::Str(i.atom(&v.to_string()));
        let unknown = |what: &str, option: &str| {
            Fault::unsupported(format!(
                "TLCGet(\"config\").{name}: TLC picks its {what} at random unless the command line gives one, so the value it reports is not known; give warpspec tlc {option}"
            ))
        };
        if self.prog.simulate_mode {
            match name {
                "mode" => Ok(Value::Str(i.atom("simulate"))),
                "deadlock" => Ok(Value::Bool(self.prog.check_deadlock)),
                "worker" => Ok(Value::Int(self.prog.workers.into())),
                "seed" => self
                    .prog
                    .simulation_seed
                    .map(|s| long(s as i64))
                    .ok_or_else(|| unknown("seed", "-seed N")),
                "sched" => Ok(Value::Str(i.atom("random"))),
                // Simulator.<init> initializes aril = 0L before createConfig(), formatted as a
                // StringValue
                "aril" => Ok(long(0)),
                "depth" | "traces" | "install" => Err(Fault::unsupported(format!(
                    "TLCGet(\"config\").{name}, a field of the run's settings the interpreter does not report"
                ))),
                _ => Err(Fault::eval(format!(
                    "Attempted to select nonexistent field \"{name}\" from TLCGet(\"config\")"
                ))),
            }
        } else {
            // TLC's AbstractChecker.createConfig() builds a 6-field record: mode, deadlock,
            // worker, seed, fingerprint, install. Any other field (such as "sched") is absent
            // in BFS mode and raises a nonexistent-field evaluation error.
            match name {
                "mode" => Ok(Value::Str(i.atom("bfs"))),
                "deadlock" => Ok(Value::Bool(self.prog.check_deadlock)),
                "worker" => Ok(Value::Int(self.prog.workers.into())),
                "seed" => self
                    .prog
                    .seed
                    .map(|s| long(s as i64))
                    .ok_or_else(|| unknown("seed", "-seed N")),
                "fingerprint" => self
                    .prog
                    .fp
                    .and_then(|f| warpspec_modules::fp64::POLYS.get(usize::from(f)))
                    .map(|&p| long(p))
                    .ok_or_else(|| unknown("fingerprint polynomial", "-fp N")),
                "install" => Err(Fault::unsupported(
                    "TLCGet(\"config\").install, a field of the run's settings the interpreter does not report",
                )),
                _ => Err(Fault::eval(format!(
                    "Attempted to select nonexistent field \"{name}\" from TLCGet(\"config\")"
                ))),
            }
        }
    }

    /// Converts a list of [`crate::load::SpecEntry`] items into TLC's set of records
    /// `{[name |-> ..., location |-> [beginLine |-> ..., beginColumn |-> ..., endLine |-> ...,
    /// endColumn |-> ..., module |-> ...]], ...}` as returned by `TLCGet("spec")`.
    fn spec_entries_value(&self, entries: &[crate::load::SpecEntry]) -> R<Value> {
        let i = &self.prog.interner;
        let budget = self.budget();
        let mut set = Vec::with_capacity(entries.len());
        for e in entries {
            let loc = Value::rec(
                vec![
                    (i.atom("beginLine"), Value::Int(i64::from(e.loc.begin_line))),
                    (
                        i.atom("beginColumn"),
                        Value::Int(i64::from(e.loc.begin_col)),
                    ),
                    (i.atom("endLine"), Value::Int(i64::from(e.loc.end_line))),
                    (i.atom("endColumn"), Value::Int(i64::from(e.loc.end_col))),
                    (i.atom("module"), Value::Str(i.atom(&e.loc.module))),
                ],
                budget,
            )?;
            let rec = Value::rec(
                vec![
                    (i.atom("name"), Value::Str(i.atom(&e.name))),
                    (i.atom("location"), loc),
                ],
                budget,
            )?;
            budget.push(&mut set, rec)?;
        }
        Value::set(set, budget, false)
    }

    /// Field `name` of `TLCGet("spec")`, matching `TLCGetSet.TLCGetStringValue` (`SPEC`).
    /// Without `--coverage`, each entry carries `[name, location]` (no `coverage` field).
    pub(crate) fn spec_field(&self, name: &str) -> R<Value> {
        if self.splitting_actions.get() {
            return Err(Fault::eval("TLCGet(spec) was undefined."));
        }
        match self.effects.get() {
            Effects::Run => {}
            Effects::Deferred(at) => {
                return Err(Fault::unsupported(format!(
                    "TLCGet(\"spec\") in {}",
                    at.site()
                )));
            }
        }
        if self.prog.coverage {
            return Err(Fault::unsupported(format!(
                "TLCGet(\"spec\").{name} with --coverage"
            )));
        }
        let info = &self.prog.spec_info;
        let entries = match name {
            "inits" => &info.inits,
            "actions" => &info.actions,
            "temporals" => &info.temporals,
            "invariants" => &info.invariants,
            "impliedinits" => &info.impliedinits,
            "impliedactions" => &info.impliedactions,
            "impliedtemporals" => &info.impliedtemporals,
            "variables" => &info.variables,
            "actionconstraints" => &info.actionconstraints,
            "constraints" => &info.constraints,
            _ => {
                return Err(Fault::eval(format!(
                    "Attempted to select nonexistent field \"{name}\" from TLCGet(\"spec\")"
                )));
            }
        };
        let Some(entries) = entries else {
            return Err(Fault::unsupported(format!(
                "TLCGet(\"spec\").{name}, whose exact TLC action records the interpreter does not construct"
            )));
        };
        self.spec_entries_value(entries)
    }

    /// Whole `TLCGet("spec")` record when all 10 fields are known without `--coverage`.
    pub(crate) fn spec_record(&self) -> R<Value> {
        const FIELDS: &[&str] = &[
            "inits",
            "actions",
            "temporals",
            "invariants",
            "impliedinits",
            "impliedactions",
            "impliedtemporals",
            "variables",
            "actionconstraints",
            "constraints",
        ];
        let i = &self.prog.interner;
        let mut pairs = Vec::with_capacity(FIELDS.len());
        for &name in FIELDS {
            pairs.push((i.atom(name), self.spec_field(name)?));
        }
        Value::rec(pairs, self.budget())
    }

    /// The string of the UTF-16 units `units`, interned when first built, as TLC interns
    /// the strings its operators build, which orders them. TLC keeps a lone surrogate, as
    /// `Tail` or `SubSeq` leave of a character outside the BMP, which no Rust string holds,
    /// so such a string is refused rather than replaced by U+FFFD, which would compare equal
    /// to other such strings and unequal to what TLC compares it with
    fn string(&self, units: &[u16]) -> R<Value> {
        // the string, and the interner's copy of it, take up to three bytes a unit
        self.budget()
            .admit((units.len() as u64).saturating_mul(6))?;
        let s = String::from_utf16(units).map_err(|_| {
            Fault::unsupported(
                "a string Tail or SubSeq cuts inside a character outside the BMP, which TLC keeps as a lone UTF-16 surrogate",
            )
        })?;
        Ok(Value::Str(self.prog.interner.atom(&s)))
    }
}

impl<'p> Machine<'p> {
    /// The operator an argument expression passes
    pub(crate) fn closure_of(&self, a: &'p Expr, env: &Env<'p>) -> R<Closure<'p>> {
        match a {
            Expr::Lambda(l) => Ok(Closure::Lambda(l, env.clone())),
            Expr::OpRef(id) => Ok(Closure::Global(*id)),
            Expr::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => Ok(c.clone()),
                    Binding::Let(d, ..) => Ok(Closure::Let(d, frame.clone())),
                    _ => Err(Fault::unsupported("a value passed for an operator")),
                }
            }
            // an operator argument the compiler refused, with its reason
            Expr::Unsupported(why) => Err(Fault::unsupported(why.to_string())),
            _ => Err(Fault::unsupported("an expression passed for an operator")),
        }
    }

    /// Bags.SqSubseteq stops on the first positive difference. BagDiff keeps
    /// all such entries. Both subtract as Java ints and cast only visited counts
    fn bag_difference(&self, left: &Value, right: &Value, subset: bool) -> R<Value> {
        let budget = self.budget();
        let graph = |v: &Value| {
            v.graph(budget)?.ok_or_else(|| {
                Fault::module_argument(v, "Expected a function with a finite domain")
            })
        };
        let a = graph(left)?;
        let b = graph(right)?;
        let unordered_left = subset && a.len() > 1 && !ordered_domain(left);
        if unordered_left && a.iter().chain(&b).any(|(_, v)| !matches!(v, Value::Int(_))) {
            return Err(Fault::unsupported(
                "subbag comparison with unknown count cast order",
            ));
        }
        if unordered_left || (b.len() > 1 && !ordered_domain(right)) {
            // an earlier match or positive difference can skip a later key clash
            for (key, _) in &a {
                for (other, _) in &b {
                    budget.tick()?;
                    if let Err(e) = value::eq(key, other, budget) {
                        return Err(if e.is_tlc_error() {
                            Fault::unsupported("bag comparison with unknown key comparison order")
                        } else {
                            e
                        });
                    }
                }
            }
        }
        let mut result = Vec::new();
        for (key, count) in a {
            let mut n = count.as_int()? as i32;
            for (other, value) in &b {
                budget.tick()?;
                if value::eq(&key, other, budget)? {
                    n = n.wrapping_sub(value.as_int()? as i32);
                    break;
                }
            }
            if n > 0 {
                if subset {
                    return Ok(Value::FALSE);
                }
                budget.push(&mut result, (key, Value::Int(i64::from(n))))?;
            }
        }
        if subset {
            Ok(Value::TRUE)
        } else {
            Value::fun(result, Dom::Listed, budget)
        }
    }

    /// BagUnion and BagOfAll copy the first count at each key without casting it
    fn combine_bags(&self, bags: &[Value], image: Option<&Closure<'p>>, cx: &Ctx) -> R<Value> {
        let budget = self.budget();
        let mut entries: Vec<(Value, Value)> = Vec::new();
        for bag in bags {
            let graph = bag.graph(budget)?.ok_or_else(|| {
                Fault::module_argument(bag, "Expected a function with a finite domain")
            })?;
            if image.is_some() && graph.len() > 1 && !ordered_domain(bag) {
                return Err(Fault::unsupported(
                    "BagOfAll with unknown domain insertion order",
                ));
            }
            if image.is_none()
                && graph.len() > 1
                && !entries.is_empty()
                && !ordered_domain(bag)
                && graph
                    .iter()
                    .chain(&entries)
                    .any(|(_, v)| !matches!(v, Value::Int(_)))
            {
                return Err(Fault::unsupported(
                    "BagUnion with unknown order of count casts and additions",
                ));
            }
            'entry: for (key, count) in graph {
                let key = match image {
                    Some(op) => self.apply_closure(op, vec![key], cx)?,
                    None => key,
                };
                for (old, total) in &mut entries {
                    budget.tick()?;
                    if value::eq(&key, old, budget)? {
                        let (a, b) = (total.as_int()?, count.as_int()?);
                        *total = int(a + b, || format!("{a}+{b}"))?;
                        continue 'entry;
                    }
                }
                budget.push(&mut entries, (key, count))?;
            }
        }
        // forcing the count here would report a fingerprint error before
        // TLC has counted the successor
        if entries
            .iter()
            .any(|(_, count)| value::check_diagnostic(count).is_err())
        {
            return Err(Fault::unsupported(
                "copying a bag count that fails during fingerprinting",
            ));
        }
        Value::fun(entries, Dom::Listed, budget)
    }

    pub(crate) fn builtin(&self, bi: Bi, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if let Bi::Java(op) = bi {
            return self.java_gated(op, args, env, cx, crate::java::Taken::Whole);
        }
        if matches!(
            bi,
            Bi::TlcGet | Bi::TlcSet | Bi::RandomElement | Bi::Print | Bi::PrintT | Bi::JavaTime
        ) {
            match self.effects.get() {
                Effects::Run => {}
                Effects::Deferred(at) => {
                    return Err(Fault::unsupported(format!("{bi:?} in {}", at.site())));
                }
            }
        }
        let ev = |i: usize| self.eval(&args[i], env, cx);
        let seq_of = |v: &Value, op: &str| {
            self.to_tuple(v)?.ok_or_else(|| {
                Fault::module_argument(v, format!(
                    "Attempted to apply {op} to {} {v}, which is not a sequence",
                    v.describe()
                ))
            })
        };
        // TLC evaluates every argument of an operator its Java overrides, left to right, before
        // the method checks any: a later argument's error comes before an earlier one's type
        let both = || -> R<(Value, Value)> { Ok((ev(0)?, ev(1)?)) };
        // `<` and its kin take any values and raise a module `EvalException` on others
        let ints = || -> R<(i64, i64)> {
            let (a, b) = both()?;
            Ok((mod_int(&a)?, mod_int(&b)?))
        };
        // the arithmetic and `..` take `IntValue`s, which Java casts
        let cast = |ret: &str, name: &str| -> R<(i64, i64)> {
            let (a, b) = both()?;
            let m = || int_method(ret, name, 2);
            Ok((i64::from(cast_int(&a, m)?), i64::from(cast_int(&b, m)?)))
        };
        match bi {
            Bi::BagMethod(check) => {
                use warpspec_sema::overrides::BagCheck;
                let (body, params) = args.split_last().expect("Bags source body");
                let values = check
                    .values(params)
                    .iter()
                    .map(|a| self.eval(a, env, cx))
                    .collect::<R<Vec<_>>>()?;
                match check {
                    BagCheck::Image => {
                        let op = self.closure_of(&params[0], env)?;
                        let literal = match &op {
                            Closure::Global(id) => self.prog.ops[*id as usize].literal_body,
                            Closure::Let(d, _) => d.literal_body,
                            Closure::Lambda(l, _) => l.literal_body,
                        };
                        if literal {
                            return Err(Fault::module("BagOfAll expects an operator"));
                        }
                        return self.combine_bags(&values, Some(&op), cx);
                    }
                    BagCheck::Difference | BagCheck::Subset => {
                        return self.bag_difference(
                            &values[0],
                            &values[1],
                            check == BagCheck::Subset,
                        );
                    }
                    BagCheck::Function => {
                        if !values[0].is_fcn() {
                            return Err(Fault::module_argument(
                                &values[0],
                                "Expected a function with a finite domain",
                            ));
                        }
                    }
                    BagCheck::Set | BagCheck::Union => {
                        let set = &values[0];
                        if !tlc_enumerable(set) {
                            return Err(Fault::module_argument(
                                set,
                                "Expected a finite enumerable set",
                            ));
                        }
                        let members = set.normalized_members(self.budget())?;
                        if check == BagCheck::Union {
                            if members.len() == 1 {
                                return Ok(members[0].clone());
                            }
                            return self.combine_bags(&members, None, cx);
                        }
                    }
                }
                self.eval(body, env, cx)
            }
            Bi::Plus => {
                let (a, b) = cast("IntValue", "Plus")?;
                int(a + b, || format!("{a}+{b}"))
            }
            Bi::Minus => {
                let (a, b) = cast("IntValue", "Minus")?;
                int(a - b, || format!("{a}-{b}"))
            }
            Bi::Times => {
                let (a, b) = cast("IntValue", "Times")?;
                int(a * b, || format!("{a}*{b}"))
            }
            Bi::Div => {
                let (a, b) = cast("IntValue", "Divide")?;
                Division::Quotient.eval(a, b).map(Value::Int)
            }
            Bi::Mod => {
                let (a, b) = cast("IntValue", "Mod")?;
                Division::Modulo.eval(a, b).map(Value::Int)
            }
            Bi::Pow => {
                let (a, b) = cast("IntValue", "Expt")?;
                power(a, b).map(Value::Int)
            }
            Bi::Lt => ints().map(|(a, b)| Value::Bool(a < b)),
            Bi::Gt => ints().map(|(a, b)| Value::Bool(a > b)),
            Bi::Le => ints().map(|(a, b)| Value::Bool(a <= b)),
            Bi::Ge => ints().map(|(a, b)| Value::Bool(a >= b)),
            Bi::Range => {
                let (a, b) = cast("IntervalValue", "DotDot")?;
                Ok(Value::Lazy(LazySet::new(Lazy::Interval(a, b))))
            }
            Bi::Neg => {
                let a = i64::from(cast_int(&ev(0)?, || int_method("IntValue", "Neg", 1))?);
                int(-a, || format!("-{a}"))
            }
            Bi::Nat => Ok(Value::Lazy(LazySet::new(Lazy::Nat))),
            Bi::IntSet => Ok(Value::Lazy(LazySet::new(Lazy::Int))),
            // TLC holds Real as a placeholder, which fails as a set in its own words
            Bi::Real => Err(Fault::unsupported(
                "Real, which TLC holds as a placeholder rather than a set",
            )),
            Bi::Strings => Ok(Value::Lazy(LazySet::new(Lazy::Strings))),
            Bi::Boolean => Ok(Value::set_sorted(Items::small(vec![
                Value::FALSE,
                Value::TRUE,
            ]))),
            Bi::Union | Bi::SetMinus => {
                let a = ev(0)?;
                let b = if let Expr::SetEnum(xs) = &args[1]
                    && let [elem] = xs.as_slice()
                    && matches!(&a, Value::Set(items) if items.has_model() || items.is_empty())
                {
                    let budget = self.budget();
                    budget.tick()?;
                    let x = self.eval(elem, env, cx)?;
                    let update = if bi == Bi::Union {
                        ModelUpdate::Add
                    } else {
                        ModelUpdate::Remove
                    };
                    if let Some(result) = update.apply(&a, &x, budget)? {
                        return Ok(result);
                    }
                    Value::enumeration(vec![x], budget)?
                } else {
                    ev(1)?
                };
                if bi == Bi::SetMinus {
                    return self.builtin_set_minus_vals(a, b);
                }
                // TLC's SetEnumValue.cup lists the other side's members with elements(), which
                // sorts an unsorted enumeration and fails where its members do not compare, and
                // otherwise keeps the enumeration's members in the order written
                if value::unsorted_enum(&a).is_some() || value::unsorted_enum(&b).is_some() {
                    return warpspec_value::stdlib::cup(a, b, self.budget());
                }
                // TLC dispatches \cup on the first Reducible operand (SetEnumValue or
                // IntervalValue): an empty Reducible returns the other operand untouched; two
                // Reducibles materialize eagerly; otherwise SetCupValue puts the Reducible
                // side first so `Nat \cup {"hello"}` checks `{"hello"}` before `Nat`
                if is_empty_reducible(&a) {
                    return Ok(b);
                }
                if !is_reducible(&a) && is_empty_reducible(&b) {
                    return Ok(a);
                }
                if is_reducible(&a) && is_reducible(&b) {
                    let budget = self.budget();
                    let ma = Members::of(&a, budget)?;
                    let mb = Members::of(&b, budget)?;
                    // union's distinct count is at least max(|a|, |b|), so reject huge sides early
                    budget.check_set_size(ma.len().min(u64::MAX as u128) as u64)?;
                    budget.check_set_size(mb.len().min(u64::MAX as u128) as u64)?;
                    let mut xs = Vec::with_capacity(
                        (ma.len().saturating_add(mb.len())).min(16_384) as usize,
                    );
                    for i in 0..ma.len() {
                        budget.tick()?;
                        budget.push(&mut xs, ma.get(i, budget)?)?;
                    }
                    for i in 0..mb.len() {
                        budget.tick()?;
                        let x = mb.get(i, budget)?;
                        // TLC's Reducible.cup checks `!this.member(elem)` before adding,
                        // raising cross-kind comparison errors when both sides are nonempty
                        if !value::member(&x, &a, budget).map_err(Fault::demote_module)? {
                            budget.push(&mut xs, x)?;
                            budget.check_set_size(xs.len() as u64)?;
                        }
                    }
                    return Value::enumeration(xs, budget);
                }
                // TLC's `SetEnumValue.cup` returns `b` directly when `this` is empty, and
                // `OPCODE_cup` dispatches to `val2.cup(val1)` when only `val2` is Reducible, so
                // `{} \cup s` and `s \cup {}` preserve `s`'s object identity (and `Listed` cell)
                if !is_reducible(&a) && is_reducible(&b) {
                    if matches!(&b, Value::Set(xs) if xs.is_empty()) && a.is_set() {
                        return Ok(a);
                    }
                    return Ok(Value::Lazy(LazySet::new(Lazy::cup(b, a))));
                }
                if matches!(&a, Value::Set(xs) if xs.is_empty()) && b.is_set() {
                    return Ok(b);
                }
                Ok(Value::Lazy(LazySet::new(Lazy::cup(a, b))))
            }
            Bi::Intersect => {
                let (a, b) = (ev(0)?, ev(1)?);
                self.builtin_intersect_vals(a, b)
            }
            Bi::Subseteq => {
                let (a, b) = (ev(0)?, ev(1)?);
                Ok(Value::Bool(value::subseteq(&a, &b, self.budget())?))
            }
            Bi::Subset => subset_of(ev(0)?),
            Bi::BigUnion => {
                let s = ev(0)?;
                self.builtin_big_union_val(s)
            }
            Bi::Domain => self.eval_domain(&args[0], env, cx),
            Bi::Seq => {
                // TLC checks that the base is a set only when an operation inspects it
                Ok(Value::Lazy(LazySet::new(Lazy::Seq(ev(0)?))))
            }
            // TLC's Len, Tail and SubSeq take a string as the sequence of its characters, in
            // Java's UTF-16 units, and the others refuse one
            Bi::Len => match ev(0)? {
                Value::Str(a) => Ok(Value::Int(a.as_str().encode_utf16().count() as i64)),
                v => Ok(Value::Int(seq_of(&v, "Len")?.len() as i64)),
            },
            Bi::Concat => match (ev(0)?, ev(1)?) {
                (Value::Str(a), Value::Str(b)) => {
                    let budget = self.budget();
                    let (a, b) = (a.as_str(), b.as_str());
                    let mut s = String::new();
                    budget.reserve_str(&mut s, a.len().saturating_add(b.len()))?;
                    s.push_str(a);
                    s.push_str(b);
                    // interning keeps a copy of its own
                    budget.admit(s.len() as u64)?;
                    Ok(Value::Str(self.prog.interner.atom(&s)))
                }
                (Value::Str(_), b) => Err(arg_error("second", "\\o", "a string", &b)),
                (a, b) => {
                    let (xs, ys) = (seq_of(&a, "\\o")?, seq_of(&b, "\\o")?);
                    let n = xs.len().saturating_add(ys.len());
                    let joined = xs.iter().chain(ys.iter()).cloned();
                    Ok(Value::tuple(self.budget().items_from(n, joined)?))
                }
            },
            Bi::Append => {
                let (s, x) = both()?;
                let xs = seq_of(&s, "Append")?;
                let x = x.normalized(self.budget())?;
                let n = xs.len().saturating_add(1);
                let appended = xs.iter().cloned().chain(std::iter::once(x));
                Ok(Value::tuple(self.budget().items_from(n, appended)?))
            }
            Bi::Head => {
                let xs = seq_of(&ev(0)?, "Head")?;
                xs.first()
                    .cloned()
                    .ok_or_else(|| Fault::module("Attempted to apply Head to the empty sequence."))
            }
            Bi::Tail => {
                let v = ev(0)?;
                if let Value::Str(a) = &v {
                    let units = self.budget().collect(a.as_str().encode_utf16())?;
                    if units.is_empty() {
                        return Err(Fault::module(
                            "Attempted to apply Tail to the empty sequence.",
                        ));
                    }
                    return self.string(&units[1..]);
                }
                let xs = seq_of(&v, "Tail")?;
                if xs.is_empty() {
                    return Err(Fault::module(
                        "Attempted to apply Tail to the empty sequence.",
                    ));
                }
                Ok(Value::tuple(self.budget().items_of(&xs[1..])?))
            }
            Bi::SubSeq => {
                let (v, m, n) = (ev(0)?, ev(1)?, ev(2)?);
                let whole = match &v {
                    Value::Str(a) => Chars::Str(self.budget().collect(a.as_str().encode_utf16())?),
                    v => Chars::Seq(seq_of(v, "SubSeq")?),
                };
                // Java converts the sequence before validating either bound
                let bound = |which, value: &Value| match value {
                    Value::Int(i) => Ok(*i),
                    _ => Err(arg_error(which, "SubSeq", "an integer", value)),
                };
                let (m, n) = (bound("second", &m)?, bound("third", &n)?);
                let len = match &whole {
                    Chars::Str(u) => u.len(),
                    Chars::Seq(xs) => xs.len(),
                };
                let out_of = |which: &str, k: i64| {
                    Fault::module_argument(
                        &v,
                        format!(
                            "The {which} argument of SubSeq must be in the domain of its first argument:\n{v}\n, but instead it is\n{k}"
                        ),
                    )
                };
                let range = if m > n {
                    0..0
                } else if m < 1 {
                    return Err(out_of("second", m));
                } else if n > len as i64 {
                    return Err(out_of("third", n));
                } else {
                    m as usize - 1..n as usize
                };
                match whole {
                    Chars::Str(u) => self.string(&u[range]),
                    Chars::Seq(xs) => Ok(Value::tuple(self.budget().items_of(&xs[range])?)),
                }
            }
            Bi::SelectSeq => {
                let xs = seq_of(&ev(0)?, "SelectSeq")?;
                let test = self.closure_of(&args[1], env)?;
                let budget = self.budget();
                let mut out = Vec::new();
                for x in xs.iter() {
                    if self
                        .apply_closure(&test, vec![x.clone()], cx)?
                        .as_bool()
                        .map_err(|f| match f {
                            Fault::Eval(m) => Fault::Module(m),
                            other => other,
                        })?
                    {
                        budget.push(&mut out, x.clone())?;
                    }
                }
                Ok(Value::tuple(budget.items(out)?))
            }
            Bi::IsFiniteSet => match ev(0)? {
                Value::Lazy(l) => Ok(Value::Bool(value::finite(&l, self.budget())?)),
                Value::Set(_) => Ok(Value::TRUE),
                v => Err(Fault::eval(format!(
                    "Attempted to apply IsFiniteSet to {} {v}, which is not a set",
                    v.describe()
                ))),
            },
            // FiniteSets checks only the outer Enumerable interface. A failure inside
            // size(), such as counting SUBSET Nat, keeps its own class
            Bi::Cardinality => match ev(0)? {
                v if tlc_enumerable(&v) => {
                    // MethodValue.eval rethrows EvalException but turns a FingerprintException
                    // from size() into a core error. Evaluating the argument is outside that call
                    let size = value::tlc_size(&v, self.budget()).map_err(|f| match f {
                        Fault::Sourced(m) => Fault::eval(m),
                        other => other,
                    })?;
                    count(size, "Cardinality")
                }
                v => Err(Fault::module_argument(
                    &v,
                    format!("Attempted to compute the cardinality of the value {v}"),
                )),
            },
            Bi::Print => {
                let (out, v) = (ev(0)?, ev(1)?);
                if out.has_opaque_lazy() || v.has_opaque_lazy() {
                    return Err(Fault::unsupported(
                        "Print of a lazy function or filter whose TLA+ text is not preserved",
                    ));
                }
                let fmt_val = |x: &Value| -> R<String> {
                    match x.to_tla_string(self.budget()) {
                        Ok(s) => Ok(s),
                        Err(Fault::Unsupported(_)) => Ok(x.to_string()),
                        // MethodValue.apply wraps Print's RuntimeException in EvalException(2154),
                        // which TLC exits 75 for (matching Fault::Eval)
                        Err(
                            Fault::Eval(m)
                            | Fault::Sourced(m)
                            | Fault::Module(m)
                            | Fault::Arithmetic(_, m)
                            | Fault::Overflow(m)
                            | Fault::Assert(m),
                        ) => Err(Fault::eval(m)),
                        Err(f) => Err(f),
                    }
                };
                self.print_line(vec![fmt_val(&out)?, fmt_val(&v)?])?;
                Ok(v)
            }
            Bi::PrintT => {
                let out = ev(0)?;
                if out.has_opaque_lazy() {
                    return Err(Fault::unsupported(
                        "PrintT of a lazy function or filter whose TLA+ text is not preserved",
                    ));
                }
                let rendered = match out.to_tla_string(self.budget()) {
                    Ok(s) => s,
                    Err(Fault::Unsupported(_)) => out.to_string(),
                    Err(
                        Fault::Eval(m)
                        | Fault::Sourced(m)
                        | Fault::Module(m)
                        | Fault::Arithmetic(_, m)
                        | Fault::Overflow(m)
                        | Fault::Assert(m),
                    ) => return Err(Fault::eval(m)),
                    Err(f) => return Err(f),
                };
                self.print_line(vec![rendered])?;
                Ok(Value::TRUE)
            }
            Bi::Assert => {
                // TLC's Assert is Java's, which gets both arguments evaluated, in order, and
                // holds only on TRUE: any other value, a non-Boolean one included, fails it
                let (holds, msg) = (ev(0)?, ev(1)?);
                if matches!(holds, Value::Bool(true)) {
                    return Ok(Value::TRUE);
                }
                Err(Fault::Assert(format!(
                    "The first argument of Assert evaluated to FALSE; the second argument was:\n{msg}"
                )))
            }
            // TLC raises both errors from its TLCGetEval override, which reach it as a runtime
            // exception (exit 75 in Next) rather than a module EvalException: an argument that
            // is no string or nonnegative integer, and a register never set
            Bi::TlcGet => match ev(0)? {
                Value::Str(s) if self.splitting_actions.get() && s.as_str() == "duration" => {
                    Ok(Value::Int(0))
                }
                Value::Str(s)
                    if self.splitting_actions.get()
                        && !matches!(s.as_str(), "level" | "action" | "revision")
                        && !s.as_str().starts_with("-D") =>
                {
                    Err(Fault::eval(format!(
                        "TLCGet({}) was undefined.",
                        s.as_str()
                    )))
                }
                v @ Value::Int(i) if i < 0 => Err(invalid_get_key(&v)),
                // TLC names a register by the string itself, without quotes, when it is unset
                k @ (Value::Int(_) | Value::Str(_)) if let Some(r) = Register::of(&k) => {
                    self.regs.borrow().get(&r).cloned().ok_or_else(|| {
                        let name = match &k {
                            Value::Str(s) => s.as_str().to_string(),
                            k => k.to_string(),
                        };
                        Fault::eval(format!("TLCGet({name}) was undefined."))
                    })
                }
                // primed, it is the level of the next state (`s1`), which defaults to `level + 1`
                // and is overridden inside ENABLED (1) and action composition (`\cdot`)
                Value::Str(s) if s.as_str() == "level" => int(
                    (if cx.primed {
                        self.next_state_level()
                    } else {
                        self.level.get()
                    }) as i64,
                    || "the value of TLCGet(\"level\")".to_string(),
                ),
                Value::Str(s) if s.as_str() == "spec" => self.spec_record(),
                Value::Str(s) if s.as_str().starts_with("-D") => {
                    match self.prog.jvm.get_tlc(s.as_str()) {
                        Ok(v) => Ok(Value::Str(self.prog.interner.atom(&v))),
                        Err(warpspec_sema::JvmPropertyError::EmptyKey) => {
                            Err(Fault::eval("key can't be empty"))
                        }
                        Err(warpspec_sema::JvmPropertyError::Unsupported(why)) => {
                            Err(Fault::unsupported(why))
                        }
                    }
                }
                // Under --simulate, TLCGlobals.mainChecker is null so TLCGetStringValue catches
                // NPE and throws EvalException(2145) ("TLCGet(k) was undefined.") for distinct,
                // generated, and queue
                Value::Str(s)
                    if self.prog.simulate_mode
                        && matches!(s.as_str(), "distinct" | "generated" | "queue") =>
                {
                    Err(Fault::eval(format!(
                        "TLCGet({}) was undefined.",
                        s.as_str()
                    )))
                }
                // TLC's `TLCGet("distinct")` reads `TLCGlobals.mainChecker.getDistinctStatesGenerated()`
                // (`theFPSet.size()`), which is only available during a BFS model check
                Value::Str(s) if s.as_str() == "distinct" => match self.distinct.get() {
                    Some(n) => int(i64::try_from(n).unwrap_or(i64::MAX), || {
                        "the value of TLCGet(\"distinct\")".to_string()
                    }),
                    None => Err(Fault::unsupported("TLCGet(\"distinct\")")),
                },
                // TLC's ConcurrentTLCTrace.getLevelForReporting: 1 once the model checker exists,
                // then max(1, max kept state level)
                Value::Str(s) if s.as_str() == "diameter" => match self.diameter.get() {
                    Some(d) => int(d as i64, || "the value of TLCGet(\"diameter\")".to_string()),
                    None => Err(Fault::unsupported(
                        "TLCGet(\"diameter\") outside a breadth-first search",
                    )),
                },
                v @ Value::Str(_) => Err(Fault::unsupported(format!("TLCGet({v})"))),
                v => Err(invalid_get_key(&v)),
            },
            Bi::TlcSet => {
                // TLC evaluates both arguments left-to-right before validating the register key
                let k = ev(0)?;
                let v = ev(1)?;
                match k {
                    Value::Str(ref name) if name.as_str() == "exit" => {
                        if matches!(v, Value::Bool(true))
                            && self.startup_at.get().is_none()
                            && !self.splitting_actions.get()
                        {
                            use crate::eval::Queue;
                            if self.queue.get() == Queue::Absent {
                                return Err(Fault::unsupported(
                                    "TLCSet(\"exit\", TRUE) outside breadth-first search",
                                ));
                            }
                            self.queue.set(Queue::Finished);
                        }
                        Ok(Value::TRUE)
                    }
                    Value::Int(i) if i < 0 => Err(Fault::module(format!(
                        "The first argument of TLCSet should be a nonnegative integer, but instead it is {i}"
                    ))),
                    // in Init, TLC's main thread sets every worker's register; here one search
                    // stands for them all, as one worker that took every step
                    k if let Some(r) = Register::of(&k) => {
                        // SpecProcessor computes definitions before a checker or simulator
                        // exists. TLCSet skips a named write then, but a numeric write needs
                        // the missing simulator and leaves the definition to run at each use
                        if self.startup_at.get().is_some() || self.splitting_actions.get() {
                            return match r {
                                Register::Named(_) => Ok(Value::TRUE),
                                Register::Index(_) => Err(Fault::eval(
                                    "TLCSet of a numeric register before the checker starts",
                                )),
                            };
                        }
                        let v = v.normalized(self.budget())?;
                        self.observe(EffectEvent::RegisterWrite)?;
                        self.regs.borrow_mut().insert(r, v);
                        self.reg_writes.set(self.reg_writes.get().wrapping_add(1));
                        Ok(Value::TRUE)
                    }
                    v => Err(arg_error(
                        "first",
                        "TLCSet",
                        "nonnegative integer or string",
                        &v,
                    )),
                }
            }
            // TLC builds `:>` and `@@` on their keys listed, whatever the operands were built on
            Bi::ColonGt => {
                let (k, v) = (ev(0)?, ev(1)?);
                Value::fun(vec![(k, v)], Dom::Listed, self.budget())
            }
            Bi::AtAt => {
                let (f, g) = (ev(0)?, ev(1)?);
                let budget = self.budget();
                // CombineFcn converts both arguments before reporting the first bad one
                let (left, right) = (f.graph(budget)?, g.graph(budget)?);
                let mut kv = left.ok_or_else(|| arg_error("first", "@@", "function", &f))?;
                let gv = right.ok_or_else(|| arg_error("second", "@@", "function", &g))?;
                // TLC's CombineFcn asks each key of g whether it equals a key of f, in turn,
                // which compares sets as built rather than by their listings
                let n = kv.len();
                for (k, v) in gv {
                    let mut found = false;
                    for (fk, _) in &kv[..n] {
                        budget.tick()?;
                        if value::eq(&k, fk, budget)? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        budget.push(&mut kv, (k, v))?;
                    }
                }
                Value::fun(kv, Dom::Listed, budget)
            }
            Bi::Permutations => {
                let set = ev(0)?;
                if !tlc_enumerable(&set) {
                    return Err(Fault::module_argument(
                        &set,
                        "Permutations expects a finite set",
                    ));
                }
                let s = set.normalized_members(self.budget())?;
                let n = s.len();
                if n > 9 {
                    return Err(Fault::unsupported(format!(
                        "Permutations of a set of {n} members"
                    )));
                }
                // Permutations is a SetEnumValue whose first membership scans the
                // generated functions. Cardinality switches it to binary search
                Ok(Value::Lazy(Lazy::Perms(Value::Set(s)).into()))
            }
            Bi::SortSeq => {
                let xs = seq_of(&ev(0)?, "SortSeq")?;
                let lt = self.closure_of(&args[1], env)?;
                let budget = self.budget();
                let mut v = budget.vec_of(&xs)?;
                // an insertion sort: stable, and asks the order only of neighbours
                for i in 1..v.len() {
                    let mut j = i;
                    while j > 0
                        && self
                            .apply_closure(&lt, vec![v[j].clone(), v[j - 1].clone()], cx)?
                            .as_bool()
                            .map_err(|f| match f {
                                Fault::Eval(m) => Fault::Module(m),
                                other => other,
                            })?
                    {
                        v.swap(j, j - 1);
                        j -= 1;
                    }
                }
                Ok(Value::tuple(budget.items(v)?))
            }
            Bi::ToString => {
                let v = ev(0)?;
                if crate::value::holds_multi_field_record(&v) {
                    return Err(Fault::unsupported(
                        "ToString of a value holding a record of several fields, which TLC prints with its fields as built until it normalizes the record",
                    ));
                }
                Ok(Value::Str(
                    self.prog.interner.atom(&v.to_tla_string(self.budget())?),
                ))
            }
            // EvaluatingValue.eval wraps every throwable from the Java override
            Bi::TlcEval => ev(0)
                .and_then(|v| tlc_eval(v, self.budget()))
                .map_err(Fault::wrapped),
            // TLC draws anew each time it evaluates the call: once for what it computes at
            // startup, which any draw stands for as TLC seeds at random, and for each state
            // during the search, whose draws would make other states than TLC's
            Bi::RandomElement if self.stage.get() == crate::eval::Stage::Startup => {
                let s = ev(0)?;
                let mut stream = self.enumerable.get();
                let value = match &s {
                    Value::Lazy(l)
                        if let Lazy::Interval(lo, hi) = **l
                            && hi >= lo =>
                    {
                        let n =
                            i32::try_from(i128::from(hi) - i128::from(lo) + 1).map_err(|_| {
                                Fault::unsupported("RandomElement of an oversized interval")
                            })?;
                        Value::Int(lo + stream.index(n as usize) as i64)
                    }
                    Value::Set(_)
                        if self.prog.seed.is_some()
                            && !s
                                .members(self.budget())?
                                .iter()
                                .all(|x| matches!(x, Value::Int(_) | Value::Bool(_))) =>
                    {
                        return Err(Fault::unsupported(
                            "seeded RandomElement requires TLC's enumeration order",
                        ));
                    }
                    Value::Set(_) => {
                        let xs = s.members(self.budget())?;
                        if xs.is_empty() {
                            return Err(Fault::unsupported("RandomElement of the empty set"));
                        }
                        xs[stream.index(xs.len())].clone()
                    }
                    _ if self.prog.seed.is_none() && s.is_set() => {
                        let xs = s.members_for_enum(self.budget())?;
                        if xs.is_empty() {
                            return Err(Fault::unsupported("RandomElement of the empty set"));
                        }
                        xs[stream.index(xs.len())].clone()
                    }
                    _ => {
                        return Err(Fault::unsupported(format!(
                            "RandomElement of {s}, whose draw order is unknown"
                        )));
                    }
                };
                self.enumerable.set(stream);
                if self.prog.seed.is_none() {
                    self.record_choice(match self.stage.get() {
                        crate::eval::Stage::Startup => crate::eval::Draws::Startup,
                        crate::eval::Stage::Init
                        | crate::eval::Stage::Ordered
                        | crate::eval::Stage::Search => crate::eval::Draws::Other,
                    });
                }
                self.record_draw(DrawCall::RandomElement(&s), value)
            }
            Bi::JavaTime | Bi::RandomElement | Bi::Any => Err(Fault::unsupported(format!(
                "{bi:?}, which TLC computes from the clock or randomness"
            ))),
            Bi::Java(_) => unreachable!("dispatched above"),
            Bi::FoldSet
            | Bi::FoldFunction
            | Bi::FoldSeq
            | Bi::FoldFunctionOnSet
            | Bi::FoldLeft
            | Bi::FoldRight
            | Bi::FoldLeftDomain
            | Bi::FoldRightDomain
            | Bi::Quantify
            | Bi::SelectInSeq
            | Bi::SelectInSubSeq
            | Bi::SelectLastInSeq
            | Bi::SelectLastInSubSeq
            | Bi::RemoveFirstMatch
            | Bi::FoldBag => self.java_method(bi, args, env, cx),
            Bi::DotDiGraph => self.dot_di_graph(args, env, cx),
        }
    }

    /// Builds GraphViz text with `"digraph MyGraph {"`, then each node `n \in G.node` as `{fp64(n)}[label={VL(n)}];`,
    /// then each edge `<<u, v>> \in G.edge` as `{fp64(u)}->{fp64(v)}[label={EL(e)}];`, then `"}"`.
    fn dot_di_graph(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let g = self.eval(&args[0], env, cx)?;
        let vl = self.closure_of(&args[1], env)?;
        let el = self.closure_of(&args[2], env)?;
        let budget = self.budget();
        let i = &self.prog.interner;
        let graph = crate::eval::concrete_function(&g, budget)?;
        let Value::Rec(fs, _) = graph.as_ref() else {
            return Err(Fault::eval(format!(
                "DotDiGraph: first argument {g} is not a graph record"
            )));
        };
        let field = |n: &str| {
            let a = i.get(n)?;
            fs.iter().find(|(k, _)| *k == a).map(|(_, v)| v)
        };
        let (Some(nodes_val), Some(edges_val)) = (field("node"), field("edge")) else {
            return Err(Fault::eval(format!(
                "DotDiGraph: graph record {g} must have 'node' and 'edge' fields"
            )));
        };
        if self.prog.fp.is_none() {
            self.record_choice(crate::eval::Draws::Other);
        }
        let fp64 = crate::fp64::ValueFp64::new(usize::from(self.prog.fp.unwrap_or(0)));
        let nodes = nodes_val.members(budget)?;
        let edges = edges_val.members(budget)?;
        let mut out = String::from("digraph MyGraph {");
        for n in nodes.iter() {
            budget.tick()?;
            let id = fp64.fingerprint(n, budget)?;
            let label = self.apply_closure(&vl, vec![n.clone()], cx)?;
            let piece = format!("{id}[label={label}];");
            budget.reserve_str(&mut out, piece.len())?;
            out.push_str(&piece);
        }
        for e in edges.iter() {
            budget.tick()?;
            let Some(pair) = self.to_tuple(e)? else {
                return Err(Fault::eval(format!(
                    "DotDiGraph: edge {e} is not a pair <<from, to>>"
                )));
            };
            if pair.len() != 2 {
                return Err(Fault::eval(format!(
                    "DotDiGraph: edge {e} is not a pair <<from, to>>"
                )));
            }
            let u = fp64.fingerprint(&pair[0], budget)?;
            let v = fp64.fingerprint(&pair[1], budget)?;
            let label = self.apply_closure(&el, vec![e.clone()], cx)?;
            let piece = format!("{u}->{v}[label={label}];");
            budget.reserve_str(&mut out, piece.len())?;
            out.push_str(&piece);
        }
        budget.reserve_str(&mut out, 1)?;
        out.push('}');
        budget.admit(out.len() as u64)?;
        Ok(Value::Str(i.atom(&out)))
    }

    /// A CommunityModules operator TLC overrides with a Java method taking an operator: TLC
    /// evaluates each argument, left to right, then runs the method, which calls the operator
    /// on each element in its own order and stops where it stops. `MethodValue` passes an
    /// `EvalException` the method raises through, and wraps any other error, an operator's
    /// too, in its own message naming the method
    fn java_method(&self, bi: Bi, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let mut vals = Vec::with_capacity(args.len());
        let mut op = None;
        for (i, a) in args.iter().enumerate() {
            if i == java_op_slot(bi) {
                op = Some(self.closure_of(a, env)?);
            } else {
                vals.push(self.eval(a, env, cx)?);
            }
        }
        let op = op.expect("every Java override with an operator takes one");
        self.java_run(bi, &op, vals, cx).map_err(|f| match f {
            Fault::Eval(m) | Fault::Sourced(m) | Fault::Undefined(m) => Fault::eval(format!(
                "Attempted to apply the operator overridden by the Java method\n{},\nbut it produced the following error:\n{m}",
                java_signature(bi)
            )),
            other => other,
        })
    }

    /// The body of the Java method `bi`, on its operator and its other arguments' values
    fn java_run(&self, bi: Bi, op: &Closure<'p>, vals: Vec<Value>, cx: &Ctx) -> R<Value> {
        let budget = self.budget();
        let name = java_name(bi);
        let java_tuple = |v: &Value, which: &str, name: &str| {
            self.to_tuple(v)?
                .ok_or_else(|| arg_error(which, name, "sequence", v))
        };
        match (bi, vals.as_slice()) {
            (Bi::FoldSet, [base, set]) => {
                let xs = java_enumerable(set, name, budget)?;
                let mut acc = base.clone();
                for i in 0..xs.len() {
                    budget.tick()?;
                    let x = xs.get(i, budget)?;
                    acc = self.apply_closure(op, vec![x, acc], cx)?;
                }
                Ok(acc)
            }
            (Bi::FoldFunction | Bi::FoldSeq, [base, fun]) => {
                // FoldSeq's method is FoldFunction's, whose message it raises
                java_function(fun, "third", "FoldFunction")?;
                // TLC folds over the domain `getDomain` gives, normalized for a function it
                // built and the set as written for one it holds unbuilt, which the interpreter
                // does not keep
                if fun.unbuilt() {
                    return Err(Fault::unsupported(format!(
                        "{name} of a function TLC holds unbuilt, which it folds in the order of the set it was built on"
                    )));
                }
                let dom = Members::of(&fun.domain(budget)?, budget)?;
                self.fold_function(op, base.clone(), fun, &dom, cx)
            }
            (Bi::FoldFunctionOnSet, [base, fun, set]) => {
                java_function(fun, "third", name)?;
                if !set.is_set() {
                    return Err(arg_error("fourth", name, "set", set));
                }
                let xs = java_enumerable(set, name, budget)?;
                self.fold_function(op, base.clone(), fun, &xs, cx)
            }
            (Bi::FoldLeft | Bi::FoldLeftDomain, [base, seq]) => {
                let xs = java_tuple(seq, "third", name)?;
                let mut acc = base.clone();
                for (i, x) in xs.iter().enumerate() {
                    budget.tick()?;
                    let x = if bi == Bi::FoldLeft {
                        x.clone()
                    } else {
                        index(i)?
                    };
                    acc = self.apply_closure(op, vec![acc, x], cx)?;
                }
                Ok(acc)
            }
            (Bi::FoldRight | Bi::FoldRightDomain, [seq, base]) => {
                let xs = java_tuple(seq, "second", name)?;
                let mut acc = base.clone();
                for (i, x) in xs.iter().enumerate().rev() {
                    budget.tick()?;
                    let x = if bi == Bi::FoldRight {
                        x.clone()
                    } else {
                        index(i)?
                    };
                    acc = self.apply_closure(op, vec![x, acc], cx)?;
                }
                Ok(acc)
            }
            (Bi::Quantify, [set]) => {
                if !set.is_set() {
                    return Err(arg_error("first", name, "set", set));
                }
                if let Value::Lazy(l) = set
                    && is_unlisted(l)
                {
                    return Err(Fault::unsupported(format!(
                        "Quantify of the non-enumerable set {set}"
                    )));
                }
                // TLC lists the set with `toSetEnum` and walks it sorted: an interval, a set
                // enumeration and a SUBSET list into an array of their exact size, which
                // -maxSetSize does not bound, any other set into a growing `ValueVec`, which
                // it does, as `members` lists them. Walk an interval directly without allocating
                // millions of boxed Values while preserving the LIST_LIMIT guard
                if let Value::Lazy(l) = set
                    && let Lazy::Interval(lo, hi) = &**l
                {
                    let len = if *hi >= *lo {
                        (*hi as i128 - *lo as i128 + 1) as u64
                    } else {
                        0
                    };
                    if len > value::LIST_LIMIT {
                        return Err(Fault::unsupported(format!(
                            "listing a set of {len} members, more than the interpreter lists"
                        )));
                    }
                    let mut n: u64 = 0;
                    for i in *lo..=*hi {
                        budget.tick()?;
                        if self.java_test(op, Value::Int(i), name, cx)? {
                            n += 1;
                        }
                    }
                    return count(n, "Quantify");
                }
                let xs = set.members(budget)?;
                let mut n: u64 = 0;
                for x in xs.iter() {
                    budget.tick()?;
                    if self.java_test(op, x.clone(), name, cx)? {
                        n += 1;
                    }
                }
                count(n, "Quantify")
            }
            (Bi::SelectInSeq | Bi::SelectLastInSeq, [seq]) => {
                let xs = java_tuple(seq, "first", name)?;
                let mut at = budget.collect(0..xs.len())?;
                if bi == Bi::SelectLastInSeq {
                    at.reverse();
                }
                self.select_first(op, &xs, at, name, cx)
            }
            (Bi::SelectInSubSeq | Bi::SelectLastInSubSeq, [seq, from, to]) => {
                let xs = java_tuple(seq, "first", name)?;
                let Value::Int(f) = *from else {
                    return Err(arg_error("second", name, "natural", from));
                };
                let Value::Int(t) = *to else {
                    return Err(arg_error("third", name, "natural", to));
                };
                if f > t {
                    return Ok(Value::Int(0));
                }
                let len = xs.len() as i64;
                for (which, k) in [("second", f), ("third", t)] {
                    if k < 1 || k > len {
                        return Err(Fault::module_argument(
                            seq,
                            format!(
                                "The {which} argument of {name} must be in the domain of its first argument:\n{seq}\n, but instead it is\n{k}"
                            ),
                        ));
                    }
                }
                let mut at = budget.collect(f as usize - 1..t as usize)?;
                if bi == Bi::SelectLastInSubSeq {
                    at.reverse();
                }
                self.select_first(op, &xs, at, name, cx)
            }
            (Bi::FoldBag, [base, bag]) => {
                let Some(entries) = bag.graph(budget)? else {
                    return Err(arg_error("third", name, "bag", bag));
                };
                // TLC's FoldBag walks the bag's domain in construction order (e.g. `(2 :> 1) @@ (1 :> 1)`
                // visits 2 before 1), which the interpreter's sorted function form does not preserve.
                // Multi-key non-interval bags are therefore only folded when all counts are valid
                // positive integers and `op` is provably order-independent on these exact values
                // (including verifying no permutation can hit an intermediate 32-bit overflow).
                let interval_order = entries.len() <= 1
                    || matches!(
                        bag,
                        Value::Seq(_, Dom::Tuple | Dom::Interval) | Value::Fun(_, Dom::Interval)
                    );
                if !interval_order
                    && (!entries
                        .iter()
                        .all(|(_, mult)| matches!(mult, Value::Int(n) if *n > 0))
                        || !is_order_independent_fold(op, base, &entries, &self.prog.ops))
                {
                    return Err(Fault::unsupported(
                        "BagsExt!FoldBag with an order-sensitive, invalid, or overflow-prone multi-key bag, whose TLC domain construction order is not tracked",
                    ));
                }
                // Validate each key's multiplicity lazily as TLC visits it so assertions or
                // effects on earlier keys run before a later invalid multiplicity is rejected.
                let mut acc = base.clone();
                for (k, mult) in entries {
                    let Value::Int(count @ 1..) = mult else {
                        // FoldBag prints the count, then the key and count together
                        value::check_diagnostic(&mult)?;
                        return Err(Fault::module_argument(
                            &k,
                            format!(
                                "Applying {name} to the following value,\nwhich is not an element of Nat:\n{mult} (in: {k}:>{mult})"
                            ),
                        ));
                    };
                    for _ in 0..count {
                        budget.tick()?;
                        acc = self.apply_closure(op, vec![acc, k.clone()], cx)?;
                    }
                }
                Ok(acc)
            }
            (Bi::RemoveFirstMatch, [seq]) => {
                let xs = java_tuple(seq, "first", name)?;
                let mut out = budget.vec(xs.len())?;
                let mut found = false;
                for x in xs.iter() {
                    budget.tick()?;
                    if !found && self.java_test(op, x.clone(), name, cx)? {
                        found = true;
                        continue;
                    }
                    out.push(x.clone());
                }
                Ok(Value::tuple(budget.items(out)?))
            }
            _ => Err(Fault::unsupported(format!(
                "{name} applied to {} values",
                vals.len()
            ))),
        }
    }

    /// `S \cap T` on evaluated operands `a` and `b`
    pub(crate) fn builtin_intersect_vals(&self, a: Value, b: Value) -> R<Value> {
        let a_unlisted = matches!(&a, Value::Lazy(l) if is_unlisted(l));
        let b_unlisted = matches!(&b, Value::Lazy(l) if is_unlisted(l));
        let reducible = is_reducible(&a) || is_reducible(&b);
        if !reducible
            && (a_unlisted
                || b_unlisted
                || value::failed_filter_error(&a).is_some()
                || value::failed_filter_error(&b).is_some())
        {
            return Ok(Value::Lazy(LazySet::new(Lazy::Cap(a, b))));
        }
        let origin = (!reducible).then(|| Origin::Cap(a.clone(), b.clone()));
        let (small, other) = if is_reducible(&a) {
            (a, b)
        } else if is_reducible(&b) {
            (b, a)
        } else if tlc_enumerable(&a) || !tlc_enumerable(&b) {
            (a, b)
        } else {
            (b, a)
        };
        let budget = self.budget();
        let written = value::unsorted_enum(&small).cloned();
        let ms = match &written {
            Some(xs) => Members::Walk(xs.clone()),
            None if !reducible && matches!(&small, Value::Lazy(l) if is_unlisted(l)) => {
                return Err(Fault::unsupported(format!(
                    "listing S \\cap T over the non-enumerable set {small}"
                )));
            }
            None => listing(Members::of(&small, budget), reducible, "S \\cap T")?,
        };
        let mut out = Vec::new();
        for i in 0..ms.len() {
            budget.tick()?;
            let x = listing(ms.get(i, budget), reducible, "S \\cap T")?;
            let r = value::member(&x, &other, budget).map_err(Fault::demote_module);
            if listing(r, reducible, "S \\cap T")? {
                budget.push(&mut out, x)?;
                if reducible {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        match origin {
            Some(origin) => ms.unreduced(out, origin, budget),
            None if written.is_some() => Value::enumeration(out, budget),
            None => ms.subset(out, budget),
        }
    }

    /// `S \ T` on evaluated operands `a` and `b`
    pub(crate) fn builtin_set_minus_vals(&self, a: Value, b: Value) -> R<Value> {
        if matches!(&a, Value::Lazy(l) if is_unlisted(l))
            || value::failed_filter_error(&a).is_some()
        {
            return Ok(Value::Lazy(LazySet::new(Lazy::Diff(a, b))));
        }
        let written = value::unsorted_enum(&a).cloned();
        let reducible = is_reducible(&a);
        let budget = self.budget();
        let ma = match &written {
            Some(xs) => Members::Walk(xs.clone()),
            None => listing(Members::of(&a, budget), reducible, "S \\ T")?,
        };
        let mut out = Vec::new();
        for i in 0..ma.len() {
            budget.tick()?;
            let x = listing(ma.get(i, budget), reducible, "S \\ T")?;
            let r = value::member(&x, &b, budget).map_err(Fault::demote_module);
            if !listing(r, reducible, "S \\ T")? {
                budget.push(&mut out, x)?;
                if reducible {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        if written.is_some() {
            return Value::enumeration(out, budget);
        }
        if reducible {
            return ma.subset(out, budget);
        }
        ma.unreduced(out, Origin::Diff(a, b), budget)
    }

    /// `UNION s` on evaluated operand `s`
    pub(crate) fn builtin_big_union_val(&self, s: Value) -> R<Value> {
        let budget = self.budget();
        // TLC's `UnionValue.union` combines a `SetEnumValue` of `SetEnumValue`s eagerly and
        // returns a lazy `UnionValue` for every other operand without inspecting or listing it
        let Some(outer) = value::set_enum_items(&s) else {
            return Ok(Value::Lazy(LazySet::new(Lazy::Union(s))));
        };
        if !outer.iter().all(value::is_set_enum) {
            return Ok(Value::Lazy(LazySet::new(Lazy::Union(s))));
        }
        let mut xs = Vec::new();
        let mut has_lazy = !matches!(&s, Value::Set(_));
        for m in outer.iter() {
            budget.tick()?;
            if !matches!(m, Value::Set(_)) {
                has_lazy = true;
            }
            let inner = match value::set_enum_items(m) {
                Some(xs) => xs.clone(),
                None => m.members(budget)?,
            };
            for x in inner.iter() {
                budget.tick()?;
                if matches!(x, Value::Lazy(_)) || x.has_model() || x.needs_fingerprint_norm() {
                    has_lazy = true;
                }
                budget.push(&mut xs, x.clone())?;
            }
        }
        if !has_lazy {
            let union = Value::set_unsized(xs, budget, true)?;
            if let Value::Set(u) = &union {
                budget.check_set_size(u.len() as u64)?;
            }
            return Ok(union);
        }
        // `UnionValue.union` inserts each element into an unnormalized `SetEnumValue`, testing
        // `!result.member(elem)` via `equals` rather than `compareTo`, so elements that compare
        // unequal lazily (such as `SUBSET Nat` vs `SUBSET Int`) succeed without being listed
        let mut res: Vec<Value> = Vec::new();
        for elem in xs {
            budget.tick()?;
            let mut present = false;
            for existing in &res {
                budget.tick()?;
                if value::eq(existing, &elem, budget).map_err(Fault::demote_module)? {
                    present = true;
                    break;
                }
            }
            if !present {
                budget.push(&mut res, elem)?;
                budget.check_set_size(res.len() as u64)?;
            }
        }
        Value::enumeration(res, budget)
    }

    /// TLC's `foldFunctionOnSet`: `op(fun[k], acc)` for each key `k` of `keys` in turn, each
    /// applied as `f[k]` is, out of the domain TLC's error
    fn fold_function(
        &self,
        op: &Closure<'p>,
        base: Value,
        fun: &Value,
        keys: &Members,
        cx: &Ctx,
    ) -> R<Value> {
        let budget = self.budget();
        let mut acc = base;
        for i in 0..keys.len() {
            budget.tick()?;
            let key = keys.get(i, budget)?;
            let item = crate::eval::apply(fun, &key, budget)?;
            acc = self.apply_closure(op, vec![item, acc], cx)?;
        }
        Ok(acc)
    }

    /// `test(x)` as a Java override asks it, which must be a Boolean: TLC's error for another
    /// value prints the operator, which the interpreter does not reproduce
    fn java_test(&self, test: &Closure<'p>, x: Value, name: &str, cx: &Ctx) -> R<bool> {
        match self.apply_closure(test, vec![x], cx)? {
            Value::Bool(b) => Ok(b),
            v => Err(Fault::unsupported(format!(
                "{name}'s test giving the non-Boolean {v}, whose error TLC prints with the operator"
            ))),
        }
    }

    /// The 1-based index of the first element of `xs`, walked at `at` in turn, that `test`
    /// holds of, or 0, as TLC's `SelectInSeq` and its kin stop at the first
    fn select_first(
        &self,
        test: &Closure<'p>,
        xs: &[Value],
        at: Vec<usize>,
        name: &str,
        cx: &Ctx,
    ) -> R<Value> {
        for i in at {
            self.budget().tick()?;
            if self.java_test(test, xs[i].clone(), name, cx)? {
                return index(i);
            }
        }
        Ok(Value::Int(0))
    }
}

/// Whether binary closure `op` is provably order-independent across EVERY permutation of
/// `entries` starting from `base` (including checking that no permutation of `+` or `*` can
/// trigger an intermediate 32-bit integer overflow that another permutation avoids).
fn is_order_independent_fold(
    op: &Closure<'_>,
    base: &Value,
    entries: &[(Value, Value)],
    ops: &[crate::ir::OpDef],
) -> bool {
    let body = match op {
        Closure::Lambda(l, _) if l.params == 2 => &l.body,
        Closure::Global(id) if ops[*id as usize].params == [0, 0] => &ops[*id as usize].body,
        Closure::Let(d, _) if d.params == [0, 0] => &d.body,
        _ => return false,
    };
    let is_param_pair = |a: &Expr, b: &Expr| {
        matches!(
            (a, b),
            (
                Expr::Local(crate::ir::Slot { depth: 0, idx: 0 }),
                Expr::Local(crate::ir::Slot { depth: 0, idx: 1 }),
            ) | (
                Expr::Local(crate::ir::Slot { depth: 0, idx: 1 }),
                Expr::Local(crate::ir::Slot { depth: 0, idx: 0 }),
            )
        )
    };
    match body {
        Expr::Builtin(Bi::Plus, args) if args.len() == 2 && is_param_pair(&args[0], &args[1]) => {
            let Value::Int(b) = *base else { return false };
            let mut pos: i128 = 0;
            let mut neg: i128 = 0;
            for (k, mult) in entries {
                let (Value::Int(kv), Value::Int(c)) = (k, mult) else {
                    return false;
                };
                let term = i128::from(*kv).saturating_mul(i128::from(*c));
                if term >= 0 {
                    pos = pos.saturating_add(term);
                } else {
                    neg = neg.saturating_add(term);
                }
            }
            let hi = i128::from(b).saturating_add(pos);
            let lo = i128::from(b).saturating_add(neg);
            lo >= i128::from(i32::MIN) && hi <= i128::from(i32::MAX)
        }
        Expr::Builtin(Bi::Times, args) if args.len() == 2 && is_param_pair(&args[0], &args[1]) => {
            let Value::Int(b) = *base else { return false };
            if b == 0 {
                return entries.iter().all(|(k, _)| matches!(k, Value::Int(_)));
            }
            // Worst-case intermediate magnitude ignores any 0 elements (a permutation might
            // multiply all non-zero elements before reaching 0).
            let mut mag: i128 = i128::from(b).abs();
            for (k, mult) in entries {
                let (Value::Int(kv), Value::Int(c)) = (k, mult) else {
                    return false;
                };
                if *kv == 0 {
                    continue;
                }
                let ak = i128::from(*kv).abs();
                if ak > 1 {
                    for _ in 0..*c {
                        mag = mag.saturating_mul(ak);
                        if mag > i128::from(i32::MAX) {
                            return false;
                        }
                    }
                }
            }
            // Allow -2^31 only if magnitude stays strictly within i32::MAX so sign flips cannot overflow.
            mag <= i128::from(i32::MAX)
        }
        Expr::And(xs) | Expr::Or(xs) if xs.len() == 2 && is_param_pair(&xs[0], &xs[1]) => {
            matches!(base, Value::Bool(_))
                && entries.iter().all(|(k, _)| matches!(k, Value::Bool(_)))
        }
        _ => false,
    }
}

/// Listed graphs are canonical here, but TLC can still hold the insertion order
pub(crate) fn ordered_domain(bag: &Value) -> bool {
    matches!(
        bag,
        Value::Seq(_, Dom::Tuple | Dom::Interval) | Value::Fun(_, Dom::Interval)
    )
}

/// TLC's `EvalException` for an override's argument of the wrong kind
/// (`EC.TLC_MODULE_ARGUMENT_ERROR`)
fn arg_error(which: &str, name: &str, kind: &str, v: &Value) -> Fault {
    Fault::module_argument(
        v,
        format!("The {which} argument of {name} should be a {kind}, but instead it is:\n{v}"),
    )
}

/// TLC's error for a `TLCGet` argument that is no string or nonnegative integer, which its
/// `TLCGetEval` override throws as the core `EvalException` rather than a module's
fn invalid_get_key(v: &Value) -> Fault {
    Fault::eval(format!(
        "The argument of TLCGet should be a nonnegative integer, but instead it is:\n{v}"
    ))
}

/// The 1-based index of slot `i`
fn index(i: usize) -> R<Value> {
    i64::try_from(i + 1)
        .map(Value::Int)
        .map_err(|_| Fault::unsupported("a sequence longer than TLC's integers"))
}

/// Checks `v`, an argument a Java override takes as a function (`FunctionValue`)
fn java_function(v: &Value, which: &str, name: &str) -> R<()> {
    if v.is_fcn() {
        Ok(())
    } else {
        Err(arg_error(which, name, "function", v))
    }
}

/// The slot of the operator argument of the Java override `bi`
fn java_op_slot(bi: Bi) -> usize {
    match bi {
        Bi::Quantify | Bi::SelectInSeq | Bi::SelectLastInSeq | Bi::RemoveFirstMatch => 1,
        Bi::SelectInSubSeq | Bi::SelectLastInSubSeq => 3,
        _ => 0,
    }
}

/// The TLA+ name of the Java override `bi`
fn java_name(bi: Bi) -> &'static str {
    match bi {
        Bi::FoldSet => "FoldSet",
        Bi::FoldFunction => "FoldFunction",
        Bi::FoldSeq => "FoldSeq",
        Bi::FoldFunctionOnSet => "FoldFunctionOnSet",
        Bi::FoldLeft => "FoldLeft",
        Bi::FoldRight => "FoldRight",
        Bi::FoldLeftDomain => "FoldLeftDomain",
        Bi::FoldRightDomain => "FoldRightDomain",
        Bi::Quantify => "Quantify",
        Bi::SelectInSeq => "SelectInSeq",
        Bi::SelectInSubSeq => "SelectInSubSeq",
        Bi::SelectLastInSeq => "SelectLastInSeq",
        Bi::SelectLastInSubSeq => "SelectLastInSubSeq",
        Bi::RemoveFirstMatch => "RemoveFirstMatch",
        Bi::FoldBag => "FoldBag",
        Bi::DotDiGraph => "DotDiGraph",
        _ => "an operator",
    }
}

/// The Java signature of the override `bi`, as TLC's `MethodValue` prints it (`Method.toString`)
fn java_signature(bi: Bi) -> String {
    const V: &str = "tlc2.value.impl.Value";
    const OP: &str = "tlc2.value.impl.OpValue";
    let (class, method, params): (&str, &str, &[&str]) = match bi {
        Bi::FoldSet => (
            "FiniteSetsExt",
            "foldSet",
            &[OP, V, "tlc2.value.impl.Enumerable"],
        ),
        Bi::Quantify => ("FiniteSetsExt", "quantify", &[V, OP]),
        Bi::FoldFunction => ("Functions", "foldFunction", &[OP, V, V]),
        Bi::FoldFunctionOnSet => ("Functions", "foldFunctionOnSet", &[OP, V, V, V]),
        Bi::FoldSeq => ("SequencesExt", "foldSeq", &[OP, V, V]),
        Bi::FoldLeft => ("SequencesExt", "foldLeft", &[OP, V, V]),
        Bi::FoldRight => ("SequencesExt", "foldRight", &[OP, V, V]),
        Bi::FoldLeftDomain => ("SequencesExt", "foldLeftDomain", &[OP, V, V]),
        Bi::FoldRightDomain => ("SequencesExt", "foldRightDomain", &[OP, V, V]),
        Bi::SelectInSeq => ("SequencesExt", "selectInSeq", &[V, OP]),
        Bi::SelectInSubSeq => ("SequencesExt", "SelectInSubSeq", &[V, V, V, OP]),
        Bi::SelectLastInSeq => ("SequencesExt", "selectLastInSeq", &[V, OP]),
        Bi::SelectLastInSubSeq => ("SequencesExt", "SelectLastInSubSeq", &[V, V, V, OP]),
        Bi::RemoveFirstMatch => ("SequencesExt", "removeFirstMatch", &[V, OP]),
        Bi::FoldBag => ("BagsExt", "foldBag", &[OP, V, V]),
        _ => return format!("{bi:?}"),
    };
    format!(
        "public static {V} tlc2.overrides.{class}.{method}({})",
        params.join(",")
    )
}

/// The members of `set`, an argument a Java override takes as an `Enumerable`, in the order
/// its `elements()` walks them. TLC fails the call on a value that is no `Enumerable`, with a
/// message from Java's reflection, which the interpreter does not reproduce
fn java_enumerable(set: &Value, name: &str, budget: value::Budget<'_>) -> R<Members> {
    match set {
        Value::Lazy(l) if is_unlisted(l) => Err(Fault::unsupported(format!(
            "{name} of the non-enumerable set {set}"
        ))),
        Value::Set(_) | Value::Lazy(_) => Members::of(set, budget),
        v => Err(Fault::unsupported(format!(
            "{name} of {} {v}, which is no set",
            v.describe()
        ))),
    }
}

pub(crate) fn permute(
    idx: &mut Vec<usize>,
    k: usize,
    f: &mut dyn FnMut(&[usize]) -> R<()>,
) -> R<()> {
    if k == idx.len() {
        return f(idx);
    }
    for i in k..idx.len() {
        idx.swap(k, i);
        let r = permute(idx, k + 1, f);
        idx.swap(k, i);
        r?;
    }
    Ok(())
}

/// `TLCEval(v)` as TLC forces it: a set it holds lazily is listed, an interval too, and `Nat`,
/// `Int`, `STRING` and `Seq(S)`, which TLC never lists, stay as they are. Listing any other
/// infinite set is TLC's error
fn tlc_eval(v: Value, budget: value::Budget<'_>) -> R<Value> {
    if let Value::LazyFun(_) = v {
        return Ok(crate::eval::concrete_function(&v, budget)?.into_owned());
    }
    let Value::Lazy(l) = &v else {
        return Ok(v);
    };
    match &**l {
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => Ok(v),
        l if is_unlisted(l) && value::definitely_non_enumerable(&v, budget)? => Err(Fault::eval(
            format!("Attempted to enumerate the non-enumerable set {v} computing TLCEval"),
        )),
        l => value::materialize(l, budget),
    }
}

/// `SUBSET s`, held unlisted: TLC's `new SubsetValue(val)` does not check whether `val` is a
/// set until an operation touches its elements (`{1} \in SUBSET 1`, `IsFiniteSet`, `size`,
/// enumeration, etc.), so `{} \in SUBSET 1` and `(SUBSET 1) = (SUBSET 1)` both succeed
pub(crate) fn subset_of(s: Value) -> R<Value> {
    Ok(Value::Lazy(LazySet::new(Lazy::Subset(s))))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::stack_for;
    use crate::load::{LoadMode, Options, load};
    use std::path::Path;

    #[test]
    fn big_union_lists_symbolic_permutations_under_the_machine_limit() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        let options = Options {
            max_set_size: 5,
            ..Options::default()
        };
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &options,
            LoadMode::Simulate,
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let union = |n| {
            let base = Value::Lazy(Lazy::Interval(1, n).into());
            let p = Value::Lazy(Lazy::Perms(base).into());
            assert!(value::is_set_enum(&p));
            assert!(value::set_enum_items(&p).is_none());
            m.builtin_big_union_val(Value::set_sorted(Items::small(vec![p])))
        };
        assert_eq!(union(2).unwrap().to_string(), "{<<1, 2>>, <<2, 1>>}");
        assert!(
            matches!(union(4), Err(Fault::Eval(msg)) if msg == "Attempted to construct a set with too many elements (>5).")
        );
    }
}
