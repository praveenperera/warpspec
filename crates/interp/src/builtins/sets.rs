//! The set operators on values TLC holds listed or lazy: which of the two a result is, whose
//! order it lists its members in, and which errors stay with the lazy set that raises them

use warpspec_sema::hir::{Expr, ExprKind};
use warpspec_sema::symmetry::GroupOrder;
use warpspec_tlc_value::stdlib::{self, ModelUpdate};
use warpspec_tlc_value::{contains_failed_filter, tlc_enumerable};

use super::unlisted;
use crate::diagnostic::{ValueSource, is_scalar};
use crate::error::{Fault, R, WalkFault};
use crate::eval::{Ctx, Elements, Env, Machine, Members, Unions};
use crate::value::{
    self, Budget, Lazy, Origin, Value, is_empty_reducible, is_reducible, is_unlisted,
};

/// The most members of a set whose permutations a refusal counts, as writing out the number of a
/// larger set's would take long
const NAMED_COUNT: usize = 1000;

/// The members of the walked set a `\cap` or `\` keeps
#[derive(Clone, Copy)]
pub(crate) enum Keeps {
    Inside,
    Outside,
}

impl Keeps {
    pub(crate) fn accepts(self, inside: bool) -> bool {
        match self {
            Self::Inside => inside,
            Self::Outside => !inside,
        }
    }

    /// The operation, as an error that listing it raises names it
    fn operation(self) -> &'static str {
        match self {
            Self::Inside => "S \\cap T",
            Self::Outside => "S \\ T",
        }
    }
}

/// The right operand of `\cup` or `\`, once evaluated after the left
enum RightOperand {
    /// It is one model value or none, whose update of the left operand is the whole result
    Updated(Value),
    Evaluated(Value),
}

/// What is known of an evaluated operand of a set operation
#[derive(Clone, Copy)]
pub(crate) struct Built {
    source: ValueSource,
    unions: Unions,
}

impl Built {
    /// The operand for an error it raises itself, whatever its parts hold
    fn itself(self) -> Self {
        Self {
            source: self.source.itself(),
            ..self
        }
    }
}

/// The members a `\cap` or `\` keeps of the operand it walks
struct Narrowed {
    walked: Members,
    kept: Vec<Value>,
    /// The walked operand is a set literal TLC has not sorted
    written: bool,
}

impl Narrowed {
    /// The set of these members, which keeps `origin` where neither operand made TLC list it
    fn finish(self, origin: Option<Origin>, budget: Budget<'_>) -> R<Value> {
        match origin {
            Some(origin) => self.walked.unreduced(self.kept, origin, budget),
            None if self.written => Value::enumeration(self.kept, budget),
            None => self.walked.subset(self.kept, budget),
        }
    }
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
        | Fault::Method(why)
        | Fault::Sourced(why)
        | Fault::Undefined(why)
        | Fault::Module(why)
        | Fault::Arithmetic(_, why)
        | Fault::EmptySequence(why)
        | Fault::Overflow(why)
        | Fault::Assert(why) => Fault::maybe_eval(format!(
            "listing {what}, which TLC lists only when it must: {why}"
        )),
        u => u,
    })
}

/// Whether a set operation keeps the lazy operand `v` for a later use to list: one with no
/// members to list, or a filter whose predicate fails on a member
fn listed_when_asked(v: &Value) -> bool {
    matches!(v, Value::Lazy(l) if is_unlisted(l)) || value::filter_failure(v).is_some()
}

/// `SUBSET s`, held unlisted: TLC's `new SubsetValue(val)` does not check whether `val` is a
/// set until an operation touches its elements (`{1} \in SUBSET 1`, `IsFiniteSet`, `size`,
/// enumeration, etc.), so `{} \in SUBSET 1` and `(SUBSET 1) = (SUBSET 1)` both succeed
pub(crate) fn subset_of(s: Value) -> R<Value> {
    unlisted(Lazy::Subset(s))
}

impl<'p> Machine<'p> {
    /// The right operand `args[1]` of `\cup` or `\`, whose left operand is `left`
    fn right_operand(
        &self,
        left: &Value,
        update: ModelUpdate,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<RightOperand> {
        if let ExprKind::SetEnum(xs) = &args[1].kind
            && let [elem] = xs.as_slice()
            && matches!(left, Value::Set(items) if items.has_model() || items.is_empty())
        {
            let budget = self.budget();
            budget.tick()?;
            let x = self.eval(elem, env, cx)?;
            if let Some(result) = update.apply(left, &x, budget)? {
                return Ok(RightOperand::Updated(result));
            }
            return Value::enumeration(vec![x], budget).map(RightOperand::Evaluated);
        }
        self.eval(&args[1], env, cx).map(RightOperand::Evaluated)
    }

    /// `S \cup T`
    pub(super) fn union(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let a = self.eval(&args[0], env, cx)?;
        let b = match self.right_operand(&a, ModelUpdate::Add, args, env, cx)? {
            RightOperand::Updated(result) => return Ok(result),
            RightOperand::Evaluated(b) => b,
        };
        // `Tool` gives the operand TLC returns as it is the source of the union
        if is_empty_reducible(&a) {
            self.adopt(&b);
        } else if !is_reducible(&a) && is_empty_reducible(&b) {
            self.adopt(&a);
        }
        let operands = self.in_diagnostic().then(|| (a.clone(), b.clone()));
        self.list_union(a, b).inspect_err(|f| {
            if let Some((a, b)) = &operands
                && let Some(source) = self.cup_source(args, [a, b], env, cx)
            {
                self.raised_on(source, &[a, b], f);
            }
        })
    }

    /// The source an error adding the members of one operand of `\cup` to the other leaves
    /// through, where no member of either holds it. TLC asks the first operand it can reduce
    /// whether it holds each member of the other
    fn cup_source(
        &self,
        args: &'p [Expr],
        [a, b]: [&Value; 2],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<ValueSource> {
        let (receiver, asked, added) = match is_reducible(a) {
            true => (&args[0], a, b),
            false => (&args[1], b, a),
        };
        self.search_meets_no_source(added, asked)
            .then(|| self.receiver(receiver, asked, env, cx).itself())
    }

    /// Whether an error searching `set` for each of `members` leaves through no member of
    /// either. An interval refuses a value of another kind itself, and a sorted set is searched
    /// by comparing what is sought with its members, which a scalar refuses itself
    fn search_meets_no_source(&self, members: &Value, set: &Value) -> bool {
        let listed = match members {
            Value::Set(_) => true,
            Value::Lazy(l) => matches!(**l, Lazy::Interval(..)),
            _ => false,
        };
        let scalars = || match members {
            Value::Set(xs) => xs.iter().all(|x| is_scalar(x) && !self.adopted(x)),
            _ => true,
        };
        listed
            && match set {
                Value::Set(_) => scalars(),
                Value::Lazy(l) => matches!(**l, Lazy::Interval(..)),
                _ => false,
            }
    }

    fn list_union(&self, a: Value, b: Value) -> R<Value> {
        let budget = self.budget();
        // the standard implementation owns lazy dispatch and the written order of set
        // literals. For two reducible operands, keep intervals unlisted until both size
        // checks pass, before comparing members
        if !is_reducible(&a)
            || !is_reducible(&b)
            || value::unsorted_enum(&a).is_some()
            || value::unsorted_enum(&b).is_some()
        {
            return stdlib::cup(a, b, budget);
        }
        if is_empty_reducible(&a) {
            // TLC returns the right operand itself, which then gets the union's source
            return Ok(self.literal(b));
        }
        let ma = Members::of(&a, budget)?;
        let mb = Members::of(&b, budget)?;
        // union's distinct count is at least max(|a|, |b|), so reject huge sides early
        budget.check_set_size(ma.len().min(u64::MAX as u128) as u64)?;
        budget.check_set_size(mb.len().min(u64::MAX as u128) as u64)?;
        let mut xs = Vec::with_capacity((ma.len().saturating_add(mb.len())).min(16_384) as usize);
        for i in 0..ma.len() {
            budget.tick()?;
            budget.push(&mut xs, ma.get(i, budget)?)?;
        }
        for i in 0..mb.len() {
            budget.tick()?;
            let x = mb.get(i, budget)?;
            // TLC's Reducible.cup checks `!this.member(elem)` before adding,
            // raising cross-kind comparison errors when both sides are nonempty
            if !value::member(&x, &a, budget).map_err(budget.on_source(Fault::demote_module))? {
                budget.push(&mut xs, x)?;
                budget.check_set_size(xs.len() as u64)?;
            }
        }
        Value::enumeration(xs, budget)
    }

    /// `S \ T`
    pub(super) fn set_minus(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let a = self.eval(&args[0], env, cx)?;
        match self.right_operand(&a, ModelUpdate::Remove, args, env, cx)? {
            RightOperand::Updated(result) => Ok(result),
            RightOperand::Evaluated(b) => {
                let built = self.operand(&args[0], &a, env, cx);
                self.builtin_set_minus_vals(a, b, built)
            }
        }
    }

    /// `Permutations(S)`
    pub(super) fn permutations(&self, set: &Value) -> R<Value> {
        if !tlc_enumerable(set) {
            return Err(Value::module_fault(
                set,
                "Permutations expects a finite set",
            ));
        }
        let members = set.members(self.budget())?;
        let n = members.len();
        if n > 9 {
            // the order of a SYMMETRY's group that it alone generates
            let count = match n <= NAMED_COUNT {
                true => format!(", {} in all", GroupOrder::product(2..=n as u32)),
                false => String::new(),
            };
            return Err(Fault::unsupported(format!(
                "Permutations of a set of {n} members{count}"
            )));
        }
        // Permutations is a SetEnumValue whose first membership scans the
        // generated functions. Cardinality switches it to binary search
        unlisted(Lazy::Perms(Value::Set(members)))
    }

    /// `r`, a listing of an intersection or difference, or the lazy set TLC holds unlisted
    /// (`lazy`) when listing failed with [`Fault::MaybeEval`], deferring the error to whichever
    /// later operation actually forces the set
    fn listed_or_kept(&self, r: R<Value>, lazy: Option<Lazy>) -> R<Value> {
        match (r, lazy) {
            (Err(Fault::MaybeEval(_)), Some(lazy)) => {
                self.caught_failure();
                unlisted(lazy)
            }
            (r, _) => r,
        }
    }

    /// What is known of `v`, an operand `e` of a set operation just evaluated to
    pub(crate) fn operand(&self, e: &'p Expr, v: &Value, env: &Env<'p>, cx: &Ctx) -> Built {
        Built {
            source: self.receiver(e, v, env, cx),
            unions: Unions::built(self.fresh_unions(e, 32)),
        }
    }

    /// `S \cap T` on evaluated operands `a` and `b`, built at `sources`
    pub(crate) fn builtin_intersect_vals(
        &self,
        a: Value,
        b: Value,
        sources: [Built; 2],
    ) -> R<Value> {
        let lazy = (!is_reducible(&a)
            && !is_reducible(&b)
            && (self.in_fold() || !contains_failed_filter(&b)))
        .then(|| Lazy::Cap(a.clone(), b.clone()));
        self.listed_or_kept(self.list_intersect(a, b, sources), lazy)
    }

    fn list_intersect(&self, a: Value, b: Value, [sa, sb]: [Built; 2]) -> R<Value> {
        let reducible = is_reducible(&a) || is_reducible(&b);
        if !reducible
            && (listed_when_asked(&a)
                || listed_when_asked(&b)
                || self.holds_filter_effect(&a)
                || self.holds_filter_effect(&b))
        {
            return unlisted(Lazy::Cap(a, b));
        }
        // the side listed is the receiver of TLC's `cap`, which tests the other for each member
        let (walked, other) = if is_reducible(&a)
            || !is_reducible(&b) && (tlc_enumerable(&a) || !tlc_enumerable(&b))
        {
            ((&a, sa), (&b, sb))
        } else {
            ((&b, sb), (&a, sa))
        };
        let narrowed = self.narrow(walked, other, Keeps::Inside, reducible)?;
        narrowed.finish((!reducible).then(|| Origin::Cap(a, b)), self.budget())
    }

    /// `S \ T` on evaluated operands `a`, built at `receiver`, and `b`
    pub(crate) fn builtin_set_minus_vals(&self, a: Value, b: Value, receiver: Built) -> R<Value> {
        let lazy = (!is_reducible(&a)).then(|| Lazy::Diff(a.clone(), b.clone()));
        self.listed_or_kept(self.list_minus(a, b, receiver), lazy)
    }

    fn list_minus(&self, a: Value, b: Value, receiver: Built) -> R<Value> {
        let reducible = is_reducible(&a);
        if listed_when_asked(&a) || !reducible && self.holds_filter_effect(&b) {
            return unlisted(Lazy::Diff(a, b));
        }
        let source = match b.is_set() {
            true => ValueSource::Unknown,
            false => self.source_of(&b),
        };
        let other = (
            &b,
            Built {
                source,
                unions: Unions::Kept,
            },
        );
        let narrowed = self.narrow((&a, receiver), other, Keeps::Outside, reducible)?;
        narrowed.finish((!reducible).then(|| Origin::Diff(a, b)), self.budget())
    }

    /// Walks the receiver of `\cap` or `\` in its original order and tests membership on the
    /// other operand. `reducible` says TLC lists the result as it builds it
    fn narrow(
        &self,
        (walked, receiver): (&Value, Built),
        (other, tested): (&Value, Built),
        keeps: Keeps,
        reducible: bool,
    ) -> R<Narrowed> {
        // a value that is no set refuses the first member itself, which asks no part of `walked`
        let receiver = match other.is_set() {
            true => receiver,
            false => receiver.itself(),
        };
        let what = keeps.operation();
        let budget = self.budget();
        if let (Value::Lazy(lhs), Value::Lazy(rhs)) = (walked, other)
            && let (Lazy::Interval(a, b), Lazy::Interval(c, d)) = (&**lhs, &**rhs)
        {
            let mode = match keeps {
                Keeps::Inside => warpspec_tlc_value::IntervalNarrow::Inside,
                Keeps::Outside => warpspec_tlc_value::IntervalNarrow::Outside,
            };
            let kept = warpspec_tlc_value::narrow_interval_pair(
                (*a, *b),
                (*c, *d),
                mode,
                reducible,
                budget,
            )?;
            let count = if a <= b {
                u128::from(b.abs_diff(*a)) + 1
            } else {
                0
            };
            return Ok(Narrowed {
                walked: Members::Interval(*a, count),
                kept,
                written: false,
            });
        }
        let unsorted = value::unsorted_enum(walked);
        let members = match unsorted {
            Some(xs) => Members::Walk(xs.clone()),
            None => {
                let members = Members::walk_in(walked, budget, receiver.unions, None);
                listing(members.map_err(WalkFault::into_fault), reducible, what)?
            }
        };
        let mut kept = Vec::new();
        for i in 0..members.len() {
            budget.tick()?;
            let x = listing(members.get(i, budget), reducible, what)?;
            let inside = self
                .member_in(&x, other, tested.source)
                .map_err(budget.on_source(Fault::demote_module))
                .inspect_err(|f| self.raised_on(receiver.source, &[], f));
            if keeps.accepts(listing(inside, reducible, what)?) {
                budget.push(&mut kept, x)?;
                if reducible {
                    budget.check_set_size(kept.len() as u64)?;
                }
            }
        }
        Ok(Narrowed {
            walked: members,
            kept,
            written: unsorted.is_some(),
        })
    }

    /// `S \subseteq T` on evaluated operands `a` and `b`, built at `sources`
    pub(super) fn subseteq(&self, a: &Value, b: &Value, [sa, sb]: [ValueSource; 2]) -> R<bool> {
        // a set TLC holds listed raises nothing itself, only asking `b` for each member
        let listed = match a {
            Value::Set(_) => true,
            Value::Lazy(l) => matches!(**l, Lazy::Interval(..)),
            _ => false,
        };
        let source = || match (listed, sa) {
            // `Tool` refuses a left operand that is no set, and such a right one refuses the
            // first member, each itself
            _ if !a.is_set() => ValueSource::Unsourced,
            _ if !b.is_set() => self.between(sa.itself(), sb.itself()),
            // only the two sets have a handler around the search
            (_, ValueSource::Unsourced | ValueSource::Parts)
                if self.search_meets_no_source(a, b) =>
            {
                sb.itself()
            }
            (true, ValueSource::Unsourced) => sb,
            _ => self.between(sa, sb),
        };
        let filter = matches!(b, Value::Lazy(l) if matches!(**l, Lazy::Filter(_)));
        let budget = self.budget();
        if self.holds_filter_effect(a) {
            return self
                .subseteq_on_demand(a, b)
                .inspect_err(|f| self.raised_on(source(), &[], f));
        }
        if !(listed && filter) {
            return value::subseteq(a, b, budget).inspect_err(|f| self.raised_on(source(), &[], f));
        }
        // a filter asked here runs with no value's handler but `a`'s between
        let within = || {
            let members = Members::of(a, budget)?;
            for i in 0..members.len() {
                budget.tick()?;
                if !self.member_in(&members.get(i, budget)?, b, sb)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        within()
            .map_err(|f| match a {
                Value::Lazy(l) => l.caught(f, budget),
                _ => budget.on_source(Fault::wrapped)(f),
            })
            .inspect_err(|f| self.raised_on(source(), &[], f))
    }

    /// `a \subseteq b` where a predicate with an effect says what `a` holds: TLC asks `a` for
    /// its members up to the first outside `b`
    fn subseteq_on_demand(&self, a: &Value, b: &Value) -> R<bool> {
        let mut elements = Elements::open(self, a, false).map_err(WalkFault::into_fault)?;
        while let Some(x) = elements.next(self)? {
            if !self.member_in(&x, b, ValueSource::Unknown)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `UNION S` for the operand `s`
    pub(crate) fn big_union(&self, s: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let v = self.union_operand(s, env, cx)?;
        stdlib::union(v.clone(), self.budget())
            .inspect_err(|f| self.raised_on(self.union_source(s, &v, env, cx), &[], f))
    }
}
