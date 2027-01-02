//! Building sets, sequences, records and functions, and the sets of them

use crate::pipeline::DeclineRule;
use std::rc::Rc;

use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Constructor, FunctionTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, Literal, LocalSlot, Name};
use warpspec_value::canon::ops::FunctionParts;
use warpspec_value::canon::{CanonValue, Decline, Node, OpError, Tree, ops};

use super::super::entries::{
    CardinalityCharge, Evaluated, Factor, RawEntries, Repeats, SetMaterializationPlan,
};
use super::super::env::{Bound, Env};
use super::super::expansion::Written;
use super::super::sets::{
    Arm, Asked, BoundWalk, Choice, Join, RowBody, Rows, TupleWidth, member_frames, ranked_fields,
};
use super::super::undo::Trial;
use super::super::varying::varies;
use super::super::{
    Fails, Halt, R, Spec, St, is_set, members, sorts, static_bool, static_int, too_large,
    unsupported,
};
use super::compare::{comparable, may_be_model, mixed};
use super::quantify::{CHOOSE_NONE, unrolled_sets};
use super::{Demand, is_always_set};
use crate::pipeline::analysis::{LazyForm, ProvenShapes, SetClass};
use crate::pipeline::core_ir::{
    Collect, CoreExpr, CoreVal, Domain, End, EntryKeys, FoldPlan, FoldSource, PutKeys, SLOTS,
    SetSource, SiteCause, Sort, Stmt,
};
use crate::pipeline::types::TrapReason;

/// What is made of the set a [`Choice`] picks, in the frames it is evaluated in
pub(in crate::pipeline::specialize) type OfChosen<'s, 'a> =
    dyn Fn(&mut Spec<'a>, (&'a Expr, &Env<'a>)) -> R<CoreVal> + 's;

/// What the parts of a product or a record set come to
pub(in crate::pipeline::specialize) enum Factored {
    /// The whole set, where its parts are known at compile time and it has few enough members to
    /// write code for each, or one part never has a member
    Listed(CoreVal),
    Parts(Vec<Factor<CoreVal>>, Join),
    /// Parts TLC may fail to sort. It asks each whether it is `empty` before it sorts the first
    Unsorted {
        parts: Vec<Factor<CoreVal>>,
        join: Join,
        empty: CoreVal,
    },
}

/// The most entries of a function that are written out one by one whatever they are, while the
/// program does not outgrow the compiler
const WRITTEN: usize = 64;

/// How many entries of a longer one may have to be computed when the run is there before they
/// run their one body in a loop
const COMPUTED: usize = 8;

impl<'a> Spec<'a> {
    pub(super) fn set_literal(
        &mut self,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        // TLC puts the members together as they are, sorting them only later
        if d.is_evaluated() {
            return self.evaluated_parts(xs, env, st, id).map(Evaluated::from);
        }
        let mut held = false;
        for x in xs.iter().filter(|_| d.lists_whole()) {
            held = held || self.constructor(x, env).is_some() || self.unlistable(x, env, st)?;
        }
        // the members are compared with each other before any is fingerprinted
        let part = match xs.len() < 2 || self.all_raise_eval_alone(xs, env, st)? {
            true => d.of_part(),
            false => Demand::Value,
        };
        let vs = match held && part == Demand::Value {
            true => self.or_declined(|s| s.each_value(xs, env, st, part))?,
            false => Some(self.each_value(xs, env, st, part)?),
        };
        let vs = match vs {
            Some(vs) => vs,
            None => {
                self.member_converted(xs, env, st)?;
                self.each_value(xs, env, st, part)?
            }
        };
        self.members_compared(st, xs, &vs, env, id)?;
        let raw = RawEntries::Listed(vs.as_slice().into());
        if d.lists_whole()
            && let Some(members) = all_static(&vs)
        {
            self.holding(xs, env, st, |s| s.sorted_together(&members, id))?;
        }
        let sort = sorts::join_all(vs.iter().map(sorts::of));
        let set = match comparable(&sort, &sort, self.types) {
            true => self.make_set(vs, id)?,
            false => self.holding(xs, env, st, |s| s.make_set(vs, id))?,
        };
        self.demanded(Evaluated::new(set, raw).reducible(true), d, id)
    }

    pub(super) fn record(
        &mut self,
        fs: &'a [(Name, Expr)],
        env: &Env<'a>,
        st: &St,
        (d, id): (Demand, Option<ExprId>),
    ) -> R<CoreVal> {
        let vs = fs
            .iter()
            .map(|(n, x)| Ok((*n, self.value_by(x, env, st, d)?)))
            .collect::<R<Vec<_>>>()?;
        self.make_record(vs, id)
    }

    // construction

    /// A set of the values `vs`, which TLC preallocates, so building it charges nothing
    /// against `-maxSetSize`
    pub(in crate::pipeline::specialize) fn make_set(
        &mut self,
        vs: Vec<CoreVal>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(cs) = all_static(&vs) {
            return self
                .op(ops::set::<_, OpError>(&self.told(), cs), id)
                .map(CoreVal::Static);
        }
        if (self.order == super::super::OperandOrder::OnDemand || vs.len() < 2)
            && self.needs_arena(&vs.iter().collect::<Vec<_>>())
        {
            let vs = vs.into_iter().map(|v| self.whole(v, id)).collect();
            return self.produce(SetSource::Listed(vs), Sort::Dynamic, id);
        }
        let sort = self.member_sort(&vs, id)?;
        self.produce(SetSource::Listed(vs), Sort::Set(Box::new(sort)), id)
    }

    /// A runtime enumeration must admit the same comparisons even if only tested for membership
    pub(in crate::pipeline::specialize) fn member_sort(
        &self,
        vs: &[CoreVal],
        id: Option<ExprId>,
    ) -> R<Sort> {
        let sort = sorts::join_all(vs.iter().map(sorts::of));
        if sorts::has_dynamic(&sort) || !comparable(&sort, &sort, self.types) {
            return mixed(id, "a set of members TLC may compare by receiver".into());
        }
        Ok(sort)
    }

    pub(in crate::pipeline::specialize) fn make_seq(
        &mut self,
        vs: Vec<CoreVal>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(cs) = all_static(&vs) {
            return self.op(self.tree.seq(cs), id).map(CoreVal::Static);
        }
        let ss: Vec<Sort> = vs.iter().map(sorts::of).collect();
        // many parts of one sort are an array, not as many parts with a type each
        let sort = match ss.first() {
            Some(one) if ss.len() > SLOTS && ss.iter().all(|s| s == one) => {
                Sort::Seq(Box::new(one.clone()))
            }
            _ => Sort::Tuple(ss),
        };
        Ok(self.bind(CoreExpr::MakeSeq(vs), sort))
    }

    pub(in crate::pipeline::specialize) fn make_record(
        &mut self,
        fs: Vec<(Name, CoreVal)>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let mut named = Vec::with_capacity(fs.len());
        for (n, v) in fs {
            let s = self.string(n)?;
            named.push((s, v));
        }
        self.make_function(named, id)
    }

    /// Keep evaluation in source order and normalize the keys only after the last result
    pub(in crate::pipeline::specialize) fn make_function(
        &mut self,
        keyed: Vec<(CanonValue, CoreVal)>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(graph) = keyed
            .iter()
            .map(|(key, value)| match value {
                CoreVal::Static(v) => Some((key.clone(), v.clone())),
                CoreVal::Dynamic(..) => None,
            })
            .collect::<Option<Vec<_>>>()
        {
            return self.op(self.tree.function(graph), id).map(CoreVal::Static);
        }
        match self.op(FunctionParts::new(self.tree, keyed), id)? {
            FunctionParts::Sequence(xs) => self.make_seq(xs, id),
            FunctionParts::Record(fs) => {
                // the IR uses lexical field order, independent of TLC's name ranks
                let mut fields: Vec<_> = fs
                    .into_iter()
                    .map(|(n, v)| (n.as_str().to_owned(), v))
                    .collect();
                fields.sort_by(|a, b| a.0.cmp(&b.0));
                let sort = Sort::Record(
                    fields
                        .iter()
                        .map(|(n, v)| (n.clone(), sorts::of(v)))
                        .collect(),
                );
                Ok(self.bind(CoreExpr::MakeRecord(fields), sort))
            }
            FunctionParts::Graph(graph) => {
                let dom = sorts::join_all(graph.iter().map(|(key, _)| sorts::of_value(key)));
                let range = sorts::join_all(graph.iter().map(|(_, v)| sorts::of(v)));
                let mut f = self.make_seq(Vec::new(), id)?;
                for (key, v) in graph {
                    let v = match self.has_arena() {
                        true => self.convert(v, &range, id),
                        false => v,
                    };
                    f = self.insert(f, key, v, &dom)?;
                }
                Ok(f)
            }
        }
    }

    pub(super) fn map(
        &mut self,
        body: &'a Expr,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<Evaluated> {
        let id = Some(e.id());
        let sets = self.bind_sets(binds, env, st, Demand::Sorted, id)?;
        // TLC adds a member per context to a growing vector before it normalizes them,
        // which -maxSetSize bounds even where the normalized set is small
        let charge = self.contexts_charge(st, binds, &sets, env, id)?;
        let listed = charge.map(CardinalityCharge::entries);
        let map = (Collect::Map, TupleWidth::Exact);
        let exact = binds
            .iter()
            .all(|b| self.form(st, &b.set, env).lists_canonically());
        let Some(statics) = unrolled_sets(&sets) else {
            if let Some(statics) = all_static(&sets)
                && let Some(known) =
                    self.known_map((body, binds), &statics, env, st, (charge, exact), id)?
            {
                return Ok(known);
            }
            let counted = exact && sets.len() == 1 && !self.facts.effects.at(body.id()).any();
            let plan = self.materialization(charge, counted, id)?;
            let first = self.b.sites().len();
            let result = self.collect_set(map, (binds, sets.clone()), body, env, st, id)?;
            return match (plan, sets.as_slice()) {
                // A total map appends once per input, including duplicates.
                (SetMaterializationPlan::CountAppends(_), [domain])
                    if self.b.sites().len() == first =>
                {
                    let n = self.set_count(domain, id)?;
                    self.check_count(n.clone(), id)?;
                    Ok(Evaluated::new(
                        result,
                        RawEntries::Exact(n, Repeats::Unknown),
                    ))
                }
                (SetMaterializationPlan::CountAppends(_) | SetMaterializationPlan::Fits, _) => {
                    self.require_fit(plan, id)?;
                    Ok(Evaluated::bounded(result, listed))
                }
            };
        };
        let plan = self.materialization(charge, exact, id)?;
        let ctxs = self.contexts(&statics)?;
        let mut vs = Vec::with_capacity(ctxs.len());
        for ctx in ctxs {
            let benv = self.bind_context(binds, &ctx, env, id)?;
            vs.push(self.value(body, &benv, st)?);
            // ValueVec grows after evaluating the body, before deduplication.
            self.check_appended(plan, |s| s.int(vs.len()), id)?;
        }
        let sort = sorts::join_all(vs.iter().map(sorts::of));
        self.compared(&sort, &sort, id, |s| {
            !s.computed(st, body, &member_frames(binds, env))
        })?;
        let set = match comparable(&sort, &sort, self.types) {
            true => self.make_set(vs, id)?,
            false => self.holding([body], &member_frames(binds, env), st, |s| {
                s.make_set(vs, id)
            })?,
        };
        Ok(Evaluated::bounded(set, listed))
    }

    /// `[x \in S |-> e]` built whole: its domains, then the body at each context in order
    pub(super) fn func_cons(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        (d, e): (Demand, &'a Expr),
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let constructor = self.construction(
            self.facts.recursion.recursive_function(e.id()),
            binds,
            env,
            st,
        );
        let builds = constructor.builds(self.target);
        if d.is_evaluated() {
            if self.held_unbuilt(binds, env, st)? {
                return self.op(self.tree.seq(Vec::new()), id).map(CoreVal::Static);
            }
            let domains: Vec<_> = binds.iter().map(|b| (&b.set, env.clone())).collect();
            for (set, at) in &domains {
                if self.target == FunctionTarget::Reduce
                    && constructor != Constructor::Recursive
                    && self.evaluated_choice(set, at, st)?.is_some()
                {
                    return self.evaluated_cons(binds, domains, body, env, st, id);
                }
            }
        }
        let width = TupleWidth::of_constructor(builds);
        let raising = if builds {
            self.raising.source_demoted()
        } else {
            self.raising.entry()
        };
        if let [bind] = binds
            && !bind.tuple
            && !d.is_evaluated()
            && !self.kept_domains.contains_key(&bind.set.id())
            && let ExprKind::Builtin(BuiltinId::Range, endpoints) = &bind.set.kind
            && let [lo, hi] = endpoints.as_slice()
            && matches!(&lo.kind, ExprKind::Lit(Literal::Int(1)))
        {
            let upper = self.value(hi, env, st)?;
            let upper = self.integer(upper, FaultCause::EvalError, id)?;
            if matches!(upper, CoreVal::Static(_)) {
                let Some(n) = static_int(&upper) else {
                    return unsupported(DeclineRule::OperandSort, "a non-integer sequence length");
                };
                if n.max(0) as usize > super::super::MAX_UNROLL {
                    let one = CoreVal::Static(self.tree.int(1));
                    if let Ok(CoreVal::Static(keys)) = self.interval(&one, &upper, id)
                        && let Some(known) =
                            self.known_entries(binds, body, env, st, &[keys], (width, raising))?
                    {
                        return Ok(known);
                    }
                    return self.sequence_loop(upper, (binds, body), env, st, (width, raising));
                }
                return self.listed_positions(n.max(0) as u32, id, |s, i| {
                    let inner = s.push_env(env, vec![Bound::value(i)]);
                    s.raising(raising, |s| s.value(body, &inner, st))
                });
            } else {
                let most = (self.range_of(&upper).hi).and_then(|hi| u32::try_from(hi.max(0)).ok());
                let room = self.room_for(most);
                return self.sequence_walk(upper, room, id, |s, i, acc| {
                    let inner = s.push_env(env, vec![Bound::value(i)]);
                    let x = s.raising(raising, |s| s.value(body, &inner, st))?;
                    s.extend(true, acc, x, id)
                });
            }
        }
        let sets = self.bind_sets(binds, env, st, d.of_domain(), id)?;
        // The canonical empty graph is a sequence. A multi-argument lambda
        // never is, even after conversion, and EXCEPT still checks its arity
        if binds.len() > 1 && !builds {
            self.nonempty_bounds(binds, &sets, env, st, id)?;
        }
        let Some(statics) = unrolled_sets(&sets) else {
            if let Some(statics) = all_static(&sets)
                && let Some(known) =
                    self.known_entries(binds, body, env, st, &statics, (width, raising))?
            {
                return Ok(known);
            }
            let ([_], [domain]) = (binds, sets.as_slice()) else {
                return self.merged_cons(binds, sets, body, env, st, (width, e.id()));
            };
            // a function on 1..n is a sequence
            if let CoreVal::Static(keys) = domain
                && let Some(n) = self.positions(keys, id)?
            {
                return self.sequence_loop(n, (binds, body), env, st, (width, raising));
            }
            return self.varying_cons(binds, domain.clone(), body, env, st, (width, e.id()));
        };
        if d.is_evaluated() && builds {
            // the entries are evaluated, and one of them may be held without a value of its own
            let whole = self.or_declined(|s| {
                s.function_entries(binds, body, env, st, &statics, (width, raising))
            })?;
            if let Some(whole) = whole {
                return Ok(whole);
            }
            for ctx in self.contexts(&statics)? {
                self.raising(raising, |s| {
                    let inner = s.bind_walked(binds, &ctx, width, env, id)?;
                    s.value_by(body, &inner, st, Demand::Evaluated)
                })?;
            }
            return self.op(self.tree.seq(Vec::new()), id).map(CoreVal::Static);
        }
        self.function_entries(binds, body, env, st, &statics, (width, raising))
    }

    /// Evaluates a function over `binds` whose `domains` an `IF` or a `CASE` may choose, and
    /// whose value is dropped: its entries where TLC computes each domain chosen at once, and
    /// the domains alone where it does not
    fn evaluated_cons(
        &mut self,
        binds: &'a [Bind],
        domains: Vec<(&'a Expr, Env<'a>)>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        for (i, (set, at)) in domains.iter().enumerate() {
            if binds[i].shares_set {
                continue;
            }
            if let Some(choice) = self.evaluated_choice(set, at, st)? {
                // TLC evaluates each domain whole before the next one's tests
                if !domains[..i].iter().all(|(set, _)| self.quiet(set, st)) {
                    return unsupported(
                        DeclineRule::LazyValue,
                        "a function whose chosen domain follows one that may fail",
                    );
                }
                return self.chosen(&choice, st, &|s, (set, at)| {
                    let mut domains = domains.clone();
                    domains[i] = (set, at.clone());
                    s.evaluated_cons(binds, domains, body, env, st, id)
                });
            }
        }
        let mut lazy = false;
        for (set, at) in &domains {
            lazy = lazy || self.never_at_once(set, at, st)?;
        }
        if lazy {
            for (set, at) in &domains {
                self.value_by(set, at, st, Demand::Evaluated)?;
            }
            return self.op(self.tree.seq(Vec::new()), id).map(CoreVal::Static);
        }
        let mut sets: Vec<CoreVal> = Vec::with_capacity(domains.len());
        for (b, (set, at)) in binds.iter().zip(&domains) {
            let set = match sets.last() {
                Some(shared) if b.shares_set => shared.clone(),
                Some(_) | None => self.domain_set(set, at, st, Demand::Evaluated, id)?,
            };
            sets.push(set);
        }
        let width = TupleWidth::of_constructor(true);
        let Some(sets) = unrolled_sets(&sets) else {
            let at = (width, body.id());
            match sets.as_slice() {
                [only] => self.varying_cons(binds, only.clone(), body, env, st, at)?,
                _ => self.merged_cons(binds, sets, body, env, st, at)?,
            };
            return self.op(self.tree.seq(Vec::new()), id).map(CoreVal::Static);
        };
        let raising = self.raising.source_demoted();
        for ctx in self.contexts(&sets)? {
            self.raising(raising, |s| {
                let inner = s.bind_walked(binds, &ctx, width, env, id)?;
                s.value_by(body, &inner, st, Demand::Evaluated)
            })?;
        }
        self.op(self.tree.seq(Vec::new()), id).map(CoreVal::Static)
    }

    /// Whether TLC keeps a function over `binds` unbuilt as a domain is none it computes at once,
    /// each of them evaluated here
    pub(super) fn held_unbuilt(&mut self, binds: &'a [Bind], env: &Env<'a>, st: &St) -> R<bool> {
        let held = self.or_declined(|s| {
            let mut held = false;
            for b in binds.iter().filter(|b| !b.shares_set) {
                s.value_by(&b.set, env, st, Demand::Evaluated)?;
                held = held || s.never_reducible(&b.set, env, st)?;
            }
            Ok(held)
        })?;
        Ok(held == Some(true))
    }

    /// Whether `e` is known to evaluate to what TLC does not compute with at once: no set, a set it
    /// always keeps lazily, or an operation it keeps lazily as an operand is one of those
    fn never_reducible(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        let Some((e, env)) = self.unwrap_set_tracked(st, e, env) else {
            return Ok(false);
        };
        if self.form(st, e, &env).reduces() == Some(false) {
            return Ok(true);
        }
        if let ExprKind::Builtin(op, args) = &e.kind
            && let [a, b] = args.as_slice()
        {
            let left = self.never_reducible(a, &env, st)?;
            if *op == BuiltinId::Union {
                return Ok(left || self.never_reducible(b, &env, st)?);
            }
            if *op == BuiltinId::Intersect {
                return Ok(left && self.never_reducible(b, &env, st)?);
            }
            if *op == BuiltinId::SetMinus {
                return Ok(left);
            }
        }
        if let ExprKind::SetFilter(b, _) = &e.kind {
            return self.never_reducible(&b.set, &env, st);
        }
        if is_always_set(e) {
            return Ok(false);
        }
        let v = self.or_declined(|s| s.value(e, &env, st))?;
        Ok(matches!(v, Some(CoreVal::Static(v)) if !is_set(&v)))
    }

    /// The `n` for which `keys` are `1..n`, the positions of a sequence
    fn positions(&mut self, keys: &CanonValue, id: Option<ExprId>) -> R<Option<CoreVal>> {
        let keys = self.set_members(keys, id)?;
        let dense = (keys.iter().zip(1i64..)).all(|(k, i)| match k.node() {
            Node::Int(k) => i64::from(k) == i,
            Node::Bool(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Unsorted(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => false,
        });
        Ok(keys.last().filter(|_| dense).cloned().map(CoreVal::Static))
    }

    /// The function with the one-name bound `binds` over `1..n`, built by a loop that appends the
    /// value of `body` at each position
    fn sequence_loop(
        &mut self,
        n: CoreVal,
        (binds, body): (&'a [Bind], &'a Expr),
        env: &Env<'a>,
        st: &St,
        (width, raising): (TupleWidth, super::super::Raising),
    ) -> R<CoreVal> {
        let id = Some(body.id());
        let most = static_int(&n).and_then(|n| u32::try_from(n.max(0)).ok());
        let room = self.room_for(most);
        self.sequence_walk(n, room, id, |s, i, acc| {
            let inner = s.raising(raising, |s| s.bind_loop(binds, vec![i], width, env, id))?;
            let x = s.raising(raising, |s| s.value(body, &inner, st))?;
            s.extend(true, acc, x, id)
        })
    }

    /// Stops where one of `sets`, the domains of `binds`, has no member
    fn nonempty_bounds(
        &mut self,
        binds: &'a [Bind],
        sets: &[CoreVal],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<()> {
        const WHY: &str = "a possibly empty multi-bound lazy function loses its arity";
        for (b, set) in binds.iter().zip(sets) {
            if self.form(st, &b.set, env) == SetClass::Lazy(LazyForm::Subset) {
                continue;
            }
            let empty = self.is_empty_set(set, id)?;
            if static_bool(&empty) == Some(true) {
                return unsupported(DeclineRule::LazyValue, WHY);
            }
            let some = self.not(empty);
            self.trap_unless(some, TrapReason::Unsupported, WHY, id)?;
        }
        Ok(())
    }

    /// The sequence of what `entry` gives at each position up to `len`, in order
    fn listed_positions(
        &mut self,
        len: u32,
        id: Option<ExprId>,
        entry: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        if let Some(xs) = self.entries_in_loop(EntryKeys::Positions(len), &entry)? {
            return Ok(xs);
        }
        let mut xs = Vec::new();
        for at in 1..=len {
            let at = self.int(at as usize)?;
            xs.push(entry(self, at)?);
        }
        self.make_seq(xs, id)
    }

    /// Whether more than [`COMPUTED`] of the entries at `keys` are no constants
    fn computes_most(
        &mut self,
        keys: &EntryKeys,
        entry: &impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<bool> {
        let found = self.trial(|s| {
            let mut computed = 0;
            for i in 0..keys.count() {
                let at = match keys {
                    EntryKeys::Positions(_) => s.int(i + 1)?,
                    EntryKeys::Listed(keys) => CoreVal::Static(keys[i].clone()),
                };
                computed += usize::from(matches!(entry(s, at)?, CoreVal::Dynamic(..)));
                if computed > COMPUTED {
                    return Ok(true);
                }
            }
            Ok(false)
        });
        match found {
            Err(Halt::Halted(h)) => Err(Halt::Halted(h)),
            // the entries written out fail or decline where this one does
            found => Ok(found.unwrap_or(false)),
        }
    }

    /// The function of what `entry` gives at each of `keys`, its body run in a loop. None for a
    /// short one, or one whose entries are mostly known now: written out, they keep what is
    /// known of each. None also where the entries have no common form, or where the one body
    /// stops without an answer as an entry written out may not: one that overflows an integer
    /// does so either way
    fn entries_in_loop(
        &mut self,
        keys: EntryKeys,
        entry: &impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<Option<CoreVal>> {
        let written = match self.written {
            Written::Apart => return Ok(None),
            Written::Copied => WRITTEN,
            Written::Once | Written::Shallow => COMPUTED,
        };
        self.copies |= (COMPUTED + 1..=written).contains(&keys.count());
        if keys.count() <= written || !self.computes_most(&keys, entry)? {
            return Ok(None);
        }
        let domain = match &keys {
            EntryKeys::Positions(len) => Domain::Interval {
                lo: self.int(1)?,
                hi: self.int(*len as usize)?,
            },
            EntryKeys::Listed(keys) => Domain::Set(
                self.op(self.tree.set(keys.clone()), None)
                    .map(CoreVal::Static)?,
            ),
        };
        let (bound, at) = self.bound(domain);
        let form = self.trial(|s| {
            let first = s.b.sites().len();
            let v = s.looped(|s| entry(s, at.clone()))?;
            let elem = sorts::of(&v);
            let trapped = s.b.sites()[first..].iter().any(|site| {
                matches!(site.cause, SiteCause::Trap { .. }) && !s.overflows.contains(&site.id)
            });
            let fits = !sorts::has_dynamic(&elem) && !trapped;
            Ok(fits.then(|| (elem, s.shape(&v))))
        });
        let (elem, shape) = match form {
            Err(Halt::Halted(h)) => return Err(Halt::Halted(h)),
            Ok(None) | Err(_) => return Ok(None),
            Ok(Some(form)) => form,
        };
        let body = self.looped(|s| s.block(|s| entry(s, at.clone())))?;
        let shape = self.entries_shape(&keys, shape);
        let plan = FoldPlan::Entries {
            elem,
            at: bound.elem,
            keys,
        };
        self.walks_keys = true;
        let sort = plan.sort();
        let acc = self.temp(sort.clone(), shape);
        self.b.push(Stmt::Fold { acc, plan, body });
        Ok(Some(CoreVal::Dynamic(acc, sort)))
    }

    pub(super) fn function_entries(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        statics: &[CanonValue],
        (width, raising): (TupleWidth, super::super::Raising),
    ) -> R<CoreVal> {
        let id = Some(body.id());
        if let ([bind], [keys]) = (binds, statics)
            && !bind.tuple
            && bind.n == 1
            && let Some(keys) = entry_keys(keys)
        {
            let entry = |s: &mut Self, at| {
                let inner = s.bind_loop(binds, vec![at], width, env, id)?;
                s.raising(raising, |s| s.value(body, &inner, st))
            };
            if let Some(f) = self.entries_in_loop(keys, &entry)? {
                return Ok(f);
            }
        }
        let mut keyed: Vec<(CanonValue, CoreVal)> = Vec::new();
        let base = self.entries;
        let mut largest = base;
        for ctx in self.contexts(statics)? {
            let benv = self.raising(raising, |s| s.bind_walked(binds, &ctx, width, env, id))?;
            let key = match <[CanonValue; 1]>::try_from(ctx) {
                Ok([k]) => k,
                // several bounds key the function by the tuple of their members
                Err(ks) => self.op(self.tree.seq(ks), id)?,
            };
            // Sibling keys do not receive one another's results as operands.
            self.entries = base;
            let v = self.raising(raising, |s| s.value(body, &benv, st))?;
            largest.join(self.entries);
            keyed.push((key, v));
        }
        self.entries = largest;
        self.make_function(keyed, id)
    }

    /// [`Self::map`] over more contexts than code is written for, none where only a run knows
    /// some value
    fn known_map(
        &mut self,
        (body, binds): (&'a Expr, &'a [Bind]),
        statics: &[CanonValue],
        env: &Env<'a>,
        st: &St,
        (charge, exact): (Option<CardinalityCharge>, bool),
        id: Option<ExprId>,
    ) -> R<Option<Evaluated>> {
        let of = RowBody {
            kind: Collect::Map,
            value: &|s, row| {
                let inner = s.bind_loop(binds, row, TupleWidth::Exact, env, id)?;
                s.value(body, &inner, st)
            },
        };
        self.where_known(|s| {
            let plan = s.materialization(charge, exact, id)?;
            let most = s.rows_before_stop(plan);
            let Rows::Known { kept, failing } = s.known_rows(&of, statics, most, id)? else {
                return Ok(None);
            };
            s.check_appended(plan, |s| s.int(kept.len()), id)?;
            if let Some(row) = failing {
                return s.raise_row(&of, row);
            }
            let sort = sorts::join_all(kept.iter().map(sorts::of_value));
            s.compared(&sort, &sort, id, |s| {
                !s.computed(st, body, &member_frames(binds, env))
            })?;
            let set = s.op(s.tree.set(kept), id)?;
            let listed = charge.map(CardinalityCharge::entries);
            Ok(Some(Evaluated::bounded(CoreVal::Static(set), listed)))
        })
    }

    /// What `f` gives of values known now. Nothing of it is kept where it has none or declines
    fn where_known<T>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<T>>) -> R<Option<T>> {
        let known = self.attempt(|s| match f(s)? {
            Some(known) => Ok(known),
            None => too_large("code for each value only a run knows", None, None),
        });
        match known {
            Err(Halt::Decline(_)) => Ok(None),
            known => known.map(Some),
        }
    }

    /// [`Self::function_entries`] over more keys than code is written for, none where only a run
    /// knows some value
    fn known_entries(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        statics: &[CanonValue],
        (width, raising): (TupleWidth, super::super::Raising),
    ) -> R<Option<CoreVal>> {
        let id = Some(body.id());
        let of = RowBody {
            kind: Collect::Map,
            value: &|s, row| {
                s.raising(raising, |s| {
                    let inner = s.bind_loop(binds, row, width, env, id)?;
                    s.value(body, &inner, st)
                })
            },
        };
        self.where_known(|s| {
            let Rows::Known { kept, failing } = s.known_rows(&of, statics, usize::MAX, id)? else {
                return Ok(None);
            };
            if let Some(row) = failing {
                return s.raise_row(&of, row);
            }
            let keys = (statics.iter())
                .map(|set| s.set_members(set, id))
                .collect::<R<Vec<_>>>()?;
            let rows = s.op(ops::product_rows(keys, kept.len(), "a function's keys"), id)?;
            let mut graph = Vec::with_capacity(kept.len());
            for (row, v) in rows.zip(kept) {
                let key = match <[CanonValue; 1]>::try_from(row) {
                    Ok([key]) => key,
                    Err(row) => s.op(s.tree.seq(row), id)?,
                };
                graph.push((key, v));
            }
            let function = s.op(s.tree.function(graph), id)?;
            Ok(Some(CoreVal::Static(function)))
        })
    }

    /// The entry `body` of a function whole. TLC may leave the function unbuilt, or build it
    /// later, so an error here stops the run instead ([`super::super::Raising::Entry`])
    fn built_entry(&mut self, body: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        self.raising(self.raising.entry(), |s| s.value(body, env, st))
    }

    /// `[x \in S |-> e]` over a set known only at run time. Where the stored forms let the set
    /// hold few keys it is unrolled over every one, in the order TLC sorts and builds them, and
    /// the body runs only at the keys the set holds. Where they let it hold more, a loop over its
    /// members gives the function one entry for each
    fn varying_cons(
        &mut self,
        binds: &'a [Bind],
        domain: CoreVal,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        (width, at): (TupleWidth, ExprId),
    ) -> R<CoreVal> {
        let id = Some(at);
        let shape = self.shape(&domain);
        let elem = self.shapes.elem(shape);
        let member = sorts::elem(&sorts::of(&domain));
        let keys = match &domain {
            CoreVal::Static(listed) => self.set_members(listed, id)?.to_vec(),
            CoreVal::Dynamic(..) => (self.shapes)
                .list(elem, super::super::MAX_UNROLL)
                .unwrap_or_default(),
        };
        let sort = (keys.iter().map(sorts::of_value)).fold(member, |s, k| sorts::join(&s, &k));
        if keys.is_empty() || !comparable(&sort, &sort, self.types) {
            return self.merged_cons(binds, vec![domain], body, env, st, (width, at));
        }
        let keys = self.op(self.tree.set(keys), id)?;
        if self.set_members(&keys, id)?.len() > SLOTS {
            let listed: Rc<[CanonValue]> = self.set_members(&keys, id)?.into();
            let all = u32::try_from(listed.len()).unwrap_or(u32::MAX);
            let most = self.most(&domain).unwrap_or(all).min(all);
            let whole = matches!(domain, CoreVal::Static(_));
            let keys = PutKeys { listed, most };
            let built = self.looped_cons(
                (binds, body),
                vec![domain],
                env,
                st,
                (width, at),
                |s, f, k, v| s.put(f, k, v, (&sort, &keys)),
            )?;
            if whole {
                self.holds_all_keys(&built, &keys.listed);
            }
            return Ok(built);
        }
        let keys = self.set_members(&keys, id)?.to_vec();
        self.charge(keys.len())?;
        let mut present = Vec::with_capacity(keys.len());
        for key in &keys {
            present.push(self.contains(CoreVal::Static(key.clone()), domain.clone(), id)?);
        }
        let mut acc = self.make_seq(Vec::new(), id)?;
        for (key, has) in keys.into_iter().zip(present) {
            let keep = acc.clone();
            acc = self.cond(
                has,
                |s| {
                    let benv = s.raising(s.raising.entry(), |s| {
                        s.bind_walked(binds, std::slice::from_ref(&key), width, env, id)
                    })?;
                    let v = s.built_entry(body, &benv, st)?;
                    s.insert(acc, key, v, &sort)
                },
                |_| Ok(keep),
            )?;
        }
        Ok(acc)
    }

    /// Records that the function `f`, built a key at a time, has every one of `keys`
    fn holds_all_keys(&mut self, f: &CoreVal, keys: &[CanonValue]) {
        let CoreVal::Dynamic(t, Sort::Function { range, .. }) = f else {
            return;
        };
        let range = match self.shape(f) {
            ProvenShapes::DYNAMIC => self.sorted(range),
            shape => match self.shapes.graph(shape) {
                Some(graph) => graph.range,
                None => return,
            },
        };
        let all = (self.shapes).function(keys.to_vec(), vec![range; keys.len()]);
        self.holds(*t, all);
    }

    /// `[x \in S, ... |-> e]` over sets no stored form lists, built whole by one entry for
    /// each context the loop meets. The entries' order does not show: an error in one stops
    /// the run
    fn merged_cons(
        &mut self,
        binds: &'a [Bind],
        sets: Vec<CoreVal>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        (width, at): (TupleWidth, ExprId),
    ) -> R<CoreVal> {
        let id = Some(at);
        if !self.has_arena() {
            return unsupported(
                DeclineRule::LazyValue,
                "a function over a set no stored form lists",
            );
        }
        self.looped_cons((binds, body), sets, env, st, (width, at), |s, f, key, v| {
            s.merged(f, key, v, id)
        })
    }

    /// The function `put` builds from the empty one, with the value of `body` at each context a
    /// loop over `sets` meets
    fn looped_cons(
        &mut self,
        (binds, body): (&'a [Bind], &'a Expr),
        sets: Vec<CoreVal>,
        env: &Env<'a>,
        st: &St,
        (width, at): (TupleWidth, ExprId),
        put: impl Fn(&mut Self, CoreVal, CoreVal, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let id = Some(at);
        let (plan, members) = self.plan(sets.into_iter().map(Domain::Set).collect());
        let seed = self.make_seq(Vec::new(), id)?;
        self.fold_loop(seed, FoldSource::Members(plan), id, |s, acc| {
            let inner = s.raising(s.raising.entry(), |s| {
                s.bind_loop(binds, members.clone(), width, env, id)
            })?;
            let v = s.built_entry(body, &inner, st)?;
            let key = match members.as_slice() {
                [k] => k.clone(),
                ks => s.make_seq(ks.to_vec(), id)?,
            };
            put(s, acc, key, v)
        })
    }

    /// `f` with `v` at `key`, which it lacks and whose sort is `dom`
    pub(super) fn put(
        &mut self,
        f: CoreVal,
        key: CoreVal,
        v: CoreVal,
        (dom, domain): (&Sort, &PutKeys),
    ) -> R<CoreVal> {
        let (f, v, sort) = self.entry_sorts(f, v, dom)?;
        if sort == Sort::Dynamic {
            return self.merged(f, key, v, None);
        }
        let domain = domain.clone();
        let put = CoreExpr::Put {
            base: f,
            key,
            value: v,
            domain,
        };
        Ok(self.bind(put, sort))
    }

    /// The sort of `f` with `v` at a key of sort `dom`, and both in the forms that sort gives
    /// them: as they are when no function sort holds both
    fn entry_sorts(&mut self, f: CoreVal, v: CoreVal, dom: &Sort) -> R<(CoreVal, CoreVal, Sort)> {
        let entry = sorts::function(dom.clone(), sorts::of(&v));
        let sort = sorts::join(&sorts::of(&f), &entry);
        if !sorts::has_dynamic(&sort) {
            return Ok((f, v, sort));
        }
        if !self.has_arena() {
            return unsupported(
                DeclineRule::VaryingShape,
                "a function whose values have different shapes",
            );
        }
        let Sort::Function { range, .. } = &sort else {
            return Ok((f, v, Sort::Dynamic));
        };
        let (f, v) = (self.convert(f, &sort, None), self.convert(v, range, None));
        Ok((f, v, sort))
    }

    /// `f` with `v` at `key`, whose keys all have the sort `dom`
    pub(super) fn insert(
        &mut self,
        f: CoreVal,
        key: CanonValue,
        v: CoreVal,
        dom: &Sort,
    ) -> R<CoreVal> {
        let (f, v, sort) = self.entry_sorts(f, v, dom)?;
        if sort == Sort::Dynamic {
            return self.merged(f, CoreVal::Static(key), v, None);
        }
        Ok(self.bind(
            CoreExpr::Insert {
                base: f,
                key,
                value: v,
            },
            sort,
        ))
    }

    /// For a pointwise constraint on a function, the lexicographically first
    /// solution uses the first admissible range element at every key. Check the
    /// full normalization cost before skipping any rows of the function set.
    pub(super) fn uniform_choice(
        &mut self,
        bind: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<CanonValue>> {
        let ExprKind::FuncSet(dom, rng) = &bind.set.kind else {
            return Ok(None);
        };
        let ExprKind::Quant(true, keys, test) = &body.kind else {
            return Ok(None);
        };
        let [key] = keys.as_slice() else {
            return Ok(None);
        };
        // The only free input of this test must be f[k]. In particular the
        // predicate cannot relate different keys, fail on a later value, or
        // observe how often we evaluate it.
        let ExprKind::Eq(lhs, rhs) = &test.kind else {
            return Ok(None);
        };
        let ExprKind::Builtin(BuiltinId::Cardinality, args) = &lhs.kind else {
            return Ok(None);
        };
        let [arg] = args.as_slice() else {
            return Ok(None);
        };
        let ExprKind::App(f, index) = &arg.kind else {
            return Ok(None);
        };
        let [k] = index.as_slice() else {
            return Ok(None);
        };
        if bind.tuple
            || key.tuple
            || !matches!(f.kind, ExprKind::Local(LocalSlot { depth: 1, idx: 0 }))
            || !matches!(k.kind, ExprKind::Local(LocalSlot { depth: 0, idx: 0 }))
            || !matches!(rhs.kind, ExprKind::Lit(Literal::Int(_)))
            || !matches!((&dom.kind, &key.set.kind), (ExprKind::Const(a), ExprKind::Const(b)) if a == b)
            || !self.enumerates_distinct(st, &bind.set, env)
        {
            return Ok(None);
        }
        let ExprKind::Builtin(BuiltinId::Subset, args) = &rng.kind else {
            return Ok(None);
        };
        let [base] = args.as_slice() else {
            return Ok(None);
        };
        if !matches!(base.kind, ExprKind::Const(_)) {
            return Ok(None);
        };
        let id = Some(bind.set.id());
        let CoreVal::Static(domain) = self.value(dom, env, st)? else {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "a pointwise choice with a dynamic domain",
            );
        };
        let keys = self.set_members(&domain, id)?;
        if keys.is_empty() {
            return self.op(self.tree.seq(Vec::new()), id).map(Some);
        }
        let CoreVal::Static(base) = self.value(base, env, st)? else {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "a pointwise choice with a dynamic range",
            );
        };
        let width = self.set_members(&base, id)?.len();
        let count = width
            .checked_mul(keys.len())
            .and_then(|bits| u32::try_from(bits).ok())
            .and_then(|bits| 1u64.checked_shl(bits));
        self.check_listed(count.unwrap_or(u64::MAX), id)?;
        let range = self.static_power(&base, id)?;
        for value in self.set_members(&range, id)? {
            let graph = keys.iter().map(|k| (k.clone(), value.clone())).collect();
            let candidate = self.op(self.tree.function(graph), id)?;
            let at = self.bind_context(
                std::slice::from_ref(bind),
                std::slice::from_ref(&candidate),
                env,
                id,
            )?;
            let holds = self.truth(body, &at, st, "a CHOOSE predicate")?;
            match static_bool(&holds) {
                Some(true) => return Ok(Some(candidate)),
                Some(false) => {}
                None => {
                    return unsupported(DeclineRule::RuntimeOperand, "a dynamic pointwise choice");
                }
            }
        }
        self.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id)
    }

    /// The error of a function TLC cannot convert among the members `xs` of a set it sorts, which
    /// compares it with another member. Only a model value that is the receiver does not ask it
    fn member_converted(&mut self, xs: &'a [Expr], env: &Env<'a>, st: &St) -> R<()> {
        if !self.all_raise_eval_alone(xs, env, st)? {
            return Ok(());
        }
        let mut compared = Vec::with_capacity(xs.len());
        for x in xs {
            let known = self.or_declined(|s| s.value(x, env, st))?;
            compared.push(known.map(|v| may_be_model(&v)));
        }
        // each member after the first is compared with one before it, as the receiver
        let later = compared
            .iter()
            .skip(1)
            .position(Option::is_none)
            .map(|i| i + 1);
        let first = matches!(compared.as_slice(), [None, Some(false), ..]).then_some(0);
        if let Some(i) = later.or(first) {
            self.value_by(&xs[i], env, st, Demand::Normalized)?;
        }
        Ok(())
    }

    /// A set of functions `[d -> r]`, evaluating domain and range once in order
    pub(super) fn func_set(
        &mut self,
        [d, r]: [&'a Expr; 2],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        listing: (Demand, bool),
    ) -> R<CoreVal> {
        self.func_set_of([(d, env), (r, env)], id, st, listing)
    }

    /// [`Self::func_set`] of operands read in frames of their own. Where no one value stands for
    /// what an operand may be, each set an `IF` or a `CASE` there chooses gives its own
    fn func_set_of(
        &mut self,
        [d, r]: [(&'a Expr, &Env<'a>); 2],
        id: Option<ExprId>,
        st: &St,
        listing: (Demand, bool),
    ) -> R<CoreVal> {
        let pure = [d, r]
            .iter()
            .all(|(e, _)| !self.facts.effects.at(e.id()).any());
        let choice = |s: &mut Self, (e, env): (&'a Expr, &Env<'a>)| {
            let (e, env) = s.unwrap_set_tracked(st, e, env).filter(|_| pure)?;
            Choice::of(e, env)
        };
        let (of_d, of_r) = (choice(self, d), choice(self, r));
        if of_d.is_none() && of_r.is_none() {
            return self.whole_func_set([d, r], id, st, listing);
        }
        let whole = self.or_declined(|s| s.whole_func_set([d, r], id, st, listing))?;
        match (whole, of_d, of_r) {
            (Some(whole), _, _) => Ok(whole),
            (None, Some(choice), _) => self.chosen(&choice, st, &|s, set| {
                s.func_set_of([set, r], id, st, listing)
            }),
            (None, None, Some(choice)) => {
                // TLC evaluates the domain before the range's tests
                self.value(d.0, d.1, st)?;
                self.chosen(&choice, st, &|s, set| {
                    s.func_set_of([d, set], id, st, listing)
                })
            }
            (None, None, None) => self.whole_func_set([d, r], id, st, listing),
        }
    }

    /// What `each` makes of the set `choice` picks
    pub(in crate::pipeline::specialize) fn chosen(
        &mut self,
        choice: &Choice<'a>,
        st: &St,
        each: &OfChosen<'_, 'a>,
    ) -> R<CoreVal> {
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, st, choice.what())?;
                self.cond(
                    test,
                    |s| each(s, (set, &choice.env)),
                    |s| s.chosen(&rest, st, each),
                )
            }
            Arm::Other(set) => each(self, (set, &choice.env)),
            Arm::None(case) => self.no_case(case),
        }
    }

    /// `[d -> r]` where no one value holds the members of `d`, which TLC sorts to list the set.
    /// It asks both whether they are empty first
    fn loose_func_set(
        &mut self,
        [(d, d_env), (r, r_env)]: [(&'a Expr, &Env<'a>); 2],
        id: Option<ExprId>,
        st: &St,
        demand: Demand,
    ) -> R<Option<CoreVal>> {
        if !demand.lists() {
            return Ok(None);
        }
        let Some(dom) = (self.loose_members(d, d_env, st)?).filter(|set| !set.is_empty()) else {
            return Ok(None);
        };
        if self.listed_loosely(dom, Asked::Empty, id)?.is_none() {
            return Ok(None);
        }
        let rng = self.value_by(r, r_env, st, demand.of_operand())?;
        let CoreVal::Static(rng) = &rng else {
            return Ok(None);
        };
        match members(rng).as_deref() {
            Some([]) => self
                .op(self.tree.set(Vec::new()), id)
                .map(|set| Some(CoreVal::Static(set))),
            Some(_) => {
                if let Some(dom) = self.loose_members(d, d_env, st)?
                    && let Some(dom) = self.listed_loosely(dom, Asked::Each, id)?
                {
                    self.sorted_together(&dom, id)?;
                }
                Ok(None)
            }
            None => self
                .enumerable(CoreVal::Static(rng.clone()), id)
                .map(|_| None),
        }
    }

    /// `Cardinality([d -> {v}])` where no one value holds the members of `d`, or TLC may fail to
    /// sort them: TLC asks whether `d` is empty and counts a range of one member, listing no
    /// function
    pub(in crate::pipeline::specialize) fn one_function(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<CoreVal>> {
        let ExprKind::FuncSet(d, r) = &set.kind else {
            return Ok(None);
        };
        if self.facts.effects.at(set.id()).any() {
            return Ok(None);
        }
        let held = self.probe(|s| {
            // a domain TLC always sorts has no need of this, and one it fails to make fails first
            let held = match s.value(d, env, st) {
                Err(Halt::Decline(_)) => false,
                Ok(dom) if s.always_a_set(&dom) && !s.always_sorted(&dom) => true,
                Ok(_) | Err(Halt::Fails(_)) => return Ok(Trial::Proof(None)),
                Err(h @ Halt::Halted(_)) => return Err(h),
            };
            match s.value_by(r, env, st, Demand::Normalized) {
                Ok(CoreVal::Static(rng)) => {
                    let lone = members(&rng).is_some_and(|xs| xs.len() == 1);
                    Ok(Trial::Proof(lone.then_some(held)))
                }
                Ok(CoreVal::Dynamic(..)) | Err(Halt::Fails(_) | Halt::Decline(_)) => {
                    Ok(Trial::Proof(None))
                }
                Err(h @ Halt::Halted(_)) => Err(h),
            }
        })?;
        match held {
            None => return Ok(None),
            Some(true) => {
                self.value(d, env, st)?;
                return self.int(1).map(Some);
            }
            Some(false) => {}
        }
        let Some(dom) = (self.loose_members(d, env, st)?).filter(|set| !set.is_empty()) else {
            return Ok(None);
        };
        match self.listed_loosely(dom, Asked::Empty, Some(set.id()))? {
            Some(_) => self.int(1).map(Some),
            None => Ok(None),
        }
    }

    fn whole_func_set(
        &mut self,
        [(d, d_env), (r, r_env)]: [(&'a Expr, &Env<'a>); 2],
        id: Option<ExprId>,
        st: &St,
        (demand, normalize): (Demand, bool),
    ) -> R<CoreVal> {
        if demand.is_evaluated() {
            self.value_by(d, d_env, st, Demand::Evaluated)?;
            self.value_by(r, r_env, st, Demand::Evaluated)?;
            return self.discarded_set(id);
        }
        self.evaluated_first(&[(d, d_env), (r, r_env)], st, demand)?;
        let dom = match self.or_declined(|s| s.value_by(d, d_env, st, demand.of_walked()))? {
            Some(dom) => dom,
            None => {
                if let Some(none) = self.loose_func_set([(d, d_env), (r, r_env)], id, st, demand)? {
                    return Ok(none);
                }
                self.value_by(d, d_env, st, demand.of_walked())?
            }
        };
        let dom_static_empty = matches!(
            &dom,
            CoreVal::Static(dc) if matches!(dc.node(), Node::Set(xs) if xs.is_empty())
        );
        let dom_static_nonempty = matches!(
            &dom,
            CoreVal::Static(dc) if matches!(dc.node(), Node::Set(xs) if !xs.is_empty())
        );
        let rng_demand = match (dom_static_empty, dom_static_nonempty) {
            (true, _) => Demand::Evaluated,
            (false, true) => demand.of_operand(),
            (false, false) => Demand::Value,
        };
        let rng = self.value_by(r, r_env, st, rng_demand)?;
        let dom_is_set = self.is_set(&dom, id)?;
        self.kept_at_once(dom_is_set, demand, id)?;
        // TLC's `SetOfFcnsValue` yields `{<<>>}` for an empty domain without enumerating `rng`
        if dom_static_empty {
            return self.only_empty_function(id);
        }
        let listing = (demand, normalize);
        if self.always_sorted(&dom) && self.always_sorted(&rng) {
            return self.listed_func_set([(dom, d, d_env), (rng, r, r_env)], id, st, listing);
        }
        // TLC sorts neither set where one of them is empty
        let no_key = self.tells_empty(&dom, id)?;
        self.cond(
            no_key,
            |s| s.only_empty_function(id),
            |s| {
                let rng_is_set = s.is_set(&rng, id)?;
                s.kept_at_once(rng_is_set, demand, id)?;
                let no_value = s.tells_empty(&rng, id)?;
                s.cond(
                    no_value,
                    |s| s.op(s.tree.set(Vec::new()), id).map(CoreVal::Static),
                    |s| s.listed_func_set([(dom, d, d_env), (rng, r, r_env)], id, st, listing),
                )
            },
        )
    }

    /// The set of the one function of no key
    fn only_empty_function(&mut self, id: Option<ExprId>) -> R<CoreVal> {
        let empty = self.op(self.tree.seq(Vec::new()), id)?;
        self.op(self.tree.set(vec![empty]), id).map(CoreVal::Static)
    }

    /// `[dom -> rng]`, listing the values of both expressions, each read in a frame of its own
    fn listed_func_set(
        &mut self,
        [(dom, d, d_env), (rng, r, r_env)]: [(CoreVal, &'a Expr, &Env<'a>); 2],
        id: Option<ExprId>,
        st: &St,
        (demand, normalize): (Demand, bool),
    ) -> R<CoreVal> {
        let dom = self.enumerable(dom, id)?;
        let dom_empty = self.is_empty_set(&dom, id)?;
        let rng_is_set = self.is_set(&rng, id)?;
        let rng_ok = self.short(false, dom_empty, |_| Ok(rng_is_set.clone()))?;
        self.kept_at_once(rng_ok, demand, id)?;
        if static_bool(&rng_is_set) == Some(false) {
            return self.only_empty_function(id);
        }
        let rng = self.enumerable(rng, id)?;
        if let (CoreVal::Static(dc), CoreVal::Static(rc)) = (&dom, &rng) {
            let keys = self.set_members(dc, id)?.to_vec();
            if normalize
                && self.form(st, d, d_env).reduces() == Some(true)
                && self.form(st, r, r_env).reduces() == Some(true)
            {
                let n = self.set_members(rc, id)?.len() as u64;
                if let Ok(power) = u32::try_from(keys.len())
                    && let Some(count) = n.checked_pow(power)
                {
                    self.check_listed(count, id)?;
                }
            }
            let range = self.factor(rc.clone(), r, r_env, st);
            let choices = vec![range; keys.len()];
            return self
                .build_static_product(keys, choices, "a set of functions", id)
                .map(CoreVal::Static);
        }
        const FUNC_SET_CASES: usize = 32;
        // both are sets by now, and comparing one with a value of another kind fails
        let sets = |vs: Option<Vec<CanonValue>>| {
            vs.map(|vs| vs.into_iter().filter(is_set).collect::<Vec<_>>())
        };
        let ds = match &dom {
            CoreVal::Static(c) => Some(vec![c.clone()]),
            CoreVal::Dynamic(..) => {
                let shape = self.shape(&dom);
                sets(self.shapes.list(shape, FUNC_SET_CASES))
            }
        };
        let rs = match &rng {
            CoreVal::Static(c) => Some(vec![c.clone()]),
            CoreVal::Dynamic(..) => {
                let shape = self.shape(&rng);
                sets(self.shapes.list(shape, FUNC_SET_CASES))
            }
        };
        let Some(ds) = ds else {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "a set of functions over a set known only at run time",
            );
        };
        let few = rs.filter(|rs| {
            ds.len()
                .checked_mul(rs.len())
                .is_some_and(|n| n <= FUNC_SET_CASES)
        });
        let Some(rs) = few else {
            let range = self.factor(rng, r, r_env, st);
            return self.func_set_domains(&dom, &range, &ds, id);
        };
        let mut pairs = Vec::with_capacity(ds.len() * rs.len());
        for di in &ds {
            for rj in &rs {
                pairs.push((di.clone(), rj.clone()));
            }
        }
        let range = self.factor(rng, r, r_env, st);
        self.func_set_cases(&dom, &range, &pairs, demand, id)
    }

    /// A set of records `[f1: S1, ...]`, evaluating each field set once in order
    pub(super) fn record_set(
        &mut self,
        fs: &'a [(warpspec_sema::hir::Name, Expr)],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        demand: Demand,
    ) -> R<CoreVal> {
        if demand.is_evaluated() {
            for (_, x) in fs {
                self.value_by(x, env, st, Demand::Evaluated)?;
            }
            return self.discarded_set(id);
        }
        let fields: Vec<_> = fs.iter().map(|(_, x)| (x, env)).collect();
        self.evaluated_first(&fields, st, demand)?;
        let listed = |s: &mut Self| s.listed_record_set(fs, id, env, st, demand);
        match self.or_declined(listed)? {
            Some(set) => Ok(set),
            None => match self.loose_factors(&fields, id, st, demand)? {
                Some(none) => Ok(none),
                None => listed(self),
            },
        }
    }

    fn listed_record_set(
        &mut self,
        fs: &'a [(warpspec_sema::hir::Name, Expr)],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        demand: Demand,
    ) -> R<CoreVal> {
        let factors = self.record_factors(fs, id, env, st, demand)?;
        self.built_product(factors, id)
    }

    /// The field sets of `[f1: S1, ...]` in the order TLC walks them
    pub(in crate::pipeline::specialize) fn record_factors(
        &mut self,
        fs: &'a [(warpspec_sema::hir::Name, Expr)],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        demand: Demand,
    ) -> R<Factored> {
        let field_demand = match fs.len() == 1 {
            true => demand.of_operand(),
            false => Demand::Value,
        };
        let mut raw = Vec::with_capacity(fs.len());
        for (n, x) in fs {
            let name = self.ranked_name(self.input.program.names.text(*n))?;
            let value = self.value_by(x, env, st, field_demand)?;
            raw.push((name, (*n, x, value)));
        }
        // TLC evaluates the expressions as written, then checks the product in name order
        let fields = ranked_fields(raw)?;
        let names: Vec<_> = fields.iter().map(|(_, (n, _, _))| *n).collect();
        if fields.iter().any(|(_, (_, _, v))| !self.always_sorted(v)) {
            let sets = fields
                .iter()
                .map(|(_, (_, x, v))| (v.clone(), *x))
                .collect();
            let join = Join::Record(names.into());
            return self.unsorted_factors(sets, join, (id, demand), env, st);
        }
        let mut vals = Vec::with_capacity(fields.len());
        let mut earlier_empty = self.bool(false);
        for (_, (_, x, value)) in fields.iter() {
            let is_set = self.is_set(value, id)?;
            let ok = self.short(false, earlier_empty.clone(), |_| Ok(is_set.clone()))?;
            self.kept_at_once(ok, demand, id)?;
            if static_bool(&is_set) == Some(false) {
                let empty = self.op(self.tree.set(Vec::new()), id)?;
                return Ok(Factored::Listed(CoreVal::Static(empty)));
            }
            let v = self.enumerable(value.clone(), id)?;
            // TLC's `SetOfRcdsValue` stops enumerating once a field set is empty
            if let CoreVal::Static(c) = &v
                && matches!(c.node(), Node::Set(xs) if xs.is_empty())
            {
                let empty = self.op(self.tree.set(Vec::new()), id)?;
                return Ok(Factored::Listed(CoreVal::Static(empty)));
            }
            earlier_empty = self.short(false, earlier_empty, |s| s.is_empty_set(&v, id))?;
            vals.push(self.factor(v, x, env, st));
        }
        self.factored(vals, Join::Record(names.into()), id)
    }

    /// The factors `sets`, of which TLC may fail to sort some. It fails on one that is no set,
    /// asked in turn up to the first that is empty
    fn unsorted_factors(
        &mut self,
        sets: Vec<(CoreVal, &'a Expr)>,
        join: Join,
        (id, demand): (Option<ExprId>, Demand),
        env: &Env<'a>,
        st: &St,
    ) -> R<Factored> {
        let mut empty = self.bool(false);
        for (set, _) in &sets {
            let ok = self.short(false, empty.clone(), |s| s.is_set(set, id))?;
            self.kept_at_once(ok, demand, id)?;
            empty = self.short(false, empty, |s| s.tells_empty(set, id))?;
        }
        let parts = (sets.into_iter())
            .map(|(set, x)| self.factor(set, x, env, st))
            .collect();
        Ok(Factored::Unsorted { parts, join, empty })
    }

    /// The product or record set of `vals`, listed where it is small and known at compile time
    fn factored(
        &mut self,
        vals: Vec<Factor<CoreVal>>,
        join: Join,
        id: Option<ExprId>,
    ) -> R<Factored> {
        let sets: Vec<CoreVal> = vals.iter().map(|v| v.set().clone()).collect();
        if unrolled_sets(&sets).is_none() {
            return Ok(Factored::Parts(vals, join));
        }
        let set = self.built_product(Factored::Parts(vals, join), id)?;
        Ok(Factored::Listed(set))
    }

    /// The set a product or a record set is, for a use that needs more than a walk of it
    fn built_product(&mut self, factors: Factored, id: Option<ExprId>) -> R<CoreVal> {
        match factors {
            Factored::Listed(set) => Ok(set),
            Factored::Unsorted { parts, join, empty } => self.cond(
                empty,
                |s| s.op(s.tree.set(Vec::new()), id).map(CoreVal::Static),
                |s| {
                    for part in &parts {
                        s.enumerable(part.set().clone(), id)?;
                    }
                    s.built_product(Factored::Parts(parts, join), id)
                },
            ),
            Factored::Parts(parts, join) => {
                let Some(choices) = parts.iter().map(Factor::constant).collect() else {
                    return self.dynamic_product(parts, &join, id);
                };
                self.static_product(choices, &join, id).map(CoreVal::Static)
            }
        }
    }

    /// A Cartesian product `S1 \X ... \X Sn`, evaluating each factor once in order. TLC asks
    /// each factor whether it is empty before it lists any, which a powerset answers without its
    /// base. So an empty factor after a powerset TLC cannot list still makes the product empty
    pub(super) fn product_set(
        &mut self,
        xs: &'a [Expr],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        demand: Demand,
    ) -> R<CoreVal> {
        let factors: Vec<_> = xs.iter().map(|x| (x, env)).collect();
        self.evaluated_first(&factors, st, demand)?;
        let power = |s: &Self, x: &'a Expr| {
            s.form(st, x, env) == SetClass::Lazy(LazyForm::Subset)
                && !s.facts.effects.at(x.id()).any()
        };
        if demand.tests_empty()
            && let Some((last, powers)) = xs.split_last()
            && !powers.is_empty()
            && powers.iter().all(|x| power(self, x))
            && matches!(
                self.trial(|s| s.listed_product(powers, id, env, st, demand)),
                Err(Halt::Fails(_))
            )
        {
            let last = self.value(last, env, st)?;
            let last = self.enumerable(last, id)?;
            let empty = self.is_empty_set(&last, id)?;
            return self.cond(
                empty,
                |s| s.op(s.tree.set(Vec::new()), id).map(CoreVal::Static),
                |s| s.listed_product(powers, id, env, st, demand),
            );
        }
        let listed = |s: &mut Self| s.listed_product(xs, id, env, st, demand);
        match self.or_declined(listed)? {
            Some(set) => Ok(set),
            None => match self.loose_factors(&factors, id, st, demand)? {
                Some(none) => Ok(none),
                None => listed(self),
            },
        }
    }

    /// The product of `factors` where no one value holds the members of some of them: the empty
    /// set where another factor is empty, as TLC asks each before it lists any. Otherwise
    /// sorting the product compares two members of each factor
    fn loose_factors(
        &mut self,
        factors: &[(&'a Expr, &Env<'a>)],
        id: Option<ExprId>,
        st: &St,
        demand: Demand,
    ) -> R<Option<CoreVal>> {
        let quiet = |s: &Self, e: &Expr| !s.facts.effects.at(e.id()).any();
        if !demand.lists() || !factors.iter().all(|(e, _)| quiet(self, e)) {
            return Ok(None);
        }
        let mut loose = Vec::new();
        let mut untold = Vec::new();
        let mut empty = false;
        for &(e, env) in factors {
            let told = self.probe(|s| {
                Ok(Trial::Proof(match s.listed(e, env, st) {
                    Ok(CoreVal::Static(set)) => members(&set).map(|xs| xs.is_empty()),
                    Ok(CoreVal::Dynamic(..)) | Err(Halt::Fails(_) | Halt::Decline(_)) => None,
                    Err(h @ Halt::Halted(_)) => return Err(h),
                }))
            })?;
            match told {
                Some(none) => empty |= none,
                None => match (self.loose_members(e, env, st)?).filter(|set| !set.is_empty()) {
                    Some(set) if empty => {
                        self.listed_loosely(set, Asked::Nothing, id)?;
                    }
                    Some(set) if untold.is_empty() => {
                        match self.listed_loosely(set, Asked::Empty, id)? {
                            Some(_) => loose.extend(self.loose_members(e, env, st)?),
                            None => untold.push((e, env)),
                        }
                    }
                    Some(set) => loose.push(set),
                    None => untold.push((e, env)),
                },
            }
        }
        if empty && untold.is_empty() {
            return self
                .op(self.tree.set(Vec::new()), id)
                .map(|set| Some(CoreVal::Static(set)));
        }
        if empty {
            return Ok(None);
        }
        let asked = match demand.lists_whole() {
            true => demand.of_operand(),
            false => Demand::Opened,
        };
        let list = |s: &mut Self, i: usize| {
            let (e, env) = untold[i];
            let set = s.value_by(e, env, st, asked)?;
            s.enumerable(set, id)
        };
        match &untold[..] {
            [] if demand.sorts() => {
                for set in loose {
                    if let Some(xs) = self.listed_loosely(set, Asked::Each, id)? {
                        self.sorted_together(&xs, id)?;
                    }
                }
            }
            [_] if demand.lists_whole() => {
                list(self, 0)?;
            }
            // one TLC lists first may be empty, unless it fails as they all do
            [_, ..] if self.each_raises(untold.len(), list)? => {
                list(self, 0)?;
            }
            [] | [_, ..] => {}
        }
        Ok(None)
    }

    fn listed_product(
        &mut self,
        xs: &'a [Expr],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        demand: Demand,
    ) -> R<CoreVal> {
        if demand.is_evaluated() {
            for x in xs {
                self.value_by(x, env, st, Demand::Evaluated)?;
            }
            return self.discarded_set(id);
        }
        let factors = self.product_factors(xs, id, env, st, demand)?;
        self.built_product(factors, id)
    }

    /// The sets of `S1 \X ... \X Sn` in the order TLC walks them
    pub(in crate::pipeline::specialize) fn product_factors(
        &mut self,
        xs: &'a [Expr],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        demand: Demand,
    ) -> R<Factored> {
        let nested =
            |s: &Self, x: &'a Expr| s.form(st, x, env) == SetClass::Lazy(LazyForm::Product);
        if demand.tests_empty()
            && xs.iter().any(|x| nested(self, x))
            && xs.iter().all(|x| !self.facts.effects.at(x.id()).any())
            && self.empty_product(xs, env, st)?
        {
            let empty = self.op(self.tree.set(Vec::new()), id)?;
            return Ok(Factored::Listed(CoreVal::Static(empty)));
        }
        let mut raw = Vec::with_capacity(xs.len());
        let mut seen_static_empty = false;
        let mut all_earlier_nonempty = true;
        for x in xs {
            let factor_demand = if seen_static_empty {
                Demand::Evaluated
            } else if all_earlier_nonempty && xs.len() > 1 {
                // a factor whose first member is there is listed only if no later one is empty
                demand.of_walked()
            } else if all_earlier_nonempty {
                demand.of_operand()
            } else {
                Demand::Value
            };
            let quiet = !self.facts.effects.at(x.id()).any();
            let v = match self.or_declined(|s| s.value_by(x, env, st, factor_demand))? {
                Some(v) => v,
                None if quiet && demand.lists() && self.opens_fail((x, env), st, id)? => {
                    return self
                        .fails_unless_empty(raw, (x, env), id, st)
                        .map(Factored::Listed);
                }
                None => self.value_by(x, env, st, factor_demand)?,
            };
            if !seen_static_empty {
                match &v {
                    CoreVal::Static(c) if matches!(c.node(), Node::Set(ms) if ms.is_empty()) => {
                        seen_static_empty = true;
                        all_earlier_nonempty = false;
                    }
                    CoreVal::Static(c) if matches!(c.node(), Node::Set(ms) if !ms.is_empty()) => {}
                    CoreVal::Static(_) | CoreVal::Dynamic(..) => {
                        all_earlier_nonempty = false;
                    }
                }
            }
            raw.push(v);
        }
        if raw.iter().any(|v| !self.always_sorted(v)) {
            let sets = raw.into_iter().zip(xs).collect();
            return self.unsorted_factors(sets, Join::Tuple, (id, demand), env, st);
        }
        let mut vals = Vec::with_capacity(raw.len());
        let mut earlier_empty = self.bool(false);
        for (v, x) in raw.into_iter().zip(xs) {
            let is_set = self.is_set(&v, id)?;
            let ok = self.short(false, earlier_empty.clone(), |_| Ok(is_set.clone()))?;
            self.kept_at_once(ok, demand, id)?;
            if static_bool(&is_set) == Some(false) {
                let empty = self.op(self.tree.set(Vec::new()), id)?;
                return Ok(Factored::Listed(CoreVal::Static(empty)));
            }
            let v = self.enumerable(v, id)?;
            // TLC's `SetOfTuplesValue` stops enumerating once a factor is empty
            if let CoreVal::Static(c) = &v
                && matches!(c.node(), Node::Set(xs) if xs.is_empty())
            {
                let empty = self.op(self.tree.set(Vec::new()), id)?;
                return Ok(Factored::Listed(CoreVal::Static(empty)));
            }
            earlier_empty = self.short(false, earlier_empty, |s| s.is_empty_set(&v, id))?;
            vals.push(self.factor(v, x, env, st));
        }
        self.factored(vals, Join::Tuple, id)
    }

    /// The listing of a product or a record set whose parts are known at compile time
    fn static_product(
        &mut self,
        choices: Vec<Factor<CanonValue>>,
        join: &Join,
        id: Option<ExprId>,
    ) -> R<CanonValue> {
        match join {
            Join::Tuple => {
                let Ok(n) = i32::try_from(choices.len()) else {
                    return unsupported(
                        DeclineRule::LoweringCapacityLimit,
                        "a product of more sets than 32-bit indices",
                    );
                };
                let keys = (1..=n).map(|i| self.tree.int(i)).collect();
                self.build_static_product(keys, choices, "a product of sets", id)
            }
            Join::Record(names) => {
                let keys = names.iter().map(|n| self.string(*n)).collect::<R<_>>()?;
                self.build_static_product(keys, choices, "a set of records", id)
            }
            Join::Function(keys) => {
                self.build_static_product(keys.to_vec(), choices, "a set of functions", id)
            }
        }
    }

    /// Whether TLC fails opening the set `e`, whatever the state
    fn opens_fail(
        &mut self,
        (e, env): (&'a Expr, &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<bool> {
        self.each_raises(1, |s, _| {
            let set = s.value_by(e, env, st, Demand::Opened)?;
            s.enumerable(set, id)
        })
    }

    /// A product TLC fails to list on the factor `e`, which it opens once none of the sets
    /// `earlier` is empty
    fn fails_unless_empty(
        &mut self,
        earlier: Vec<CoreVal>,
        (e, env): (&'a Expr, &Env<'a>),
        id: Option<ExprId>,
        st: &St,
    ) -> R<CoreVal> {
        for set in &earlier {
            let shape = self.shape(set);
            if self.holds_sets(shape) != Some(true) {
                return unsupported(
                    DeclineRule::OperandSort,
                    "a product whose factors may be no sets",
                );
            }
        }
        let mut empty = self.bool(false);
        for set in &earlier {
            empty = self.short(false, empty, |s| s.is_empty_set(set, id))?;
        }
        self.cond(
            empty,
            |s| s.op(s.tree.set(Vec::new()), id).map(CoreVal::Static),
            |s| {
                let set = s.value_by(e, env, st, Demand::Opened)?;
                s.enumerable(set, id)
            },
        )
    }

    /// Lists a static function, record or Cartesian product set over `keys` and `choices`
    fn build_static_product(
        &mut self,
        keys: Vec<CanonValue>,
        choices: Vec<Factor<CanonValue>>,
        what: &'static str,
        id: Option<ExprId>,
    ) -> R<CanonValue> {
        let factors = choices
            .iter()
            .map(|choice| self.set_members(choice.set(), id))
            .collect::<R<Vec<_>>>()?;
        let sizes = factors.iter().map(|xs| u64::try_from(xs.len()).ok());
        self.charge_product(choices.iter().zip(sizes), id)?;
        let rows = ops::product_rows(factors, self.max_listed(), what);
        let rows = self.op(rows, id)?;
        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let graph = keys.iter().cloned().zip(row).collect();
            out.push(self.op(self.tree.function(graph), id)?);
        }
        self.op(self.tree.set(out), id)
    }

    /// Builds a Cartesian product or record set whose factors include a dynamic set
    fn dynamic_product(
        &mut self,
        vals: Vec<Factor<CoreVal>>,
        join: &Join,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let sizes: Vec<_> = vals
            .iter()
            .map(|factor| self.most(factor.set()).map(u64::from))
            .collect();
        self.charge_product(vals.iter().zip(sizes), id)?;
        let domains = vals.into_iter().map(|v| Domain::Set(v.into_set()));
        let (plan, members) = self.plan(domains.collect());
        let body = self.looped(|s| {
            s.block(|s| {
                let v = s.join(members, join, id)?;
                Ok(match s.needs_arena(&[&v]) {
                    true => s.whole(v, id),
                    false => v,
                })
            })
        })?;
        let elem = match &body.end {
            End::Yield(v) if varies(v) => Sort::Dynamic,
            End::Yield(v) => self.member_sort(std::slice::from_ref(v), id)?,
            // no member, or an error in the first
            End::Raise(_) => Sort::Bottom,
            End::If { .. } => {
                return unsupported(
                    DeclineRule::UnprovenOperation,
                    "a product set without a returning body",
                );
            }
        };
        self.produce(
            SetSource::Comprehension {
                kind: Collect::Map,
                plan,
                body,
            },
            sorts::set(elem),
            id,
        )
    }

    /// Case-splits `[dom -> range]` over the sets `ds` its domain may be, each a product of the
    /// members the range has in the run, trapping where the domain is none of them
    fn func_set_domains(
        &mut self,
        dom: &CoreVal,
        range: &Factor<CoreVal>,
        ds: &[CanonValue],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some((di, rest)) = ds.split_first() else {
            let site = self.trap(
                TrapReason::OutsideUniverse,
                "a function set's domain lies outside its inferred shape".into(),
                id,
            );
            return Err(Halt::Fails(Fails::Raise(site)));
        };
        let hit = self.eq(dom.clone(), CoreVal::Static(di.clone()), id)?;
        self.cond(
            hit,
            |s| {
                let keys = s.set_members(di, id)?.to_vec();
                if keys.is_empty() {
                    let empty = s.op(s.tree.seq(Vec::new()), id)?;
                    return s.op(s.tree.set(vec![empty]), id).map(CoreVal::Static);
                }
                let choices = vec![range.clone(); keys.len()];
                s.dynamic_product(choices, &Join::Function(keys.into()), id)
            },
            |s| s.func_set_domains(dom, range, rest, id),
        )
    }

    /// Case-splits `[dom -> rng]` over the finite sets inferred for its dynamic operand(s),
    /// trapping if a run-time value lies outside the inferred shape
    fn func_set_cases(
        &mut self,
        dom: &CoreVal,
        range: &Factor<CoreVal>,
        pairs: &[(CanonValue, CanonValue)],
        demand: Demand,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(((di, rj), rest)) = pairs.split_first() else {
            let site = self.trap(
                TrapReason::OutsideUniverse,
                "a function set operand lies outside its inferred shape".into(),
                id,
            );
            return Err(Halt::Fails(Fails::Raise(site)));
        };
        let rng = range.set();
        let hit = match (dom, rng) {
            (CoreVal::Dynamic(..), CoreVal::Static(_)) => {
                self.eq(dom.clone(), CoreVal::Static(di.clone()), id)?
            }
            (CoreVal::Static(_), CoreVal::Dynamic(..)) => {
                self.eq(rng.clone(), CoreVal::Static(rj.clone()), id)?
            }
            (CoreVal::Dynamic(..), CoreVal::Dynamic(..)) => {
                let d_ok = self.eq(dom.clone(), CoreVal::Static(di.clone()), id)?;
                self.short(true, d_ok, |s| {
                    s.eq(rng.clone(), CoreVal::Static(rj.clone()), id)
                })?
            }
            (CoreVal::Static(_), CoreVal::Static(_)) => self.bool(true),
        };
        self.cond(
            hit,
            |s| {
                let Node::Set(keys) = di.node() else {
                    return s.not_at_once(demand, id);
                };
                if keys.is_empty() {
                    let empty_fn = s.op(s.tree.seq(Vec::new()), id)?;
                    return s.op(s.tree.set(vec![empty_fn]), id).map(CoreVal::Static);
                }
                if !is_set(rj) {
                    return s.not_at_once(demand, id);
                }
                let keys = keys.to_vec();
                let choices = vec![range.known_as(rj.clone()); keys.len()];
                s.build_static_product(keys, choices, "a set of functions", id)
                    .map(CoreVal::Static)
            },
            |s| s.func_set_cases(dom, range, rest, demand, id),
        )
    }
}

/// The members of the set `keys` as the keys a loop visits, none where it cannot
fn entry_keys(keys: &CanonValue) -> Option<EntryKeys> {
    let Node::Set(xs) = keys.node() else {
        return None;
    };
    let positions = (1..)
        .zip(xs)
        .all(|(at, x)| matches!(x.node(), Node::Int(i) if i == at));
    if positions {
        return u32::try_from(xs.len()).ok().map(EntryKeys::Positions);
    }
    let listed = xs.iter().all(|x| matches!(x.node(), Node::Int(_)))
        || xs.iter().all(|x| matches!(x.node(), Node::Model(_)));
    listed.then(|| EntryKeys::Listed(xs.to_vec()))
}

/// The record field `name` as the key it is
pub(super) fn ranked(tree: &Tree, name: &str) -> Result<CanonValue, OpError> {
    match tree.names().get(name) {
        Some(name) => Ok(tree.str(name)?),
        None => Err(Decline::NameOrder(format!("the field {name:?} has no rank")).into()),
    }
}

pub(super) fn module_set(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Builtin(
            BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings | BuiltinId::Seq,
            _
        )
    )
}

/// The values of `vs` when every one is known at compile time
pub(in crate::pipeline::specialize) fn all_static(vs: &[CoreVal]) -> Option<Vec<CanonValue>> {
    vs.iter()
        .map(|v| match v {
            CoreVal::Static(c) => Some(c.clone()),
            CoreVal::Dynamic(..) => None,
        })
        .collect()
}

/// The set a bound ranges over when its members are known at compile time
pub(super) fn static_domain(walk: &BoundWalk) -> Option<CanonValue> {
    match walk {
        BoundWalk::Each(Domain::Set(CoreVal::Static(set))) => Some(set.clone()),
        BoundWalk::Each(Domain::Set(CoreVal::Dynamic(..)) | Domain::Interval { .. })
        | BoundWalk::Joined(..) => None,
    }
}

/// The sets of the bounds `domains` when the members of every one are known at compile time
pub(in crate::pipeline::specialize) fn static_domains(
    domains: &[BoundWalk],
) -> Option<Vec<CanonValue>> {
    domains.iter().map(static_domain).collect()
}
