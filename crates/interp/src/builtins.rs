//! The standard modules' operators, evaluated natively as TLC's Java does

use warpspec_abi::effect_gate::EffectEvent;
use warpspec_abi::finalization::{SlotWriter, narrow_stat_u64};
use warpspec_sema::builtin::{GetKey, Replay};
use warpspec_sema::evaluation::{JavaOperator, OperatorSource, undefined_operator};
use warpspec_tlc_value::LazySet;
use warpspec_tlc_value::bags;
use warpspec_tlc_value::draw::DrawCall;
use warpspec_tlc_value::order::Order;
use warpspec_tlc_value::stdlib::ModelUpdate;
use warpspec_tlc_value::{RecordForm, fun_sorted};
use warpspec_value::integer::Division;

use crate::check::POSSIBLE_REGISTER;
use crate::diagnostic::ValueSource;
use crate::error::{Fault, R, WalkFault};
use crate::eval::{
    Binding, Closure, Ctx, Deferral, Effects, Elements, Env, Machine, Members, Register, lookup,
    undefined_java_operand,
};
use crate::execution::Context;
use crate::value::Atom;
use crate::value::{
    self, Dom, Items, Lazy, Origin, Value, is_empty_reducible, is_reducible, is_unlisted,
};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative, LocalSlot};

/// The most register copies `TLCGet("all:named")` builds, a copy of each named register for
/// each worker
const MAX_NAMED_COPIES: u64 = 1 << 20;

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
fn cast_int(v: &Value, method: impl FnOnce() -> String) -> R<i64> {
    match v {
        Value::Int(i) => Ok(*i),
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

use warpspec_tlc_value::tlc_enumerable;

/// SubSeq's first argument: a string's UTF-16 units, or a sequence's members
enum Chars {
    Str(Vec<u16>),
    Seq(Items<Value>),
}

impl Machine<'_> {
    fn print_operand(&self, x: &Value) -> R<String> {
        let opaque = x.has_opaque_lazy();
        if opaque {
            let mut filter = false;
            value::visit_lazy_values(x, &mut |l| filter |= matches!(**l, Lazy::Filter(_)));
            if filter {
                return Err(Fault::unsupported(
                    "printing a lazy filter whose TLA+ text is not preserved",
                ));
            }
        }
        // tuple and record members are copied, but a set shares its members.
        // materializing a function while printing affects only the handle the copy holds
        x.with_print_copy(self.budget(), |x, b| match x.to_tla_string(b) {
            Err(Fault::Unsupported(_))
                if !opaque && !self.expired() && self.limits.memory.stopped().is_none() =>
            {
                Ok(x.to_string())
            }
            result => result,
        })
        .map_err(Fault::wrapped)
    }

    /// A sequence parameter of a Java method, including its diagnostic on rejection
    fn sequence_argument(
        &self,
        v: &Value,
        op: &str,
        rejected: impl FnOnce() -> Fault,
    ) -> R<Items<Value>> {
        match self.to_tuple(v)? {
            Some(xs) => Ok(xs),
            // to_tuple has excluded effects in the rejected body. FcnLambdaValue
            // falls back to the expression text if expanding the function fails
            None if matches!(v, Value::LazyFun(_)) => Err(Fault::module(format!(
                "Attempted to apply {op} to a function that is not a sequence"
            ))),
            None => Err(rejected()),
        }
    }

    /// Whether TLC has yet to make its checker or simulator: SpecProcessor is still computing the
    /// constant definitions, or splitting a PROPERTY or Next
    fn before_checker(&self) -> bool {
        self.startup.at.get().is_some() || self.startup.splitting.get()
    }

    /// Field `name` of `TLCGet("config")`, the settings of TLC's breadth-first run: its
    /// mode, deadlock check and workers, and its seed and fingerprint polynomial where the
    /// command line gives them, as TLC picks them at random otherwise. TLC's installation
    /// directory, any other field and the record as a whole are refused, as tier 0 does not
    /// know every field's value
    pub(crate) fn config_field(&self, name: &str) -> R<Value> {
        if self.before_checker() {
            return Err(undefined_get("config"));
        }
        match self.effects() {
            Effects::Run => {}
            Effects::Deferred(at) => {
                return Err(Fault::unsupported(format!(
                    "TLCGet(\"config\") in {}",
                    at.site()
                )));
            }
        }
        self.startup.observed_run_config.set(true);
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
                "mode"
                    if self
                        .search
                        .walk
                        .get()
                        .is_some_and(|w| w.kind == crate::WalkKind::Generate) =>
                {
                    Ok(Value::Str(i.atom("generate")))
                }
                "mode" => Ok(Value::Str(i.atom("simulate"))),
                "depth" if let Some(w) = self.search.walk.get() => {
                    // TLC's Simulator reports Integer.MAX_VALUE (unbounded depth) as -1
                    let depth = if w.depth >= i32::MAX as u64 {
                        -1
                    } else {
                        narrow_stat_u64(w.depth)
                    };
                    Ok(Value::Int(depth))
                }
                "traces" if let Some(w) = self.search.walk.get() => {
                    Ok(Value::Int(i64::from(w.traces as i32)))
                }
                "deadlock" => Ok(Value::Bool(self.prog.check_deadlock)),
                "worker" => Ok(Value::Int(self.prog.tlc_workers.into())),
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
                "worker" => Ok(Value::Int(self.prog.tlc_workers.into())),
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
        let budget = self.budget();
        let mut set = Vec::with_capacity(entries.len());
        for e in entries {
            budget.push(&mut set, self.spec_entry_record(e)?)?;
        }
        Value::set(set, budget, false)
    }

    /// TLC's `RecordValue(Action)` of an action without parameters, `[name |-> ...,
    /// location |-> [...]]`, as `TLCGet("spec")` and `CounterExample` hold it
    pub(crate) fn spec_entry_record(&self, e: &crate::load::SpecEntry) -> R<Value> {
        let i = &self.prog.interner;
        let budget = self.budget();
        // the Java builds both records unnormalized, in these orders
        let loc = Value::insertion_record(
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
        Value::insertion_record(
            vec![
                (i.atom("name"), Value::Str(i.atom(&e.name))),
                (i.atom("location"), loc),
            ],
            budget,
        )
    }

    /// Field `name` of `TLCGet("stats")` in a finalizer: one of the finished search's totals
    pub(crate) fn stats_field(&self, name: &str) -> R<Value> {
        let Some((totals, role)) = self.context().finalizer_totals() else {
            return Err(Fault::unsupported(format!(
                "TLCGet(\"stats\").{name}, a field the interpreter does not report"
            )));
        };
        if let Some(walk) = self.search.walk.get() {
            if name == "traces"
                && let Some(n) = walk.completed
            {
                return Ok(Value::Int(narrow_stat_u64(n)));
            }
            let why = if name == "traces" {
                "TLC counts the behaviors it walked before one failed"
            } else {
                "TLC measures its own behaviors, which warpspec's walks do not reproduce"
            };
            return Err(Fault::unsupported(format!(
                "TLCGet(\"stats\").{name} in {}: {why}",
                role.label()
            )));
        }
        let exact = totals.exact().map_err(|why| {
            Fault::unsupported(format!(
                "TLCGet(\"stats\").{name} in {} after a search without TLC's totals ({why:?})",
                role.label()
            ))
        })?;
        let val = match name {
            "generated" => exact.generated(),
            "distinct" => exact.distinct(),
            "queue" => exact.queue(),
            "diameter" => exact.diameter(),
            "initial" => exact.initial(),
            "duration" => exact.duration(),
            "worker" => 0,
            _ => {
                return Err(Fault::unsupported(format!(
                    "TLCGet(\"stats\").{name}, a field the interpreter does not report"
                )));
            }
        };
        // TLC's AbstractChecker.getStatistics narrows every counter via IntValue.narrowToIntValue
        Ok(Value::Int(narrow_stat_u64(val)))
    }

    /// TLC's `TLCGet("stats")` record in a finalizer, built unnormalized in TLC's
    /// `AbstractChecker.getStatistics` field order
    pub(crate) fn stats_record(&self) -> R<Value> {
        if self.search.walk.get().is_some()
            && let Some((_, role)) = self.context().finalizer_totals()
        {
            return Err(Fault::unsupported(format!(
                "TLCGet(\"stats\") in {}: its field behavior is not known",
                role.label()
            )));
        }
        let Some((totals, role)) = self.context().finalizer_totals() else {
            return Err(Fault::unsupported("TLCGet(\"stats\")"));
        };
        let exact = totals.exact().map_err(|why| {
            Fault::unsupported(format!(
                "TLCGet(\"stats\") in {} after a search without TLC's totals ({why:?})",
                role.label()
            ))
        })?;
        let i = &self.prog.interner;
        let field = |name: &str, n: u64| -> (Atom, Value) {
            (i.atom(name), Value::Int(narrow_stat_u64(n)))
        };
        Value::insertion_record(
            vec![
                field("queue", exact.queue()),
                field("distinct", exact.distinct()),
                field("initial", exact.initial()),
                field("generated", exact.generated()),
                field("diameter", exact.diameter()),
                field("duration", exact.duration()),
                (i.atom("worker"), Value::Int(0)),
            ],
            self.budget(),
        )
    }

    /// Init control overrides both state levels with zero. Otherwise a prime reads
    /// the next state's level, which defaults to `level + 1` unless ENABLED or
    /// composition overrides it. ALIAS reads the trace levels and POSTCONDITION
    /// has no state and reads zero
    fn frame_level(&self, cx: &Ctx) -> u64 {
        if cx.control.reads_zero_level() {
            return 0;
        }
        match &*self.context() {
            Context::Running | Context::Alias(_) if cx.primed => self.next_state_level(),
            Context::Running | Context::Alias(_) => self.level(),
            Context::Postcondition(_) => 0,
        }
    }

    /// Notes the write of `v` to the named register `r`: a finalizer's (ALIAS or POSTCONDITION)
    /// lands on the copies its thread writes, and one the search makes once Init's states were
    /// checked lands only on the worker that took the step
    fn note_named_write(&self, r: &Register, name: &Atom, v: &Value) {
        if let Some((slots, role)) = self.context().finalizer_slots() {
            self.registers
                .post_named
                .borrow_mut()
                .insert(r.clone(), v.clone());
            match slots.writer() {
                SlotWriter::All => {
                    self.registers.post_caller_only.borrow_mut().remove(r);
                }
                SlotWriter::CallerOnly => {
                    self.registers
                        .post_caller_only
                        .borrow_mut()
                        .insert(r.clone(), role);
                }
            }
            return;
        }
        if matches!(&*self.context(), Context::Running) {
            // a later search write supersedes any prior mid-search finalizer write
            self.registers.post_named.borrow_mut().remove(r);
            self.registers.post_caller_only.borrow_mut().remove(r);
            if self.registers.after_init.borrow().is_some() && name.as_str() != POSSIBLE_REGISTER {
                self.registers.named_after_init.set(true);
            }
        }
    }

    /// Worker copies of one named register `r` (`name`), shared by `TLCGet("all:named")` and
    /// `_Possible!_Counts`: a main-thread finalizer write lands on every worker; a failing
    /// worker's finalizer write is racy with multiple workers; otherwise worker 0 holds `values`
    /// and the other `workers - 1` workers hold `idle` (`after_init`, or `values` when the search
    /// stopped before finishing Init)
    pub(crate) fn named_register_copies(
        &self,
        r: &Register,
        name: &Atom,
        require_idle: bool,
        context_label: &str,
    ) -> R<Vec<(Value, u32)>> {
        self.log_shared(|| crate::eval::Shared::Read(None));
        let workers = self.prog.tlc_workers.max(1);
        let caller_only = self.registers.post_caller_only.borrow();
        // the failing worker's thread wrote only its own copy, and which of TLC's
        // workers failed is the race's to decide
        if workers > 1
            && let Some(role) = caller_only.get(r)
        {
            return Err(Fault::unsupported(format!(
                "{context_label}: {writer} wrote {name} on only the copy of the worker that failed, one of TLC's {workers} workers",
                writer = role.writer(),
                name = name.as_str()
            )));
        }
        let post = self.registers.post_named.borrow();
        if let Some(v) = post.get(r) {
            return Ok(vec![(v.clone(), workers)]);
        }
        let regs = self.registers.values.borrow();
        let Some(explorer) = regs.get(r) else {
            return Ok(Vec::new());
        };
        let mut out = vec![(explorer.clone(), 1)];
        if workers > 1 {
            let init = self.registers.after_init.borrow();
            // a search that stopped before Init's states were all checked took no step
            let idle = init.as_ref().unwrap_or(&*regs);
            if let Some(other) = idle.get(r) {
                out.push((other.clone(), workers - 1));
            } else if require_idle {
                return Err(Fault::unsupported(format!(
                    "{context_label}: {name} is set only after Init's states, so it is unset on those of TLC's {workers} workers that took no step, which TLC's tuple holds no value for",
                    name = name.as_str()
                )));
            }
        }
        Ok(out)
    }

    /// `TLCGet("all:named")` in a finalizer (ALIAS or POSTCONDITION): each named register, a
    /// tuple of its value on each of TLC's workers. The ASSUMEs, Init and a finalizer the main
    /// thread runs set them on every worker, one the failing worker runs sets only that worker's,
    /// and `_POSSIBLE`'s counts are told in the schedule where the first worker took every step,
    /// one TLC's workers may run, as the generator reads them. With one worker the search's own
    /// registers are TLC's; with more, any other register the search writes depends on which
    /// worker took the step, so it is refused
    fn all_named(&self, role: crate::execution::FinalizerRole) -> R<Value> {
        self.log_shared(|| crate::eval::Shared::Read(None));
        let context_label = format!("TLCGet(\"all:named\") in {}", role.label());
        let unknown = |why: &str| Fault::unsupported(format!("{context_label}: {why}"));
        let workers = self.prog.tlc_workers.max(1);
        if workers > 1 && self.registers.named_after_init.get() {
            return Err(unknown(&format!(
                "the spec writes a named register as it explores, whose value on each of TLC's {workers} workers depends on which took the step"
            )));
        }
        let budget = self.budget();
        let named: Vec<(Register, Atom)> = {
            let regs = self.registers.values.borrow();
            let post = self.registers.post_named.borrow();
            regs.iter()
                .filter_map(|(r, v)| match r {
                    Register::Named(name) => Some((r, name, v)),
                    Register::Index(_) => None,
                })
                // `_Possible` holds no counts until a predicate was evaluated
                .filter(|(r, name, v)| {
                    name.as_str() != POSSIBLE_REGISTER
                        || post.contains_key(*r)
                        || !matches!(v, Value::Seq(xs, _) if xs.is_empty())
                })
                .map(|(r, name, _)| (r.clone(), name.clone()))
                .collect()
        };
        // a copy of each register for each worker, which a run with TLC's largest worker
        // counts cannot hold, where TLC runs out of memory too
        let copies = u64::try_from(named.len())
            .ok()
            .and_then(|n| n.checked_mul(u64::from(workers)))
            .filter(|&n| n <= MAX_NAMED_COPIES);
        if copies.is_none() {
            return Err(unknown(&format!(
                "it holds a copy of each of the {} named registers for each of TLC's {workers} workers, more than the {MAX_NAMED_COPIES} copies warpspec builds",
                named.len()
            )));
        }
        let mut entries = Vec::with_capacity(named.len());
        for (r, name) in named {
            let worker_copies = self.named_register_copies(&r, &name, true, &context_label)?;
            let mut values = Vec::with_capacity(workers as usize);
            for (v, count) in worker_copies {
                values.extend(std::iter::repeat_n(v, count as usize));
            }
            entries.push((Value::Str(name), Value::tuple(budget.items(values)?)));
        }
        if entries.is_empty() {
            return Ok(Value::empty_seq());
        }
        Value::fun(entries, Dom::Listed, budget)
    }

    /// Field `name` of `TLCGet("spec")`, matching `TLCGetSet.TLCGetStringValue` (`SPEC`).
    /// Without `--coverage`, each entry carries `[name, location]` (no `coverage` field).
    pub(crate) fn spec_field(&self, name: &str) -> R<Value> {
        if self.before_checker() {
            return Err(undefined_get("spec"));
        }
        match self.effects() {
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
            "impliedtemporals",
            "variables",
            "actionconstraints",
            "constraints",
            "impliedactions",
        ];
        let i = &self.prog.interner;
        let mut pairs = Vec::with_capacity(FIELDS.len());
        for &name in FIELDS {
            pairs.push((i.atom(name), self.spec_field(name)?));
        }
        // the Java builds the record unnormalized, in this order
        Value::insertion_record(pairs, self.budget())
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
    /// The operator an argument expression passes to an operator TLC computes in Java
    pub(crate) fn closure_of(&self, a: &'p Expr, env: &Env<'p>) -> R<Closure<'p>> {
        match self.operator_argument(a, env)? {
            Closure::Undefined => Err(undefined_java_operand()),
            c @ (Closure::Global(_) | Closure::Lambda(..) | Closure::Let(..)) => Ok(c),
        }
    }

    /// The operator an argument expression passes, which may be one nothing defines
    pub(crate) fn operator_argument(&self, a: &'p Expr, env: &Env<'p>) -> R<Closure<'p>> {
        match OperatorSource::of(a) {
            Some(OperatorSource::Lambda(l)) => Ok(Closure::Lambda(l, env.clone())),
            Some(OperatorSource::Global(id)) => Ok(Closure::Global(id)),
            Some(OperatorSource::Local(s)) => {
                let (b, frame) = lookup(env, s);
                match b {
                    Binding::Op(c) => Ok(c.clone()),
                    Binding::Let(d, ..) => Ok(Closure::Let(d, frame.clone())),
                    _ => Err(Fault::unsupported("a value passed for an operator")),
                }
            }
            None if undefined_operator(a) => Ok(Closure::Undefined),
            None => match &a.kind {
                ExprKind::Unsupported(why) => Err(Fault::unsupported(why.to_string())),
                _ => Err(Fault::unsupported("an expression passed for an operator")),
            },
        }
    }

    /// Bags.SqSubseteq stops on the first positive difference. BagDiff keeps
    /// all such entries. Both subtract as Java ints and cast only visited counts
    fn bag_difference(&self, left: &Value, right: &Value, subset: bool) -> R<Value> {
        let budget = self.budget();
        let graph = |v: &Value| {
            v.graph(budget)?
                .ok_or_else(|| Value::module_fault(v, "Expected a function with a finite domain"))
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
            let mut n = bags::integer(&count)?;
            for (other, value) in &b {
                budget.tick()?;
                if value::eq(&key, other, budget)? {
                    n = bags::subtract(n, bags::integer(value)?, budget)?;
                    break;
                }
            }
            if n > 0 {
                if subset {
                    return Ok(Value::FALSE);
                }
                budget.push(&mut result, (key, Value::Int(n)))?;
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
                Value::module_fault(bag, "Expected a function with a finite domain")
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
                        *total = self.prog.integers.add(a, b).map(Value::Int)?;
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

    pub(crate) fn java_call(
        &self,
        op: JavaNative,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        taken: crate::java::Taken,
    ) -> R<Value> {
        if op.reach() == crate::java::Reach::Process
            && matches!(
                self.startup.at.get(),
                Some(crate::startup::StartupSite::Substitution(_))
            )
        {
            return Err(Fault::unsupported(format!(
                "{} in a constant substitution that TLC evaluates again at each use",
                op.name()
            )));
        }
        self.java_gated(op, args, env, cx, taken)
    }

    pub(crate) fn builtin(
        &self,
        bi: BuiltinId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        if let BuiltinId::Java(op) = bi {
            return self.java_call(op, args, env, cx, crate::java::Taken::Whole);
        }
        let ev = |i: usize| self.eval(&args[i], env, cx);
        // TLC evaluates Java method arguments left to right before checking their types
        let both = || -> R<(Value, Value)> { Ok((ev(0)?, ev(1)?)) };
        // EvaluatingValue wraps errors from Tool.eval inside TLCGetEval, unlike TLCSet
        let get_key = || ev(0).map_err(Fault::wrapped);
        match (bi.facts().replay(), self.effects()) {
            (_, Effects::Run) | (Replay::Direct | Replay::Native, _) => {}
            (Replay::ReadRegister, Effects::Deferred(Deferral::FixedRegisters)) => {}
            (replay, Effects::Deferred(at)) => {
                // Arguments can fail before the effect. Nested effects remain deferred.
                if matches!(at, Deferral::Verification | Deferral::FixedRegisters) {
                    if replay == Replay::ReadRegister {
                        get_key()?;
                    } else {
                        for arg in args {
                            self.eval(arg, env, cx)?;
                        }
                    }
                }
                return Err(Fault::unsupported(format!("{bi:?} in {}", at.site())));
            }
        }
        let int = |n, op: &dyn Fn() -> String| self.prog.integers.checked(n, op).map(Value::Int);
        let seq_of = |v: &Value, op: &str| {
            self.sequence_argument(v, op, || {
                Value::module_fault(
                    v,
                    format!(
                        "Attempted to apply {op} to {} {v}, which is not a sequence",
                        v.describe()
                    ),
                )
            })
        };
        // `<` and its kin take any values and raise a module `EvalException` on others
        let ints = || -> R<(i64, i64)> {
            let (a, b) = both()?;
            Ok((mod_int(&a)?, mod_int(&b)?))
        };
        // the arithmetic and `..` take `IntValue`s, which Java casts
        let cast = |ret: &str, name: &str| -> R<(i64, i64)> {
            let (a, b) = both()?;
            let m = || int_method(ret, name, 2);
            Ok((cast_int(&a, m)?, cast_int(&b, m)?))
        };
        match bi {
            BuiltinId::BagMethod(check) => {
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
                        self.check_java_operators(bi, [&op], None)?;
                        return self.combine_bags(&values, Some(&op), cx);
                    }
                    BagCheck::Difference | BagCheck::Subset => {
                        return self.bag_difference(
                            &values[0],
                            &values[1],
                            check == BagCheck::Subset,
                        );
                    }
                    // BagToSet reads the converted graph's domain, even for a lazy function
                    BagCheck::Function => return bags::bag_to_set(&values[0], self.budget()),
                    BagCheck::Set | BagCheck::Union => {
                        let set = &values[0];
                        if !tlc_enumerable(set) {
                            return Err(Value::module_fault(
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
            BuiltinId::Plus => {
                let (a, b) = cast("IntValue", "Plus")?;
                self.prog.integers.add(a, b).map(Value::Int)
            }
            BuiltinId::Minus => {
                let (a, b) = cast("IntValue", "Minus")?;
                self.prog.integers.subtract(a, b).map(Value::Int)
            }
            BuiltinId::Times => {
                let (a, b) = cast("IntValue", "Times")?;
                self.prog.integers.multiply(a, b).map(Value::Int)
            }
            BuiltinId::Div => {
                let (a, b) = cast("IntValue", "Divide")?;
                self.prog
                    .integers
                    .divide(Division::Quotient, a, b)
                    .map(Value::Int)
            }
            BuiltinId::Mod => {
                let (a, b) = cast("IntValue", "Mod")?;
                self.prog
                    .integers
                    .divide(Division::Modulo, a, b)
                    .map(Value::Int)
            }
            BuiltinId::Pow => {
                let (a, b) = cast("IntValue", "Expt")?;
                self.prog.integers.power(a, b).map(Value::Int)
            }
            BuiltinId::Lt => ints().map(|(a, b)| Value::Bool(a < b)),
            BuiltinId::Gt => ints().map(|(a, b)| Value::Bool(a > b)),
            BuiltinId::Le => ints().map(|(a, b)| Value::Bool(a <= b)),
            BuiltinId::Ge => ints().map(|(a, b)| Value::Bool(a >= b)),
            BuiltinId::Range => {
                let (a, b) = cast("IntervalValue", "DotDot")?;
                Ok(Value::Lazy(LazySet::new(Lazy::Interval(a, b))))
            }
            BuiltinId::Neg => {
                let a = cast_int(&ev(0)?, || int_method("IntValue", "Neg", 1))?;
                self.prog.integers.negate(a).map(Value::Int)
            }
            BuiltinId::Nat => Ok(Value::Lazy(LazySet::new(Lazy::Nat))),
            BuiltinId::IntSet => Ok(Value::Lazy(LazySet::new(Lazy::Int))),
            // TLC holds Real as a placeholder, which fails as a set in its own words
            BuiltinId::Real => Err(Fault::unsupported(
                "Real, which TLC holds as a placeholder rather than a set",
            )),
            BuiltinId::Strings => Ok(Value::Lazy(LazySet::new(Lazy::Strings))),
            BuiltinId::Any => Ok(Value::Lazy(LazySet::new(Lazy::Any))),
            BuiltinId::Boolean => Ok(Value::set_sorted(Items::small(vec![
                Value::FALSE,
                Value::TRUE,
            ]))),
            BuiltinId::Union | BuiltinId::SetMinus => {
                let a = ev(0)?;
                let b = if let ExprKind::SetEnum(xs) = &args[1].kind
                    && let [elem] = xs.as_slice()
                    && matches!(&a, Value::Set(items) if items.has_model() || items.is_empty())
                {
                    let budget = self.budget();
                    budget.tick()?;
                    let x = self.eval(elem, env, cx)?;
                    let update = if bi == BuiltinId::Union {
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
                if bi == BuiltinId::SetMinus {
                    let source = self.receiver(&args[0], &a, env, cx);
                    return self.builtin_set_minus_vals(a, b, source);
                }
                // TLC's SetEnumValue.cup lists the other side's members with elements(), which
                // sorts an unsorted enumeration and fails where its members do not compare, and
                // otherwise keeps the enumeration's members in the order written
                if value::unsorted_enum(&a).is_some() || value::unsorted_enum(&b).is_some() {
                    return warpspec_tlc_value::stdlib::cup(a, b, self.budget());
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
                        if !value::member(&x, &a, budget)
                            .map_err(budget.on_source(Fault::demote_module))?
                        {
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
            BuiltinId::Intersect => {
                let (a, b) = (ev(0)?, ev(1)?);
                let sources =
                    [(&args[0], &a), (&args[1], &b)].map(|(e, v)| self.receiver(e, v, env, cx));
                self.builtin_intersect_vals(a, b, sources)
            }
            BuiltinId::Subseteq => {
                let (a, b) = (ev(0)?, ev(1)?);
                let sources =
                    [(&args[0], &a), (&args[1], &b)].map(|(e, v)| self.receiver(e, v, env, cx));
                self.builtin_subseteq_vals(&a, &b, sources).map(Value::Bool)
            }
            BuiltinId::Subset => subset_of(ev(0)?),
            BuiltinId::BigUnion => self.big_union(&args[0], env, cx),
            BuiltinId::Domain => self.eval_domain(&args[0], env, cx),
            BuiltinId::Seq => {
                // TLC checks that the base is a set only when an operation inspects it
                Ok(Value::Lazy(LazySet::new(Lazy::Seq(ev(0)?))))
            }
            // TLC's Len, Tail and SubSeq take a string as the sequence of its characters, in
            // Java's UTF-16 units, and the others refuse one
            BuiltinId::Len => match ev(0)? {
                Value::Str(a) => Ok(Value::Int(a.as_str().encode_utf16().count() as i64)),
                v => Ok(Value::Int(seq_of(&v, "Len")?.len() as i64)),
            },
            BuiltinId::Concat => match (ev(0)?, ev(1)?) {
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
            BuiltinId::Append => {
                let (s, x) = both()?;
                let xs = seq_of(&s, "Append")?;
                let x = x.normalized(self.budget())?;
                let n = xs.len().saturating_add(1);
                let appended = xs.iter().cloned().chain(std::iter::once(x));
                Ok(Value::tuple(self.budget().items_from(n, appended)?))
            }
            BuiltinId::Head => {
                let xs = seq_of(&ev(0)?, "Head")?;
                xs.first()
                    .cloned()
                    .ok_or_else(|| Fault::empty_sequence("Head"))
            }
            BuiltinId::Tail => {
                let v = ev(0)?;
                if let Value::Str(a) = &v {
                    let units = self.budget().collect(a.as_str().encode_utf16())?;
                    if units.is_empty() {
                        return Err(Fault::empty_sequence("Tail"));
                    }
                    return self.string(&units[1..]);
                }
                let xs = seq_of(&v, "Tail")?;
                if xs.is_empty() {
                    return Err(Fault::empty_sequence("Tail"));
                }
                Ok(Value::tuple(self.budget().items_of(&xs[1..])?))
            }
            BuiltinId::SubSeq => {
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
                    Value::module_fault(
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
            BuiltinId::SelectSeq => {
                let xs = seq_of(&ev(0)?, "SelectSeq")?;
                let test = self.closure_of(&args[1], env)?;
                self.check_java_operators(bi, [&test], Some(xs.len()))?;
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
                        // `Sequences.SelectSeq` keeps each selected element in a growing
                        // `ValueVec`, which -maxSetSize bounds
                        budget.push(&mut out, x.clone())?;
                        budget.check_set_size(out.len() as u64)?;
                    }
                }
                Ok(Value::tuple(budget.items(out)?))
            }
            BuiltinId::IsFiniteSet => {
                let s = ev(0)?;
                warpspec_tlc_value::stdlib::is_finite_set(&s, self.budget())
                    .map_err(|f| self.leaves_method(f))
                    .map(Value::Bool)
            }
            BuiltinId::Cardinality => {
                let s = ev(0)?;
                warpspec_tlc_value::stdlib::cardinality(&s, self.budget())
                    .map_err(|f| self.leaves_method(f))
            }
            BuiltinId::Print => {
                let (out, v) = (ev(0)?, ev(1)?);
                let out = self
                    .print_operand(&out)
                    .map_err(|f| self.leaves_method(f))?;
                let text = self.print_operand(&v).map_err(|f| self.leaves_method(f))?;
                self.print_line(vec![out, text])?;
                Ok(v)
            }
            BuiltinId::PrintT => {
                let out = ev(0)?;
                let out = self
                    .print_operand(&out)
                    .map_err(|f| self.leaves_method(f))?;
                self.print_line(vec![out])?;
                Ok(Value::TRUE)
            }
            BuiltinId::Assert => {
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
            BuiltinId::TlcGet => match get_key()? {
                // a partial witness cannot reconstruct counters or worker context
                ref key
                    if self.effects() == Effects::Deferred(Deferral::FixedRegisters)
                        && !matches!(Register::of(key), Some(Register::Index(_))) =>
                {
                    Err(Fault::unsupported(
                        "TLCGet of a non-numeric key in compiled witness verification",
                    ))
                }
                // constants and assumptions have no incoming action (TLCGetSet.Action.UNKNOWN)
                Value::Str(s)
                    if s.as_str() == "action"
                        && self.stage.get() == crate::eval::Stage::Startup =>
                {
                    self.spec_entry_record(&crate::java::unnamed_action())
                }
                Value::Str(s) if self.startup.splitting.get() && s.as_str() == "duration" => {
                    Ok(Value::Int(0))
                }
                // SpecProcessor computes the constants and splits Next before TLC has a checker or
                // its own initial predicates, which every other key reads
                Value::Str(s)
                    if self.before_checker()
                        && !matches!(s.as_str(), "level" | "action" | "revision" | "duration")
                        && !s.as_str().starts_with("-D") =>
                {
                    Err(undefined_get(s.as_str()))
                }
                v @ Value::Int(i) if i < 0 => Err(invalid_get_key(&v)),
                // TLC names a register by the string itself, without quotes, when it is unset
                k @ (Value::Int(_) | Value::Str(_)) if let Some(r) = Register::of(&k) => {
                    self.require_register_worker()?;
                    self.log_shared(|| crate::eval::Shared::Read(Some(r.clone())));
                    self.registers
                        .values
                        .borrow()
                        .get(&r)
                        .cloned()
                        .ok_or_else(|| match &k {
                            Value::Str(s) => undefined_get(s.as_str()),
                            k => undefined_get(&k.to_string()),
                        })
                }
                Value::Str(s) if s.as_str() == "level" => {
                    self.log_shared(|| crate::eval::Shared::Level);
                    let level = self.frame_level(cx);
                    int(i64::try_from(level).ok(), &|| {
                        "the value of TLCGet(\"level\")".to_string()
                    })
                }
                Value::Str(s) if s.as_str() == "spec" => self.spec_record(),
                Value::Str(s)
                    if s.as_str() == "stats" && self.context().finalizer_slots().is_some() =>
                {
                    self.stats_record()
                }
                Value::Str(s) if matches!(s.as_str(), "all" | "all:named") => {
                    self.require_register_worker()?;
                    match (s.as_str(), self.context().finalizer_slots()) {
                        ("all:named", Some((_, role))) => self.all_named(role),
                        _ => Err(Fault::unsupported(format!("TLCGet({})", Value::Str(s)))),
                    }
                }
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
                // DFIDModelChecker inherits AbstractChecker's counter sentinels, even in ASSUME
                Value::Str(s)
                    if self.prog.dfid.is_some()
                        && self.search.diameter.get().is_some()
                        && matches!(
                            s.as_str(),
                            "distinct" | "generated" | "queue" | "diameter"
                        ) =>
                {
                    Ok(Value::Int(-1))
                }
                // once the search is done, a finalizer (ALIAS or POSTCONDITION) reads its
                // totals through the schedule's Totals owner, refusing parallel stop races
                Value::Str(s)
                    if !self.prog.simulate_mode
                        && let Some((n, role)) = self.context().finalizer_total(s.as_str()) =>
                {
                    let n = n.map_err(|why| {
                        Fault::unsupported(format!(
                            "TLCGet({s}) in {} after a search without TLC's totals ({why:?})",
                            role.label()
                        ))
                    })?;
                    int(i64::try_from(n).ok(), &|| {
                        format!("the value of TLCGet({s})")
                    })
                }
                // Under --simulate, TLCGlobals.mainChecker is null so TLCGetStringValue catches
                // NPE and throws EvalException(2145) ("TLCGet(k) was undefined.") for distinct,
                // generated, and queue
                Value::Str(s)
                    if self.prog.simulate_mode
                        && matches!(s.as_str(), "distinct" | "generated" | "queue") =>
                {
                    Err(undefined_get(s.as_str()))
                }
                // BFS has a checker during ASSUME, before Init generates or queues any states
                Value::Str(s)
                    if self.stage.get() == crate::eval::Stage::Startup
                        && self.search.diameter.get().is_some()
                        && matches!(s.as_str(), "generated" | "queue") =>
                {
                    Ok(Value::Int(0))
                }
                // TLC's `TLCGet("distinct")` reads `TLCGlobals.mainChecker.getDistinctStatesGenerated()`
                // (`theFPSet.size()`), which is only available during a BFS model check
                Value::Str(s) if s.as_str() == "distinct" => match self.search.distinct.get() {
                    Some(n) => int(i64::try_from(n).ok(), &|| {
                        "the value of TLCGet(\"distinct\")".to_string()
                    }),
                    None => Err(Fault::unsupported("TLCGet(\"distinct\")")),
                },
                // TLC's ConcurrentTLCTrace.getLevelForReporting: 1 once the model checker exists,
                // then max(1, max kept state level)
                Value::Str(s) if s.as_str() == "diameter" => match self.search.diameter.get() {
                    Some(d) => int(i64::try_from(d).ok(), &|| {
                        "the value of TLCGet(\"diameter\")".to_string()
                    }),
                    None => Err(Fault::unsupported(
                        "TLCGet(\"diameter\") outside a breadth-first search",
                    )),
                },
                Value::Str(s) if GetKey::literal(s.as_str()).is_none() => {
                    Err(undefined_get(s.as_str()))
                }
                v @ Value::Str(_) => Err(Fault::unsupported(format!("TLCGet({v})"))),
                v => Err(invalid_get_key(&v)),
            },
            BuiltinId::TlcSet => {
                let (k, v) = both()?;
                match k {
                    // only the breadth-first checker has a queue to pause
                    Value::Str(ref name)
                        if name.as_str() == "pause" && self.prog.dfid.is_some() =>
                    {
                        Ok(Value::TRUE)
                    }
                    Value::Str(ref name) if name.as_str() == "exit" => {
                        if matches!(v, Value::Bool(true)) && !self.before_checker() {
                            use crate::eval::Queue;
                            // DFID inherits AbstractChecker.stop, which always raises
                            if self.prog.dfid.is_some() {
                                return Err(self.dfid_method_error("stop not implemented"));
                            }
                            if self.search.queue.get() == Queue::Absent {
                                return Err(Fault::unsupported(
                                    "TLCSet(\"exit\", TRUE) outside breadth-first search",
                                ));
                            }
                            // ending the search is the run's own effect: a run with no
                            // effects refuses it, and a recorded one keeps it in its ledger
                            self.observe(EffectEvent::RegisterWrite)?;
                            self.search.queue.set(Queue::Finished);
                        }
                        Ok(Value::TRUE)
                    }
                    Value::Int(i) if i < 0 => Err(Fault::module(format!(
                        "The first argument of TLCSet should be a nonnegative integer, but instead it is {i}"
                    ))),
                    // TLC sets the Java system property the key names, which TLCGet("-D...")
                    // then reads, process-wide and across workers; the interpreter reads
                    // only the properties the command line gives
                    Value::Str(ref name) if name.as_str().starts_with("-D") => Err(
                        Fault::unsupported(format!("TLCSet({k}, ..) of a Java system property")),
                    ),
                    // in Init, TLC's main thread sets every worker's register; here one search
                    // stands for them all, as one worker that took every step
                    k if let Some(r) = Register::of(&k) => {
                        // SpecProcessor computes definitions before a checker or simulator
                        // exists. TLCSet skips a named write then, but a numeric write needs
                        // the missing simulator and leaves the definition to run at each use
                        if self.before_checker() {
                            return match r {
                                Register::Named(_) => Ok(Value::TRUE),
                                Register::Index(_) => Err(Fault::eval(
                                    "TLCSet of a numeric register before the checker starts",
                                )),
                            };
                        }
                        self.require_register_worker()?;
                        let v = v.normalized(self.budget())?;
                        self.observe(EffectEvent::RegisterWrite)?;
                        if let Register::Named(name) = &r {
                            self.note_named_write(&r, name, &v);
                        }
                        self.log_shared(|| crate::eval::Shared::Write(r.clone()));
                        self.registers.values.borrow_mut().insert(r, v);
                        self.registers
                            .writes
                            .set(self.registers.writes.get().wrapping_add(1));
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
            BuiltinId::ColonGt => {
                let (k, v) = (ev(0)?, ev(1)?);
                Value::fun(vec![(k, v)], Dom::Listed, self.budget())
            }
            BuiltinId::AtAt => {
                let (f, g) = (ev(0)?, ev(1)?);
                // MethodValue wraps errors inside CombineFcn, not errors evaluating its arguments
                warpspec_tlc_value::stdlib::override_function(&f, &g, self.budget())
                    .inspect_err(|fault| self.raised_here(fault))
            }
            BuiltinId::Permutations => {
                let set = ev(0)?;
                if !tlc_enumerable(&set) {
                    return Err(Value::module_fault(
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
            BuiltinId::SortSeq => {
                let xs = seq_of(&ev(0)?, "SortSeq")?;
                let lt = self.closure_of(&args[1], env)?;
                self.check_java_operators(bi, [&lt], Some(xs.len()))?;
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
            BuiltinId::ToString => {
                let v = ev(0)?;
                Ok(Value::Str(
                    self.prog.interner.atom(&v.to_tla_string(self.budget())?),
                ))
            }
            // EvaluatingValue.eval wraps every throwable from the Java override
            BuiltinId::TlcEval => self.tlc_eval(&args[0], env, cx).map_err(Fault::wrapped),
            // TLC draws anew each time it evaluates the call: once for what it computes at
            // startup, which any draw stands for as TLC seeds at random, and for each state
            // during the search, whose draws would make other states than TLC's
            BuiltinId::RandomElement if self.stage.get() == crate::eval::Stage::Startup => {
                let s = ev(0)?;
                let mut stream = self.random.enumerable.get();
                if self.prog.seed.is_some() {
                    match &s {
                        Value::Set(_)
                            if s.members(self.budget())?
                                .iter()
                                .all(|x| matches!(x, Value::Int(_) | Value::Bool(_))) => {}
                        Value::Lazy(l) if matches!(l.as_ref(), Lazy::Interval(..)) => {}
                        _ => {
                            return Err(Fault::unsupported(
                                "seeded RandomElement requires TLC's enumeration order",
                            ));
                        }
                    }
                }
                let value = self.draw_random(&s, &mut stream)?;
                self.random.enumerable.set(stream);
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
            BuiltinId::JavaTime if self.stage.get() == crate::eval::Stage::Startup => {
                self.startup_clock()
            }
            BuiltinId::JavaTime | BuiltinId::RandomElement => Err(Fault::unsupported(format!(
                "{bi:?}, which TLC computes from the clock or randomness"
            ))),
            BuiltinId::Java(_) => unreachable!("dispatched above"),
            BuiltinId::FoldSet
            | BuiltinId::FoldFunction
            | BuiltinId::FoldSeq
            | BuiltinId::FoldFunctionOnSet
            | BuiltinId::FoldLeft
            | BuiltinId::FoldRight
            | BuiltinId::FoldLeftDomain
            | BuiltinId::FoldRightDomain
            | BuiltinId::Quantify
            | BuiltinId::SelectInSeq
            | BuiltinId::SelectInSubSeq
            | BuiltinId::SelectLastInSeq
            | BuiltinId::SelectLastInSubSeq
            | BuiltinId::RemoveFirstMatch
            | BuiltinId::FoldBag => self.java_method(bi, args, env, cx),
            BuiltinId::DotDiGraph => self.dot_di_graph(args, env, cx),
        }
    }

    /// Draws a member of finite set `s` matching TLC's `RandomElement` domain representation:
    /// `SetOfFcnsValue` lists its domain keys (`Dom::for_random_element`), record and tuple sets
    /// draw component-wise, and other sets enumerate before drawing uniformly
    fn draw_random(
        &self,
        s: &Value,
        stream: &mut warpspec_sema::jvm::EnumerableRandom,
    ) -> R<Value> {
        let budget = self.budget();
        match s {
            Value::Set(_) => {
                let xs = s.members(budget)?;
                if xs.is_empty() {
                    return Err(Fault::unsupported("RandomElement of the empty set"));
                }
                Ok(xs[stream.index(xs.len())].clone())
            }
            Value::Lazy(l) => match l.as_ref() {
                Lazy::Interval(lo, hi) if hi >= lo => {
                    let n = i32::try_from(i128::from(*hi) - i128::from(*lo) + 1).map_err(|_| {
                        Fault::unsupported("RandomElement of an oversized interval")
                    })?;
                    Ok(Value::Int(lo + stream.index(n as usize) as i64))
                }
                Lazy::Interval(..) => Err(Fault::unsupported("RandomElement of the empty set")),
                Lazy::FunSet(d, c) => {
                    let dom = d.members_for_enum(budget)?;
                    let mut kv = budget.vec(dom.len())?;
                    for k in dom.iter() {
                        budget.tick()?;
                        kv.push((k.clone(), self.draw_random(c, stream)?));
                    }
                    fun_sorted(kv, Dom::for_random_element(), budget)
                }
                Lazy::RecSet(fs) => {
                    let mut rec = budget.vec(fs.len())?;
                    for (name, set) in fs.iter() {
                        budget.tick()?;
                        rec.push((name.clone(), self.draw_random(set, stream)?));
                    }
                    rec.sort_by(|a, b| a.0.cmp(&b.0));
                    Ok(Value::Rec(
                        budget.entries(rec, Order::Sorted)?,
                        RecordForm::Record,
                    ))
                }
                Lazy::Product(ss) => {
                    let mut out = budget.vec(ss.len())?;
                    for set in ss.iter() {
                        budget.tick()?;
                        out.push(self.draw_random(set, stream)?);
                    }
                    Ok(Value::tuple(budget.items(out)?))
                }
                _ => {
                    let xs = s.members_for_enum(budget)?;
                    if xs.is_empty() {
                        return Err(Fault::unsupported("RandomElement of the empty set"));
                    }
                    Ok(xs[stream.index(xs.len())].clone())
                }
            },
            _ => Err(Fault::unsupported(format!(
                "RandomElement of {s}, whose draw order is unknown"
            ))),
        }
    }

    /// Builds GraphViz text with `"digraph MyGraph {"`, then each node `n \in G.node` as `{fp64(n)}[label={VL(n)}];`,
    /// then each edge `<<u, v>> \in G.edge` as `{fp64(u)}->{fp64(v)}[label={EL(e)}];`, then `"}"`.
    fn dot_di_graph(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let g = self.eval(&args[0], env, cx)?;
        let vl = self.closure_of(&args[1], env)?;
        let el = self.closure_of(&args[2], env)?;
        self.check_java_operators(BuiltinId::DotDiGraph, [&vl, &el], None)?;
        let budget = self.budget();
        let i = &self.prog.interner;
        let graph = crate::eval::concrete_function(&g, budget)?;
        let Value::Rec(fs, _) = graph.as_ref() else {
            return Err(Fault::eval(format!(
                "DotDiGraph: first argument {g} is not a graph record"
            )));
        };
        // the Java interns each name as it looks the field up, the edges' after the nodes' labels
        let field = |n: &str| {
            let a = i.atom(n);
            fs.iter()
                .find(|(k, _)| *k == a)
                .map(|(_, v)| v)
                .ok_or_else(|| {
                    Fault::eval(format!(
                        "DotDiGraph: graph record {g} must have 'node' and 'edge' fields"
                    ))
                })
        };
        let nodes_val = field("node")?;
        if self.prog.fp.is_none() {
            self.record_choice(crate::eval::Draws::Other);
        }
        let fp64 =
            warpspec_tlc_value::tlc_ext::ValueFp64::new(usize::from(self.prog.fp.unwrap_or(0)))?;
        let nodes = nodes_val.members(budget)?;
        let mut out = String::from("digraph MyGraph {");
        for n in nodes.iter() {
            budget.tick()?;
            let id = fp64.fingerprint(n, budget)?;
            let label = self.apply_closure(&vl, vec![n.clone()], cx)?;
            let piece = format!("{id}[label={label}];");
            budget.reserve_str(&mut out, piece.len())?;
            out.push_str(&piece);
        }
        let edges = field("edge")?.members(budget)?;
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

    /// Literal that Tool.lookup supplies in place of an operator
    fn operator_literal(&self, op: &Closure<'p>) -> Option<Value> {
        let (literal, body) = match op {
            Closure::Global(id) => {
                let d = &self.prog.hir.ops[*id];
                (d.literal_body, &d.body)
            }
            Closure::Let(d, _) => (d.literal_body, &d.body),
            Closure::Lambda(l, _) => (l.literal_body, &l.body),
            Closure::Undefined => return None,
        };
        match JavaOperator::of(literal) {
            JavaOperator::Callable => None,
            JavaOperator::Literal => Some(self.prog.literal_value(body).expect("startup literal")),
        }
    }

    /// A CommunityModules operator TLC overrides with a Java method taking an operator: TLC
    /// evaluates each argument, left to right, then runs the method, which calls the operator
    /// on each element in its own order and stops where it stops. `MethodValue` passes an
    /// `EvalException` the method raises through, and wraps any other error, an operator's
    /// too, in its own message naming the method
    fn java_method(&self, bi: BuiltinId, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let mut vals = Vec::with_capacity(args.len());
        let mut op = None;
        let signature = java_method_signature(bi);
        assert_eq!(args.len(), signature.params.len());
        for (param, a) in signature.params.iter().zip(args) {
            if matches!(param, JavaParam::Operator(_)) {
                op = Some(self.closure_of(a, env)?);
            } else {
                vals.push(self.eval(a, env, cx)?);
            }
        }
        let op = op.expect("every Java override with an operator takes one");
        self.check_java_operators(bi, [&op], None)?;
        self.java_run(bi, &op, vals, cx).map_err(|f| match f {
            Fault::Eval(m) | Fault::Method(m) | Fault::Sourced(m) | Fault::Undefined(m) => {
                java_exception(bi, &m)
            }
            other => other,
        })
    }

    /// Check operator arguments after argument evaluation and before iteration
    pub(crate) fn check_java_operators<const N: usize>(
        &self,
        bi: BuiltinId,
        ops: [&Closure<'p>; N],
        sequence_len: Option<usize>,
    ) -> R<()> {
        let mut ops = ops.into_iter();
        let signature = java_method_signature(bi);
        for param in signature.params {
            let JavaParam::Operator(check) = param else {
                continue;
            };
            let op = ops.next().expect("operator argument for Java parameter");
            if matches!(check, Entry::Nonempty) && sequence_len.expect("sequence argument") == 0 {
                continue;
            }
            let Some(value) = self.operator_literal(op) else {
                continue;
            };
            return Err(match check {
                Entry::Cast => {
                    let class = match value {
                        Value::Int(_) => "IntValue",
                        Value::Str(_) => "StringValue",
                        _ => unreachable!("startup literals are numerals or strings"),
                    };
                    java_exception(
                        bi,
                        &format!("Cannot cast tlc2.value.impl.{class} to tlc2.value.impl.OpValue"),
                    )
                }
                Entry::Sequence | Entry::Nonempty => {
                    arg_error("second", signature.method, "operator", &value)
                }
                Entry::Bag => Value::module_fault(
                    &value,
                    format!(
                        "The first argument of {} should be an operator, but instead it is:\n{value}",
                        signature.method
                    ),
                ),
            });
        }
        assert!(ops.next().is_none());
        Ok(())
    }

    /// The body of the Java method `bi`, on its operator and its other arguments' values
    fn java_run(&self, bi: BuiltinId, op: &Closure<'p>, vals: Vec<Value>, cx: &Ctx) -> R<Value> {
        let budget = self.budget();
        let name = java_name(bi);
        let java_tuple = |v: &Value, which: &str, name: &str| {
            self.sequence_argument(v, name, || arg_error(which, name, "sequence", v))
        };
        match (bi, vals.as_slice()) {
            (BuiltinId::FoldSet, [base, set]) => {
                let xs = java_enumerable(set, name, budget)?;
                let mut acc = base.clone();
                for i in 0..xs.len() {
                    budget.tick()?;
                    let x = xs.get(i, budget)?;
                    acc = self.apply_closure(op, vec![x, acc], cx)?;
                }
                Ok(acc)
            }
            (BuiltinId::FoldFunction | BuiltinId::FoldSeq, [base, fun]) => {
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
            (BuiltinId::FoldFunctionOnSet, [base, fun, set]) => {
                java_function(fun, "third", name)?;
                if !set.is_set() {
                    return Err(arg_error("fourth", name, "set", set));
                }
                let xs = java_enumerable(set, name, budget)?;
                self.fold_function(op, base.clone(), fun, &xs, cx)
            }
            (BuiltinId::FoldLeft | BuiltinId::FoldLeftDomain, [base, seq]) => {
                let xs = java_tuple(seq, "third", name)?;
                let mut acc = base.clone();
                for (i, x) in xs.iter().enumerate() {
                    budget.tick()?;
                    let x = if bi == BuiltinId::FoldLeft {
                        x.clone()
                    } else {
                        index(i)?
                    };
                    acc = self.apply_closure(op, vec![acc, x], cx)?;
                }
                Ok(acc)
            }
            (BuiltinId::FoldRight | BuiltinId::FoldRightDomain, [seq, base]) => {
                let xs = java_tuple(seq, "second", name)?;
                let mut acc = base.clone();
                for (i, x) in xs.iter().enumerate().rev() {
                    budget.tick()?;
                    let x = if bi == BuiltinId::FoldRight {
                        x.clone()
                    } else {
                        index(i)?
                    };
                    acc = self.apply_closure(op, vec![x, acc], cx)?;
                }
                Ok(acc)
            }
            (BuiltinId::Quantify, [set]) => {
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
                        hi.abs_diff(*lo).saturating_add(1)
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
                    return self
                        .prog
                        .integers
                        .checked(i64::try_from(n).ok(), || "Quantify".into())
                        .map(Value::Int);
                }
                let xs = set.members(budget)?;
                let mut n: u64 = 0;
                for x in xs.iter() {
                    budget.tick()?;
                    if self.java_test(op, x.clone(), name, cx)? {
                        n += 1;
                    }
                }
                self.prog
                    .integers
                    .checked(i64::try_from(n).ok(), || "Quantify".into())
                    .map(Value::Int)
            }
            (BuiltinId::SelectInSeq | BuiltinId::SelectLastInSeq, [seq]) => {
                let xs = java_tuple(seq, "first", name)?;
                let mut at = budget.collect(0..xs.len())?;
                if bi == BuiltinId::SelectLastInSeq {
                    at.reverse();
                }
                self.select_first(op, &xs, at, name, cx)
            }
            (BuiltinId::SelectInSubSeq | BuiltinId::SelectLastInSubSeq, [seq, from, to]) => {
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
                        return Err(Value::module_fault(
                            seq,
                            format!(
                                "The {which} argument of {name} must be in the domain of its first argument:\n{seq}\n, but instead it is\n{k}"
                            ),
                        ));
                    }
                }
                let mut at = budget.collect(f as usize - 1..t as usize)?;
                if bi == BuiltinId::SelectLastInSubSeq {
                    at.reverse();
                }
                self.select_first(op, &xs, at, name, cx)
            }
            (BuiltinId::FoldBag, [base, bag]) => {
                let Some(entries) = bag.graph(budget)? else {
                    return Err(arg_error("third", name, "bag", bag));
                };
                // TLC's FoldBag walks the bag's domain in construction order (e.g. `(2 :> 1) @@ (1 :> 1)`
                // visits 2 before 1), which the interpreter's sorted function form does not preserve.
                // Multi-key non-interval bags are therefore only folded when all counts are valid
                // positive integers and `op` is provably order-independent on these exact values
                // (including verifying no permutation can hit an intermediate overflow).
                let interval_order = entries.len() <= 1
                    || matches!(
                        bag,
                        Value::Seq(_, Dom::Tuple | Dom::Interval) | Value::Fun(_, Dom::Interval)
                    );
                if !interval_order
                    && (!entries
                        .iter()
                        .all(|(_, mult)| matches!(mult, Value::Int(n) if *n > 0))
                        || !is_order_independent_fold(
                            self.prog.integers,
                            op,
                            base,
                            &entries,
                            self.prog.hir.ops.defs(),
                        ))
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
                        return Err(Value::module_fault(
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
            (BuiltinId::RemoveFirstMatch, [seq]) => {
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

    /// `r`, a listing of an intersection or difference, or the lazy set TLC holds unlisted
    /// (`lazy`) when listing failed with [`Fault::MaybeEval`], deferring the error to whichever
    /// later operation actually forces the set
    fn listed_or_kept(&self, r: R<Value>, lazy: Option<Lazy>) -> R<Value> {
        match (r, lazy) {
            (Err(Fault::MaybeEval(_)), Some(lazy)) => {
                self.caught_failure();
                Ok(Value::Lazy(LazySet::new(lazy)))
            }
            (r, _) => r,
        }
    }

    /// `S \cap T` on evaluated operands `a` and `b`, built at `sources`
    pub(crate) fn builtin_intersect_vals(
        &self,
        a: Value,
        b: Value,
        sources: [ValueSource; 2],
    ) -> R<Value> {
        let lazy = (!is_reducible(&a)
            && !is_reducible(&b)
            && (self.in_fold()
                || (!warpspec_tlc_value::contains_failed_filter(&a)
                    && !warpspec_tlc_value::contains_failed_filter(&b))))
        .then(|| Lazy::Cap(a.clone(), b.clone()));
        self.listed_or_kept(self.list_intersect(a, b, sources), lazy)
    }

    fn list_intersect(&self, a: Value, b: Value, [sa, sb]: [ValueSource; 2]) -> R<Value> {
        let reducible = is_reducible(&a) || is_reducible(&b);
        if !reducible
            && (listed_when_asked(&a)
                || listed_when_asked(&b)
                || self.holds_filter_effect(&a)
                || self.holds_filter_effect(&b))
        {
            return Ok(Value::Lazy(LazySet::new(Lazy::Cap(a, b))));
        }
        let origin = (!reducible).then(|| Origin::Cap(a.clone(), b.clone()));
        // the side listed is the receiver of TLC's `cap`, which tests the other for each member
        let ((small, receiver), (other, tested)) = if is_reducible(&a)
            || !is_reducible(&b) && (tlc_enumerable(&a) || !tlc_enumerable(&b))
        {
            ((a, sa), (b, sb))
        } else {
            ((b, sb), (a, sa))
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
            let r = self
                .member_in(&x, &other, tested)
                .map_err(budget.on_source(Fault::demote_module))
                .inspect_err(|f| self.raised_on(receiver, &[], f));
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

    /// `S \ T` on evaluated operands `a`, built at `receiver`, and `b`
    pub(crate) fn builtin_set_minus_vals(
        &self,
        a: Value,
        b: Value,
        receiver: ValueSource,
    ) -> R<Value> {
        let lazy = (!is_reducible(&a)
            && (self.in_fold() || !warpspec_tlc_value::contains_failed_filter(&a)))
        .then(|| Lazy::Diff(a.clone(), b.clone()));
        self.listed_or_kept(self.list_minus(a, b, receiver), lazy)
    }

    fn list_minus(&self, a: Value, b: Value, receiver: ValueSource) -> R<Value> {
        let reducible = is_reducible(&a);
        if listed_when_asked(&a) || !reducible && self.holds_filter_effect(&b) {
            return Ok(Value::Lazy(LazySet::new(Lazy::Diff(a, b))));
        }
        let written = value::unsorted_enum(&a).cloned();
        let budget = self.budget();
        let ma = match &written {
            Some(xs) => Members::Walk(xs.clone()),
            None => listing(Members::of(&a, budget), reducible, "S \\ T")?,
        };
        let mut out = Vec::new();
        for i in 0..ma.len() {
            budget.tick()?;
            let x = listing(ma.get(i, budget), reducible, "S \\ T")?;
            let r = self
                .member_in(&x, &b, ValueSource::Unknown)
                .map_err(budget.on_source(Fault::demote_module))
                .inspect_err(|f| self.raised_on(receiver, &[], f));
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

    /// `S \subseteq T` on evaluated operands `a` and `b`, built at `sources`
    fn builtin_subseteq_vals(&self, a: &Value, b: &Value, [sa, sb]: [ValueSource; 2]) -> R<bool> {
        // a set TLC holds listed raises nothing itself, only asking `b` for each member
        let listed = match a {
            Value::Set(_) => true,
            Value::Lazy(l) => matches!(**l, Lazy::Interval(..)),
            _ => false,
        };
        let source = || match (listed, sa) {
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
        let v = self.eval(s, env, cx)?;
        let source = self.receiver(s, &v, env, cx);
        warpspec_tlc_value::stdlib::union(v, self.budget())
            .inspect_err(|f| self.raised_on(source, &[], f))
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
/// trigger an intermediate integer overflow that another permutation avoids).
fn is_order_independent_fold(
    integers: warpspec_sema::IntegerPolicy,
    op: &Closure<'_>,
    base: &Value,
    entries: &[(Value, Value)],
    ops: &[warpspec_sema::hir::OpDef],
) -> bool {
    let body = match op {
        Closure::Lambda(l, _) if l.params == 2 => &l.body,
        Closure::Global(id) if ops[id.index()].params == [0, 0] => &ops[id.index()].body,
        Closure::Let(d, _) if d.params == [0, 0] => &d.body,
        _ => return false,
    };
    let is_param_pair = |a: &Expr, b: &Expr| {
        matches!(
            (&a.kind, &b.kind),
            (
                ExprKind::Local(LocalSlot { depth: 0, idx: 0 }),
                ExprKind::Local(LocalSlot { depth: 0, idx: 1 }),
            ) | (
                ExprKind::Local(LocalSlot { depth: 0, idx: 1 }),
                ExprKind::Local(LocalSlot { depth: 0, idx: 0 }),
            )
        )
    };
    match &body.kind {
        ExprKind::Builtin(BuiltinId::Plus, args)
            if args.len() == 2 && is_param_pair(&args[0], &args[1]) =>
        {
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
            lo >= i128::from(*integers.range().start()) && hi <= i128::from(*integers.range().end())
        }
        ExprKind::Builtin(BuiltinId::Times, args)
            if args.len() == 2 && is_param_pair(&args[0], &args[1]) =>
        {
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
                        if mag > i128::from(*integers.range().end()) {
                            return false;
                        }
                    }
                }
            }
            // either sign must fit after a permutation
            mag <= i128::from(*integers.range().end())
        }
        ExprKind::And(xs) | ExprKind::Or(xs) if xs.len() == 2 && is_param_pair(&xs[0], &xs[1]) => {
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
        // RecordValue.toFcnRcd normalizes the fields before making the graph
        | Value::Rec(_, warpspec_tlc_value::RecordForm::Record)
    )
}

/// TLC's `EvalException` for an override's argument of the wrong kind
/// (`EC.TLC_MODULE_ARGUMENT_ERROR`)
fn arg_error(which: &str, name: &str, kind: &str, v: &Value) -> Fault {
    Value::module_fault(
        v,
        format!("The {which} argument of {name} should be a {kind}, but instead it is:\n{v}"),
    )
}

/// TLC's `EvalException(2145)` for a key that holds nothing where it is read
fn undefined_get(key: &str) -> Fault {
    Fault::Method(format!("TLCGet({key}) was undefined."))
}

/// TLC's error for a `TLCGet` argument that is no string or nonnegative integer, which its
/// `TLCGetEval` override throws as the core `EvalException` rather than a module's
fn invalid_get_key(v: &Value) -> Fault {
    Fault::Method(format!(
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

/// The TLA+ name of the Java override `bi`
fn java_name(bi: BuiltinId) -> &'static str {
    match bi {
        BuiltinId::FoldSet => "FoldSet",
        BuiltinId::FoldFunction => "FoldFunction",
        BuiltinId::FoldSeq => "FoldSeq",
        BuiltinId::FoldFunctionOnSet => "FoldFunctionOnSet",
        BuiltinId::FoldLeft => "FoldLeft",
        BuiltinId::FoldRight => "FoldRight",
        BuiltinId::FoldLeftDomain => "FoldLeftDomain",
        BuiltinId::FoldRightDomain => "FoldRightDomain",
        BuiltinId::Quantify => "Quantify",
        BuiltinId::SelectInSeq => "SelectInSeq",
        BuiltinId::SelectInSubSeq => "SelectInSubSeq",
        BuiltinId::SelectLastInSeq => "SelectLastInSeq",
        BuiltinId::SelectLastInSubSeq => "SelectLastInSubSeq",
        BuiltinId::RemoveFirstMatch => "RemoveFirstMatch",
        BuiltinId::FoldBag => "FoldBag",
        BuiltinId::DotDiGraph => "DotDiGraph",
        _ => "an operator",
    }
}

fn java_exception(bi: BuiltinId, message: &str) -> Fault {
    Fault::eval(format!(
        "Attempted to apply the operator overridden by the Java method\n{},\nbut it produced the following error:\n{message}",
        java_signature(bi)
    ))
}

// CommunityModules casts OpValue parameters before entering Java. The standard
// modules take Value and check it themselves, after the empty return in SelectSeq
enum Entry {
    Cast,
    Bag,
    Sequence,
    Nonempty,
}
enum JavaParam {
    Value,
    Enumerable,
    Tuple,
    Operator(Entry),
}
struct JavaSignature {
    class: &'static str,
    method: &'static str,
    params: &'static [JavaParam],
}

fn java_method_signature(bi: BuiltinId) -> JavaSignature {
    use JavaParam::{Enumerable, Operator, Tuple, Value as V};
    const OP: JavaParam = Operator(Entry::Cast);
    let (class, method, params): (&str, &str, &[JavaParam]) = match bi {
        BuiltinId::SelectSeq => ("Sequences", "SelectSeq", &[V, Operator(Entry::Nonempty)]),
        BuiltinId::SortSeq => ("TLC", "SortSeq", &[V, Operator(Entry::Sequence)]),
        BuiltinId::BagMethod(warpspec_sema::overrides::BagCheck::Image) => {
            ("Bags", "BagOfAll", &[Operator(Entry::Bag), V])
        }
        BuiltinId::FoldSet => ("FiniteSetsExt", "foldSet", &[OP, V, Enumerable]),
        BuiltinId::Quantify => ("FiniteSetsExt", "quantify", &[V, OP]),
        BuiltinId::FoldFunction => ("Functions", "foldFunction", &[OP, V, V]),
        BuiltinId::FoldFunctionOnSet => ("Functions", "foldFunctionOnSet", &[OP, V, V, V]),
        BuiltinId::FoldSeq => ("SequencesExt", "foldSeq", &[OP, V, V]),
        BuiltinId::FoldLeft => ("SequencesExt", "foldLeft", &[OP, V, V]),
        BuiltinId::FoldRight => ("SequencesExt", "foldRight", &[OP, V, V]),
        BuiltinId::FoldLeftDomain => ("SequencesExt", "foldLeftDomain", &[OP, V, V]),
        BuiltinId::FoldRightDomain => ("SequencesExt", "foldRightDomain", &[OP, V, V]),
        BuiltinId::SelectInSeq => ("SequencesExt", "selectInSeq", &[V, OP]),
        BuiltinId::SelectInSubSeq => ("SequencesExt", "SelectInSubSeq", &[V, V, V, OP]),
        BuiltinId::SelectLastInSeq => ("SequencesExt", "selectLastInSeq", &[V, OP]),
        BuiltinId::SelectLastInSubSeq => ("SequencesExt", "SelectLastInSubSeq", &[V, V, V, OP]),
        BuiltinId::RemoveFirstMatch => ("SequencesExt", "removeFirstMatch", &[V, OP]),
        BuiltinId::FoldBag => ("BagsExt", "foldBag", &[OP, V, V]),
        BuiltinId::DotDiGraph => ("GraphViz", "dotDiGraph", &[V, OP, OP]),
        BuiltinId::Java(JavaNative::CausalOrder) => {
            ("VectorClocks", "causalOrder", &[Tuple, OP, OP, OP])
        }
        _ => unreachable!("not a higher-order Java method: {bi:?}"),
    };
    JavaSignature {
        class,
        method,
        params,
    }
}

/// The Java signature of the override as TLC prints it
fn java_signature(bi: BuiltinId) -> String {
    const V: &str = "tlc2.value.impl.Value";
    let JavaSignature {
        class,
        method,
        params,
    } = java_method_signature(bi);
    let params = params
        .iter()
        .map(|p| match p {
            JavaParam::Operator(Entry::Cast) => "tlc2.value.impl.OpValue",
            JavaParam::Value | JavaParam::Operator(_) => V,
            JavaParam::Enumerable => "tlc2.value.impl.Enumerable",
            JavaParam::Tuple => "tlc2.value.impl.TupleValue",
        })
        .collect::<Vec<_>>();
    format!(
        "public static {V} tlc2.overrides.{class}.{method}({}){}",
        params.join(","),
        if bi == BuiltinId::DotDiGraph {
            " throws java.lang.Exception"
        } else {
            ""
        }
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
    fn witness_verification_defers_prints_with_valid_arguments() {
        use warpspec_sema::hir::Literal;

        let int = |n| Expr::new(ExprKind::Lit(Literal::Int(n)));
        let args = [int(1)];
        let nested = [
            Expr::new(ExprKind::Builtin(BuiltinId::PrintT, vec![int(1)])),
            int(2),
        ];
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Simulate { seed: None },
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        for at in [Deferral::Verification, Deferral::FixedRegisters] {
            let _deferred = m.defer_as(at);
            for (builtin, args) in [
                (BuiltinId::PrintT, args.as_slice()),
                (BuiltinId::Print, nested.as_slice()),
            ] {
                assert!(matches!(
                    m.builtin(builtin, args, &None, &Ctx::CONSTANT),
                    Err(Fault::Unsupported(reason)) if reason == "PrintT in compiled witness verification"
                ));
            }
            assert_eq!(m.output.prints.len(), 0);
        }
    }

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
            LoadMode::Simulate { seed: None },
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let union = |n| {
            let base = Value::Lazy(Lazy::Interval(1, n).into());
            let p = Value::Lazy(Lazy::Perms(base).into());
            assert!(warpspec_tlc_value::is_set_enum(&p));
            assert!(warpspec_tlc_value::set_enum_items(&p).is_none());
            warpspec_tlc_value::stdlib::union(Value::set_sorted(Items::small(vec![p])), m.budget())
        };
        assert_eq!(union(2).unwrap().to_string(), "{<<1, 2>>, <<2, 1>>}");
        assert!(
            matches!(union(4), Err(Fault::Eval(msg)) if msg == "Attempted to construct a set with too many elements (>5).")
        );
    }
}
