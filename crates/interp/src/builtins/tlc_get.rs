//! What each key of `TLCGet` reads: registers, the level, the run's settings (`"config"`),
//! the spec's parts (`"spec"`), and the totals a finalizer reads (`"stats"`)

use std::fmt::{Debug, Display};

use warpspec_abi::finalization::{SlotWriter, narrow_stat_u64};
use warpspec_sema::JvmPropertyError;
use warpspec_sema::builtin::GetKey;
use warpspec_sema::hir::Expr;

use crate::WalkKind;
use crate::check::POSSIBLE_REGISTER;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Deferral, Effects, Env, Machine, Register, Shared, Stage};
use crate::execution::{Context, FinalizerRole};
use crate::java::unnamed_action;
use crate::load::SpecEntry;
use crate::value::{Atom, Dom, Value};

/// The most register copies `TLCGet("all:named")` builds, a copy of each named register for
/// each worker
const MAX_NAMED_COPIES: u64 = 1 << 20;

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

/// TLC's error for a field its `TLCGet(key)` record does not have
fn no_field(name: &str, key: &str) -> Fault {
    Fault::eval(format!(
        "Attempted to select nonexistent field \"{name}\" from TLCGet(\"{key}\")"
    ))
}

/// The fields of `TLCGet("stats")` under TLC's checkers, `AbstractChecker.getStatistics`
const CHECKER_STATS: [&str; 7] = [
    "queue",
    "distinct",
    "initial",
    "generated",
    "diameter",
    "duration",
    "worker",
];

/// The Java property that has TLC's simulator count what its workers' behaviors reach
const EXTENDED_STATISTICS: &str = "tlc2.tool.Simulator.extendedStatistics";

/// Its fields under TLC's simulator, `Simulator.getStatistics`
const SIMULATOR_STATS: [&str; 11] = [
    "traces",
    "duration",
    "generated",
    "behavior",
    "worker",
    "distinct",
    "distinctvalues",
    "retries",
    "actions",
    "levelmean",
    "levelvariance",
];

/// The refusal of `read` in `role`, a total of a search that kept none TLC would read
fn without_totals(read: impl Display, role: FinalizerRole, why: impl Debug) -> Fault {
    Fault::unsupported(format!(
        "{read} in {} after a search without TLC's totals ({why:?})",
        role.label()
    ))
}

impl<'p> Machine<'p> {
    /// The key of a `TLCGet`. `EvaluatingValue` wraps the errors `Tool.eval` raises inside
    /// `TLCGetEval`, as it does not for `TLCSet`
    pub(super) fn tlc_get_key(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.eval(&args[0], env, cx).map_err(Fault::wrapped)
    }

    /// What `TLCGet(key)` reads. TLC raises both errors from its TLCGetEval override, which
    /// reach it as a runtime exception (exit 75 in Next) rather than a module EvalException: an
    /// argument that is no string or nonnegative integer, and a register never set
    pub(super) fn tlc_get(&self, key: Value, cx: &Ctx) -> R<Value> {
        let counter = |n: u64, read: &dyn Display| {
            self.prog
                .integers
                .checked(i64::try_from(n).ok(), || format!("the value of {read}"))
                .map(Value::Int)
        };
        let labels = matches!(&*self.context(), Context::Label(_));
        match key {
            // a partial witness cannot reconstruct counters or worker context, but the ALIAS
            // that labels a node has its state's level
            ref key
                if self.effects() == Effects::Deferred(Deferral::FixedRegisters)
                    && !matches!(Register::of(key), Some(Register::Index(_)))
                    && !(labels && matches!(key, Value::Str(s) if s.as_str() == "level")) =>
            {
                Err(Fault::unsupported(
                    "TLCGet of a non-numeric key in compiled witness verification",
                ))
            }
            // constants, assumptions and the ALIAS that labels a node have no incoming action
            // (TLCGetSet.Action.UNKNOWN)
            Value::Str(s)
                if s.as_str() == "action" && (labels || self.stage.get() == Stage::Startup) =>
            {
                self.spec_entry_record(&unnamed_action())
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
                self.log_shared(|| Shared::Read(Some(r.clone())));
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
                self.log_shared(|| Shared::Level);
                let level = self.frame_level(cx);
                counter(level, &"TLCGet(\"level\")")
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
                    Err(JvmPropertyError::EmptyKey) => Err(Fault::eval("key can't be empty")),
                    Err(JvmPropertyError::Unsupported(why)) => Err(Fault::unsupported(why)),
                }
            }
            // DFIDModelChecker inherits AbstractChecker's counter sentinels, even in ASSUME
            Value::Str(s)
                if self.prog.dfid.is_some()
                    && self.search.diameter.get().is_some()
                    && matches!(s.as_str(), "distinct" | "generated" | "queue" | "diameter") =>
            {
                Ok(Value::Int(-1))
            }
            // once the search is done, a finalizer (ALIAS or POSTCONDITION) reads its
            // totals through the schedule's Totals owner, refusing parallel stop races
            Value::Str(s)
                if self.prog.walk.is_none()
                    && let Some((n, role)) = self.context().finalizer_total(s.as_str()) =>
            {
                let read = format!("TLCGet({s})");
                let n = n.map_err(|why| without_totals(&read, role, why))?;
                counter(n, &read)
            }
            // an ALIAS that labels a node reads the counters of the search it runs in
            Value::Str(s) if let Some(n) = self.label_count(s.as_str()) => {
                counter(n, &format_args!("TLCGet({s})"))
            }
            Value::Str(s)
                if s.as_str() == "duration"
                    && self.context().finalizer_totals().is_some()
                    && let Some(seconds) = self.search.walk.get().and_then(|w| w.seconds) =>
            {
                Ok(Value::Int(narrow_stat_u64(seconds)))
            }
            // the simulator counts a worker's behaviors here, and its main thread, which runs the
            // POSTCONDITIONs, has none
            Value::Str(s)
                if s.as_str() == "diameter"
                    && self.search.walk.get().is_some()
                    && matches!(
                        self.context().finalizer_totals(),
                        Some((_, FinalizerRole::Postcondition))
                    ) =>
            {
                Ok(Value::Int(0))
            }
            // Under --simulate, TLCGlobals.mainChecker is null so TLCGetStringValue catches
            // NPE and throws EvalException(2145) ("TLCGet(k) was undefined.") for distinct,
            // generated, and queue
            Value::Str(s)
                if self.prog.walk.is_some()
                    && matches!(s.as_str(), "distinct" | "generated" | "queue") =>
            {
                Err(undefined_get(s.as_str()))
            }
            // BFS has a checker during ASSUME, before Init generates or queues any states
            Value::Str(s)
                if self.stage.get() == Stage::Startup
                    && self.search.diameter.get().is_some()
                    && matches!(s.as_str(), "generated" | "queue") =>
            {
                Ok(Value::Int(0))
            }
            // TLC's `TLCGet("distinct")` reads `TLCGlobals.mainChecker.getDistinctStatesGenerated()`
            // (`theFPSet.size()`), which is only available during a BFS model check
            Value::Str(s) if s.as_str() == "distinct" => match self.search.distinct.get() {
                Some(n) => counter(n, &"TLCGet(\"distinct\")"),
                None => Err(Fault::unsupported("TLCGet(\"distinct\")")),
            },
            // TLC's ConcurrentTLCTrace.getLevelForReporting: 1 once the model checker exists,
            // then max(1, max kept state level)
            Value::Str(s) if s.as_str() == "diameter" => match self.search.diameter.get() {
                Some(d) => counter(d, &"TLCGet(\"diameter\")"),
                None => Err(Fault::unsupported(
                    "TLCGet(\"diameter\") outside a breadth-first search",
                )),
            },
            Value::Str(s) if GetKey::literal(s.as_str()).is_none() => {
                Err(undefined_get(s.as_str()))
            }
            Value::Str(s) if s.as_str() == "config" => Err(self.config_refusal()),
            v @ Value::Str(_) => Err(Fault::unsupported(format!("TLCGet({v})"))),
            v => Err(invalid_get_key(&v)),
        }
    }

    /// The counter `TLCGet(key)` reads in an ALIAS that labels a node, where that is one TLC
    /// counts apart from what the search has on the machine
    fn label_count(&self, key: &str) -> Option<u64> {
        match &*self.context() {
            Context::Label(label) => label.counts?.of_key(key),
            Context::Running | Context::Alias(_) | Context::Postcondition(_) => None,
        }
    }

    /// Refuses `TLCGet(key)`, a record of the run, before the run has one or where the reader
    /// may not see it
    fn admit_run_record(&self, key: &str) -> R<()> {
        if self.before_checker() {
            return Err(undefined_get(key));
        }
        match self.effects() {
            Effects::Run | Effects::Deferred(Deferral::Recount) => Ok(()),
            Effects::Deferred(at) => Err(Fault::unsupported(format!(
                "TLCGet(\"{key}\") in {}",
                at.site()
            ))),
        }
    }

    /// Whether TLC has yet to make its checker or simulator: SpecProcessor is still computing the
    /// constant definitions, or splitting a PROPERTY or Next
    pub(super) fn before_checker(&self) -> bool {
        self.startup.at.get().is_some() || self.startup.splitting.get()
    }

    /// Why `TLCGet("config")` as a whole has no value: the first of its fields that has none
    fn config_refusal(&self) -> Fault {
        let fields: &[&str] = match self.prog.walk {
            Some(_) => &[
                "mode", "depth", "traces", "deadlock", "worker", "seed", "sched", "aril",
            ],
            None => &["mode", "deadlock", "worker", "seed", "fingerprint"],
        };
        let refused = |field: &&str| self.config_field(field).err();
        (fields.iter().chain(&["install"]).find_map(refused))
            .unwrap_or_else(|| Fault::unsupported("TLCGet(\"config\")"))
    }

    /// Field `name` of `TLCGet("config")`, the settings of TLC's breadth-first run: its
    /// mode, deadlock check and workers, and its seed and fingerprint polynomial where the
    /// command line gives them, as TLC picks them at random otherwise. TLC's installation
    /// directory, any other field and the record as a whole are refused, as tier 0 does not
    /// know every field's value
    pub(crate) fn config_field(&self, name: &str) -> R<Value> {
        self.admit_run_record("config")?;
        self.startup.observed_run_config.set(true);
        let i = &self.prog.interner;
        // TLC reports its seed and polynomial as the Java longs they are
        let long = |v: i64| Value::Str(i.atom(&v.to_string()));
        let unknown = |what: &str, option: &str| {
            Fault::unsupported(format!(
                "TLCGet(\"config\").{name}: TLC picks its {what} at random unless the command line gives one, so the value it reports is not known; give warpspec tlc {option}"
            ))
        };
        let install = || {
            Fault::unsupported(
                "TLCGet(\"config\").install: TLC reports the directory its own installation runs from, which warpspec does not know",
            )
        };
        if self.prog.walk.is_some() {
            match name {
                "mode"
                    if self
                        .search
                        .walk
                        .get()
                        .is_some_and(|w| w.kind == WalkKind::Generate) =>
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
                "install" => Err(install()),
                "depth" | "traces" => Err(Fault::unsupported(format!(
                    "TLCGet(\"config\").{name}, a field of the run's settings the interpreter does not report"
                ))),
                _ => Err(no_field(name, "config")),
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
                "install" => Err(install()),
                _ => Err(no_field(name, "config")),
            }
        }
    }

    /// Converts a list of [`SpecEntry`] items into TLC's set of records
    /// `{[name |-> ..., location |-> [beginLine |-> ..., beginColumn |-> ..., endLine |-> ...,
    /// endColumn |-> ..., module |-> ...]], ...}` as returned by `TLCGet("spec")`.
    fn spec_entries_value(&self, entries: &[SpecEntry]) -> R<Value> {
        let budget = self.budget();
        let mut set = Vec::with_capacity(entries.len());
        for e in entries {
            budget.push(&mut set, self.spec_entry_record(e)?)?;
        }
        Value::set(set, budget, false)
    }

    /// TLC's `RecordValue(Action)` of an action without parameters, `[name |-> ...,
    /// location |-> [...]]`, as `TLCGet("spec")` and `CounterExample` hold it
    pub(crate) fn spec_entry_record(&self, e: &SpecEntry) -> R<Value> {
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

    /// Field `name` of `TLCGet("stats")`: in a finalizer, one of the finished search's totals.
    /// None where the record is known and lacks it, and TLC's error for a field its record of
    /// this mode never has, whatever its other fields hold
    pub(crate) fn stats_field(&self, name: &str) -> R<Option<Value>> {
        self.admit_run_record("stats")?;
        let fields: &[&str] = match self.prog.walk {
            Some(WalkKind::Simulate | WalkKind::Generate) => &SIMULATOR_STATS,
            None => &CHECKER_STATS,
        };
        if !fields.contains(&name) {
            return match self.stats_record() {
                Ok(_) => Ok(None),
                Err(_) => Err(no_field(name, "stats")),
            };
        }
        let Some((totals, role)) = self.context().finalizer_totals() else {
            return Err(Fault::unsupported(format!(
                "TLCGet(\"stats\").{name}, a field the interpreter does not report"
            )));
        };
        if let Some(walk) = self.search.walk.get() {
            let why = match name {
                "traces" => match walk.completed {
                    Some(n) => return Ok(Some(Value::Int(narrow_stat_u64(n)))),
                    None => "TLC counts the behaviors it walked before one failed",
                },
                "duration" if let Some(n) = walk.seconds => {
                    return Ok(Some(Value::Int(narrow_stat_u64(n))));
                }
                // SimulationWorkerStatistics counts none of these unless the JVM asks for its
                // extended statistics
                "distinct" | "distinctvalues" | "retries" => {
                    if !self.prog.jvm.sets(EXTENDED_STATISTICS) {
                        return Ok(Some(Value::Int(-1)));
                    }
                    "TLC counts it in its own behaviors with its extended statistics, which warpspec's walks do not reproduce"
                }
                // the main thread runs the POSTCONDITIONs, and the worker that failed the ALIAS
                "worker" => {
                    if role == FinalizerRole::Postcondition || self.prog.tlc_workers <= 1 {
                        return Ok(Some(Value::Int(0)));
                    }
                    "which of TLC's workers failed depends on their timing"
                }
                _ => "TLC measures its own behaviors, which warpspec's walks do not reproduce",
            };
            return Err(Fault::unsupported(format!(
                "TLCGet(\"stats\").{name} in {}: {why}",
                role.label()
            )));
        }
        let exact = totals
            .exact()
            .map_err(|why| without_totals(format_args!("TLCGet(\"stats\").{name}"), role, why))?;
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
        Ok(Some(Value::Int(narrow_stat_u64(val))))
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
        let exact = totals
            .exact()
            .map_err(|why| without_totals("TLCGet(\"stats\")", role, why))?;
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
            Context::Running | Context::Label(_) | Context::Alias(_) if cx.primed => {
                self.next_state_level()
            }
            Context::Running | Context::Label(_) | Context::Alias(_) => self.level(),
            Context::Postcondition(_) => 0,
        }
    }

    /// Notes the write of `v` to the named register `r`: a finalizer's (ALIAS or POSTCONDITION)
    /// lands on the copies its thread writes, and one the search makes once Init's states were
    /// checked lands only on the worker that took the step
    pub(super) fn note_named_write(&self, r: &Register, name: &Atom, v: &Value) {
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
        if self.context().in_search() {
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
        self.log_shared(|| Shared::Read(None));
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
    fn all_named(&self, role: FinalizerRole) -> R<Value> {
        self.log_shared(|| Shared::Read(None));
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
        self.admit_run_record("spec")?;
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
                return Err(no_field(name, "spec"));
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
}
