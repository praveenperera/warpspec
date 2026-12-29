//! The CommunityModules and TLCExt operators TLC computes in Java, which tier 0 computes as
//! the Java does, value for value, as the generator computes them (`gen/src/const_eval.rs`)
//!
//! Each operator is bound by its module of origin and name, as TLC binds an override, so a
//! cfg replacement or another module's definition of the same name is evaluated as written.
//! What an operator does outside the spec decides where it may run:
//!
//! - a pure one (JSON encoding, SVG, ChiSquare, SetToSeq, atoi)
//!   runs wherever TLC evaluates it
//! - file reads observe prior writes in the same check
//! - only a committed check may start a process or write a file. During state enumeration
//!   only the ordered BFS path can perform the supported writes
//!
//! Where TLC's answer rests on what tier 0 cannot reproduce (a Java exception's text, a
//! Java hash map's order, a value the Java holds as a function where an equal tuple or
//! record would pass) the operator is refused with the reason

mod trace_dump;

use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};
use warpspec_tlc_value::{RecordForm, draw::DrawCall};
use warpspec_tlc_value::{
    bags,
    stdlib::{self, Bitwise},
};

use crate::action::Label;
use crate::capability::{HeldBy, ProcessGrant, WriteGrant};
use crate::error::{Fault, R};
use crate::eval::{
    Binding, CacheKey, Closure, Ctx, Effects, Env, LetFrom, Machine, Register, Stage,
    concrete_function, let_frame, lookup, push,
};
use crate::execution::{Behavior, Context, Counterexample, Final, TraceBinding};
use crate::finalize::ClosingAction;
use crate::host::{CommandRunner, GrantedWrite, HostReads, HostServices, WriteMode};
use crate::level::{self, Level, LevelSemantics, Outer};
use crate::load::{SpecEntry, SpecLoc};
use crate::value::{Atom, Budget, Dom, Value, fun_sorted};
use crate::{cbor, formats};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative, Literal, LocalSlot, PathEl};

use warpspec_abi::effect_gate::{EffectEvent, Observation, ProcessPermit, WorldWritePermit};
use warpspec_tlc_value::file::{self, FileWas, FileWriter, Unopened, Update};

/// The action a counterexample records for one step
#[derive(Clone, Copy)]
enum StepAction<'a> {
    /// The one that took it, none where the search did not keep it
    Taken(Option<&'a Label>),
    /// TLC's `Action.UNKNOWN`
    Unnamed,
}

/// TLC's `Action.UNKNOWN`, which it records for a step no action took
pub(crate) fn unnamed_action() -> SpecEntry {
    SpecEntry {
        name: "UnnamedAction".into(),
        loc: SpecLoc {
            module: "--TLA+ BUILTINS--".into(),
            begin_line: 0,
            begin_col: 0,
            end_line: 0,
            end_col: 0,
        },
    }
}

/// Whether a file operation still needs permission to change the world
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StartupWrite {
    /// Ask for a live write before touching the file
    Pending,
    /// Reuse the earlier run's successful operation
    Committed,
}

/// The caller that owns the run and decides whether a startup operation can proceed
pub trait EffectObserver: std::fmt::Debug + Send + Sync {
    /// Execute one startup write while the owner holds its permit
    fn write(&self, path: &Path, apply: &mut dyn FnMut(WorldWritePermit<'_>))
    -> Result<(), String>;

    /// Launch one command while the owner holds the permit for `grant`
    fn process(
        &self,
        grant: ProcessGrant,
        launch: &mut dyn FnMut(ProcessPermit<'_>),
    ) -> Result<(), String>;

    /// Keep the structured line with this evaluation until publication
    fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String>;

    /// Accounts for a successful file write the earlier owner already performed
    fn startup_write(&self, path: &Path) -> StartupWrite;

    /// Accounts for an event before it happens, refusing any unavailable effect
    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String>;

    /// Lets the checker create its own output file `path`, a `-dump` or a simulated trace
    /// that no spec evaluation writes, or refuses it with why
    fn permit_output(&self, path: &Path) -> Result<(), String>;

    /// Custom runner for authorized child commands (such as process-group tracking); `None`
    /// runs commands directly
    fn command_runner(&self) -> Option<CommandRunner> {
        None
    }
}

pub use warpspec_sema::overrides::OverrideEffect as Reach;
use warpspec_sema::overrides::{EnvironmentInit, JavaOverride};

/// The text of the bytes read from `p`, or `op`'s error for bytes that are not UTF-8
fn utf8(bytes: Vec<u8>, p: &Path, op: &str) -> R<String> {
    String::from_utf8(bytes).map_err(|_| {
        Fault::eval(format!(
            "{op}: {}: stream did not contain valid UTF-8",
            p.display()
        ))
    })
}

/// How much of a Java operator's value its caller takes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Taken {
    Whole,
    /// One field of a result record, whose order of fields the caller cannot see
    OneField,
}

/// Whether TLC holds a value as a function (`FcnRcdValue`) rather than as the tuple or
/// record it may equal, which some Java takes only as a tuple or record
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Held {
    Function,
    Plain,
    /// Tier 0 cannot tell
    Unknown,
}

impl Held {
    fn join(self, other: Held) -> Held {
        if self == other { self } else { Held::Unknown }
    }
}

/// How far [`Machine::held`] follows definitions and arguments
const HELD_DEPTH: u32 = 64;

impl PendingWrite {
    fn pending(&self) -> file::Write<'_> {
        file::Write {
            path: &self.path,
            data: &self.data,
            update: match (self.mode, self.create_parents) {
                (WriteMode::Append, _) => Update::Append,
                (WriteMode::Replace, true) => Update::ReplaceWithParents,
                (WriteMode::Replace, false) => Update::Replace,
            },
        }
    }

    fn appends(&self) -> bool {
        self.mode == WriteMode::Append
    }

    /// Whether the search made it, which TLC repeats when it rebuilds a trace
    pub(crate) fn by_search(&self) -> bool {
        self.by == HeldBy::Search
    }
}

/// The directory a writer opens its file in
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Parent {
    Present,
    Missing,
}

/// The writer `op` is, if it writes a file
fn file_writer(op: JavaNative) -> Option<FileWriter> {
    Some(match op {
        JavaNative::JsonSerialize => FileWriter::Json,
        JavaNative::NdJsonSerialize => FileWriter::NdJson,
        JavaNative::CborSerialize => FileWriter::Cbor,
        JavaNative::IoSerialize => FileWriter::IoSerialize,
        JavaNative::CsvWrite => FileWriter::CsvWrite,
        JavaNative::CsvWriteRecord => FileWriter::CsvWriteRecord,
        _ => return None,
    })
}

/// How `writer` changes the file it opens
fn write_mode(writer: FileWriter) -> WriteMode {
    if writer.appends() {
        WriteMode::Append
    } else {
        WriteMode::Replace
    }
}

/// One write held until the final checks pass, from an ordered search whose
/// multiplicity depends on whether TLC recovers a trace, or from a finalizer
#[derive(Debug, PartialEq)]
pub(crate) struct PendingWrite {
    path: PathBuf,
    data: Vec<u8>,
    mode: WriteMode,
    create_parents: bool,
    by: HeldBy,
}

/// The refusal of what an argument's error becomes in an operator that turns any exception
/// into its own result record, whose Java text tier 0 does not reproduce
fn caught(op: JavaNative, f: Fault) -> Fault {
    match f {
        Fault::Eval(m) | Fault::Undefined(m) | Fault::Assert(m) => Fault::unsupported(format!(
            "{}'s argument failing ({m}), which TLC's Java reports in its result as the Java exception's text",
            op.name()
        )),
        u => u,
    }
}

impl<'p> Machine<'p> {
    /// The value of Java operator `op` applied to `args`, of which the caller takes what
    /// `taken` says
    pub(crate) fn java(
        &self,
        op: JavaNative,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        taken: Taken,
    ) -> R<Value> {
        match op.reach() {
            // a machine refuses before the operator reaches the host in a way it may not,
            // whatever stage it is in
            Reach::Read if !self.may_read(op) => {
                return Err(Fault::unsupported(format!(
                    "{} in an evaluation that may not read the host",
                    op.name()
                )));
            }
            Reach::Write | Reach::Process if self.authority.host().is_none() => {
                return Err(Fault::unsupported(format!(
                    "{} in an evaluation that may not change the host",
                    op.name()
                )));
            }
            Reach::Read if self.stage.get() == Stage::Startup => {
                self.observe(EffectEvent::Observe(Observation::World))?;
            }
            _ => {}
        }
        // the names' order is fixed at load, so this refuses before any effect
        if taken == Taken::Whole && op.gives_result_record() {
            self.result_order(op)?;
        }
        if op.id().environment_init() == Some(EnvironmentInit::BeforeArguments) {
            self.initialize_io_utils()?;
        }
        // the Java of these turns its arguments' errors into its result record, reads
        // its options first, or controls argument evaluation directly
        match op {
            JavaNative::Serialize => return self.serialize(args, env, cx),
            JavaNative::Deserialize => return self.deserialize(args, env, cx),
            // its last three arguments are operators, which it applies
            JavaNative::CausalOrder => return self.causal_order(args, env, cx),
            JavaNative::AssertError => return self.assert_error(args, env, cx),
            JavaNative::TlcDefer => return Ok(Value::TRUE),
            JavaNative::TlcCache => return self.tlc_cache(args, env, cx),
            JavaNative::PickSuccessor => return self.pick_successor(args, env, cx),
            JavaNative::ToTrace => return self.to_trace_arg(args, env, cx),
            JavaNative::KSubset => {
                return Err(Fault::unsupported(
                    "FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, \
                     which the interpreter does not evaluate",
                ));
            }
            _ => {}
        }
        let (args, fallback) = if op.id().has_fallback() {
            let (body, params) = args.split_last().expect("lowered callback body");
            (params, Some(body))
        } else {
            (args, None)
        };
        let vals = args
            .iter()
            .map(|a| {
                // Java evaluates the caller's expressions before TLC creates the
                // source body's LazyValues, so leave the parameter memos untouched
                if fallback.is_some()
                    && let ExprKind::Local(slot) = &a.kind
                    && let Binding::Arg(expr, outer, _) = lookup(env, *slot).0
                {
                    return self.eval(expr, outer, cx);
                }
                self.eval(a, env, cx)
            })
            .collect::<R<Vec<Value>>>()?;
        if op.id().environment_init() == Some(EnvironmentInit::AfterArguments) {
            self.initialize_io_utils()?;
        }
        let i = &self.prog.interner;
        let budget = self.budget();
        let str_of = |s: &str| Value::Str(i.atom(s));
        let typed = || {
            Fault::eval(format!(
                "{} of {}, an argument of a type TLC's Java rejects",
                op.name(),
                vals.iter()
                    .map(Value::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ))
        };
        if let Some(result) = stdlib::community_method(op.id(), &vals, budget) {
            return result.map_err(|f| self.leaves_method(f));
        }
        let bit = |n: &i64| {
            i32::try_from(*n)
                .map_err(|_| Fault::unsupported("Bitwise: integer outside 32-bit range"))
        };
        match (op, vals.as_slice()) {
            (JavaNative::IoEnv, []) => self.env_record(),
            (JavaNative::IoEnvField, [Value::Str(name)]) => self.env_var(name),
            (JavaNative::IoEnvHas, [Value::Str(name)]) => self.env_has(name).map(Value::Bool),
            // TLC tests another value against the record's string names, which tier 0 does
            // not compare
            (JavaNative::IoEnvHas, [v]) => Err(Fault::unsupported(format!(
                "{v} \\in DOMAIN IOEnv, a value other than a string tested against the environment's names"
            ))),
            (JavaNative::IoExec, [cmd]) => self.exec(op, None, cmd, &args[0], None, env),
            (JavaNative::IoEnvExec, [vars, cmd]) => {
                self.exec(op, Some(vars), cmd, &args[1], None, env)
            }
            (JavaNative::IoExecTemplate, [cmd, ps]) => {
                self.exec(op, None, cmd, &args[0], Some((ps, &args[1])), env)
            }
            (JavaNative::IoEnvExecTemplate, [vars, cmd, ps]) => {
                self.exec(op, Some(vars), cmd, &args[1], Some((ps, &args[2])), env)
            }
            // Java parses every Unicode decimal digit, which this does not
            (JavaNative::Atoi, [Value::Str(s)]) if !s.as_str().is_ascii() => {
                Err(Fault::unsupported(format!(
                    "atoi of \"{}\", which holds characters past ASCII",
                    s.as_str()
                )))
            }
            (JavaNative::Atoi, [Value::Str(s)]) => s
                .as_str()
                .parse::<i32>()
                .map(|n| Value::Int(n.into()))
                .map_err(|e| {
                    let fault = Fault::eval(format!("atoi of \"{}\"", s.as_str()));
                    match e.kind() {
                        std::num::IntErrorKind::PosOverflow
                        | std::num::IntErrorKind::NegOverflow => budget.java_range_error(fault),
                        _ => fault,
                    }
                }),
            (JavaNative::Atoi, [v]) => Err(Fault::eval(format!("atoi of a non-string {v}"))),
            (JavaNative::DyadicReduce, [p]) => self.dyadic_reduce(p),
            (JavaNative::ConnectedComponents, [g]) => self.connected_components(g),
            (JavaNative::CsvWrite, [Value::Str(t), v, Value::Str(p)]) => {
                self.csv_write(t.as_str(), v, p)
            }
            (JavaNative::CsvWriteRecord, [r, Value::Str(d), Value::Bool(h), Value::Str(p)]) => {
                self.csv_write_record(r, d.as_str(), *h, p)
            }
            (JavaNative::CsvRead, [cols, Value::Str(d), Value::Str(p)]) => {
                self.csv_read(cols, d.as_str(), p.as_str())
            }
            (JavaNative::CsvRecords, [Value::Str(p)]) => Ok(Value::Int(
                match self.read_if_exists(p.as_str(), "CSVRecords")? {
                    Some(text) => formats::java_lines(&text).len() as i64,
                    None => 0,
                },
            )),
            (JavaNative::ToJson, [v]) => Ok(str_of(&formats::to_json(v, budget)?)),
            // the Java picks the JSON form by how TLC holds the value: a function on 1..n is
            // an array, a tuple an object keyed from 0, a function on strings an object and a
            // record no array
            (JavaNative::ToJsonArray, [v]) => Ok(str_of(&formats::to_json_array(v, budget)?)),
            (JavaNative::ToJsonObject, [v @ Value::Seq(..)]) => {
                match self.held_if_ambiguous(v, &args[0], env) {
                    Held::Function => Ok(str_of(&formats::to_json(v, budget)?)),
                    Held::Plain => Ok(str_of(&formats::to_json_object(v, budget)?)),
                    Held::Unknown => Err(unheld(op, v)),
                }
            }
            (JavaNative::ToJsonObject, [v]) => Ok(str_of(&formats::to_json_object(v, budget)?)),
            (JavaNative::JsonSerialize, [Value::Str(p), v]) => {
                let text = match self.to_tuple(v)? {
                    Some(xs) => formats::json_file_text(&Value::tuple(xs), budget)?,
                    None => {
                        formats::json_file_text(concrete_function(v, budget)?.as_ref(), budget)?
                    }
                };
                self.write_file(op, p, text.into_bytes())?;
                Ok(Value::TRUE)
            }
            (JavaNative::NdJsonSerialize, [Value::Str(p), v]) => {
                let Some(xs) = self.to_tuple(v)? else {
                    return Err(Fault::eval(format!(
                        "ndJsonSerialize of {v}, which is not a sequence"
                    )));
                };
                let text = formats::nd_json_file_text(&Value::tuple(xs), budget)?;
                self.write_file(op, p, text.into_bytes())?;
                Ok(Value::TRUE)
            }
            (JavaNative::JsonDeserialize, [Value::Str(p)]) => {
                let text = self.read_json(p.as_str(), op, "deserialize")?;
                formats::json_file_value(&text, p.as_str(), i, budget)
            }
            (JavaNative::NdJsonDeserialize, [Value::Str(p)]) => {
                let text = self.read_json(p.as_str(), op, "ndDeserialize")?;
                formats::nd_json_file_value(&text, p.as_str(), i, budget)
            }
            (JavaNative::ToCbor, [v]) => bytes_tuple(cbor::encode(v, "ToCBOR", budget)?, budget),
            (JavaNative::FromCbor, [v]) => self.decode_cbor(v),
            (JavaNative::CborSerialize, [Value::Str(p), v]) => {
                // encoded whole first, so a value the Java refuses leaves the file as it was
                let bytes = cbor::encode(v, "CBORSerialize", budget)?;
                self.write_file(op, p, bytes)?;
                Ok(Value::TRUE)
            }
            (JavaNative::CborDeserialize, [Value::Str(p)]) => self.cbor_deserialize(p.as_str()),
            (JavaNative::SvgElemToString, [e]) => {
                // each child's text is interned as it returns, before its parent's, so
                // later strings rank after it as TLC's do
                let made = |child: &str| {
                    i.atom(child);
                };
                Ok(str_of(&formats::svg_elem_made(e, budget, &made)?))
            }
            (JavaNative::NodesOfDirectedMultiGraph, [_, _, _]) => Err(Fault::unsupported(
                "SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm",
            )),
            (JavaNative::NodeOfRingNetwork, [a, b, c, d, e]) => {
                formats::ring_node([a, b, c, d, e], i, budget)
            }
            (JavaNative::PointOnLine, [from, to, k]) => {
                formats::point_on_line(from, to, k, i, budget)
            }
            (JavaNative::ChiSquare, [e, a, Value::Str(alpha)]) => {
                formats::chi_square(e, a, alpha.as_str(), budget)
            }
            (JavaNative::TlcModelValue, [Value::Str(m)]) => {
                if self
                    .startup
                    .made_models
                    .borrow_mut()
                    .insert(m.as_str().to_string())
                {
                    self.startup
                        .made_models_order
                        .borrow_mut()
                        .push(m.as_str().to_string());
                }
                Ok(Value::Model(m.clone()))
            }
            (JavaNative::TlcModelValue, [v]) => Err(Value::module_fault(
                v,
                format!("TLCModelValue of a non-string {v}"),
            )),
            // a key that names no register, a negative index included, gives the default
            (JavaNative::TlcGetOrDefault, [k, d]) => {
                let Some(r) = Register::of(k) else {
                    return Ok(d.clone());
                };
                self.require_register_worker()?;
                self.log_shared(|| crate::eval::Shared::Read(Some(r.clone())));
                Ok(self.registers.values.borrow().get(&r).unwrap_or(d).clone())
            }
            (JavaNative::SetToSeq, [s]) => stdlib::set_to_seq(s, budget),
            (
                JavaNative::ReplaceFirstSubSeq | JavaNative::ReplaceAllSubSeqs,
                [Value::Str(r), Value::Str(s), Value::Str(t)],
            ) => {
                let value = warpspec_sema::overrides::replace_string(
                    op.id(),
                    r.as_str(),
                    s.as_str(),
                    t.as_str(),
                )
                .ok_or_else(|| Fault::unsupported(op.name()))?;
                Ok(str_of(&value))
            }
            (JavaNative::ReplaceFirstSubSeq | JavaNative::ReplaceAllSubSeqs, _) => {
                self.eval(fallback.expect("callback body"), env, cx)
            }
            (JavaNative::LongestCommonPrefix, [s]) => stdlib::longest_common_prefix(s, i, budget),
            (JavaNative::IsABag, [v]) => bags::is_a_bag(v, budget).map(Value::Bool),
            (JavaNative::BagIn, [x, bag]) => bags::bag_in(x, bag, budget).map(Value::Bool),
            (JavaNative::CopiesIn, [x, bag]) => bags::copies_in(x, bag, budget),
            (JavaNative::BagCardinality, [bag]) => bags::bag_cardinality(bag, budget),
            (JavaNative::BagCup, [a, b]) => bags::bag_cup(a, b, budget),
            (JavaNative::TlcFp, [v]) => {
                if self.prog.fp.is_none() {
                    self.record_choice(crate::eval::Draws::Other);
                }
                let fp64 = warpspec_tlc_value::tlc_ext::ValueFp64::new(usize::from(
                    self.prog.fp.unwrap_or(0),
                ))?;
                let fp = fp64.fingerprint(v, budget)?;
                Ok(Value::Int(i64::from(fp as i32)))
            }
            (JavaNative::Trace, []) => {
                match &*self.context() {
                    // the printer binds `Trace` to the trace it prints, and the worker's pass
                    // reads TLC's own lookup of the state
                    Context::Alias(frame) => {
                        let records = match &frame.trace {
                            TraceBinding::Supplied(records) => records.clone(),
                            TraceBinding::Lookup(Ok(records)) => records.clone(),
                            TraceBinding::Lookup(Err(why)) => {
                                frame.lookup_raised.set(true);
                                return Err(Fault::unsupported(format!(
                                    "TLCExt!Trace in the worker's ALIAS on {why}"
                                )));
                            }
                            TraceBinding::Unbound => {
                                return Err(Fault::unsupported(
                                    "TLCExt!Trace in the ALIAS on a safety-temporal violation's \
                                     trace, where TLC's own lookup reads past the states its \
                                     liveness checker holds",
                                ));
                            }
                        };
                        return Ok(Value::tuple(budget.items(records)?));
                    }
                    Context::Postcondition(_) => {
                        return Err(Fault::unsupported(
                            "TLCExt!Trace in a POSTCONDITION, which has no current state",
                        ));
                    }
                    Context::Running => {}
                }
                if let Some(prefix) = self.search.trace_prefix.borrow().clone() {
                    // TLC builds each state's record afresh on every call, so no comparison
                    // made on an earlier call has normalized the one this call shows
                    let fresh = prefix
                        .iter()
                        .map(|rec| self.fresh_state_record(rec))
                        .collect::<R<Vec<Value>>>()?;
                    return Ok(Value::tuple(budget.items(fresh)?));
                }
                // Inside Init once all state variables are assigned, TLC exposes the 1-state
                // prefix `<<[v1 |-> ..., ...]>>`.
                let current_vals: Option<Vec<Value>> = match cx.cur {
                    crate::eval::St::Full(s) => Some(s.to_vec()),
                    crate::eval::St::Partial(p)
                        if p.len() >= self.prog.hir.vars.len()
                            && p[..self.prog.hir.vars.len()].iter().all(Option::is_some) =>
                    {
                        Some(
                            p[..self.prog.hir.vars.len()]
                                .iter()
                                .map(|o| o.clone().expect("checked all Some"))
                                .collect(),
                        )
                    }
                    _ => None,
                };
                if let Some(vals) = current_vals {
                    let rec = self.state_record(&vals)?;
                    return Ok(Value::tuple(budget.items(vec![rec])?));
                }
                Err(Fault::eval(
                    "Trace cannot be evaluated without a current state",
                ))
            }
            (JavaNative::CounterExample, []) => match &*self.context() {
                // TLC's counterexample is empty until a POSTCONDITION reads a failure's
                Context::Running
                | Context::Postcondition(Final {
                    counterexample: Counterexample::Empty,
                    ..
                }) => {
                    // leave the empty record unnormalized as TLC does ([action |-> {}, state |-> {}]);
                    // when SpecTE is enabled, TLC has already interned "state" before "action"
                    let (action, state) = if self.prog.generate_spec_te {
                        let state = i.atom("state");
                        let action = i.atom("action");
                        (action, state)
                    } else {
                        let action = i.atom("action");
                        let state = i.atom("state");
                        (action, state)
                    };
                    Value::insertion_record(
                        vec![(action, Value::empty_set()), (state, Value::empty_set())],
                        budget,
                    )
                }
                Context::Postcondition(Final {
                    counterexample: Counterexample::States(behavior),
                    ..
                }) => self.counter_example(behavior),
                Context::Postcondition(Final {
                    counterexample: Counterexample::Lasso,
                    ..
                }) => Err(Fault::unsupported(
                    "TLCExt!CounterExample of a temporal property's lasso, whose closing step \
                     the interpreter does not keep",
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::SafetyPrefix,
                    ..
                }) => Err(Fault::unsupported(
                    "TLCExt!CounterExample of a safety-temporal violation's trace, which TLC's \
                     liveness checker records under the ALIAS",
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::Unreadable,
                    ..
                }) => Err(Fault::unsupported(UNREADABLE)),
                Context::Alias(_) => Err(Fault::unsupported("TLCExt!CounterExample in an ALIAS")),
            },
            (JavaNative::ToTrace, _) => unreachable!("handled above"),
            (JavaNative::Counts, []) => self.possible_counts(),
            (JavaNative::IoSerialize, [val, Value::Str(path), Value::Bool(compress)]) => {
                let mv_idx = |name: &str| self.model_index(name);
                let bytes = crate::tlc_bin::encode(val, &mv_idx, *compress, budget)?;
                self.write_file(JavaNative::IoSerialize, path, bytes)?;
                Ok(Value::TRUE)
            }
            (JavaNative::IoDeserialize, [Value::Str(path), Value::Bool(compressed)]) => {
                let p = self.path(path.as_str(), "IODeserialize")?;
                let bytes =
                    self.bytes_of(&p, self.read_was(&p, "IODeserialize")?, "IODeserialize")?;
                let models = self.all_models();
                crate::tlc_bin::decode(&bytes, *compressed, i, &models, budget)
            }
            (JavaNative::RandomSubset, [k, s]) => {
                self.record_draw(DrawCall::RandomSubset(k, s), self.random_subset(k, s)?)
            }
            (JavaNative::RandomSetOfSubsets, [k, n, s]) => self.record_draw(
                DrawCall::RandomSetOfSubsets(k, n, s),
                self.random_set_of_subsets("RandomSetOfSubsets", k, n, s)?,
            ),
            (JavaNative::RandomSubsetSet, [k, p, s]) => self.record_draw(
                DrawCall::RandomSubsetSet(k, p, s),
                self.random_subset_set(k, p, s)?,
            ),
            (
                JavaNative::And | JavaNative::Or | JavaNative::Xor,
                [Value::Int(a), Value::Int(b), Value::Int(n), Value::Int(m)],
            ) => {
                let (a, b) = (bit(a)?, bit(b)?);
                bit(n)?;
                bit(m)?;
                Ok(match op {
                    JavaNative::And => Bitwise::And(a, b),
                    JavaNative::Or => Bitwise::Or(a, b),
                    JavaNative::Xor => Bitwise::Xor(a, b),
                    _ => unreachable!(),
                }
                .eval())
            }
            (JavaNative::BitNot, [Value::Int(a)]) => Ok(Bitwise::Not(bit(a)?).eval()),
            (JavaNative::BitShiftR, [Value::Int(n), Value::Int(pos)]) => {
                Ok(Bitwise::ShiftRight(bit(n)?, bit(pos)?).eval())
            }
            (
                method @ (JavaNative::AreConnectedIn | JavaNative::UndirectedAreConnectedIn),
                [m, n, g],
            ) => self.are_connected_in(m, n, g, method == JavaNative::UndirectedAreConnectedIn),
            (
                JavaNative::JsonSerialize
                | JavaNative::NdJsonSerialize
                | JavaNative::JsonDeserialize
                | JavaNative::NdJsonDeserialize
                | JavaNative::CsvWrite
                | JavaNative::CsvWriteRecord
                | JavaNative::CsvRead
                | JavaNative::CsvRecords
                | JavaNative::CborSerialize
                | JavaNative::CborDeserialize
                | JavaNative::ChiSquare
                | JavaNative::IoSerialize
                | JavaNative::IoDeserialize
                | JavaNative::BitNot
                | JavaNative::BitShiftR,
                _,
            ) => Err(typed()),
            _ => Err(Fault::unsupported(format!(
                "{} applied to {} arguments",
                op.name(),
                vals.len()
            ))),
        }
    }

    pub(crate) fn observe(&self, event: EffectEvent) -> R<()> {
        self.authority
            .record(event, self.stage.get() == Stage::Startup)
            .map_err(Fault::unsupported)
    }

    pub(crate) fn print_line(&self, line: Vec<String>) -> R<()> {
        // the host gives back the lines it lets print
        let mut allowed = Vec::with_capacity(1);
        self.authority
            .print(self.stage.get() == Stage::Startup, &mut allowed, line)
            .map_err(Fault::unsupported)?;
        for values in allowed {
            self.output.prints.record(values);
        }
        Ok(())
    }

    /// The run's host, which `op` needs to `what`; refused where this machine may not change it
    fn host(&self, op: &str, what: &str) -> R<&'p HostServices> {
        self.authority.host().ok_or_else(|| {
            Fault::unsupported(format!(
                "{op} {what}, in an evaluation that may not change the host"
            ))
        })
    }

    /// What the run reads of the host, which `op` needs to `what`; refused where this machine
    /// may not read it
    fn reads(&self, op: &str, what: &str) -> R<&HostReads> {
        self.authority.reads().ok_or_else(|| {
            Fault::unsupported(format!(
                "{op} {what}, in an evaluation that may not read the host"
            ))
        })
    }

    /// TLC's `CounterExample` over `behavior` (`tlc2.value.impl.CounterExample`): each state
    /// numbered from 1, each step as the action that took it between its two states, and
    /// `console |-> FALSE` where the worker that reads it did not report the failure
    fn counter_example(&self, behavior: &Behavior) -> R<Value> {
        let spec_te = self.prog.generate_spec_te;
        self.recorded(behavior, spec_te, |label| self.action_record(label))
    }

    /// The same with each step's action as `record` gives it, after TLC's trace-exploration
    /// spec read it where `spec_te`
    fn recorded(
        &self,
        behavior: &Behavior,
        spec_te: bool,
        record: impl Fn(StepAction<'_>) -> R<Value>,
    ) -> R<Value> {
        let i = &self.prog.interner;
        let budget = self.budget();
        let states = behavior.states();
        let numbered = |k: usize| -> R<Value> {
            let n = i64::try_from(k + 1).map_err(|_| Fault::unsupported("a state number"))?;
            Ok(Value::tuple(
                budget.items(vec![Value::Int(n), states[k].clone()])?,
            ))
        };
        let mut numbered_states = Vec::new();
        for k in 0..states.len() {
            budget.push(&mut numbered_states, numbered(k)?)?;
        }
        let mut steps = Vec::new();
        let taken = behavior.steps().iter().enumerate();
        let taken = taken.map(|(k, label)| (k, StepAction::Taken(label.as_ref()), k + 1));
        let close = behavior.close().map(|c| {
            let action = match &c.action {
                ClosingAction::Taken(label) => StepAction::Taken(label.as_ref()),
                ClosingAction::Unnamed => StepAction::Unnamed,
            };
            (states.len() - 1, action, c.to)
        });
        for (from, action, to) in taken.chain(close) {
            let step = budget.items(vec![numbered(from)?, record(action)?, numbered(to)?])?;
            budget.push(&mut steps, Value::tuple(step))?;
        }
        // TLC constructs CounterExample unnormalized as [action, state] (+ console when
        // !reported). When SpecTE is enabled (default, not -noGenerateSpecTE/-noTE/-tool/-continue)
        // and the counterexample was reported, TLC's SpecTE interns "state" before "action" and
        // deep-normalizes the record (sorting top-level fields by intern order and normalizing
        // inner aliased records); otherwise TLC leaves it unnormalized with "action" first
        let (action, state) = if spec_te {
            let state = i.atom("state");
            let action = i.atom("action");
            (action, state)
        } else {
            let action = i.atom("action");
            let state = i.atom("state");
            (action, state)
        };
        let mut fields = vec![
            (action, Value::set_sorted(budget.items(steps)?)),
            (state, Value::set_sorted(budget.items(numbered_states)?)),
        ];
        if !behavior.reported() {
            fields.push((i.atom("console"), Value::FALSE));
            return Value::insertion_record(fields, budget);
        }
        let rec = Value::insertion_record(fields, budget)?;
        if spec_te {
            crate::fingerprint::settle_counterexample(rec, budget)
        } else {
            Ok(rec)
        }
    }

    /// TLC's record of the action a counterexample's step took, `RecordValue(Action)`: its
    /// name and where its definition is, from TLC's split of Next where the interpreter
    /// knows it
    fn action_record(&self, action: StepAction<'_>) -> R<Value> {
        let refuse =
            |why: &str| Fault::unsupported(format!("TLCExt!CounterExample's action record {why}"));
        let label = match action {
            StepAction::Unnamed => return self.spec_entry_record(&unnamed_action()),
            StepAction::Taken(label) => {
                label.ok_or_else(|| refuse("of a step whose action the search did not keep"))?
            }
        };
        // TLC adds the context and parameters of an action that has them
        if label.args.is_some() {
            return Err(refuse(&format!("of {}, which has parameters", label.name)));
        }
        let entries = self.prog.spec_info.actions.as_deref().ok_or_else(|| {
            refuse("of an action TLC's split of Next gives, which the interpreter does not know")
        })?;
        let mut named = entries.iter().filter(|e| *e.name == *label.name);
        match (named.next(), named.next()) {
            (Some(entry), None) => self.spec_entry_record(entry),
            _ => Err(refuse(&format!(
                "of {}, which is not one action of TLC's split of Next",
                label.name
            ))),
        }
    }

    /// The host that runs a process for `op`, and when: once at startup, or in a POSTCONDITION
    /// of a check that found nothing once nothing the check holds is left unwritten, since
    /// TLC's process sees every file the check wrote before it, and a held write or staged
    /// dump has not reached the disk; never for each state, nor in a run the caller may discard
    fn process_grant(&self, op: JavaNative, what: &str) -> R<(&'p HostServices, ProcessGrant)> {
        let refuse = |why: &str| Err(Fault::unsupported(format!("{} {what}, {why}", op.name())));
        let grant = match &*self.context() {
            Context::Postcondition(Final {
                counterexample: Counterexample::Empty,
                ..
            }) => ProcessGrant::Finalizer,
            // TLC wrote the trace files of its counterexample before the POSTCONDITION
            Context::Postcondition(_) => {
                return refuse("which would run before the trace files TLC writes first");
            }
            Context::Running if self.stage.get() == Stage::Startup => ProcessGrant::Startup,
            Context::Alias(_) | Context::Running => {
                return refuse("which cannot run for each state outside ordered evaluation");
            }
        };
        if self.cancellable() {
            return refuse("which cannot run for each state outside ordered evaluation");
        }
        if grant == ProcessGrant::Finalizer
            && (!self.output.pending_writes.borrow().is_empty() || self.prog.dump.is_some())
        {
            return refuse("which would run before a write the check holds reaches the disk");
        }
        Ok((self.host(&op.name(), what)?, grant))
    }

    /// The grant for a file write of `op`: startup's, which runs once, or a hold on the write
    /// of an ALIAS in one of TLC's passes over a counterexample or of a POSTCONDITION; never
    /// one for each state, nor in a run the caller may discard
    fn write_grant(&self, op: JavaNative, what: &str) -> R<(&'p HostServices, WriteGrant)> {
        let grant = match &*self.context() {
            Context::Alias(_) | Context::Postcondition(_) => {
                Some(WriteGrant::Held(HeldBy::Finalizer))
            }
            Context::Running if self.stage.get() == Stage::Startup => Some(WriteGrant::Startup),
            Context::Running => None,
        };
        match grant {
            Some(grant) if !self.cancellable() => Ok((self.host(&op.name(), what)?, grant)),
            Some(_) | None => Err(Fault::unsupported(format!(
                "{} {what}, which cannot run for each state outside ordered evaluation",
                op.name()
            ))),
        }
    }

    fn write_with<T>(
        &self,
        op: JavaNative,
        path: &Path,
        shown: &str,
        mut apply: impl FnMut(GrantedWrite<'_>) -> R<T>,
    ) -> R<T> {
        let (host, grant) = self.write_grant(op, &format!("writes {shown}"))?;
        let by = match grant {
            WriteGrant::Startup => {
                let mut result = None;
                host.write(path, &mut |granted| {
                    self.output.changed_world.set(true);
                    result = Some(apply(granted));
                })
                .map_err(|why| {
                    Fault::unsupported(format!("{} writes {shown}, {why}", op.name()))
                })?;
                return result
                    .ok_or_else(|| Fault::Internal("missing startup write permit".into()))?;
            }
            WriteGrant::Held(by) => by,
        };
        let mut slot = None;
        let result = apply(GrantedWrite::held(host, &mut slot))?;
        if let Some(held) = slot {
            self.hold(PendingWrite {
                path: held.path,
                data: held.data,
                mode: held.mode,
                create_parents: held.create_parents,
                by,
            })?;
        }
        Ok(result)
    }

    /// The whole environment record, using the same order as IOUtils initialization.
    fn env_record(&self) -> R<Value> {
        let env = self.authority.environment().ok_or_else(|| {
            Fault::unsupported("IOUtils!IOEnv in an evaluation that may not read the host")
        })?;
        let entries = env
            .all()
            .and_then(|vars| warpspec_sema::order::io_environment_of(vars, &[]))
            .map_err(|why| Fault::unsupported(format!("IOUtils!IOEnv: {why}")))?;
        let budget = self.budget();
        let mut fields = budget.vec(entries.len())?;
        let interner = &self.prog.interner;
        for (name, value) in entries {
            fields.push((interner.atom(&name), Value::Str(interner.atom(&value))));
        }
        Value::rec(fields, budget)
    }

    /// The value of the environment variable `name` as the run reads the host; IOUtils interned
    /// it already
    fn env_lookup(&self, name: &str) -> R<Option<String>> {
        let env = self.authority.environment().ok_or_else(|| {
            Fault::unsupported(format!(
                "IOUtils!IOEnv reading {name}, in an evaluation that may not read the host"
            ))
        })?;
        env.var(name).map_err(|why| {
            Fault::unsupported(format!(
                "IOUtils!IOEnv reading {name} from a captured environment IOUtils cannot read: \
                 {why}"
            ))
        })
    }

    /// Whether this machine may make `op`'s read: IOEnv reads the run's environment, which a
    /// recorded run may have been given, and any other read needs the live host
    fn may_read(&self, op: JavaNative) -> bool {
        if op.id() == JavaOverride::IoEnv {
            self.authority.environment().is_some()
        } else {
            self.authority.reads().is_some()
        }
    }

    /// A projection from the environment already interned by IOUtils
    fn env_var(&self, name: &Atom) -> R<Value> {
        let Some(v) = self.env_lookup(name.as_str())? else {
            return Err(Fault::eval(format!(
                "Attempted to access nonexistent field {} of the record IOEnv",
                name.as_str()
            )));
        };
        Ok(Value::Str(self.prog.interner.atom(&v)))
    }

    /// DyadicRationals!Reduce as its Java computes it: `p` itself when `gcd(p.num, p.den)` is
    /// 1, else `[den |-> p.den / gcd, num |-> p.num / gcd]`. What the Java throws on (no
    /// record, a field missing or no integer, a gcd of 0 or past 2^31 - 1) TLC reports in
    /// words tier 0 does not give, so it declines those
    fn dyadic_reduce(&self, p: &Value) -> R<Value> {
        let decline = |why: &str| {
            Err(Fault::unsupported(format!(
                "DyadicRationals!Reduce of {p}, {why}, which TLC's Java reports in its own words"
            )))
        };
        let Value::Rec(fs, _) = p else {
            return decline("no record");
        };
        // the Java normalizes its argument in place before reading it
        p.normalize_order_in(self.budget())?;
        let i = &self.prog.interner;
        let (Some(den), Some(num)) = (i.get("den"), i.get("num")) else {
            return decline("a record without den and num");
        };
        let field = |a: &Atom| fs.iter().find(|(k, _)| k == a).map(|(_, v)| v);
        let (Some(&Value::Int(d)), Some(&Value::Int(n))) = (field(&den), field(&num)) else {
            return decline("whose den or num is missing or no integer");
        };
        let (Ok(d32), Ok(n32)) = (i32::try_from(d), i32::try_from(n)) else {
            return decline("whose den or num is past TLC's 32-bit integers");
        };
        // ArithmeticUtils.gcd: |gcd| of the two, 0 for two zeros, and an exception for 2^31
        let gcd = gcd(u64::from(d32.unsigned_abs()), u64::from(n32.unsigned_abs()));
        if gcd == 1 {
            return Ok(p.clone());
        }
        if gcd == 0 || gcd > i32::MAX as u64 {
            return decline("whose gcd Java cannot divide by or hold");
        }
        let g = gcd as i64;
        // the Java builds the result unnormalized, den before num
        Value::insertion_record(
            vec![(den, Value::Int(d / g)), (num, Value::Int(n / g))],
            self.budget(),
        )
    }

    /// UndirectedGraphs!ConnectedComponents as its Java computes it: the nodes of `g.node`,
    /// each merged with the other end of every edge of `g.edge`, a set of one or two nodes,
    /// whose ends are both nodes; any other edge joins nothing. TLC reports a graph that is
    /// no record of node and edge sets in words tier 0 does not give, and compares values
    /// of different kinds by rules tier 0 does not follow, so it declines both
    /// VectorClocks' CausalOrder of the log `args[0]` by the operators `args[1..]` giving a
    /// line's vector clock, its host and a clock's hosts, applied in the Java's order, line by
    /// line, and ordered by [`warpspec_modules::causal_order`] under the check's `-fp`. Where
    /// the Java fails, or TLC's order is not known, it is refused, as tier 0 does not
    /// reproduce the Java's exception text
    fn causal_order(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        use warpspec_modules::causal_order::{Line, causal_order};
        use warpspec_modules::fp64::Key;
        let decline = |why: String| Fault::unsupported(format!("VectorClocks!CausalOrder {why}"));
        let log = self.eval(&args[0], env, cx)?;
        let [clock, node, domain] = [&args[1], &args[2], &args[3]];
        let (clock, node, domain) = (
            self.closure_of(clock, env)?,
            self.closure_of(node, env)?,
            self.closure_of(domain, env)?,
        );
        // the Java takes the log only as a tuple
        match self.held_if_ambiguous(&log, &args[0], env) {
            Held::Plain => {}
            Held::Function | Held::Unknown => return Err(unheld(JavaNative::CausalOrder, &log)),
        }
        let Value::Seq(xs, _) = &log else {
            return Err(decline(format!("of {log}, which is no tuple")));
        };
        self.check_java_operators(
            BuiltinId::Java(JavaNative::CausalOrder),
            [&clock, &node, &domain],
            None,
        )?;
        // an operator argument's error is the Java's exception, whose text TLC wraps
        let apply = |c, v: Value| {
            self.apply_closure(c, vec![v], cx).map_err(|f| match f {
                u if u.is_refusal() => u,
                f => decline(format!(
                    "with an operator argument failing ({}), which TLC reports as the Java's exception",
                    f.message()
                )),
            })
        };
        let budget = self.budget();
        // the hosts, as the Java's hash map keys them: strings and integers, which Java
        // tells apart and compares as tier 0 does
        let mut hosts: Vec<Value> = Vec::new();
        let host_of = |hosts: &[Value], v: &Value| hosts.iter().position(|h| h == v);
        let time_of = |vc: &Value, h: &Value| -> R<i64> {
            match vc.apply(h, budget) {
                Ok(Some(Value::Int(t))) => Ok(t),
                _ => Err(decline(format!(
                    "of a clock {vc} that gives host {h} no integer time, where the Java fails"
                ))),
            }
        };
        let mut lines = Vec::with_capacity(xs.len());
        let mut clocks = Vec::with_capacity(xs.len());
        for x in xs.iter() {
            budget.tick()?;
            let id = apply(&node, x.clone())?;
            stdlib::clock_key(&id, budget)?;
            let vc = apply(&clock, x.clone())?;
            let time = time_of(&vc, &id)?;
            let dom = apply(&domain, vc.clone())?;
            if !dom.is_set() {
                return Err(decline(format!("with a clock domain {dom} that is no set")));
            }
            let host = match host_of(&hosts, &id) {
                Some(h) => h,
                None => {
                    hosts.push(id.clone());
                    hosts.len() - 1
                }
            };
            let mut known = Vec::new();
            for d in dom.members(budget)?.iter() {
                known.push((d.clone(), time_of(&vc, d)?));
            }
            lines.push(Line {
                host,
                time,
                clock: Vec::new(),
            });
            clocks.push(known);
        }
        // every host is known once the log is read, as the Java's map is
        for (line, known) in lines.iter_mut().zip(clocks) {
            for (d, t) in known {
                let Some(h) = host_of(&hosts, &d) else {
                    return Err(decline(format!(
                        "with a clock naming {d}, which logged no line, where the Java fails"
                    )));
                };
                line.clock.push((h, t));
            }
        }
        let keys: Vec<Key<'_>> = hosts
            .iter()
            .map(|h| stdlib::clock_key(h, budget))
            .collect::<R<_>>()?;
        let order = causal_order(&lines, &keys, self.prog.fp.map(usize::from)).map_err(decline)?;
        Ok(Value::tuple(budget.items_from(
            order.len(),
            order.into_iter().map(|i| xs[i].clone()),
        )?))
    }

    /// Shared reachability for the Graphs and UndirectedGraphs overrides.
    fn are_connected_in(&self, m: &Value, n: &Value, g: &Value, undirected: bool) -> R<Value> {
        use warpspec_tlc_value::{search_set, tlc_enumerable, to_set_enum};

        let budget = self.budget();
        let graph = concrete_function(g, budget)?;
        let g = graph.as_ref();
        if matches!(g, Value::Fun(..) | Value::Rec(_, RecordForm::Function)) {
            g.normalize_order_in(budget)?;
        }
        let field = |name| {
            let key = self.prog.interner.atom(name);
            let value = match g {
                Value::Rec(fs, _) => fs.iter().find(|(k, _)| *k == key).map(|(_, v)| v),
                Value::Fun(es, _) if es.iter().all(|(k, _)| matches!(k, Value::Str(_))) => es
                    .iter()
                    .find(|(k, _)| matches!(k, Value::Str(a) if *a == key))
                    .map(|(_, v)| v),
                _ => {
                    return Err(Fault::module(format!(
                        "AreConnectedIn: third argument {g} is not a graph record"
                    )));
                }
            };
            let value = value.filter(|v| tlc_enumerable(v)).ok_or_else(|| {
                Fault::module(format!(
                    "AreConnectedIn: graph record requires a set field '{name}'"
                ))
            })?;
            // toGraph converts both fields before checking reachability. A conversion
            // that encounters an evaluation error keeps its original error class.
            to_set_enum(value.clone(), false, budget)
        };
        let nodes = field("node")?;
        let edges = field("edge")?;
        let nodes = nodes.members(budget)?;
        let find_node = |target: &Value| search_set(target, &nodes, budget).map(Result::ok);
        let Some(start) = find_node(m)? else {
            return Ok(Value::FALSE);
        };
        let Some(goal) = find_node(n)? else {
            return Ok(Value::FALSE);
        };
        if crate::value::eq(m, n, budget)? {
            return Ok(Value::TRUE);
        }
        // TLC builds all adjacency lists before searching, so even a disconnected
        // edge can raise an error when it compares its endpoints with the nodes.
        let edges = edges.members(budget)?;
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
        for edge in edges.iter() {
            budget.tick()?;
            let endpoints = if undirected {
                if !tlc_enumerable(edge) {
                    continue;
                }
                to_set_enum(edge.clone(), false, budget)?.members(budget)?
            } else if let Value::Fun(entries, _) = edge
                && let [(Value::Int(1), from), (Value::Int(2), to)] = &**entries
            {
                budget.items(vec![from.clone(), to.clone()])?
            } else {
                let Some(tuple) = self.to_tuple(edge)? else {
                    continue;
                };
                tuple
            };
            let (from, to) = match &*endpoints {
                [from, to] => (from, to),
                [node] if undirected => (node, node),
                _ => continue,
            };
            let Some(u) = find_node(from)? else {
                continue;
            };
            let Some(v) = find_node(to)? else {
                continue;
            };
            adj[u].push(v);
            if undirected && !crate::value::eq(from, to, budget)? {
                adj[v].push(u);
            }
        }
        let mut visited = vec![false; nodes.len()];
        let mut queue = std::collections::VecDeque::new();
        visited[start] = true;
        queue.push_back(start);
        while let Some(u) = queue.pop_front() {
            budget.tick()?;
            for &v in &adj[u] {
                if v == goal {
                    return Ok(Value::TRUE);
                }
                if !visited[v] {
                    visited[v] = true;
                    queue.push_back(v);
                }
            }
        }
        Ok(Value::FALSE)
    }

    fn connected_components(&self, g: &Value) -> R<Value> {
        let decline = |why: &str| {
            Err(Fault::unsupported(format!(
                "UndirectedGraphs!ConnectedComponents of {g}, {why}"
            )))
        };
        let budget = self.budget();
        let i = &self.prog.interner;
        let graph = concrete_function(g, budget)?;
        let Value::Rec(fs, _) = graph.as_ref() else {
            return decline("which is no record");
        };
        let field = |n: &str| {
            let a = i.get(n)?;
            fs.iter().find(|(k, _)| *k == a).map(|(_, v)| v)
        };
        let (Some(nodes), Some(edges)) = (field("node"), field("edge")) else {
            return decline("a record without node and edge fields");
        };
        let listed = |v: &Value| match v {
            Value::Set(_) | Value::Lazy(_) => v.members(budget).ok(),
            _ => None,
        };
        let (Some(nodes), Some(edges)) = (listed(nodes), listed(edges)) else {
            return decline("whose node or edge field is no set the interpreter lists");
        };
        // TLC compares model values only within one type, including the untyped group
        #[derive(PartialEq, Eq)]
        enum NodeKind {
            Integer,
            String,
            Boolean,
            Model(Option<char>),
        }
        let kind = |v: &Value| match v {
            Value::Int(_) => Some(NodeKind::Integer),
            Value::Str(_) => Some(NodeKind::String),
            Value::Bool(_) => Some(NodeKind::Boolean),
            Value::Model(m) => Some(NodeKind::Model(crate::value::model_type(m))),
            _ => None,
        };
        let first = nodes.iter().next().and_then(kind);
        if nodes.iter().any(|n| kind(n).is_none() || kind(n) != first) {
            return decline("whose nodes are not scalars of one kind");
        }
        let at = |v: &Value| nodes.iter().position(|n| n == v);
        let mut parent: Vec<usize> = (0..nodes.len()).collect();
        fn root(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        // the Java sorts the edges and each edge's elements, so a value of another kind than
        // the nodes anywhere among them is a comparison TLC may or may not stop on, by its
        // direction and TLC's intern order: edges are all sets, or all scalars of the nodes'
        // kind, which are no edge
        let sets = edges
            .iter()
            .filter(|e| matches!(e, Value::Set(_) | Value::Lazy(_)))
            .count();
        if sets == 0 && edges.iter().any(|e| kind(e) != first) {
            return decline("whose edges are scalars of another kind than its nodes");
        }
        if sets != 0 && sets != edges.len() {
            return decline("whose edges are sets beside values that are no set");
        }
        for e in edges.iter() {
            budget.tick()?;
            if sets == 0 {
                break;
            }
            let Ok(ends) = e.members(budget) else {
                return decline("whose edge field holds a set the interpreter does not list");
            };
            if ends.iter().any(|x| kind(x) != first) {
                return decline("whose edges hold values of another kind than its nodes");
            }
            // the Java's PAIR: a set of one or two values, the ends of the edge
            let ends: Vec<&Value> = ends.iter().collect();
            let (a, b) = match ends.as_slice() {
                [a] => (*a, *a),
                [a, b] => (*a, *b),
                _ => continue,
            };
            if let (Some(x), Some(y)) = (at(a), at(b)) {
                let (rx, ry) = (root(&mut parent, x), root(&mut parent, y));
                parent[ry] = rx;
            }
        }
        let mut comps: Vec<Vec<Value>> = Vec::new();
        let mut of_root: HashMap<usize, usize> = HashMap::new();
        for (k, n) in nodes.iter().enumerate() {
            let r = root(&mut parent, k);
            let c = *of_root.entry(r).or_insert_with(|| {
                comps.push(Vec::new());
                comps.len() - 1
            });
            comps[c].push(n.clone());
        }
        let comps = comps
            .into_iter()
            .map(|c| Value::set(c, budget, true))
            .collect::<R<Vec<_>>>()?;
        Value::set(comps, budget, true)
    }

    /// Whether the environment sets `name`, which interns nothing: TLC's record holds every
    /// variable, and the name is a string the check has interned already
    fn env_has(&self, name: &Atom) -> R<bool> {
        let n = name.as_str();
        // the environment holds no such name, which TLC's Java parses differently
        if n.is_empty() || n.contains(['=', '\0']) {
            return Err(Fault::unsupported(format!(
                "\"{n}\" \\in DOMAIN IOEnv, a name no environment variable can have"
            )));
        }
        Ok(self.env_lookup(n)?.is_some())
    }

    /// `p` resolved against the working directory as the system resolves it: a `..` steps
    /// out of what the name before it links to, and fails after a directory that is not on
    /// disk. Whatever part exists is spelled canonically
    fn path(&self, p: &str, op: &str) -> R<PathBuf> {
        // Java keeps a `.` past the first name, an empty name and a trailing slash, and
        // fails or succeeds on them as this resolution, which drops them, does not
        let odd = p
            .split('/')
            .enumerate()
            .any(|(i, name)| i > 0 && (name == "." || name.is_empty()))
            // Java reads the empty path as the working directory, and `File` as no file
            || p.is_empty();
        if odd {
            return Err(Fault::unsupported(format!(
                "{op} of the path {p:?}, spelled empty, with a `.`, an empty name or a trailing slash, which Java resolves otherwise than the interpreter does"
            )));
        }
        let host = self.reads(op, &format!("resolving {p:?}"))?;
        let raw = Path::new(p);
        let full = if raw.is_absolute() {
            raw.to_path_buf()
        } else {
            host.absolute(raw)
        };
        let missing = || Fault::eval(format!("{op}: {p}: No such file or directory"));
        let mut cur = PathBuf::new();
        for c in full.components() {
            match c {
                Component::CurDir => {}
                Component::ParentDir => {
                    if host.is_dir(&cur) {
                        cur = host.canonicalize(&cur).map_err(|_| missing())?;
                    } else {
                        cur = host.on_disk(&cur);
                        if !self.pending_directory(host, &cur)? {
                            return Err(missing());
                        }
                    }
                    cur.pop();
                }
                c => cur.push(c),
            }
        }
        Ok(host.on_disk(&cur))
    }

    /// Retains the encoded bytes until trace recovery can no longer repeat the write
    fn write_file(&self, op: JavaNative, path: &Atom, data: Vec<u8>) -> R<()> {
        let writer = file_writer(op)
            .ok_or_else(|| Fault::unsupported(format!("{} writes no file", op.name())))?;
        if self.stage.get() == Stage::Ordered {
            if !op.id().runtime_writer() || !self.authority.is_live() {
                return Err(Fault::unsupported("runtime write without an ordered check"));
            }
            let shown = path.as_str();
            let path = self.path(shown, &op.name())?;
            if writer == FileWriter::Json {
                let host = self.host(&op.name(), "checking the JSON destination")?;
                self.check_open(host, writer, &path, shown)?;
            }
            return self.hold(PendingWrite {
                path,
                data,
                mode: write_mode(writer),
                create_parents: writer.creates_parents(),
                by: HeldBy::Search,
            });
        }
        self.write_now(op, writer, path.as_str(), &data)
    }

    /// Holds `w` until finalization, within the search's memory budget
    fn hold(&self, w: PendingWrite) -> R<()> {
        let bytes = w.data.capacity().saturating_add(w.path.capacity()) as u64;
        let label = || "pending runtime file writes".to_string();
        self.limits.memory.admit_value_growth(bytes, label)?;
        self.output
            .pending_writes
            .borrow_mut()
            .push(w, Some(&self.limits.memory), label)?;
        self.limits.memory.record_growth(bytes);
        Ok(())
    }

    /// Runs `write` and makes every write it holds a trace dump's
    pub(super) fn holding_trace_dump<T>(&self, write: impl FnOnce() -> R<T>) -> R<T> {
        let first = self.output.pending_writes.borrow().len();
        let written = write()?;
        for w in &mut self.output.pending_writes.borrow_mut()[first..] {
            w.by = HeldBy::TraceDump;
        }
        Ok(written)
    }

    /// Checks the destinations while the search memory budget still applies
    pub(crate) fn prepare_writes(&self) -> R<PendingWrites> {
        let writes = self.output.pending_writes.take();
        if writes.is_empty() {
            return Ok(PendingWrites(writes));
        }
        let host = self.host("a runtime write", "checking where it writes")?;
        file::check_destinations(
            writes.iter().map(PendingWrite::pending),
            &self.limits.memory,
            |p| host.probe_write(p),
        )?;
        Ok(PendingWrites(writes))
    }

    /// Java reports an open failure in the evaluating operator even when we hold its bytes
    fn check_open(&self, host: &HostServices, writer: FileWriter, p: &Path, shown: &str) -> R<()> {
        if self.directory_at(host.reads(), p)? {
            return Err(Fault::eval(writer.unopened(shown, Unopened::Directory)));
        }
        if writer == FileWriter::Json && host.write_denied(p) {
            return Err(Fault::eval(
                writer.unopened(shown, Unopened::PermissionDenied),
            ));
        }
        Ok(())
    }

    fn write_now(&self, op: JavaNative, writer: FileWriter, path: &str, data: &[u8]) -> R<()> {
        let name = op.name();
        let short = name.rsplit('!').next().unwrap_or(&name);
        let p = self.path(path, short)?;
        // CSV, Json and CBOR writers return TRUE on success, unlike Serialize and IOExec
        if self.stage.get() == Stage::Startup
            && let Some(host) = self.authority.host()
            && host.startup_write(&p) == StartupWrite::Committed
        {
            return Ok(());
        }
        self.write_opened(op, writer, path, &p, || (data, ()))
    }

    /// Check the open before encoding. The writer can truncate a file even
    /// when encoding fails, so the conversion result travels with the bytes
    fn write_opened<T, B: AsRef<[u8]>>(
        &self,
        op: JavaNative,
        writer: FileWriter,
        path: &str,
        p: &Path,
        encode: impl Fn() -> (B, T),
    ) -> R<T> {
        self.write_with(op, p, path, |granted| {
            self.check_open(granted.host(), writer, p, path)?;
            let reads = granted.host().reads();
            if !writer.creates_parents() && self.parent_of(op, reads, p, path)? == Parent::Missing {
                return Err(Fault::eval(writer.unopened(path, Unopened::NoParent)));
            }
            let (data, result) = encode();
            granted
                .write_bytes(
                    p,
                    data.as_ref(),
                    write_mode(writer),
                    writer.creates_parents(),
                )
                .map_err(|e| {
                    let name = op.name();
                    let short = name.rsplit('!').next().unwrap_or(&name);
                    Fault::Internal(format!("{short}: {}: {e}", p.display()))
                })?;
            Ok(result)
        })
    }
}

impl<'p> Machine<'p> {
    /// The bytes [`HostServices::file_was`] found at `p`, or the error reading them gives
    fn bytes_of(&self, p: &Path, was: FileWas, op: &str) -> R<Vec<u8>> {
        match was {
            FileWas::Bytes(b) => Ok(b),
            FileWas::Missing => Err(Fault::eval(format!(
                "{op}: {}: No such file or directory (os error 2)",
                p.display()
            ))),
            FileWas::Dir => Err(Fault::eval(format!(
                "{op}: {}: Is a directory (os error 21)",
                p.display()
            ))),
            FileWas::Unreadable(e) => Err(Fault::eval(format!("{op}: {}: {e}", p.display()))),
        }
    }

    /// A staged dump has neither TLC's visible name nor its buffered contents
    fn check_dump_read(&self, host: &HostReads, path: &Path) -> R<()> {
        if let Some(dump) = &self.prog.dump {
            for target in [&dump.shown, &dump.path] {
                if file::same_path(path, &host.absolute(target), &mut |p| host.identity(p))? {
                    let flag = match dump.format {
                        crate::DumpFormat::Dot { .. } => "--dump-dot",
                        crate::DumpFormat::States => "--dump-states",
                    };
                    return Err(Fault::unsupported(format!(
                        "reading the active {flag} destination {}",
                        dump.shown.display()
                    )));
                }
            }
        }
        Ok(())
    }

    /// What file `p` holds, looked at without opening anything a read would consume: a
    /// pipe, socket or device gives what it reads to one reader, and a speculative check, or
    /// one that may read it more or fewer times than TLC, would take input TLC or the
    /// pipeline after it reads, so tier 0 refuses one before it opens it
    fn read_was(&self, p: &Path, op: &str) -> R<FileWas> {
        self.log_shared(|| crate::eval::Shared::FileRead);
        let host = self.reads(op, &format!("reading {}", p.display()))?;
        self.check_dump_read(host, p)?;
        if host.is_special(p) {
            return Err(Fault::unsupported(format!(
                "{op} reading {}, which is no regular file, so reading it takes what it holds from every later reader",
                p.display()
            )));
        }
        host.file_was(p).overlay(
            p,
            self.output
                .pending_writes
                .borrow()
                .iter()
                .map(PendingWrite::pending),
            |p| host.identity(p),
        )
    }

    fn pending_directory(&self, host: &HostReads, p: &Path) -> R<bool> {
        for w in self.output.pending_writes.borrow().iter() {
            if w.pending()
                .creates_directory(p, &mut |p| host.identity(p))?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `p` is a directory once the writes the check holds have landed, as TLC, which
    /// made them already, finds it
    fn directory_at(&self, host: &HostReads, p: &Path) -> R<bool> {
        self.log_shared(|| crate::eval::Shared::FileRead);
        self.check_dump_read(host, p)?;
        Ok(host.is_dir(p) || self.pending_directory(host, p)?)
    }

    /// The directory a writer that makes none opens `p` in, once the writes the check holds
    /// have landed; one that is neither there nor missing, such as a file, is refused, since
    /// Java's error for it is not modelled
    fn parent_of(&self, op: JavaNative, host: &HostReads, p: &Path, shown: &str) -> R<Parent> {
        let Some(dir) = p.parent().filter(|d| !d.as_os_str().is_empty()) else {
            return Ok(Parent::Present);
        };
        if self.directory_at(host, dir)? {
            return Ok(Parent::Present);
        }
        let held = FileWas::Missing.overlay(
            dir,
            self.output
                .pending_writes
                .borrow()
                .iter()
                .map(PendingWrite::pending),
            |p| host.identity(p),
        )?;
        match (host.identity(dir), held) {
            (file::Identity::Missing { .. }, FileWas::Missing) => Ok(Parent::Missing),
            _ => Err(Fault::unsupported(format!(
                "{} writes {shown}, in {}, which is no directory",
                op.name(),
                dir.display()
            ))),
        }
    }

    /// A missing JSON file raises the override's IOException at the first use
    fn read_json(&self, path: &str, op: JavaNative, method: &str) -> R<String> {
        self.read_if_exists(path, op.id().operator().name)?.ok_or_else(|| {
            Fault::Method(format!(
                "Attempted to apply the operator overridden by the Java method\n\
                 public static tlc2.value.IValue tlc2.overrides.Json.{method}(tlc2.value.impl.StringValue) throws java.io.IOException,\n\
                 but it produced the following error:\n{path} (No such file or directory)"
            ))
        })
    }

    /// The text of file `path`, or `None` when nothing is there, read once, as a pipe gives
    /// its text only to the first reader
    fn read_if_exists(&self, path: &str, op: &str) -> R<Option<String>> {
        let p = self.path(path, op)?;
        match self.read_was(&p, op)? {
            FileWas::Missing => Ok(None),
            was => utf8(self.bytes_of(&p, was, op)?, &p, op).map(Some),
        }
    }

    /// CSVWrite: the sequence's members, each as TLC prints it, formatted into the template
    /// and appended as a line
    fn csv_write(&self, template: &str, v: &Value, path: &Atom) -> R<Value> {
        let line = formats::csv_write(template, v, self.budget())?;
        self.write_file(JavaNative::CsvWrite, path, line.into_bytes())?;
        Ok(Value::TRUE)
    }

    /// CSVWriteRecord: the record's field names (when `headers` holds) and then its values,
    /// each as TLC prints it, joined by `delim`, appended as lines in TLC's order of the names
    fn csv_write_record(&self, r: &Value, delim: &str, headers: bool, path: &Atom) -> R<Value> {
        let text = formats::csv_write_record(r, delim, headers, self.budget())?;
        self.write_file(JavaNative::CsvWriteRecord, path, text.into_bytes())?;
        Ok(Value::TRUE)
    }

    /// CSVRead: each line of the file, split where Java's `String.split` splits it on
    /// `delim`, as a record of `columns`; `<<>>` for a file that does not exist
    fn csv_read(&self, columns: &Value, delim: &str, path: &str) -> R<Value> {
        let Some(cols) = self.to_tuple(columns)? else {
            return Err(Fault::eval(format!(
                "CSVRead of the columns {columns}, which are not a sequence"
            )));
        };
        // the Java reads the columns' names only once it has a file to read
        let Some(text) = self.read_if_exists(path, "CSVRead")? else {
            return Ok(Value::empty_seq());
        };
        let names = cols
            .iter()
            .map(|c| match c {
                Value::Str(n) => Ok(n.clone()),
                _ => Err(Fault::eval(format!(
                    "CSVRead of the column {c}, which is no string"
                ))),
            })
            .collect::<R<Vec<Atom>>>()?;
        let lines = formats::java_lines(&text);
        formats::csv_names_shared(&names, lines.len())?;
        let mut out = Vec::new();
        for line in lines {
            let vals = formats::java_split(line, delim)?;
            // TLC's Java pairs the names and the values as given, which leaves a record it
            // cannot use when their counts differ
            if vals.len() != names.len() {
                return Err(Fault::unsupported(format!(
                    "CSVRead of a line with {} fields for {} columns, which TLC's Java leaves malformed",
                    vals.len(),
                    names.len()
                )));
            }
            let i = &self.prog.interner;
            out.push(if names.is_empty() {
                Value::empty_seq()
            } else {
                Value::insertion_record(
                    names
                        .iter()
                        .cloned()
                        .zip(vals.iter().map(|v| Value::Str(i.atom(v))))
                        .collect(),
                    self.budget(),
                )?
            });
        }
        Value::seq(out, self.budget())
    }

    /// FromCBOR: the value a sequence of bytes encodes
    fn decode_cbor(&self, v: &Value) -> R<Value> {
        let not_bytes = || {
            Fault::eval(format!(
                "The argument of FromCBOR should be a sequence of integers in 0..255, but instead it is: {v}"
            ))
        };
        let Value::Seq(xs, _) = v else {
            return Err(not_bytes());
        };
        let bytes = xs
            .iter()
            .map(|x| match x {
                Value::Int(b) => u8::try_from(*b).map_err(|_| not_bytes()),
                _ => Err(not_bytes()),
            })
            .collect::<R<Vec<u8>>>()?;
        cbor::from_cbor(
            &bytes,
            &self.prog.interner,
            &|m| self.has_model(m),
            self.budget(),
        )
    }

    /// Whether model value `m` exists for CBOR's decoder: the cfg defines it or a
    /// `TLCModelValue` call made it
    fn has_model(&self, m: &str) -> bool {
        self.prog.model_values.contains(m) || self.startup.made_models.borrow().contains(m)
    }

    /// CBORDeserialize: the value a file's bytes encode
    fn cbor_deserialize(&self, path: &str) -> R<Value> {
        let op = format!("CBORDeserialize could not read {path}");
        let p = self.path(path, "CBORDeserialize")?;
        let bytes = match self.read_was(&p, "CBORDeserialize")? {
            FileWas::Missing => {
                return Err(Fault::eval(format!("{op}: the file does not exist.")));
            }
            FileWas::Dir => {
                return Err(Fault::eval(format!(
                    "{op}: java.io.IOException: Is a directory"
                )));
            }
            was => self.bytes_of(&p, was, "CBORDeserialize")?,
        };
        cbor::decode(
            &bytes,
            &op,
            &self.prog.interner,
            &|m| self.has_model(m),
            self.budget(),
        )
    }

    /// The state record `rec` of the trace rebuilt as a new record, unnormalized in the
    /// variables' order as TLC builds it
    fn fresh_state_record(&self, rec: &Value) -> R<Value> {
        let Value::Rec(fs, _) = rec else {
            return Ok(rec.clone());
        };
        let i = &self.prog.interner;
        let vals = self
            .prog
            .hir
            .vars
            .iter()
            .map(|name| {
                let a = i.atom(name);
                fs.iter()
                    .find(|(k, _)| *k == a)
                    .map(|(_, v)| v.clone())
                    .ok_or_else(|| Fault::eval(format!("a trace state without {name}")))
            })
            .collect::<R<Vec<Value>>>()?;
        self.state_record(&vals)
    }

    /// The record IOUtils' process and serialization operators give, its fields in the Java's
    /// order; [`Machine::java`] refuses it whole where that order is not TLC's order of their
    /// names, as every such record shares the Java's one array of names, which normalizing
    /// any of them would reorder under the others
    fn exec_record(&self, exit: i64, stdout: &str, stderr: &str) -> R<Value> {
        let i = &self.prog.interner;
        Value::insertion_record(
            vec![
                (i.atom("exitValue"), Value::Int(exit)),
                (i.atom("stdout"), Value::Str(i.atom(stdout))),
                (i.atom("stderr"), Value::Str(i.atom(stderr))),
            ],
            self.budget(),
        )
    }

    /// Refuses `op`'s result record taken whole where TLC's order of the names `exitValue`,
    /// `stdout`, `stderr` is not the Java's. Every such record shares one static array of
    /// those names, which normalizing any of them sorts in place under all the others, whose
    /// values then pair with the wrong names
    fn result_order(&self, op: JavaNative) -> R<()> {
        let i = &self.prog.interner;
        let names = [i.atom("exitValue"), i.atom("stdout"), i.atom("stderr")];
        if names[0] < names[1] && names[1] < names[2] {
            return Ok(());
        }
        Err(Fault::unsupported(format!(
            "{}'s result record taken whole, which TLC holds with its fields in the Java's order exitValue, stdout, stderr, unlike its order of those names here (reading one field is computed)",
            op.name()
        )))
    }

    /// IOUtils' process operators: runs `cmd`, a sequence of strings, each first formatted
    /// with `params` as Java's `String.format` does for the template operators, in the
    /// working directory with the environment plus `vars`, and gives its exit value and output
    fn exec(
        &self,
        op: JavaNative,
        vars: Option<&Value>,
        cmd: &Value,
        cmd_expr: &'p Expr,
        params: Option<(&Value, &'p Expr)>,
        env: &Env<'p>,
    ) -> R<Value> {
        let name = op.name();
        let short = name.rsplit('!').next().unwrap_or(&name).to_string();
        // the Java takes the command and its parameters only as tuples
        for (v, e) in std::iter::once((cmd, cmd_expr)).chain(params) {
            match self.held_if_ambiguous(v, e, env) {
                Held::Function => {
                    return Err(Fault::eval(format!(
                        "The argument of {short} should be a sequence, but instead it is:\n{v}"
                    )));
                }
                Held::Unknown => return Err(unheld(op, v)),
                Held::Plain => {}
            }
        }
        let strings = |v: &Value| -> R<Vec<String>> {
            let Value::Seq(xs, _) = v else {
                return Err(Fault::eval(format!(
                    "{short} of {v}, which is not a sequence of strings"
                )));
            };
            xs.iter()
                .map(|x| match x {
                    Value::Str(s) => Ok(s.as_str().to_string()),
                    _ => Err(Fault::eval(format!(
                        "{short} of {v}, which holds {x}, not a string"
                    ))),
                })
                .collect()
        };
        let mut argv = strings(cmd)?;
        if let Some((ps, _)) = params {
            let ps = strings(ps)?;
            for a in &mut argv {
                *a = formats::java_format(a, &ps).map_err(|f| match f {
                    Fault::Eval(m) => Fault::eval(m.replacen("CSVWrite", &short, 1)),
                    f => f,
                })?;
            }
        }
        let vars = vars
            .map(|v| concrete_function(v, self.budget()))
            .transpose()?;
        let vars: Vec<(String, String)> = match vars.as_deref() {
            None => Vec::new(),
            Some(Value::Rec(fs, _)) => fs
                .iter()
                // TLC passes a string as it is and any other value as it prints it
                .map(|(k, v)| {
                    let v = match v {
                        Value::Str(s) => s.as_str().to_string(),
                        v => v.to_tla_string(self.budget())?,
                    };
                    Ok((k.as_str().to_string(), v))
                })
                .collect::<R<_>>()?,
            Some(Value::Seq(xs, _)) if xs.is_empty() => Vec::new(),
            Some(e) => {
                return Err(Fault::eval(format!(
                    "{short} of the environment {e}, which is not a record"
                )));
            }
        };
        if argv.is_empty() {
            return Err(Fault::eval(format!("{short} of an empty command")));
        }
        if cfg!(not(unix)) {
            // Java's launcher finds and starts a program its own way there (`PATHEXT`, `cmd`
            // for a script, names whose case it ignores), which this does not reproduce
            return Err(Fault::unsupported(format!(
                "{short} running {} on this system, where Java's launcher finds and starts programs otherwise than on Unix",
                argv[0]
            )));
        }
        let (host, grant) = self.process_grant(op, &format!("runs {}", argv.join(" ")))?;
        let Some(program) = host.program(&argv[0]) else {
            return Err(Fault::eval(format!(
                "{short}: Cannot run program \"{}\": error=2, No such file or directory",
                argv[0]
            )));
        };
        let args: Vec<_> = argv[1..].iter().map(Into::into).collect();
        let env: Vec<_> = vars
            .into_iter()
            .map(|(k, v)| (k.into(), Some(v.into())))
            .collect();
        let out = host
            .run(grant, program.as_os_str(), &args, &env, &mut || {
                self.output.changed_world.set(true)
            })
            .map_err(Fault::unsupported)?
            .map_err(|e| {
                Fault::eval(format!("{short}: Cannot run program \"{}\": {e}", argv[0]))
            })?;
        self.exec_record(
            out.exit,
            &String::from_utf8_lossy(&out.stdout),
            &String::from_utf8_lossy(&out.stderr),
        )
    }

    /// Evaluates argument `a` of `op`, an operator whose Java turns an argument's error into
    /// its result record
    fn caught_arg(&self, op: JavaNative, a: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.eval(a, env, cx).map_err(|f| caught(op, f))
    }

    /// The TXT options of Serialize or Deserialize, or the record the Java gives for them:
    /// `Err` holds what the operator gives instead
    fn txt_options(
        &self,
        op: JavaNative,
        opts: &Value,
        e: &'p Expr,
        env: &Env<'p>,
    ) -> R<Result<formats::TxtOptions, Value>> {
        let name = op.name();
        let short = name.rsplit('!').next().unwrap_or(&name).to_string();
        match self.held_if_ambiguous(opts, e, env) {
            Held::Function => {
                return Ok(Err(self.exec_record(1,
                    "",
                    &format!(
                        "{short} error invalid parameters: java.lang.ClassCastException: class tlc2.value.impl.FcnRcdValue cannot be cast to class tlc2.value.impl.RecordValue (tlc2.value.impl.FcnRcdValue and tlc2.value.impl.RecordValue are in unnamed module of loader 'app')"
                    ),
                )?));
            }
            Held::Unknown => return Err(unheld(op, opts)),
            Held::Plain => {}
        }
        match formats::txt_options(opts, &short, self.budget())? {
            Some(o) => Ok(Ok(o)),
            None => Err(Fault::unsupported(format!(
                "{name} of the options {opts}, which TLC's Java does not read as the TXT format"
            ))),
        }
    }

    /// IOUtils' Serialize in the TXT format, which writes string `v` to `dest` with the
    /// options' charset and open options and reports how that went
    fn serialize(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let op = JavaNative::Serialize;
        // the Java reads the options first
        let opts = self.caught_arg(op, &args[2], env, cx)?;
        let txt = match self.txt_options(op, &opts, &args[2], env)? {
            Ok(t) => t,
            Err(record) => return Ok(record),
        };
        // the Java casts the open options to a tuple
        if let Some(a) = self.prog.interner.get("openOptions") {
            match self.held_field(&args[2], env, &a, 0) {
                Held::Plain => {}
                _ => {
                    return Err(Fault::unsupported(
                        "Serialize's open options, which the interpreter cannot tell TLC holds as a tuple rather than a function",
                    ));
                }
            }
        }
        let payload = self.caught_arg(op, &args[0], env, cx)?;
        let dest = self.caught_arg(op, &args[1], env, cx)?;
        let (Value::Str(payload), Value::Str(path)) = (&payload, &dest) else {
            return Err(Fault::unsupported(format!(
                "Serialize of {payload} to {dest}, which TLC's Java fails to cast with an exception text the interpreter does not reproduce"
            )));
        };
        let (payload, path) = (payload.as_str(), path.as_str());
        let Some(open) = &txt.open else {
            return Err(Fault::unsupported(
                "Serialize's open options, which TLC's Java fails on with an exception text the interpreter does not reproduce",
            ));
        };
        if !txt.charset_holds(payload) {
            return Err(Fault::unsupported(
                "Serialize of characters outside its charset, which Java replaces in a way the interpreter does not reproduce",
            ));
        }
        let failed = |m: String| {
            self.exec_record(1, "", &format!("Serialize error writing to the file: {m}"))
        };
        let mut set: Vec<&str> = Vec::new();
        for o in open {
            match formats::OPEN_OPTIONS.iter().find(|x| **x == o.as_str()) {
                Some(x) => {
                    if !set.contains(x) {
                        set.push(x);
                    }
                }
                None => {
                    return failed(format!(
                        "java.lang.IllegalArgumentException: No enum constant java.nio.file.StandardOpenOption.{o}"
                    ));
                }
            }
        }
        // Files.writeString opens with CREATE, TRUNCATE_EXISTING and WRITE when given none
        if set.is_empty() {
            set.extend(["CREATE", "TRUNCATE_EXISTING", "WRITE"]);
        }
        let has = |o: &str| set.contains(&o);
        if has("READ") {
            return failed("java.lang.IllegalArgumentException: READ not allowed".into());
        }
        if has("APPEND") && has("TRUNCATE_EXISTING") {
            return failed(
                "java.lang.IllegalArgumentException: APPEND + TRUNCATE_EXISTING not allowed".into(),
            );
        }
        // options that change how the file is kept on disk, not what it holds
        if has("DELETE_ON_CLOSE") || has("SPARSE") || has("SYNC") || has("DSYNC") {
            return Err(Fault::unsupported(format!(
                "Serialize with the open options {open:?}, which change how the file is kept on disk"
            )));
        }

        let p = match self.path(path, "Serialize") {
            Ok(p) => p,
            Err(f @ Fault::Unsupported(_)) => return Err(f),
            Err(_) => return failed(format!("java.nio.file.NoSuchFileException: {path}")),
        };
        self.write_with(op, &p, path, |granted| {
            self.serialize_file(granted, &p, path, payload, has, failed)
        })
    }

    fn serialize_file(
        &self,
        granted: GrantedWrite<'_>,
        p: &Path,
        path: &str,
        payload: &str,
        has: impl Fn(&str) -> bool,
        failed: impl Fn(String) -> R<Value>,
    ) -> R<Value> {
        let host = granted.host();
        // Java writes without reading what was there, where reading a pipe would take it
        let was = self.read_was(p, "Serialize")?;
        let is_dir = was == FileWas::Dir;
        // Java writes bytes without decoding what was there, so any bytes may be replaced;
        // it reads none, so a file it may write but not read takes a write that replaces or
        // extends it whole
        let whole = has("TRUNCATE_EXISTING") || has("APPEND");
        let prior = match was {
            // CREATE_NEW finds the link itself and makes nothing where it leads
            FileWas::Missing if has("CREATE_NEW") && host.reads().is_link(p) => {
                return failed(format!("java.nio.file.FileAlreadyExistsException: {path}"));
            }
            FileWas::Missing => None,
            FileWas::Dir => Some(Vec::new()),
            FileWas::Bytes(b) => Some(b),
            FileWas::Unreadable(_) if whole || has("CREATE_NEW") || host.write_denied(p) => {
                Some(Vec::new())
            }
            FileWas::Unreadable(e) => {
                return Err(Fault::unsupported(format!(
                    "Serialize over part of {}, which the interpreter cannot read to keep the rest: {e}",
                    p.display()
                )));
            }
        };
        let missing_dir = || {
            self.parent_of(JavaNative::Serialize, host.reads(), p, path)
                .map(|parent| parent == Parent::Missing)
        };
        match &prior {
            None if !(has("CREATE") || has("CREATE_NEW")) || missing_dir()? => {
                return failed(format!("java.nio.file.NoSuchFileException: {path}"));
            }
            Some(_) if has("CREATE_NEW") => {
                return failed(format!("java.nio.file.FileAlreadyExistsException: {path}"));
            }
            Some(_) if is_dir => {
                return failed(format!(
                    "java.nio.file.FileSystemException: {path}: Is a directory"
                ));
            }
            // a file this user may not write, which Java opens and fails on
            _ if host.write_denied(p) => {
                return failed(format!("java.nio.file.AccessDeniedException: {path}"));
            }
            _ => {}
        }
        // without APPEND or TRUNCATE_EXISTING the payload overwrites the file from its start
        // and leaves what lies past it
        let bytes = payload.as_bytes();
        let (data, append) = match prior {
            Some(_) if has("APPEND") => (bytes.to_vec(), true),
            Some(old) if !has("TRUNCATE_EXISTING") && old.len() > bytes.len() => {
                ([bytes, &old[bytes.len()..]].concat(), false)
            }
            _ => (bytes.to_vec(), false),
        };
        let mode = if append {
            WriteMode::Append
        } else {
            WriteMode::Replace
        };
        let r = granted.write_bytes(p, &data, mode, false);
        r.map_err(|e| Fault::unsupported(format!("Serialize: {}: {e}", p.display())))?;
        self.exec_record(0, "Finish writing to the file with success!", "")
    }

    /// IOUtils' Deserialize in the TXT format: the file's text as `stdout`, or the error
    /// reading it gave
    fn deserialize(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let op = JavaNative::Deserialize;
        let opts = self.caught_arg(op, &args[1], env, cx)?;
        let txt = match self.txt_options(op, &opts, &args[1], env)? {
            Ok(t) => t,
            Err(record) => return Ok(record),
        };
        let src = self.caught_arg(op, &args[0], env, cx)?;
        let Value::Str(path) = &src else {
            return Err(Fault::unsupported(format!(
                "Deserialize of {src}, which TLC's Java fails to cast with an exception text the interpreter does not reproduce"
            )));
        };
        let path = path.as_str();
        let failed = |m: String| {
            self.exec_record(
                1,
                "",
                &format!("Deserialize error reading from the file: {m}"),
            )
        };
        let missing = || failed(format!("java.nio.file.NoSuchFileException: {path}"));
        let p = match self.path(path, "Deserialize") {
            Ok(p) => p,
            Err(Fault::Eval(_)) => return missing(),
            Err(f) => return Err(f),
        };
        match self.read_was(&p, "Deserialize")? {
            FileWas::Missing => missing(),
            FileWas::Dir => failed("java.io.IOException: Is a directory".into()),
            FileWas::Bytes(bytes) => match String::from_utf8(bytes) {
                Ok(text) if txt.charset_holds(&text) => self.exec_record(0, &text, ""),
                Err(e) if !txt.ascii => failed(format!(
                    "java.nio.charset.MalformedInputException: Input length = {}",
                    formats::java_malformed_len(e.as_bytes())
                )),
                _ => Err(Fault::unsupported(
                    "Deserialize of characters outside its charset, whose Java error the interpreter does not reproduce",
                )),
            },
            FileWas::Unreadable(e) => Err(Fault::unsupported(format!(
                "Deserialize of {}, which reading fails on with an error whose Java text the interpreter does not reproduce: {e}",
                p.display()
            ))),
        }
    }

    /// A sequence may still stand for a function on 1..n. Records carry their Java class
    fn held_if_ambiguous(&self, v: &Value, e: &'p Expr, env: &Env<'p>) -> Held {
        match v {
            Value::Seq(..) => self.held(e, env, 0),
            Value::Rec(_, RecordForm::Function) | Value::Fun(..) | Value::LazyFun(_) => {
                Held::Function
            }
            _ => Held::Plain,
        }
    }

    /// The expression and environment `e` stands for one step on: the body of the
    /// definition or LET it names, the argument a parameter was passed, or a LET's body
    fn follow(&self, e: &'p Expr, env: &Env<'p>) -> Option<(&'p Expr, Env<'p>)> {
        match &e.kind {
            ExprKind::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Arg(x, xenv, _) | Binding::Thunk(x, xenv) => Some((x, xenv.clone())),
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        Some((&d.body, Some(frame.clone())))
                    }
                    _ => None,
                }
            }
            ExprKind::Call(id, args) => {
                let op = &self.prog.hir.ops[*id];
                if op.params.is_empty() {
                    return Some((&op.body, None));
                }
                let slots = self.unevaluated(args, &op.params, env)?;
                Some((&op.body, push(&None, slots)))
            }
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Let(d, ..) if !d.params.is_empty() => {
                        let slots = self.unevaluated(args, &d.params, env)?;
                        Some((&d.body, push(&Some(frame.clone()), slots)))
                    }
                    Binding::Op(Closure::Lambda(l, lenv)) => {
                        let slots = self.unevaluated(args, &vec![0; args.len()], env)?;
                        Some((&l.body, push(lenv, slots)))
                    }
                    Binding::Op(Closure::Global(id)) => {
                        let op = &self.prog.hir.ops[*id];
                        let slots = self.unevaluated(args, &op.params, env)?;
                        Some((&op.body, push(&None, slots)))
                    }
                    _ => None,
                }
            }
            ExprKind::Let(g, body) => Some((body, let_frame(g, env, LetFrom::Expression))),
            _ => None,
        }
    }

    /// A frame binding `args` to parameters of arities `params` without evaluating them
    fn unevaluated(
        &self,
        args: &'p [Expr],
        params: &[u32],
        env: &Env<'p>,
    ) -> Option<Vec<Binding<'p>>> {
        if args.len() != params.len() {
            return None;
        }
        args.iter()
            .zip(params)
            .map(|(a, &k)| match k {
                0 => Some(Binding::Arg(a, env.clone(), crate::eval::Memo::default())),
                _ => self.operator_argument(a, env).ok().map(Binding::Op),
            })
            .collect()
    }

    /// Whether TLC holds the value of `e` as a function: a function constructor, `:>` or
    /// `@@`, or an EXCEPT of one, through definitions, LETs and arguments; a tuple, record,
    /// the Sequences operators' results and the Java's own are not, and anything else tier
    /// 0 cannot tell
    fn held(&self, e: &'p Expr, env: &Env<'p>, depth: u32) -> Held {
        if depth > HELD_DEPTH {
            return Held::Unknown;
        }
        match &e.kind {
            ExprKind::FuncCons(..) | ExprKind::Builtin(BuiltinId::ColonGt | BuiltinId::AtAt, _) => {
                Held::Function
            }
            ExprKind::Tuple(_) | ExprKind::Record(_) | ExprKind::Lit(_) | ExprKind::Const(_) => {
                Held::Plain
            }
            // these overrides can return a function on 1..n that looks like a tuple
            ExprKind::Builtin(
                BuiltinId::Java(
                    JavaNative::TlcGetOrDefault
                    | JavaNative::IoDeserialize
                    | JavaNative::FromCbor
                    | JavaNative::CborDeserialize,
                ),
                _,
            ) => Held::Unknown,
            ExprKind::Builtin(
                BuiltinId::Append
                | BuiltinId::Tail
                | BuiltinId::SubSeq
                | BuiltinId::Concat
                | BuiltinId::SelectSeq
                | BuiltinId::SortSeq
                | BuiltinId::Java(_),
                _,
            ) => Held::Plain,
            ExprKind::Except(base, _) => self.held(base, env, depth + 1),
            ExprKind::If(_, a, b) => {
                self.held(a, env, depth + 1)
                    .join(self.held(b, env, depth + 1))
            }
            ExprKind::Case(arms, other) => {
                let mut h: Option<Held> = None;
                for x in arms.iter().map(|(_, x)| x).chain(other.as_deref()) {
                    let hx = self.held(x, env, depth + 1);
                    h = Some(h.map_or(hx, |h| h.join(hx)));
                }
                h.unwrap_or(Held::Unknown)
            }
            _ => match self.follow(e, env) {
                Some((x, xenv)) => self.held(x, &xenv, depth + 1),
                None => Held::Unknown,
            },
        }
    }

    /// `e` followed through definitions, LETs and arguments as far as they go
    fn resolve(&self, e: &'p Expr, env: Env<'p>, depth: u32) -> Option<(&'p Expr, Env<'p>)> {
        let (mut e, mut env) = (e, env);
        for _ in depth..=HELD_DEPTH {
            match self.follow(e, &env) {
                Some((x, xenv)) => (e, env) = (x, xenv),
                None => return Some((e, env)),
            }
        }
        None
    }

    /// [`Self::held`] of field `field` of the record `e` builds
    fn held_field(&self, e: &'p Expr, env: &Env<'p>, field: &Atom, depth: u32) -> Held {
        if depth > HELD_DEPTH {
            return Held::Unknown;
        }
        match &e.kind {
            ExprKind::Record(fs) => fs
                .iter()
                .find(|(n, _)| self.prog.atom(*n) == field)
                .map_or(Held::Unknown, |(_, x)| self.held(x, env, depth + 1)),
            ExprKind::Except(base, ups) => {
                for (path, x) in ups.iter().rev() {
                    match path.as_slice() {
                        [PathEl::Field(f)] if self.prog.atom(*f) == field => {
                            // the new value is in a frame of its own, `@`, which is the old
                            // value, whose form is not followed
                            let at = push(env, vec![Binding::Val(Value::TRUE)]);
                            return self.held(x, &at, depth + 1);
                        }
                        [PathEl::Field(f), ..] if self.prog.atom(*f) == field => {
                            return Held::Unknown;
                        }
                        [PathEl::Field(_), ..] => {}
                        _ => return Held::Unknown,
                    }
                }
                self.held_field(base, env, field, depth + 1)
            }
            _ => match self.follow(e, env) {
                Some((x, xenv)) => self.held_field(x, &xenv, field, depth + 1),
                None => Held::Unknown,
            },
        }
    }
}

/// The refusal of `v` passed to `op`, whose Java takes only a tuple or record, where tier 0
/// cannot tell whether TLC holds it as a function
fn unheld(op: JavaNative, v: &Value) -> Fault {
    Fault::unsupported(format!(
        "{} of {v}, which TLC's Java takes only as a tuple or record, where the interpreter cannot tell whether TLC holds it as a function",
        op.name()
    ))
}

/// A sequence of bytes, as ToCBOR gives one
fn bytes_tuple(bytes: Vec<u8>, budget: Budget<'_>) -> R<Value> {
    Ok(Value::tuple(budget.items_from(
        bytes.len(),
        bytes.into_iter().map(|b| Value::Int(b.into())),
    )?))
}

impl<'p> Machine<'p> {
    /// [`Self::java`], where an operator that reads or acts outside the spec may run: not in
    /// a trace label's arguments, which TLC never evaluates, nor among the entries of a
    /// function built in full, which TLC evaluates only at the entries it applies
    /// `TLCExt!AssertError(err, exp)`: TLC requires `err` to be a string literal at the call
    /// site (rejecting computed strings before evaluating `exp`), and returns `TRUE` iff
    /// evaluating `exp` raises a TLC evaluation/module/assert error whose message equals `err`.
    fn assert_error(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let want = match &args[0].kind {
            ExprKind::Lit(Literal::Str(s)) => self.prog.atom(*s),
            _ => {
                return Err(Fault::eval(
                    "In computing AssertError, a non-string literal expression was used as the err of an AssertError(err, exp).",
                ));
            }
        };
        match self.eval(&args[1], env, cx) {
            Ok(_) => Ok(Value::FALSE),
            Err(
                Fault::Eval(m)
                | Fault::Method(m)
                | Fault::Sourced(m)
                | Fault::Undefined(m)
                | Fault::Module(m)
                | Fault::Arithmetic(_, m)
                | Fault::EmptySequence(m)
                | Fault::Overflow(m)
                | Fault::Assert(m),
            ) => {
                if m == want.as_str() {
                    return Ok(Value::TRUE);
                }
                // not every error the interpreter raises is worded as TLC's, so one that
                // differs from `want` may still be TLC's `want`, which makes it TRUE
                Err(Fault::unsupported(format!(
                    "TLCExt!AssertError over an error the interpreter words as \"{m}\", \
                     which TLC may word as the expected \"{}\"",
                    want.as_str()
                )))
            }
            Err(u) => Err(u),
        }
    }

    /// `TLCExt!TLCCache(expr, delay)`: dispatches on the SANY lexical level of `expr` as TLC does:
    /// - action/temporal level: evaluates `expr` directly without evaluating `delay` or caching;
    /// - constant level: evaluates `delay` in the caller's full context `cx` and caches across
    ///   states, admitting and charging map growth against the memory gate;
    /// - state level: evaluates `delay` against the current state only (rejecting `x'`), then
    ///   evaluates `expr` twice without caching, matching default BFS TLC (`TLCStateMut.setCached`
    ///   returns `null`, causing `Tool.java` to fall back to `TLCCache(e, d) == e`).
    fn tlc_cache(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if expr_reaches_cfg_replace(&args[0], env, self.prog.hir.ops.defs()) {
            return Err(Fault::unsupported(
                "TLCExt!TLCCache over an expression referencing a cfg-replaced operator, whose pre-replacement SANY level differs",
            ));
        }
        let key_expr = args[0].id();
        // SANY's level of the expression as written: the definition's parameters and bound
        // names are constants, whatever this run bound them to (`SemanticNode.getLevel`)
        let expr_lvl = *self
            .tlc_cache
            .levels
            .borrow_mut()
            .entry(key_expr)
            .or_insert_with(|| {
                level::expr_level(
                    self.prog.hir.ops.defs(),
                    &args[0],
                    env,
                    LevelSemantics::SanyLexical,
                    Outer::Formal,
                )
            });
        if expr_lvl >= Level::Action {
            return self.eval(&args[0], env, cx);
        }
        if expr_lvl == Level::Constant {
            let closure = self.eval(&args[1], env, cx)?.normalized(self.budget())?;
            return self.once_per_run(CacheKey::Closure(key_expr, closure), || {
                self.eval(&args[0], env, cx)
            });
        }
        // State-level: TLC evaluates the closure against the current state only (no next state),
        // then calls `s0.setCached(key, tool.eval(expr, ...))` which returns `null` on default
        // BFS `TLCStateMut`, causing `Tool.java` to fall back and evaluate `expr` a second time.
        let state_cx = Ctx {
            cur: cx.cur,
            next: crate::eval::St::None,
            primed: false,
            control: cx.control,
        };
        let _closure = self
            .eval(&args[1], env, &state_cx)?
            .normalized(self.budget())?;
        let _first = self.eval(&args[0], env, cx)?;
        self.eval(&args[0], env, cx)
    }

    /// `TLCExt!PickSuccessor(exp)`: mirrors `TLCExt.pickSuccessor`:
    /// - inside `ENABLED`, TLC's `TLCStateFun.fingerPrint()` fails before evaluating `exp`;
    /// - with any unassigned variable in `s1` (when `vars` is non-empty), `TLCStateMut.fingerPrint()`
    ///   fails before evaluating `exp`;
    /// - for a complete successor `s1`, fingerprints `s1` (marking lazy filters listed) and
    ///   returns `TRUE` immediately if already seen; otherwise evaluates `exp` and returns
    ///   `TRUE` if `exp` holds or refuses interactive prompting if `FALSE`.
    fn pick_successor(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if matches!(cx.cur, crate::eval::St::None) {
            return Err(Fault::eval(
                "PickSuccessor cannot be evaluated outside a state",
            ));
        }
        if cx.control.is_enabled() {
            return Err(Fault::eval(
                "TLCStateFun.fingerPrint: PickSuccessor cannot fingerprint an ENABLED witness state",
            ));
        }
        let next_vals: Vec<Value> = if self.prog.hir.vars.is_empty() {
            Vec::new()
        } else {
            match cx.next {
                crate::eval::St::Full(s) => s.to_vec(),
                crate::eval::St::Partial(p)
                    if p.len() >= self.prog.hir.vars.len()
                        && p[..self.prog.hir.vars.len()].iter().all(Option::is_some) =>
                {
                    p[..self.prog.hir.vars.len()]
                        .iter()
                        .map(|o| o.clone().expect("checked all Some"))
                        .collect()
                }
                crate::eval::St::None | crate::eval::St::Partial(_) => {
                    return Err(Fault::eval(
                        "PickSuccessor: successor state is not completely specified",
                    ));
                }
            }
        };
        if self.prog.plan.view.is_some() || self.prog.plan.symmetry.is_some() {
            return Err(Fault::unsupported(
                "TLCExt!PickSuccessor with VIEW or SYMMETRY",
            ));
        }
        // TLC calls `s1.fingerPrint()` before checking `theFPSet.contains(...)`, which
        // caches lazy filter enumerations inside `s1` only when PickSuccessor actually runs.
        for v in &next_vals {
            crate::value::fingerprinted(v);
        }
        // an ALIAS reads the fingerprint set the search left, where a pruned successor is not
        if self.seen_states.borrow().contains(&next_vals) {
            return Ok(Value::TRUE);
        }
        let guard = self.bool(&args[0], env, cx)?;
        if guard {
            return Ok(Value::TRUE);
        }
        Err(Fault::unsupported(
            "PickSuccessor with a FALSE guard requires interactive successor selection",
        ))
    }

    /// `_Possible!_Counts`: mirrors `tlc2.module._Possible.counts`, normalizing each worker's
    /// `"s:_possible"` `FcnRcdValue` register and summing its integer entries across workers,
    /// stopping on non-integer entries, interval-backed functions, or 32-bit integer overflow
    fn possible_counts(&self) -> R<Value> {
        let budget = self.budget();
        if self.stage.get() == Stage::Startup {
            return Value::fun(Vec::new(), Dom::Listed, budget);
        }
        let workers = self.prog.tlc_workers.max(1);
        if matches!(&*self.context(), crate::execution::Context::Running) && workers > 1 {
            return Err(Fault::unsupported(
                "_Possible!_Counts during search with multiple workers",
            ));
        }
        let atom = self.prog.interner.atom(crate::check::POSSIBLE_REGISTER);
        let key = Register::Named(atom.clone());
        let sources = self.named_register_copies(&key, &atom, false, "_Possible!_Counts")?;
        let mut totals: Vec<(Value, i32)> = Vec::new();
        let mut add = |k: Value, v: &Value, mult: u32| -> R<()> {
            let Value::Int(n) = v else {
                return Err(Fault::unsupported(
                    "_Possible!_Counts: non-integer entry in \"s:_possible\"",
                ));
            };
            let n32 = i32::try_from(*n)
                .ok()
                .and_then(|v| i32::try_from(mult).ok().and_then(|m| v.checked_mul(m)))
                .ok_or_else(|| Fault::unsupported("_Possible!_Counts integer overflow"))?;
            if let Some((_, entry)) = totals.iter_mut().find(|(existing, _)| existing == &k) {
                *entry = entry
                    .checked_add(n32)
                    .ok_or_else(|| Fault::unsupported("_Possible!_Counts integer overflow"))?;
            } else {
                totals.push((k, n32));
            }
            Ok(())
        };
        for (val, mult) in sources {
            match &val {
                Value::Fun(kv, Dom::Listed) => {
                    val.normalize_order_in(budget)?;
                    for (k, v) in kv.iter() {
                        add(k.clone(), v, mult)?;
                    }
                }
                Value::Rec(fs, RecordForm::Function) => {
                    val.normalize_order_in(budget)?;
                    for (k, v) in fs.iter() {
                        add(Value::Str(k.clone()), v, mult)?;
                    }
                }
                Value::Seq(xs, Dom::Listed) => {
                    val.normalize_order_in(budget)?;
                    for (idx, v) in xs.iter().enumerate() {
                        add(Value::Int(idx as i64 + 1), v, mult)?;
                    }
                }
                Value::Fun(_, Dom::Interval) | Value::Seq(_, Dom::Interval) => {
                    // `FcnRcdValue` with `intv != null` has `domain == null` in TLC's Java
                    return Err(Fault::unsupported(
                        "_Possible!_Counts: interval-backed function in \"s:_possible\"",
                    ));
                }
                // TLC's `_Possible.counts` inspects only `FcnRcdValue` entries and skips tuples,
                // records, unbuilt lambdas, and non-function values
                Value::Fun(_, Dom::Tuple | Dom::Unbuilt)
                | Value::Seq(_, Dom::Tuple | Dom::Unbuilt)
                | Value::Rec(_, RecordForm::Record)
                | Value::Bool(_)
                | Value::Int(_)
                | Value::Str(_)
                | Value::Model(_)
                | Value::Set(_)
                | Value::Lazy(_)
                | Value::LazyFun(_) => {}
            }
        }
        if totals.is_empty() {
            return Value::fun(Vec::new(), Dom::Listed, budget);
        }
        let entries: Vec<(Value, Value)> = totals
            .into_iter()
            .map(|(k, n)| (k, Value::Int(i64::from(n))))
            .collect();
        Value::fun(entries, Dom::Listed, budget)
    }

    /// `TLCExt!ToTrace(CE)`: TLC accepts only a native `CounterExample` value (returning `<<>>`
    /// during startup/search when no counterexample exists) and rejects ordinary records. When
    /// the argument evaluates to the empty counterexample shape `[state |-> {}, action |-> {}]`
    /// via an expression whose origin cannot be proven (e.g. `Head(<<CounterExample>>)`), refuse
    /// cleanly instead of falsely accepting or rejecting.
    fn to_trace_arg(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let is_ce = self.resolve(&args[0], env.clone(), 0).is_some_and(
            |(e, _)| matches!(&e.kind, ExprKind::Builtin(BuiltinId::Java(JavaNative::CounterExample), a) if a.is_empty()),
        );
        if is_ce {
            return match &*self.context() {
                Context::Running
                | Context::Postcondition(Final {
                    counterexample: Counterexample::Empty,
                    ..
                }) => Ok(Value::empty_seq()),
                Context::Postcondition(Final {
                    counterexample: Counterexample::States(behavior),
                    ..
                }) => Ok(Value::tuple(
                    self.budget().items(behavior.states().to_vec())?,
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::Lasso,
                    ..
                }) => Err(Fault::unsupported(
                    "TLCExt!ToTrace of a temporal property's lasso",
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::SafetyPrefix,
                    ..
                }) => Err(Fault::unsupported(
                    "TLCExt!ToTrace of a safety-temporal violation's trace",
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::Unreadable,
                    ..
                }) => Err(Fault::unsupported(UNREADABLE)),
                Context::Alias(_) => Err(Fault::unsupported(
                    "TLCExt!ToTrace(CounterExample) in an ALIAS",
                )),
            };
        }
        let ce = self.eval(&args[0], env, cx)?;
        let i = &self.prog.interner;
        let is_empty_ce_shape = if let Value::Rec(fs, _) = &ce {
            fs.len() == 2
                && i.get("state").is_some_and(|sa| {
                    fs.iter()
                        .any(|(k, v)| *k == sa && matches!(v, Value::Set(xs) if xs.is_empty()))
                })
                && i.get("action").is_some_and(|aa| {
                    fs.iter()
                        .any(|(k, v)| *k == aa && matches!(v, Value::Set(xs) if xs.is_empty()))
                })
        } else {
            false
        };
        if is_empty_ce_shape {
            return Err(Fault::unsupported(
                "ToTrace of a record whose runtime origin (native CounterExample vs ordinary record) is not tracked",
            ));
        }
        Err(Value::module_fault(
            &ce,
            format!("ToTrace: {ce} is not a TLC CounterExample"),
        ))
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
            crate::value::Lazy::Interval(..)
                | crate::value::Lazy::Product(_)
                | crate::value::Lazy::FunSet(..)
                | crate::value::Lazy::RecSet(_)
                | crate::value::Lazy::Subset(_)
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
            crate::value::Lazy::Subset(_) | crate::value::Lazy::Interval(..) => size(s)?,
            crate::value::Lazy::FunSet(d, r) => {
                size(d)?;
                size(r)?;
            }
            crate::value::Lazy::RecSet(fields) => fields.iter().try_for_each(|(_, v)| size(v))?,
            crate::value::Lazy::Product(sets) => sets.iter().try_for_each(size)?,
            _ => return Ok(None),
        }
        let Some(card) = lazy_card_u128(s, budget)? else {
            return Ok(None);
        };
        if k == 0 {
            return Value::set(Vec::new(), budget, false).map(Some);
        }
        match card {
            LazyCard::Exact(0) => Value::set(Vec::new(), budget, false).map(Some),
            LazyCard::Exact(n) => {
                let take = (k as u128).min(n);
                if take > u128::from(self.prog.max_set_size) {
                    return Err(Fault::eval(format!(
                        "Attempted to construct a set with too many elements (>{}).",
                        self.prog.max_set_size
                    )));
                }
                let take = take as usize;
                // Floyd's algorithm: exact uniform sample of `take` distinct indices in `0..n`.
                let mut chosen = std::collections::HashSet::with_capacity(take);
                for j in (n - take as u128)..n {
                    budget.tick()?;
                    let t = self.draw_below_u128(j + 1);
                    if !chosen.insert(t) {
                        chosen.insert(j);
                    }
                }
                let mut out = Vec::with_capacity(take);
                for idx in chosen {
                    budget.tick()?;
                    budget.push(&mut out, unrank_value(s, idx, budget)?)?;
                }
                Value::set(out, budget, false).map(Some)
            }
            LazyCard::Huge => {
                if (k as u64) > self.prog.max_set_size {
                    return Err(Fault::eval(format!(
                        "Attempted to construct a set with too many elements (>{}).",
                        self.prog.max_set_size
                    )));
                }
                // |S| > 2^128, so independent uniform draws collide with negligible probability.
                let mut out: Vec<Value> = Vec::with_capacity(k);
                while out.len() < k {
                    budget.tick()?;
                    let v = self.draw_lazy_one(s, budget)?;
                    let mut dup = false;
                    for existing in &out {
                        if crate::value::eq(existing, &v, budget)? {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        budget.push(&mut out, v)?;
                    }
                }
                Value::set(out, budget, false).map(Some)
            }
        }
    }

    /// Draws one element uniformly at random from finite lazy set `s`.
    fn draw_lazy_one(&self, s: &Value, budget: Budget<'_>) -> R<Value> {
        match s {
            Value::Set(xs) => {
                if xs.is_empty() {
                    return Err(Fault::eval("RandomSubset of an empty set"));
                }
                Ok(xs[self.draw_below(xs.len() as u64) as usize].clone())
            }
            Value::Lazy(l) => match &**l {
                crate::value::Lazy::Interval(lo, hi) if hi >= lo => {
                    let span = (*hi as i128 - *lo as i128 + 1) as u128;
                    let off = self.draw_below_u128(span);
                    Ok(Value::Int((*lo as i128 + off as i128) as i64))
                }
                crate::value::Lazy::Product(ss) => {
                    let mut elems = Vec::with_capacity(ss.len());
                    for comp in ss {
                        budget.tick()?;
                        elems.push(self.draw_lazy_one(comp, budget)?);
                    }
                    Ok(Value::tuple(budget.items(elems)?))
                }
                crate::value::Lazy::FunSet(dom, rng) => {
                    let keys = dom.members(budget)?;
                    if keys.is_empty() {
                        return fun_sorted(Vec::new(), Dom::of(dom), budget);
                    }
                    let mut pairs = Vec::with_capacity(keys.len());
                    for k in keys.iter() {
                        budget.tick()?;
                        pairs.push((k.clone(), self.draw_lazy_one(rng, budget)?));
                    }
                    let dom_form = if matches!(
                        dom,
                        Value::Lazy(dl) if matches!(**dl, crate::value::Lazy::Interval(..))
                    ) {
                        crate::value::Dom::Interval
                    } else {
                        crate::value::Dom::Listed
                    };
                    Value::fun(pairs, dom_form, budget)
                }
                crate::value::Lazy::RecSet(fs) => {
                    let mut pairs = Vec::with_capacity(fs.len());
                    for (name, set) in fs {
                        budget.tick()?;
                        pairs.push((name.clone(), self.draw_lazy_one(set, budget)?));
                    }
                    Value::rec(pairs, budget)
                }
                crate::value::Lazy::Subset(inner) => {
                    let elems = inner.members(budget)?;
                    let mut out = Vec::new();
                    for x in elems.iter() {
                        budget.tick()?;
                        if self.draw_u64() >> 63 == 1 {
                            out.push(x.clone());
                        }
                    }
                    Value::set(out, budget, false)
                }
                _ => {
                    let xs = s.members(budget)?;
                    if xs.is_empty() {
                        return Err(Fault::eval("RandomSubset of an empty set"));
                    }
                    Ok(xs[self.draw_below(xs.len() as u64) as usize].clone())
                }
            },
            _ => Err(Fault::eval(format!(
                "RandomSubset of {s}, which is not a set"
            ))),
        }
    }

    /// `Randomization!RandomSetOfSubsets(k, n, S)`: draws `k` subsets of `S`, each including
    /// every element independently with probability `n / Cardinality(S)`.
    fn random_set_of_subsets(&self, op: &str, k: &Value, n: &Value, s: &Value) -> R<Value> {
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

    /// The greatest common divisor helper is below; keep `Machine::java_gated` clean.
    pub(crate) fn java_gated(
        &self,
        op: JavaNative,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        taken: Taken,
    ) -> R<Value> {
        if op.reach() != Reach::Pure {
            match self.effects() {
                Effects::Run => {}
                // TLC reads the host once building its tableau, and a read changes nothing a
                // later evaluation sees, so another count of reads gives the same values
                Effects::Deferred(crate::eval::Deferral::Liveness) if op.reach() == Reach::Read => {
                }
                Effects::Deferred(at) => {
                    return Err(Fault::unsupported(format!(
                        "{} in {}",
                        op.name(),
                        at.site()
                    )));
                }
            }
        }
        self.java(op, args, env, cx, taken)
    }
}

/// Whether `e` transitively references any global or local LET operator whose body resolved
/// a cfg replacement/override (so TLC's pre-replacement SANY level can differ).
fn expr_reaches_cfg_replace<'p>(
    e: &'p Expr,
    env: &Env<'p>,
    ops: &[warpspec_sema::hir::OpDef],
) -> bool {
    let any_op = ops.iter().any(|op| op.uses_cfg_replace);
    if !any_op && env.is_none() {
        return false;
    }
    let mut op_hit: Vec<bool> = ops.iter().map(|op| op.uses_cfg_replace).collect();
    if any_op {
        loop {
            let mut changed = false;
            for (i, op) in ops.iter().enumerate() {
                if !op_hit[i] && expr_mentions_op(&op.body, &op_hit) {
                    op_hit[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    let mut seen_lets = std::collections::HashSet::new();
    let mut memo = HashMap::new();
    let mut hit_cycle = false;
    expr_mentions_op_with_env(
        e,
        env,
        0,
        &op_hit,
        &mut seen_lets,
        &mut memo,
        &mut hit_cycle,
    )
}

fn expr_mentions_op(e: &Expr, op_hit: &[bool]) -> bool {
    match &e.kind {
        ExprKind::Call(id, args) => {
            op_hit[id.index()] || args.iter().any(|a| expr_mentions_op(a, op_hit))
        }
        ExprKind::OpRef(id) => op_hit[id.index()],
        _ => {
            let mut hit = false;
            e.each_child(&mut |c| {
                if !hit && expr_mentions_op(c, op_hit) {
                    hit = true;
                }
            });
            hit
        }
    }
}

fn expr_mentions_op_with_env<'p>(
    e: &'p Expr,
    env: &Env<'p>,
    inner: u32,
    op_hit: &[bool],
    seen_lets: &mut std::collections::HashSet<*const warpspec_sema::hir::LetDef>,
    memo: &mut HashMap<(*const warpspec_sema::hir::LetDef, usize), bool>,
    hit_cycle: &mut bool,
) -> bool {
    match &e.kind {
        ExprKind::Call(id, args) => {
            op_hit[id.index()]
                || args.iter().any(|a| {
                    expr_mentions_op_with_env(a, env, inner, op_hit, seen_lets, memo, hit_cycle)
                })
        }
        ExprKind::OpRef(id) => op_hit[id.index()],
        ExprKind::Local(s) | ExprKind::CallLocal(s, _) => {
            let mut hit = false;
            if s.depth >= inner {
                let outer = LocalSlot {
                    depth: s.depth - inner,
                    idx: s.idx,
                };
                let (b, frame) = lookup(env, outer);
                if let Binding::Let(d, ..) = b {
                    if d.uses_cfg_replace {
                        hit = true;
                    } else {
                        let ptr = std::ptr::from_ref(*d);
                        let key = (ptr, std::rc::Rc::as_ptr(frame) as usize);
                        if let Some(&cached) = memo.get(&key) {
                            hit = cached;
                        } else if seen_lets.insert(ptr) {
                            let ps = u32::from(!d.params.is_empty());
                            let mut local_cycle = false;
                            hit = expr_mentions_op_with_env(
                                &d.body,
                                &Some(frame.clone()),
                                ps,
                                op_hit,
                                seen_lets,
                                memo,
                                &mut local_cycle,
                            );
                            seen_lets.remove(&ptr);
                            if local_cycle {
                                *hit_cycle = true;
                            } else {
                                memo.insert(key, hit);
                            }
                        } else {
                            *hit_cycle = true;
                        }
                    }
                }
            }
            if !hit && let ExprKind::CallLocal(_, args) = &e.kind {
                hit = args.iter().any(|a| {
                    expr_mentions_op_with_env(a, env, inner, op_hit, seen_lets, memo, hit_cycle)
                });
            }
            hit
        }
        ExprKind::Let(g, body) => {
            g.defs.iter().any(|d| {
                d.uses_cfg_replace
                    || expr_mentions_op_with_env(
                        &d.body,
                        env,
                        inner + 1 + u32::from(!d.params.is_empty()),
                        op_hit,
                        seen_lets,
                        memo,
                        hit_cycle,
                    )
            }) || expr_mentions_op_with_env(
                body,
                env,
                inner + 1,
                op_hit,
                seen_lets,
                memo,
                hit_cycle,
            )
        }
        ExprKind::Lambda(lam) => expr_mentions_op_with_env(
            &lam.body,
            env,
            inner + 1,
            op_hit,
            seen_lets,
            memo,
            hit_cycle,
        ),
        ExprKind::Quant(_, bs, body)
        | ExprKind::FuncCons(bs, body)
        | ExprKind::SetMap(body, bs) => {
            bs.iter().any(|b| {
                expr_mentions_op_with_env(&b.set, env, inner, op_hit, seen_lets, memo, hit_cycle)
            }) || expr_mentions_op_with_env(
                body,
                env,
                inner + bs.len() as u32,
                op_hit,
                seen_lets,
                memo,
                hit_cycle,
            )
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            expr_mentions_op_with_env(&b.set, env, inner, op_hit, seen_lets, memo, hit_cycle)
                || expr_mentions_op_with_env(
                    body,
                    env,
                    inner + 1,
                    op_hit,
                    seen_lets,
                    memo,
                    hit_cycle,
                )
        }
        ExprKind::Except(g, ups) => {
            expr_mentions_op_with_env(g, env, inner, op_hit, seen_lets, memo, hit_cycle)
                || ups.iter().any(|(path, x)| {
                    path.iter().any(|el| match el {
                        PathEl::Idx(ix) => ix.iter().any(|i| {
                            expr_mentions_op_with_env(
                                i, env, inner, op_hit, seen_lets, memo, hit_cycle,
                            )
                        }),
                        PathEl::Field(_) => false,
                    }) || expr_mentions_op_with_env(
                        x,
                        env,
                        inner + 1,
                        op_hit,
                        seen_lets,
                        memo,
                        hit_cycle,
                    )
                })
        }
        _ => {
            let mut hit = false;
            e.each_child(&mut |c| {
                if !hit
                    && expr_mentions_op_with_env(c, env, inner, op_hit, seen_lets, memo, hit_cycle)
                {
                    hit = true;
                }
            });
            hit
        }
    }
}

/// Exact finite cardinality of a lazy set for `RandomSubset` unranking.
#[derive(Clone, Copy, Debug)]
enum LazyCard {
    Exact(u128),
    Huge,
}

fn lazy_card_u128(s: &Value, budget: Budget<'_>) -> R<Option<LazyCard>> {
    match s {
        Value::Set(xs) => Ok(Some(LazyCard::Exact(xs.len() as u128))),
        Value::Lazy(l) => match &**l {
            crate::value::Lazy::Interval(lo, hi) => {
                if hi < lo {
                    Ok(Some(LazyCard::Exact(0)))
                } else {
                    Ok(Some(LazyCard::Exact(
                        (*hi as i128 - *lo as i128 + 1) as u128,
                    )))
                }
            }
            crate::value::Lazy::Product(ss) => {
                let mut prod: u128 = 1;
                let mut huge = false;
                let mut unknown = false;
                for comp in ss {
                    budget.tick()?;
                    match lazy_card_u128(comp, budget)? {
                        Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(0))),
                        None => unknown = true,
                        Some(LazyCard::Exact(c)) => match prod.checked_mul(c) {
                            Some(p) => prod = p,
                            None => huge = true,
                        },
                        Some(LazyCard::Huge) => huge = true,
                    }
                }
                if unknown {
                    return Ok(None);
                }
                Ok(Some(if huge {
                    LazyCard::Huge
                } else {
                    LazyCard::Exact(prod)
                }))
            }
            crate::value::Lazy::FunSet(dom, rng) => {
                let rng_card = lazy_card_u128(rng, budget)?;
                if matches!(rng_card, Some(LazyCard::Exact(0))) {
                    match lazy_card_u128(dom, budget)? {
                        Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(1))),
                        Some(_) => return Ok(Some(LazyCard::Exact(0))),
                        None => {
                            let nonempty = matches!(
                                dom,
                                Value::Lazy(dl)
                                    if matches!(
                                        **dl,
                                        crate::value::Lazy::Nat
                                            | crate::value::Lazy::Int
                                            | crate::value::Lazy::Strings
                                            | crate::value::Lazy::Seq(_)
                                            | crate::value::Lazy::Subset(_)
                                    )
                            );
                            return Ok(nonempty.then_some(LazyCard::Exact(0)));
                        }
                    }
                }
                let d_card = match lazy_card_u128(dom, budget)? {
                    None => return Ok(None),
                    Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(1))),
                    Some(LazyCard::Exact(d)) => d,
                    Some(LazyCard::Huge) => {
                        return match rng_card {
                            None => Ok(None),
                            Some(LazyCard::Exact(0)) => Ok(Some(LazyCard::Exact(0))),
                            Some(LazyCard::Exact(1)) => Ok(Some(LazyCard::Exact(1))),
                            Some(_) => Ok(Some(LazyCard::Huge)),
                        };
                    }
                };
                match rng_card {
                    None => Ok(None),
                    Some(LazyCard::Exact(0)) => Ok(Some(LazyCard::Exact(0))),
                    Some(LazyCard::Exact(1)) => Ok(Some(LazyCard::Exact(1))),
                    Some(LazyCard::Huge) => Ok(Some(LazyCard::Huge)),
                    Some(LazyCard::Exact(r)) => {
                        if let Ok(exp) = u32::try_from(d_card)
                            && let Some(p) = r.checked_pow(exp)
                        {
                            Ok(Some(LazyCard::Exact(p)))
                        } else {
                            Ok(Some(LazyCard::Huge))
                        }
                    }
                }
            }
            crate::value::Lazy::RecSet(fs) => {
                let mut prod: u128 = 1;
                let mut huge = false;
                let mut unknown = false;
                for (_, set) in fs {
                    budget.tick()?;
                    match lazy_card_u128(set, budget)? {
                        Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(0))),
                        None => unknown = true,
                        Some(LazyCard::Exact(c)) => match prod.checked_mul(c) {
                            Some(p) => prod = p,
                            None => huge = true,
                        },
                        Some(LazyCard::Huge) => huge = true,
                    }
                }
                if unknown {
                    return Ok(None);
                }
                Ok(Some(if huge {
                    LazyCard::Huge
                } else {
                    LazyCard::Exact(prod)
                }))
            }
            crate::value::Lazy::Subset(inner) => match lazy_card_u128(inner, budget)? {
                None => Ok(None),
                Some(LazyCard::Exact(n)) if n < 128 => Ok(Some(LazyCard::Exact(1u128 << n))),
                Some(_) => Ok(Some(LazyCard::Huge)),
            },
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// Unranks the `idx`-th element (0-based) of finite set `s` without enumerating `s`.
fn unrank_value(s: &Value, idx: u128, budget: Budget<'_>) -> R<Value> {
    match s {
        Value::Set(xs) => Ok(xs[idx as usize].clone()),
        Value::Lazy(l) => match &**l {
            crate::value::Lazy::Interval(lo, _) => {
                Ok(Value::Int((*lo as i128 + idx as i128) as i64))
            }
            crate::value::Lazy::Product(ss) => {
                let mut rem = idx;
                let mut elems = Vec::with_capacity(ss.len());
                for comp in ss {
                    budget.tick()?;
                    let Some(LazyCard::Exact(c)) = lazy_card_u128(comp, budget)? else {
                        return Err(Fault::eval(
                            "RandomSubset: component cardinality unavailable",
                        ));
                    };
                    let sub = rem % c;
                    rem /= c;
                    elems.push(unrank_value(comp, sub, budget)?);
                }
                Ok(Value::tuple(budget.items(elems)?))
            }
            crate::value::Lazy::FunSet(dom, rng) => {
                let keys = dom.members(budget)?;
                if keys.is_empty() {
                    return fun_sorted(Vec::new(), Dom::of(dom), budget);
                }
                let Some(LazyCard::Exact(c_rng)) = lazy_card_u128(rng, budget)? else {
                    return Err(Fault::eval(
                        "RandomSubset: codomain cardinality unavailable",
                    ));
                };
                let mut rem = idx;
                let mut pairs = Vec::with_capacity(keys.len());
                for k in keys.iter() {
                    budget.tick()?;
                    let sub = rem % c_rng;
                    rem /= c_rng;
                    pairs.push((k.clone(), unrank_value(rng, sub, budget)?));
                }
                let dom_form = if matches!(
                    dom,
                    Value::Lazy(dl) if matches!(**dl, crate::value::Lazy::Interval(..))
                ) {
                    crate::value::Dom::Interval
                } else {
                    crate::value::Dom::Listed
                };
                Value::fun(pairs, dom_form, budget)
            }
            crate::value::Lazy::RecSet(fs) => {
                let mut rem = idx;
                let mut pairs = Vec::with_capacity(fs.len());
                for (name, set) in fs {
                    budget.tick()?;
                    let Some(LazyCard::Exact(c)) = lazy_card_u128(set, budget)? else {
                        return Err(Fault::eval(
                            "RandomSubset: field set cardinality unavailable",
                        ));
                    };
                    let sub = rem % c;
                    rem /= c;
                    pairs.push((name.clone(), unrank_value(set, sub, budget)?));
                }
                Value::rec(pairs, budget)
            }
            crate::value::Lazy::Subset(inner) => {
                let elems = inner.members(budget)?;
                let mut out = Vec::new();
                for (i, x) in elems.iter().enumerate() {
                    if (idx >> i) & 1 == 1 {
                        out.push(x.clone());
                    }
                }
                Value::set(out, budget, false)
            }
            _ => {
                let xs = s.members(budget)?;
                Ok(xs[idx as usize].clone())
            }
        },
        _ => Err(Fault::eval(format!(
            "RandomSubset of {s}, which is not a set"
        ))),
    }
}

/// The greatest common divisor of `a` and `b`, 0 for two zeros
fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Ordered state writes to commit after finalization and before output
#[derive(Debug, Default, PartialEq)]
pub struct PendingWrites(crate::memory::BudgetedVec<PendingWrite>);

impl PendingWrites {
    /// Destinations in evaluation order, including repeated appends
    pub fn entries(&self) -> impl Iterator<Item = (&Path, &[u8], bool)> {
        self.0
            .iter()
            .map(|w| (w.path.as_path(), w.data.as_slice(), w.appends()))
    }

    /// Whether the check holds no write
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The writes in evaluation order, ready to commit before printing the answer
    pub fn into_writes(self) -> impl Iterator<Item = HeldWrite> {
        self.0.into_iter().map(|w| HeldWrite {
            update: match (w.by, w.mode) {
                (_, WriteMode::Append) => HeldUpdate::Append,
                (HeldBy::TraceDump, WriteMode::Replace) => HeldUpdate::ReplaceWhole,
                (HeldBy::Search | HeldBy::Finalizer, WriteMode::Replace) => HeldUpdate::Replace,
            },
            create_parents: w.create_parents,
            path: w.path,
            data: w.data,
        })
    }
}

/// How a held write changes its file once the check's answer stands
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeldUpdate {
    /// Adds to the end of the file, as the spec's own writers do
    Append,
    /// Writes over the file in place, as the spec's own writers do
    Replace,
    /// Replaces the file at once with an output of the command, which a failure of this write
    /// or of a later one leaves as it was
    ReplaceWhole,
}

/// One pending write with its destination and creation policy
#[derive(Debug, PartialEq, Eq)]
pub struct HeldWrite {
    /// The file it writes, resolved against the spec's directory
    pub path: PathBuf,
    /// The bytes it writes
    pub data: Vec<u8>,
    /// How it changes the file
    pub update: HeldUpdate,
    /// Whether it creates the file's missing directories first
    pub create_parents: bool,
}

/// Why a counterexample whose ALIAS raised is refused
const UNREADABLE: &str = "a counterexample on whose state the worker's ALIAS raised, which TLC \
                          keeps as an _ALIASEvalError record";
