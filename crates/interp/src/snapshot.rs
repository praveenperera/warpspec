//! What TLC's startup computed, frozen once as one store so another machine of the same run
//! starts where it ended without computing it again: the strings startup interned in TLC's
//! order, the values the cfg gives constants, the values and domains startup kept, the unions
//! they share, the registers, the model values startup made, the random stream and whether
//! IOUtils read its environment
//!
//! [`FrozenSemanticStore`] is the one codec every transfer of startup state goes through: the
//! parallel search's workers thaw it into their machines, and a [`StartupSnapshot`] carries it
//! across threads for whatever reads the run's startup without its machine. A store that
//! cannot be frozen faithfully is a [`CompileDecline`]: the run keeps its original machine and
//! no other engine starts from a copy
//!
//! A caller cannot seal an arbitrary view, even one copied from a real projection:
//!
//! ```compile_fail,E0423
//! use warpspec_sema::startup::{CompilerInput, CompilerView};
//! fn forge(view: CompilerView<'_>) -> CompilerInput<'_> {
//!     CompilerInput(view)
//! }
//! ```
//!
//! Safe code cannot register a producer that substitutes a different startup:
//!
//! ```compile_fail,E0200
//! use warpspec_sema::startup::{CompileRequest, CompilerView, StartupSource};
//! struct Foreign;
//! impl StartupSource for Foreign {
//!     type Decline = ();
//!     fn project(&self, _: CompileRequest) -> Result<CompilerView<'_>, ()> {
//!         unimplemented!()
//!     }
//! }
//! ```
//!
//! Owning the input does not grant write access, even when both borrows have the same lifetime:
//!
//! ```compile_fail,E0594
//! use warpspec_interp::CompilerInput;
//! fn mix<'s>(mut input: CompilerInput<'s>, other: &CompilerInput<'s>) {
//!     input.plan = other.plan;
//! }
//! ```
//!
//! A probe cannot be promoted to a verdict by replacing the request:
//!
//! ```compile_fail,E0594
//! use warpspec_interp::{CompilerInput, CompileRequest, CompileTarget};
//! fn promote(mut input: CompilerInput<'_>) {
//!     input.request = CompileRequest::verdict(CompileTarget::Gpu);
//! }
//! ```

use std::collections::HashSet;
use std::ops::Range;
use std::sync::Arc;

use warpspec_abi::effect_gate::EffectCount;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, LetGroup, OpDef, PathEl};
use warpspec_sema::jvm::EnumerableRandom;
use warpspec_sema::startup::{
    ActiveChecks, CompilerView, Permutation, StartupAction, StartupIdentity, StartupSource,
    TemporalAtom, TemporalPlan, TemporalTest, UnderSymmetry,
};
pub use warpspec_sema::startup::{
    CanonStartup, CheckerOptions, CompileRequest, CompileTarget, CompilerInput, EffectGrant,
    ProbePlatform, StartupOutput, StartupRegister,
};
use warpspec_sema::{Atom, Interner};
use warpspec_value::canon::{AdmissionError, CanonValue, Decline, NameTable, Tree};

use crate::capability::CapturedInputs;
use crate::error::{Fault, R};
use crate::eval::{Draws, Fold, Machine, Queue, Register, RootEntry};
use crate::load::FrozenProgram;
use crate::par::{decode_value, encode_value, value_holds_opaque};
use crate::startup::{FrozenChecks, Started, program_nodes};
use crate::value::{self, Budget, Value, visit_lazy_values};

/// Why startup's state cannot leave the machine that computed it, so nothing but that machine
/// may continue the run
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileDecline {
    /// Startup interned strings in an order the interpreter cannot carry to another machine
    InternOrder,
    /// A value startup kept, or a register, holds a lazy function or filter, which lives in
    /// one machine's arena
    OpaqueValue,
    /// A register holds an unbuilt union a constant definition shares, whose sharing a copy
    /// would lose
    SharedUnionInRegister,
    /// Startup filled `TLCExt!TLCCache`, whose entries are keyed by one loaded program's
    /// expressions
    CacheFilled,
    /// An ASSUME stopped the queue before the first dequeue
    QueueStopped,
    /// A compiled continuation requested effects the original machine cannot perform
    RuntimeEffectsDenied,
    /// Startup could not split Next into its actions
    ActionSplit,
    /// An active check or action names an expression the frozen program does not hold
    UnresolvedCheck,
    /// A member of the evaluated symmetry group has no canonical model-value mapping
    Permutation(Decline),
    /// An action, Init predicate or ENABLED form resolves a variable alias through a
    /// parameterized instance call, which compiled backends do not unfold as an assignment target
    ThreadedAlias,
}

impl std::fmt::Display for CompileDecline {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::InternOrder => {
                "startup interned strings in an order the interpreter cannot carry to another \
                 machine"
            }
            Self::OpaqueValue => {
                "startup kept a lazy function or filter, which lives in one machine"
            }
            Self::SharedUnionInRegister => {
                "a register holds a union a constant definition shares, which lives in one \
                 machine"
            }
            Self::CacheFilled => {
                "startup filled TLCExt!TLCCache, whose entries live in one machine"
            }
            Self::QueueStopped => "startup stopped the search queue before the first dequeue",
            Self::RuntimeEffectsDenied => "an effect-free startup cannot grant runtime effects",
            Self::ActionSplit => "startup could not split Next into its actions",
            Self::UnresolvedCheck => {
                "a check, temporal atom or action names an expression the frozen program does not hold"
            }
            Self::Permutation(why) => return write!(f, "cannot project SYMMETRY: {why}"),
            Self::ThreadedAlias => {
                "a parameterized instance assigns or keeps a variable through a parameterized \
                 substitution call"
            }
        })
    }
}

/// Where a shared unbuilt union sits in the store: a kept value, a root table entry of its own,
/// or one bound of a kept recursive function's domain
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CupRoot {
    Memo(usize),
    Entry(usize),
    RecDom { op: usize, bound: usize },
}

/// The shared unions under one root, `(lazy index, definition name)` pairs in
/// [`visit_lazy_values`] order, so a machine thawing the root shares the same unions again
struct SharedCups {
    root: CupRoot,
    hits: Vec<(usize, String)>,
}

/// A root table entry frozen: the declaration's own value where the two are one, so the store
/// holds it once and a thawed machine shares it again
enum FrozenRoot {
    Definition,
    Declared,
    Value(Range<usize>),
    Function,
}

/// Everything startup left in one machine that a machine of the same run starts from, encoded
/// in one buffer against the strings startup interned, by rank
pub(crate) struct FrozenSemanticStore {
    /// Every string interned when startup ended, by rank
    names: Vec<String>,
    buf: Vec<u8>,
    /// The values the cfg gives constants, by [`warpspec_sema::hir::ConstId`]
    cfg: Vec<Range<usize>>,
    /// Each operator's kept value, by its id's index
    memos: Vec<Fold<Range<usize>>>,
    /// Whether startup stored each operator's value on its declaration, by its id's index
    declared: Vec<bool>,
    /// Each operator's entry in TLC's root table, by its id's index
    roots: Vec<FrozenRoot>,
    /// Each recursive function's kept domain, a set per bound, by its id's index
    rec_doms: Vec<Fold<Vec<Range<usize>>>>,
    shared_cups: Vec<SharedCups>,
    /// The registers, in key order so the store does not depend on hashing
    registers: Vec<(StartupRegister, Range<usize>)>,
    made_models: Vec<String>,
    rng: u64,
    enumerable: EnumerableRandom,
    environment_loaded: bool,
    /// Whether startup printed, held a write, left a register set, changed the world, loaded
    /// IOUtils' environment or drew a random value, which a fresh evaluator cannot repeat
    /// silently
    had_effects: bool,
}

impl FrozenSemanticStore {
    /// Freezes what `m` holds in one pass over its kept values and registers
    pub(crate) fn freeze(m: &Machine<'_>) -> Result<Self, CompileDecline> {
        let prog = m.prog;
        if !prog.interner.can_snapshot_order() {
            return Err(CompileDecline::InternOrder);
        }
        if !m.tlc_cache.values.borrow().is_empty() {
            return Err(CompileDecline::CacheFilled);
        }
        let names = prog.interner.names();
        let base_ranked = names.len();
        let has_shared_cups = m.has_shared_cups();
        let shared_in = |v: &Value| {
            let mut hits = Vec::new();
            if has_shared_cups {
                let mut lazy_idx = 0usize;
                visit_lazy_values(v, &mut |l| {
                    if let Some(name) = m.shared_cup_direct(l) {
                        hits.push((lazy_idx, name));
                    }
                    lazy_idx += 1;
                });
            }
            hits
        };
        let mut fresh = false;
        let mut buf = Vec::new();
        let mut encode = |buf: &mut Vec<u8>, v: &Value| -> Result<Range<usize>, CompileDecline> {
            if value_holds_opaque(v) {
                return Err(CompileDecline::OpaqueValue);
            }
            let s = buf.len();
            encode_value(buf, v, base_ranked, &mut fresh);
            Ok(s..buf.len())
        };
        let cfg = prog
            .consts
            .iter()
            .map(|v| encode(&mut buf, v))
            .collect::<Result<_, _>>()?;
        let mut shared_cups = Vec::new();
        let mut memos = Vec::with_capacity(prog.caches.len());
        let mut roots = Vec::with_capacity(prog.caches.len());
        let mut rec_doms = Vec::with_capacity(prog.caches.len());
        for (idx, op) in prog.caches.iter().enumerate() {
            memos.push(op.memo.borrow().try_map(|v| {
                let hits = shared_in(v);
                if !hits.is_empty() {
                    shared_cups.push(SharedCups {
                        root: CupRoot::Memo(idx),
                        hits,
                    });
                }
                encode(&mut buf, v)
            })?);
            roots.push(match &*op.root.borrow() {
                RootEntry::Definition => FrozenRoot::Definition,
                RootEntry::Function => FrozenRoot::Function,
                RootEntry::Value(v) => {
                    let range = encode(&mut buf, v)?;
                    match memos.last() {
                        Some(Fold::Folded(memo)) if buf[memo.clone()] == buf[range.clone()] => {
                            buf.truncate(range.start);
                            FrozenRoot::Declared
                        }
                        _ => {
                            let hits = shared_in(v);
                            if !hits.is_empty() {
                                shared_cups.push(SharedCups {
                                    root: CupRoot::Entry(idx),
                                    hits,
                                });
                            }
                            FrozenRoot::Value(range)
                        }
                    }
                }
            });
            rec_doms.push(op.rec_dom.borrow().try_map(|sets| {
                let mut ranges = Vec::with_capacity(sets.len());
                for (bound, v) in sets.iter().enumerate() {
                    let hits = shared_in(v);
                    if !hits.is_empty() {
                        shared_cups.push(SharedCups {
                            root: CupRoot::RecDom { op: idx, bound },
                            hits,
                        });
                    }
                    ranges.push(encode(&mut buf, v)?);
                }
                Ok(ranges)
            })?);
        }
        let regs = m.registers.values.borrow();
        let mut keyed: Vec<(StartupRegister, &Value)> = regs
            .iter()
            .map(|(k, v)| {
                let k = match k {
                    Register::Index(i) => StartupRegister::Index(*i),
                    Register::Named(a) => StartupRegister::Named(a.as_str().to_string()),
                };
                (k, v)
            })
            .collect();
        keyed.sort_by(|(a, _), (b, _)| a.cmp(b));
        let mut registers = Vec::with_capacity(keyed.len());
        for (k, v) in keyed {
            if !shared_in(v).is_empty() {
                return Err(CompileDecline::SharedUnionInRegister);
            }
            registers.push((k, encode(&mut buf, v)?));
        }
        let had_effects = m.output.prints.len() != 0
            || !m.output.pending_writes.borrow().is_empty()
            || !regs.is_empty()
            || m.output.changed_world.get()
            || m.io_utils_initialized()
            || !m.draw_position().is_zero()
            || !matches!(m.random.draws.get(), Draws::None);
        Ok(FrozenSemanticStore {
            names,
            buf,
            cfg,
            memos,
            declared: prog.caches.iter().map(|op| op.declared.get()).collect(),
            roots,
            rec_doms,
            shared_cups,
            registers,
            made_models: m.startup.made_models_order.borrow().clone(),
            rng: m.rng_state(),
            enumerable: m.random.enumerable.get(),
            environment_loaded: m.io_utils_initialized(),
            had_effects,
        })
    }

    /// Every string startup left interned, by rank, which a thawed machine's interner starts
    /// with
    pub(crate) fn names(&self) -> &[String] {
        &self.names
    }

    /// The values the cfg gives constants, decoded into `interner`, whose first strings are
    /// `atoms` by rank as the frozen machine's were
    pub(crate) fn cfg_constants(
        &self,
        atoms: &[Atom],
        interner: &warpspec_sema::Interner,
        integers: crate::IntegerPolicy,
    ) -> R<Vec<Value>> {
        self.cfg
            .iter()
            .map(|range| {
                // the loader builds the cfg's values outside any evaluation, so they are
                // decoded there too
                decode_value(
                    &self.buf[range.clone()],
                    atoms,
                    interner,
                    Budget::outside_eval(integers),
                )
            })
            .collect()
    }

    /// Writes the store into `m`, a machine over a program loaded with the same interned
    /// strings ([`crate::load::Program::instance`])
    pub(crate) fn thaw(&self, m: &Machine<'_>) -> R<()> {
        let prog = m.prog;
        let atoms: Vec<Atom> = self.names.iter().map(|n| prog.interner.atom(n)).collect();
        let decode = |range: &Range<usize>| -> R<Value> {
            let v = decode_value(&self.buf[range.clone()], &atoms, &prog.interner, m.budget())?;
            value::clear_inline_sources(&v);
            Ok(v)
        };
        for (op, declared) in prog.caches.iter().zip(&self.declared) {
            op.declared.set(*declared);
        }
        for (op, range) in prog.caches.iter().zip(&self.memos) {
            *op.memo.borrow_mut() = range.try_map(decode)?;
        }
        for (op, root) in prog.caches.iter().zip(&self.roots) {
            *op.root.borrow_mut() = match root {
                FrozenRoot::Definition => RootEntry::Definition,
                FrozenRoot::Function => RootEntry::Function,
                FrozenRoot::Value(range) => RootEntry::Value(decode(range)?),
                FrozenRoot::Declared => match op.memo.borrow().value() {
                    Some(v) => RootEntry::Value(v.clone()),
                    None => {
                        return Err(Fault::unsupported(
                            "a root table entry startup kept beside no value of its declaration",
                        ));
                    }
                },
            };
        }
        for (op, ranges) in prog.caches.iter().zip(&self.rec_doms) {
            *op.rec_dom.borrow_mut() =
                ranges.try_map(|ranges| ranges.iter().map(decode).collect::<R<Vec<_>>>())?;
        }
        for SharedCups { root, hits } in &self.shared_cups {
            let share = |v: &Value| {
                let (mut lazy_idx, mut next) = (0usize, 0usize);
                visit_lazy_values(v, &mut |l| {
                    if let Some((target_idx, name)) = hits.get(next)
                        && *target_idx == lazy_idx
                    {
                        m.push_shared_cup(l.clone(), name.clone());
                        next += 1;
                    }
                    lazy_idx += 1;
                });
                next == hits.len()
            };
            let shared = match *root {
                CupRoot::Memo(idx) => prog.caches[idx].memo.borrow().value().is_some_and(share),
                CupRoot::Entry(idx) => match &*prog.caches[idx].root.borrow() {
                    RootEntry::Value(v) => share(v),
                    RootEntry::Definition | RootEntry::Function => false,
                },
                CupRoot::RecDom { op, bound } => prog.caches[op]
                    .rec_dom
                    .borrow()
                    .value()
                    .and_then(|sets| sets.get(bound))
                    .is_some_and(share),
            };
            if !shared {
                return Err(Fault::unsupported(
                    "a shared union startup kept that its thawed value no longer holds",
                ));
            }
        }
        {
            let mut regs = m.registers.values.borrow_mut();
            for (k, range) in &self.registers {
                let k = match k {
                    StartupRegister::Index(i) => Register::Index(*i),
                    StartupRegister::Named(n) => Register::Named(prog.interner.atom(n)),
                };
                regs.insert(k, decode(range)?);
            }
        }
        for mv in &self.made_models {
            if m.startup.made_models.borrow_mut().insert(mv.clone()) {
                m.startup.made_models_order.borrow_mut().push(mv.clone());
            }
        }
        m.set_rng_state(self.rng);
        m.random.enumerable.set(self.enumerable);
        m.thaw_io_utils(self.environment_loaded);
        Ok(())
    }

    /// Projects startup's frozen values across the `Value::to_canon` seam into a single
    /// [`Tree`] ranked in TLC's intern order, keeping per-slot admission results so unused
    /// identity-sensitive values do not decline the whole run, and hands `also` the same
    /// admission for the encoded values it reads
    fn canonicalize<T>(
        &self,
        integers: crate::IntegerPolicy,
        also: impl FnOnce(&dyn Fn(&[u8]) -> Result<CanonValue, AdmissionError>) -> T,
    ) -> (CanonStartup, T) {
        let interner = Interner::with_order(self.names.iter().cloned());
        let atoms: Vec<Atom> = self.names.iter().map(|n| interner.atom(n)).collect();
        let tree = Tree::new(NameTable::new(self.names.iter().map(String::as_str)));
        let admit_bytes = |bytes: &[u8]| -> Result<CanonValue, AdmissionError> {
            let v = decode_value(bytes, &atoms, &interner, Budget::outside_eval(integers))
                .map_err(|e| AdmissionError::Decline(Decline::Layout(e.to_string())))?;
            v.to_canon(&interner, &tree, Budget::outside_eval(integers))
        };
        let admit = |range: &Range<usize>| admit_bytes(&self.buf[range.clone()]);
        let cfg = self.cfg.iter().map(admit).collect();
        let memos = self.memos.iter().map(|r| r.value().map(admit)).collect();
        let rec_doms = self
            .rec_doms
            .iter()
            .map(|rs| rs.value().map(|sets| sets.iter().map(admit).collect()))
            .collect();
        let registers = self
            .registers
            .iter()
            .map(|(k, r)| (k.clone(), admit(r)))
            .collect();
        let also = also(&admit_bytes);
        let startup = CanonStartup {
            tree,
            cfg,
            memos,
            rec_doms,
            registers,
            had_effects: self.had_effects,
        };
        (startup, also)
    }
}

/// What TLC's startup computed for one spec and cfg, frozen once, shared across threads. It
/// is a copy of the run's startup for whatever reads it apart from the run's own machine,
/// which continues the run
pub struct StartupSnapshot {
    identity: StartupIdentity,
    program: Arc<FrozenProgram>,
    store: FrozenSemanticStore,
    /// The checks startup made active and Next's actions, as the check resolved them
    checks: FrozenChecks,
    config: CheckerOptions,
    output: Arc<StartupOutput>,
    inputs: CapturedInputs,
    draw_position: EffectCount,
    runtime_grant: EffectGrant,
    permutations: Vec<FrozenPermutation>,
    under_symmetry: Option<UnderSymmetry>,
}

/// The model names a group member moves, by rank in the frozen store
pub(crate) struct FrozenPermutation(Vec<(usize, usize)>);

impl FrozenPermutation {
    pub(crate) fn freeze(
        moves: &[(&Atom, &Atom)],
        names: &[String],
    ) -> Result<Self, CompileDecline> {
        let rank = |a: &Atom| {
            if names.get(a.rank()).map(String::as_str) != Some(a.as_str()) {
                return Err(CompileDecline::InternOrder);
            }
            Ok(a.rank())
        };
        let ranks = |&(from, to): &(&Atom, &Atom)| Ok((rank(from)?, rank(to)?));
        let mut pairs = moves.iter().map(ranks).collect::<Result<Vec<_>, _>>()?;
        pairs.sort_unstable();
        Ok(Self(pairs))
    }

    /// The moves over `atoms`, a thawed machine's atoms by their rank in the frozen store
    pub(crate) fn thaw(&self, atoms: &[Atom]) -> Vec<(Atom, Atom)> {
        self.0
            .iter()
            .map(|&(from, to)| (atoms[from].clone(), atoms[to].clone()))
            .collect()
    }

    fn project(&self, tree: &Tree, names: &[String]) -> Result<Permutation, CompileDecline> {
        let model = |rank: usize| {
            let name = names.get(rank).ok_or(CompileDecline::InternOrder)?;
            tree.model(tree.names().name(name))
                .map_err(CompileDecline::Permutation)
        };
        let moves = self
            .0
            .iter()
            .map(|&(a, b)| Ok((model(a)?, model(b)?)))
            .collect::<Result<_, CompileDecline>>()?;
        Ok(Permutation { moves })
    }
}

// a snapshot crosses to other threads, so nothing of one machine may enter it
const _: () = {
    const fn shared_across_threads<T: Send + Sync>() {}
    shared_across_threads::<StartupSnapshot>();
};

impl StartupSnapshot {
    /// The snapshot of `m` once startup ended, borrowing only the completed decisions
    pub(crate) fn freeze(
        m: &Machine<'_>,
        started: &Started<'_>,
        output: Arc<StartupOutput>,
    ) -> Result<Self, CompileDecline> {
        // a compiled runner would start a fresh queue and expand states TLC never visits
        if m.search.queue.get() != Queue::Running
            && !(m.search.walk.get().is_some() && m.search.queue.get() == Queue::Absent)
        {
            return Err(CompileDecline::QueueStopped);
        }
        let prog = m.prog;
        let store = FrozenSemanticStore::freeze(m)?;
        let checks = FrozenChecks::freeze(m, started, store.names.len())?;
        let permutations = started
            .perms
            .moves()
            .map(|p| FrozenPermutation::freeze(&p, store.names()))
            .collect::<Result<_, _>>()?;
        Ok(StartupSnapshot {
            identity: StartupIdentity {
                id: warpspec_abi::wire::claim::StartupId::fresh(),
                name: prog.module_name.clone(),
            },
            program: Arc::clone(prog.frozen()),
            store,
            checks,
            config: CheckerOptions {
                integers: prog.integers,
                after_assigned: prog.after_assigned,
                workers: prog.tlc_workers,
                fp: prog.fp,
                seed: prog.seed,
                check_deadlock: prog.check_deadlock,
                max_set_size: prog.max_set_size,
            },
            output,
            inputs: m.authority.captured_inputs(),
            draw_position: m.draw_position(),
            runtime_grant: m.authority.runtime_grant(),
            permutations,
            under_symmetry: started.under_symmetry.clone(),
        })
    }

    /// The state variables, in TLC's order
    pub fn variables(&self) -> &[String] {
        &self.program.hir.vars
    }

    /// What startup printed and noted
    pub fn output(&self) -> &StartupOutput {
        &self.output
    }

    /// Inputs available at the end of startup, without permission to read the host again
    pub fn inputs(&self) -> &CapturedInputs {
        &self.inputs
    }

    /// Number of recorded startup calls, not the number of raw random words they needed.
    /// The machine retains their arguments and results until it hands them to the report
    pub fn draw_position(&self) -> EffectCount {
        self.draw_position
    }

    /// The run's checker options
    pub fn config(&self) -> &CheckerOptions {
        &self.config
    }

    /// What a compiler reads of this startup for `request`, declined where startup did what a
    /// compiled run cannot start from
    pub fn compiler_input(
        &self,
        request: CompileRequest,
    ) -> Result<CompilerInput<'_>, CompileDecline> {
        CompilerInput::project(self, request)
    }
}

// safety: only begin creates snapshots, from one completed startup. Every reference below
// belongs to that snapshot and every value is admitted into the same projection's tree
unsafe impl StartupSource for StartupSnapshot {
    type Decline = CompileDecline;

    fn project(&self, request: CompileRequest) -> Result<CompilerView<'_>, CompileDecline> {
        if self.runtime_grant == EffectGrant::Denied
            && request.target().effects() == EffectGrant::Runtime
        {
            return Err(CompileDecline::RuntimeEffectsDenied);
        }
        let (exprs, let_groups) = program_nodes(&self.program);
        let (startup, thawed) = self.store.canonicalize(self.program.integers, |admit| {
            self.checks.thaw(&self.program, &exprs, admit)
        });
        let (checks, actions, temporal) = thawed?;
        if has_uncompilable_threaded_alias(&self.program, &checks, &actions, temporal.as_ref()) {
            return Err(CompileDecline::ThreadedAlias);
        }
        let permutations = self
            .permutations
            .iter()
            .map(|p| p.project(&startup.tree, self.store.names()))
            .collect::<Result<_, _>>()?;
        Ok(CompilerView {
            identity: &self.identity,
            program: &self.program.hir,
            plan: &self.program.plan,
            names: self.store.names(),
            made_models: &self.store.made_models,
            startup,
            config: &self.config,
            output: &self.output,
            checks,
            actions,
            permutations,
            under_symmetry: self.under_symmetry.as_ref(),
            temporal,
            let_groups,
            request,
        })
    }
}

/// Whether `program` can reach a threaded parameterized-instance alias in an assignment LHS,
/// `Prime`, `Fresh`, or `UNCHANGED`/action-subscript target where compiled backends do not
/// unfold parameterized calls as variable aliases
fn has_uncompilable_threaded_alias<'s>(
    program: &'s FrozenProgram,
    checks: &ActiveChecks<'s>,
    actions: &[StartupAction<'s>],
    temporal: Option<&TemporalPlan<'s>>,
) -> bool {
    if program.threaded_aliases.is_empty() {
        return false;
    }
    let ops = program.hir.ops.as_slice();
    let threaded = &program.threaded_aliases;

    #[derive(Clone, Copy)]
    enum Scope<'s> {
        Let(&'s LetGroup),
        Param(bool),
        Value,
    }

    fn may_be_lvalue<'s>(
        e: &'s Expr,
        ops: &'s [OpDef],
        scopes: &mut Vec<Scope<'s>>,
        depth: usize,
    ) -> bool {
        if depth > 64 {
            return true;
        }
        match &e.kind {
            ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Fresh(_)
            | ExprKind::Prime(_)
            | ExprKind::App(..) => true,
            ExprKind::Label(y) => may_be_lvalue(y, ops, scopes, depth + 1),
            ExprKind::Tuple(xs) => xs.iter().any(|x| may_be_lvalue(x, ops, scopes, depth + 1)),
            ExprKind::Let(g, body) => {
                scopes.push(Scope::Let(g));
                let hit = may_be_lvalue(body, ops, scopes, depth + 1);
                scopes.pop();
                hit
            }
            ExprKind::Call(op, _) => {
                let def = &ops[op.index()];
                if def.rec_fn {
                    return false;
                }
                let mut inner = if def.params.is_empty() {
                    Vec::new()
                } else {
                    vec![Scope::Param(true)]
                };
                may_be_lvalue(&def.body, ops, &mut inner, depth + 1)
            }
            ExprKind::CallLocal(slot, _) => {
                let idx = scopes.len().checked_sub(1 + slot.depth as usize);
                match idx.and_then(|i| scopes.get(i)).copied() {
                    Some(Scope::Let(g)) => {
                        let Some(d) = g.defs.get(slot.idx as usize) else {
                            return false;
                        };
                        if d.recursive {
                            return false;
                        }
                        let saved = scopes.split_off(idx.unwrap() + 1);
                        if !d.params.is_empty() {
                            scopes.push(Scope::Param(true));
                        }
                        let hit = may_be_lvalue(&d.body, ops, scopes, depth + 1);
                        if !d.params.is_empty() {
                            scopes.pop();
                        }
                        scopes.extend(saved);
                        hit
                    }
                    Some(Scope::Param(p)) => p,
                    _ => false,
                }
            }
            ExprKind::Local(slot) => {
                let idx = scopes.len().checked_sub(1 + slot.depth as usize);
                match idx.and_then(|i| scopes.get(i)).copied() {
                    Some(Scope::Let(g)) => {
                        let Some(d) = g.defs.get(slot.idx as usize) else {
                            return false;
                        };
                        if d.recursive || !d.params.is_empty() {
                            return false;
                        }
                        let saved = scopes.split_off(idx.unwrap() + 1);
                        let hit = may_be_lvalue(&d.body, ops, scopes, depth + 1);
                        scopes.extend(saved);
                        hit
                    }
                    Some(Scope::Param(p)) => p,
                    Some(Scope::Value) | None => false,
                }
            }
            _ => false,
        }
    }

    fn target_reaches_threaded<'s>(
        e: &'s Expr,
        ops: &'s [OpDef],
        scopes: &mut Vec<Scope<'s>>,
        threaded: &HashSet<ExprId>,
        require_lvalue: bool,
        depth: usize,
    ) -> bool {
        if depth > 64 {
            return true;
        }
        if threaded.contains(&e.id()) {
            return !require_lvalue || may_be_lvalue(e, ops, scopes, depth + 1);
        }
        match &e.kind {
            ExprKind::Label(y) | ExprKind::Prime(y) => {
                target_reaches_threaded(y, ops, scopes, threaded, require_lvalue, depth + 1)
            }
            ExprKind::Fresh(f) => {
                target_reaches_threaded(&f.sub, ops, scopes, threaded, require_lvalue, depth + 1)
            }
            ExprKind::Tuple(xs) => xs.iter().any(|x| {
                target_reaches_threaded(x, ops, scopes, threaded, require_lvalue, depth + 1)
            }),
            ExprKind::Let(g, body) => {
                scopes.push(Scope::Let(g));
                let hit =
                    target_reaches_threaded(body, ops, scopes, threaded, require_lvalue, depth + 1);
                scopes.pop();
                hit
            }
            ExprKind::Call(op, args) => {
                let def = &ops[op.index()];
                if def.rec_fn {
                    return false;
                }
                let arg_threaded = args
                    .iter()
                    .any(|a| target_reaches_threaded(a, ops, scopes, threaded, true, depth + 1));
                let mut inner = if def.params.is_empty() {
                    Vec::new()
                } else {
                    vec![Scope::Param(arg_threaded)]
                };
                target_reaches_threaded(
                    &def.body,
                    ops,
                    &mut inner,
                    threaded,
                    require_lvalue,
                    depth + 1,
                )
            }
            ExprKind::CallLocal(slot, args) => {
                let arg_threaded = args
                    .iter()
                    .any(|a| target_reaches_threaded(a, ops, scopes, threaded, true, depth + 1));
                let idx = scopes.len().checked_sub(1 + slot.depth as usize);
                match idx.and_then(|i| scopes.get(i)).copied() {
                    Some(Scope::Let(g)) => {
                        let Some(d) = g.defs.get(slot.idx as usize) else {
                            return false;
                        };
                        if d.recursive {
                            return false;
                        }
                        let saved = scopes.split_off(idx.unwrap() + 1);
                        if !d.params.is_empty() {
                            scopes.push(Scope::Param(arg_threaded));
                        }
                        let hit = target_reaches_threaded(
                            &d.body,
                            ops,
                            scopes,
                            threaded,
                            require_lvalue,
                            depth + 1,
                        );
                        if !d.params.is_empty() {
                            scopes.pop();
                        }
                        scopes.extend(saved);
                        hit
                    }
                    Some(Scope::Param(p)) => p || arg_threaded,
                    _ => false,
                }
            }
            ExprKind::Local(slot) => {
                let idx = scopes.len().checked_sub(1 + slot.depth as usize);
                match idx.and_then(|i| scopes.get(i)).copied() {
                    Some(Scope::Let(g)) => {
                        let Some(d) = g.defs.get(slot.idx as usize) else {
                            return false;
                        };
                        if d.recursive || !d.params.is_empty() {
                            return false;
                        }
                        let saved = scopes.split_off(idx.unwrap() + 1);
                        let hit = target_reaches_threaded(
                            &d.body,
                            ops,
                            scopes,
                            threaded,
                            require_lvalue,
                            depth + 1,
                        );
                        scopes.extend(saved);
                        hit
                    }
                    Some(Scope::Param(p)) => p,
                    Some(Scope::Value) | None => false,
                }
            }
            _ => false,
        }
    }

    fn temporal_atoms<'a, 's>(plan: &'a TemporalPlan<'s>) -> Vec<&'a TemporalAtom<'s>> {
        let mut out: Vec<&'a TemporalAtom<'s>> = plan.state.iter().chain(&plan.step).collect();
        if let Some(replay) = &plan.replay {
            out.extend(replay.state.iter().chain(&replay.step));
        }
        out
    }

    let init_roots: Vec<&'s Expr> = program.plan.init.iter().collect();
    let mut action_roots: Vec<&'s Expr> = program
        .plan
        .next
        .iter()
        .chain(&program.plan.fairness)
        .chain(actions.iter().map(|a| a.expr))
        .chain(checks.action.iter().map(|c| c.expr))
        .chain(checks.action_constraints.iter().map(|c| c.expr))
        .collect();
    let mut state_roots: Vec<&'s Expr> = program
        .plan
        .checked_exprs()
        .chain(checks.all().map(|(_, c)| c.expr))
        .chain(checks.constraints.iter().map(|c| c.expr))
        .collect();
    if let Some(plan) = temporal {
        for atom in temporal_atoms(plan) {
            match atom.test {
                TemporalTest::Pred(e) => state_roots.push(e),
                TemporalTest::Enabled { act, sub }
                | TemporalTest::Angle { act, sub, .. }
                | TemporalTest::Square { act, sub }
                | TemporalTest::Implied { act, sub } => {
                    action_roots.push(act);
                    action_roots.push(sub);
                }
            }
        }
    }

    // pre-scan whether any CallLocal passes a variable-alias threaded call, so lambdas and
    // operator arguments passed through higher-order parameters know whether their param can
    // carry a threaded alias
    let lambda_gets_threaded = {
        let mut seen = vec![false; ops.len()];
        let mut hit = false;
        fn scan<'s>(
            e: &'s Expr,
            ops: &'s [OpDef],
            scopes: &mut Vec<Scope<'s>>,
            threaded: &HashSet<ExprId>,
            seen: &mut [bool],
            hit: &mut bool,
        ) {
            if *hit {
                return;
            }
            match &e.kind {
                ExprKind::CallLocal(_, args) => {
                    if args
                        .iter()
                        .any(|a| target_reaches_threaded(a, ops, scopes, threaded, true, 0))
                    {
                        *hit = true;
                        return;
                    }
                    for a in args {
                        scan(a, ops, scopes, threaded, seen, hit);
                    }
                }
                ExprKind::Call(op, args) => {
                    for a in args {
                        scan(a, ops, scopes, threaded, seen, hit);
                    }
                    if !std::mem::replace(&mut seen[op.index()], true) {
                        let def = &ops[op.index()];
                        let mut inner = if def.params.is_empty() {
                            Vec::new()
                        } else {
                            vec![Scope::Param(false)]
                        };
                        scan(&def.body, ops, &mut inner, threaded, seen, hit);
                    }
                }
                ExprKind::OpRef(op) => {
                    if !std::mem::replace(&mut seen[op.index()], true) {
                        let def = &ops[op.index()];
                        let mut inner = if def.params.is_empty() {
                            Vec::new()
                        } else {
                            vec![Scope::Param(false)]
                        };
                        scan(&def.body, ops, &mut inner, threaded, seen, hit);
                    }
                }
                ExprKind::Let(g, body) => {
                    scopes.push(Scope::Let(g));
                    for d in &g.defs {
                        if !d.params.is_empty() {
                            scopes.push(Scope::Param(false));
                            scan(&d.body, ops, scopes, threaded, seen, hit);
                            scopes.pop();
                        } else {
                            scan(&d.body, ops, scopes, threaded, seen, hit);
                        }
                    }
                    scan(body, ops, scopes, threaded, seen, hit);
                    scopes.pop();
                }
                ExprKind::Lambda(l) => {
                    scopes.push(Scope::Param(false));
                    scan(&l.body, ops, scopes, threaded, seen, hit);
                    scopes.pop();
                }
                ExprKind::Quant(_, bs, body)
                | ExprKind::FuncCons(bs, body)
                | ExprKind::SetMap(body, bs) => {
                    for b in bs {
                        scan(&b.set, ops, scopes, threaded, seen, hit);
                    }
                    let n = bs.len();
                    for _ in 0..n {
                        scopes.push(Scope::Value);
                    }
                    scan(body, ops, scopes, threaded, seen, hit);
                    scopes.truncate(scopes.len() - n);
                }
                ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                    scan(&b.set, ops, scopes, threaded, seen, hit);
                    scopes.push(Scope::Value);
                    scan(body, ops, scopes, threaded, seen, hit);
                    scopes.pop();
                }
                ExprKind::Except(f, updates) => {
                    scan(f, ops, scopes, threaded, seen, hit);
                    for (path, rhs) in updates {
                        for el in path {
                            if let PathEl::Idx(xs) = el {
                                for x in xs {
                                    scan(x, ops, scopes, threaded, seen, hit);
                                }
                            }
                        }
                        scopes.push(Scope::Value);
                        scan(rhs, ops, scopes, threaded, seen, hit);
                        scopes.pop();
                    }
                }
                _ => e.each_child(&mut |c| scan(c, ops, scopes, threaded, seen, hit)),
            }
        }
        let mut scopes = Vec::new();
        for &r in init_roots.iter().chain(&action_roots).chain(&state_roots) {
            scan(r, ops, &mut scopes, threaded, &mut seen, &mut hit);
            if hit {
                break;
            }
        }
        hit
    };

    struct Walker<'s> {
        ops: &'s [OpDef],
        threaded: &'s HashSet<ExprId>,
        lambda_gets_threaded: bool,
        // indexed by [op.index()][in_init as usize][passed_threaded as usize]
        seen: Vec<[[bool; 2]; 2]>,
        hit: bool,
    }

    impl<'s> Walker<'s> {
        fn visit(&mut self, e: &'s Expr, scopes: &mut Vec<Scope<'s>>, in_init: bool) {
            if self.hit {
                return;
            }
            let target = match &e.kind {
                ExprKind::Fresh(f) => Some((&f.sub, false)),
                ExprKind::Prime(inner) => Some((inner.as_ref(), false)),
                ExprKind::Unchanged(x) | ExprKind::SquareAct(_, x) | ExprKind::AngleAct(_, x) => {
                    Some((x.as_ref(), false))
                }
                ExprKind::Eq(lhs, _) | ExprKind::In(lhs, _) if in_init => {
                    Some((lhs.as_ref(), true))
                }
                ExprKind::Builtin(BuiltinId::Subseteq, args) if in_init && args.len() == 2 => {
                    Some((&args[0], true))
                }
                _ => None,
            };
            if let Some((x, require_lvalue)) = target
                && target_reaches_threaded(x, self.ops, scopes, self.threaded, require_lvalue, 0)
            {
                self.hit = true;
                return;
            }

            match &e.kind {
                ExprKind::Enabled(inner) => {
                    self.visit(inner, scopes, false);
                }
                ExprKind::Call(op, args) => {
                    let arg_threaded = args.iter().any(|a| {
                        target_reaches_threaded(a, self.ops, scopes, self.threaded, true, 0)
                    });
                    for a in args {
                        self.visit(a, scopes, in_init);
                    }
                    let slot =
                        &mut self.seen[op.index()][usize::from(in_init)][usize::from(arg_threaded)];
                    if !std::mem::replace(slot, true) {
                        let def = &self.ops[op.index()];
                        let mut inner = if def.params.is_empty() {
                            Vec::new()
                        } else {
                            vec![Scope::Param(arg_threaded)]
                        };
                        self.visit(&def.body, &mut inner, in_init);
                    }
                }
                ExprKind::OpRef(op) => {
                    let arg_threaded = self.lambda_gets_threaded;
                    let slot =
                        &mut self.seen[op.index()][usize::from(in_init)][usize::from(arg_threaded)];
                    if !std::mem::replace(slot, true) {
                        let def = &self.ops[op.index()];
                        let mut inner = if def.params.is_empty() {
                            Vec::new()
                        } else {
                            vec![Scope::Param(arg_threaded)]
                        };
                        self.visit(&def.body, &mut inner, in_init);
                    }
                }
                ExprKind::Let(g, body) => {
                    scopes.push(Scope::Let(g));
                    for d in &g.defs {
                        if !d.params.is_empty() {
                            scopes.push(Scope::Param(self.lambda_gets_threaded));
                            self.visit(&d.body, scopes, in_init);
                            scopes.pop();
                        } else {
                            self.visit(&d.body, scopes, in_init);
                        }
                    }
                    self.visit(body, scopes, in_init);
                    scopes.pop();
                }
                ExprKind::Lambda(l) => {
                    scopes.push(Scope::Param(self.lambda_gets_threaded));
                    self.visit(&l.body, scopes, in_init);
                    scopes.pop();
                }
                ExprKind::Quant(_, bs, body)
                | ExprKind::FuncCons(bs, body)
                | ExprKind::SetMap(body, bs) => {
                    for b in bs {
                        self.visit(&b.set, scopes, in_init);
                    }
                    let n = bs.len();
                    for _ in 0..n {
                        scopes.push(Scope::Value);
                    }
                    self.visit(body, scopes, in_init);
                    scopes.truncate(scopes.len() - n);
                }
                ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                    self.visit(&b.set, scopes, in_init);
                    scopes.push(Scope::Value);
                    self.visit(body, scopes, in_init);
                    scopes.pop();
                }
                ExprKind::Except(f, updates) => {
                    self.visit(f, scopes, in_init);
                    for (path, rhs) in updates {
                        for el in path {
                            if let PathEl::Idx(xs) = el {
                                for x in xs {
                                    self.visit(x, scopes, in_init);
                                }
                            }
                        }
                        scopes.push(Scope::Value);
                        self.visit(rhs, scopes, in_init);
                        scopes.pop();
                    }
                }
                _ => e.each_child(&mut |c| self.visit(c, scopes, in_init)),
            }
        }
    }

    let mut walker = Walker {
        ops,
        threaded,
        lambda_gets_threaded,
        seen: vec![[[false; 2]; 2]; ops.len()],
        hit: false,
    };
    let mut scopes = Vec::new();
    for (roots, in_init) in [
        (&init_roots, true),
        (&action_roots, false),
        (&state_roots, false),
    ] {
        for &r in roots {
            walker.visit(r, &mut scopes, in_init);
            if walker.hit {
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::FrozenSemanticStore;
    use crate::eval::{Machine, RootEntry, stack_for};
    use crate::load::{LoadMode, Options, Program, load};
    use crate::startup::run_startup;
    use crate::value::Cutoff;
    use crate::{Recorded, capability};

    /// What a machine holds of definition `name`: the declaration's own value, the root table's
    /// and whether startup stored one on the declaration
    fn held(m: &Machine<'_>, name: &str) -> (Option<String>, String, bool) {
        let at = |op: &warpspec_sema::hir::OpDef| op.name == name;
        let i = m
            .prog
            .hir
            .ops
            .as_slice()
            .iter()
            .position(at)
            .expect("a definition");
        let cache = &m.prog.caches[i];
        let root = match &*cache.root.borrow() {
            RootEntry::Definition => "definition".into(),
            RootEntry::Value(v) => v.to_string(),
            RootEntry::Function => "function".into(),
        };
        let memo = cache.memo.borrow().value().map(ToString::to_string);
        (memo, root, cache.declared.get())
    }

    /// Under seed 1 TLC draws 731 for `Z`'s place, which the root table keeps, then 411 for
    /// the constant `D` replaces. The others print, so startup computes each in its place
    #[test]
    fn a_thawed_machine_keeps_the_root_table_apart_from_the_declarations() {
        let dir = std::env::temp_dir().join(format!("warpspec-root-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let write = |f: &str, text: &str| std::fs::write(dir.join(f), text).expect("write a file");
        write(
            "Z.tla",
            "---- MODULE Z ----\nEXTENDS TLC, Naturals\nD == RandomElement(1..1000)\n====\n",
        );
        write(
            "M.tla",
            "---- MODULE M ----\nEXTENDS Z\nCONSTANT C\nVARIABLE x\nOnce == CHOOSE s \\in {{3, 5}} : PrintT(s)\n\
             R[n \\in CHOOSE s \\in {{0, 1}} : PrintT(s)] == IF n = 0 THEN 0 ELSE R[n - 1]\n\
             Init == x = 0\nNext == UNCHANGED x\n====\n",
        );
        write("M.cfg", "CONSTANT C <- D\nINIT Init\nNEXT Next\n");
        let opts = Options {
            seed: Some(1),
            ..Options::default()
        };
        let prog = load(
            &dir.join("M.tla"),
            &dir.join("M.cfg"),
            &opts,
            LoadMode::Finalized,
        )
        .expect("the spec loads");
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
        let machine = |prog| {
            Machine::with_limits(
                prog,
                capability::grant(Recorded::default()),
                Cutoff::default(),
                Default::default(),
                stack_for(None),
            )
        };
        let m = machine(&prog);
        run_startup(&m, &mut Vec::new()).expect("startup");
        let store = FrozenSemanticStore::freeze(&m).expect("a snapshot");
        let thawed = Program::instance(Arc::clone(prog.frozen()), &store).expect("a program");
        let t = machine(&thawed);
        store.thaw(&t).expect("a thawed machine");
        for m in [&m, &t] {
            assert_eq!(held(m, "D"), (Some("411".into()), "731".into(), true));
            let once = "{3, 5}".to_string();
            assert_eq!(held(m, "Once"), (Some(once.clone()), once, true));
            assert_eq!(held(m, "R"), (None, "function".into(), true));
            assert_eq!(held(m, "Init"), (None, "definition".into(), false));
        }
    }
}
