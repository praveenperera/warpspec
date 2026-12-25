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

use std::ops::Range;
use std::sync::Arc;

use warpspec_abi::effect_gate::EffectCount;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, LetGroup, LocalSlot, OpDef};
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
    /// An action or ENABLED `UNCHANGED` / `[A]_v` crosses a substituting `INSTANCE` boundary
    /// for a non-variable expression, or wraps a `LET` / labeled tuple, where compiled
    /// backends do not match TLC's `processUnchangedImpl` boundary rule
    UnchangedBoundary,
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
            Self::UnchangedBoundary => {
                "UNCHANGED crosses a substituting INSTANCE, LET, or label boundary that compiled \
                 backends do not match"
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
        if has_uncompilable_unchanged_boundary(&self.program, &checks, &actions, temporal.as_ref())
        {
            return Err(CompileDecline::UnchangedBoundary);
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

/// Whether `program` can reach a threaded parameterized-instance alias inside an Init
/// predicate, ENABLED form, or action assignment/UNCHANGED context where compiled backends do
/// not unfold parameterized calls as variable aliases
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
    fn walk<'s>(roots: &[&'s Expr], ops: &'s [OpDef], visit: &mut dyn FnMut(&'s Expr)) {
        let mut seen = vec![false; ops.len()];
        fn go<'s>(
            e: &'s Expr,
            ops: &'s [OpDef],
            seen: &mut [bool],
            visit: &mut dyn FnMut(&'s Expr),
        ) {
            visit(e);
            if let ExprKind::Call(op, _) | ExprKind::OpRef(op) = &e.kind
                && !std::mem::replace(&mut seen[op.index()], true)
            {
                go(&ops[op.index()].body, ops, seen, visit);
            }
            e.each_child(&mut |c| go(c, ops, seen, visit));
        }
        for &r in roots {
            go(r, ops, &mut seen, visit);
        }
    }
    let is_var_tuple = |e: &Expr| -> bool {
        fn ok(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Var(_) => true,
                ExprKind::Tuple(xs) => xs.iter().all(ok),
                _ => false,
            }
        }
        ok(e)
    };
    let may_resolve_alias = |e: &Expr| {
        matches!(
            e.kind,
            ExprKind::Call(..)
                | ExprKind::CallLocal(..)
                | ExprKind::Local(_)
                | ExprKind::Label(_)
                | ExprKind::Let(..)
                | ExprKind::Fresh(_)
                | ExprKind::Prime(_)
        )
    };
    fn temporal_atoms<'a, 's>(plan: &'a TemporalPlan<'s>) -> Vec<&'a TemporalAtom<'s>> {
        let mut out: Vec<&'a TemporalAtom<'s>> = plan.state.iter().chain(&plan.step).collect();
        if let Some(replay) = &plan.replay {
            out.extend(replay.state.iter().chain(&replay.step));
        }
        out
    }
    // any threaded alias reachable from Init or ENABLED/Fresh can assign or prime a variable
    let mut init_and_enabled: Vec<&'s Expr> = program.plan.init.iter().collect();
    let mut all_roots: Vec<&'s Expr> = program
        .plan
        .checked_exprs()
        .chain(actions.iter().map(|a| a.expr))
        .chain(checks.all().map(|(_, c)| c.expr))
        .chain(checks.constraints.iter().map(|c| c.expr))
        .chain(checks.action_constraints.iter().map(|c| c.expr))
        .collect();
    if let Some(plan) = temporal {
        for atom in temporal_atoms(plan) {
            match atom.test {
                TemporalTest::Pred(e) => all_roots.push(e),
                TemporalTest::Enabled { act, sub } => {
                    init_and_enabled.push(act);
                    init_and_enabled.push(sub);
                    all_roots.push(act);
                    all_roots.push(sub);
                }
                TemporalTest::Angle { act, sub, .. }
                | TemporalTest::Square { act, sub }
                | TemporalTest::Implied { act, sub } => {
                    all_roots.push(act);
                    all_roots.push(sub);
                }
            }
        }
    }
    let needs_threaded_alias = |roots: &[&'s Expr]| -> bool {
        let mut saw_threaded = false;
        let mut saw_alias_form = false;
        walk(roots, ops, &mut |e| {
            if program.threaded_aliases.contains(&e.id()) {
                saw_threaded = true;
            }
            match &e.kind {
                ExprKind::Prime(_) | ExprKind::Fresh(_) => saw_alias_form = true,
                ExprKind::Unchanged(x) | ExprKind::SquareAct(_, x) | ExprKind::AngleAct(_, x)
                    if !is_var_tuple(x) =>
                {
                    saw_alias_form = true;
                }
                ExprKind::Eq(lhs, _) | ExprKind::In(lhs, _) if may_resolve_alias(lhs) => {
                    saw_alias_form = true;
                }
                ExprKind::Builtin(BuiltinId::Subseteq, args)
                    if args.len() == 2 && may_resolve_alias(&args[0]) =>
                {
                    saw_alias_form = true;
                }
                _ => {}
            }
        });
        saw_threaded && saw_alias_form
    };
    let mut enabled_roots: Vec<&'s Expr> = Vec::new();
    walk(&all_roots, ops, &mut |e| match &e.kind {
        ExprKind::Enabled(inner) => enabled_roots.push(inner),
        ExprKind::Fresh(f) => enabled_roots.push(&f.sub),
        _ => {}
    });
    init_and_enabled.extend(enabled_roots);
    if needs_threaded_alias(&init_and_enabled) {
        return true;
    }
    // in action contexts, a threaded alias can only enter alias/UNCHANGED resolution when a
    // prime wrapper, non-variable UNCHANGED/action subscript, or alias-shaped assignment LHS
    // is reachable alongside it
    let mut action_roots: Vec<&'s Expr> = program
        .plan
        .next
        .iter()
        .chain(&program.plan.fairness)
        .chain(actions.iter().map(|a| a.expr))
        .chain(checks.action.iter().map(|c| c.expr))
        .chain(checks.action_constraints.iter().map(|c| c.expr))
        .collect();
    if let Some(plan) = temporal {
        for atom in temporal_atoms(plan) {
            match atom.test {
                TemporalTest::Pred(_) => {}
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
    needs_threaded_alias(&action_roots)
}

/// Whether `program` can reach an action or `ENABLED` `UNCHANGED` / `[A]_v` whose target
/// crosses a substituting `INSTANCE` boundary for a non-variable expression (such as
/// `UNCHANGED I!vars`), or wraps a `LET` or labeled non-variable expression, while any
/// referenced variable may still be unassigned, where compiled backends' `tuple_parts`
/// diverges from TLC's `processUnchangedImpl` / `enabledUnchangedImpl`
fn has_uncompilable_unchanged_boundary<'s>(
    program: &'s FrozenProgram,
    checks: &ActiveChecks<'s>,
    actions: &[StartupAction<'s>],
    temporal: Option<&TemporalPlan<'s>>,
) -> bool {
    const MAX_ASSIGNED_VISITS: usize = 4096;

    let ops = program.hir.ops.as_slice();
    let boundaries = &program.subst_boundary_calls;
    let nvars = program.hir.vars.len();

    #[derive(Clone, Copy)]
    enum Frame<'s> {
        Let(&'s LetGroup),
        Other,
    }

    fn lookup_let<'a, 's>(
        frames: &'a [Frame<'s>],
        slot: LocalSlot,
    ) -> Option<(&'s warpspec_sema::hir::LetDef, &'a [Frame<'s>])> {
        let idx = frames.len().checked_sub(1 + slot.depth as usize)?;
        match frames[idx] {
            Frame::Let(g) => g.defs.get(slot.idx as usize).map(|d| (d, &frames[..=idx])),
            Frame::Other => None,
        }
    }

    fn resolves_to_single_var(e: &Expr, ops: &[OpDef], frames: &[Frame<'_>], depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match &e.kind {
            ExprKind::Var(_) | ExprKind::Fresh(_) => true,
            ExprKind::Label(y) => resolves_to_single_var(y, ops, frames, depth + 1),
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &ops[op.index()];
                def.params.is_empty() && resolves_to_single_var(&def.body, ops, &[], depth + 1)
            }
            ExprKind::Local(slot) => lookup_let(frames, *slot).is_some_and(|(d, df)| {
                d.params.is_empty() && resolves_to_single_var(&d.body, ops, df, depth + 1)
            }),
            _ => false,
        }
    }

    /// Plain state variable named by `e` through zero-arity definitions (no `Label` or `Fresh`)
    fn resolve_plain_var(
        e: &Expr,
        ops: &[OpDef],
        frames: &[Frame<'_>],
        depth: usize,
    ) -> Option<usize> {
        if depth > 32 {
            return None;
        }
        match &e.kind {
            ExprKind::Var(v) => Some(v.index()),
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &ops[op.index()];
                if def.params.is_empty() && !def.rec_fn {
                    resolve_plain_var(&def.body, ops, &[], depth + 1)
                } else {
                    None
                }
            }
            ExprKind::Local(slot) => lookup_let(frames, *slot).and_then(|(d, df)| {
                if d.params.is_empty() {
                    resolve_plain_var(&d.body, ops, df, depth + 1)
                } else {
                    None
                }
            }),
            _ => None,
        }
    }

    fn resolve_primed_var(e: &Expr, ops: &[OpDef], frames: &[Frame<'_>]) -> Option<usize> {
        match &e.kind {
            ExprKind::Primed(v) => Some(v.index()),
            ExprKind::Prime(inner) => resolve_plain_var(inner, ops, frames, 0),
            _ => None,
        }
    }

    /// Collect state variables assigned by a non-boundary `UNCHANGED u` target
    fn collect_unchanged_vars(
        u: &Expr,
        ops: &[OpDef],
        frames: &[Frame<'_>],
        boundaries: &std::collections::HashSet<ExprId>,
        assigned: &mut [bool],
        depth: usize,
    ) {
        if depth > 32 {
            return;
        }
        match &u.kind {
            ExprKind::Var(v) => {
                if let Some(slot) = assigned.get_mut(v.index()) {
                    *slot = true;
                }
            }
            ExprKind::Tuple(xs) => {
                for x in xs {
                    collect_unchanged_vars(x, ops, frames, boundaries, assigned, depth + 1);
                }
            }
            ExprKind::Label(y) => {
                if let Some(v) = resolve_plain_var(y, ops, frames, 0)
                    && let Some(slot) = assigned.get_mut(v)
                {
                    *slot = true;
                }
            }
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &ops[op.index()];
                if !def.params.is_empty() || def.rec_fn {
                    return;
                }
                if boundaries.contains(&u.id()) {
                    if let Some(v) = resolve_plain_var(&def.body, ops, &[], 0)
                        && let Some(slot) = assigned.get_mut(v)
                    {
                        *slot = true;
                    }
                } else {
                    collect_unchanged_vars(&def.body, ops, &[], boundaries, assigned, depth + 1);
                }
            }
            ExprKind::Local(slot) => {
                if let Some((d, df)) = lookup_let(frames, *slot)
                    && d.params.is_empty()
                {
                    if boundaries.contains(&u.id()) {
                        if let Some(v) = resolve_plain_var(&d.body, ops, df, 0)
                            && let Some(s) = assigned.get_mut(v)
                        {
                            *s = true;
                        }
                    } else {
                        collect_unchanged_vars(&d.body, ops, df, boundaries, assigned, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    /// Mark state variables definitely assigned by conjunct `e` when `e` succeeds
    fn collect_def_assigned<'s>(
        e: &'s Expr,
        ops: &'s [OpDef],
        frames: &mut Vec<Frame<'s>>,
        boundaries: &std::collections::HashSet<ExprId>,
        suspicious_arg: bool,
        assigned: &mut [bool],
        depth: usize,
    ) {
        if depth > 32 {
            return;
        }
        match &e.kind {
            ExprKind::Eq(lhs, _) | ExprKind::In(lhs, _) => {
                if let Some(v) = resolve_primed_var(lhs, ops, frames)
                    && let Some(slot) = assigned.get_mut(v)
                {
                    *slot = true;
                }
            }
            ExprKind::Unchanged(u) => {
                if !has_unchanged_mismatch(u, ops, frames, boundaries, suspicious_arg, 0) {
                    collect_unchanged_vars(u, ops, frames, boundaries, assigned, 0);
                }
            }
            ExprKind::And(xs) => {
                for x in xs {
                    collect_def_assigned(
                        x,
                        ops,
                        frames,
                        boundaries,
                        suspicious_arg,
                        assigned,
                        depth + 1,
                    );
                }
            }
            ExprKind::Label(y) => {
                collect_def_assigned(
                    y,
                    ops,
                    frames,
                    boundaries,
                    suspicious_arg,
                    assigned,
                    depth + 1,
                );
            }
            ExprKind::Let(g, body) => {
                frames.push(Frame::Let(g));
                collect_def_assigned(
                    body,
                    ops,
                    frames,
                    boundaries,
                    suspicious_arg,
                    assigned,
                    depth + 1,
                );
                frames.pop();
            }
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &ops[op.index()];
                if def.params.is_empty() && !def.rec_fn {
                    let mut op_frames = Vec::new();
                    collect_def_assigned(
                        &def.body,
                        ops,
                        &mut op_frames,
                        boundaries,
                        suspicious_arg,
                        assigned,
                        depth + 1,
                    );
                }
            }
            ExprKind::Local(slot) => {
                if let Some((d, df)) = lookup_let(frames, *slot)
                    && d.params.is_empty()
                {
                    let mut def_frames = df.to_vec();
                    collect_def_assigned(
                        &d.body,
                        ops,
                        &mut def_frames,
                        boundaries,
                        suspicious_arg,
                        assigned,
                        depth + 1,
                    );
                }
            }
            _ => {}
        }
    }

    /// Whether `e` evaluates purely to state variables (through tuples, labels, or zero-arity
    /// definitions) that are all already definitely assigned in `assigned`, so TLC's
    /// `verifyUnchanged` (`e' = e`) agrees with compiled `tuple_parts`
    fn unchanged_all_assigned(
        e: &Expr,
        ops: &[OpDef],
        frames: &[Frame<'_>],
        assigned: &[bool],
        depth: usize,
    ) -> bool {
        if depth > 32 {
            return false;
        }
        match &e.kind {
            ExprKind::Var(v) => assigned.get(v.index()).copied().unwrap_or(false),
            ExprKind::Tuple(xs) => xs
                .iter()
                .all(|y| unchanged_all_assigned(y, ops, frames, assigned, depth + 1)),
            ExprKind::Label(y) => unchanged_all_assigned(y, ops, frames, assigned, depth + 1),
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &ops[op.index()];
                def.params.is_empty()
                    && !def.rec_fn
                    && unchanged_all_assigned(&def.body, ops, &[], assigned, depth + 1)
            }
            ExprKind::Local(slot) => lookup_let(frames, *slot).is_some_and(|(d, df)| {
                d.params.is_empty() && unchanged_all_assigned(&d.body, ops, df, assigned, depth + 1)
            }),
            _ => false,
        }
    }

    fn has_unchanged_mismatch(
        e: &Expr,
        ops: &[OpDef],
        frames: &[Frame<'_>],
        boundaries: &std::collections::HashSet<ExprId>,
        suspicious_arg: bool,
        depth: usize,
    ) -> bool {
        if depth > 32 {
            return true;
        }
        match &e.kind {
            ExprKind::Tuple(xs) => xs.iter().any(|y| {
                has_unchanged_mismatch(y, ops, frames, boundaries, suspicious_arg, depth + 1)
            }),
            ExprKind::Label(y) => !resolves_to_single_var(y, ops, frames, 0),
            ExprKind::Let(..) => true,
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &ops[op.index()];
                if !def.params.is_empty() {
                    return false;
                }
                if boundaries.contains(&e.id()) {
                    !resolves_to_single_var(&def.body, ops, &[], 0)
                } else if !def.rec_fn {
                    has_unchanged_mismatch(
                        &def.body,
                        ops,
                        &[],
                        boundaries,
                        suspicious_arg,
                        depth + 1,
                    )
                } else {
                    false
                }
            }
            ExprKind::Local(slot) => match lookup_let(frames, *slot) {
                Some((d, df)) if d.params.is_empty() => {
                    if boundaries.contains(&e.id()) {
                        !resolves_to_single_var(&d.body, ops, df, 0)
                    } else {
                        has_unchanged_mismatch(
                            &d.body,
                            ops,
                            df,
                            boundaries,
                            suspicious_arg,
                            depth + 1,
                        )
                    }
                }
                Some(_) => false,
                None => suspicious_arg,
            },
            _ => false,
        }
    }

    fn walk_scoped<'s>(
        e: &'s Expr,
        ops: &'s [OpDef],
        frames: &mut Vec<Frame<'s>>,
        seen: &mut [bool],
        visit: &mut dyn FnMut(&'s Expr, &[Frame<'s>]),
    ) {
        visit(e, frames);
        match &e.kind {
            ExprKind::Call(op, args) => {
                for a in args {
                    walk_scoped(a, ops, frames, seen, visit);
                }
                if !std::mem::replace(&mut seen[op.index()], true) {
                    let def = &ops[op.index()];
                    let mut op_frames = if def.params.is_empty() {
                        Vec::new()
                    } else {
                        vec![Frame::Other]
                    };
                    walk_scoped(&def.body, ops, &mut op_frames, seen, visit);
                }
            }
            ExprKind::OpRef(op) => {
                if !std::mem::replace(&mut seen[op.index()], true) {
                    let def = &ops[op.index()];
                    let mut op_frames = if def.params.is_empty() {
                        Vec::new()
                    } else {
                        vec![Frame::Other]
                    };
                    walk_scoped(&def.body, ops, &mut op_frames, seen, visit);
                }
            }
            ExprKind::Let(g, body) => {
                frames.push(Frame::Let(g));
                for d in &g.defs {
                    if !d.params.is_empty() {
                        frames.push(Frame::Other);
                    }
                    walk_scoped(&d.body, ops, frames, seen, visit);
                    if !d.params.is_empty() {
                        frames.pop();
                    }
                }
                walk_scoped(body, ops, frames, seen, visit);
                frames.pop();
            }
            ExprKind::Quant(_, bs, body)
            | ExprKind::SetMap(body, bs)
            | ExprKind::FuncCons(bs, body) => {
                for b in bs {
                    walk_scoped(&b.set, ops, frames, seen, visit);
                }
                let n = bs.len();
                frames.extend(std::iter::repeat_n(Frame::Other, n));
                walk_scoped(body, ops, frames, seen, visit);
                frames.truncate(frames.len() - n);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                walk_scoped(&b.set, ops, frames, seen, visit);
                frames.push(Frame::Other);
                walk_scoped(body, ops, frames, seen, visit);
                frames.pop();
            }
            ExprKind::Lambda(l) => {
                frames.push(Frame::Other);
                walk_scoped(&l.body, ops, frames, seen, visit);
                frames.pop();
            }
            ExprKind::Except(f, ups) => {
                walk_scoped(f, ops, frames, seen, visit);
                for (path, rhs) in ups {
                    for el in path {
                        if let warpspec_sema::hir::PathEl::Idx(ix) = el {
                            for i in ix {
                                walk_scoped(i, ops, frames, seen, visit);
                            }
                        }
                    }
                    frames.push(Frame::Other);
                    walk_scoped(rhs, ops, frames, seen, visit);
                    frames.pop();
                }
            }
            _ => e.each_child(&mut |c| walk_scoped(c, ops, frames, seen, visit)),
        }
    }

    struct ActionCheck<'s> {
        ops: &'s [OpDef],
        boundaries: &'s std::collections::HashSet<ExprId>,
        suspicious_arg: bool,
        nvars: usize,
        seen_empty: Vec<bool>,
        seen_assigned: std::collections::HashSet<(usize, Box<[bool]>)>,
        active: Vec<bool>,
        mismatch: bool,
    }

    impl<'s> ActionCheck<'s> {
        fn check_op(&mut self, op_idx: usize, assigned: &[bool]) {
            if self.mismatch || self.active[op_idx] || self.seen_empty[op_idx] {
                return;
            }
            let empty = assigned.iter().all(|&b| !b);
            if !empty {
                if self.seen_assigned.len() >= MAX_ASSIGNED_VISITS {
                    self.mismatch = true;
                    return;
                }
                if !self
                    .seen_assigned
                    .insert((op_idx, assigned.to_vec().into_boxed_slice()))
                {
                    return;
                }
            }
            self.active[op_idx] = true;
            let def = &self.ops[op_idx];
            let mut op_frames = if def.params.is_empty() {
                Vec::new()
            } else {
                vec![Frame::Other]
            };
            let mut op_assigned = assigned.to_vec();
            self.walk(&def.body, &mut op_frames, &mut op_assigned);
            self.active[op_idx] = false;
            if empty && !self.mismatch {
                self.seen_empty[op_idx] = true;
            }
        }

        fn walk(&mut self, e: &'s Expr, frames: &mut Vec<Frame<'s>>, assigned: &mut [bool]) {
            if self.mismatch {
                return;
            }
            match &e.kind {
                ExprKind::Unchanged(x) => {
                    if has_unchanged_mismatch(
                        x,
                        self.ops,
                        frames,
                        self.boundaries,
                        self.suspicious_arg,
                        0,
                    ) && !unchanged_all_assigned(x, self.ops, frames, assigned, 0)
                    {
                        self.mismatch = true;
                        return;
                    }
                    let mut child_assigned = assigned.to_vec();
                    self.walk(x, frames, &mut child_assigned);
                }
                ExprKind::SquareAct(act, sub) => {
                    // `[A]_v` is `A \/ UNCHANGED v`, so `v` sees assignments before `A`
                    if has_unchanged_mismatch(
                        sub,
                        self.ops,
                        frames,
                        self.boundaries,
                        self.suspicious_arg,
                        0,
                    ) && !unchanged_all_assigned(sub, self.ops, frames, assigned, 0)
                    {
                        self.mismatch = true;
                        return;
                    }
                    let mut act_assigned = assigned.to_vec();
                    self.walk(act, frames, &mut act_assigned);
                    let mut sub_assigned = assigned.to_vec();
                    self.walk(sub, frames, &mut sub_assigned);
                }
                ExprKind::Enabled(inner) => {
                    // ENABLED evaluates a fresh next state with no primed variables assigned
                    let mut fresh_assigned = vec![false; self.nvars];
                    self.walk(inner, frames, &mut fresh_assigned);
                }
                ExprKind::And(xs) => {
                    for x in xs {
                        self.walk(x, frames, assigned);
                        if self.mismatch {
                            return;
                        }
                        collect_def_assigned(
                            x,
                            self.ops,
                            frames,
                            self.boundaries,
                            self.suspicious_arg,
                            assigned,
                            0,
                        );
                    }
                }
                ExprKind::Call(op, args) => {
                    for a in args {
                        let mut arg_assigned = assigned.to_vec();
                        self.walk(a, frames, &mut arg_assigned);
                        if self.mismatch {
                            return;
                        }
                    }
                    self.check_op(op.index(), assigned);
                }
                ExprKind::OpRef(op) => {
                    let empty = vec![false; self.nvars];
                    self.check_op(op.index(), &empty);
                }
                ExprKind::Let(g, body) => {
                    frames.push(Frame::Let(g));
                    for d in &g.defs {
                        if !d.params.is_empty() {
                            frames.push(Frame::Other);
                        }
                        let mut def_assigned = assigned.to_vec();
                        self.walk(&d.body, frames, &mut def_assigned);
                        if !d.params.is_empty() {
                            frames.pop();
                        }
                        if self.mismatch {
                            frames.pop();
                            return;
                        }
                    }
                    let mut body_assigned = assigned.to_vec();
                    self.walk(body, frames, &mut body_assigned);
                    frames.pop();
                }
                ExprKind::Quant(_, bs, body)
                | ExprKind::SetMap(body, bs)
                | ExprKind::FuncCons(bs, body) => {
                    for b in bs {
                        let mut set_assigned = assigned.to_vec();
                        self.walk(&b.set, frames, &mut set_assigned);
                        if self.mismatch {
                            return;
                        }
                    }
                    let n = bs.len();
                    frames.extend(std::iter::repeat_n(Frame::Other, n));
                    let mut body_assigned = assigned.to_vec();
                    self.walk(body, frames, &mut body_assigned);
                    frames.truncate(frames.len() - n);
                }
                ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                    let mut set_assigned = assigned.to_vec();
                    self.walk(&b.set, frames, &mut set_assigned);
                    frames.push(Frame::Other);
                    let mut body_assigned = assigned.to_vec();
                    self.walk(body, frames, &mut body_assigned);
                    frames.pop();
                }
                ExprKind::Lambda(l) => {
                    frames.push(Frame::Other);
                    let mut body_assigned = vec![false; self.nvars];
                    self.walk(&l.body, frames, &mut body_assigned);
                    frames.pop();
                }
                ExprKind::Except(f, ups) => {
                    let mut f_assigned = assigned.to_vec();
                    self.walk(f, frames, &mut f_assigned);
                    for (path, rhs) in ups {
                        for el in path {
                            if let warpspec_sema::hir::PathEl::Idx(ix) = el {
                                for i in ix {
                                    let mut i_assigned = assigned.to_vec();
                                    self.walk(i, frames, &mut i_assigned);
                                }
                            }
                        }
                        frames.push(Frame::Other);
                        let mut rhs_assigned = assigned.to_vec();
                        self.walk(rhs, frames, &mut rhs_assigned);
                        frames.pop();
                    }
                }
                _ => e.each_child(&mut |c| {
                    let mut child_assigned = assigned.to_vec();
                    self.walk(c, frames, &mut child_assigned);
                }),
            }
        }
    }

    fn temporal_atoms<'a, 's>(plan: &'a TemporalPlan<'s>) -> Vec<&'a TemporalAtom<'s>> {
        let mut out: Vec<&'a TemporalAtom<'s>> = plan.state.iter().chain(&plan.step).collect();
        if let Some(replay) = &plan.replay {
            out.extend(replay.state.iter().chain(&replay.step));
        }
        out
    }

    let mut all_roots: Vec<&'s Expr> = program
        .plan
        .checked_exprs()
        .chain(actions.iter().map(|a| a.expr))
        .chain(checks.all().map(|(_, c)| c.expr))
        .chain(checks.constraints.iter().map(|c| c.expr))
        .chain(checks.action_constraints.iter().map(|c| c.expr))
        .collect();
    // only contexts where primed variables may still be unassigned can diverge from TLC's
    // `processUnchangedImpl` / `enabledUnchangedImpl`
    let mut action_roots: Vec<&'s Expr> = program
        .plan
        .init
        .iter()
        .chain(&program.plan.next)
        .chain(actions.iter().map(|a| a.expr))
        .collect();
    if let Some(plan) = temporal {
        for atom in temporal_atoms(plan) {
            match atom.test {
                TemporalTest::Pred(e) => all_roots.push(e),
                TemporalTest::Enabled { act, sub } => {
                    all_roots.push(act);
                    all_roots.push(sub);
                    action_roots.push(act);
                }
                TemporalTest::Angle { act, sub, .. }
                | TemporalTest::Square { act, sub }
                | TemporalTest::Implied { act, sub } => {
                    all_roots.push(act);
                    all_roots.push(sub);
                }
            }
        }
    }

    // collect ENABLED roots from anywhere in the spec, and check whether a boundary/label/let
    // expression is passed as an operator argument that could enter `UNCHANGED p`
    let mut enabled_roots: Vec<&'s Expr> = Vec::new();
    let mut suspicious_arg_all = false;
    {
        let mut seen = vec![false; ops.len()];
        let mut frames = Vec::new();
        for &r in &all_roots {
            walk_scoped(r, ops, &mut frames, &mut seen, &mut |e, fs| {
                if let ExprKind::Enabled(inner) = &e.kind {
                    enabled_roots.push(inner);
                }
                if let ExprKind::Call(_, args) | ExprKind::CallLocal(_, args) = &e.kind {
                    for a in args {
                        if has_unchanged_mismatch(a, ops, fs, boundaries, false, 0) {
                            suspicious_arg_all = true;
                        }
                    }
                }
            });
        }
    }
    let mut suspicious_arg_action = false;
    {
        let mut seen = vec![false; ops.len()];
        let mut frames = Vec::new();
        for &r in &action_roots {
            walk_scoped(r, ops, &mut frames, &mut seen, &mut |e, fs| {
                if let ExprKind::Call(_, args) | ExprKind::CallLocal(_, args) = &e.kind {
                    for a in args {
                        if has_unchanged_mismatch(a, ops, fs, boundaries, false, 0) {
                            suspicious_arg_action = true;
                        }
                    }
                }
            });
        }
    }

    let check_roots = |roots: &[&'s Expr], suspicious_arg: bool| -> bool {
        let mut checker = ActionCheck {
            ops,
            boundaries,
            suspicious_arg,
            nvars,
            seen_empty: vec![false; ops.len()],
            seen_assigned: std::collections::HashSet::new(),
            active: vec![false; ops.len()],
            mismatch: false,
        };
        let mut frames = Vec::new();
        for &r in roots {
            let mut assigned = vec![false; nvars];
            checker.walk(r, &mut frames, &mut assigned);
            if checker.mismatch {
                return true;
            }
        }
        false
    };

    check_roots(&action_roots, suspicious_arg_action)
        || check_roots(&enabled_roots, suspicious_arg_all)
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
