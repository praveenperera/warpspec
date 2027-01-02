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

use std::hash::{Hash, Hasher};

use warpspec_abi::effect_gate::EffectCount;
use warpspec_sema::hir::OpId;
use warpspec_sema::jvm::EnumerableRandom;
pub use warpspec_sema::startup::{
    CanonStartup, CheckerOptions, CompileRequest, CompileTarget, CompilerInput, EffectGrant,
    ProbePlatform, StartupOutput, StartupRegister,
};
use warpspec_sema::startup::{
    CompilerView, ConstantForm, StartupIdentity, StartupSource, UnderSymmetry,
};
use warpspec_sema::symmetry::SymmetryGroup;
use warpspec_sema::{Atom, Interner};
use warpspec_value::canon::{AdmissionError, CanonValue, Decline, NameTable, Tree};

use crate::capability::CapturedInputs;
use crate::error::{Fault, R};
use crate::eval::{Draws, Fold, Machine, Queue, Register, RootEntry};
use crate::load::FrozenProgram;
use crate::par::{decode_value, encode_value};
use crate::reach::{Reached, searched_exprs};
use crate::startup::{FrozenChecks, Started, program_nodes};
use crate::tlc_eval::{ContextUse, Detached};
use crate::value::{self, Budget, Value, visit_lazy_values};

/// Why startup's state cannot leave the machine that computed it, so nothing but that machine
/// may continue the run
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileDecline {
    /// Startup interned strings in an order the interpreter cannot carry to another machine
    InternOrder,
    /// A reachable startup definition or register holds a lazy function or filter that lives in
    /// one machine's arena
    OpaqueValue,
    /// A register holds an unbuilt union a constant definition shares, whose sharing a copy
    /// would lose
    SharedUnionInRegister,
    /// Startup kept a result record of IOUtils TLC has yet to normalize, whose field names stay
    /// in one array with those of the others
    SharedNames,
    /// Startup kept a value of `TLCExt!TLCCache` or `TLCEval` for the run, whose entries are
    /// keyed by one loaded program's expressions
    CacheFilled,
    /// The check may reach a `TLCEval` that TLC computes once and without a state although its
    /// argument reads one or the run, which a compiled runner computes in each state
    DetachedEval,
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
            Self::SharedNames => {
                "startup kept a result record of IOUtils, which shares its field names with the \
                 others in one machine"
            }
            Self::CacheFilled => {
                "startup kept a value of TLCExt!TLCCache or TLCEval, which lives in one machine"
            }
            Self::DetachedEval => {
                "TLC computes a TLCEval of the check once and without a state, as SANY takes its \
                 argument for a constant although it reads the state or the run"
            }
            Self::QueueStopped => "startup stopped the search queue before the first dequeue",
            Self::RuntimeEffectsDenied => "an effect-free startup cannot grant runtime effects",
            Self::ActionSplit => "startup could not split Next into its actions",
            Self::UnresolvedCheck => {
                "a check, temporal atom or action names an expression the frozen program does not hold"
            }
            Self::Permutation(why) => return write!(f, "cannot project SYMMETRY: {why}"),
        })
    }
}

/// Where a shared unbuilt union sits in the store: a kept value, a root table entry of its own,
/// or one bound of a kept recursive function's domain
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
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
    Withheld,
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
    rereads_written: bool,
    environment_loaded: bool,
    /// Whether TLC sorted the names its IOUtils gives every result record
    exec_names_sorted: bool,
    /// Whether startup built a function TLC still holds unbuilt
    built_early: bool,
    /// Whether startup printed, held a write, left a register set, changed the world, loaded
    /// IOUtils' environment or drew a random value, which a fresh evaluator cannot repeat
    /// silently
    had_effects: bool,
}

impl CupRoot {
    /// The index of the definition whose value holds the union
    fn op(self) -> usize {
        match self {
            Self::Memo(op) | Self::Entry(op) | Self::RecDom { op, .. } => op,
        }
    }
}

/// A root table entry of a [`Redefined`], a value's bytes in its place
pub(crate) enum KeptRoot {
    Definition,
    Declared,
    Value(Vec<u8>),
    Function,
}

/// What a search left of one definition, by its id's index: each value's bytes, encoded against
/// every string interned by then
pub(crate) struct Redefined {
    pub(crate) op: usize,
    pub(crate) memo: Option<Vec<u8>>,
    /// Whether computing the value failed
    pub(crate) unfolded: bool,
    pub(crate) root: KeptRoot,
    pub(crate) rec_dom: Option<Vec<Vec<u8>>>,
    pub(crate) rec_dom_unfolded: bool,
}

/// What a search left of definitions otherwise than startup did: most are constants computed
/// at their first use, which also interned strings and normalized sets
pub(crate) struct Refolded {
    pub(crate) definitions: Vec<Redefined>,
    pub(crate) built_early: bool,
}

impl Refolded {
    /// Gives the definitions to `m`, whose startup left them as the search found them
    pub(crate) fn restore(&self, m: &Machine<'_>, atoms: &[Atom]) -> R<()> {
        fn fold<T>(value: Option<T>, unfolded: bool) -> Fold<T> {
            match value {
                Some(value) => Fold::Folded(value),
                None if unfolded => Fold::Unfolded,
                None => Fold::Pending,
            }
        }
        let missing =
            || Fault::Internal("reading the saved search: a definition is missing".into());
        let decode = |bytes: &Vec<u8>| -> R<Value> {
            let v = decode_value(bytes, atoms, &m.prog.interner, m.budget())?;
            value::clear_inline_sources(&v);
            Ok(v)
        };
        for kept in &self.definitions {
            let op = m.prog.caches.get(kept.op).ok_or_else(missing)?;
            let memo = kept.memo.as_ref().map(decode).transpose()?;
            *op.root.borrow_mut() = match &kept.root {
                KeptRoot::Definition => RootEntry::Definition,
                KeptRoot::Function => RootEntry::Function,
                KeptRoot::Value(bytes) => RootEntry::Value(decode(bytes)?),
                KeptRoot::Declared => RootEntry::Value(memo.clone().ok_or_else(missing)?),
            };
            *op.memo.borrow_mut() = fold(memo, kept.unfolded);
            let sets = (kept.rec_dom.as_ref())
                .map(|sets| sets.iter().map(decode).collect::<R<Vec<_>>>())
                .transpose()?;
            *op.rec_dom.borrow_mut() = fold(sets, kept.rec_dom_unfolded);
        }
        m.lazy.built_early.set(self.built_early);
        Ok(())
    }
}

/// FNV-1a, which hashes the same bytes alike in every process
struct Digest(u64);

impl Default for Digest {
    fn default() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for Digest {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

/// The form of a cfg value, whose repeated entries the loader keeps apart from a listed set
fn constant_form(value: &Value) -> ConstantForm {
    match value {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => ConstantForm::Scalar,
        Value::Set(xs) if xs.iter().all(|x| constant_form(x) == ConstantForm::Scalar) => {
            ConstantForm::ScalarSet
        }
        _ if lists_every_set(value) => ConstantForm::Listed,
        _ => ConstantForm::Unknown,
    }
}

fn lists_every_set(value: &Value) -> bool {
    match value {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(lists_every_set),
        Value::Rec(fs, _) => fs.stored().iter().all(|(_, x)| lists_every_set(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .all(|(k, x)| lists_every_set(k) && lists_every_set(x)),
        Value::Lazy(_) | Value::LazyFun(_) => false,
    }
}

/// Which definitions must have every value kept for them in a store, which cannot be made where
/// one holds a closure of its machine
#[derive(Clone, Copy)]
pub(crate) enum Holding<'a> {
    /// Every one, for a machine that may read any
    All,
    /// Those the search can use, for its workers. The store marks a closure's value kept for
    /// another as withheld, and a use of it is refused
    Reached(&'a Reached),
    /// The definitions reachable from the check and its finalizers.
    Compiled(&'a Reached),
}

/// What a store does with values startup kept
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Custody {
    /// Holds a copy
    Copied,
    /// Marks them absent, as no reader of the store uses their definition
    Withheld,
    /// Cannot be made ([`CompileDecline::OpaqueValue`]): a reader uses the values, and one is a
    /// closure of this machine. Even a converted lambda stays one, as a graph alone loses the
    /// distinction between its stored keys and the domain in the compiler's definition
    Declined,
}

impl Custody {
    /// Values some reader of the store uses
    fn read<'v>(values: impl IntoIterator<Item = &'v Value>) -> Self {
        match values.into_iter().any(Value::has_opaque_lazy) {
            true => Self::Declined,
            false => Self::Copied,
        }
    }
}

impl Holding<'_> {
    /// The custody of `values`, kept for the definition `op`
    fn custody(self, op: usize, values: &[Value]) -> Custody {
        match self {
            Self::Reached(reached) if !reached.holds(op) => match Custody::read(values) {
                Custody::Copied => Custody::Copied,
                Custody::Withheld | Custody::Declined => Custody::Withheld,
            },
            Self::Compiled(reached) if !reached.holds(op) => Custody::Withheld,
            Self::All | Self::Reached(_) | Self::Compiled(_) => Custody::read(values),
        }
    }

    /// What the store holds of what startup kept for the definition `op`, `copy` making the copy
    fn store<T, U>(
        self,
        op: usize,
        kept: &Fold<T>,
        values: impl FnOnce(&T) -> &[Value],
        copy: impl FnOnce(&T) -> U,
    ) -> Result<Fold<U>, CompileDecline> {
        Ok(match kept {
            Fold::Pending => Fold::Pending,
            Fold::Unfolded => Fold::Unfolded,
            Fold::Withheld => Fold::Withheld,
            Fold::Folded(kept) => match self.custody(op, values(kept)) {
                Custody::Copied => Fold::Folded(copy(kept)),
                Custody::Withheld => Fold::Withheld,
                Custody::Declined => return Err(CompileDecline::OpaqueValue),
            },
        })
    }
}

impl FrozenSemanticStore {
    /// Freezes what `m` holds in one pass over its kept values and registers
    pub(crate) fn freeze(m: &Machine<'_>, holding: Holding<'_>) -> Result<Self, CompileDecline> {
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
        let mut encode = |buf: &mut Vec<u8>, v: &Value| -> Range<usize> {
            let s = buf.len();
            encode_value(buf, v, base_ranked, &mut fresh);
            s..buf.len()
        };
        // every reader of the store may read a cfg value or a register
        let transferable = |v: &Value| match Custody::read([v]) {
            Custody::Copied => Ok(()),
            Custody::Withheld | Custody::Declined => Err(CompileDecline::OpaqueValue),
        };
        let cfg = prog
            .consts
            .iter()
            .map(|v| transferable(v).map(|()| encode(&mut buf, v)))
            .collect::<Result<_, _>>()?;
        let mut shared_cups = Vec::new();
        let mut memos = Vec::with_capacity(prog.caches.len());
        let mut roots = Vec::with_capacity(prog.caches.len());
        let mut rec_doms = Vec::with_capacity(prog.caches.len());
        for (idx, op) in prog.caches.iter().enumerate() {
            let memo = op.memo.borrow();
            memos.push(holding.store(idx, &memo, std::slice::from_ref, |v| {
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
                RootEntry::Withheld => FrozenRoot::Withheld,
                RootEntry::Definition => FrozenRoot::Definition,
                RootEntry::Function => FrozenRoot::Function,
                RootEntry::Value(v) => match holding.custody(idx, std::slice::from_ref(v)) {
                    Custody::Withheld => FrozenRoot::Withheld,
                    Custody::Declined => return Err(CompileDecline::OpaqueValue),
                    Custody::Copied => {
                        let range = encode(&mut buf, v);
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
                },
            });
            let rec_dom = op.rec_dom.borrow();
            rec_doms.push(holding.store(idx, &rec_dom, Vec::as_slice, |sets| {
                let mut ranges = Vec::with_capacity(sets.len());
                for (bound, v) in sets.iter().enumerate() {
                    let hits = shared_in(v);
                    if !hits.is_empty() {
                        shared_cups.push(SharedCups {
                            root: CupRoot::RecDom { op: idx, bound },
                            hits,
                        });
                    }
                    ranges.push(encode(&mut buf, v));
                }
                ranges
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
            transferable(v)?;
            registers.push((k, encode(&mut buf, v)));
        }
        match holding {
            // startup interned every string and no value kept here is a closure, so what stays
            // bound to this machine is a record whose names others hold, which a worker would
            // read apart from them
            Holding::All | Holding::Reached(_) if fresh => {
                return Err(CompileDecline::SharedNames);
            }
            // a compiler admits no list TLC has yet to normalize, so only its use declines
            Holding::All | Holding::Reached(_) | Holding::Compiled(_) => {}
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
            rereads_written: m.startup.rereads_written.get(),
            environment_loaded: m.io_utils_initialized(),
            exec_names_sorted: m.prog.exec_names.sorted(),
            built_early: m.lazy.built_early.get(),
            had_effects,
        })
    }

    /// What tells this store from that of a startup that left anything else, its random
    /// generators apart
    pub(crate) fn digest(&self) -> u64 {
        let mut hash = Digest::default();
        self.hash_definitions(&mut hash);
        self.names.hash(&mut hash);
        for (register, range) in &self.registers {
            register.hash(&mut hash);
            self.buf[range.clone()].hash(&mut hash);
        }
        hash.finish()
    }

    /// The definitions this store holds otherwise than `start` did, for a machine whose startup
    /// left `start`. None where the search changed what such a machine cannot be given
    pub(crate) fn since(&self, start: &Self) -> Option<Refolded> {
        fn same(a: (&[u8], &[Range<usize>]), b: (&[u8], &[Range<usize>])) -> bool {
            a.1.len() == b.1.len()
                && a.1
                    .iter()
                    .zip(b.1)
                    .all(|(x, y)| a.0[x.clone()] == b.0[y.clone()])
        }
        let ((buf, was), cups) = ((&self.buf[..], &start.buf[..]), &self.shared_cups);
        let given = same((buf, &self.cfg), (was, &start.cfg))
            && self.declared == start.declared
            && self.made_models == start.made_models
            && self.rereads_written == start.rereads_written
            && self.environment_loaded == start.environment_loaded
            && self.exec_names_sorted == start.exec_names_sorted
            && cups.len() == start.shared_cups.len()
            && (cups.iter().zip(&start.shared_cups))
                .all(|(a, b)| (a.root, &a.hits) == (b.root, &b.hits));
        if !given {
            return None;
        }
        let copy = |range: &Range<usize>| buf[range.clone()].to_vec();
        let one = std::slice::from_ref;
        let mut definitions = Vec::new();
        for op in 0..self.memos.len() {
            let memo = match (&self.memos[op], &start.memos[op]) {
                (Fold::Pending, Fold::Pending)
                | (Fold::Unfolded, Fold::Unfolded)
                | (Fold::Withheld, Fold::Withheld) => true,
                (Fold::Folded(a), Fold::Folded(b)) => same((buf, one(a)), (was, one(b))),
                (Fold::Pending | Fold::Unfolded | Fold::Withheld | Fold::Folded(_), _) => false,
            };
            let root = match (&self.roots[op], &start.roots[op]) {
                (FrozenRoot::Withheld, FrozenRoot::Withheld)
                | (FrozenRoot::Definition, FrozenRoot::Definition)
                | (FrozenRoot::Function, FrozenRoot::Function)
                | (FrozenRoot::Declared, FrozenRoot::Declared) => true,
                (FrozenRoot::Value(a), FrozenRoot::Value(b)) => same((buf, one(a)), (was, one(b))),
                (
                    FrozenRoot::Withheld
                    | FrozenRoot::Definition
                    | FrozenRoot::Function
                    | FrozenRoot::Declared
                    | FrozenRoot::Value(_),
                    _,
                ) => false,
            };
            let rec_dom = match (&self.rec_doms[op], &start.rec_doms[op]) {
                (Fold::Pending, Fold::Pending)
                | (Fold::Unfolded, Fold::Unfolded)
                | (Fold::Withheld, Fold::Withheld) => true,
                (Fold::Folded(a), Fold::Folded(b)) => same((buf, a), (was, b)),
                (Fold::Pending | Fold::Unfolded | Fold::Withheld | Fold::Folded(_), _) => false,
            };
            if memo && root && rec_dom {
                continue;
            }
            let withheld = matches!(self.memos[op], Fold::Withheld)
                || matches!(self.roots[op], FrozenRoot::Withheld)
                || matches!(self.rec_doms[op], Fold::Withheld);
            if withheld || cups.iter().any(|cup| cup.root.op() == op) {
                return None;
            }
            definitions.push(Redefined {
                op,
                memo: self.memos[op].value().map(copy),
                unfolded: matches!(self.memos[op], Fold::Unfolded),
                root: match &self.roots[op] {
                    FrozenRoot::Withheld | FrozenRoot::Definition => KeptRoot::Definition,
                    FrozenRoot::Declared => KeptRoot::Declared,
                    FrozenRoot::Value(range) => KeptRoot::Value(copy(range)),
                    FrozenRoot::Function => KeptRoot::Function,
                },
                rec_dom: (self.rec_doms[op].value()).map(|sets| sets.iter().map(copy).collect()),
                rec_dom_unfolded: matches!(self.rec_doms[op], Fold::Unfolded),
            });
        }
        Some(Refolded {
            definitions,
            built_early: self.built_early,
        })
    }

    fn hash_definitions(&self, hash: &mut Digest) {
        let value = |range: &Range<usize>, hash: &mut Digest| self.buf[range.clone()].hash(hash);
        for range in &self.cfg {
            value(range, hash);
        }
        for memo in &self.memos {
            std::mem::discriminant(memo).hash(hash);
            if let Some(range) = memo.value() {
                value(range, hash);
            }
        }
        for root in &self.roots {
            std::mem::discriminant(root).hash(hash);
            match root {
                FrozenRoot::Value(range) => value(range, hash),
                FrozenRoot::Withheld
                | FrozenRoot::Definition
                | FrozenRoot::Declared
                | FrozenRoot::Function => {}
            }
        }
        for sets in &self.rec_doms {
            std::mem::discriminant(sets).hash(hash);
            for range in sets.value().into_iter().flatten() {
                value(range, hash);
            }
        }
        for SharedCups { root, hits } in &self.shared_cups {
            (root, hits).hash(hash);
        }
        self.declared.hash(hash);
        self.made_models.hash(hash);
        [
            self.rereads_written,
            self.environment_loaded,
            self.exec_names_sorted,
            self.built_early,
        ]
        .hash(hash);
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
        m.startup.rereads_written.set(self.rereads_written);
        for (op, declared) in prog.caches.iter().zip(&self.declared) {
            op.declared.set(*declared);
        }
        for (op, range) in prog.caches.iter().zip(&self.memos) {
            *op.memo.borrow_mut() = range.try_map(decode)?;
        }
        for (op, root) in prog.caches.iter().zip(&self.roots) {
            *op.root.borrow_mut() = match root {
                FrozenRoot::Withheld => RootEntry::Withheld,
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
                    RootEntry::Definition | RootEntry::Function | RootEntry::Withheld => false,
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
        m.prog.exec_names.set_sorted(self.exec_names_sorted);
        m.lazy.built_early.set(self.built_early);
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
        let decode = |bytes: &[u8]| {
            decode_value(bytes, &atoms, &interner, Budget::outside_eval(integers))
                .map_err(|e| AdmissionError::Decline(Decline::Layout(e.to_string())))
        };
        let canon = |v: &Value| v.to_canon(&interner, &tree, Budget::outside_eval(integers));
        let admit_bytes = |bytes: &[u8]| canon(&decode(bytes)?);
        let admit = |range: &Range<usize>| admit_bytes(&self.buf[range.clone()]);
        let cfg = self
            .cfg
            .iter()
            .map(|range| {
                let value = decode(&self.buf[range.clone()])?;
                let form = constant_form(&value);
                Ok((canon(&value)?, form))
            })
            .collect();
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
    symmetry: SymmetryGroup<usize>,
    under_symmetry: Option<UnderSymmetry>,
}

/// Freezes a symmetry group by atom rank in `names`
pub(crate) fn freeze_symmetry(
    group: &SymmetryGroup<Atom>,
    names: &[String],
) -> Result<SymmetryGroup<usize>, CompileDecline> {
    group.try_map_atoms(|a| {
        if names.get(a.rank()).map(String::as_str) != Some(a.as_str()) {
            return Err(CompileDecline::InternOrder);
        }
        Ok(a.rank())
    })
}

/// Thaws a frozen symmetry group against `atoms` indexed by rank
pub(crate) fn thaw_symmetry(
    group: &SymmetryGroup<usize>,
    atoms: &[Atom],
) -> Option<SymmetryGroup<Atom>> {
    group
        .try_map_atoms(|&rank| atoms.get(rank).cloned().ok_or(()))
        .ok()
}

// a snapshot crosses to other threads, so nothing of one machine may enter it
const _: () = {
    const fn shared_across_threads<T: Send + Sync>() {}
    shared_across_threads::<StartupSnapshot>();
};

/// Whether what the check evaluates may reach a `TLCEval` TLC computes apart from the state
/// it is written for ([`crate::tlc_eval`])
fn reaches_detached_eval(m: &Machine<'_>) -> bool {
    let prog = m.prog;
    let roots: Vec<_> = searched_exprs(m).collect();
    let substituted = |id: OpId| prog.cache_plan[id.index()].context == ContextUse::Substituted;
    Detached::new(prog.hir.ops.defs(), &roots, substituted)
        .is_some_and(|detached| roots.iter().any(|e| detached.expr(e)))
}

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
        if reaches_detached_eval(m) {
            return Err(CompileDecline::DetachedEval);
        }
        let reached = Reached::by_check(m);
        let holding = reached.as_ref().map_or(Holding::All, Holding::Compiled);
        let store = FrozenSemanticStore::freeze(m, holding)?;
        let checks = FrozenChecks::freeze(m, started, store.names.len())?;
        let symmetry = freeze_symmetry(started.perms.group(), store.names())?;
        Ok(StartupSnapshot {
            identity: StartupIdentity {
                id: warpspec_abi::wire::claim::StartupId::fresh(),
                name: prog.module_name.clone(),
            },
            program: Arc::clone(prog.frozen()),
            store,
            checks,
            config: CheckerOptions {
                admission: if prog.simulate_mode {
                    warpspec_sema::startup::StateAdmission::RandomWalk
                } else {
                    warpspec_sema::startup::StateAdmission::Fingerprint
                },
                expansion: if prog.continue_search.is_some() {
                    warpspec_sema::startup::ExpansionPolicy::Continue
                } else {
                    warpspec_sema::startup::ExpansionPolicy::StopOnViolation
                },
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
            symmetry,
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
            self.checks.project(&self.program, &exprs, admit)
        });
        let (checks, actions, temporal) = thawed?;
        let symmetry = self.symmetry.try_map_atoms(|&rank| {
            let name = self
                .store
                .names()
                .get(rank)
                .ok_or(CompileDecline::InternOrder)?;
            startup
                .tree
                .model(startup.tree.names().name(name))
                .map_err(CompileDecline::Permutation)
        })?;
        Ok(CompilerView {
            jvm: &self.program.jvm,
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
            symmetry,
            under_symmetry: self.under_symmetry.as_ref(),
            temporal,
            let_groups,
            request,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::{CompileDecline, FrozenSemanticStore, Holding};
    use crate::error::{Fault, R};
    use crate::eval::{Ctx, Machine, RootEntry, St, stack_for};
    use crate::load::{LoadMode, Options, Program, load};
    use crate::reach::Reached;
    use crate::startup::{StartupMode, run_startup};
    use crate::value::{Cutoff, Value};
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
            RootEntry::Withheld => "withheld".into(),
        };
        let memo = cache.memo.borrow().value().map(ToString::to_string);
        (memo, root, cache.declared.get())
    }

    /// The program module `M` and `M.cfg` give among `files`
    fn program(name: &str, files: &[(&str, &str)], opts: &Options) -> Program {
        let dir = std::env::temp_dir().join(format!("warpspec-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        for (file, text) in files {
            std::fs::write(dir.join(file), text).expect("write a file");
        }
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        let prog = load(&spec, &cfg, opts, LoadMode::Finalized).expect("the spec loads");
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
        prog
    }

    fn machine(prog: &Program) -> Machine<'_> {
        Machine::with_limits(
            prog,
            capability::grant(Recorded::default()),
            Cutoff::default(),
            Default::default(),
            stack_for(None),
        )
    }

    /// Definition `name` in the state where the one variable is 3
    fn read_at_3(m: &Machine<'_>, name: &str) -> R<String> {
        let mut ops = m.prog.hir.ops.as_slice().iter();
        let op = ops.find(|op| op.name == name).expect("a definition");
        let state = [Value::Int(3)];
        let v = m.eval(&op.body, &None, &Ctx::succ(None, St::Full(&state)))?;
        Ok(v.to_string())
    }

    /// Under seed 1 TLC draws 731 for `Z`'s place, which the root table keeps, then 411 for
    /// the constant `D` replaces. The others print, so startup computes each in its place
    #[test]
    fn a_thawed_machine_keeps_the_root_table_apart_from_the_declarations() {
        let opts = Options {
            seed: Some(1),
            ..Options::default()
        };
        let z = "---- MODULE Z ----\nEXTENDS TLC, Naturals\nD == RandomElement(1..1000)\n====\n";
        let m = "---- MODULE M ----\nEXTENDS Z\nCONSTANT C\nVARIABLE x\nOnce == CHOOSE s \\in {{3, 5}} : PrintT(s)\n\
             R[n \\in CHOOSE s \\in {{0, 1}} : PrintT(s)] == IF n = 0 THEN 0 ELSE R[n - 1]\n\
             Init == x = 0\nNext == UNCHANGED x\n====\n";
        let cfg = "CONSTANT C <- D\nINIT Init\nNEXT Next\n";
        let prog = program("root", &[("Z.tla", z), ("M.tla", m), ("M.cfg", cfg)], &opts);
        let m = machine(&prog);
        run_startup(&m, StartupMode::Search, &mut Vec::new()).expect("startup");
        let store = FrozenSemanticStore::freeze(&m, Holding::All).expect("a snapshot");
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

    /// Startup prints as it computes `Unused`, a function no store can hold. The search reaches
    /// `Used` through `Step` alone, so its workers run without `Unused` and refuse to read it,
    /// but still see that startup computed it
    #[test]
    fn a_worker_is_given_the_constants_the_search_reaches() {
        let m = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             Used == CHOOSE s \\in {{3, 5}} : PrintT(s)\n\
             Unused == IF PrintT(\"unused\") THEN [n \\in Nat |-> n + 1] ELSE 0\n\
             Step == x' \\in Used\nReads == Unused[x]\nInit == x = 3\nNext == Step\n====\n";
        let opts = Options {
            workers: 2,
            ..Options::default()
        };
        let prog = program(
            "reach",
            &[("M.tla", m), ("M.cfg", "INIT Init\nNEXT Next\n")],
            &opts,
        );
        let m = machine(&prog);
        run_startup(&m, StartupMode::Search, &mut Vec::new()).expect("startup");
        assert!(matches!(
            FrozenSemanticStore::freeze(&m, Holding::All),
            Err(CompileDecline::OpaqueValue)
        ));
        let store = FrozenSemanticStore::freeze(&m, Holding::Reached(&Reached::by_search(&m)))
            .expect("a store");
        let thawed = Program::instance(Arc::clone(prog.frozen()), &store).expect("a program");
        let t = machine(&thawed);
        store.thaw(&t).expect("a thawed machine");
        let used = "{3, 5}".to_string();
        assert_eq!(held(&t, "Used"), (Some(used.clone()), used, true));
        assert_eq!(held(&t, "Unused"), (None, "withheld".into(), true));
        assert_eq!(held(&t, "Reads"), (None, "definition".into(), false));
        assert!(matches!(read_at_3(&t, "Reads"), Err(Fault::Internal(_))));
        assert_eq!(read_at_3(&m, "Reads").expect("the coordinator reads"), "4");
    }
}
