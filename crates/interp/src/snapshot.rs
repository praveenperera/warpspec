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

use std::ops::Range;
use std::sync::Arc;

pub use warpspec_sema::startup::{
    CanonStartup, CheckerOptions, CompileRequest, CompileTarget, CompilerInput, EffectGrant,
    ProbePlatform, StartupOutput, StartupRegister,
};
use warpspec_sema::{Atom, Interner};
use warpspec_value::canon::{AdmissionError, CanonValue, Decline, NameTable, Tree};

use crate::error::{Fault, R};
use crate::eval::{Draws, Machine, Register};
use crate::load::FrozenProgram;
use crate::par::{decode_value, encode_value, value_holds_opaque};
use crate::startup::{FrozenChecks, Started, program_exprs};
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
    /// Startup drew random values, which a fresh evaluator cannot draw again
    StartupDraws,
    /// Startup could not split Next into its actions
    ActionSplit,
    /// An active check or action names an expression the frozen program does not hold
    UnresolvedCheck,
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
            Self::StartupDraws => "startup drew random values a fresh evaluator cannot repeat",
            Self::ActionSplit => "startup could not split Next into its actions",
            Self::UnresolvedCheck => {
                "an active check or action names an expression the frozen program does not hold"
            }
        })
    }
}

/// Where a shared unbuilt union sits in the store: a kept value, or one bound of a kept
/// recursive function's domain
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CupRoot {
    Memo(usize),
    RecDom { op: usize, bound: usize },
}

/// The shared unions under one root, `(lazy index, definition name)` pairs in
/// [`visit_lazy_values`] order, so a machine thawing the root shares the same unions again
struct SharedCups {
    root: CupRoot,
    hits: Vec<(usize, String)>,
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
    memos: Vec<Option<Range<usize>>>,
    /// Each recursive function's kept domain, a set per bound, by its id's index
    rec_doms: Vec<Option<Vec<Range<usize>>>>,
    shared_cups: Vec<SharedCups>,
    /// The registers, in key order so the store does not depend on hashing
    registers: Vec<(StartupRegister, Range<usize>)>,
    made_models: Vec<String>,
    rng: u64,
    environment_loaded: bool,
    draws: Draws,
    had_effects: bool,
}

impl FrozenSemanticStore {
    /// Freezes what `m` holds in one pass over its kept values and registers
    pub(crate) fn freeze(m: &Machine<'_>) -> Result<Self, CompileDecline> {
        let prog = m.prog;
        if !prog.interner.can_snapshot_order() {
            return Err(CompileDecline::InternOrder);
        }
        if !m.cache.borrow().is_empty() {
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
        let mut rec_doms = Vec::with_capacity(prog.caches.len());
        for (idx, op) in prog.caches.iter().enumerate() {
            memos.push(match op.memo.borrow().as_ref() {
                Some(v) => {
                    let hits = shared_in(v);
                    if !hits.is_empty() {
                        shared_cups.push(SharedCups {
                            root: CupRoot::Memo(idx),
                            hits,
                        });
                    }
                    Some(encode(&mut buf, v)?)
                }
                None => None,
            });
            rec_doms.push(match op.rec_dom.borrow().as_ref() {
                Some(sets) => {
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
                    Some(ranges)
                }
                None => None,
            });
        }
        let regs = m.regs.borrow();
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
        let had_effects = !m.prints.borrow().is_empty()
            || !m.pending_writes.borrow().is_empty()
            || !regs.is_empty()
            || !matches!(m.draws.get(), Draws::None);
        Ok(FrozenSemanticStore {
            names,
            buf,
            cfg,
            memos,
            rec_doms,
            shared_cups,
            registers,
            made_models: m.made_models_order.borrow().clone(),
            rng: m.rng_state(),
            environment_loaded: m.io_utils_initialized(),
            draws: m.draws.get(),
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
                    Budget::OUTSIDE_EVAL,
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
        for (op, range) in prog.caches.iter().zip(&self.memos) {
            if let Some(range) = range {
                *op.memo.borrow_mut() = Some(decode(range)?);
            }
        }
        for (op, ranges) in prog.caches.iter().zip(&self.rec_doms) {
            if let Some(ranges) = ranges {
                let sets = ranges.iter().map(decode).collect::<R<Vec<_>>>()?;
                *op.rec_dom.borrow_mut() = Some(sets);
            }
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
                CupRoot::Memo(idx) => prog.caches[idx].memo.borrow().as_ref().is_some_and(share),
                CupRoot::RecDom { op, bound } => prog.caches[op]
                    .rec_dom
                    .borrow()
                    .as_ref()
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
            let mut regs = m.regs.borrow_mut();
            for (k, range) in &self.registers {
                let k = match k {
                    StartupRegister::Index(i) => Register::Index(*i),
                    StartupRegister::Named(n) => Register::Named(prog.interner.atom(n)),
                };
                regs.insert(k, decode(range)?);
            }
        }
        for mv in &self.made_models {
            if m.made_models.borrow_mut().insert(mv.clone()) {
                m.made_models_order.borrow_mut().push(mv.clone());
            }
        }
        m.set_rng_state(self.rng);
        m.thaw_io_utils(self.environment_loaded);
        Ok(())
    }

    /// Projects startup's frozen values across the `Value::to_canon` seam into a single
    /// [`Tree`] ranked in TLC's intern order, keeping per-slot admission results so unused
    /// identity-sensitive values do not decline the whole run, and hands `also` the same
    /// admission for the encoded values it reads
    fn canonicalize<T>(
        &self,
        also: impl FnOnce(&dyn Fn(&[u8]) -> Result<CanonValue, AdmissionError>) -> T,
    ) -> (CanonStartup, T) {
        let interner = Interner::with_order(self.names.iter().cloned());
        let atoms: Vec<Atom> = self.names.iter().map(|n| interner.atom(n)).collect();
        let tree = Tree::new(NameTable::new(self.names.iter().map(String::as_str)));
        let admit_bytes = |bytes: &[u8]| -> Result<CanonValue, AdmissionError> {
            let v = decode_value(bytes, &atoms, &interner, Budget::OUTSIDE_EVAL)
                .map_err(|e| AdmissionError::Decline(Decline::Layout(e.to_string())))?;
            v.to_canon(&interner, &tree, Budget::OUTSIDE_EVAL)
        };
        let admit = |range: &Range<usize>| admit_bytes(&self.buf[range.clone()]);
        let cfg = self.cfg.iter().map(admit).collect();
        let memos = self.memos.iter().map(|r| r.as_ref().map(admit)).collect();
        let rec_doms = self
            .rec_doms
            .iter()
            .map(|rs| rs.as_ref().map(|sets| sets.iter().map(admit).collect()))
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
    program: Arc<FrozenProgram>,
    store: FrozenSemanticStore,
    /// The checks startup made active and Next's actions, as the check resolved them
    checks: FrozenChecks,
    config: CheckerOptions,
    output: StartupOutput,
}

// a snapshot crosses to other threads, so nothing of one machine may enter it
const _: () = {
    const fn shared_across_threads<T: Send + Sync>() {}
    shared_across_threads::<StartupSnapshot>();
};

impl StartupSnapshot {
    /// The snapshot of `m` once its startup ended with `started`, which noted `notes`
    pub(crate) fn freeze(
        m: &Machine<'_>,
        started: &Started<'_>,
        notes: Vec<String>,
    ) -> Result<Self, CompileDecline> {
        let prog = m.prog;
        let store = FrozenSemanticStore::freeze(m)?;
        let checks = FrozenChecks::freeze(m, started, store.names.len())?;
        Ok(StartupSnapshot {
            program: Arc::clone(prog.frozen()),
            store,
            checks,
            config: CheckerOptions {
                workers: prog.workers,
                fp: prog.fp,
                seed: prog.seed,
                check_deadlock: prog.check_deadlock,
                max_set_size: prog.max_set_size,
            },
            output: StartupOutput {
                prints: m.prints.borrow().clone(),
                notes,
            },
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
        match self.store.draws {
            Draws::Startup => return Err(CompileDecline::StartupDraws),
            Draws::None | Draws::Other => {}
        }
        let exprs = program_exprs(&self.program);
        let (startup, thawed) = self
            .store
            .canonicalize(|admit| self.checks.thaw(&exprs, admit));
        let (checks, actions) = thawed?;
        Ok(CompilerInput {
            program: &self.program.hir,
            plan: &self.program.plan,
            names: self.store.names(),
            made_models: &self.store.made_models,
            startup,
            config: &self.config,
            output: &self.output,
            checks,
            actions,
            request,
        })
    }
}
