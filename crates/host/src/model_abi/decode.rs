//! Decodes a library's table, of any version of the ABI this runner reads, into the facts and
//! code of a compiled model

use std::ffi::c_void;
use std::mem::{MaybeUninit, offset_of};
use std::sync::{Arc, OnceLock};
use std::sync::atomic::AtomicBool;

use color_eyre::eyre::{Result, bail, ensure, eyre};

use super::code::{Arena, ArenaAnswers, Faults, Key, LibraryCode, LiveFns, OrderedFn, PrunedFns, bad_state, items};
use super::table::{
    LiveSolutions, LivenessTables, ModelAbiMeta, ModelIntern, ModelPruned, ModelRuntime, ModelVTable, PropertyAtom, StrRef, U32Slice,
};
use crate::HostStop;
use crate::compiled::{
    Fairness, InitOrder, LivenessCheck, LivenessFacts, Model, ModelFacts, PrunedFacts, RecoveryFacts, Solution, TableauNode, intern,
};
use crate::generated::{FAULT_ACTION_CONSTRAINT, FAULT_CONSTRAINT, FAULT_KIND, FAULT_MODULE, FAULT_UNDEFINED, FAULT_UNKNOWN, InitStop, ModelCode};
use warpspec_abi::{ABI_VERSION, ENTRY_SYMBOL, MAX_WORDS, NO_SLOT};

/// A version of the ABI this runner reads: each one from the first to [`Version::LAST_OLD`],
/// the last a release before this layout had, and [`Version::CURRENT`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Version(u32);

/// A table of a version this runner does not read
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct VersionRefusal {
    pub(super) found: u32,
}

impl From<VersionRefusal> for HostStop {
    fn from(why: VersionRefusal) -> Self {
        Self::unsupported(format!(
            "built for model ABI version {}, this runner reads versions 1 to {} and {ABI_VERSION}",
            why.found,
            Version::LAST_OLD
        ))
    }
}

impl Version {
    pub(super) const LAST_OLD: u32 = 17;
    /// The stages a `FAULT_*` code could flag through [`Self::LAST_OLD`]
    const OLD_STAGES: u32 = FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT;
    pub(super) const CURRENT: Self = Self(ABI_VERSION);

    pub(super) fn parse(found: u32) -> std::result::Result<Self, VersionRefusal> {
        match found {
            1..=Self::LAST_OLD | ABI_VERSION => Ok(Self(found)),
            _ => Err(VersionRefusal { found }),
        }
    }

    fn is_current(self) -> bool {
        self == Self::CURRENT
    }

    /// The bytes of this version's table: each version appends its fields to the last one's
    fn table_len(self) -> usize {
        match self.0 {
            1 => offset_of!(ModelVTable, overflow_slot),
            2 | 3 => offset_of!(ModelVTable, runtime),
            4 => offset_of!(ModelVTable, pruned),
            5 => offset_of!(ModelVTable, invariant_failed),
            6 => offset_of!(ModelVTable, intern),
            7 => offset_of!(ModelVTable, overflow_fault),
            8 => offset_of!(ModelVTable, successors_batch),
            9 => offset_of!(ModelVTable, overflow_site),
            10 => offset_of!(ModelVTable, live_tableau),
            11 => offset_of!(ModelVTable, init_at),
            12 => offset_of!(ModelVTable, live_solutions),
            13 => offset_of!(ModelVTable, decode_overflow_var),
            14 => offset_of!(ModelVTable, init_constraint_error),
            15 => offset_of!(ModelVTable, live_safety_sinks),
            16 => offset_of!(ModelVTable, fingerprint_hi),
            17 => offset_of!(ModelVTable, tlc_action_ids),
            _ => size_of::<ModelVTable>(),
        }
    }

    fn liveness_len(self) -> usize {
        if self.lists_tableau() { size_of::<LivenessTables>() } else { offset_of!(LivenessTables, tableau_atoms) }
    }

    fn runtime_len(self) -> usize {
        match self.0 {
            ..12 => offset_of!(ModelRuntime, prints),
            12..=Self::LAST_OLD => offset_of!(ModelRuntime, recovery_known),
            _ => size_of::<ModelRuntime>(),
        }
    }

    fn intern_len(self) -> usize {
        if self.is_current() { size_of::<ModelIntern>() } else { offset_of!(ModelIntern, unanswered) }
    }

    /// The bits this version gives a meaning in a `FAULT_*` code
    fn fault_bits(self) -> u32 {
        match self.0 {
            ..14 => FAULT_KIND,
            14 => FAULT_KIND | Self::OLD_STAGES,
            15 => FAULT_KIND | Self::OLD_STAGES | FAULT_MODULE,
            16..=Self::LAST_OLD => FAULT_KIND | Self::OLD_STAGES | FAULT_MODULE | FAULT_UNDEFINED | FAULT_UNKNOWN,
            _ => u32::MAX,
        }
    }

    /// Whether a failed VIEW has the generated site and no stage. Before version 14 a failed
    /// constraint looks the same
    fn names_view_by_site(self) -> bool {
        matches!(self.0, 14..=Self::LAST_OLD)
    }

    fn traces_copies(self) -> bool {
        self.0 >= 3
    }

    /// Whether `successors` reports a failed build where Next meets it among the successors
    fn places_failures(self) -> bool {
        self.0 >= 3
    }

    fn lists_tableau(self) -> bool {
        self.0 >= 11
    }

    /// Whether the effects of `runtime.start` carry their place in Init's order, and the
    /// runtime table says whether the search prints
    fn places_effects(self) -> bool {
        self.0 >= 12
    }
}

/// The first `len` bytes of a `T` at `table`, the rest zero, which every field reads as absent
///
/// # Safety
/// `table` must point at `len` readable bytes of a `T`, all of whose fields are valid all zero
unsafe fn prefix<T>(table: *const T, len: usize, what: &str) -> Result<T> {
    ensure!(!table.is_null() && table.is_aligned(), "{what} pointer is invalid");
    let mut whole = MaybeUninit::<T>::zeroed();
    // SAFETY: the caller's contract, and `len` is at most `T`'s size
    Ok(unsafe {
        std::ptr::copy_nonoverlapping(table.cast::<u8>(), whole.as_mut_ptr().cast::<u8>(), len);
        whole.assume_init()
    })
}

/// The text at `s`
///
/// # Safety
/// `s` must point at `s.len` readable bytes
pub(super) unsafe fn text(s: StrRef, what: &str) -> Result<String> {
    // SAFETY: the caller's contract
    let bytes = unsafe { items(s.ptr, s.len, what)? };
    Ok(std::str::from_utf8(bytes).map_err(|e| eyre!("{what} is not UTF-8: {e}"))?.to_owned())
}

/// # Safety
/// `ptr` must point at `len` `StrRef`s, each valid for `text`
unsafe fn names(ptr: *const StrRef, len: usize, what: &str) -> Result<Vec<String>> {
    // SAFETY: the caller's contract
    let refs = unsafe { items(ptr, len, what)? };
    // SAFETY: the caller's contract
    refs.iter().enumerate().map(|(i, &s)| unsafe { text(s, &format!("{what}[{i}]")) }).collect()
}

/// # Safety
/// `s` must point at `s.len` readable words
unsafe fn words(s: U32Slice, what: &str) -> Result<Vec<u32>> {
    // SAFETY: the caller's contract
    Ok(unsafe { items(s.ptr, s.len, what)? }.to_vec())
}

fn required(name: &str) -> color_eyre::eyre::Report {
    eyre!("the table has no {name} callback")
}

/// Decodes the table at `table`, whose library `lib` keeps mapped
///
/// # Safety
/// `table` must be null or point at a table whose pointers, and the callbacks' behavior,
/// follow the ABI of the version it names, for as long as `lib` is mapped
pub(super) unsafe fn model(table: *const ModelVTable, lib: Option<libloading::Library>, identity: ModelCode) -> Result<Model> {
    let first = table.cast::<u32>();
    ensure!(!first.is_null() && first.is_aligned(), "{ENTRY_SYMBOL} returned an invalid table pointer");
    // SAFETY: every version's table starts with its version, so these 4 bytes are the table's
    // whatever layout follows them
    let version = Version::parse(unsafe { first.read() }).map_err(HostStop::from)?;
    // SAFETY: the caller's contract, now that the version names the layout and its length
    let vt = unsafe { prefix(table, version.table_len(), "the table's")? };
    // SAFETY: the caller's contract
    let m = unsafe { prefix(vt.meta, size_of::<ModelAbiMeta>(), "the table's metadata")? };
    ensure!((1..=MAX_WORDS).contains(&m.words), "a state of {} words; the runner takes 1 to {MAX_WORDS}", m.words);
    let init_fn = vt.init.ok_or_else(|| required("init"))?;
    let successors = vt.successors.ok_or_else(|| required("successors"))?;
    let traced = vt.traced_successors.ok_or_else(|| required("traced_successors"))?;
    let invariants = vt.invariants_hold.ok_or_else(|| required("invariants_hold"))?;
    let decode = vt.decode_var.ok_or_else(|| required("decode_var"))?;
    // its successors are acted on one at a time, as Next generates them
    ensure!(vt.runtime.is_null() || vt.successors_batch.is_none(), "a model with a runtime table sets successors_batch");

    // SAFETY: the caller's contract covers every pointer the table and its metadata hold
    let (name, var_names, slot_names, invariant_names) = unsafe {
        (
            text(m.name, "name")?,
            names(m.var_names, m.n_vars, "var_names")?,
            names(m.slot_names, m.n_slots, "slot_names")?,
            names(m.invariant_names, m.n_invariants, "invariant_names")?,
        )
    };
    // SAFETY: the caller's contract; a table without these fields reads them as empty
    let (init_error, init_constraint_error) = unsafe { (text(vt.init_error, "init_error")?, text(vt.init_constraint_error, "init_constraint_error")?) };
    // SAFETY: the caller's contract
    let actions = unsafe { words(vt.tlc_action_ids, "tlc_action_ids")? };
    ensure!(actions.is_empty() || actions.len() == m.n_slots, "TLC action count differs from slot count");
    // the walk names slots and the ids their actions, so either alone tells no build's action
    let named = !actions.is_empty() && !actions.contains(&NO_SLOT);
    let ordered: Option<OrderedFn> = vt.traced_ordered.filter(|_| named);

    let (liveness, live) = if m.liveness.is_null() {
        (None, None)
    } else {
        // SAFETY: the caller's contract
        let facts = unsafe {
            let tables = prefix(m.liveness, version.liveness_len(), "the liveness tables'")?;
            liveness(&tables, version, vt.live_solutions, vt.live_safety_sinks)?
        };
        // only a VIEW's graph tests the tableaux's atoms apart from the rest
        let reads_tableau = m.has_view && facts.tableau_atoms.as_ref().is_some_and(|t| !t.is_empty());
        let fns = LiveFns {
            state: vt.live_state.ok_or_else(|| required("live_state"))?,
            step: vt.live_step.ok_or_else(|| required("live_step"))?,
            tableau: if reads_tableau { Some(vt.live_tableau.ok_or_else(|| required("live_tableau"))?) } else { None },
        };
        (Some(facts), Some(fns))
    };
    // SAFETY: the caller's contract
    let (pruned, pruned_fns) = unsafe { pruned(vt.pruned)? };
    // SAFETY: the caller's contract
    let arena = unsafe { arena(vt.intern, version)? };
    // SAFETY: the caller's contract
    let (runtime, start) = unsafe { runtime(&vt, version)? };

    let code = LibraryCode {
        ctx: vt.ctx,
        name: name.clone(),
        words: m.words,
        successors,
        batch: vt.successors_batch,
        reenters: start.is_some(),
        traced,
        ordered,
        invariants,
        invariant_failed: vt.invariant_failed,
        decode,
        key: match (vt.fingerprint, vt.canonicalize) {
            (Some(lo), _) => Key::Model { lo, hi: vt.fingerprint_hi },
            (None, Some(canonicalize)) => Key::Canonical(canonicalize),
            (None, None) => Key::Words,
        },
        live,
        faults: Faults {
            bits: version.fault_bits(),
            names_view_by_site: version.names_view_by_site(),
            slot: vt.overflow_slot,
            code: vt.overflow_fault,
            site: vt.overflow_site,
            next: vt.overflow_next,
            action: vt.action_fault,
            decode: vt.decode_overflow_var,
        },
        start,
        pruned: pruned_fns,
        arena,
        places_failures: version.places_failures(),
        unproven: OnceLock::new(),
        _lib: lib,
    };
    let code = LibraryCode::activate(code);

    let mut sink = InitSink { words: m.words, states: Vec::new(), bad: None };
    // SAFETY: the ABI's init contract; `sink` outlives the call
    let status = unsafe { init_fn(vt.ctx, init_emit, (&raw mut sink).cast()) };
    ensure!(status == 0, "init failed with status {status}");
    if let Some(why) = sink.bad {
        bail!("init emitted {why}");
    }
    let init_order = if version.places_effects() {
        // SAFETY: the caller's contract
        let places = unsafe { init_places(vt.init_at, sink.states.len() / m.words, &pruned)? };
        InitOrder::Placed(places)
    } else {
        InitOrder::EffectsFirst
    };
    if !init_error.is_empty() || !init_constraint_error.is_empty() {
        code.raised();
    }

    let facts = ModelFacts {
        name,
        words: m.words,
        check_deadlock: m.check_deadlock,
        symmetry: m.has_symmetry,
        view: m.has_view,
        init: sink.states,
        init_generated: m.init_generated,
        init_order,
        // the table has no way to say that evaluating the VIEW of an initial state fails
        init_stop: InitStop::of(false, intern(&init_error), intern(&init_constraint_error), None),
        unkeyed_init: Vec::new(),
        var_names,
        slot_names,
        actions: code.ordered.is_some().then_some(actions),
        traces_copies: version.traces_copies(),
        invariant_names,
        inv_one_code: false,
        dense_key_bits: 0,
        pruned,
        runtime,
        liveness,
    };
    Ok(Model { facts: Arc::new(facts), code, identity })
}

/// # Safety
/// `places` must follow the ABI
unsafe fn init_places(places: U32Slice, kept: usize, pruned: &PrunedFacts) -> Result<Vec<u32>> {
    let failures = match pruned {
        PrunedFacts::Checked { init_codes } => init_codes.len(),
        PrunedFacts::NotNeeded | PrunedFacts::Skipped => 0,
    };
    // the length is checked before the slice is borrowed, which a wrong one need not back
    ensure!(places.len == 0 || places.len == kept + failures, "init_at holds {} places for {kept} initial states and {failures} pruned ones", places.len);
    // SAFETY: the caller's contract
    unsafe { words(places, "init_at") }
}

/// A table that gives no `pruned`, whichever its version, does not say whether TLC checks a
/// state its CONSTRAINT prunes
///
/// # Safety
/// `table` must be null or follow the ABI
unsafe fn pruned(table: *const ModelPruned) -> Result<(PrunedFacts, Option<PrunedFns>)> {
    if table.is_null() {
        return Ok((PrunedFacts::Skipped, None));
    }
    // SAFETY: the caller's contract
    let p = unsafe { prefix(table, size_of::<ModelPruned>(), "the pruned table's")? };
    let fns = PrunedFns {
        traced: p.traced.ok_or_else(|| required("pruned.traced"))?,
        decode: p.decode_var.ok_or_else(|| required("pruned.decode_var"))?,
        decode_init: p.decode_init_var.ok_or_else(|| required("pruned.decode_init_var"))?,
    };
    // SAFETY: the caller's contract
    let init_codes = unsafe { words(p.init_codes, "pruned.init_codes")? };
    Ok((PrunedFacts::Checked { init_codes }, Some(fns)))
}

/// # Safety
/// `table` must be null or follow the ABI of `version`
unsafe fn arena(table: *const ModelIntern, version: Version) -> Result<Option<Arena>> {
    if table.is_null() {
        return Ok(None);
    }
    // SAFETY: the caller's contract
    let i = unsafe { prefix(table, version.intern_len(), "the intern table's")? };
    Ok(Some(Arena {
        export: i.export.ok_or_else(|| required("intern.export"))?,
        install: i.install.ok_or_else(|| required("intern.install"))?,
        answers: if version.is_current() {
            ArenaAnswers::Told(i.unanswered.ok_or_else(|| required("intern.unanswered"))?)
        } else {
            ArenaAnswers::Untold { raised: AtomicBool::new(false) }
        },
    }))
}

type StartFn = unsafe extern "C" fn(ctx: *mut c_void);

/// Hands the model the checker's runtime, which it may use from its next callback on
///
/// # Safety
/// `vt` must follow the ABI of `version`
unsafe fn runtime(vt: &ModelVTable, version: Version) -> Result<(Option<crate::compiled::ModelRuntime>, Option<StartFn>)> {
    if vt.runtime.is_null() {
        return Ok((None, None));
    }
    // SAFETY: the caller's contract
    let r = unsafe { prefix(vt.runtime, version.runtime_len(), "the runtime table's")? };
    let install = r.install.ok_or_else(|| required("runtime.install"))?;
    let start = r.start.ok_or_else(|| required("runtime.start"))?;
    let recovery = if r.recovery_known {
        // SAFETY: the caller's contract
        let through = unsafe { words(r.recovery_through, "recovery_through")? };
        Some(RecoveryFacts { seeds: r.seeds, init_reads: r.init_reads, through })
    } else {
        None
    };
    // SAFETY: the ABI's install contract; the hooks are a static
    unsafe { install(vt.ctx, &crate::rt::HOOKS) };
    let facts = crate::compiled::ModelRuntime {
        one_worker: r.one_worker,
        // an older table does not say, so its search may print wherever it writes no register
        prints: if version.places_effects() { r.prints } else { !r.one_worker },
        recovery,
    };
    Ok((Some(facts), Some(start)))
}

/// # Safety
/// Every pointer in `t`, and `solutions` where it is not null, must follow the ABI
unsafe fn liveness(t: &LivenessTables, version: Version, solutions: *const LiveSolutions, sinks: U32Slice) -> Result<LivenessFacts> {
    let (n_state, n_step) = (t.n_state_atoms, t.n_step_atoms);
    ensure!(n_state < 1 << 30 && n_step < 1 << 30, "{n_state} state atoms and {n_step} step atoms are too many");
    // SAFETY: the caller's contract, for every read below
    let atom_names = unsafe { names(t.atom_names, n_state + n_step, "atom_names")? };
    let fairness = unsafe { items(t.fairness, t.n_fairness, "fairness")? }
        .iter()
        .map(|f| Fairness { strong: f.strong, enabled_atom: f.enabled_atom, step_atom: f.step_atom })
        .collect();
    let conjuncts = |ptr: *const PropertyAtom, n, what: &str| -> Result<Vec<crate::compiled::PropertyAtom>> {
        unsafe { items(ptr, n, what)? }
            .iter()
            .map(|p| Ok(crate::compiled::PropertyAtom { property: unsafe { text(p.property, what)? }, atom: p.atom }))
            .collect()
    };
    let init = conjuncts(t.init, t.n_init, "init")?;
    let action = conjuncts(t.action, t.n_action, "action")?;
    let checks = unsafe { items(t.checks, t.n_checks, "checks")? }
        .iter()
        .enumerate()
        .map(|(k, c)| {
            let what = format!("checks[{k}]");
            Ok(LivenessCheck {
                property: unsafe { text(c.property, &what)? },
                nodes: unsafe { items(c.nodes, c.n_nodes, &what)? }
                    .iter()
                    .map(|n| {
                        Ok(TableauNode {
                            initial: n.initial,
                            literals: unsafe { words(n.literals, &what)? },
                            successors: unsafe { words(n.successors, &what)? },
                        })
                    })
                    .collect::<Result<_>>()?,
                accepting: unsafe { items(c.accepting, c.n_accepting, &what)? }
                    .iter()
                    .map(|&a| unsafe { words(a, &what) })
                    .collect::<Result<_>>()?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let tableau_atoms = if version.lists_tableau() {
        Some(unsafe { items(t.tableau_atoms, t.n_tableau_atoms, "tableau_atoms")? }.to_vec())
    } else {
        None
    };
    let solutions = if !solutions.is_null() {
        let listed = unsafe { prefix(solutions, size_of::<LiveSolutions>(), "the liveness solutions'")? };
        unsafe { items(listed.solutions, listed.n_solutions, "live_solutions")? }
            .iter()
            .enumerate()
            .map(|(k, s)| {
                let what = format!("live_solutions[{k}]");
                Ok(Solution {
                    action: unsafe { words(s.action, &what)? },
                    state: unsafe { words(s.state, &what)? },
                    init_nodes: s.init_nodes,
                    nodes: unsafe { items(s.nodes, s.n_nodes, &what)? }
                        .iter()
                        .map(|&n| unsafe { words(n, &what) })
                        .collect::<Result<_>>()?,
                })
            })
            .collect::<Result<_>>()?
    } else if checks.is_empty() {
        Vec::new()
    } else {
        // the table does not list them: every step atom in action order, and every state atom
        // but the initial predicates found as TLC finds a state
        let nodes: Vec<Vec<u32>> = (0..n_state as u32).filter(|&a| !init.iter().any(|p| p.atom == a)).map(|a| vec![a << 1]).collect();
        vec![Solution { action: (0..n_step as u32).map(|a| (a << 1) | 1).collect(), state: Vec::new(), init_nodes: nodes.len(), nodes }]
    };
    Ok(LivenessFacts {
        state_atoms: n_state as u32,
        step_atoms: n_step as u32,
        atom_names,
        fairness,
        init,
        action,
        checks,
        solutions,
        tableau_atoms,
        safety_sinks: unsafe { words(sinks, "live_safety_sinks")? },
    })
}

struct InitSink {
    words: usize,
    states: Vec<u64>,
    /// The first emit that broke the contract
    bad: Option<&'static str>,
}

unsafe extern "C" fn init_emit(user: *mut c_void, state: *const u64) {
    // SAFETY: `user` is the `InitSink` `model` passed
    let sink = unsafe { &mut *user.cast::<InitSink>() };
    match bad_state(state) {
        Some(why) => {
            sink.bad.get_or_insert(why);
        }
        // SAFETY: the ABI's emit contract: `state` holds `words` words
        None => sink.states.extend_from_slice(unsafe { std::slice::from_raw_parts(state, sink.words) }),
    }
}
