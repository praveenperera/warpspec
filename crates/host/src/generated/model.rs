//! What a generated module must provide: the [`Spec`] trait, its [`SpecMeta`], the builds it hands
//! a visitor and the arena behind its interned states

use super::*;

/// Refuses liveness PROPERTIES under both a VIEW and a SYMMETRY. Under a VIEW the graph's
/// nodes are views, each the first state found with it, as TLC's are; under SYMMETRY too the
/// temporal pass walks single states, whose fingerprints are not their views
pub(crate) fn view_liveness_ok<P: Spec>() -> Result<()> {
    if P::meta().view && P::meta().symmetry {
        return Err(Report::new(crate::HostStop::need_skip_liveness(
            "liveness PROPERTIES under both the cfg's VIEW and SYMMETRY are not supported: the liveness pass under SYMMETRY walks single states, which a VIEW would merge (--skip-liveness checks safety only)",
        )));
    }
    if P::meta().view && P::meta().live.tableau.is_none() {
        return Err(Report::new(crate::HostStop::need_skip_liveness(
            "liveness PROPERTIES under the cfg's VIEW need a model library of ABI version 11 or later, which lists the state atoms TLC tests on each successor (rebuild the library, or --skip-liveness checks safety only)",
        )));
    }
    Ok(())
}

/// A generated model's `INIT`: its initial states listed, or, for a model with too many to
/// list, runs `(first, step, n)`, each the `n` states `first + i * step`, word by word with
/// wrapping
pub trait InitTable<const W: usize> {
    /// The states, expanded into `once` the first time where they are runs
    fn states(&'static self, once: &'static std::sync::OnceLock<Vec<[u64; W]>>) -> &'static [[u64; W]];
}

impl<const W: usize, const N: usize> InitTable<W> for [[u64; W]; N] {
    fn states(&'static self, _: &'static std::sync::OnceLock<Vec<[u64; W]>>) -> &'static [[u64; W]] {
        self
    }
}

impl<const W: usize> InitTable<W> for &'static [([u64; W], [u64; W], u64)] {
    fn states(&'static self, once: &'static std::sync::OnceLock<Vec<[u64; W]>>) -> &'static [[u64; W]] {
        once.get_or_init(|| {
            let mut out = Vec::new();
            for (first, step, n) in self.iter() {
                out.extend((0..*n).map(|i| std::array::from_fn(|k| first[k].wrapping_add(step[k].wrapping_mul(i)))));
            }
            out
        })
    }
}

/// The initial states a model keeps ([`Spec::init`]), which stay at one address while this is
/// held: a compiled-in model's own table, or a share in the list an installed model padded
pub struct InitStates<St: 'static>(Held<St>);

enum Held<St: 'static> {
    Static(&'static [St]),
    #[cfg(feature = "dynamic")]
    Shared(std::sync::Arc<[St]>),
}

impl<St: 'static> InitStates<St> {
    #[cfg(feature = "dynamic")]
    pub(crate) fn shared(states: std::sync::Arc<[St]>) -> Self {
        Self(Held::Shared(states))
    }
}

impl<St: 'static> From<&'static [St]> for InitStates<St> {
    fn from(states: &'static [St]) -> Self {
        Self(Held::Static(states))
    }
}

impl<St: 'static, const N: usize> From<&'static [St; N]> for InitStates<St> {
    fn from(states: &'static [St; N]) -> Self {
        Self(Held::Static(states))
    }
}

impl<St: 'static> std::ops::Deref for InitStates<St> {
    type Target = [St];

    #[inline]
    fn deref(&self) -> &[St] {
        match &self.0 {
            Held::Static(states) => states,
            #[cfg(feature = "dynamic")]
            Held::Shared(states) => states,
        }
    }
}

impl<'a, St: 'static> IntoIterator for &'a InitStates<St> {
    type Item = &'a St;
    type IntoIter = std::slice::Iter<'a, St>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub use warpspec_abi::trace_recovery::BuildOutcome;

/// One enabled build the ordered walk reports: the physical slot that made it, the copies
/// TLC counts of it, the slot's cursor before it and the successor it built, partial for a
/// failed build or a fork
#[derive(Clone, Copy, Debug)]
pub struct OrderedBuild<'a, St: ?Sized> {
    pub slot: u32,
    pub copies: u32,
    pub cursor: &'a [u64],
    pub outcome: BuildOutcome,
    pub state: &'a St,
}

/// How a model's ordered walk over one state ended
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedWalk {
    /// The walk ran, returning the copies it counted through the last build it reported,
    /// saturating at `u32::MAX`
    Walked(u32),
    /// The model has no ordered walk
    Missing,
    /// The walk reported an event the ordered walk never writes, or a build whose operands
    /// contradict its outcome
    Malformed,
}

/// The sink of the stand-in walk `models!` compiles for a model written before the ordered
/// walk, which has none of its own
#[doc(hidden)]
pub trait MissingOrderedWalk<St> {
    /// Walks `s` as the model's own walks allow, returning what the ordered walk would
    fn without_walk(&mut self, s: &St) -> u32;
}

/// What the drivers need from one generated model
pub trait Spec: 'static {
    /// Words per state
    const W: usize;
    /// Whether the model may need a liveness pass: false only for a model compiled in whose
    /// cfg has no liveness PROPERTIES. A constant once the model is known, so such a model's
    /// build compiles none of the passes (`cpu_live`), which keeps a batch of large generated
    /// models within its build time
    const LIVE: bool = true;
    /// The model's own words per state, the first of the `W` its states hold; the rest are
    /// zero padding a model the drivers run at a wider width has
    fn words() -> usize {
        Self::W
    }
    type St: Copy + Send + Sync + AsRef<[u64]> + 'static;
    /// The model's names, counts and liveness tables
    fn meta() -> &'static SpecMeta;
    fn init() -> InitStates<Self::St>;
    /// Initial occurrences with a concrete row but no visited key
    fn unkeyed_init() -> Vec<warpspec_abi::wire::claim::UnkeyedInit> {
        Vec::new()
    }
    /// The state packed in the first `W` words of `w`
    fn load(w: &[u64]) -> Self::St;
    /// Expands `s` into `sink`; returns the successors Next generated (0 is a deadlock)
    fn successors<K: GenSink<Self::St>>(s: &Self::St, inline: bool, sink: &mut K) -> u32;
    /// 0 when every invariant holds, else the code of the first that fails (`InvFailure`)
    fn invariants_hold(s: &Self::St) -> u32;
    /// Calls `f` with the code of each invariant that fails in `s`, in the cfg's order, as TLC's
    /// `-continue` checks every one on an initial state. A model that cannot check them one by
    /// one, such as a model library without the ABI's `invariant_failed`, reports the first alone
    fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
        let code = Self::invariants_hold(s);
        if code != 0 {
            f(code);
        }
    }
    /// The 64-bit fingerprint, never 0: the key of a 64-bit run, and the low word of a 128-bit
    /// run's. Every set that tells states apart keys on [`Spec::fp`] instead
    fn fingerprint(s: &Self::St) -> u64;
    /// Refuse a wide search before it calls a missing second hash
    fn fp128_support() -> Result<()> { Ok(()) }
    /// A second 64-bit hash of what `fingerprint` hashes, independent of it and never 0, which
    /// a `--fp128` run pairs with it
    fn fingerprint_hi(s: &Self::St) -> u64;
    /// The key every set that tells this model's states apart holds: the 64-bit fingerprint,
    /// or under `--fp128` ([`Wide`]) the 128-bit one
    type Fp: FpKey;
    /// The key of `s`
    fn fp(s: &Self::St) -> Self::Fp;
    /// Runs `v`, which only a 64-bit key can run, when this model's key is the 64-bit
    /// fingerprint; None for a model keyed on 128 bits ([`Wide`]), which such a mode refuses
    fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out>
    where
        Self: Sized;
    /// Whether [`Self::slot_of`] is the standard `((fp >> 32) * cap) >> 32` shift-multiply hash
    const STANDARD_SLOT_HASH: bool = false;
    fn slot_of(fp: u64, cap: u64) -> u64;
    /// Sets the bits of the state atoms that hold in `s`, an initial state when `init` is set;
    /// nonzero names an atom that failed
    fn live_state(s: &Self::St, init: bool, out: &mut [u64]) -> u32;
    /// Sets the bits of the step atoms that hold on `s -> t`, a transition Next generated when
    /// `real` is set; nonzero names an atom that failed
    fn live_step(s: &Self::St, t: &Self::St, real: bool, out: &mut [u64]) -> u32;
    /// Sets the bits of the state atoms [`LiveMeta::tableau`] lists that hold in `s`, evaluating
    /// no other atom; nonzero names an atom that failed
    fn live_tableau(s: &Self::St, out: &mut [u64]) -> u32;
    /// Sets the bits of the state atoms of the PROPERTIES' initial predicates that hold in
    /// `s`, evaluating no other atom, in [`LiveMeta::init`]'s order; nonzero names one that
    /// failed, past which none is evaluated. None for a model that cannot evaluate them alone
    fn live_init(s: &Self::St, out: &mut [u64]) -> Option<u32>;
    /// The `FAULT_*` code of the first check that fails among the PROPERTY's `[][A]_v`
    /// conjuncts on the transition `s -> t`, which `live_step` reports only as an error; 0
    /// when none does or the model cannot tell
    fn step_fault(s: &Self::St, t: &Self::St) -> u32;
    /// The `FAULT_*` code of the first check that fails in liveness atom `k`, counting the
    /// state atoms and then the step atoms as `LiveMeta::atom_names` does: a state atom on
    /// `s`, a step atom on `s -> t`. `live_state` and `live_step` report only that an atom
    /// raised; 0 when none of its checks fails or the model cannot tell
    fn atom_fault(s: &Self::St, t: &Self::St, k: u32) -> u32;
    /// Variable `i` of `s` as a TLA+ value
    fn decode_var(s: &Self::St, i: usize) -> Result<trace::Val>;
    /// Variable `i` of `s` as TLA+ text
    fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> Result<()>;
    /// Calls `f` with each successor of `s` and the slot that built it
    fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St));
    /// Runs the model's ordered walk (`traced_ordered`) over `s`, calling `visit` with every
    /// enabled build in `successors`' order until it returns true. A model without the walk
    /// answers [`OrderedWalk::Missing`], and one that cannot tell its actions apart names
    /// [`NO_SLOT`](warpspec_abi::NO_SLOT) for each build's slot ([`SpecMeta::build_action`])
    fn ordered_builds(_: &Self::St, _: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
        OrderedWalk::Missing
    }
    /// Faster non-panicking ordered walk that omits build cursors for callers that only need
    /// slot, copy count, outcome, and state
    fn lean_builds<F: FnMut(u32, u32, BuildOutcome, &Self::St) -> bool>(s: &Self::St, visit: &mut F) -> OrderedWalk {
        Self::ordered_builds(s, &mut |b| visit(b.slot, b.copies, b.outcome, b.state))
    }
    /// Calls `f` with the slot, failure code and starting cursor of each successor of `s` that
    /// CONSTRAINT or ACTION_CONSTRAINT prunes and that fails a check TLC still makes on it
    fn traced_pruned(s: &Self::St, f: &mut dyn FnMut(u32, u32, &[u64]));
    /// Variable `i` of the pruned successor slot `k` builds from `s` with its cursor at `it`
    fn decode_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize) -> Result<trace::Val>;
    /// Variable `i` of the initial state at index `j` of `SpecMeta::init_pruned`
    fn decode_init_pruned_var(j: usize, i: usize) -> Result<trace::Val>;
    /// `decode_pruned_var` as TLA+ text
    fn fmt_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize, out: &mut String) -> Result<()>;
    /// `decode_init_pruned_var` as TLA+ text
    fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> Result<()>;
    /// The action that, from `s`, overflows the state encoding or raises an evaluation error,
    /// or `None` when none does. A run that `checks` pruned states also stops on a pruned
    /// successor whose sequence its slot cut short, so the first such slot in Next's order
    /// counts too
    fn overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> Option<OverflowAction>;
    /// The first action from `s` that fails in Next itself ([`Stage::Next`]), skipping any
    /// build whose check failed only in CONSTRAINT or ACTION_CONSTRAINT, which TLC does not
    /// evaluate when rebuilding a trace's last step
    fn next_overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> NextOverflow {
        match Self::overflow_action(s, checks) {
            None => NextOverflow::None,
            Some(OverflowAction::Slot { stage, .. }) if stage.is_pruning() => NextOverflow::Unknown,
            Some(a) => NextOverflow::Action(a),
        }
    }
    /// Variable `i` of the successor whose CONSTRAINT or ACTION_CONSTRAINT check stopped the
    /// build `overflow_action` names from `s`, which Next had built
    /// ([`Stage::Constraint`] or [`Stage::ActionConstraint`]); an error for a build stopped in
    /// Next, or a model that cannot decode it
    fn decode_overflow_var(s: &Self::St, checks: crate::trace::PrunedChecks, i: usize) -> Result<trace::Val>;
}

/// A model's names and counts. A model compiled into the runner holds it in a static, and one
/// installed for one run (`compiled`) builds it once when it is installed
pub struct SpecMeta {
    pub name: &'static str,
    /// The model's code, which identifies the model a checkpoint belongs to
    pub code: ModelCode,
    /// The cfg's CHECK_DEADLOCK
    pub check_deadlock: bool,
    /// Whether `fingerprint` reduces by the cfg's SYMMETRY, so that one fingerprint stands
    /// for a whole orbit. False for a model from a generator older than `SYMMETRY`
    /// ([`symmetry_of`](crate::symmetry_of)), which refused temporal PROPERTIES under
    /// SYMMETRY. Read for those and by the spill tier, which stops checking a level's new
    /// states once it dropped one whose orbit a later state may share
    pub symmetry: bool,
    /// Init's states as TLC counts them generated, before the CONSTRAINT
    pub init_generated: u64,
    /// Where TLC stops computing the initial states after the last of `init()`, once those are
    /// checked (`init_error`)
    pub init_error: Option<InitStop>,
    /// Whether the cfg's VIEW fingerprints the states, so one fingerprint can stand for several
    pub view: bool,
    /// The cfg's invariants, in the order `invariants_hold` checks them
    pub invariant_names: &'static [&'static str],
    /// Whether `invariants_hold` fails with one code only: one invariant, whose evaluation
    /// raises no error and gives no value outside the encoding. The lowest code a level
    /// reports is then the first failure TLC meets, wherever no pruned state is checked too
    pub inv_one_code: bool,
    /// Used bits of the one packed word that is each state's own key (the generated model's
    /// `DENSE_KEY_BITS`): `fingerprint` mixes the word as it is, so the plain search may keep a
    /// dense bitmap over the word ([`warpspec_store::dense`]) in place of its fingerprint
    /// table. 0 for every other model, and for one from a generator that predates it
    pub dense_key_bits: u32,
    /// The state variables, as `decode_var` numbers them
    pub var_names: &'static [&'static str],
    /// The TLC action of each slot
    pub slot_names: &'static [&'static str],
    /// Ordered TLC action index per slot, empty when the model cannot tell its actions apart
    pub tlc_action_ids: &'static [u32],
    /// Init's states the CONSTRAINT prunes that fail a check TLC still makes on them, one
    /// failure code each
    pub init_pruned: &'static [u32],
    /// How Init's states are ordered and when the model's start effects run among their
    /// checks ([`crate::init_order`])
    pub init_replay: InitReplay,
    /// Whether CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks
    pub pruned_checks: bool,
    pub live: LiveMeta,
    /// The model's interned-value arena when its states hold handles into it, which a
    /// checkpoint saves and `--recover` restores ([`intern_of`](crate::intern_of))
    pub intern: Option<InternHooks>,
    /// For a model that runs TLC's `TLCGet`, `TLCSet`, `Print` or `PrintT` as it explores
    pub runtime: Option<crate::rt::RuntimeMeta>,
    /// Whether `successors` reports its first overflow where Next meets it among the kept
    /// successors and `traced_successors` reports each copy, which the labeled search behind
    /// `--dump-dot` and `--coverage` reads
    pub labels_each_copy: bool,
}
/// A slot group used for trace reconstruction. A model that cannot tell its actions apart only
/// names them
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ActionKey {
    Index(u32),
    Legacy(&'static str),
}

impl SpecMeta {
    /// Whether the ordered walk names the slot of each build it reports
    pub(crate) fn names_builds(&self) -> bool {
        !self.tlc_action_ids.is_empty()
    }

    /// The TLC action of an ordered build's `slot`, [`NO_SLOT`](warpspec_abi::NO_SLOT) for each
    /// build of a walk that names none ([`SpecMeta::names_builds`]); None for a slot the model
    /// does not have
    pub(crate) fn build_action(&self, slot: u32) -> Option<u32> {
        use warpspec_abi::NO_SLOT;
        if slot == NO_SLOT && !self.names_builds() {
            return Some(NO_SLOT);
        }
        self.tlc_action_ids.get(slot as usize).copied().filter(|&action| action != NO_SLOT)
    }

    pub(crate) fn action_key(&self, slot: u32) -> ActionKey {
        let i = slot as usize;
        match self.tlc_action_ids.get(i) {
            Some(id) => ActionKey::Index(*id),
            None => ActionKey::Legacy(self.slot_names[i]),
        }
    }

    pub(crate) fn single_action(&self) -> bool {
        if self.tlc_action_ids.is_empty() {
            self.slot_names.len() <= 1
        } else {
            self.tlc_action_ids.first() == self.tlc_action_ids.last()
        }
    }
}

/// How a model places Init's states in Init's order and numbers the effects its start does
/// (`RuntimeMeta::start`), which decides when a search does each among Init's checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitReplay {
    /// Each effect is numbered by the place in Init's order of the state Init generated after
    /// it, so the search does it once the states before that place are checked. Holds the place
    /// of each of `init()`'s states, then of each `init_pruned` entry: how many initial states
    /// Init generated before it; empty when the places are the states' own indices, kept states
    /// first
    Indexed(&'static [u32]),
    /// The effects' numbers say nothing of Init's order, as an early model library's: its kept
    /// states come first, and every effect of its start is done before the first state is
    /// checked
    AllBeforeFirstCheck,
}

impl InitReplay {
    /// The place in Init's order of item `k`: `init()[k]`, or `init_pruned[k - init().len()]`
    pub fn place(self, k: usize) -> u32 {
        match self {
            Self::Indexed(at) => at.get(k).copied().unwrap_or(k as u32),
            Self::AllBeforeFirstCheck => k as u32,
        }
    }

    /// The highest effect number a search does before it checks the state at place `at`
    pub fn effects_through(self, at: u32) -> crate::rt::EffectCut {
        match self {
            Self::Indexed(_) => crate::rt::EffectCut::through(u64::from(at)),
            Self::AllBeforeFirstCheck => crate::rt::EffectCut::ALL,
        }
    }
}

/// Why an operation a model asked of its interned-value arena left no proven answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArenaUnanswered {
    /// The value core declined an operation or hit an arena resource stop; no verdict is
    /// proven, and automatic runs may fall back to the interpreter
    Unsettled(String),
    /// A state or compiled operation named an invalid arena handle; this is an internal
    /// compiler or runtime fault and must never fall back silently
    Internal(String),
}

impl ArenaUnanswered {
    /// Classifies an arena failure into an unsettled stop or an internal fault
    pub fn from_intern(why: &warpspec_intern::Unanswered) -> Self {
        match why {
            warpspec_intern::Unanswered::Declined(_)
            | warpspec_intern::Unanswered::Stopped(_) => Self::Unsettled(why.to_string()),
            warpspec_intern::Unanswered::InvalidHandle(_) => Self::Internal(why.to_string()),
        }
    }

    /// Classifies why an arena could not be checkpointed. A seed fails as an operation does, and
    /// an arena that does not extend its own image is a fault
    pub fn from_checkpoint(why: &warpspec_intern::CheckpointError) -> Self {
        match why {
            warpspec_intern::CheckpointError::Unanswered(why) => Self::from_intern(why),
            warpspec_intern::CheckpointError::Seed(seed) => match seed.unanswered() {
                Some(why) => Self::from_intern(&why),
                None => Self::Unsettled(why.to_string()),
            },
            warpspec_intern::CheckpointError::Mismatch(_) => Self::Internal(why.to_string()),
        }
    }

    /// Converts this arena failure into the matching claim stop
    pub(crate) fn into_stop(
        self,
        progress: warpspec_abi::wire::claim::Progress,
    ) -> warpspec_abi::wire::claim::SearchExit {
        match self {
            Self::Unsettled(why) => claim_unsettled(why, progress),
            Self::Internal(why) => claim_internal(why, progress),
        }
    }
}

/// The arena of a generated model whose states hold handles into it, as the generator's
/// `INTERN_HOOKS` names it. A handle means a value only in the arena that issued it, so a
/// checkpoint saves the arena with the states and restores it before the model first runs
#[derive(Clone, Copy)]
pub struct InternHooks {
    /// The arena's bytes, which preserve every handle, or why they cannot stand for the run.
    /// Only [`InternHooks::checkpoint`] reads them, as an operation can fail while they are
    /// copied
    pub export: fn() -> Result<Vec<u8>, ArenaUnanswered>,
    /// Restores a snapshot, which fails once the model has used its arena
    pub install: fn(&[u8]) -> Result<(), String>,
    /// Why an operation the model asked of its arena got neither a value nor TLC's error.
    /// The compiled code sees only that the operation failed and raises it as an error, so
    /// a run that met one has no verdict of its own
    pub unanswered: fn() -> Option<ArenaUnanswered>,
}

impl InternHooks {
    /// The arena's snapshot, refused where the arena left an operation unanswered by the time
    /// it was copied, as a value may then be missing from it
    pub(crate) fn checkpoint(&self) -> Result<Vec<u8>, ArenaUnanswered> {
        let bytes = (self.export)()?;
        match (self.unanswered)() {
            Some(why) => Err(why),
            None => Ok(bytes),
        }
    }
}

/// The code a model runs, as a checkpoint identifies it
#[derive(Clone, Copy)]
pub enum ModelCode {
    /// A generated module compiled into the runner, by its source
    Generated(&'static [u8]),
    /// A model compiled in this process (`compiled`), whose claim request names its artifact
    Installed,
    /// A model library (`model_abi`), by the FNV-1a hash of the file loaded
    #[cfg_attr(not(feature = "dynamic"), allow(dead_code, reason = "only the dynamic feature loads model libraries"))]
    Library(u64),
}

impl ModelCode {
    /// Why the run so far has no verdict, for a model that may not make each of TLC's checks
    pub(crate) fn withheld(self) -> Option<crate::HostStop> {
        match self {
            Self::Generated(_) => None,
            #[cfg(feature = "dynamic")]
            Self::Installed | Self::Library(_) => crate::compiled::withheld(),
            #[cfg(not(feature = "dynamic"))]
            Self::Installed | Self::Library(_) => None,
        }
    }
}

/// What the liveness pass (`liveness.rs`) reads about a model
pub struct LiveMeta {
    /// Whether the cfg's PROPERTIES need the liveness pass
    pub on: bool,
    pub state_atoms: usize,
    pub step_atoms: usize,
    /// Labels of the state atoms, then the step atoms
    pub atom_names: &'static [&'static str],
    /// (strong, ENABLED <<A>>_v state atom, <<A>>_v step atom) per fairness constraint
    pub fair: &'static [(bool, u32, u32)],
    /// (property, state atom) checked on the initial states
    pub init: &'static [(&'static str, u32)],
    /// (property, step atom) checked on every step
    pub action: &'static [(&'static str, u32)],
    /// One tableau per liveness check
    pub checks: &'static [LiveCheck],
    /// The state atoms the tableaux read, which TLC tests on each successor as Next generates
    /// it: under VIEW, a state other than the one its view stands for, whose atoms the graph's
    /// node holds. `None` for a model library older than ABI version 11, which does not list
    /// them
    pub tableau: Option<&'static [u32]>,
    /// TLC's liveness solutions, in evaluation order, giving each solution's `checkAction`,
    /// `checkState`, and ordered particle-tableau predicates
    pub solutions: &'static [LiveSolution],
    /// Per-check safety-temporal accepting sink node index (`u32::MAX` for none), parallel to
    /// [`Self::checks`]; empty when no check has a safety sink or on older generated models
    pub safety_sinks: &'static [u32],
}

/// One TLC liveness solution as a generated model lists it: `(check_action, check_state,
/// init_nodes, tableau_nodes)`. Each `check_action` entry is `atom << 1 | step`, each
/// `check_state` entry is a state atom, and the first `init_nodes` of `tableau_nodes` are
/// initial, each node an ordered slice of state literals `atom << 1 | positive`
pub type LiveSolution = (&'static [u32], &'static [u32], usize, &'static [&'static [u32]]);

/// When TLC first evaluates a state atom on a state, which places an error evaluating it among
/// the search's other failures
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomAt {
    /// As TLC finds the state, the atom a tableau's (LiveCheck.addInitState and the tableau
    /// nodes' consistency in addNextState): on an initial state before its invariants, and on
    /// a successor once its source state's successors and their checks are done
    Found,
    /// On an initial state, as a PROPERTY's initial predicate, after its invariants
    Initial,
    /// As TLC expands the state, once its successors and their checks are done
    /// (OrderOfSolution.checkState and checkAction in LiveCheck.addNextState)
    Expanded,
}

/// Whether walking `node`'s ordered state literals `atom << 1 | positive` reaches `atom`
/// before any earlier literal evaluates false according to `bit` (`TBGraphNode.isConsistent`)
pub fn node_reaches(node: &[u32], atom: u32, bit: &impl Fn(u32) -> bool) -> bool {
    for &lit in node {
        let a = lit >> 1;
        if a == atom {
            return true;
        }
        if bit(a) != (lit & 1 != 0) {
            return false;
        }
    }
    false
}

impl LiveMeta {
    /// Whether the PROPERTIES need TLC's liveness checker, not only checks on the initial
    /// states and on each step. A request's `liveness` states the same of its model
    pub fn checks_temporal(&self) -> bool {
        self.on && (!self.checks.is_empty() || !self.solutions.is_empty() || !self.fair.is_empty())
    }

    /// Whether this model has any safety-temporal check (`fair` empty and at least one check
    /// has an accepting sink node) that TLC checks mid-BFS in `LiveCheck.addNextState`
    pub fn has_safety_temporal(&self) -> bool {
        self.fair.is_empty() && self.safety_sinks.iter().any(|&s| s != u32::MAX)
    }

    /// Whether a fairness constraint, a tableau or a solution reads step atom `k`, beside any
    /// `[][A]_v` conjunct it is
    pub fn temporal_reads_step(&self, k: u32) -> bool {
        self.fair.iter().any(|&(_, _, step)| step == k)
            || self.checks.iter().any(|(_, nodes, _)| nodes.iter().any(|(_, literals, _)| literals.iter().any(|&l| l & 2 != 0 && l >> 2 == k)))
            || self.solutions.iter().any(|(action, ..)| action.contains(&(k << 1 | 1)))
    }

    /// When TLC first evaluates the state atom of `code`, a live function's 1-based error
    /// code, on an initial state (`initial`) or another, given `bit` reading the atoms
    /// evaluated before it; `None` for no error
    pub fn atom_at(&self, code: u32, initial: bool, bit: impl Fn(u32) -> bool) -> Option<AtomAt> {
        let a = code.checked_sub(1)?;
        let in_tableau = self.solutions.iter().any(|&(_, _, init_nodes, nodes)| {
            let slice = if initial { &nodes[..init_nodes.min(nodes.len())] } else { nodes };
            slice.iter().any(|node| node_reaches(node, a, &bit))
        });
        Some(if in_tableau {
            AtomAt::Found
        } else if initial && self.init.iter().any(|&(_, k)| k == a) {
            AtomAt::Initial
        } else {
            AtomAt::Expanded
        })
    }
}

/// A liveness check as a generated model lists it: the property, the tableau's nodes as
/// (initial, literals, successors) and its acceptance sets
pub type LiveCheck = (&'static str, &'static [(bool, &'static [u32], &'static [u32])], &'static [&'static [u32]]);

/// The driver side of a generated module's `Sink`
pub trait GenSink<St> {
    fn generated(&mut self);
    fn emit(&mut self, s: &St);
    fn overflow(&mut self);
    /// A pruned successor failed a check TLC still makes on it, with this failure code, once
    /// for each time it is generated
    fn pruned(&mut self, code: u32);
    /// The place, among the expanded state's successors kept and pruned in Next's order, of
    /// the state the next `emit` takes; only a sink that orders failures by it records it
    fn ordinal(&mut self, _seq: u64) {}
}
