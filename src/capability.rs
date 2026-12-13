//! What each engine admits, as one table over engine × check mode × storage × spec feature
//!
//! The check routes a spec by asking this table, not by a list of flags each caller denies on
//! its own: tier 0 in each of its roles ([`Tier0Role`]), the compiled CPU runners and the GPU
//! searches. Every match is exhaustive, so a new engine, mode, storage or feature has an
//! answer in each cell before it builds. A cell says what the routing admits; an engine still
//! refuses at run time what only the spec shows, such as an expression the generator cannot
//! compile, and tier 0 declines what its search meets
//!
//! A refusal names the flag or the reason, as the check reports it

use warpspec_abi::check_order::CheckMode;
use warpspec_lir::meta::ViewMode;

/// Who runs a check
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Engine {
    /// The tier-0 interpreter, in the role the check gives it
    Tier0(Tier0Role),
    /// The compiled model on the Cranelift JIT
    Jit,
    /// The compiled model built with rustc
    Rustc,
    /// Apple's GPU
    Metal,
    /// NVIDIA's GPU, through direct PTX or NVRTC
    Cuda,
}

impl Engine {
    /// Every engine, tier 0 in each role
    pub const ALL: [Self; 8] = [
        Self::Tier0(Tier0Role::SpeculativeCold),
        Self::Tier0(Tier0Role::SpeculativeRace),
        Self::Tier0(Tier0Role::Only),
        Self::Tier0(Tier0Role::Fallback),
        Self::Jit,
        Self::Rustc,
        Self::Metal,
        Self::Cuda,
    ];

    /// Whether it is a GPU search
    pub const fn gpu(self) -> bool {
        match self {
            Self::Metal | Self::Cuda => true,
            Self::Tier0(_) | Self::Jit | Self::Rustc => false,
        }
    }

    /// Whether it runs the compiled model on the CPU
    pub const fn compiled_cpu(self) -> bool {
        match self {
            Self::Jit | Self::Rustc => true,
            Self::Tier0(_) | Self::Metal | Self::Cuda => false,
        }
    }
}

/// How a check uses tier 0
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Tier0Role {
    /// A cold check before the compiled pipeline, up to its limits: its run may be dropped,
    /// so it performs no side effect
    SpeculativeCold,
    /// A cold check past its limits, beside the compiled pipeline's generation, which wins
    /// the race or is dropped: it performs no side effect either
    SpeculativeRace,
    /// `--cpu-backend interp`: tier 0 alone
    Only,
    /// After the compiled pipeline handed its verdict on ([`FallbackTrigger`])
    Fallback,
}

impl Tier0Role {
    /// Whether its run may be dropped, so that it must perform no side effect and take no
    /// mode whose output only a finished run gives
    pub const fn speculative(self) -> bool {
        match self {
            Self::SpeculativeCold | Self::SpeculativeRace => true,
            Self::Only | Self::Fallback => false,
        }
    }
}

/// How a search keeps the states it has seen
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StorageMode {
    /// Whole states, or the plain fingerprint table
    Exact,
    /// `--compact`: the compact set of fingerprints, a probabilistic store
    Compact,
    /// `--spill`: the compact set's spill tier on disk
    Spill,
    /// A bitmap of one bit per possible state, for a model whose state packs into one small
    /// word
    DenseBitmap,
    /// `--fp128`: the plain table keyed on 128-bit fingerprints
    Fp128,
}

/// What a spec or its command line asks of a check beyond its mode and storage
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpecFeature {
    /// None: the spec's invariants alone
    Plain,
    /// The cfg's VIEW
    View,
    /// The cfg's SYMMETRY
    Symmetry,
    /// SYMMETRY with an invariant the permutations do not preserve
    AsymmetricInvariant,
    /// Temporal PROPERTIES the liveness pass checks
    Liveness,
    /// A PROPERTY's `[][A]_v` conjuncts, checked on each step
    ActionProperty,
    /// A CONSTRAINT or ACTION_CONSTRAINT
    Constraint,
    /// The `_POSSIBLE` predicates' log, which the compiled search writes
    Possible,
    /// `-postCondition`, whose module TLC adds to the spec's EXTENDS
    PostConditionFlag,
    /// `--checkpoint` or `--recover`
    Checkpoint,
    /// `--coverage`, `--dump-dot` or `--dump-states`
    Diagnostics,
    /// `--build-only`
    BuildOnly,
    /// `--auto-ram`, the compiled CPU search's memory budget
    AutoRam,
    /// `--emitted-init`: every state Init emits, not one per view
    EmittedInit,
    /// `--all-init`
    AllInit,
    /// `WARPSPEC_LIVE_SPILL_RAM`, the compiled liveness pass's budget
    LiveSpillRam,
}

/// Why the compiled pipeline hands its verdict to tier 0 after the search
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FallbackTrigger {
    /// The generator refused the spec
    GeneratorRefused,
    /// A value left the compiled model's state encoding, which it reports as TLC's error as
    /// it cannot tell the two apart
    EncodingOverflow,
    /// An error computing a successor, which the compiled model does not tell from a
    /// standard module's (TLC's 255 for 75)
    NextErrorClass,
    /// An invariant failed to evaluate on a successor, and the run cannot tell what TLC's
    /// replay of the step raises first, which gives TLC's exit
    InvariantReplay,
    /// The compiled pipeline stopped where TLC's answer hangs on how TLC splits `Next` into
    /// actions or which traces its `-continue` prints, which only the interpreter models
    Unsettled,
}

impl FallbackTrigger {
    /// Whether tier 0 only settles the compiled error, within a fixed state limit, rather
    /// than answer the check with no limit, as the compiled pipeline reached no verdict
    pub const fn bounded(self) -> bool {
        match self {
            Self::GeneratorRefused | Self::EncodingOverflow | Self::Unsettled => false,
            Self::NextErrorClass | Self::InvariantReplay => true,
        }
    }
}

/// What the routing does with one combination
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cell {
    /// The engine is given it
    Admitted,
    /// It is refused, for this reason or under this flag
    Refused(&'static str),
}

impl Cell {
    /// This cell, or `other` where this one admits
    fn or(self, other: Cell) -> Cell {
        match self {
            Cell::Admitted => other,
            Cell::Refused(_) => self,
        }
    }

    /// The reason it is refused, if it is
    pub const fn refused(self) -> Option<&'static str> {
        match self {
            Cell::Admitted => None,
            Cell::Refused(why) => Some(why),
        }
    }
}

/// Why `--fp128` keeps a check off a store that keeps 64-bit keys
const FP128_64_BIT: &str = "--fp128 keys the visited set on 128-bit fingerprints, which the compact set alone cannot hold; add --spill to keep full keys";

/// The table's answer for `engine` checking in `mode` with `storage` and `feature`
pub fn support(
    engine: Engine,
    mode: CheckMode,
    storage: StorageMode,
    feature: SpecFeature,
) -> Cell {
    mode_cell(engine, mode)
        .or(storage_cell(engine, mode, storage))
        .or(feature_cell(engine, mode, storage, feature))
}

/// Whether `engine` admits a dense bitmap visited set in `mode`
pub fn supports_dense_bitmap(engine: Engine, mode: CheckMode) -> bool {
    support(engine, mode, StorageMode::DenseBitmap, SpecFeature::Plain) == Cell::Admitted
}

/// Whether `engine` runs `mode` at all
fn mode_cell(engine: Engine, mode: CheckMode) -> Cell {
    use CheckMode::{Bfs, Conform, Continue, Dfid, Generate, Simulate};
    match engine {
        Engine::Tier0(role) => match (mode, role.speculative()) {
            (Bfs, _) => Cell::Admitted,
            (Generate, _) => Cell::Refused("--generate"),
            (Dfid, _) => Cell::Refused("--dfid"),
            // a speculative run's walks or list of failures would be dropped with it, so only
            // a finished one gives them
            (Simulate, true) => Cell::Refused("--simulate"),
            (Continue, true) => Cell::Refused("--continue"),
            (Conform, true) => Cell::Refused("trace conformance"),
            (Simulate | Continue | Conform, false) => Cell::Admitted,
        },
        Engine::Jit | Engine::Rustc => Cell::Admitted,
        Engine::Metal | Engine::Cuda => match mode {
            Bfs | Simulate => Cell::Admitted,
            Continue => Cell::Refused(
                "--continue searches on the CPU; the GPU searches stop at the first violation",
            ),
            Dfid => Cell::Refused("--dfid searches on the CPU"),
            Generate => Cell::Refused("--generate walks on the CPU"),
            Conform => Cell::Refused("trace conformance runs on the CPU"),
        },
    }
}

/// Whether `engine` keeps its states as `storage` in `mode`
fn storage_cell(engine: Engine, mode: CheckMode, storage: StorageMode) -> Cell {
    use CheckMode::{Bfs, Conform, Continue, Dfid, Generate, Simulate};
    use StorageMode::{Compact, DenseBitmap, Exact, Fp128, Spill};
    match (engine, storage) {
        (_, Exact) => Cell::Admitted,
        // tier 0 keeps every state it finds, so it would pass a search the compact set's
        // capacity stops, spills nothing, and compares whole states, which no collision of
        // fingerprints merges
        (Engine::Tier0(_), Compact) => Cell::Refused("--compact"),
        (Engine::Tier0(_), Spill) => Cell::Refused("--spill"),
        (Engine::Tier0(_), DenseBitmap) => Cell::Refused("tier 0 keeps whole states, not a bitmap"),
        (Engine::Tier0(_), Fp128) => Cell::Admitted,
        (Engine::Cuda, Fp128) if mode == Bfs => Cell::Admitted,
        (Engine::Metal | Engine::Cuda, Fp128) => {
            Cell::Refused("--fp128 on a GPU requires a CUDA safety search")
        }
        (Engine::Jit | Engine::Rustc | Engine::Metal | Engine::Cuda, Compact | Spill) => match mode
        {
            Bfs => Cell::Admitted,
            Continue => Cell::Refused(
                "--continue keeps the visited set in the fingerprint table, not the compact set",
            ),
            Dfid => Cell::Refused("--dfid keeps no compact set"),
            Simulate | Generate => Cell::Refused("a simulation keeps no visited set"),
            Conform => Cell::Refused("trace conformance keeps no visited set"),
        },
        (Engine::Jit | Engine::Rustc | Engine::Metal | Engine::Cuda, DenseBitmap) => match mode {
            Bfs => Cell::Admitted,
            Continue => {
                Cell::Refused("the --continue search keeps a fingerprint table, not a dense bitmap")
            }
            Dfid | Simulate | Generate | Conform => {
                Cell::Refused("only the plain breadth-first search keeps a dense bitmap")
            }
        },
        (Engine::Jit | Engine::Rustc, Fp128) => match mode {
            Bfs | Continue | Dfid => Cell::Admitted,
            Simulate | Generate => Cell::Refused(
                "--fp128 keys the visited set on 128-bit fingerprints, which a simulation does not keep",
            ),
            Conform => Cell::Refused(
                "--fp128 keys the visited set on 128-bit fingerprints, which trace conformance does not keep",
            ),
        },
    }
}

/// Why every engine refuses a PROPERTY under `--continue`: TLC searches on past a false
/// `[][A]_v` there, which no engine does yet
const CONTINUE_PROPERTY: &str = "--continue with a PROPERTY; --skip-liveness leaves it out";

/// Why the diagnostics refuse every search but the plain breadth-first one
const DIAGNOSTICS_BFS: &str = "--coverage and --dump-dot run with the plain breadth-first search";

/// Whether `engine` takes `feature` in `mode` with `storage`, the pairs the routing refuses
fn feature_cell(
    engine: Engine,
    mode: CheckMode,
    storage: StorageMode,
    feature: SpecFeature,
) -> Cell {
    use CheckMode::{Bfs, Conform, Continue, Dfid, Generate, Simulate};
    use SpecFeature::{
        ActionProperty, AllInit, AsymmetricInvariant, AutoRam, BuildOnly, Checkpoint, Constraint,
        Diagnostics, EmittedInit, LiveSpillRam, Liveness, Plain, Possible, PostConditionFlag,
        Symmetry, View,
    };
    use StorageMode::{Compact, DenseBitmap, Exact, Fp128, Spill};
    match engine {
        Engine::Tier0(role) => match feature {
            // the spec's own parts tier 0 evaluates, declining in its search what it cannot
            Plain | View | Symmetry | AsymmetricInvariant | Constraint => Cell::Admitted,
            Liveness | ActionProperty => match mode {
                Continue => Cell::Refused(CONTINUE_PROPERTY),
                Bfs | Dfid | Simulate | Generate | Conform => Cell::Admitted,
            },
            // tier 0 evaluates `_Possible!_Track` during its single-threaded breadth-first search
            // and reports the schedule where worker 1 took every step
            Possible => match mode {
                Bfs => Cell::Admitted,
                Continue | Dfid | Simulate | Generate | Conform => Cell::Refused("_POSSIBLE"),
            },
            // TLC adds each -postCondition's module to the spec's EXTENDS, which tier 0 does not
            PostConditionFlag => Cell::Refused("-postCondition"),
            Checkpoint => Cell::Refused("--checkpoint and --recover"),
            BuildOnly => Cell::Refused("--build-only"),
            AllInit => Cell::Refused("--all-init"),
            // nor does it keep the compiled CPU search's memory budget, or its liveness
            // graph's, whose value a bad byte count refuses as the compiled pass does
            AutoRam => Cell::Refused("--auto-ram"),
            LiveSpillRam => Cell::Refused("WARPSPEC_LIVE_SPILL_RAM"),
            // a dropped run's coverage or dump would be written all the same
            Diagnostics if role.speculative() => Cell::Refused("--coverage and --dump-dot"),
            Diagnostics => match mode {
                Continue | Simulate => Cell::Refused(DIAGNOSTICS_BFS),
                Bfs | Dfid | Generate | Conform => Cell::Admitted,
            },
            // tier 0's breadth-first search keeps one state per VIEW, not every state Init
            // emits; its simulation keeps every emitted initial state
            EmittedInit => match mode {
                Simulate => Cell::Admitted,
                Bfs | Continue | Dfid | Generate | Conform => Cell::Refused("--emitted-init"),
            },
        },
        Engine::Cuda
            if storage == Fp128
                && matches!(feature, View | Symmetry | Liveness | ActionProperty) =>
        {
            Cell::Refused("--fp128 on CUDA requires safety BFS without VIEW or SYMMETRY")
        }
        Engine::Jit | Engine::Rustc | Engine::Metal | Engine::Cuda => match feature {
            View => match (mode, storage) {
                (_, Compact | Spill) => Cell::Refused(ViewMode::Compact.why()),
                (Simulate, _) => Cell::Refused(ViewMode::Simulate.why()),
                // the compiled search past a failure would step past an error evaluating the
                // view, where TLC stops even with -continue
                (Continue, _) => Cell::Refused(
                    "--continue under the cfg's VIEW is not supported: it would step past an error evaluating the view, where TLC stops",
                ),
                (Bfs | Dfid | Generate | Conform, Exact | DenseBitmap | Fp128) => Cell::Admitted,
            },
            Checkpoint => match (engine.gpu(), mode) {
                (true, _) => Cell::Refused("--checkpoint and --recover save the CPU search"),
                (false, Bfs) => Cell::Admitted,
                (false, Continue | Dfid | Simulate | Generate | Conform) => {
                    Cell::Refused("--checkpoint and --recover save the plain breadth-first search")
                }
            },
            Diagnostics => match (engine.gpu(), mode, storage) {
                (false, Bfs, Exact | DenseBitmap | Fp128) => Cell::Admitted,
                (true, _, _) => Cell::Refused("--coverage and --dump-dot run on the CPU"),
                (false, _, Compact | Spill) => {
                    Cell::Refused("--coverage and --dump-dot keep every state, not a compact set")
                }
                (false, Continue | Dfid | Simulate | Generate | Conform, _) => {
                    Cell::Refused(DIAGNOSTICS_BFS)
                }
            },
            Liveness | ActionProperty => match (engine.gpu(), mode, storage) {
                (_, Continue, _) => Cell::Refused(CONTINUE_PROPERTY),
                (_, _, Compact) => Cell::Refused(
                    "the liveness pass keeps its own state graph; --compact needs --skip-liveness",
                ),
                (true, _, Spill) => Cell::Refused(
                    "--spill without --compact spills the liveness pass's state graph, which only the CPU pass keeps",
                ),
                (
                    _,
                    Bfs | Dfid | Simulate | Generate | Conform,
                    Exact | DenseBitmap | Fp128 | Spill,
                ) => Cell::Admitted,
            },
            Possible => match (engine.gpu(), mode, storage) {
                (true, _, _) => Cell::Refused(
                    "counted as the search meets each state and step, which only the CPU search records",
                ),
                (false, Bfs, Exact | DenseBitmap | Fp128) => Cell::Admitted,
                (false, _, Compact | Spill) => Cell::Refused(
                    "the cfg's _POSSIBLE predicates are counted by the CPU's breadth-first search on its own, not a compact set",
                ),
                (false, Continue | Dfid | Simulate | Generate | Conform, _) => Cell::Refused(
                    "the cfg's _POSSIBLE predicates are counted by the CPU's breadth-first search on its own",
                ),
            },
            AutoRam => match engine.gpu() {
                true => Cell::Refused("--auto-ram sizes the CPU search"),
                false => Cell::Admitted,
            },
            Plain | Symmetry | AsymmetricInvariant | Constraint | PostConditionFlag | BuildOnly
            | EmittedInit | AllInit | LiveSpillRam => Cell::Admitted,
        },
    }
}

/// Whether a search keeps its states as both `a` and `b`, the storage pairs the routing
/// refuses
pub fn storage_pair(a: StorageMode, b: StorageMode) -> Cell {
    use StorageMode::{Compact, DenseBitmap, Exact, Fp128, Spill};
    match (a, b) {
        (Fp128, Compact) | (Compact, Fp128) => Cell::Refused(FP128_64_BIT),
        // a fixed table, a compact set or its spill tier is never a bitmap
        (DenseBitmap, Compact | Spill | Fp128) | (Compact | Spill | Fp128, DenseBitmap) => {
            Cell::Refused("a dense bitmap keeps one bit per possible state, beside no other store")
        }
        (Exact, _)
        | (_, Exact)
        | (Compact | Spill, Compact | Spill)
        | (Fp128, Fp128 | Spill)
        | (Spill, Fp128)
        | (DenseBitmap, DenseBitmap) => Cell::Admitted,
    }
}

/// What a check asks of tier 0, from its options
pub struct Request {
    pub mode: CheckMode,
    pub storage: Vec<StorageMode>,
    pub features: Vec<SpecFeature>,
}

impl Request {
    /// Why `engine` cannot run it, the first refusal in the table's order: the mode, each
    /// feature, each storage, each pair of storages, then each storage with each feature
    pub fn refusal(&self, engine: Engine) -> Option<&'static str> {
        let exact = StorageMode::Exact;
        let storage = || self.storage.iter().copied();
        mode_cell(engine, self.mode)
            .refused()
            .or_else(|| {
                (self.features.iter())
                    .find_map(|&f| feature_cell(engine, self.mode, exact, f).refused())
            })
            .or_else(|| storage().find_map(|s| storage_cell(engine, self.mode, s).refused()))
            .or_else(|| {
                storage().find_map(|a| storage().find_map(|b| storage_pair(a, b).refused()))
            })
            .or_else(|| {
                storage().find_map(|s| {
                    (self.features.iter()).find_map(|&f| support(engine, self.mode, s, f).refused())
                })
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Tier0Role {
        const ALL: [Self; 4] = [
            Self::SpeculativeCold,
            Self::SpeculativeRace,
            Self::Only,
            Self::Fallback,
        ];
    }

    impl StorageMode {
        const ALL: [Self; 5] = [
            Self::Exact,
            Self::Compact,
            Self::Spill,
            Self::DenseBitmap,
            Self::Fp128,
        ];
    }

    impl SpecFeature {
        const ALL: [Self; 16] = [
            Self::Plain,
            Self::View,
            Self::Symmetry,
            Self::AsymmetricInvariant,
            Self::Liveness,
            Self::ActionProperty,
            Self::Constraint,
            Self::Possible,
            Self::PostConditionFlag,
            Self::Checkpoint,
            Self::Diagnostics,
            Self::BuildOnly,
            Self::AutoRam,
            Self::EmittedInit,
            Self::AllInit,
            Self::LiveSpillRam,
        ];
    }

    /// Every cell answers, and the answers hold together: what tier 0 refuses, the GPU's
    /// limits, the pairs a VIEW and `--fp128` refuse, and speculation only ever narrowing
    /// what tier 0 takes
    #[test]
    fn capability_matrix_has_no_inconsistent_cells() {
        let mut cells = 0;
        for engine in Engine::ALL {
            for mode in CheckMode::ALL {
                for storage in StorageMode::ALL {
                    for feature in SpecFeature::ALL {
                        cells += 1;
                        let c = support(engine, mode, storage, feature);
                        let at = format!("{engine:?} {mode:?} {storage:?} {feature:?}");
                        if let Cell::Refused(why) = c {
                            assert!(!why.is_empty(), "{at}");
                        }
                        let admitted = c == Cell::Admitted;
                        // a cold check's run may be dropped: it takes nothing a finished
                        // run would not
                        if let Engine::Tier0(role) = engine
                            && role.speculative()
                            && admitted
                        {
                            for finished in Tier0Role::ALL.into_iter().filter(|r| !r.speculative())
                            {
                                assert_eq!(
                                    support(Engine::Tier0(finished), mode, storage, feature),
                                    Cell::Admitted,
                                    "{at} beside {finished:?}"
                                );
                            }
                            assert!(
                                !matches!(
                                    mode,
                                    CheckMode::Continue | CheckMode::Simulate | CheckMode::Conform
                                ),
                                "{at}"
                            );
                            assert_ne!(feature, SpecFeature::Diagnostics, "{at}");
                        }
                        if let Engine::Tier0(_) = engine {
                            assert!(
                                !admitted
                                    || matches!(storage, StorageMode::Exact | StorageMode::Fp128),
                                "{at}"
                            );
                            assert!(
                                !admitted || !matches!(mode, CheckMode::Dfid | CheckMode::Generate),
                                "{at}"
                            );
                        }
                        if engine.gpu() && admitted {
                            assert!(matches!(mode, CheckMode::Bfs | CheckMode::Simulate), "{at}");
                            if storage == StorageMode::Fp128 {
                                assert_eq!(engine, Engine::Cuda, "{at}");
                            }
                            assert_ne!(feature, SpecFeature::AutoRam, "{at}");
                            if storage == StorageMode::Spill {
                                assert!(
                                    !matches!(
                                        feature,
                                        SpecFeature::Liveness | SpecFeature::ActionProperty
                                    ),
                                    "{at}"
                                );
                            }
                        }
                        // TLC's -continue goes on past a false [][A]_v, which no engine does,
                        // and the diagnostics record the plain breadth-first search alone
                        if matches!(feature, SpecFeature::Liveness | SpecFeature::ActionProperty)
                            && mode == CheckMode::Continue
                            || feature == SpecFeature::Diagnostics
                                && matches!(mode, CheckMode::Continue | CheckMode::Simulate)
                            || feature == SpecFeature::Possible && engine.gpu()
                        {
                            assert!(!admitted, "{at}");
                        }
                        // the compact set checks the invariants of a state whose view it
                        // already holds, whichever compiled engine keeps it
                        if !matches!(engine, Engine::Tier0(_))
                            && feature == SpecFeature::View
                            && matches!(storage, StorageMode::Compact | StorageMode::Spill)
                        {
                            assert!(!admitted, "{at}");
                        }
                        // a compact store keeps 64-bit keys, and only a breadth-first search
                        // keeps one
                        if matches!(storage, StorageMode::Compact | StorageMode::Spill) && admitted
                        {
                            assert_eq!(mode, CheckMode::Bfs, "{at}");
                        }
                        // SYMMETRY with an invariant the permutations do not preserve agrees
                        // under every storage: the table refuses it nowhere for itself
                        if feature == SpecFeature::AsymmetricInvariant {
                            assert_eq!(
                                c,
                                support(engine, mode, storage, SpecFeature::Plain),
                                "{at}"
                            );
                        }
                    }
                }
            }
        }
        assert_eq!(cells, 8 * 6 * 5 * 16);
        for a in StorageMode::ALL {
            for b in StorageMode::ALL {
                assert_eq!(storage_pair(a, b), storage_pair(b, a), "{a:?} {b:?}");
            }
        }
        // GPU backends admit dense bitmaps in BFS, refuse --spill for liveness/action
        // properties, and refuse --auto-ram
        for engine in [Engine::Metal, Engine::Cuda] {
            assert_eq!(
                support(
                    engine,
                    CheckMode::Bfs,
                    StorageMode::DenseBitmap,
                    SpecFeature::Plain
                ),
                Cell::Admitted
            );
            assert!(supports_dense_bitmap(engine, CheckMode::Bfs));
            for feature in [SpecFeature::Liveness, SpecFeature::ActionProperty] {
                assert!(
                    support(engine, CheckMode::Bfs, StorageMode::Spill, feature)
                        .refused()
                        .is_some(),
                    "{engine:?} {feature:?}"
                );
            }
            assert!(
                support(
                    engine,
                    CheckMode::Bfs,
                    StorageMode::Exact,
                    SpecFeature::AutoRam
                )
                .refused()
                .is_some(),
                "{engine:?} AutoRam"
            );
        }
        // the pairs a storage refuses on its own
        for engine in [Engine::Jit, Engine::Rustc] {
            for storage in [StorageMode::Compact, StorageMode::Spill] {
                assert_eq!(
                    support(engine, CheckMode::Bfs, storage, SpecFeature::Plain),
                    Cell::Admitted
                );
                assert_eq!(
                    support(engine, CheckMode::Continue, storage, SpecFeature::Plain).refused(),
                    Some(
                        "--continue keeps the visited set in the fingerprint table, not the compact set"
                    )
                );
            }
        }
    }

    /// Tier 0's refusal of a request names the flag the check reports, in the table's order
    #[test]
    fn tier0_refuses_a_request_by_its_first_refused_cell() {
        let req = |mode, storage: &[StorageMode], features: &[SpecFeature]| Request {
            mode,
            storage: storage.to_vec(),
            features: features.to_vec(),
        };
        let bfs = req(CheckMode::Bfs, &[], &[SpecFeature::View]);
        assert_eq!(bfs.refusal(Engine::Tier0(Tier0Role::SpeculativeCold)), None);
        let simulate = req(CheckMode::Simulate, &[], &[SpecFeature::EmittedInit]);
        assert_eq!(
            simulate.refusal(Engine::Tier0(Tier0Role::SpeculativeCold)),
            Some("--simulate")
        );
        assert_eq!(simulate.refusal(Engine::Tier0(Tier0Role::Only)), None);
        let emitted = req(CheckMode::Bfs, &[], &[SpecFeature::EmittedInit]);
        assert_eq!(
            emitted.refusal(Engine::Tier0(Tier0Role::Only)),
            Some("--emitted-init")
        );
        let compact = req(
            CheckMode::Bfs,
            &[StorageMode::Compact],
            &[SpecFeature::BuildOnly],
        );
        assert_eq!(
            compact.refusal(Engine::Tier0(Tier0Role::Fallback)),
            Some("--build-only")
        );
        let compact = req(CheckMode::Bfs, &[StorageMode::Compact], &[]);
        assert_eq!(
            compact.refusal(Engine::Tier0(Tier0Role::Fallback)),
            Some("--compact")
        );
        let coverage = req(CheckMode::Bfs, &[], &[SpecFeature::Diagnostics]);
        assert_eq!(
            coverage.refusal(Engine::Tier0(Tier0Role::SpeculativeRace)),
            Some("--coverage and --dump-dot")
        );
        assert_eq!(coverage.refusal(Engine::Tier0(Tier0Role::Only)), None);
        // the compiled pipeline's own pairs
        let fp128 = req(
            CheckMode::Bfs,
            &[StorageMode::Compact, StorageMode::Fp128],
            &[],
        );
        assert_eq!(fp128.refusal(Engine::Jit), Some(FP128_64_BIT));
        let view = req(CheckMode::Bfs, &[StorageMode::Spill], &[SpecFeature::View]);
        assert_eq!(view.refusal(Engine::Cuda), Some(ViewMode::Compact.why()));
        assert_eq!(
            view.refusal(Engine::Tier0(Tier0Role::Only)),
            Some("--spill")
        );
    }
}
