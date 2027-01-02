//! Admission to a GPU launch: the value every kernel launch takes, and the one check that
//! makes it
//!
//! [`Admitted::check`] reads a program's metadata once: the checks its code holds
//! ([`CheckCoverage`](crate::meta::CheckCoverage)), Init's evidence, the widths and builtins a device
//! can run, and what the [`KernelMode`] makes of a VIEW. An entry point that launches kernels
//! takes an `Admitted` of its own mode and of the program it runs, so a launch of another
//! program, for another mode or without the check does not compile

use std::fmt;
use std::num::NonZeroU64;

use crate::gpu::{Blocker, IntegerLimit, Kind, check_search_limits};
use crate::meta::{ChecksRefusal, LiveMeta, ModelMeta, PrunedCodes, ViewMode, check_model_checks};

/// What a launch does with a model's kernels
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// The plain breadth-first search
    Search,
    /// The search over a compact set, spilled or not
    Compact,
    /// Random walks
    Simulate,
    /// The walks that rebuild a counterexample
    Trace,
    /// The recording of the state graph and the search for a fair cycle
    Live,
}

impl Mode {
    /// Every mode
    pub const ALL: [Self; 5] = [
        Self::Search,
        Self::Compact,
        Self::Simulate,
        Self::Trace,
        Self::Live,
    ];

    /// The mode a VIEW breaks, if this is one. Liveness under a VIEW is a refusal of the model
    /// itself ([`ChecksRefusal::ViewLiveness`])
    const fn breaks_under_view(self) -> Option<ViewMode> {
        match self {
            Self::Compact => Some(ViewMode::Compact),
            Self::Simulate => Some(ViewMode::Simulate),
            Self::Search | Self::Trace | Self::Live => None,
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Search => "search",
            Self::Compact => "compact search",
            Self::Simulate => "simulation",
            Self::Trace => "trace",
            Self::Live => "liveness pass",
        }
    }
}

mod sealed {
    pub trait Sealed {}
}

/// A [`Mode`] as a type
pub trait KernelMode: sealed::Sealed {
    const MODE: Mode;
    /// The host tables the mode reads beside the metadata
    type Tables<'p>: Copy + fmt::Debug;

    #[doc(hidden)]
    fn tables(meta: &ModelMeta) -> Result<Self::Tables<'_>, Refusal>;
}

macro_rules! modes {
    ($($(#[$doc:meta])* $mode:ident),+ $(,)?) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, Debug)]
        pub enum $mode {}

        impl sealed::Sealed for $mode {}

        impl KernelMode for $mode {
            const MODE: Mode = Mode::$mode;
            type Tables<'p> = ();

            fn tables(_: &ModelMeta) -> Result<(), Refusal> {
                Ok(())
            }
        }
    )+};
}

modes! {
    /// [`Mode::Search`]
    Search,
    /// [`Mode::Compact`]
    Compact,
    /// [`Mode::Trace`]
    Trace,
}

/// [`Mode::Live`]
#[derive(Clone, Copy, Debug)]
pub enum Live {}

impl sealed::Sealed for Live {}

impl KernelMode for Live {
    const MODE: Mode = Mode::Live;
    type Tables<'p> = &'p LiveMeta;

    fn tables(meta: &ModelMeta) -> Result<&LiveMeta, Refusal> {
        meta.live_meta()
            .ok_or(Refusal::Checks(ChecksRefusal::NoLiveness))
    }
}

/// [`Mode::Simulate`]
#[derive(Clone, Copy, Debug)]
pub enum Simulate {}

impl sealed::Sealed for Simulate {}

/// A walk draws its first state, so its table is how many there are
impl KernelMode for Simulate {
    const MODE: Mode = Mode::Simulate;
    type Tables<'p> = NonZeroU64;

    fn tables(meta: &ModelMeta) -> Result<NonZeroU64, Refusal> {
        NonZeroU64::new(meta.init_states() as u64).ok_or(Refusal::NoInitialState)
    }
}

/// What a launch runs: a model's kernels, or the model they are compiled from
pub trait Artifact {
    /// The host tables the kernels were built with
    fn meta(&self) -> &ModelMeta;

    /// Whether the program holds the kernels of `mode`
    fn holds(&self, mode: Mode) -> bool;
}

/// A model no backend compiled yet, which the engines shared between backends read alone
impl Artifact for ModelMeta {
    fn meta(&self) -> &ModelMeta {
        self
    }

    fn holds(&self, _: Mode) -> bool {
        true
    }
}

/// A `P` whose kernels may be launched for `M`. Only [`Self::check`] makes one
pub struct Admitted<'p, M: KernelMode, P: ?Sized = ModelMeta> {
    program: &'p P,
    meta: &'p ModelMeta,
    pruned: Option<&'p PrunedCodes>,
    tables: M::Tables<'p>,
}

impl<M: KernelMode, P: ?Sized> Clone for Admitted<'_, M, P> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: KernelMode, P: ?Sized> Copy for Admitted<'_, M, P> {}

impl<M: KernelMode, P: ?Sized> fmt::Debug for Admitted<'_, M, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Admitted")
            .field("mode", &M::MODE)
            .field("model", &self.meta.name)
            .finish_non_exhaustive()
    }
}

impl<'p, M: KernelMode, P: Artifact + ?Sized> Admitted<'p, M, P> {
    /// Admits `program` to a launch for `M`
    pub fn check(program: &'p P) -> Result<Self, Refusal> {
        if !program.holds(M::MODE) {
            return Err(Refusal::Kernels(M::MODE));
        }
        let meta = program.meta();
        let pruned = check_model_checks(meta)?;
        check_search_limits(meta, IntegerLimit::Bits128)
            .map_err(|limit| Refusal::Limit(Box::new(limit)))?;
        if let Some(mode) = M::MODE.breaks_under_view() {
            meta.refuse_under_view(mode)
                .map_err(|_| Refusal::View(mode))?;
        }
        Ok(Self {
            program,
            meta,
            pruned,
            tables: M::tables(meta)?,
        })
    }
}

impl<'p, M: KernelMode, P: ?Sized> Admitted<'p, M, P> {
    /// The program admitted
    pub fn program(&self) -> &'p P {
        self.program
    }

    /// Its host tables
    pub fn meta(&self) -> &'p ModelMeta {
        self.meta
    }

    /// The codes of its checks on pruned states, for a model that has any
    pub fn pruned(&self) -> Option<&'p PrunedCodes> {
        self.pruned
    }

    /// The tables `M` reads beside them
    pub fn tables(&self) -> M::Tables<'p> {
        self.tables
    }

    /// The same admission, for an engine shared between backends
    pub fn model(&self) -> Admitted<'p, M> {
        Admitted {
            program: self.meta,
            meta: self.meta,
            pruned: self.pruned,
            tables: self.tables,
        }
    }
}

/// Why a program is not admitted
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The program was compiled without the kernels of this mode
    Kernels(Mode),
    /// The model lacks a check TLC makes, or evidence for one
    Checks(ChecksRefusal),
    /// The model needs more than a device can run
    Limit(Box<Blocker>),
    /// The cfg's VIEW breaks the mode
    View(ViewMode),
    /// A walk has no state to start from
    NoInitialState,
}

impl Refusal {
    /// The refusal as the reason `backend` does not run the model
    pub fn blocker(&self, backend: &str) -> Blocker {
        match self {
            Self::Kernels(_) => Blocker::new(Kind::KernelCompile, self.to_string(), ""),
            Self::Checks(refusal) => refusal.blocker(backend),
            Self::Limit(limit) => (**limit).clone(),
            Self::View(_) | Self::NoInitialState => {
                Blocker::new(Kind::UnsupportedConstruct, self.to_string(), "")
            }
        }
    }
}

impl From<ChecksRefusal> for Refusal {
    fn from(refusal: ChecksRefusal) -> Self {
        Self::Checks(refusal)
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Kernels(mode) => {
                write!(
                    f,
                    "the program was compiled without the {}'s kernels",
                    mode.name()
                )
            }
            Self::Checks(refusal) => write!(f, "{refusal}"),
            Self::Limit(limit) => write!(f, "{limit}"),
            Self::View(mode) => f.write_str(mode.why()),
            Self::NoInitialState => f.write_str("no initial state to walk from"),
        }
    }
}

impl std::error::Error for Refusal {}
