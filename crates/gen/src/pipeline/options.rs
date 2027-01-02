//! What a caller asks of a compilation: capacities, generation limits and how the runner
//! consumes successors

use std::num::NonZeroU64;

/// Members of a sparse set of no known size when `--set-cap` is not given
const DEFAULT_SET_CAP: u32 = 16;

/// Knobs governing schema selection and integer widths. What the model is for and where it
/// runs is the compiler input's [`CompileRequest`](warpspec_sema::startup::CompileRequest),
/// which no pass takes from anywhere else
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompileOptions {
    /// Explicit bit width for open-sided integers (`--int-bits`)
    pub int_bits: Option<u32>,
    /// Override sequence word capacity (`--seq-words`)
    pub seq_words: Option<u32>,
    /// Override sparse-set element capacity (`--set-cap`)
    pub set_cap: Option<u32>,
    /// Reserve an extra entry for a constrained sequence
    pub seq_cap_room: bool,
    /// Refuse a proven width beyond the requested room rather than enlarge it
    pub no_auto_widen: bool,
    /// Largest allowed generated model, in bytes
    pub max_code_bytes: Option<NonZeroU64>,
    /// Largest allowed number of core temporaries
    pub max_temps: Option<GenerationLimit>,
    /// Most members the compiler lists of a set or sequence it knows, none for as many as the
    /// interpreter does. The caller knows how much memory the process may hold
    pub max_listed: Option<u32>,
    /// Room past all of the above, for a check whose last layout a value outgrew
    pub wider: Room,
}

/// Room for what no fact bounds, past what the command line asks for
///
/// It is apart from the explicit options because those also pick how a variable is stored, and
/// a check that runs again must change nothing but how much fits
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Room {
    /// Bits of room past an open side of an integer
    pub int_bits: Option<u32>,
    /// Words for a sequence of no known length
    pub seq_words: Option<u32>,
    /// Members for a sparse set of no known size
    pub set_cap: Option<u32>,
    /// One bit for each value a set of no known size draws from, where those are few enough
    pub set_range: bool,
    /// Each set of no known size whole in the arena, which has room for any
    pub set_whole: bool,
    /// One element past a constrained sequence's cap
    pub seq_cap: bool,
}

impl CompileOptions {
    /// Members a set or sequence known at compile time may have
    pub(super) fn listed_room(&self) -> usize {
        let most = warpspec_value::LIST_LIMIT;
        (self.max_listed.map_or(most, |n| most.min(n.into()))) as usize
    }

    /// Bits of room an integer gets past an open side
    pub fn int_room(&self) -> u32 {
        (self.wider.int_bits.or(self.int_bits)).unwrap_or(crate::DEFAULT_INT_BITS)
    }

    /// Words a sequence of no known length fills, none for one or two by its element's width
    pub fn seq_room(&self) -> Option<u32> {
        self.wider.seq_words.or(self.seq_words)
    }

    /// Members a sparse set of no known size holds
    pub fn set_room(&self) -> u32 {
        (self.wider.set_cap.or(self.set_cap)).unwrap_or(DEFAULT_SET_CAP)
    }

    /// Whether a constrained sequence holds one element past its cap
    pub fn cap_room(&self) -> bool {
        self.seq_cap_room || self.wider.seq_cap
    }
    /// A probe without a layout cannot enforce a user-selected capacity.
    pub fn locks_capacity(&self) -> bool {
        self.no_auto_widen
            && (self.int_bits.is_some() || self.seq_words.is_some() || self.set_cap.is_some())
    }
}

/// How the runner consumes one parent's emitted successors
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SuccessorSink {
    /// The runner needs the whole batch in memory before checking its first state
    #[default]
    Buffered,
    /// The search accepts individual states or bounded chunks during generation
    Streaming,
}

/// Code generation options paired with the runner's successor contract
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompilePlan {
    /// Schema and generation limits
    pub options: CompileOptions,
    /// Storage required before a successor reaches the search
    pub successor_sink: SuccessorSink,
}

impl From<CompileOptions> for CompilePlan {
    fn from(options: CompileOptions) -> Self {
        Self {
            options,
            successor_sink: SuccessorSink::Buffered,
        }
    }
}

impl CompilePlan {
    /// Budget ceilings decide whether generation succeeds and never change its output
    pub fn cache_projection(self) -> Self {
        Self {
            options: CompileOptions {
                max_code_bytes: None,
                max_temps: None,
                ..self.options
            },
            successor_sink: self.successor_sink,
        }
    }
}

/// Whether a generation limit permits another engine to check the model
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenerationLimit {
    /// The compiler's own limit permits interpreter fallback
    Automatic(NonZeroU64),
    /// A caller's limit stops the check
    Requested(NonZeroU64),
}

impl GenerationLimit {
    pub(super) fn ceiling(self) -> NonZeroU64 {
        match self {
            Self::Automatic(n) | Self::Requested(n) => n,
        }
    }
}

/// Who chose the compiled layout's capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LimitSource {
    Requested,
    Default,
}

impl LimitSource {
    pub(super) fn of(capacity: Option<u32>) -> Self {
        match capacity {
            Some(_) => Self::Requested,
            None => Self::Default,
        }
    }
}
