//! How a check sizes the breadth-first search it asks a GPU for: its visited set, its frontiers
//! and the spill tier, read once from the check's options and turned here into each backend's
//! buffer sizes
//!
//! A size a backend cannot hold is a [`Blocker`] naming the option that set it. Sizes the check
//! leaves out follow the device's memory

use std::num::{NonZeroU64, NonZeroUsize};
use std::path::PathBuf;

use warpspec_abi::CapacityKind;
use warpspec_abi::wire::claim::{Request, Search};
use warpspec_cuda::search as cuda;
use warpspec_host::BucketCount;
use warpspec_lir::Blocker;
use warpspec_lir::gpu::{Kind, SubjectKind};
use warpspec_lir::meta::ModelMeta;
use warpspec_store::cset;

/// What a run keeps on the device, which decides how a person can make it ask for less
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holds {
    /// The states a search visited, whose keys `--compact` can hold in less memory
    Keys,
    /// The states a search visited, for a VIEW or PROPERTIES, which `--compact` refuses
    Whole,
    /// Random walks, which visit without a record
    Walks,
}

impl Holds {
    /// What the run `claim` asks for keeps, where `view` says the model has a VIEW
    pub fn of(claim: &Request, view: bool) -> Self {
        match claim.search {
            Search::Simulate(_) | Search::Generate(_) => Self::Walks,
            Search::Bfs | Search::Dfid { .. } | Search::Continue if view || claim.liveness => {
                Self::Whole
            }
            Search::Bfs | Search::Dfid { .. } | Search::Continue => Self::Keys,
        }
    }
}

/// The search a check asks a GPU for
#[derive(Clone, Debug)]
pub struct SearchOptions {
    pub visited: Visited,
    /// `--frontier`: the states a frontier holds, or the candidate buffer beside a compact set.
    /// None lets the search size it
    pub frontier: Option<NonZeroU64>,
    /// The host threads CUDA's spill tier sorts and decodes with
    pub threads: NonZeroUsize,
    pub trace_limit: TraceLimit,
}

/// The most states the ordered walk to a failure, or the graph behind a lasso, keeps in host
/// memory
///
/// The walk decides which failure TLC meets first, so a `--trace-limit` below the default
/// shortens what a report shows and never the walk. One above it lets the walk go further
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceLimit(NonZeroU64);

impl Default for TraceLimit {
    /// As many as the CPU runner's trace search keeps by default
    fn default() -> Self {
        Self(const { NonZeroU64::new(warpspec_trace::search::DEFAULT_LIMIT).unwrap() })
    }
}

impl TraceLimit {
    /// The limit under `--trace-limit`, when it is given
    pub fn asked(states: Option<u64>) -> Self {
        let default = Self::default().0;
        Self(
            states
                .and_then(NonZeroU64::new)
                .map_or(default, |n| n.max(default)),
        )
    }

    pub fn states(self) -> NonZeroU64 {
        self.0
    }
}

/// Where a search keeps the states it has seen
#[derive(Clone, Debug)]
pub enum Visited {
    /// Fingerprints in a table of `slots` slots, or one that grows
    Table {
        slots: Option<NonZeroU64>,
        /// Whether a bitmap may stand in for the table of a model whose one word is its own key
        bitmap: bool,
    },
    /// The compact set, with a table of `level_slots` that removes duplicates within a level
    Compact {
        buckets: BucketCount,
        level_slots: Option<NonZeroU64>,
        spill: Option<Spill>,
    },
}

/// The tier that takes what a compact set cannot hold
#[derive(Clone, Debug)]
pub struct Spill {
    pub dir: PathBuf,
    /// Host memory it may fill before it writes files, half of what is available when None
    pub ram: Option<u64>,
}

impl Default for SearchOptions {
    fn default() -> Self {
        Self {
            visited: Visited::Table {
                slots: None,
                bitmap: true,
            },
            frontier: None,
            threads: NonZeroUsize::MIN,
            trace_limit: TraceLimit::default(),
        }
    }
}

fn flag(kind: Kind, reason: String, hint: String, flag: &str) -> Blocker {
    Blocker::new(kind, reason, hint).about(SubjectKind::Flag, flag)
}

impl SearchOptions {
    /// Why no GPU search of the model `meta` describes runs under these options, if none does
    pub fn refuses(&self, meta: &ModelMeta) -> Option<Blocker> {
        match self.visited {
            Visited::Table { .. } => None,
            Visited::Compact { .. } => meta.live().then(|| {
                flag(
                    Kind::Mode,
                    "the GPU liveness pass keeps its own state graph, which --compact does not hold"
                        .into(),
                    "pass --skip-liveness to check safety only under --compact, or drop --compact \
                     to check the PROPERTIES on the GPU"
                        .into(),
                    "--compact",
                )
            }),
        }
    }

    /// The blocker for a buffer of this search, which keeps `holds`, that filled. It names the
    /// option that sizes the buffer
    pub fn full(&self, kind: CapacityKind, holds: Holds) -> Blocker {
        let reason = format!("GPU search reached its {} capacity limit", kind.as_wire());
        let (sized_by, hint) = match (kind, &self.visited) {
            (CapacityKind::TableFull, Visited::Table { slots, .. }) => {
                let hint = match (slots, holds) {
                    (Some(_), Holds::Keys) => {
                        "raise --slots, leave it out to let the table grow, or use --compact"
                    }
                    (Some(_), Holds::Whole | Holds::Walks) => {
                        "raise --slots, or leave it out to let the table grow"
                    }
                    (None, Holds::Keys) => "add --compact to keep the visited set in less memory",
                    (None, Holds::Whole | Holds::Walks) => "",
                };
                (slots.map(|_| "--slots"), hint)
            }
            (CapacityKind::TableFull, Visited::Compact { .. }) => (
                Some("--slots"),
                "raise --slots, which sizes the table of one level under --compact",
            ),
            (
                CapacityKind::FrontierFull
                | CapacityKind::FrontierOverflow
                | CapacityKind::CandidateOverflow,
                Visited::Table { .. },
            ) => match self.frontier {
                Some(_) => (
                    Some("--frontier"),
                    "raise --frontier, or leave it out to let the frontiers grow",
                ),
                None => (None, ""),
            },
            (
                CapacityKind::FrontierFull
                | CapacityKind::FrontierOverflow
                | CapacityKind::CandidateOverflow,
                Visited::Compact { .. },
            ) => (
                Some("--frontier"),
                "raise --frontier, which sizes the candidate buffer under --compact",
            ),
            (CapacityKind::CompactSetFull, _) => (
                Some("--compact"),
                "raise --compact, or add --spill DIR to keep what the compact set cannot hold in \
                 host memory and files",
            ),
        };
        let hint = match hint {
            "" => String::new(),
            hint => format!("{hint}, or {}", self.on_cpu()),
        };
        let full = Blocker::new(Kind::Capacity, reason, hint);
        match sized_by {
            Some(name) => full.about(SubjectKind::Flag, name),
            None => full,
        }
    }

    /// How to run the check on the CPU, which takes no `--frontier`
    fn on_cpu(&self) -> &'static str {
        match self.frontier {
            Some(_) => "run with --cpu and without --frontier",
            None => "run with --cpu",
        }
    }

    /// The blocker for device memory a run that keeps `holds` could not get, as `why` says
    pub fn unallocated(&self, why: String, holds: Holds) -> Blocker {
        let sizes = match (&self.visited, self.frontier) {
            _ if holds == Holds::Walks => {
                return flag(
                    Kind::Capacity,
                    why,
                    "lower --num-traces, which bounds the walks the GPU holds at once, or run with \
                     --cpu"
                        .into(),
                    "--num-traces",
                );
            }
            (Visited::Table { slots: None, .. }, None) => None,
            (Visited::Table { slots: None, .. }, Some(_)) => Some("lower --frontier"),
            (Visited::Table { slots: Some(_), .. }, None) => Some("lower --slots"),
            (Visited::Table { slots: Some(_), .. }, Some(_)) => Some("lower --slots or --frontier"),
            (Visited::Compact { .. }, _) => Some("lower --compact, --slots or --frontier"),
        };
        let compact = match (&self.visited, holds) {
            (Visited::Table { .. }, Holds::Keys) => {
                Some("add --compact to keep the visited set in less memory")
            }
            (Visited::Table { .. }, Holds::Whole | Holds::Walks) | (Visited::Compact { .. }, _) => {
                None
            }
        };
        let ways: Vec<&str> = sizes.into_iter().chain(compact).collect();
        let hint = match ways.as_slice() {
            [] => self.on_cpu().to_owned(),
            ways => format!("{}, or {}", ways.join(", "), self.on_cpu()),
        };
        Blocker::new(Kind::Capacity, why, hint)
    }

    /// The CUDA search on device `device`, whose report of `deadlock` the check's claim fixes
    pub fn cuda(
        &self,
        device: usize,
        deadlock: bool,
    ) -> Result<(cuda::Options, Option<cuda::CompactOptions>), Blocker> {
        let fixed = |n: NonZeroU64| (n.get(), n.get());
        let ((slots, max_slots), (frontier, max_frontier)) = match &self.visited {
            Visited::Table { slots, .. } => (
                slots.map_or((1 << 18, cuda::MAX_SLOTS), fixed),
                self.frontier.map_or((1 << 16, u32::MAX.into()), fixed),
            ),
            // the buffers beside a compact set never grow
            Visited::Compact { level_slots, .. } => (
                level_slots.map_or((1 << 27, 1 << 27), fixed),
                self.frontier.map_or((1 << 24, 1 << 24), fixed),
            ),
        };
        let tier = match &self.visited {
            Visited::Table { .. } => None,
            Visited::Compact { buckets, spill, .. } => Some(cuda::CompactOptions {
                buckets: buckets.get(),
                spill: spill
                    .as_ref()
                    .map(|s| {
                        let ram = match s.ram {
                            Some(ram) => ram,
                            None => warpspec_store::memory::available().ok_or_else(unread)? / 2,
                        };
                        Ok::<_, Blocker>(cuda::SpillConfig {
                            dir: s.dir.clone(),
                            ram,
                            threads: self.threads.get(),
                        })
                    })
                    .transpose()?,
            }),
        };
        let options = cuda::Options {
            device,
            slots,
            max_slots,
            frontier,
            max_frontier,
            batch: 1,
            deadlock,
            fit_frontier: self.frontier.is_none(),
            levels: false,
            progress: None,
            dense: matches!(
                self.visited,
                Visited::Table {
                    slots: None,
                    bitmap: true
                }
            ),
        };
        Ok((options, tier))
    }

    /// The Metal search's sizes for states of `words` words on `gpu`
    pub fn metal(&self, words: usize, gpu: &MetalLimits) -> Result<MetalSizes, Blocker> {
        let frontier = self.frontier.map(NonZeroU64::get);
        match &self.visited {
            Visited::Table { slots, bitmap } => {
                if let Some(n) = frontier.filter(|&n| n > METAL_FRONTIER) {
                    return Err(flag(
                        Kind::Capacity,
                        format!("--frontier {n}: the Metal frontier holds at most 2^32 - 1 states"),
                        "lower --frontier to 2^32 - 1 or less".into(),
                        "--frontier",
                    ));
                }
                let (slots_log2, max_slots_log2) = match slots {
                    Some(n) => {
                        let log2 = metal_slots(*n)?;
                        (log2, log2)
                    }
                    None => (METAL_SLOTS_LOG2.0, METAL_SLOTS_LOG2.1),
                };
                let (frontier, max_frontier) =
                    frontier.map_or((1 << 16, METAL_FRONTIER), |n| (n, n));
                Ok(MetalSizes::Table {
                    slots_log2,
                    max_slots_log2,
                    frontier,
                    max_frontier,
                    bitmap: *bitmap && slots.is_none(),
                })
            }
            Visited::Compact {
                buckets,
                level_slots,
                spill,
            } => {
                let sized = MetalCompact::of(
                    buckets.get(),
                    level_slots.map(metal_slots).transpose()?,
                    frontier,
                    words,
                    gpu,
                    spill.is_some(),
                )?;
                Ok(MetalSizes::Compact(sized))
            }
        }
    }
}

fn unread() -> Blocker {
    flag(
        Kind::Capacity,
        "cannot read the memory available on this system".into(),
        "pass --spill-ram".into(),
        "--spill-ram",
    )
}

/// log2 of the fewest and the most slots a Metal table holds
pub const METAL_SLOTS_LOG2: (u32, u32) = (18, 32);
/// Most states a frontier of the plain Metal search holds
pub const METAL_FRONTIER: u64 = u32::MAX as u64;
/// Most states the Metal candidate buffer holds
pub const METAL_CANDIDATES: u64 = (1 << 31) - 1;

/// log2 of the Metal table of at least `slots` slots, which is a power of two
fn metal_slots(slots: NonZeroU64) -> Result<u32, Blocker> {
    let (min, max) = METAL_SLOTS_LOG2;
    let log2 = ceil_log2(slots.get()).max(min);
    if log2 > max {
        return Err(flag(
            Kind::Capacity,
            format!("--slots {slots}: a Metal table holds at most 2^{max} slots"),
            format!("lower --slots to 2^{max} or less"),
            "--slots",
        ));
    }
    Ok(log2)
}

/// log2 of the power of two at or above `n`, 64 when there is none in a u64
fn ceil_log2(n: u64) -> u32 {
    n.checked_next_power_of_two()
        .map_or(64, u64::trailing_zeros)
}

/// What a Metal GPU holds
#[derive(Clone, Debug)]
pub struct MetalLimits {
    /// Bytes one buffer may take
    pub max_buffer: u64,
    /// Bytes Metal recommends a process keeps resident
    pub working_set: u64,
    pub device: String,
}

/// The buffers of a Metal search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MetalSizes {
    Table {
        slots_log2: u32,
        max_slots_log2: u32,
        frontier: u64,
        max_frontier: u64,
        bitmap: bool,
    },
    Compact(MetalCompact),
}

/// The buffers of a Metal search with a compact set, none of which grows
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MetalCompact {
    pub buckets: u64,
    pub level_slots_log2: u32,
    /// The states one dispatch expands
    pub chunk: u64,
    /// The states the candidate buffer holds
    pub candidates: u64,
}

/// The candidates when `--frontier` leaves them out and the GPU holds them
const CANDIDATES: u64 = 1 << 24;
/// The fewest the default halves to before the capacity check says what does not fit
const MIN_CANDIDATES: u64 = 1 << 10;
/// A chunk is this fraction of the candidates, so its new successors mostly fit one dispatch
const CHUNKS: u64 = 8;

impl MetalCompact {
    fn of(
        buckets: u64,
        level_slots_log2: Option<u32>,
        frontier: Option<u64>,
        words: usize,
        gpu: &MetalLimits,
        spills: bool,
    ) -> Result<Self, Blocker> {
        let given = Given {
            slots: level_slots_log2.is_some(),
            frontier: frontier.is_some(),
            spills,
        };
        if let Some(n) = frontier.filter(|&n| n > METAL_CANDIDATES) {
            return Err(flag(
                Kind::Capacity,
                format!(
                    "--frontier {n}: under --compact the Metal candidate buffer holds at most 2^31 - 1 states"
                ),
                "lower --frontier to 2^31 - 1 or less".into(),
                "--frontier",
            ));
        }
        let sized = |candidates: u64| Self {
            buckets,
            // a smaller table than four slots a candidate only splits chunks
            level_slots_log2: level_slots_log2.unwrap_or_else(|| {
                let (min, max) = METAL_SLOTS_LOG2;
                ceil_log2(candidates.saturating_mul(4)).clamp(min, max)
            }),
            chunk: (candidates / CHUNKS).max(1),
            candidates,
        };
        let sizes = match frontier {
            Some(n) => sized(n),
            None => {
                let mut sizes = sized(CANDIDATES);
                while sizes.candidates > MIN_CANDIDATES && sizes.fits(words, gpu, given).is_err() {
                    sizes = sized(sizes.candidates / 2);
                }
                sizes
            }
        };
        sizes.fits(words, gpu, given)?;
        Ok(sizes)
    }

    fn set_bytes(&self) -> u64 {
        self.buckets.saturating_mul(cset::WORDS as u64 * 8)
    }

    fn level_bytes(&self) -> u64 {
        8 << self.level_slots_log2
    }

    /// Bytes of every GPU buffer a search of states of `words` words allocates
    fn device_bytes(&self, words: usize) -> u64 {
        let state = 8 * words as u64;
        self.set_bytes()
            .saturating_add(self.level_bytes())
            .saturating_add(self.chunk.saturating_mul(state))
            .saturating_add(self.candidates.saturating_mul(2 * state + 16))
    }

    /// Whether each buffer fits Metal's one-buffer limit and all of them the working set
    fn fits(&self, words: usize, gpu: &MetalLimits, given: Given) -> Result<(), Blocker> {
        let mib = |bytes: u64| bytes >> 20;
        let state = 8 * words.max(1) as u64;
        let (set, level) = (self.set_bytes(), self.level_bytes());
        let candidates = self.candidates.saturating_mul(state);
        let (max, device) = (gpu.max_buffer, &gpu.device);
        let past = |what: String, bytes: u64, hint: String, sized_by: Option<&str>| {
            let why = Blocker::new(
                Kind::Capacity,
                format!(
                    "{what} takes {} MiB, more than the {} MiB Metal allows in one buffer on {device}",
                    mib(bytes),
                    mib(max)
                ),
                hint,
            );
            Err(match sized_by {
                Some(name) => why.about(SubjectKind::Flag, name),
                None => why,
            })
        };
        let or_spill = if given.spills {
            ""
        } else {
            ", or add --spill DIR to keep what the compact set cannot hold in host memory and files"
        };
        if set > max {
            return past(
                format!("--compact {0}: a compact set of {0} buckets", self.buckets),
                set,
                format!("lower --compact to at most {} buckets{or_spill}", max / 64),
                Some("--compact"),
            );
        }
        if level > max {
            let (sized_by, hint) = match given {
                Given { slots: true, .. } => (
                    Some("--slots"),
                    format!("lower --slots to at most {}", max / 8),
                ),
                Given { frontier: true, .. } => (
                    Some("--frontier"),
                    "lower --frontier, or pass a smaller --slots".into(),
                ),
                Given { .. } => (None, format!("pass --slots {} or less", max / 8)),
            };
            return past(
                format!("a level table of 2^{} slots", self.level_slots_log2),
                level,
                hint,
                sized_by,
            );
        }
        if candidates > max {
            return past(
                format!(
                    "--frontier {0}: a candidate buffer of {0} states",
                    self.candidates
                ),
                candidates,
                format!("lower --frontier to at most {}", max / state),
                given.frontier.then_some("--frontier"),
            );
        }
        let need = self.device_bytes(words);
        let working_set = gpu.working_set;
        if need > working_set {
            let rest = need - set;
            let hint = if rest < working_set {
                format!(
                    "lower --compact to at most {} buckets{or_spill}, or lower --frontier or --slots",
                    (working_set - rest) / 64
                )
            } else {
                "lower --frontier or --slots".into()
            };
            return Err(Blocker::new(
                Kind::Capacity,
                format!(
                    "the compact set ({} MiB), level table ({} MiB) and candidate and frontier buffers ({} MiB) take {} MiB, more than the {} MiB working set Metal recommends for {device}",
                    mib(set),
                    mib(level),
                    mib(rest - level),
                    mib(need),
                    mib(working_set)
                ),
                hint,
            ));
        }
        Ok(())
    }
}

/// The options that size a compact search's buffers, as the check gave them
#[derive(Clone, Copy)]
struct Given {
    slots: bool,
    frontier: bool,
    spills: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn count(n: u64) -> Option<NonZeroU64> {
        NonZeroU64::new(n)
    }

    /// An M4 Pro's limits: 28 GiB a buffer, a 36 GiB working set
    fn m4_pro() -> MetalLimits {
        MetalLimits {
            max_buffer: 28 << 30,
            working_set: 36 << 30,
            device: "Apple M4 Pro".into(),
        }
    }

    fn compact(buckets: u64, level_slots: Option<u64>, frontier: Option<u64>) -> SearchOptions {
        SearchOptions {
            visited: Visited::Compact {
                buckets: BucketCount::try_from(buckets).unwrap(),
                level_slots: level_slots.and_then(NonZeroU64::new),
                spill: None,
            },
            frontier: frontier.and_then(NonZeroU64::new),
            ..SearchOptions::default()
        }
    }

    fn table(slots: Option<u64>, frontier: Option<u64>, bitmap: bool) -> SearchOptions {
        SearchOptions {
            visited: Visited::Table {
                slots: slots.and_then(NonZeroU64::new),
                bitmap,
            },
            frontier: frontier.and_then(NonZeroU64::new),
            ..SearchOptions::default()
        }
    }

    fn sized(options: &SearchOptions, words: usize) -> MetalCompact {
        match options.metal(words, &m4_pro()).unwrap() {
            MetalSizes::Compact(sizes) => sizes,
            MetalSizes::Table { .. } => panic!("a compact search"),
        }
    }

    fn subject(b: &Blocker) -> Option<&str> {
        b.subject.as_ref().map(|s| s.name.as_str())
    }

    /// Each buffer past one Metal buffer names the flag that sized it, and a sum past the
    /// working set names none, since every flag adds to it
    #[test]
    fn compact_sizing_names_the_flag_past_the_gpus_limits() {
        let gpu = m4_pro();
        let past = |options: &SearchOptions, words| {
            let why = options.metal(words, &gpu).unwrap_err();
            assert_eq!(why.kind, Kind::Capacity);
            why
        };
        assert!(
            compact(1 << 24, Some(1 << 26), Some(1 << 24))
                .metal(2, &gpu)
                .is_ok()
        );

        let set = past(&compact(1 << 32, Some(1 << 26), Some(1 << 24)), 2);
        assert_eq!(subject(&set), Some("--compact"));
        assert!(
            set.hint
                .contains("lower --compact to at most 469762048 buckets"),
            "{}",
            set.hint
        );
        assert!(set.hint.contains("--spill DIR"), "{}", set.hint);

        let level = past(&compact(16, Some(1 << 32), Some(1 << 24)), 1);
        assert_eq!(subject(&level), Some("--slots"));
        // without --slots, --frontier sized the level table
        let level = past(&compact(16, None, Some(1 << 30)), 1);
        assert_eq!(subject(&level), Some("--frontier"));

        let candidates = past(&compact(16, Some(1 << 26), Some(1 << 30)), 8);
        assert_eq!(subject(&candidates), Some("--frontier"));
        assert!(
            candidates.reason.contains("candidate buffer"),
            "{}",
            candidates.reason
        );

        // a 16 GiB set and 8 GiB candidate and miss buffers each fit a buffer, but the 37.5
        // GiB they take with the rest do not fit the working set
        let sum = past(&compact(1 << 28, Some(1 << 26), Some(1 << 28)), 4);
        assert_eq!(subject(&sum), None);
        assert!(sum.reason.contains("working set"), "{}", sum.reason);
    }

    /// Without --frontier, a 512-word state takes fewer candidates than 2^24, whose 64 GiB
    /// candidate buffer no Metal buffer holds, and a narrow state keeps 2^24
    #[test]
    fn default_candidates_fit_the_gpu_for_the_state_width() {
        let narrow = sized(&compact(1 << 24, None, None), 2);
        assert_eq!((narrow.candidates, narrow.level_slots_log2), (1 << 24, 26));
        assert_eq!(narrow.chunk, 1 << 21);

        let wide = sized(&compact(1 << 24, None, None), 512);
        assert_eq!(wide.candidates, 1 << 22);
        // 2^24 candidates at 512 words do not fit one buffer
        let full = compact(1 << 24, None, Some(1 << 24));
        assert!(full.metal(512, &m4_pro()).is_err());

        // a fixed --slots table keeps its size as the candidates halve
        let fixed = sized(&compact(1 << 24, Some(1 << 20), None), 512);
        assert_eq!(fixed.level_slots_log2, 20);

        // a compact set that alone fills the working set leaves the check to name it
        let why = compact(1 << 32, None, None)
            .metal(2, &m4_pro())
            .unwrap_err();
        assert_eq!(subject(&why), Some("--compact"));
    }

    /// The count limits hold whatever memory the GPU has
    #[test]
    fn frontier_past_the_kernels_counts_is_refused() {
        let gpu = MetalLimits {
            max_buffer: u64::MAX,
            working_set: u64::MAX,
            device: "a large GPU".into(),
        };
        for (fits, past) in [
            (
                table(None, Some(METAL_FRONTIER), true),
                table(None, Some(METAL_FRONTIER + 1), true),
            ),
            (
                compact(16, Some(1 << 18), Some(METAL_CANDIDATES)),
                compact(16, Some(1 << 18), Some(METAL_CANDIDATES + 1)),
            ),
        ] {
            assert!(fits.metal(1, &gpu).is_ok());
            let why = past.metal(1, &gpu).unwrap_err();
            assert_eq!(subject(&why), Some("--frontier"));
            assert_eq!(why.kind, Kind::Capacity);
        }
    }

    /// A Metal table takes the power of two at or above --slots, and only the sizes the check
    /// leaves out grow
    #[test]
    fn a_metal_table_rounds_its_slots_up() {
        let gpu = m4_pro();
        for (slots, log2) in [(1, 18), (1 << 18, 18), ((1 << 18) + 1, 19), (1 << 32, 32)] {
            assert_eq!(
                table(Some(slots), Some(100), true).metal(1, &gpu).unwrap(),
                MetalSizes::Table {
                    slots_log2: log2,
                    max_slots_log2: log2,
                    frontier: 100,
                    max_frontier: 100,
                    bitmap: false,
                }
            );
        }
        for bitmap in [true, false] {
            assert_eq!(
                table(None, None, bitmap).metal(1, &gpu).unwrap(),
                MetalSizes::Table {
                    slots_log2: 18,
                    max_slots_log2: 32,
                    frontier: 1 << 16,
                    max_frontier: METAL_FRONTIER,
                    bitmap,
                }
            );
        }
    }

    /// CUDA takes each size as given, and its buffers beside a compact set never grow
    #[test]
    fn cuda_takes_the_sizes_as_given() {
        let (given, tier) = table(Some(1000), Some(100), true).cuda(0, true).unwrap();
        assert_eq!((given.slots, given.max_slots), (1000, 1000));
        assert_eq!((given.frontier, given.max_frontier), (100, 100));
        assert!(!given.fit_frontier && !given.dense && given.deadlock);
        assert!(tier.is_none());

        let (grows, _) = table(None, None, true).cuda(0, false).unwrap();
        assert_eq!((grows.slots, grows.max_slots), (1 << 18, cuda::MAX_SLOTS));
        assert_eq!(
            (grows.frontier, grows.max_frontier),
            (1 << 16, u32::MAX.into())
        );
        assert!(grows.fit_frontier && grows.dense && !grows.deadlock);
        assert!(!table(None, None, false).cuda(0, false).unwrap().0.dense);

        let mut options = compact(1024, None, None);
        let (set, tier) = options.cuda(0, true).unwrap();
        let tier = tier.expect("a compact set");
        assert_eq!(tier.buckets, 1024);
        assert_eq!((set.slots, set.max_slots), (1 << 27, 1 << 27));
        assert_eq!((set.frontier, set.max_frontier), (1 << 24, 1 << 24));
        assert!(set.fit_frontier && tier.spill.is_none());

        options.threads = NonZeroUsize::new(3).unwrap();
        options.visited = Visited::Compact {
            buckets: BucketCount::try_from(1024).unwrap(),
            level_slots: count(2000),
            spill: Some(Spill {
                dir: "runs".into(),
                ram: Some(7),
            }),
        };
        let (spills, tier) = options.cuda(0, true).unwrap();
        assert_eq!((spills.slots, spills.max_slots), (2000, 2000));
        let tier = tier.and_then(|tier| tier.spill).unwrap();
        assert_eq!(tier.threads, 3);
        assert_eq!((tier.dir, tier.ram), (PathBuf::from("runs"), 7));
    }

    /// A full buffer names the option that sized it, and nothing where the search sized it
    #[test]
    fn a_full_buffer_names_the_option_that_sizes_it() {
        let fixed = table(Some(1000), Some(100), true);
        let grows = table(None, None, true);
        let set = compact(1024, None, None);
        for (options, kind, want) in [
            (&fixed, CapacityKind::TableFull, Some("--slots")),
            (&fixed, CapacityKind::FrontierFull, Some("--frontier")),
            (&grows, CapacityKind::TableFull, None),
            (&grows, CapacityKind::FrontierFull, None),
            (&set, CapacityKind::TableFull, Some("--slots")),
            (&set, CapacityKind::CandidateOverflow, Some("--frontier")),
            (&set, CapacityKind::CompactSetFull, Some("--compact")),
        ] {
            let why = options.full(kind, Holds::Keys);
            assert_eq!(subject(&why), want, "{kind:?}");
            assert_eq!(why.kind, Kind::Capacity);
            assert_eq!(
                why.reason,
                format!("GPU search reached its {} capacity limit", kind.as_wire())
            );
        }
    }

    /// Advice for less memory names only options the run takes: no --compact where a VIEW or the
    /// PROPERTIES refuse it, and the count of walks for walks
    #[test]
    fn a_memory_hint_names_options_the_run_takes() {
        let compact_set = "add --compact to keep the visited set in less memory";
        let fixed = table(Some(1000), Some(100), true);
        let grows = table(None, None, true);
        for (options, holds, subject_is, hint) in [
            (
                &fixed,
                Holds::Keys,
                None,
                format!(
                    "lower --slots or --frontier, {compact_set}, or run with --cpu and without --frontier"
                ),
            ),
            (
                &grows,
                Holds::Keys,
                None,
                format!("{compact_set}, or run with --cpu"),
            ),
            (
                &fixed,
                Holds::Whole,
                None,
                "lower --slots or --frontier, or run with --cpu and without --frontier".into(),
            ),
            (&grows, Holds::Whole, None, "run with --cpu".into()),
            (
                &grows,
                Holds::Walks,
                Some("--num-traces"),
                "lower --num-traces, which bounds the walks the GPU holds at once, or run with \
                 --cpu"
                    .into(),
            ),
        ] {
            let why = options.unallocated("no room".into(), holds);
            assert_eq!(why.hint, hint, "{holds:?}");
            assert_eq!(subject(&why), subject_is, "{holds:?}");
            assert_eq!((why.kind, why.reason.as_str()), (Kind::Capacity, "no room"));
        }
        for (options, holds, offered) in [
            (&fixed, Holds::Keys, true),
            (&fixed, Holds::Whole, false),
            (&grows, Holds::Keys, true),
            (&grows, Holds::Whole, false),
        ] {
            let why = options.full(CapacityKind::TableFull, holds);
            assert_eq!(why.hint.contains("--compact"), offered, "{holds:?}");
        }
    }
}
