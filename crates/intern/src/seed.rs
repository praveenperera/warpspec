//! A compiled model's seed, and the arenas its runs open from it
//!
//! Three owners keep what outlives a run apart from what ends with it:
//! - [`SeedImage`] is immutable and shared. It holds the seed's steps and names and the table
//!   layout, which together fix what every constant id in the compiled code means
//! - [`Model`] is one run's lease of an image. It owns the run's arena, replays the seed into it
//!   on first use or [restores](Model::install) a checkpoint, and frees it when dropped
//! - [`InternArena`] is what the run's threads intern into
//!
//! A checkpoint crosses from one run to another only through [`Model::checkpoint`], which
//! refuses an arena that cannot stand for the image, and [`Model::install`], which refuses a
//! snapshot of another image before it replays anything

use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use crate::arena::{ArenaConfig, InternArena, Occupancy};
use crate::error::{Rt, RtError, Unanswered};
use crate::gm::{note_fatal, seed_stream};
use crate::snapshot::{RestoreError, SeedIdentity, Snapshot};

/// The seed and table layout that give meaning to every constant id in compiled code
///
/// Cloning shares the image. Every [`Model`] opened from one image names the seed's values by
/// the same ids
#[derive(Clone)]
pub struct SeedImage(Arc<Image>);

struct Image {
    seed: Arc<SeedIdentity>,
    config: ArenaConfig,
    opened: AtomicU64,
    released: AtomicU64,
}

/// How many runs have leased a seed image
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leases {
    pub opened: u64,
    pub released: u64,
}

impl Leases {
    /// The runs that still hold an arena, or may seed one
    pub fn outstanding(self) -> u64 {
        self.opened.saturating_sub(self.released)
    }
}

/// What a snapshot disagrees with a seed image about
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeedMismatch {
    /// The snapshot is of an arena no compiled model seeded
    Unseeded,
    /// The tables are sharded differently or hold a different number of values
    Layout {
        expected: ArenaConfig,
        found: ArenaConfig,
    },
    /// TLC's names are ranked differently, so sets and records sort differently
    NameOrder,
    /// The seed's steps or strings differ, so constant ids name other values
    Steps,
}

impl fmt::Display for SeedMismatch {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Unseeded => f.write_str("the arena was not seeded by a compiled model"),
            Self::Layout { expected, found } => {
                write!(f, "the arena's layout is {found:?}, not {expected:?}")
            }
            Self::NameOrder => f.write_str("the arena ranks names in another order"),
            Self::Steps => f.write_str("the arena was seeded with other constants"),
        }
    }
}

/// Why a run's arena cannot be checkpointed
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckpointError {
    /// The seed did not replay, so the arena holds no constants
    Seed(RtError),
    /// An operation got neither a value nor TLC's error, so the run has no verdict to resume
    Unanswered(Unanswered),
    /// The arena does not extend the image the run leased
    Mismatch(SeedMismatch),
}

impl fmt::Display for CheckpointError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Seed(e) => write!(f, "cannot seed the model's arena: {e}"),
            Self::Unanswered(e) => e.fmt(f),
            Self::Mismatch(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for CheckpointError {}

impl SeedImage {
    /// The image of `steps` and `strs` ([`crate::gm::encode_seed`]), names ranked as `order`
    /// lists them
    pub fn new(
        order: Vec<String>,
        steps: Vec<u32>,
        strs: Vec<String>,
        config: ArenaConfig,
    ) -> Self {
        Self(Arc::new(Image {
            seed: Arc::new(SeedIdentity { order, steps, strs }),
            config,
            opened: AtomicU64::new(0),
            released: AtomicU64::new(0),
        }))
    }

    /// Lease the image for a run, whose arena is seeded on first use
    pub fn open(&self) -> Model {
        self.0.opened.fetch_add(1, Ordering::Relaxed);
        Model {
            image: self.clone(),
            run: OnceLock::new(),
        }
    }

    /// The runs opened from this image and those that have ended
    pub fn leases(&self) -> Leases {
        // a run is opened before it is released, so reading releases first never finds more
        let released = self.0.released.load(Ordering::Acquire);
        Leases {
            opened: self.0.opened.load(Ordering::Acquire),
            released,
        }
    }

    /// Whether `snap` was taken of a run of this image, told without replaying the seed.
    /// [`Model::install`] also compares the seeded entries
    pub fn check(&self, snap: &Snapshot) -> Result<(), SeedMismatch> {
        let Some(seed) = snap.seed() else {
            return Err(SeedMismatch::Unseeded);
        };
        let expected = self.0.config.effective();
        if snap.config != expected {
            return Err(SeedMismatch::Layout {
                expected,
                found: snap.config,
            });
        }
        if seed.order != self.0.seed.order {
            return Err(SeedMismatch::NameOrder);
        }
        if seed.steps != self.0.seed.steps || seed.strs != self.0.seed.strs {
            return Err(SeedMismatch::Steps);
        }
        Ok(())
    }

    fn replay(&self) -> Rt<InternArena> {
        let seed = &self.0.seed;
        let mut a = InternArena::try_with_config(self.0.config)?.with_order(seed.order());
        let strs: Vec<_> = seed.strs.iter().map(String::as_str).collect();
        seed_stream(&a, &seed.steps, &strs)?;
        a.seed = Some(Arc::clone(seed));
        Ok(a)
    }
}

/// An arena a run has published, with what its seed came to
struct Run {
    arena: InternArena,
    /// What the arena held before the run interned anything, or why the seed did not replay
    seeded: Result<Occupancy, RtError>,
}

impl Run {
    fn of(arena: InternArena) -> Self {
        let seeded = Ok(arena.occupancy());
        Self { arena, seeded }
    }
}

/// What a run's arena holds, and what of it the run added
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunOccupancy {
    /// The seed's values alone, or the checkpoint's where the run restored one
    pub start: Occupancy,
    pub now: Occupancy,
}

/// One run's lease of a [`SeedImage`], and the arena it interns into
///
/// The arena lives as long as the lease, so a handle read through [`InternArena::bind`] cannot
/// outlive the run it came from
pub struct Model {
    image: SeedImage,
    run: OnceLock<Run>,
}

impl Drop for Model {
    fn drop(&mut self) {
        self.image.0.released.fetch_add(1, Ordering::Release);
    }
}

impl Model {
    /// A run of an image nothing else shares
    pub fn new(
        order: Vec<String>,
        steps: Vec<u32>,
        strs: Vec<String>,
        config: ArenaConfig,
    ) -> Self {
        SeedImage::new(order, steps, strs, config).open()
    }

    /// The image the run was opened from
    pub fn image(&self) -> &SeedImage {
        &self.image
    }

    fn run(&self) -> &Run {
        self.run.get_or_init(|| match self.image.replay() {
            Ok(arena) => Run::of(arena),
            Err(e) => {
                // the compiled ABI requires an arena reference even on failure. With no
                // slots and no built-ins this arena can neither resolve nor produce an id
                let arena = InternArena::empty(ArenaConfig {
                    shard_bits: 0,
                    shard_capacity: 0,
                });
                note_fatal(&arena, e.clone());
                Run {
                    arena,
                    seeded: Err(e),
                }
            }
        })
    }

    /// Seed once, never publishing a partially replayed arena
    #[inline]
    pub fn get(&self) -> &InternArena {
        &self.run().arena
    }

    /// Restore only an extension of the freshly seeded tables, before the first use
    pub fn install(&self, bytes: &[u8]) -> Result<(), RestoreError> {
        if self.run.get().is_some() {
            return Err(RestoreError::InUse);
        }
        let snap = Snapshot::from_bytes(bytes).map_err(RestoreError::Invalid)?;
        self.image
            .check(&snap)
            .map_err(|_| RestoreError::IdentityMismatch)?;
        let fresh = self.image.replay().map_err(RestoreError::Seed)?;
        if !snap.extends(&fresh.export_arena()) {
            return Err(RestoreError::IdentityMismatch);
        }
        let arena = InternArena::import_arena(&snap, fresh.order).map_err(RestoreError::Invalid)?;
        self.run
            .set(Run::of(arena))
            .map_err(|_| RestoreError::InUse)
    }

    /// The first operation the arena could not answer, if any
    pub fn unanswered(&self) -> Option<&Unanswered> {
        self.run.get()?.arena.unanswered()
    }

    /// A snapshot another run of the image can [install](Self::install), refused where the
    /// arena never held the seed or could not answer an operation
    pub fn checkpoint(&self) -> Result<Snapshot, CheckpointError> {
        let run = self.run();
        if let Err(e) = &run.seeded {
            return Err(CheckpointError::Seed(e.clone()));
        }
        let snap = run.arena.export_arena();
        self.image.check(&snap).map_err(CheckpointError::Mismatch)?;
        // read last: an operation that failed while the tables were copied may have left a
        // value out of them
        match run.arena.unanswered() {
            Some(why) => Err(CheckpointError::Unanswered(why.clone())),
            None => Ok(snap),
        }
    }

    /// The arena's contents as they are, checked only by whoever installs them
    pub fn export(&self) -> Vec<u8> {
        self.get().export_arena().to_bytes()
    }

    /// What the run's arena holds, or none where no arena is published or its seed failed
    pub fn occupancy(&self) -> Option<RunOccupancy> {
        let run = self.run.get()?;
        Some(RunOccupancy {
            start: *run.seeded.as_ref().ok()?,
            now: run.arena.occupancy(),
        })
    }
}
