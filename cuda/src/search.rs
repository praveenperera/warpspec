//! The breadth-first search on the GPU: the host side of cu/bfs.cuh, with the same buffers,
//! counters and stops as the per-spec CUDA runner (host/src/generated.rs `bfs_of` and
//! `compact_of`, host/src/spill/gpu.rs), driven through the CUDA driver API with the model's
//! facts from its metadata instead of its Rust code
//!
//! Three searches share the kernels: the plain one keeps every fingerprint in one table;
//! `--compact` keeps the visited set in the compact set (store/src/cset.rs) and uses the table
//! only within a level; `--spill` adds the spill tier (store/src/spill.rs) behind the compact set
//!
//! The plain search queues [`Options::batch`] levels at a time with no round trip between
//! them: each level's expand reads its size from the control words that `ws_step` writes
//! after the level before ([`warpspec_ptx::abi`]). Between batches the host grows what fills,
//! as the Metal search does: a table past half full, or one that filled mid-level, which
//! then runs again, moves to a larger one through `ws_rehash`; frontiers a level reaches a
//! quarter of grow in place; and a frontier that overflowed restarts the search with larger
//! ones

use std::path::PathBuf;
use std::time::Instant;

use serde_json::{Value, json};

use warpspec_ptx::abi::{
    CTL_DEPTH, CTL_N, CTL_SNAP, CTL_STOPPED, CTL_WIDEST, CTL_WORDS, FLAG_DEADLOCK, FLAG_DEFER_INV,
    STOP_DONE, STOP_PAUSE,
};

use crate::compile::Kernels;
use crate::cset;
use crate::driver::{Arg, Buffer, Device, Driver, DriverError, Function, Image};
use crate::{Model, Stop};
use warpspec_lir::meta::{InitCutoff, ViewMode};

/// Threads a block
const BLOCK: u32 = 256;
/// Blocks a multiprocessor gets in a launch whose size the host does not know, which its
/// threads cover grid-stride: twice what a multiprocessor holds at once at 256 threads, so a
/// block that finishes early makes room for another
const BLOCKS_PER_SM: u32 = 16;
/// Levels the plain search queues between two reads of its control words by default
pub const BATCH: u32 = 16;

/// The error bits the kernels set, as kernels/src/lib.rs numbers them
pub const ERR_INVARIANT: u64 = 1;
pub const ERR_FRONTIER_FULL: u64 = 2;
pub const ERR_ENCODING: u64 = 4;
pub const ERR_TABLE_FULL: u64 = 8;
pub const ERR_DEADLOCK: u64 = 16;
pub const ERR_SET_FULL: u64 = 32;

/// How to search, from the check's flags
#[derive(Clone, Debug)]
pub struct Options {
    /// The CUDA device to search on, numbered as the driver numbers them after
    /// CUDA_VISIBLE_DEVICES
    pub device: usize,
    /// Fingerprint table slots: the visited set, or with `compact` the level's table. The
    /// plain search's first table when `max_slots` is larger
    pub slots: u64,
    /// The most slots the plain search's table grows to; equal to `slots`, a fixed table
    pub max_slots: u64,
    /// States a frontier buffer holds, the plain search's first when `max_frontier` is
    /// larger
    pub frontier: u64,
    /// The most states the plain search's frontiers grow to; equal to `frontier`, fixed
    pub max_frontier: u64,
    /// Levels the plain search queues between reads of its control words
    pub batch: u32,
    /// Report a state with no successor as a deadlock: the cfg's CHECK_DEADLOCK, unless
    /// `--no-deadlock` turns it off
    pub deadlock: bool,
    /// Whether `--frontier` left the frontier free, so the search starts it no larger than
    /// two frontiers of the model's states fit in the device's memory beside the table
    /// (`ModelMeta::default_frontier`)
    pub fit_frontier: bool,
    /// Buckets of the compact visited set
    pub compact: Option<u64>,
    /// The spill tier behind the compact set
    pub spill: Option<SpillConfig>,
    /// Host threads the spill tier sorts and decodes with
    pub threads: usize,
    /// Per-level timings on stderr and in the report
    pub levels: bool,
    /// Called as each level starts with the depth, the states generated and distinct so far,
    /// and the states the level expands, for the live progress a long run shows; the plain
    /// search calls it once a batch, for the level the next batch starts with
    pub progress: Option<Progress>,
}

/// A live progress hook: `(depth, generated, distinct, queue)`
pub type Progress = fn(u64, u64, u64, u64);

/// `--spill` and the host memory it may fill before it writes files
#[derive(Clone, Debug)]
pub struct SpillConfig {
    pub dir: PathBuf,
    pub ram: u64,
}

/// What a finished search counted, as TLC counts it
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    pub init: u64,
    pub gen_all: u64,
    pub gen_in: u64,
    pub distinct: u64,
    pub depth: u64,
    pub widest: u64,
}

/// A search that ran: its counts, or the error bits it stopped on
#[derive(Clone, Debug)]
pub struct Searched {
    pub totals: Totals,
    /// Why the search stopped early, if it did
    pub stop: Option<Stop>,
    /// The GPU's name
    pub device: String,
    /// Seconds loading the kernels and allocating
    pub setup_s: f64,
    /// Seconds searching
    pub seconds: f64,
    /// The search's own report: levels, compact set and spill tier
    pub extra: Value,
}

/// Why a search did not run to a verdict
#[derive(Debug)]
pub enum SearchError {
    /// No driver or device to run on
    Device(String),
    /// The driver would not load the kernels, as for a CUBIN of another architecture
    Load(String),
    /// The buffers the options ask for do not fit the GPU
    Capacity(String),
    /// The search stopped with a message in the runner's words, such as
    /// `frontier overflow: ...`, or the driver failed mid-search
    Stopped(String),
}

impl std::fmt::Display for SearchError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Device(m) | Self::Load(m) | Self::Capacity(m) | Self::Stopped(m) => {
                write!(f, "{m}")
            }
        }
    }
}

impl std::error::Error for SearchError {}

impl From<DriverError> for SearchError {
    fn from(e: DriverError) -> Self {
        if e.is_out_of_memory() {
            Self::Capacity(format!("the GPU has too little memory for the search: {e}"))
        } else {
            Self::Stopped(format!("CUDA: {e}"))
        }
    }
}

pub(crate) type R<T> = Result<T, SearchError>;

/// The kernels of one loaded model
struct Fns {
    seed: Function,
    expand: Function,
    step: Function,
    rehash: Function,
    check: Function,
    filter: Function,
    vinsert: Function,
    fingerprints: Function,
    tr_eval: Function,
}

/// One device and the model's kernels on it
pub(crate) struct Gpu {
    pub(crate) dev: Device,
    fns: Fns,
    /// Words a state
    w: usize,
    /// The level kernels' flags ([`FLAG_DEADLOCK`])
    flags: u64,
    /// Blocks of a grid-stride launch that fill the device
    wide: u32,
}

/// Refuses a launch through a buffer smaller than the kernel reads or writes, which
/// `Device::launch` leaves to its caller: each `(buffer, entries, words an entry)`
fn fits(kernel: &str, bufs: &[(&Buffer, u64, usize)]) -> R<()> {
    for &(b, n, words) in bufs {
        let need = usize::try_from(n).ok().and_then(|n| n.checked_mul(words));
        if need.is_none_or(|need| b.len() < need) {
            return Err(SearchError::Stopped(format!(
                "{kernel}: a buffer of {} words is too small for {n} entries of {words} words",
                b.len()
            )));
        }
    }
    Ok(())
}

/// Where a level kernel checks its new states' invariants
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Defer {
    /// As it inserts them: the plain search, whose table is the visited set
    No,
    /// Later, through [`Gpu::check`], once the visited set has dropped the states it holds:
    /// the compact and spill searches, whose level table forgets earlier levels. Under a
    /// SYMMETRY a state whose orbit was visited may break an invariant the visited member
    /// holds, and TLC never checks it
    Invariants,
}

impl Defer {
    fn flag(self) -> u64 {
        match self {
            Defer::No => 0,
            Defer::Invariants => FLAG_DEFER_INV,
        }
    }
}

fn grid(n: u64) -> u32 {
    n.div_ceil(u64::from(BLOCK)).clamp(1, u64::from(u32::MAX)) as u32
}

impl Gpu {
    fn open(kernels: &Kernels, opts: &Options) -> R<Self> {
        let drv = Driver::load().map_err(|e| SearchError::Device(e.to_string()))?;
        let dev = drv
            .device(opts.device)
            .map_err(|e| SearchError::Device(e.to_string()))?;
        let image = match (kernels.cubin(), kernels.ptx()) {
            (Some(c), _) => Image::cubin(c),
            (None, Some(p)) => Image::ptx(p),
            (None, None) => return Err(SearchError::Load("no kernels to load".into())),
        }
        .map_err(|e| SearchError::Load(e.to_string()))?;
        let module = dev
            .load_module(image)
            .map_err(|e| SearchError::Load(e.to_string()))?;
        let f = |name: &str| {
            module
                .function(name)
                .map_err(|e| SearchError::Load(e.to_string()))
        };
        // Model::source picks the seed kernel's order from the model's SYMMETRY
        let fns = Fns {
            seed: f("ws_seed")?,
            expand: f("ws_expand")?,
            step: f("ws_step")?,
            rehash: f("ws_rehash")?,
            check: f("ws_check")?,
            filter: f("ws_filter")?,
            vinsert: f("ws_vinsert")?,
            fingerprints: f("ws_fingerprints")?,
            tr_eval: f("ws_tr_eval")?,
        };
        let sms = u32::try_from(dev.multiprocessors()).unwrap_or(1).max(1);
        // the functions keep the module loaded
        Ok(Self {
            dev,
            fns,
            w: kernels.model().meta.words,
            flags: if opts.deadlock { FLAG_DEADLOCK } else { 0 },
            wide: sms.saturating_mul(BLOCKS_PER_SM),
        })
    }

    /// Evaluates `fingerprint` and `invariants_hold` on each state of `init` via `ws_tr_eval`
    pub(crate) fn eval_init(&self, init: &[u64]) -> R<(Vec<u64>, Vec<u32>)> {
        let n = init.len() / self.w.max(1);
        if n == 0 {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut cur = self.alloc(n as u64, self.w)?;
        cur.upload(init)?;
        let fp = self.alloc(n as u64, 1)?;
        let code = self.alloc(n.div_ceil(2) as u64, 1)?;
        // SAFETY: ws_tr_eval(cur, n, fp, code), all 8 bytes; buffers match `n`
        unsafe {
            self.dev.launch(
                &self.fns.tr_eval,
                grid(n as u64),
                BLOCK,
                &[
                    Arg::Buf(&cur),
                    Arg::U64(n as u64),
                    Arg::Buf(&fp),
                    Arg::Buf(&code),
                ],
            )
        }?;
        self.dev.synchronize()?;
        let fps = fp.download_prefix(n)?;
        let raw = code.download_prefix(n.div_ceil(2))?;
        let codes = raw
            .iter()
            .flat_map(|&w| [w as u32, (w >> 32) as u32])
            .take(n)
            .collect();
        Ok((fps, codes))
    }

    pub(crate) fn alloc(&self, n: u64, words: usize) -> R<Buffer> {
        let len = usize::try_from(n)
            .ok()
            .and_then(|n| n.checked_mul(words))
            .filter(|len| len.checked_mul(8).is_some())
            .ok_or_else(|| {
                SearchError::Capacity(format!(
                    "buffer of {n} entries of {words} words doesn't fit in memory"
                ))
            })?;
        Ok(self.dev.alloc(len)?)
    }

    /// Launches a seed or expand kernel: `cur`'s `n` states into `next` through `table`. With
    /// control words `ctl` the level's size is theirs, at most `n`, and the launch is the
    /// device-filling grid-stride one, as its host does not know the size. Under `defer` the
    /// new states' invariants are left to [`Gpu::check`]
    // one argument per kernel parameter, so a call reads as the kernel's signature
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn expand(
        &self,
        seed: bool,
        cur: &Buffer,
        n: u64,
        next: &Buffer,
        next_len: &Buffer,
        next_cap: u64,
        table: &Buffer,
        slots: u64,
        stats: &Buffer,
        ctl: Option<&Buffer>,
        defer: Defer,
    ) -> R<()> {
        let f = if seed {
            &self.fns.seed
        } else {
            &self.fns.expand
        };
        let w = self.w;
        fits(
            f.name(),
            &[
                (cur, n, w),
                (next, next_cap, w),
                (next_len, 1, 1),
                (table, slots, 1),
                (stats, 5, 1),
            ],
        )?;
        if let Some(c) = ctl {
            fits(f.name(), &[(c, CTL_WORDS as u64, 1)])?;
        }
        let blocks = match ctl {
            Some(_) => grid(n).min(self.wide),
            None => grid(n),
        };
        // SAFETY: the arguments follow the kernel's parameters in cu/bfs.cuh, all 8 bytes, and
        // fits checked every buffer against the counts the kernel indexes it by; the control
        // words, which the step keeps at or below the frontier's capacity `n`, or 0 for none
        Ok(unsafe {
            self.dev.launch(
                f,
                blocks,
                BLOCK,
                &[
                    Arg::Buf(cur),
                    Arg::U64(n),
                    Arg::Buf(next),
                    Arg::Buf(next_len),
                    Arg::U64(next_cap),
                    Arg::Buf(table),
                    Arg::U64(slots),
                    Arg::Buf(stats),
                    ctl.map_or(Arg::U64(0), Arg::Buf),
                    Arg::U64(self.flags | defer.flag()),
                ],
            )
        }?)
    }

    /// Launches `ws_step` between two levels, which pauses the search once the table holds
    /// `grow_at` states or a level `front_at`
    fn step(
        &self,
        next_len: &Buffer,
        stats: &Buffer,
        ctl: &Buffer,
        grow_at: u64,
        front_at: u64,
    ) -> R<()> {
        fits(
            "ws_step",
            &[(next_len, 1, 1), (stats, 5, 1), (ctl, CTL_WORDS as u64, 1)],
        )?;
        // SAFETY: as in expand; the step reads and writes only the words checked
        Ok(unsafe {
            self.dev.launch(
                &self.fns.step,
                1,
                1,
                &[
                    Arg::Buf(next_len),
                    Arg::Buf(stats),
                    Arg::Buf(ctl),
                    Arg::U64(grow_at),
                    Arg::U64(front_at),
                ],
            )
        }?)
    }

    /// Launches `ws_check`: the invariants of `states`' `n` new states into `stats`' error
    /// bits and first failed invariant
    pub(crate) fn check(&self, states: &Buffer, n: u64, stats: &Buffer) -> R<()> {
        if n == 0 {
            return Ok(());
        }
        fits("ws_check", &[(states, n, self.w), (stats, 5, 1)])?;
        // SAFETY: as in expand
        Ok(unsafe {
            self.dev.launch(
                &self.fns.check,
                grid(n).min(self.wide),
                BLOCK,
                &[Arg::Buf(states), Arg::U64(n), Arg::Buf(stats)],
            )
        }?)
    }

    /// Launches `ws_rehash`: every fingerprint of the `old_cap`-slot table `old` into the
    /// `cap`-slot `table`, counted in `stats`
    fn rehash(
        &self,
        old: &Buffer,
        old_cap: u64,
        table: &Buffer,
        cap: u64,
        stats: &Buffer,
    ) -> R<()> {
        fits(
            "ws_rehash",
            &[(old, old_cap, 1), (table, cap, 1), (stats, 4, 1)],
        )?;
        // SAFETY: as in expand
        Ok(unsafe {
            self.dev.launch(
                &self.fns.rehash,
                grid(old_cap).min(self.wide),
                BLOCK,
                &[
                    Arg::Buf(old),
                    Arg::U64(old_cap),
                    Arg::Buf(table),
                    Arg::U64(cap),
                    Arg::Buf(stats),
                ],
            )
        }?)
    }

    /// Launches the filter: each of `cand`'s `n` candidates the compact set lacks into `next`
    // one argument per kernel parameter, as for expand
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn filter(
        &self,
        cand: &Buffer,
        n: u64,
        next: &Buffer,
        next_len: &Buffer,
        next_cap: u64,
        set: &Buffer,
        nb: u64,
        fstats: &Buffer,
    ) -> R<()> {
        let w = self.w;
        fits(
            "ws_filter",
            &[
                (cand, n, w),
                (next, next_cap, w),
                (next_len, 1, 1),
                (set, nb, cset::WORDS),
                (fstats, 4, 1),
            ],
        )?;
        // SAFETY: as in expand
        Ok(unsafe {
            self.dev.launch(
                &self.fns.filter,
                grid(n),
                BLOCK,
                &[
                    Arg::Buf(cand),
                    Arg::U64(n),
                    Arg::Buf(next),
                    Arg::Buf(next_len),
                    Arg::U64(next_cap),
                    Arg::Buf(set),
                    Arg::U64(nb),
                    Arg::Buf(fstats),
                ],
            )
        }?)
    }

    pub(crate) fn vinsert(
        &self,
        cur: &Buffer,
        n: u64,
        set: &Buffer,
        nb: u64,
        fstats: &Buffer,
    ) -> R<()> {
        fits(
            "ws_vinsert",
            &[(cur, n, self.w), (set, nb, cset::WORDS), (fstats, 4, 1)],
        )?;
        // SAFETY: as in expand
        Ok(unsafe {
            self.dev.launch(
                &self.fns.vinsert,
                grid(n),
                BLOCK,
                &[
                    Arg::Buf(cur),
                    Arg::U64(n),
                    Arg::Buf(set),
                    Arg::U64(nb),
                    Arg::Buf(fstats),
                ],
            )
        }?)
    }

    /// The fingerprints of `states`' `n` states into `out`
    pub(crate) fn fingerprints(&self, states: &Buffer, n: u64, out: &Buffer) -> R<()> {
        fits("ws_fingerprints", &[(states, n, self.w), (out, n, 1)])?;
        // SAFETY: as in expand
        Ok(unsafe {
            self.dev.launch(
                &self.fns.fingerprints,
                grid(n),
                BLOCK,
                &[Arg::Buf(states), Arg::U64(n), Arg::Buf(out)],
            )
        }?)
    }
}

/// The `invariants_hold` code in stats[4], which the kernels keep as the most of
/// `u32::MAX - code`, so that zero means none and the lowest code wins
pub(crate) fn inv_code(key: u64) -> u32 {
    if key == 0 { 0 } else { u32::MAX - key as u32 }
}

/// The seed level's error bits and stats[4] key for what Init's pruned states fail, which no
/// kernel sees: TLC checks them with Init's kept states, so a failure stops the search after
/// level 0 as a kept initial state's would
pub(crate) fn init_pruned_stats(m: &crate::ModelMeta) -> [u64; 2] {
    let stop = m.pruned.codes().map(|c| c.init_failure());
    match stop {
        Some(s) if s.err != 0 => [
            s.err,
            if s.inv == 0 {
                0
            } else {
                u64::from(u32::MAX - s.inv)
            },
        ],
        _ => [0, 0],
    }
}

/// The models whose kernels check what TLC checks: one lowered without its checks on pruned
/// states would pass a state TLC fails
pub(crate) fn checks_pruned(m: &crate::ModelMeta) -> R<()> {
    if matches!(m.pruned, warpspec_lir::meta::Pruned::Skipped) {
        return Err(SearchError::Load(
            "the model's kernels skip the checks TLC makes on the states its CONSTRAINT or ACTION_CONSTRAINT prunes; generate it again with this warpspec".into(),
        ));
    }
    Ok(())
}

/// A stop on `err`, unless it is zero
fn stopped(err: u64, inv: u64) -> Option<Stop> {
    (err != 0).then(|| Stop::new(err, inv_code(inv)))
}

/// Resolves a seed-level stop to the first failing initial state in Init's order (`init_at`),
/// keeping any non-spec capacity bits intact
pub(crate) fn resolve_init_stop(gpu: &Gpu, m: &crate::ModelMeta, stop: Stop) -> R<Stop> {
    if stop.err & (ERR_INVARIANT | ERR_ENCODING) == 0 {
        return Ok(stop);
    }
    let (fps, codes) = gpu.eval_init(&m.init)?;
    if let Some(first) = m.first_init_failure(&codes, Some(&fps)) {
        let other = stop.err & !(ERR_INVARIANT | ERR_ENCODING);
        return Ok(Stop {
            err: other | first.stop.err,
            inv: first.stop.inv,
            init: first.stop.init,
        });
    }
    Ok(stop)
}

/// Searches the model `kernels` were compiled from with them, on CUDA device `opts.device`
pub fn run(kernels: &Kernels, opts: &Options) -> R<Searched> {
    let model = kernels.model();
    if opts.compact.is_some() || opts.spill.is_some() {
        model
            .meta
            .refuse_under_view(ViewMode::Compact)
            .map_err(|why| SearchError::Stopped(why.into()))?;
    }
    if let Some(nb) = opts.compact
        && !(cset::MIN_NB..=1 << 32).contains(&nb)
    {
        return Err(SearchError::Stopped(format!(
            "--compact takes {}..=2^32 buckets",
            cset::MIN_NB
        )));
    }
    if opts.slots == 0 || opts.max_slots < opts.slots || opts.max_slots > MAX_SLOTS {
        return Err(SearchError::Stopped(
            "--slots takes 1..=2^32 slots".to_string(),
        ));
    }
    if opts.frontier == 0 || opts.max_frontier < opts.frontier {
        return Err(SearchError::Stopped(
            "the frontier holds at least one state".to_string(),
        ));
    }
    if kernels.program() != crate::Program::Search {
        return Err(SearchError::Load(
            "the search needs the search kernels, not the simulation's".into(),
        ));
    }
    checks_pruned(&model.meta)?;
    let t_setup = Instant::now();
    let gpu = Gpu::open(kernels, opts)?;
    let device = gpu.dev.name().to_string();
    // the table and the frontiers share the device; half of what the table leaves goes to the
    // frontiers, the rest to the kernels' other buffers
    let budget = (gpu.dev.total_mem() as u64).saturating_sub(opts.slots.saturating_mul(8)) / 2;
    let frontier = if opts.fit_frontier {
        opts.frontier.min(model.meta.default_frontier(budget))
    } else {
        opts.frontier
    };
    let mut searched = match (opts.compact, &opts.spill) {
        (None, None) => plain(model, &gpu, opts, frontier, t_setup, device),
        (Some(nb), None) => compact(model, &gpu, opts, frontier, nb, t_setup, device),
        (Some(nb), Some(cfg)) => {
            crate::spill::run(model, gpu, opts, frontier, (nb, cfg), t_setup, device)
        }
        (None, Some(_)) => Err(SearchError::Stopped(
            "--spill keeps the hot tier of the visited set in the compact set; it needs --compact"
                .into(),
        )),
    }?;
    // the plain search reports the frontier it grew to; the others keep the one they started
    if searched.extra.get("frontier").is_none() {
        searched.extra["frontier"] = json!(frontier);
    }
    Ok(searched)
}

/// Most slots a table holds: the slot of a key is `((fp >> 32) * slots) >> 32`
pub const MAX_SLOTS: u64 = 1 << 32;

/// The slots a growing table of `slots` moves to: fourfold while it is small, since each
/// growth pauses the search, then twofold from 2^26 slots (512 MiB), past which a fourfold
/// table may be far more than the model needs; never past `max`
pub fn grown_slots(slots: u64, max: u64) -> u64 {
    let by = if slots < 1 << 26 { 4 } else { 2 };
    slots.saturating_mul(by).min(max)
}

/// The states a table of `slots` holds before the search pauses to grow it, half its slots,
/// as the Metal search's; none for a table that cannot grow
pub fn grow_at(slots: u64, max: u64) -> u64 {
    if slots < max { slots / 2 } else { u64::MAX }
}

/// The states a frontier of `frontier` takes a level to before the search pauses to grow
/// it, a quarter, so that a level up to four times wider than the last still fits; none
/// for a frontier that cannot grow
pub fn front_at(frontier: u64, max: u64) -> u64 {
    if frontier < max {
        (frontier / 4).max(1)
    } else {
        u64::MAX
    }
}

/// The frontier a growing frontier of `frontier` moves to, fourfold, never past `max`
pub fn grown_frontier(frontier: u64, max: u64) -> u64 {
    frontier.saturating_mul(4).min(max)
}

/// The sizes a growth from `from` to `to` tries, largest first: `to`, then halving it while
/// it is still more than `from`, so a GPU without memory for the whole step still takes a
/// smaller one before the search stops growing
pub fn growth_sizes(from: u64, to: u64) -> impl Iterator<Item = u64> {
    std::iter::successors(Some(to), |&s| Some(s / 2)).take_while(move |&s| s > from)
}

/// The first of `sizes` whose buffers `alloc` finds memory for, with them, or None when none
/// fits; `alloc` answers None for a size the GPU has no memory for
pub fn first_fit<T, E>(
    sizes: impl IntoIterator<Item = u64>,
    mut alloc: impl FnMut(u64) -> Result<Option<T>, E>,
) -> Result<Option<(u64, T)>, E> {
    for size in sizes {
        if let Some(b) = alloc(size)? {
            return Ok(Some((size, b)));
        }
    }
    Ok(None)
}

/// What the plain search does once its control words say it stopped
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// The search is over, with or without an error
    Done,
    /// The step paused before a level: grow the table, the frontiers or both, then go on
    Grow { table: bool, frontier: bool },
    /// The table filled mid-level: grow it and run the level again
    Refill,
    /// A frontier overflowed, losing states the table holds: start over with larger ones
    Restart,
}

/// What the plain search does after stopping with control words `ctl` and stats `st`, its
/// table of `slots` and frontiers of `frontier` able to grow to `max_slots` and
/// `max_frontier`
pub fn next(
    ctl: &[u64],
    st: &[u64],
    (slots, max_slots): (u64, u64),
    (frontier, max_frontier): (u64, u64),
) -> Next {
    let err = st[3];
    if ctl[CTL_STOPPED] == STOP_PAUSE {
        return Next::Grow {
            table: st[2] >= grow_at(slots, max_slots),
            frontier: ctl[CTL_N] >= front_at(frontier, max_frontier),
        };
    }
    let fills = ERR_TABLE_FULL | ERR_FRONTIER_FULL;
    if err & ERR_FRONTIER_FULL != 0 && err & !fills == 0 && frontier < max_frontier {
        Next::Restart
    } else if err & ERR_TABLE_FULL != 0 && err & ERR_FRONTIER_FULL == 0 && slots < max_slots {
        Next::Refill
    } else {
        Next::Done
    }
}

/// The plain search's buffers: two frontiers, level L expanding `front[L % 2]` into
/// `front[(L + 1) % 2]`, the table and the counters
struct Plain<'g> {
    gpu: &'g Gpu,
    front: [Buffer; 2],
    table: Buffer,
    next_len: Buffer,
    /// [generated, generated in model, added, error bits, first failed invariant]
    stats: Buffer,
    ctl: Buffer,
    slots: u64,
    frontier: u64,
    /// How far the table and frontiers may still grow; lowered when the GPU runs out of
    /// memory for a larger one
    max_slots: u64,
    max_frontier: u64,
}

/// A buffer, or None when the GPU has no memory left for it
fn try_alloc(gpu: &Gpu, n: u64, words: usize) -> R<Option<Buffer>> {
    match gpu.alloc(n, words) {
        Ok(b) => Ok(Some(b)),
        Err(SearchError::Capacity(_)) => Ok(None),
        Err(e) => Err(e),
    }
}

impl<'g> Plain<'g> {
    /// A table of `slots` able to grow to `max_slots`, and frontiers of `frontier` able to
    /// grow to `max_frontier`, the first holding Init's states of `m`, with what its pruned
    /// ones fail in the stats
    fn new(
        gpu: &'g Gpu,
        (slots, max_slots): (u64, u64),
        (frontier, max_frontier): (u64, u64),
        m: &crate::ModelMeta,
    ) -> R<Self> {
        let w = gpu.w;
        let mut p = Self {
            gpu,
            front: [gpu.alloc(frontier, w)?, gpu.alloc(frontier, w)?],
            table: gpu.alloc(slots, 1)?,
            next_len: gpu.alloc(1, 1)?,
            stats: gpu.alloc(5, 1)?,
            ctl: gpu.alloc(CTL_WORDS as u64, 1)?,
            slots,
            frontier,
            max_slots,
            max_frontier,
        };
        for b in [&mut p.table, &mut p.next_len, &mut p.stats, &mut p.ctl] {
            b.zero()?;
        }
        p.front[0].upload(&m.init)?;
        p.stats.upload_at(3, &init_pruned_stats(m))?;
        Ok(p)
    }

    /// Queues level `level` and the step after it: the seed's for level 0, of `n_init`
    /// states, and an expand of the size the control words give otherwise
    fn queue(&self, level: u64, n_init: u64) -> R<()> {
        let cur = &self.front[(level % 2) as usize];
        let next = &self.front[((level + 1) % 2) as usize];
        let (seed, n, ctl) = if level == 0 {
            (true, n_init, None)
        } else {
            (false, self.frontier, Some(&self.ctl))
        };
        self.gpu.expand(
            seed,
            cur,
            n,
            next,
            &self.next_len,
            self.frontier,
            &self.table,
            self.slots,
            &self.stats,
            ctl,
            Defer::No,
        )?;
        self.gpu.step(
            &self.next_len,
            &self.stats,
            &self.ctl,
            grow_at(self.slots, self.max_slots),
            front_at(self.frontier, self.max_frontier),
        )
    }

    /// Moves the table to one of `to` slots, or of the most of [`growth_sizes`] the GPU has
    /// memory for beside the old one; false when it has none for any, which stops the table
    /// growing
    fn grow_table(&mut self, to: u64, added: u64) -> R<bool> {
        let gpu = self.gpu;
        let fit = first_fit(growth_sizes(self.slots, to), |s| try_alloc(gpu, s, 1))?;
        let Some((to, mut grown)) = fit else {
            self.max_slots = self.slots;
            return Ok(false);
        };
        grown.zero()?;
        let mut moved = self.gpu.alloc(4, 1)?;
        moved.zero()?;
        self.gpu
            .rehash(&self.table, self.slots, &grown, to, &moved)?;
        let m = moved.download_prefix(4)?;
        if m != [added, 0, 0, 0] {
            return Err(SearchError::Stopped(format!(
                "checker error: growing the visited set from {} to {to} slots moved {} of {added} fingerprints ({} already there, error bits {})",
                self.slots, m[0], m[1], m[3]
            )));
        }
        self.table = grown;
        self.slots = to;
        Ok(true)
    }

    /// Moves the frontiers to ones of `to` states, or of the most of [`growth_sizes`] the GPU
    /// has memory for, the level about to run, `n` states in `front[cur]`, with them; false
    /// when it has none for any, which stops the frontiers growing
    fn grow_frontier(&mut self, to: u64, cur: usize, n: u64) -> R<bool> {
        let (gpu, w) = (self.gpu, self.gpu.w);
        // the level about to run writes the other frontier from its start, so the old one
        // goes first, leaving its memory to the new pair
        self.front[1 - cur] = gpu.alloc(1, w)?;
        let pair = |s| -> R<Option<[Buffer; 2]>> {
            Ok(match (try_alloc(gpu, s, w)?, try_alloc(gpu, s, w)?) {
                (Some(a), Some(b)) => Some([a, b]),
                _ => None,
            })
        };
        let Some((to, mut front)) = first_fit(growth_sizes(self.frontier, to), pair)? else {
            // the memory the old frontier freed takes it back
            self.front[1 - cur] = gpu.alloc(self.frontier, w)?;
            self.max_frontier = self.frontier;
            return Ok(false);
        };
        let words = usize::try_from(n)
            .ok()
            .and_then(|n| n.checked_mul(w))
            .ok_or_else(|| SearchError::Stopped(format!("a level of {n} states")))?;
        front[cur].copy_from(&self.front[cur], words)?;
        self.front = front;
        self.frontier = to;
        Ok(true)
    }

    /// Clears the step's stop, so that the next batch goes on
    fn resume(&mut self) -> R<()> {
        Ok(self.ctl.upload_at(CTL_STOPPED, &[0])?)
    }
}

/// The plain search's growth so far, for its report: each table growth as [from, to, ms,
/// whether a full table forced it], each frontier growth as [from, to, ms] and each restart
/// with larger frontiers as [from, to, ms]
#[derive(Clone, Default)]
struct Growth {
    table: Vec<Value>,
    frontier: Vec<Value>,
    restarts: Vec<Value>,
}

/// [`Plain::new`], or None when the GPU has no memory for its buffers
fn try_plain<'g>(
    gpu: &'g Gpu,
    slots: (u64, u64),
    frontier: (u64, u64),
    m: &crate::ModelMeta,
) -> R<Option<Plain<'g>>> {
    match Plain::new(gpu, slots, frontier, m) {
        Ok(p) => Ok(Some(p)),
        Err(SearchError::Capacity(_)) => Ok(None),
        Err(e) => Err(e),
    }
}

/// The plain search: one table holds every fingerprint, and the levels run in batches with
/// the table and frontiers growing between them as [`next`] decides
fn plain(
    model: &Model,
    gpu: &Gpu,
    opts: &Options,
    frontier: u64,
    t_setup: Instant,
    device: String,
) -> R<Searched> {
    let m = &model.meta;
    let n_init = m.init_states() as u64;
    if n_init > opts.max_frontier {
        return Err(SearchError::Stopped("frontier smaller than Init".into()));
    }
    // under a VIEW whose evaluation fails on an initial state, TLC checks Init and stops, so
    // the seed runs as a batch of its own
    let init_only = m.view_init_error;
    let per_batch = if opts.levels || init_only {
        1
    } else {
        u64::from(opts.batch.max(1))
    };
    let mut p = Plain::new(
        gpu,
        (opts.slots, opts.max_slots),
        (frontier.max(n_init), opts.max_frontier),
        m,
    )?;
    gpu.dev.synchronize()?;
    let setup_s = t_setup.elapsed().as_secs_f64();
    let start = Instant::now();
    let mut growth = Growth::default();
    let mut per_level = Vec::new();
    // the level the next batch starts with
    let mut level = 0u64;
    let mut init_distinct = n_init;
    // the depth and states of the level the next batch expands first; none for the seed's
    let mut input = None;
    loop {
        let t_batch = Instant::now();
        let count = if level == 0 && m.symmetry {
            1
        } else {
            per_batch
        };
        for l in level..level + count {
            p.queue(l, n_init)?;
        }
        level += count;
        // the copy waits for the batch, the one sync a batch costs
        let c = p.ctl.download_prefix(CTL_WORDS)?;
        if level == 1 && m.symmetry {
            init_distinct = c[CTL_N];
        }
        // with --levels a batch is one level, timed as the level it expanded
        if let (true, Some((depth, n))) = (opts.levels, input) {
            let ms = t_batch.elapsed().as_secs_f64() * 1e3;
            eprintln!("level {depth} states {n} ms {ms:.3}");
            per_level.push(json!([depth, n, ms]));
        }
        // a paused step took the next level and a refill runs this one again, both from
        // the control words; a done search expands nothing more
        input = Some((c[CTL_DEPTH], c[CTL_N]));
        // the level the next batch starts with, and the counts before it; the batch's one
        // extra copy, only for a run that shows progress
        if let Some(hook) = opts.progress
            && c[CTL_STOPPED] != STOP_DONE
        {
            let distinct = p.stats.download_prefix(3)?[2];
            hook(
                c[CTL_DEPTH],
                c[CTL_SNAP] + m.init_generated,
                distinct,
                c[CTL_N],
            );
        }
        // the seed's batch stops the search unless Init failed an invariant, or filled the
        // table and seeds again into a larger one first
        if init_only {
            let st = p.stats.download_prefix(5)?;
            if st[3] == 0 {
                let mut r = stopped_at(
                    gpu,
                    m,
                    init_distinct,
                    &c,
                    &st,
                    device,
                    setup_s,
                    start,
                    per_level,
                    &p,
                    growth,
                )?;
                // the seed's batch counted Init's states, where TLC stops
                r.stop = Some(Stop::init_view(InitCutoff {
                    generated: m.init_generated,
                    distinct: r.totals.distinct,
                }));
                return Ok(r);
            }
        }
        if c[CTL_STOPPED] == 0 {
            continue;
        }
        let st = p.stats.download_prefix(5)?;
        let t_grow = Instant::now();
        let was = (p.slots, p.frontier);
        match next(
            &c,
            &st,
            (p.slots, p.max_slots),
            (p.frontier, p.max_frontier),
        ) {
            Next::Grow { table, frontier } => {
                if table {
                    p.grow_table(grown_slots(p.slots, p.max_slots), st[2])?;
                }
                if frontier {
                    let cur = (c[CTL_DEPTH] % 2) as usize;
                    p.grow_frontier(grown_frontier(p.frontier, p.max_frontier), cur, c[CTL_N])?;
                }
            }
            Next::Refill => {
                if !p.grow_table(grown_slots(p.slots, p.max_slots), st[2])? {
                    return stopped_at(
                        gpu,
                        m,
                        init_distinct,
                        &c,
                        &st,
                        device,
                        setup_s,
                        start,
                        per_level,
                        &p,
                        growth,
                    );
                }
                // the level runs again from the counters it started with; the states it
                // added stay added, in the table and in the next frontier
                p.stats.upload_at(0, &c[CTL_SNAP..CTL_SNAP + 2])?;
                p.stats.upload_at(3, &[st[3] & !ERR_TABLE_FULL])?;
            }
            Next::Restart => {
                // the frontier-full stop, should the GPU have no memory for larger frontiers
                let full = stopped_at(
                    gpu,
                    m,
                    init_distinct,
                    &c,
                    &st,
                    device.clone(),
                    setup_s,
                    start,
                    per_level.clone(),
                    &p,
                    growth.clone(),
                )?;
                let (slots, from, max_frontier) =
                    ((p.slots, p.max_slots), p.frontier, p.max_frontier);
                let to = grown_frontier(from, max_frontier);
                // the old buffers go before the new ones are allocated
                drop(p);
                let fit = first_fit(growth_sizes(from, to), |f| {
                    try_plain(gpu, slots, (f, max_frontier), m)
                })?;
                let Some((f, fresh)) = fit else {
                    return Ok(full);
                };
                p = fresh;
                let ms = t_grow.elapsed().as_secs_f64() * 1e3;
                growth.restarts.push(json!([from, f, ms]));
                (level, input) = (0, None);
                continue;
            }
            Next::Done => {
                return stopped_at(
                    gpu,
                    m,
                    init_distinct,
                    &c,
                    &st,
                    device,
                    setup_s,
                    start,
                    per_level,
                    &p,
                    growth,
                );
            }
        }
        let ms = t_grow.elapsed().as_secs_f64() * 1e3;
        if p.slots != was.0 {
            let forced = c[CTL_STOPPED] != STOP_PAUSE;
            growth.table.push(json!([was.0, p.slots, ms, forced]));
        }
        if p.frontier != was.1 {
            growth.frontier.push(json!([was.1, p.frontier, ms]));
        }
        p.resume()?;
        // a paused step already took the next level; a refilled level is the depth's own
        level = c[CTL_DEPTH];
    }
}

/// The plain search's result once it stopped with control words `c` and stats `st`: its
/// counts, the stop its error bits make, and its growth in the report
#[allow(clippy::too_many_arguments)]
fn stopped_at(
    gpu: &Gpu,
    m: &crate::ModelMeta,
    init_distinct: u64,
    c: &[u64],
    st: &[u64],
    device: String,
    setup_s: f64,
    start: Instant,
    per_level: Vec<Value>,
    p: &Plain,
    growth: Growth,
) -> R<Searched> {
    let tot = Totals {
        init: init_distinct,
        // the seed kernel counts no generated states; Init's count comes from the model
        gen_all: st[0] + m.init_generated,
        gen_in: st[1],
        distinct: st[2],
        depth: c[CTL_DEPTH],
        widest: c[CTL_WIDEST],
    };
    let stop = match stopped(st[3], st[4]) {
        Some(s) if c[CTL_DEPTH] == 0 => Some(resolve_init_stop(gpu, m, s)?),
        other => other,
    };
    let extra = json!({
        "slots": p.slots, "frontier": p.frontier, "table_grows": growth.table,
        "frontier_grows": growth.frontier, "frontier_restarts": growth.restarts,
    });
    Ok(finish(tot, stop, device, setup_s, start, per_level, extra))
}

/// The three-phase search over the compact set: per level, expand `cur` into `cand` through
/// the level table, filter `cand` into `next` against the set, and add `next` to it
fn compact(
    model: &Model,
    gpu: &Gpu,
    opts: &Options,
    frontier: u64,
    nb: u64,
    t_setup: Instant,
    device: String,
) -> R<Searched> {
    let (w, m) = (model.meta.words, &model.meta);
    let slots = opts.slots;
    // the runner sizes the candidate buffer as the frontier unless told otherwise
    let cands = frontier;
    let g = cset::Geo::new(nb);
    let n_init = m.init_states() as u64;
    if n_init > frontier.min(cands) {
        return Err(SearchError::Stopped(
            "frontier or candidate buffer smaller than Init".into(),
        ));
    }
    let mut set = gpu.alloc(nb, cset::WORDS)?;
    let mut table = gpu.alloc(slots, 1)?;
    let mut cur = gpu.alloc(frontier, w)?;
    let mut cand = gpu.alloc(cands, w)?;
    let mut next = gpu.alloc(frontier, w)?;
    let mut cand_len = gpu.alloc(1, 1)?;
    let mut next_len = gpu.alloc(1, 1)?;
    // expand counts in stats, the filter's new states in fstats; each has error bits, and
    // stats the first failed invariant's code
    let mut stats = gpu.alloc(5, 1)?;
    let mut fstats = gpu.alloc(4, 1)?;
    for b in [
        &mut set,
        &mut table,
        &mut cur,
        &mut cand,
        &mut next,
        &mut cand_len,
        &mut next_len,
        &mut stats,
        &mut fstats,
    ] {
        b.zero()?;
    }
    gpu.dev.synchronize()?;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    cur.upload(&m.init)?;
    stats.upload_at(3, &init_pruned_stats(m))?;
    gpu.expand(
        true,
        &cur,
        n_init,
        &cand,
        &cand_len,
        cands,
        &table,
        slots,
        &stats,
        None,
        Defer::Invariants,
    )?;
    let mut tot = Totals::default();
    let mut per_level = Vec::new();
    let report = |tot: &Totals| {
        json!({"level_slots": slots, "candidates": cands, "compact": {
            "buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes(),
            "bytes_per_state": g.bytes() as f64 / tot.distinct.max(1) as f64,
            "load": tot.distinct as f64 / (g.nb * g.per as u64) as f64}})
    };
    // the states the set held before the level, which a stop reports
    let mut distinct = 0;
    loop {
        let t_level = Instant::now();
        let n_cand = cand_len.download_prefix(1)?[0];
        let full = stats.download_prefix(5)?[3] & (ERR_TABLE_FULL | ERR_FRONTIER_FULL) != 0;

        // filter the candidates the buffer kept, then check the invariants of the new ones,
        // whatever else stopped the level: a failed one in the kept candidates outranks a
        // full table or buffer, as in the plain search. Under a SYMMETRY a successor the
        // table or buffer dropped may share its orbit with a kept one, which would then pass
        // the set as new and could break an invariant TLC, having seen the dropped one first,
        // never checks, so a level that dropped any checks none; the expansion's own faults,
        // a deadlock say, still come first
        next_len.zero()?;
        let n_next = if m.symmetry && (full || n_cand > cands) {
            0
        } else {
            gpu.filter(
                &cand,
                n_cand.min(cands),
                &next,
                &next_len,
                frontier,
                &set,
                nb,
                &fstats,
            )?;
            let n_next = next_len.download_prefix(1)?[0];
            gpu.check(&next, n_next.min(frontier), &stats)?;
            n_next
        };
        let st = stats.download_prefix(5)?;
        let f = fstats.download_prefix(4)?;
        if let Some(stop) = stopped(st[3] | f[3], st[4]) {
            let stop = if tot.depth == 0 {
                resolve_init_stop(gpu, m, stop)?
            } else {
                stop
            };
            tot.gen_all = st[0] + m.init_generated;
            tot.gen_in = st[1];
            tot.distinct = distinct;
            let r = report(&tot);
            return Ok(finish(
                tot,
                Some(stop),
                device,
                setup_s,
                start,
                per_level,
                r,
            ));
        }
        if n_cand > cands {
            return Err(SearchError::Stopped(format!(
                "candidate overflow: {n_cand} > {cands}"
            )));
        }
        if n_next > frontier {
            return Err(SearchError::Stopped(format!(
                "frontier overflow: {n_next} > {frontier}"
            )));
        }
        gpu.vinsert(&next, n_next, &set, nb, &fstats)?;
        let f = fstats.download_prefix(4)?;
        if f[3] & ERR_SET_FULL != 0 {
            // f[2] counts every new state the filter passed, lost ones included
            let (held, lost) = (f[2] - f[0], f[0]);
            let cap = g.nb * g.per as u64;
            return Err(SearchError::Stopped(format!(
                "checker error: compact set full at depth {}: {lost} states found no entry with {held} of {cap} held (load {:.4}, {} buckets of {})",
                tot.depth,
                held as f64 / cap as f64,
                g.nb,
                g.per
            )));
        }
        distinct = f[2];

        // the level table only deduplicates within a level
        table.zero()?;
        if opts.levels {
            gpu.dev.synchronize()?;
            let ms = t_level.elapsed().as_secs_f64() * 1e3;
            eprintln!(
                "level {} candidates {n_cand} new {n_next} ms {ms:.3}",
                tot.depth
            );
            per_level.push(json!([tot.depth, n_cand, n_next, ms]));
        }

        if tot.depth == 0 {
            tot.init = n_next;
        }
        if n_next == 0 {
            let st = stats.download_prefix(5)?;
            // the seed kernel counts no generated states; Init's count comes from the model
            tot.gen_all = st[0] + m.init_generated;
            tot.gen_in = st[1];
            tot.distinct = fstats.download_prefix(3)?[2];
            break;
        }
        tot.depth += 1;
        tot.widest = tot.widest.max(n_next);
        if let Some(p) = opts.progress {
            // f[2] counts every new state the filter passed, Init's included
            p(tot.depth, st[0] + m.init_generated, f[2], n_next);
        }
        std::mem::swap(&mut cur, &mut next);
        cand_len.zero()?;
        gpu.expand(
            false,
            &cur,
            n_next,
            &cand,
            &cand_len,
            cands,
            &table,
            slots,
            &stats,
            None,
            Defer::Invariants,
        )?;
    }
    let r = report(&tot);
    Ok(finish(tot, None, device, setup_s, start, per_level, r))
}

/// The search's result, with `extra` and the per-level timings
pub(crate) fn finish(
    totals: Totals,
    stop: Option<Stop>,
    device: String,
    setup_s: f64,
    start: Instant,
    per_level: Vec<Value>,
    mut extra: Value,
) -> Searched {
    let seconds = start.elapsed().as_secs_f64();
    extra["levels"] = json!(per_level);
    Searched {
        totals,
        stop,
        device,
        setup_s,
        seconds,
        extra,
    }
}

#[cfg(test)]
mod tests {
    use warpspec_ptx::abi::{CTL_WORDS, STOP_DONE};

    use super::*;

    const ERR: usize = 3;

    fn ctl(stopped: u64, n: u64) -> [u64; CTL_WORDS] {
        let mut c = [0; CTL_WORDS];
        c[CTL_STOPPED] = stopped;
        c[CTL_N] = n;
        c
    }

    fn stats(added: u64, err: u64) -> [u64; 5] {
        let mut st = [0; 5];
        st[2] = added;
        st[ERR] = err;
        st
    }

    #[test]
    fn tables_grow_fourfold_then_twofold_up_to_their_limit() {
        assert_eq!(grown_slots(1 << 22, MAX_SLOTS), 1 << 24);
        assert_eq!(grown_slots(1 << 25, MAX_SLOTS), 1 << 27);
        assert_eq!(grown_slots(1 << 26, MAX_SLOTS), 1 << 27);
        assert_eq!(grown_slots(1 << 31, MAX_SLOTS), MAX_SLOTS);
        assert_eq!(grown_slots(MAX_SLOTS, MAX_SLOTS), MAX_SLOTS);
        assert_eq!(grown_slots(1 << 22, 3 << 22), 3 << 22);
        // a count that is no power of two grows too, as the slot of a key is a product
        assert_eq!(grown_slots(1000, MAX_SLOTS), 4000);

        assert_eq!(grow_at(1 << 22, MAX_SLOTS), 1 << 21);
        assert_eq!(
            grow_at(1 << 22, 1 << 22),
            u64::MAX,
            "a fixed table never pauses"
        );
        assert_eq!(grow_at(1, 4), 0);
    }

    #[test]
    fn frontiers_grow_fourfold_once_a_level_reaches_a_quarter() {
        assert_eq!(front_at(1 << 20, 1 << 30), 1 << 18);
        assert_eq!(
            front_at(1 << 20, 1 << 20),
            u64::MAX,
            "a fixed frontier never pauses"
        );
        assert_eq!(front_at(2, 8), 1);
        assert_eq!(grown_frontier(1 << 20, 1 << 30), 1 << 22);
        assert_eq!(grown_frontier(1 << 29, 1 << 30), 1 << 30);
    }

    /// A GPU memory of `free` words: an allocation of `n` takes them while some remain
    struct Memory {
        free: u64,
    }

    impl Memory {
        fn alloc(&mut self, n: u64) -> Result<Option<u64>, ()> {
            Ok((n <= self.free).then(|| {
                self.free -= n;
                n
            }))
        }
    }

    /// Grows a table of `slots` the way `Plain::grow_table` does, the old table held while
    /// the new one is allocated, until it holds `states` at under half full; the slots it
    /// reached and whether it got there
    fn grow_to(
        mut slots: u64,
        states: u64,
        mut mem: Memory,
        sizes: impl Fn(u64) -> Vec<u64>,
    ) -> (u64, bool) {
        mem.free -= slots;
        while grow_at(slots, MAX_SLOTS) <= states {
            let fit = first_fit(sizes(slots), |s| mem.alloc(s)).expect("no driver error");
            let Some((to, _)) = fit else {
                return (slots, false);
            };
            // the old table goes once its fingerprints moved
            mem.free += slots;
            slots = to;
        }
        (slots, true)
    }

    #[test]
    fn growth_takes_a_smaller_step_when_the_gpu_lacks_memory_for_the_full_one() {
        assert_eq!(
            growth_sizes(1 << 22, 1 << 24).collect::<Vec<_>>(),
            [1 << 24, 1 << 23]
        );
        assert_eq!(
            growth_sizes(1 << 26, 1 << 27).collect::<Vec<_>>(),
            [1 << 27]
        );
        assert_eq!(
            growth_sizes(8, 8).count(),
            0,
            "a table at its limit takes no step"
        );

        // 2^23 states fill a 2^24-slot table to half; the fourfold step to 2^26 needs 5 * 2^24
        // words at once, more than this GPU's 2^26, but the twofold one, which holds them,
        // fits
        let mem = || Memory { free: 1 << 26 };
        let states = 1 << 23;
        let full = |s| vec![grown_slots(s, MAX_SLOTS)];
        let (stuck, done) = grow_to(1 << 24, states, mem(), full);
        assert_eq!(
            (stuck, done),
            (1 << 24, false),
            "the fourfold step alone stops"
        );
        let ladder = |s| growth_sizes(s, grown_slots(s, MAX_SLOTS)).collect();
        let (slots, done) = grow_to(1 << 24, states, mem(), ladder);
        assert!(done, "the search grows on in a smaller step");
        assert_eq!(slots, 1 << 25);
        assert!(grow_at(slots, MAX_SLOTS) > states);

        // frontiers: the old frontier the next level overwrites goes before the new pair
        // comes, so 2^20-state frontiers take the whole step to 2^22 on a GPU with room for
        // the level's frontier and two new ones, though not for all four
        let mut mem = Memory {
            free: (1 << 20) + 2 * (1 << 22),
        };
        let pair = |m: &mut Memory, s| -> Result<Option<[u64; 2]>, ()> {
            Ok(match (m.alloc(s)?, m.alloc(s)?) {
                (Some(a), Some(b)) => Some([a, b]),
                (a, b) => {
                    m.free += a.unwrap_or(0) + b.unwrap_or(0);
                    None
                }
            })
        };
        let sizes = || growth_sizes(1 << 20, grown_frontier(1 << 20, 1 << 30));
        mem.free -= 1 << 20;
        let both_held = first_fit(sizes(), |s| {
            let mut m = Memory {
                free: mem.free - (1 << 20),
            };
            pair(&mut m, s)
        });
        assert_eq!(
            both_held.map(|f| f.map(|(s, _)| s)),
            Ok(Some(1 << 21)),
            "keeping both old frontiers leaves room for half the step"
        );
        let fit = first_fit(sizes(), |s| pair(&mut mem, s)).expect("no driver error");
        assert_eq!(fit.map(|(s, _)| s), Some(1 << 22));
    }

    #[test]
    fn a_stopped_search_grows_refills_restarts_or_ends() {
        let free = |slots, frontier| ((slots, MAX_SLOTS), (frontier, 1u64 << 30));
        let (t, f) = free(1 << 22, 1 << 20);
        // a pause grows what crossed its threshold
        assert_eq!(
            next(&ctl(STOP_PAUSE, 10), &stats(1 << 21, 0), t, f),
            Next::Grow {
                table: true,
                frontier: false
            }
        );
        assert_eq!(
            next(&ctl(STOP_PAUSE, 1 << 18), &stats(5, 0), t, f),
            Next::Grow {
                table: false,
                frontier: true
            }
        );
        assert_eq!(
            next(&ctl(STOP_PAUSE, 1 << 19), &stats(1 << 22, 0), t, f),
            Next::Grow {
                table: true,
                frontier: true
            }
        );
        // a table full mid-level runs the level again in a larger one, unless it is the
        // largest, whose stop stands
        let full = stats(100, ERR_TABLE_FULL);
        assert_eq!(next(&ctl(STOP_DONE, 0), &full, t, f), Next::Refill);
        let fixed = ((1 << 22, 1 << 22), f);
        assert_eq!(
            next(&ctl(STOP_DONE, 0), &full, fixed.0, fixed.1),
            Next::Done
        );
        let with_inv = stats(100, ERR_TABLE_FULL | ERR_INVARIANT);
        assert_eq!(next(&ctl(STOP_DONE, 0), &with_inv, t, f), Next::Refill);
        // a frontier that overflowed lost states, so only a restart redoes them
        for err in [ERR_FRONTIER_FULL, ERR_FRONTIER_FULL | ERR_TABLE_FULL] {
            assert_eq!(
                next(&ctl(STOP_DONE, 0), &stats(9, err), t, f),
                Next::Restart
            );
            let at_max = (t, (1u64 << 30, 1u64 << 30));
            assert_eq!(
                next(&ctl(STOP_DONE, 0), &stats(9, err), at_max.0, at_max.1),
                Next::Done
            );
        }
        // a violation or an empty level ends it
        for err in [
            0,
            ERR_INVARIANT,
            ERR_DEADLOCK,
            ERR_FRONTIER_FULL | ERR_INVARIANT,
        ] {
            assert_eq!(next(&ctl(STOP_DONE, 0), &stats(9, err), t, f), Next::Done);
        }
    }

    /// bfs.cuh and warpspec-ptx's kernels share the control words' layout and flags
    #[test]
    fn the_nvrtc_kernels_share_the_control_words() {
        for (name, v) in [
            ("WS_CTL_N", CTL_N as u64),
            ("WS_CTL_STOPPED", CTL_STOPPED as u64),
            ("WS_CTL_DEPTH", CTL_DEPTH as u64),
            ("WS_CTL_WIDEST", CTL_WIDEST as u64),
            ("WS_CTL_SNAP", CTL_SNAP as u64),
        ] {
            assert!(
                crate::KERNELS.contains(&format!("#define {name} {v}\n")),
                "{name}"
            );
        }
        for (name, v) in [
            ("WS_STOP_DONE", STOP_DONE),
            ("WS_STOP_PAUSE", STOP_PAUSE),
            ("WS_FLAG_DEADLOCK", FLAG_DEADLOCK),
            ("WS_FLAG_DEFER_INV", FLAG_DEFER_INV),
        ] {
            assert!(
                crate::KERNELS.contains(&format!("#define {name} {v}ull\n")),
                "{name}"
            );
        }
        // deadlock is the flag's, never the cfg constant's
        assert!(!crate::KERNELS.contains("&& CHECK_DEADLOCK"));
        assert_eq!(CTL_WORDS, CTL_SNAP + 2);
    }
}
