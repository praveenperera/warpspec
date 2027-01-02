//! The checker's side of TLC's runtime operators: what a generated model calls as it runs
//! `TLCGet("level")`, `TLCGet(i)`, `TLCSet(i, v)`, `RandomElement`, `Print` and `PrintT`
//!
//! A model compiled into the runner calls these functions as `rt::name(..)`; a model built
//! outside it calls them through [`HOOKS`], the model ABI's `ws_runtime` table. The JIT
//! imports [`draw`] separately so an older table never supplies an absent entry
//!
//! No call here reaches the world. A search proposes: the thread that runs it in TLC's order
//! holds the registers and the lines it printed, and [`finish`] hands both to the exit, which
//! the check's gate accepts once or drops. What a thread may do is its own [`Authority`],
//! which starts as none, so a worker no search gave any cannot read, print or write. A worker
//! the search lends the registers ([`Readings`]) reads them and is refused the rest
//! ([`refused`]), which makes the row it was on one for the ordered thread
//!
//! The drivers say which level they expand ([`set_level`]), mark where each state's expansion
//! starts ([`expand_begin`], which the model calls), and explore again in a copy of the
//! authority nothing leaves ([`rehearse`])
//!
//! Init's effects, which the generator evaluated, the model does again as a run starts
//! (`rt_start`), each numbered by its place in Init's order. [`record_start`] keeps them
//! instead, and a search does them as TLC does, each once the initial states generated before
//! it are checked ([`start_through`]), and the rest once Init is checked ([`start_rest`])
//!
//! A print is built a piece at a time, `pr_begin`, then text and integers, then `pr_end`. Each
//! piece carries the condition the model evaluated it under, and the print or register write
//! the number the generator gave it, so one evaluated in a prefix that several of Next's
//! branches share is done once per state, as TLC does it

mod ahead;
mod used;
mod writes;

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::num::NonZeroU32;
use std::sync::Arc;

use color_eyre::eyre::Result;
use warpspec_abi::CHECK_EFFECT;
use warpspec_abi::wire::{PathRows, PrintedValues as Line, ProposedEffects, ProposedPrints, RowInputs, SearchPrints};

pub(crate) use ahead::Taking;
use ahead::{Ahead, By, Use};
pub(crate) use used::Used;
use writes::RowWrites;

/// The registers and their values, by [`warpspec_abi::RunRegister::key`]
pub type RegisterFile = BTreeMap<i64, i64>;

/// Runtime operations visible when TLC recovers a behavior
#[derive(Clone, Copy, Debug)]
pub struct RecoveryEffects {
    /// Number of register seeds recorded before Init
    pub seeds: usize,
    /// Whether Init reads registers instead of producing fixed values
    pub init_reads: bool,
    /// Last effect number through each action, ALL_NUMBERED_EFFECTS for all, empty for pure Next
    pub through: &'static [u32],
    pub checks: CheckUses,
    /// What decides the states TLC expands again during the search, none where doing so shows
    /// nothing
    pub revisits: Option<Revisits>,
}

/// Which checks of a state print, or read or write a register
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CheckUses {
    /// A CONSTRAINT or an ACTION_CONSTRAINT
    pub constraints: bool,
    pub invariants: bool,
}

/// What decides which expanded states TLC's temporal checks expand again
#[derive(Clone, Copy, Debug)]
pub struct Revisits {
    /// Registers used only as counters, whose bumps give one value in every order
    pub counters: &'static [i64],
    /// One for each of TLC's liveness solutions that has a tableau, in evaluation order
    pub tableaux: &'static [Tableau],
}

/// The particles of one of TLC's tableau graphs as `(init, safety, particles)`: how many are
/// initial, and whether reaching an accepting one violates a check
pub type Tableau = (usize, bool, &'static [Particle]);

/// One particle as `(literals, blocked, next, accepting)`: the state literals it tests in order,
/// `atom << 1 | positive`, whether a constant FALSE follows them, and the particles it steps to
pub type Particle = (&'static [u32], bool, &'static [u32], bool);

/// What a driver reads about a model that runs TLC's runtime operators
#[derive(Clone, Copy, Debug)]
pub struct RuntimeMeta {
    /// The model writes TLC's registers or draws as it searches; Init's writes, and the
    /// search's reads and prints, leave it false
    pub one_worker: bool,
    /// The search prints with Print or PrintT; Init's prints alone, which `start` records and
    /// [`init_prints`] reports, leave it false
    pub prints: bool,
    /// Absent when an older model cannot separate recovery effects from checks
    pub recovery: Option<RecoveryEffects>,
    /// Replays what Init printed and set, which the generator evaluated
    pub start: fn(),
}

/// How many prints, draws and register writes have happened, so a driver can tell whether a state's
/// expansion did any
pub fn effects() -> u64 {
    thread(|t| t.effects)
}

/// The highest recorded Init effect number a search may replay before checking an initial state,
/// produced by [`InitReplay::effects_through`](crate::generated::InitReplay::effects_through)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectCut(u64);

impl EffectCut {
    /// Every recorded Init effect through `at`
    pub(crate) const fn through(at: u64) -> Self {
        Self(at)
    }

    /// Every recorded Init effect, regardless of its number
    pub(crate) const ALL: Self = Self(u64::MAX);
}

/// An effect of Init the model's start does
#[derive(Clone, Debug, PartialEq, Eq)]
enum Effect {
    Print(Line),
    /// `TLCSet(i, v)`
    Set(i64, i64),
}

/// Which effects happen while the drivers explore states again
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Mute {
    /// Every effect happens, as in the search
    #[default]
    Off,
    /// Prints do not, register writes do: exploring the states again in the search's order
    /// gives each state the registers the search read there
    Prints,
    /// Nothing prints or writes a register
    All,
}

#[derive(Clone, Copy, Default)]
enum ActionReplay {
    #[default]
    Search,
    Through(u32),
    /// The search generates one action's successors: what the others do waits for their own walk
    Generating(ActionCut),
}

/// The numbers one of TLC's actions gives its effects: those past `after`, up to `last`, which
/// is [`ALL_NUMBERED_EFFECTS`](warpspec_abi::trace_recovery::ALL_NUMBERED_EFFECTS) for the last
/// action that has any
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ActionCut {
    pub(crate) after: u32,
    pub(crate) last: u32,
}

impl ActionCut {
    /// Every effect of Next
    pub(crate) const ALL: Self = Self { after: 0, last: warpspec_abi::trace_recovery::ALL_NUMBERED_EFFECTS };

    /// The effects of an action and of those before it, which did theirs already
    pub(crate) fn through(last: u32) -> Self {
        Self { after: 0, last }
    }

    fn holds(self, fx: u64) -> bool {
        let number = fx & !CHECK_EFFECT;
        number > u64::from(self.after) && (self.last == Self::ALL.last || number <= u64::from(self.last))
    }
}

/// What a model names an effect or a read by: its number, with [`CHECK_EFFECT`] set for a
/// constraint's, and its place among the iterations of the run-time loops around it. Number 0
/// happens afresh on each evaluation
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Site {
    fx: u64,
    at: u64,
}

/// An input a numbered site consumed while expanding one state. Unnumbered (0) reads and
/// draws happen afresh on each evaluation, as an invariant's do, so no expansion saves them
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Observation {
    Register { key: i64, value: Option<i64> },
    Draw { bound: NonZeroU32, index: u32 },
}

type Observations = HashMap<Site, Observation>;

#[derive(Clone, Default)]
enum Inputs {
    #[default]
    Live,
    Saved(ExpansionReads),
    Missing,
}

/// What a thread's evaluations may do with TLC's registers and prints
#[derive(Default)]
enum Authority {
    /// No search runs on this thread
    #[default]
    None,
    /// Reads the registers a search lent it, which nothing changes meanwhile
    Reader(Arc<RegisterFile>),
    /// Runs the search, or a rehearsal of it, in TLC's order
    Owner(Owner),
}

/// The TLC worker that holds the registers
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum RegisterWorker {
    #[default]
    Running,
    /// TLC's `-dfid` creates it only once it has checked the initial states, and raises where one
    /// of them needs it before
    Absent { needed: bool },
}

/// What the one thread that runs a search in TLC's order holds
#[derive(Default)]
struct Owner {
    registers: RegisterFile,
    worker: RegisterWorker,
    /// The registers startup left before Init, where the model says which of its start's effects
    /// are startup's
    startup: Option<RegisterFile>,
    /// The registers as the search started, once Init had set them
    start: RegisterFile,
    /// Init's effects [`record_start`] kept, which a replay from Init steps through again in
    /// Init's order even when Init halted on a failure
    init: Arc<Vec<(u64, Effect)>>,
    /// Whether this run applies Init's effects in Init's order rather than upfront before checking
    init_in_order: bool,
    /// Those of `init` the search has yet to do
    pending: VecDeque<(u64, Effect)>,
    lines: Vec<Line>,
    /// How many of `lines` came before Init was checked, once it was
    initial: Option<usize>,
    /// The depth of each level a depth-first search started, and where in `lines` it starts
    levels: Vec<(u64, usize)>,
    /// What each row of the search wrote
    writes: RowWrites,
    /// What the rows of the exit's path started from, once the search stopped on one
    path: Vec<RowInputs>,
    draws: Option<Box<dyn FnMut(NonZeroU32) -> u32>>,
    /// Held while a depth-first search expands a state
    ahead: Option<Ahead>,
    /// What the search used since [`watch`], and where in `lines` that starts
    watched: Option<(Used, usize)>,
}

impl Owner {
    /// A copy to rehearse in: it prints nothing, holds none of the search's lines and cannot
    /// reach its draws
    fn rehearsal(&self) -> Self {
        Self {
            registers: self.registers.clone(),
            worker: self.worker,
            startup: self.startup.clone(),
            start: self.start.clone(),
            init: Arc::clone(&self.init),
            init_in_order: self.init_in_order,
            pending: self.pending.clone(),
            lines: Vec::new(),
            initial: None,
            levels: Vec::new(),
            writes: RowWrites::default(),
            path: Vec::new(),
            draws: None,
            ahead: None,
            watched: None,
        }
    }

    /// Notes that an evaluation used a register
    fn needs_worker(&mut self) {
        if let RegisterWorker::Absent { needed } = &mut self.worker {
            *needed = true;
        }
    }

    fn set(&mut self, fx: u64, i: i64, v: i64) {
        self.needs_worker();
        let before = self.registers.insert(i, v);
        self.writes.wrote(i, before);
        if let Some(ahead) = &mut self.ahead {
            ahead.uses(By::of(fx), i, Use::Write { before });
        }
        if let Some((used, _)) = &mut self.watched {
            used.wrote(By::of(fx), i);
        }
    }

    fn print(&mut self, fx: u64, line: Line) {
        let now = match &mut self.ahead {
            Some(ahead) => ahead.print(By::of(fx), line),
            None => Some(line),
        };
        self.lines.extend(now);
    }

    fn proposed(self) -> ProposedEffects {
        let Self { registers, start, lines: mut initial, initial: end, levels, path, .. } = self;
        let after_init = end.map(|_| start.into_iter().collect());
        let rows = if path.is_empty() { PathRows::Unsaid } else { PathRows::Each(path) };
        let search = end.map(|end| SearchPrints {
            lines: initial.split_off(end),
            levels: levels.into_iter().map(|(depth, at)| (depth, (at - end) as u64)).collect(),
        });
        ProposedEffects { registers: registers.into_iter().collect(), after_init, prints: ProposedPrints { initial, search }, rows }
    }

    /// Does one of Init's recorded effects, unless `mute` withholds it
    fn start_effect(&mut self, mute: Mute, e: Effect) {
        match e {
            Effect::Print(line) => {
                if mute == Mute::Off {
                    self.lines.push(line);
                }
            }
            Effect::Set(i, v) => {
                if mute != Mute::All {
                    self.needs_worker();
                    self.registers.insert(i, v);
                }
            }
        }
    }
}

/// The context-free model hooks' state on one thread
#[derive(Default)]
struct Thread {
    authority: Authority,
    /// Whether an evaluation under [`Authority::Reader`] needed what only the owner may do
    refused: bool,
    /// Whether one read a register
    read_lent: bool,
    mute: Mute,
    /// Effects so far, which a walk compares around a state's expansion
    effects: u64,
    level: i64,
    /// How often the model read the level
    level_reads: u64,
    cut: ActionReplay,
    done: HashSet<Site>,
    reads: Observations,
    inputs: Inputs,
    print: Print,
    /// The model's start, as [`record_start`] runs it
    recording: Option<Vec<(u64, Effect)>>,
}

thread_local! {
    static THREAD: RefCell<Thread> = RefCell::default();
}

fn thread<T>(f: impl FnOnce(&mut Thread) -> T) -> T {
    THREAD.with_borrow_mut(f)
}

/// Runs `f` on this thread's search
fn with_owner<T>(f: impl FnOnce(&mut Owner) -> T) -> T {
    thread(|t| match &mut t.authority {
        Authority::Owner(owner) => f(owner),
        Authority::None | Authority::Reader(_) => panic!("no search of TLC's runtime operators runs on this thread"),
    })
}

/// A print being built
#[derive(Default)]
struct Print {
    /// Whether the print happens
    on: bool,
    /// Its number, the place in Init's order of a print the model's start records
    fx: u64,
    /// The values done so far, as TLC's one-line text, with no room to spare: a search holds
    /// every line it prints until it ends
    parts: Line,
    /// The value being built
    cur: Vec<u8>,
}

impl Print {
    fn value_done(&mut self) {
        self.parts.reserve_exact(1);
        self.parts.push(String::from_utf8_lossy(&self.cur).into_owned());
        self.cur.clear();
    }
}

/// Sets the level of the states the search expands next: 0 while it checks the initial
/// states, which are level 1, then the level of the states it expands
pub fn set_level(level: u64) {
    thread(|t| t.level = level as i64);
}

/// Run a diagnostic expansion at its original depth without changing the search level
pub(crate) fn at_level<T>(level: u64, f: impl FnOnce() -> T) -> T {
    struct Restore(i64);
    impl Drop for Restore {
        fn drop(&mut self) {
            thread(|t| t.level = self.0);
        }
    }
    let _restore = Restore(thread(|t| std::mem::replace(&mut t.level, level as i64)));
    f()
}

/// Mutes effects while the drivers explore states again, as to rebuild a trace, so nothing
/// prints twice; returns what was muted before
pub fn mute(m: Mute) -> Mute {
    thread(|t| std::mem::replace(&mut t.mute, m))
}

/// Stops the search's effects at its first failure, where TLC stops: nothing after it prints
/// or writes a register, and the search admits no more states
pub fn halt() {
    mute(Mute::All);
}

/// `f` checking again states the search already checked, as the compact set's filter checks the
/// invariants its expansion checked, with none of their prints, which the first check did. A
/// halt the first check or `f` met stays
pub fn again<T>(f: impl FnOnce() -> T) -> T {
    if halted() {
        return f();
    }
    let (out, stop) = rehearse(|| (f(), halted()));
    if stop {
        halt();
    }
    out
}

/// Whether the search has stopped at a failure, which [`begin`] clears
pub fn halted() -> bool {
    muted() == Mute::All
}

fn muted() -> Mute {
    thread(|t| t.mute)
}

/// Makes this thread the owner of a new search: no register set, as in a new TLC run, until
/// the model's start replays what Init set, no line printed and effects unmuted
pub fn begin() {
    THREAD.set(Thread { authority: Authority::Owner(Owner::default()), ..Thread::default() });
}

/// Says that the worker holding the registers does not run until [`start_worker`]
pub(crate) fn without_worker() {
    with_owner(|o| o.worker = RegisterWorker::Absent { needed: false });
}

/// Starts the worker that holds the registers, and gives whether anything needed it before
#[must_use]
pub(crate) fn start_worker() -> bool {
    with_owner(|o| matches!(std::mem::take(&mut o.worker), RegisterWorker::Absent { needed: true }))
}

/// Ends this thread's search, leaving it no authority, and gives what the search proposes
pub(crate) fn finish() -> Option<ProposedEffects> {
    match THREAD.take().authority {
        Authority::Owner(owner) => Some(owner.proposed()),
        Authority::None | Authority::Reader(_) => None,
    }
}

/// Takes this thread's authority when dropped, so nothing outlives a search that ends early
pub(crate) struct Ending(());

impl Ending {
    pub(crate) fn guard() -> Self {
        Self(())
    }
}

impl Drop for Ending {
    fn drop(&mut self) {
        THREAD.take();
    }
}

/// The registers and level a search lends its workers while it changes neither
#[derive(Clone)]
pub(crate) struct Readings {
    registers: Arc<RegisterFile>,
    level: i64,
}

impl Readings {
    /// This thread's registers now, for states of `level`
    pub(crate) fn at(level: u64) -> Self {
        Self { registers: Arc::new(snapshot()), level: level as i64 }
    }

    /// `f` under the lent registers alone, on whichever thread runs it. What the thread held
    /// before, the search's own authority included, is out of `f`'s reach and back after
    pub(crate) fn lend<T>(&self, f: impl FnOnce() -> T) -> T {
        let _restore = Restore(THREAD.replace(Thread {
            authority: Authority::Reader(Arc::clone(&self.registers)),
            level: self.level,
            ..Thread::default()
        }));
        f()
    }
}

/// Whether an evaluation since the last call needed what [`Readings::lend`] withholds: a print,
/// a register write or a draw. None of them happened, and what it returned means nothing
pub(crate) fn refused() -> bool {
    thread(|t| std::mem::take(&mut t.refused))
}

/// Whether an evaluation since the last call read a register [`Readings::lend`] lent it
pub(crate) fn read_lent() -> bool {
    thread(|t| std::mem::take(&mut t.read_lent))
}

struct Restore(Thread);

impl Drop for Restore {
    fn drop(&mut self) {
        THREAD.set(std::mem::take(&mut self.0));
    }
}

/// Records whether the search runs Init's effects in Init's order (`start_through`), so
/// [`replay_from_init`] replays them from the beginning of Init rather than restoring the
/// registers Init left
pub fn set_init_in_order(in_order: bool) {
    with_owner(|o| o.init_in_order = in_order);
}

/// Records the registers and lines as the search starts, after the model's start ran
pub fn started() {
    with_owner(|o| {
        o.start.clone_from(&o.registers);
        o.initial = Some(o.lines.len());
        o.writes = RowWrites::default();
    });
}

/// Starts row `row` of the search, a state of `level`. Rows start in order
pub(crate) fn start_row(row: u64, level: u64) {
    with_owner(|o| o.writes.start_row(&o.registers, row));
    set_level(level);
    expand_begin();
}

/// The registers as each of `rows` started, which are in order and no later than the last one
/// that did
pub(crate) fn registers_before(rows: &[u64]) -> Vec<RegisterFile> {
    with_owner(|o| o.writes.before(&o.start, rows))
}

/// The lines of the search so far, for the run that recovers it
pub(crate) fn save_lines() -> Result<Vec<u8>> {
    with_owner(|o| Ok(serde_json::to_vec(&(&o.lines, o.initial))?))
}

/// Makes this thread's search, whose Init ran again, print after the lines [`save_lines`] kept,
/// or after none where the check that saved them showed them
pub(crate) fn recover_lines(saved: Option<&[u8]>) -> Result<()> {
    let (lines, initial) = match saved {
        Some(saved) => serde_json::from_slice(saved)?,
        None => (Vec::new(), Some(0)),
    };
    with_owner(|o| (o.lines, o.initial) = (lines, initial));
    Ok(())
}

/// Keeps what the rows of the exit's path started from, for the check that walks it again
pub(crate) fn propose_path(rows: Vec<RowInputs>) {
    with_owner(|o| o.path = rows);
}

/// `f` as a rehearsal of one row of the search, a state of `level` that started from
/// `registers`
pub(crate) fn rehearse_row<T>(registers: RegisterFile, level: u64, f: impl FnOnce() -> T) -> T {
    rehearse(|| {
        with_owner(|o| o.registers = registers);
        set_level(level);
        expand_begin();
        f()
    })
}

/// `f`, which walks Init again and checks its states, as a rehearsal from the registers startup
/// left: `f` reads what it and its checks write, and nothing it does outlives it. `None` where
/// the model does not say what startup left
pub fn rehearse_init<T>(f: impl FnOnce() -> T) -> Option<T> {
    let startup = with_owner(|o| o.startup.clone())?;
    Some(rehearse(|| {
        with_owner(|o| {
            o.registers = startup;
            o.pending.clear();
        });
        set_level(0);
        expand_begin();
        f()
    }))
}

/// Marks where a depth-first search starts exploring behaviors of `depth` states
pub(crate) fn start_level(depth: u64) {
    with_owner(|o| o.levels.push((depth, o.lines.len())));
}

/// `row`, which expands a state for a depth-first search. What it printed goes where `cut` says
/// that it left an action before its last successor, as the check then makes the row's effects
pub(crate) fn cut_row<T>(row: impl FnOnce() -> T, cut: impl FnOnce(&T) -> bool) -> T {
    let before = LineMark::here();
    let row = row();
    if cut(&row) {
        before.drop_later();
    }
    row
}

/// A place among the lines the search proposes, none in a search that has no effects
pub(crate) struct LineMark(Option<usize>);

impl LineMark {
    pub(crate) fn here() -> Self {
        Self(thread(|t| match &t.authority {
            Authority::Owner(owner) => Some(owner.lines.len()),
            Authority::None | Authority::Reader(_) => None,
        }))
    }

    /// Drops the lines proposed after it
    pub(crate) fn drop_later(self) {
        if let Some(lines) = self.0 {
            with_owner(|o| o.lines.truncate(lines));
        }
    }
}

/// Expands a state for a search that takes the checks of a successor as `taking` says, not as the
/// walk runs them ([`generated`], [`checking`])
pub(crate) fn expanding<T>(taking: Taking, expand: impl FnOnce() -> T) -> T {
    struct Done;
    impl Drop for Done {
        fn drop(&mut self) {
            with_owner(|o| {
                if let Some(mut ahead) = o.ahead.take() {
                    ahead.drop_last(&mut o.registers);
                    ahead.drop_waiting(&mut o.registers);
                }
            });
        }
    }
    with_owner(|o| o.ahead = Some(Ahead::new(taking)));
    let _done = Done;
    expand()
}

/// `walk` over a state's successors, doing the effects `cut` holds, while every other action's
/// wait for its own walk
pub(crate) fn through_action<T>(cut: ActionCut, walk: impl FnOnce() -> T) -> T {
    struct Done;
    impl Drop for Done {
        fn drop(&mut self) {
            thread(|t| t.cut = ActionReplay::Search);
        }
    }
    thread(|t| t.cut = ActionReplay::Generating(cut));
    let _done = Done;
    walk()
}

/// Runs `f` on the checks a walk ran ahead, with the registers
fn ahead<T: Default>(f: impl FnOnce(&mut Ahead, &mut RegisterFile) -> T) -> T {
    thread(|t| match &mut t.authority {
        Authority::Owner(Owner { ahead: Some(ahead), registers, .. }) => f(ahead, registers),
        Authority::Owner(_) | Authority::None | Authority::Reader(_) => T::default(),
    })
}

/// A walk built a successor: what its checks did waits for it, or never happened where
/// the successor is not `mine` to check
pub(crate) fn generated(mine: bool) {
    ahead(|ahead, registers| if mine { ahead.built(registers) } else { ahead.drop_last(registers) });
}

/// Forgets the successors the search generated, as Next failed before it checked any
pub(crate) fn forget_generated() {
    ahead(|ahead, registers| ahead.drop_waiting(registers));
}

/// Checks the successors the search generated, each once [`check_next`] says it is next
pub(crate) fn checking<T>(check: impl FnOnce() -> T) -> T {
    struct Done;
    impl Drop for Done {
        fn drop(&mut self) {
            ahead(|ahead, _| ahead.set_checking(false));
        }
    }
    ahead(|ahead, _| ahead.set_checking(true));
    let _done = Done;
    check()
}

/// The search checks the next successor it generated
pub(crate) fn check_next() {
    let lines = ahead(|ahead, _| ahead.check_next());
    if !lines.is_empty() {
        with_owner(|o| o.lines.extend(lines));
    }
}

/// The next successor the search generated fails an invariant before TLC asks its constraints
pub(crate) fn fail_next() {
    let lines = ahead(Ahead::fail_next);
    if !lines.is_empty() {
        with_owner(|o| o.lines.extend(lines));
    }
}

/// `walk` over a state's successors, doing the effects of one action as [`through_action`] does,
/// with what the constraints of each successor it called [`generated`] printed instead of printing
/// it. The invariants it ran did nothing
pub(crate) fn generate<T>(cut: ActionCut, walk: impl FnOnce() -> T) -> (T, Vec<Vec<Line>>) {
    expanding(Taking::Constraints, || {
        let walked = through_action(cut, walk);
        (walked, ahead(|ahead, _| ahead.take_lines()))
    })
}

/// Prints what [`generate`] kept, as the search checks the successor
pub(crate) fn print(lines: &[Line]) {
    with_owner(|o| o.lines.extend_from_slice(lines));
}

/// Notes what the search uses from now on, until [`unwatch`]
pub(crate) fn watch() {
    with_owner(|o| o.watched = Some((Used::default(), o.lines.len())));
}

/// What the search used since [`watch`]
pub(crate) fn unwatch() -> Option<Used> {
    with_owner(|o| {
        let (mut used, from) = o.watched.take()?;
        used.lines = o.lines[from..].to_vec();
        Some(used)
    })
}

/// What an expansion did and read so far, set aside while another is nested in it
pub(crate) struct Nested {
    level: i64,
    done: HashSet<Site>,
    reads: Observations,
}

/// Starts the expansion of a state of `level` within another, which [`unnest`] goes back to
pub(crate) fn nest(level: u64) -> Nested {
    thread(|t| Nested {
        level: std::mem::replace(&mut t.level, level as i64),
        done: std::mem::take(&mut t.done),
        reads: std::mem::take(&mut t.reads),
    })
}

pub(crate) fn unnest(outer: Nested) {
    thread(|t| (t.level, t.done, t.reads) = (outer.level, outer.done, outer.reads));
}

/// Whether the walk read or wrote a register in another order than TLC in a way a value may show
pub(crate) fn collided() -> bool {
    ahead(|ahead, _| ahead.collided())
}

/// Puts the registers back to how the search started, to explore its states again in its
/// order with register writes on ([`Mute::Prints`])
pub fn replay_from_start() {
    with_owner(|o| {
        o.registers.clone_from(&o.start);
        o.pending.clear();
    });
}

/// Puts the registers back to the beginning of a trace replay: before Init's effects when the
/// search applied them in Init's order, which `start_through` then steps through again, else
/// to those Init left
pub fn replay_from_init() {
    if !with_owner(|o| o.init_in_order) {
        return replay_from_start();
    }
    with_owner(|o| {
        o.registers.clear();
        o.pending = o.init.iter().cloned().collect();
    });
}

/// `f` as a rehearsal of the search's next steps, with no lasting effect: nothing prints, and
/// register writes, Init's recorded effects done as `f` passes them and this thread's effects
/// and reads already done for the state it expands all happen, so `f` reads the registers the
/// search will read there, but are as they were once `f` returns
pub fn rehearse<T>(f: impl FnOnce() -> T) -> T {
    let copy = thread(|t| Thread {
        authority: match &t.authority {
            Authority::None => Authority::None,
            Authority::Reader(registers) => Authority::Reader(Arc::clone(registers)),
            Authority::Owner(owner) => Authority::Owner(owner.rehearsal()),
        },
        refused: false,
        read_lent: false,
        mute: Mute::Prints,
        effects: t.effects,
        level: t.level,
        level_reads: t.level_reads,
        cut: t.cut,
        done: t.done.clone(),
        reads: t.reads.clone(),
        inputs: t.inputs.clone(),
        print: Print::default(),
        recording: None,
    });
    let _restore = Restore(THREAD.replace(copy));
    f()
}

/// The registers now, to put back with [`restore`]
pub fn snapshot() -> RegisterFile {
    with_owner(|o| o.registers.clone())
}

/// Sets the registers to `r`
pub fn restore(r: &RegisterFile) {
    with_owner(|o| o.registers.clone_from(r));
}

impl Thread {
    /// Whether the effect at `site` happens now: one numbered 0 always does, another only the
    /// first time while expanding one state
    fn fresh(&mut self, site: Site) -> bool {
        let fx = site.fx;
        match self.cut {
            ActionReplay::Through(0) => return false,
            ActionReplay::Through(warpspec_abi::trace_recovery::ALL_NUMBERED_EFFECTS) if fx != 0 => {}
            ActionReplay::Through(cut) if fx == 0 || fx & !CHECK_EFFECT > u64::from(cut) => return false,
            ActionReplay::Generating(_) if self.waits(fx) => return false,
            ActionReplay::Search | ActionReplay::Through(_) | ActionReplay::Generating(_) => {}
        }
        fx == 0 || self.done.insert(site)
    }

    /// Whether `fx` belongs to another action than the one being generated
    fn waits(&self, fx: u64) -> bool {
        matches!(self.cut, ActionReplay::Generating(cut) if fx != 0 && !cut.holds(fx))
    }

    /// The search the effect at `site` belongs to where it happens now, which `happens` tells from
    /// a replay. None for a repeat, and for a worker that may not
    fn effect(&mut self, site: Site, happens: impl FnOnce(Mute) -> bool) -> Option<&mut Owner> {
        match &self.authority {
            Authority::Owner(_) if !happens(self.mute) => return None,
            Authority::Owner(_) => {}
            Authority::Reader(_) => {
                self.refused = true;
                return None;
            }
            Authority::None => no_authority(),
        }
        if !self.fresh(site) {
            return None;
        }
        match &mut self.authority {
            Authority::Owner(owner) => Some(owner),
            Authority::None | Authority::Reader(_) => unreachable!("matched above"),
        }
    }

    fn register(&self, i: i64) -> Option<i64> {
        match &self.authority {
            Authority::Owner(owner) => owner.registers.get(&i).copied(),
            Authority::Reader(registers) => registers.get(&i).copied(),
            Authority::None => no_authority(),
        }
    }

    fn committed(&mut self) {
        self.effects = self.effects.saturating_add(1);
    }

    /// Register `i` now. While [`record_start`] keeps the model's start's writes for the search
    /// to do later, the start reads the last value it wrote to `i` itself: TLC evaluates the
    /// ASSUMEs and Init in order, so a read after a write sees it, and a value the start computes
    /// from it is the one recorded, which a replay of the recorded writes cannot fix afterwards
    fn current(&self, i: i64) -> Option<i64> {
        let written = self.recording.as_ref().and_then(|kept| {
            kept.iter().rev().find_map(|(_, e)| match *e {
                Effect::Set(j, v) if j == i => Some(v),
                _ => None,
            })
        });
        written.or_else(|| self.register(i))
    }

    /// Register `i` now, as the search itself reads it
    fn observe(&mut self, fx: u64, i: i64) -> Option<i64> {
        if let Authority::Owner(owner) = &mut self.authority {
            owner.needs_worker();
            if let Some(ahead) = &mut owner.ahead {
                ahead.uses(By::of(fx), i, Use::Read);
            }
            if let Some((used, _)) = &mut owner.watched {
                used.read(By::of(fx), i);
            }
        } else {
            self.read_lent = true;
        }
        self.current(i)
    }

    /// Register `i` as read at `site`: read once per state expanded, which the slots that share
    /// the read see alike, and afresh for number 0
    fn read(&mut self, site: Site, i: i64) -> Option<i64> {
        let fx = site.fx;
        if fx == 0 {
            return match &self.inputs {
                Inputs::Live => self.observe(fx, i),
                // a rebuild's registers start empty, so they hold only what it wrote
                Inputs::Saved(_) => {
                    let own = self.register(i);
                    if own.is_none() {
                        self.inputs = Inputs::Missing;
                    }
                    own
                }
                Inputs::Missing => None,
            };
        }
        if self.waits(fx) {
            return self.current(i);
        }
        if let Some(Observation::Register { key, value }) = self.reads.get(&site)
            && *key == i
        {
            return *value;
        }
        let v = match &self.inputs {
            Inputs::Live => self.observe(fx, i),
            Inputs::Saved(saved) => match saved.reads.get(&site) {
                Some(Observation::Register { key, value }) if *key == i => *value,
                Some(Observation::Register { .. } | Observation::Draw { .. }) | None => {
                    self.inputs = Inputs::Missing;
                    return None;
                }
            },
            Inputs::Missing => return None,
        };
        self.reads.insert(site, Observation::Register { key: i, value: v });
        v
    }

    /// The index of a fresh draw at `site` from a set of `bound`
    fn draw(&mut self, site: Site, bound: NonZeroU32) -> Option<u32> {
        if self.recording.is_some() {
            return None;
        }
        if let Authority::Owner(Owner { draws: None, .. }) = &self.authority {
            return None;
        }
        let owner = self.effect(site, |mute| mute == Mute::Off)?;
        let index = owner.draws.as_mut()?(bound);
        if index >= bound.get() {
            return None;
        }
        self.committed();
        Some(index)
    }
}

/// A model evaluated on a thread no search gave any authority, which no answer may rest on
fn no_authority() -> ! {
    panic!("TLC's runtime operators ran outside a search")
}

/// `TLCGet("level")` where the model expands a state: that state's level
pub fn level() -> i64 {
    thread(|t| {
        t.level_reads = t.level_reads.wrapping_add(1);
        t.level
    })
}

/// How often the model read the level on this thread
pub(crate) fn level_reads() -> u64 {
    thread(|t| t.level_reads)
}

/// Starts the expansion of a state
pub fn expand_begin() -> u64 {
    thread(|t| {
        t.done.clear();
        t.reads.clear();
    });
    0
}

/// Inputs consumed by an expansion, including shared prefixes
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpansionReads {
    level: i64,
    reads: Observations,
}

impl ExpansionReads {
    /// Save one expansion's observations for a diagnostic walk
    pub fn current() -> Self {
        thread(|t| Self { level: t.level, reads: t.reads.clone() })
    }

    /// Rebuild this expansion with no visible effects, refusing any unsaved input. Each
    /// numbered site sees what it saw in the search, whichever slots the rebuild walks and in
    /// whatever order; a site that consumes another input than it saved, or one never saved,
    /// makes the rebuild `None`. An unnumbered read sees only what the rebuild itself wrote:
    /// the search read the live registers there, which later states may have changed since,
    /// so one the rebuild did not write makes it `None` too
    pub fn replay<T>(&self, run: impl FnOnce() -> T) -> Option<T> {
        rehearse(|| {
            thread(|t| {
                // a rebuild nested in a recovery's action cut still rebuilds the whole expansion
                *t = Thread {
                    authority: Authority::Owner(Owner::default()),
                    mute: Mute::Prints,
                    level: self.level,
                    inputs: Inputs::Saved(self.clone()),
                    ..Thread::default()
                };
            });
            let result = run();
            thread(|t| matches!(t.inputs, Inputs::Saved(_))).then_some(result)
        })
    }
}

/// Install the search worker's element index stream after [`begin`]
pub fn set_draw_source(source: impl FnMut(NonZeroU32) -> u32 + 'static) {
    with_owner(|o| o.draws = Some(Box::new(source)));
}

/// Draw once per numbered site, or return `u32::MAX` for an unavailable element
/// (empty set, missing stream or missing replay input). A rebuild ([`ExpansionReads::replay`])
/// gives a numbered site the index it drew in the search, and refuses an unnumbered draw, a
/// site that saved none, or one that draws from a set of another size, an empty one included
pub extern "C" fn draw(fx: u64, bound: u32) -> u32 {
    let bound = NonZeroU32::new(bound);
    let site = Site { fx, at: 0 };
    thread(|t| {
        if let Some(Observation::Draw { bound: size, index }) = t.reads.get(&site)
            && Some(*size) == bound
        {
            return *index;
        }
        let (bound, index) = match &t.inputs {
            // no expansion saves an unnumbered draw, an empty set's included
            Inputs::Saved(_) if fx == 0 => {
                t.inputs = Inputs::Missing;
                return u32::MAX;
            }
            Inputs::Saved(saved) => match (saved.reads.get(&site).copied(), bound) {
                (Some(Observation::Draw { bound: size, index }), Some(bound)) if size == bound => (bound, index),
                // the search met the same empty set here and drew nothing
                (None, None) => return u32::MAX,
                (Some(Observation::Register { .. } | Observation::Draw { .. }) | None, Some(_) | None) => {
                    t.inputs = Inputs::Missing;
                    return u32::MAX;
                }
            },
            Inputs::Live => {
                let Some(bound) = bound else { return u32::MAX };
                let Some(index) = t.draw(site, bound) else { return u32::MAX };
                (bound, index)
            }
            Inputs::Missing => return u32::MAX,
        };
        if fx != 0 {
            t.reads.insert(site, Observation::Draw { bound, index });
        }
        index
    })
}

/// Whether register `i` is set, as read `fx` at place `at` in the loops around it
pub fn reg_has(fx: u64, at: u64, i: i64) -> bool {
    thread(|t| t.read(Site { fx, at }, i)).is_some()
}

/// Register `i` as read `fx` at place `at`, 0 when it is not set, which the model checks first
/// with [`reg_has`]
pub fn reg_get(fx: u64, at: u64, i: i64) -> i64 {
    thread(|t| t.read(Site { fx, at }, i)).unwrap_or(0)
}

fn collect_start(start: impl FnOnce()) -> Vec<(u64, Effect)> {
    struct Restore(Option<Vec<(u64, Effect)>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            thread(|t| t.recording = self.0.take());
        }
    }
    let _restore = Restore(thread(|t| t.recording.replace(Vec::new())));
    start();
    thread(|t| t.recording.take()).expect("startup records its effects")
}

/// Runs the model's start, `start`, keeping Init's effects rather than doing them, for the
/// search to do in Init's order with [`start_through`] and [`start_rest`]. The first `seeds` of
/// them are startup's, where the model counts them
pub fn record_start(start: fn(), seeds: Option<usize>) {
    let done = collect_start(start);
    with_owner(|o| {
        o.startup = seeds.map(|seeds| {
            let mut left = RegisterFile::new();
            for (_, effect) in done.iter().take(seeds) {
                if let Effect::Set(key, value) = effect {
                    left.insert(*key, *value);
                }
            }
            left
        });
        o.pending = done.iter().cloned().collect();
        o.init = Arc::new(done);
    });
}

/// Does Init's recorded effects numbered at most `cut`, computed from the initial state's place
/// in Init's order through [`InitReplay::effects_through`](crate::generated::InitReplay::effects_through):
/// TLC does them as it generates that state or those before it. What is muted is dropped, as a
/// halted search does nothing after its failure
pub(crate) fn start_through(cut: EffectCut) {
    let mute = muted();
    with_owner(|o| {
        while let Some((_, e)) = o.pending.pop_front_if(|(fx, _)| *fx & !CHECK_EFFECT <= cut.0) {
            o.start_effect(mute, e);
        }
    });
}

/// Does Init's own recorded effects, in order, and leaves the CONSTRAINT's on its states
/// ([`CHECK_EFFECT`]) for [`start_through`] as the search checks each state: TLC's `-dfid`
/// computes all of Init before it checks any state
pub(crate) fn start_init_own() {
    let mute = muted();
    with_owner(|o| {
        let (own, checks): (VecDeque<_>, VecDeque<_>) = o.pending.drain(..).partition(|&(fx, _)| fx & CHECK_EFFECT == 0);
        o.pending = checks;
        for (_, e) in own {
            o.start_effect(mute, e);
        }
    });
}

/// Whether Init's effects, as [`record_start`] kept them, write a register past the first
/// `seeds`, which startup set before Init
pub fn init_writes(seeds: usize) -> bool {
    with_owner(|o| o.init.iter().skip(seeds).any(|(_, e)| matches!(e, Effect::Set(..))))
}

/// Whether Init's effects, as [`record_start`] kept them, print a line
pub fn init_prints() -> bool {
    with_owner(|o| o.init.iter().any(|(_, e)| matches!(e, Effect::Print(_))))
}

/// Does the rest of Init's recorded effects, once the search has checked Init's states
pub fn start_rest() {
    start_through(EffectCut::ALL);
}

/// `TLCSet(i, v)` where `on`
pub fn reg_set(on: bool, fx: u64, at: u64, i: i64, v: i64) -> u64 {
    if on {
        thread(|t| {
            if let Some(kept) = &mut t.recording {
                kept.push((fx, Effect::Set(i, v)));
            } else if let Some(owner) = t.effect(Site { fx, at }, |mute| mute != Mute::All) {
                owner.set(fx, i, v);
                if t.mute == Mute::Off {
                    t.committed();
                }
            }
        });
    }
    0
}

/// Starts a print, which happens where `on`
pub fn pr_begin(on: bool, fx: u64, at: u64) -> u64 {
    thread(|t| {
        // the model's start keeps every print it reaches, muted or not, as the search does
        // them later
        let keeps = on && t.recording.is_some();
        let prints = on && !keeps && t.effect(Site { fx, at }, |mute| mute == Mute::Off).is_some();
        if prints {
            t.committed();
        }
        t.print.on = keeps || prints;
        t.print.fx = fx;
        t.print.parts.clear();
        t.print.cur.clear();
    });
    TOK
}

/// Every piece of a print returns this, which the model passes to the next piece so the
/// pieces stay in order
const TOK: u64 = 0;

/// The first `n` bytes of `word`, little-endian, where `on`
pub fn pr_text(_tok: u64, on: bool, word: u64, n: u32) -> u64 {
    thread(|t| {
        if t.print.on && on {
            let n = (n as usize).min(8);
            t.print.cur.extend_from_slice(&word.to_le_bytes()[..n]);
        }
    });
    TOK
}

/// Integer `v`, where `on`
pub fn pr_int(_tok: u64, on: bool, v: i64) -> u64 {
    thread(|t| {
        if t.print.on && on {
            t.print.cur.extend_from_slice(v.to_string().as_bytes());
        }
    });
    TOK
}

/// Ends `Print`'s first value
pub fn pr_next(_tok: u64, _on: bool) -> u64 {
    thread(|t| {
        if t.print.on {
            t.print.value_done();
        }
    });
    TOK
}

/// Ends the print, which the search then holds
pub fn pr_end(_tok: u64, _on: bool) -> u64 {
    thread(|t| {
        if !std::mem::take(&mut t.print.on) {
            return;
        }
        t.print.value_done();
        let line = std::mem::take(&mut t.print.parts);
        match (&mut t.recording, &mut t.authority) {
            (Some(kept), _) => kept.push((t.print.fx, Effect::Print(line))),
            (None, Authority::Owner(owner)) => owner.print(t.print.fx, line),
            (None, Authority::None | Authority::Reader(_)) => unreachable!("only an owner's print is on"),
        }
    });
    TOK
}

/// `run` and the lines it printed, which the search does not keep
pub(crate) fn capture<T>(run: impl FnOnce() -> T) -> (T, Vec<Line>) {
    struct Outer(Vec<Line>);
    impl Drop for Outer {
        fn drop(&mut self) {
            with_owner(|o| o.lines = std::mem::take(&mut self.0));
        }
    }
    let _outer = Outer(with_owner(|o| std::mem::take(&mut o.lines)));
    let result = run();
    (result, with_owner(|o| std::mem::take(&mut o.lines)))
}

impl RecoveryEffects {
    /// Operations of Init itself, excluding ASSUMEs and initial-state checks
    fn init(self) -> Vec<Effect> {
        with_owner(|o| {
            o.init.iter().skip(self.seeds).filter(|(fx, _)| fx & CHECK_EFFECT == 0).map(|(_, e)| e.clone()).collect()
        })
    }

    pub(crate) fn active(self) -> bool {
        !self.through.is_empty() || !self.init().is_empty()
    }

    pub(crate) fn recover_init(self) -> bool {
        if self.init_reads {
            // Init was evaluated against the ASSUME seeds, not its own final writes
            let seeds = with_owner(|o| {
                o.init.iter().take(self.seeds).filter_map(|(_, e)| match e {
                    Effect::Set(i, value) => Some((*i, *value)),
                    Effect::Print(_) => None,
                }).collect()
            });
            if snapshot() != seeds { return false; }
        }
        let mute = muted();
        for e in self.init() {
            with_owner(|o| o.start_effect(mute, e));
        }
        true
    }

    pub(crate) fn recover_action(self, slot: u32, level: u64, run: impl FnOnce()) -> bool {
        let Some(&cut) = self.through.get(slot as usize) else { return false };
        struct Restore(ActionReplay, Mute);
        impl Drop for Restore {
            fn drop(&mut self) {
                thread(|t| t.cut = self.0);
                mute(self.1);
            }
        }
        let previous = thread(|t| std::mem::replace(&mut t.cut, ActionReplay::Through(cut)));
        let _restore = Restore(previous, mute(Mute::Off));
        expand_begin();
        at_level(level, run);
        true
    }
}

/// Commit the entire recovery together, never a partial pass or a diagnostic walk
pub(crate) fn recover<T>(run: impl FnOnce() -> Option<T>) -> Option<T> {
    let (verified, lines) = capture_recovery(run)?;
    with_owner(|o| o.lines.extend(lines));
    Some(verified)
}

/// Keep the call-stack pass separate from the worker's earlier prints
pub(crate) fn capture_recovery<T>(run: impl FnOnce() -> Option<T>) -> Option<(T, Vec<Line>)> {
    struct Recovery {
        before: Option<RegisterFile>,
        was: Mute,
    }
    impl Drop for Recovery {
        fn drop(&mut self) {
            mute(self.was);
            if let Some(before) = &self.before { restore(before); }
        }
    }
    let mut recovery = Recovery { before: Some(snapshot()), was: mute(Mute::Off) };
    let (verified, lines) = capture(run);
    let verified = verified?;
    recovery.before = None;
    drop(recovery);
    Some((verified, lines))
}

/// The runtime as C function pointers, in the order of the model ABI's `ws_runtime`
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Hooks {
    pub level: extern "C" fn() -> i64,
    pub reg_has: extern "C" fn(u64, u64, i64) -> bool,
    pub reg_get: extern "C" fn(u64, u64, i64) -> i64,
    pub reg_set: extern "C" fn(bool, u64, u64, i64, i64) -> u64,
    pub pr_begin: extern "C" fn(bool, u64, u64) -> u64,
    pub pr_text: extern "C" fn(u64, bool, u64, u32) -> u64,
    pub pr_int: extern "C" fn(u64, bool, i64) -> u64,
    pub pr_next: extern "C" fn(u64, bool) -> u64,
    pub pr_end: extern "C" fn(u64, bool) -> u64,
    pub expand_begin: extern "C" fn() -> u64,
}

mod c {
    pub extern "C" fn level() -> i64 {
        super::level()
    }
    pub extern "C" fn reg_has(fx: u64, at: u64, i: i64) -> bool {
        super::reg_has(fx, at, i)
    }
    pub extern "C" fn reg_get(fx: u64, at: u64, i: i64) -> i64 {
        super::reg_get(fx, at, i)
    }
    pub extern "C" fn reg_set(on: bool, fx: u64, at: u64, i: i64, v: i64) -> u64 {
        super::reg_set(on, fx, at, i, v)
    }
    pub extern "C" fn pr_begin(on: bool, fx: u64, at: u64) -> u64 {
        super::pr_begin(on, fx, at)
    }
    pub extern "C" fn pr_text(t: u64, on: bool, w: u64, n: u32) -> u64 {
        super::pr_text(t, on, w, n)
    }
    pub extern "C" fn pr_int(t: u64, on: bool, v: i64) -> u64 {
        super::pr_int(t, on, v)
    }
    pub extern "C" fn pr_next(t: u64, on: bool) -> u64 {
        super::pr_next(t, on)
    }
    pub extern "C" fn pr_end(t: u64, on: bool) -> u64 {
        super::pr_end(t, on)
    }
    pub extern "C" fn expand_begin() -> u64 {
        super::expand_begin()
    }
}

/// The runtime for code built outside the runner
pub static HOOKS: Hooks = Hooks {
    level: c::level,
    reg_has: c::reg_has,
    reg_get: c::reg_get,
    reg_set: c::reg_set,
    pr_begin: c::pr_begin,
    pr_text: c::pr_text,
    pr_int: c::pr_int,
    pr_next: c::pr_next,
    pr_end: c::pr_end,
    expand_begin: c::expand_begin,
};

#[cfg(test)]
pub(crate) mod test_support {
    /// This test's thread as the owner of a new search, until the guard drops
    pub(crate) fn runtime_alone() -> super::Ending {
        super::begin();
        super::Ending::guard()
    }
}

#[cfg(test)]
mod tests {
    use super::test_support::runtime_alone;
    use super::*;

    fn print(fx: u64, v: i64) {
        let token = pr_begin(true, fx, 0);
        let token = pr_int(token, true, v);
        pr_end(token, true);
    }

    fn lines(text: &[&str]) -> Vec<Line> {
        text.iter().map(|v| vec![(*v).to_owned()]).collect()
    }

    /// The prints of a search that never got past Init
    fn initial(lines: Vec<Line>) -> ProposedPrints {
        ProposedPrints { initial: lines, search: None }
    }

    #[test]
    fn prints_say_which_part_of_the_search_made_them() {
        let _runtime = runtime_alone();
        print(0, 1);
        started();
        start_level(1);
        print(0, 2);
        start_level(2);
        print(0, 3);
        assert_eq!(finish().unwrap().prints, ProposedPrints {
            initial: lines(&["1"]),
            search: Some(SearchPrints { lines: lines(&["2", "3"]), levels: vec![(1, 0), (2, 1)] }),
        });
    }

    /// One action's two successors, each pruned or kept by a CONSTRAINT that prints `10 + n`, between
    /// Next's prints `1`, `2` and `3`
    fn two_successors() {
        expand_begin();
        through_action(ActionCut::through(3), || {
            for n in 1..=2 {
                print(n, n as i64);
                print(n | CHECK_EFFECT, 10 + n as i64);
                generated(true);
            }
            print(3, 3);
            // a later action's print waits for its own walk
            print(4, 4);
        });
    }

    #[test]
    fn a_depth_first_action_is_checked_once_all_of_it_is_generated() {
        let _runtime = runtime_alone();
        expanding(Taking::Later, || {
            two_successors();
            checking(|| {
                for n in 1..=2 {
                    check_next();
                    print(0, 20 + n);
                }
            });
            assert!(!collided());
        });
        assert_eq!(finish().unwrap().prints, initial(lines(&["1", "2", "3", "11", "21", "12", "22"])));
    }

    /// A random walk tries the actions in the order it draws, so a later one can run first
    #[test]
    fn an_action_walked_alone_does_its_own_effects() {
        let walk = || {
            expand_begin();
            reg_set(true, 1, 0, 1, 5);
            print(2, 2);
            reg_set(true, 3, 0, 2, 7);
            print(4, 4);
        };
        let made = |cuts: &[ActionCut]| {
            let _runtime = runtime_alone();
            for cut in cuts {
                expanding(Taking::Later, || through_action(*cut, walk));
            }
            let made = finish().unwrap();
            (made.registers, made.prints)
        };
        let (first, second) = (ActionCut { after: 0, last: 2 }, ActionCut { after: 2, last: 4 });
        assert_eq!(made(&[second]), (vec![(2, 7)], initial(lines(&["4"]))));
        assert_eq!(made(&[second, first]), (vec![(1, 5), (2, 7)], initial(lines(&["4", "2"]))));
        assert_eq!(made(&[ActionCut::ALL]), (vec![(1, 5), (2, 7)], initial(lines(&["2", "4"]))));
    }

    #[test]
    fn successors_never_checked_leave_no_effect_of_their_checks() {
        let _runtime = runtime_alone();
        expanding(Taking::Later, || {
            expand_begin();
            reg_set(true, 1, 0, 1, 5);
            // another action's successor, which its own walk checks
            reg_set(true, 0, 0, 2, 7);
            print(0, 9);
            generated(false);
            reg_set(true, 0, 0, 2, 8);
            reg_set(true, 0, 0, 3, 8);
            generated(true);
            forget_generated();
            assert!(!collided());
        });
        let made = finish().unwrap();
        assert_eq!(made.registers, [(1, 5)]);
        assert_eq!(made.prints, initial(Vec::new()));
    }

    #[test]
    fn a_register_shared_out_of_tlc_s_order_is_seen() {
        let shared = |next: fn(), check: fn(), last: fn()| {
            let _runtime = runtime_alone();
            expanding(Taking::Later, || {
                expand_begin();
                next();
                check();
                generated(true);
                last();
                collided()
            })
        };
        let nothing = || {};
        let next_writes = || { reg_set(true, 1, 0, 1, 5); };
        let next_reads = || { reg_get(2, 0, 1); };
        let check_writes = || { reg_set(true, 0, 0, 1, 6); };
        let check_reads = || { reg_get(0, 0, 1); };
        assert!(!shared(next_writes, check_reads, nothing));
        assert!(!shared(next_writes, check_writes, nothing));
        assert!(!shared(nothing, check_reads, next_reads));
        assert!(shared(nothing, check_reads, next_writes));
        assert!(shared(nothing, check_writes, next_reads));
        assert!(shared(nothing, check_writes, next_writes));
        // the first successor's invariant, which TLC evaluates before the second's CONSTRAINT
        let invariant = |check: fn()| {
            checking(|| {
                check_next();
                check();
            });
        };
        let _runtime = runtime_alone();
        expanding(Taking::Later, || {
            generated(true);
            reg_get(0, 0, 1);
            generated(true);
            invariant(|| { reg_get(0, 0, 1); });
            assert!(!collided());
        });
        expanding(Taking::Later, || {
            generated(true);
            reg_get(0, 0, 1);
            generated(true);
            invariant(|| { reg_set(true, 0, 0, 1, 2); });
            assert!(collided());
        });
    }

    #[test]
    fn no_runtime_operation_reaches_the_world_or_another_run() {
        let file = include_str!("rt.rs").replace("\r\n", "\n");
        let (source, _) = file.split_once("\n#[cfg(test)]").unwrap();
        let compact: String = source.lines()
            .filter(|line| !line.trim_start().starts_with("//"))
            .flat_map(str::split_whitespace).collect();
        for direct in ["std::fs", "fs::write", "OpenOptions", "File::create", "std::process",
                       "Command::new", "SystemTime::now", "Instant::now", "std::io",
                       "stdout", ".write_all(", "println!", "print!", "writeln!", "write!",
                       "Mutex", "Atomic", "OnceLock", "LazyLock"] {
            assert!(!compact.contains(direct), "direct or shared runtime state: {direct}");
        }
    }

    #[test]
    fn checks_read_each_slot_once_and_replay_without_effects() {
        let _runtime = runtime_alone();
        set_level(3);
        reg_set(true, 0, 0, 1, 4);
        let mut draws = [2, 9, 6].into_iter();
        set_draw_source(move |_| draws.next().unwrap_or(u32::MAX));
        let run = || {
            expand_begin();
            let before = reg_get(1, 0, 1);
            let first = draw(2, 10);
            reg_set(true, 3, 0, 1, 5);
            let token = pr_begin(true, 4, 0);
            let token = pr_int(token, true, before);
            let token = pr_next(token, true);
            let token = pr_int(token, true, reg_get(5, 0, 1));
            pr_end(token, true);
            assert_eq!(reg_get(1, 0, 1), before);
            assert_eq!(draw(2, 10), first);
            // an unnumbered read sees this expansion's write, afresh each time
            (before, first, reg_get(0, 0, 1))
        };
        let result = run();
        let saved = ExpansionReads::current();
        reg_set(true, 0, 0, 1, 77);
        let n = effects();
        assert_eq!(saved.replay(run), Some(result));
        // a site that reads another register, draws from a set of another size (an empty
        // one included), consumes another kind of input or saved none diverges
        assert_eq!(saved.replay(|| reg_get(1, 0, 2)), None);
        assert_eq!(saved.replay(|| draw(2, 11)), None);
        assert_eq!(saved.replay(|| draw(2, 0)), None);
        assert_eq!(saved.replay(|| draw(1, 10)), None);
        assert_eq!(saved.replay(|| reg_get(2, 0, 1)), None);
        assert_eq!(saved.replay(|| draw(7, 0)), Some(u32::MAX));
        // no unnumbered draw is saved, so a rebuild cannot make one
        assert_eq!(saved.replay(|| draw(0, 10)), None);
        // each numbered site sees what it saw, whichever slots the rebuild walks first
        assert_eq!(saved.replay(|| (reg_get(5, 0, 1), draw(2, 10), reg_get(1, 0, 1))), Some((5, 2, 4)));
        // a rebuild inside a recovery's action cut still does every write of the expansion
        let cut = thread(|t| std::mem::replace(&mut t.cut, ActionReplay::Through(0)));
        assert_eq!(saved.replay(run), Some(result));
        thread(|t| t.cut = cut);
        assert_eq!(effects(), n);
        assert_eq!(reg_get(0, 0, 1), 77);
        assert_eq!(draw(0, 10), 9);
        assert_eq!(result, (4, 2, 5));
        assert_eq!(finish().unwrap(), ProposedEffects {
            registers: vec![(1, 77)],
            after_init: None,
            prints: initial(vec![vec!["4".into(), "5".into()]]),
            rows: PathRows::Unsaid,
        });
        begin();
        assert_eq!(draw(1, 10), u32::MAX);
    }

    #[test]
    fn unnumbered_reads_between_slots_are_not_saved() {
        let _runtime = runtime_alone();
        set_level(2);
        reg_set(true, 0, 0, 1, 4);
        // slot 1, an invariant checked inline, then slot 2, as `successors` runs them
        let search = |inline: bool| {
            expand_begin();
            let a = reg_get(1, 0, 1);
            let checked = inline.then(|| reg_get(0, 0, 1));
            let b = reg_get(2, 0, 1);
            (a, checked, b)
        };
        assert_eq!(search(true), (4, Some(4), 4));
        let saved = ExpansionReads::current();
        let seen = Observation::Register { key: 1, value: Some(4) };
        assert_eq!(saved.reads, [1, 2].map(|fx| (Site { fx, at: 0 }, seen)).into());
        // a pruned successor's walk that skips the inline check reads what the search did
        search(false);
        assert_eq!(ExpansionReads::current(), saved);
        // a kept state's build walks slot 2 alone
        assert_eq!(saved.replay(|| reg_get(2, 0, 1)), Some(4));
        assert_eq!(saved.replay(|| search(false)), Some((4, None, 4)));
        // the inline check read the live registers, which no rebuild sees
        assert_eq!(saved.replay(|| search(true)), None);
        // invariant checks outside any expansion leave nothing behind
        expand_begin();
        set_draw_source(|_| 1);
        for _ in 0..1000 {
            assert_eq!(reg_get(0, 0, 1), 4);
            assert_eq!(draw(0, 10), 1);
        }
        assert!(ExpansionReads::current().reads.is_empty());
    }

    #[test]
    fn each_iteration_of_a_loop_does_its_effect_and_reads_once() {
        let _runtime = runtime_alone();
        reg_set(true, 0, 0, 1, 0);
        expand_begin();
        // a walk runs the loop again to build each of its successors
        let walk = || [0, 1, 2].map(|at| {
            let n = reg_get(1, at, 1);
            reg_set(true, 2, at, 1, n + 1);
            n
        });
        assert_eq!([walk(), walk()], [[0, 1, 2]; 2]);
        assert_eq!(snapshot(), RegisterFile::from([(1, 3)]));
        let saved = ExpansionReads::current();
        assert_eq!(saved.replay(walk), Some([0, 1, 2]));
        assert_eq!(saved.replay(|| reg_get(1, 3, 1)), None);
        // an action's recovery does its own iterations and no later action's
        let effects = RecoveryEffects { seeds: 0, init_reads: false, through: &[2, 5], checks: CheckUses::default(), revisits: None };
        assert!(effects.recover_action(0, 1, || {
            walk();
            reg_set(true, 4, 1, 1, 9);
        }));
        assert_eq!(snapshot(), RegisterFile::from([(1, 6)]));
    }

    #[test]
    fn rebuilds_read_only_saved_inputs_and_their_own_writes() {
        let _runtime = runtime_alone();
        reg_set(true, 0, 0, 1, 4);
        expand_begin();
        assert_eq!(reg_get(1, 0, 1), 4);
        let saved = ExpansionReads::current();
        // a later state writes the register live after the expansion was saved
        reg_set(true, 0, 0, 1, 77);
        assert_eq!(saved.replay(|| reg_get(1, 0, 1)), Some(4));
        for unnumbered in [|| reg_get(0, 0, 1), || i64::from(reg_has(0, 0, 1))] {
            assert_eq!(saved.replay(unnumbered), None);
        }
        // the search drew nothing unnumbered from an empty set either
        assert_eq!(saved.replay(|| draw(0, 0)), None);
        // what the rebuild wrote itself it reads back, and the live register stays
        assert_eq!(saved.replay(|| { reg_set(true, 0, 0, 1, 5); reg_get(0, 0, 1) }), Some(5));
        assert_eq!(reg_get(0, 0, 1), 77);
    }

    #[test]
    fn a_rehearsal_leaves_the_search_as_it_was() {
        let _runtime = runtime_alone();
        fn start() {
            reg_set(true, 1, 0, 3, 9);
            print(2, 7);
        }
        record_start(start, None);
        let pending = || with_owner(|o| o.pending.clone());
        let init = pending();
        assert_eq!(init, [(1, Effect::Set(3, 9)), (2, Effect::Print(vec!["7".into()]))]);
        let seen = rehearse(|| {
            start_rest();
            print(0, 1);
            halt();
            (snapshot(), halted())
        });
        assert_eq!(seen, (RegisterFile::from([(3, 9)]), true));
        assert!(!halted());
        assert_eq!(pending(), init);
        assert_eq!(snapshot(), RegisterFile::new());
        // a halted search stays halted through a rehearsal, which still writes its own copy
        halt();
        assert_eq!(rehearse(|| { start_rest(); snapshot() }), RegisterFile::from([(3, 9)]));
        assert!(halted());
        assert_eq!(finish(), Some(ProposedEffects::default()));
    }

    #[test]
    fn a_check_made_again_prints_nothing_and_its_halt_stays() {
        let _runtime = runtime_alone();
        let quiet = std::panic::catch_unwind(|| again(|| -> () { panic!("a failing check") }));
        assert!(quiet.is_err());
        assert!(!halted());
        again(|| print(0, 3));
        print(0, 4);
        again(halt);
        assert!(halted());
        print(0, 5);
        assert_eq!(finish().unwrap().prints, initial(lines(&["4"])));
    }

    #[test]
    fn a_second_walk_of_init_starts_from_startup_and_leaves_nothing() {
        let _runtime = runtime_alone();
        // startup sets register 2 alone
        fn start() {
            reg_set(true, 1, 0, 2, 7);
        }
        // a state of Init writes what it read, then a check of that state does
        let init = || {
            let first = (reg_has(0, 0, 1), reg_get(0, 0, 2));
            reg_set(true, 0, 0, 1, 10);
            print(0, 1);
            reg_set(true, 0, 0, 2, reg_get(0, 0, 1) + 1);
            (first, reg_get(0, 0, 1), reg_get(0, 0, 2))
        };
        record_start(start, Some(1));
        start_rest();
        let walked = init();
        started();
        reg_set(true, 0, 0, 1, 99);
        set_level(5);
        let (found, effects) = (snapshot(), thread(|t| t.effects));

        assert_eq!(rehearse_init(init), Some(walked));
        assert_eq!(walked, ((false, 7), 10, 11));
        assert_eq!(rehearse_init(|| { init(); started(); halt(); }), Some(()));
        assert!(std::panic::catch_unwind(|| rehearse_init(|| { init(); panic!("Init raises") })).is_err());

        assert_eq!((snapshot(), thread(|t| t.effects), level(), halted()), (found, effects, 5, false));
        replay_from_start();
        assert_eq!(snapshot(), RegisterFile::from([(1, 10), (2, 11)]));
        assert_eq!(finish().unwrap().prints, initial(lines(&["1"])));
    }

    #[test]
    fn a_register_used_before_its_worker_runs_is_told_once() {
        let _runtime = runtime_alone();
        fn start() {
            print(1, 1);
            reg_set(true, CHECK_EFFECT | 2, 0, 1, 5);
        }
        let used = |use_register: fn()| {
            without_worker();
            use_register();
            start_worker()
        };
        record_start(start, Some(0));
        assert!(!used(start_init_own), "Init only prints");
        assert!(used(start_rest), "the CONSTRAINT writes");
        assert!(used(|| _ = reg_has(0, 0, 9)));
        assert!(used(|| _ = reg_set(true, 0, 0, 1, 7)));
        assert!(!used(|| _ = reg_set(false, 0, 0, 1, 8)));
        reg_set(true, 0, 0, 1, 9);
        assert!(!start_worker());
    }

    #[test]
    fn init_is_not_walked_again_from_registers_the_model_does_not_tell() {
        let _runtime = runtime_alone();
        record_start(|| (), None);
        assert_eq!(rehearse_init(|| ()), None);
    }

    #[test]
    fn a_replay_from_init_writes_init_s_registers_again() {
        let _runtime = runtime_alone();
        // startup sets register 2, then Init sets register 1 as it generates each state
        fn start() {
            reg_set(true, 1, 0, 2, 7);
            reg_set(true, 2, 0, 1, 1);
            reg_set(true, 3, 0, 1, 2);
        }
        set_init_in_order(true);
        record_start(start, Some(1));
        assert!(init_writes(1));
        assert!(!init_writes(3));
        start_rest();
        started();
        let after_init = RegisterFile::from([(1, 2), (2, 7)]);
        assert_eq!(snapshot(), after_init);
        let seen = rehearse(|| {
            replay_from_init();
            let before = snapshot();
            start_through(EffectCut::through(2));
            let first = (snapshot(), reg_get(0, 0, 1));
            start_rest();
            (before, first, reg_get(0, 0, 1))
        });
        // the first initial state's checks read Init's first write, the levels after its last
        assert_eq!(seen, (RegisterFile::new(), (RegisterFile::from([(1, 1), (2, 7)]), 1), 2));
        // the search's registers and Init's effects yet to do are as the search left them
        assert_eq!(snapshot(), after_init);
        assert!(with_owner(|o| o.pending.is_empty()));
        reg_set(true, 0, 0, 1, 99);
        rehearse(|| {
            replay_from_init();
            start_rest();
            started();
        });
        assert_eq!(reg_get(0, 0, 1), 99);
        replay_from_start();
        assert_eq!(snapshot(), after_init);
    }

    #[test]
    fn a_thread_reads_only_what_the_search_lends_it_and_makes_no_effect() {
        let _runtime = runtime_alone();
        reg_set(true, 0, 0, 1, 4);
        print(0, 1);
        let readings = Readings::at(6);
        let evaluate = || {
            expand_begin();
            let read = (level(), reg_get(0, 0, 1), reg_has(0, 0, 2));
            let reads_alone = refused();
            reg_set(false, 0, 0, 1, 5);
            let unreached = refused();
            reg_set(true, 0, 0, 1, 5);
            let wrote = refused();
            print(0, 2);
            let printed = refused();
            let drew = (draw(0, 3), refused());
            (read, [reads_alone, unreached, wrote, printed], drew, reg_get(0, 0, 1))
        };
        let want = ((6, 4, false), [false, false, true, true], (u32::MAX, true), 4);
        // on a worker, and on the search's own thread as it does its share
        let on_worker = std::thread::scope(|scope| scope.spawn(|| readings.lend(evaluate)).join().unwrap());
        assert_eq!(on_worker, want);
        assert_eq!(readings.lend(evaluate), want);
        assert_eq!((reg_get(0, 0, 1), level(), refused()), (4, 0, false));
        assert_eq!(finish().unwrap().prints, initial(lines(&["1"])));
    }

    #[test]
    fn a_thread_no_search_gave_authority_evaluates_nothing() {
        for run in [|| { reg_get(0, 0, 1); }, || { reg_set(true, 0, 0, 1, 2); }, || print(0, 1), || { snapshot(); }] {
            assert!(std::thread::spawn(run).join().is_err());
        }
        let ended = std::thread::spawn(|| {
            begin();
            drop(Ending::guard());
            finish()
        });
        assert_eq!(ended.join().unwrap(), None);
    }

    #[test]
    fn two_runs_share_no_register_or_line() {
        let barrier = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let runs = [5, 8].map(|depth| {
                let barrier = &barrier;
                scope.spawn(move || {
                    begin();
                    set_level(depth);
                    expand_begin();
                    reg_set(true, 1, 0, 3, depth as i64);
                    let token = pr_begin(true, 2, 0);
                    let token = pr_int(token, true, level());
                    barrier.wait();
                    pr_end(token, true);
                    // the same numbered effect happens once per expansion
                    print(2, 99);
                    assert_eq!(reg_get(4, 0, 3), depth as i64);
                    finish().unwrap()
                })
            });
            for (depth, run) in [5, 8].into_iter().zip(runs) {
                assert_eq!(run.join().unwrap(), ProposedEffects {
                    registers: vec![(3, depth)],
                    after_init: None,
                    prints: initial(vec![vec![depth.to_string()]]),
                    rows: PathRows::Unsaid,
                });
            }
        });
    }

    #[test]
    fn nested_recovery_restores_the_outer_capture_on_success_and_failure() {
        let _runtime = runtime_alone();
        print(0, 0);
        let (inner, outer) = capture_recovery(|| {
            print(0, 1);
            let (_, inner) = capture_recovery(|| {
                print(0, 2);
                Some(())
            })?;
            print(0, 3);
            let rejected = capture_recovery::<()>(|| {
                print(0, 4);
                None
            });
            assert_eq!(rejected, None);
            print(0, 5);
            Some(inner)
        }).unwrap();
        assert_eq!(inner, lines(&["2"]));
        assert_eq!(outer, lines(&["1", "3", "5"]));
        assert_eq!(finish().unwrap().prints, initial(lines(&["0"])));
    }

    #[test]
    fn a_shared_effect_happens_once_per_expansion() {
        let _runtime = runtime_alone();
        let fresh = |fx| thread(|t| t.fresh(Site { fx, at: 0 }));
        expand_begin();
        assert!(fresh(7));
        assert!(!fresh(7));
        assert!(fresh(0) && fresh(0));
        expand_begin();
        assert!(fresh(7));
    }
}
