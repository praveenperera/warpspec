//! Display goals, path retention and level-wide trace limits.
use super::*;
use crate::row::{Cut, Event, Overflow, Root, RowEnd};

/// Finds a shortest path to a state that fails as `target` says, keeping at most `limit`
/// states and buffering at most `limit` successors of a level, under the CPU runner's rules
/// so both find a trace, or pass the limit, on the same models. A state failing with the
/// reported invariant code ends the path even when another invariant fails at the same
/// depth: the run may have stopped on it before it saw the rest of its level. When both kept
/// and pruned successors fail with the code in the same level, whichever Next emitted first
/// (in level and per-parent emission order) wins, matching TLC
pub fn reconstruct<X: Expand>(
    x: &mut X,
    target: Target,
    limit: u64,
) -> Result<Path, Error<X::Error>> {
    let want = move |code: u32| matches!(target, Target::Invariant(w) if code == w);
    let goal = match target {
        Target::Deadlock => Goal::Deadlock,
        Target::Overflow => Goal::Overflow,
        Target::Invariant(_) => Goal::Invariant {
            kept: Some(&want),
            pruned: Some(&want),
        },
    };
    let r = single(x, goal, limit)?;
    Ok(r.path.expect("a search that keeps its paths has one"))
}

/// The first state, kept or pruned, that fails any invariant in TLC's order, with the code
/// it fails with
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FirstInvariant {
    pub path: Path,
    pub code: u32,
}

/// `reconstruct` for the first failure of any invariant in TLC's order, whatever its code:
/// a run's level reports the lowest code it saw, while TLC stops at the first state, in its
/// level and per-parent emission order, that fails any invariant. `is_invariant` tells a
/// pruned successor's invariant code from the model's other pruned codes
pub fn reconstruct_first_invariant<X: Expand>(
    x: &mut X,
    is_invariant: &dyn Fn(u32) -> bool,
    limit: u64,
) -> Result<FirstInvariant, Error<X::Error>> {
    let want = |code: u32| code != 0 && is_invariant(code);
    let r = single(
        x,
        Goal::Invariant {
            kept: Some(&want),
            pruned: Some(&want),
        },
        limit,
    )?;
    let code = r.code.expect("an invariant search ends at a failing state");
    let path = r.path.expect("a search that keeps its paths has one");
    Ok(FirstInvariant { path, code })
}

/// `reconstruct_goals` for one goal under `Keep::Paths(limit)`
fn single<X: Expand>(x: &mut X, goal: Goal<'_>, limit: u64) -> Result<Reached, Error<X::Error>> {
    let mut found = reconstruct_goals(x, &[goal], Keep::Paths(limit))?;
    match found.pop().expect("one result per goal") {
        Ok(r) => Ok(r),
        Err(Missed::Limit(limit)) => Err(Error::Limit(limit)),
        Err(Missed::Unreached(total)) => Err(Error::Unreached(total)),
    }
}

/// What one goal of a display search looks for
#[derive(Clone, Copy)]
pub enum Goal<'a> {
    /// The first state, in level order, from which Next generates nothing
    Deadlock,
    /// The first state, in level order, one of whose successors holds a value outside the
    /// encoding
    Overflow,
    /// The first state, in level and per-parent emission order, whose invariant code passes
    /// `kept` where the search keeps it (an initial state included) or `pruned` where the
    /// CONSTRAINT or ACTION_CONSTRAINT prunes it; None admits no state of that kind. A kept
    /// initial state passes when any code [`Expand::init_failures`] lists for it does
    Invariant {
        kept: Option<&'a dyn Fn(u32) -> bool>,
        pruned: Option<&'a dyn Fn(u32) -> bool>,
    },
}

impl Goal<'_> {
    fn scans(&self) -> bool {
        !matches!(self, Goal::Invariant { .. })
    }

    fn kept(&self, code: u32) -> bool {
        matches!(self, Goal::Invariant { kept: Some(want), .. } if want(code))
    }

    fn pruned(&self, code: u32) -> bool {
        matches!(self, Goal::Invariant { pruned: Some(want), .. } if want(code))
    }
}

/// How much of the explored model a display search keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keep {
    /// Every level, for a path to each goal; a goal still open once the search holds more
    /// than this many states, or buffers more successors of one level, misses with
    /// [`Missed::Limit`]
    Paths(u64),
    /// Every level while the search holds at most this many states and buffers at most this
    /// many successors of one level, then only the frontier: a goal reached after that has
    /// no path but is still reached
    Settle(u64),
    /// Only the frontier: no goal has a path (but a pruned initial state's), and no limit
    /// applies
    Frontier,
}

/// The last state a search keeps on the way to a goal: the failing state, or the parent
/// of the pruned or overflowing successor the goal ends at
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Last {
    pub state: Vec<u64>,
    /// Its level, from 0 for Init's states
    pub depth: usize,
    /// Its place in its level, in the search's order
    pub place: usize,
}

/// A goal a display search reached
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reached {
    /// How the path ends, as [`Path::end`]
    pub end: End,
    /// The invariant code the goal ends at, for an invariant goal
    pub code: Option<u32>,
    /// Where it ends; None only for a pruned initial state, which no level holds
    pub last: Option<Last>,
    /// The path to it; None where [`Keep`] gave the levels up before the goal was reached
    pub path: Option<Path>,
}

/// Why a goal of a display search was not reached
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Missed {
    /// The search needed more states than this limit
    Limit(u64),
    /// Every reachable state, this many, was explored without reaching the goal
    Unreached(u64),
}

impl fmt::Display for Missed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Missed::Limit(limit) => Error::<String>::Limit(limit).fmt(f),
            Missed::Unreached(total) => Error::<String>::Unreached(total).fmt(f),
        }
    }
}

impl std::error::Error for Missed {}

/// One breadth-first search for every goal in `goals` at once, which runs to the depth of
/// the deepest; a result per goal, in order. Each goal's state is the first that
/// [`reconstruct`] would find for it alone, under the same limits
pub fn reconstruct_goals<X: Expand>(
    x: &mut X,
    goals: &[Goal<'_>],
    keep: Keep,
) -> Result<Vec<Result<Reached, Missed>>, Error<X::Error>> {
    let limit = match keep {
        Keep::Paths(limit) | Keep::Settle(limit) => limit,
        Keep::Frontier => u64::MAX,
    };
    let mut visit = DisplaySearch {
        goals,
        progress: vec![Progress::Open(None); goals.len()],
        keep,
        cut: None,
    };
    let exhausted = match walk(x, limit, &mut visit) {
        Ok(()) => None,
        Err(Error::Unreached(total)) => Some(total),
        Err(e) => return Err(e),
    };
    Ok(visit
        .progress
        .into_iter()
        .map(|state| match state {
            Progress::Done(result) => result,
            Progress::Open(_) => Err(Missed::Unreached(
                exhausted.expect("a finished search settles every goal"),
            )),
        })
        .collect())
}

/// Each discovered successor's parent and slot, in discovery order. Separate columns keep a
/// slot from being padded to the size of a parent
#[derive(Default)]
struct Paths {
    parents: Vec<usize>,
    slots: Vec<u32>,
}

#[derive(Default)]
struct Display {
    seen: Keys,
    fresh: Keys,
    /// Present while every level is kept
    paths: Option<Paths>,
    roots: usize,
    /// States discovered so far, roots included
    count: usize,
    /// The discovery index of the first state `words` holds, past 0 once levels are dropped
    base: usize,
    /// The first discovery index of the level being expanded, and its depth
    level_start: usize,
    depth: usize,
    /// Levels started so far
    levels: usize,
}

impl Queue<Display> {
    fn discover(&mut self, key: u128, state: &[u64], parent: usize, slot: u32) -> bool {
        // same-level duplicates count against the limit but need no second parent
        if self.history.seen.contains(&key) {
            return false;
        }
        self.held = self.held.saturating_add(1);
        if !self.history.fresh.insert(key) {
            return false;
        }
        self.words.extend_from_slice(state);
        if let Some(paths) = &mut self.history.paths {
            paths.parents.push(parent);
            paths.slots.push(slot);
        }
        self.history.count += 1;
        true
    }

    /// The state at discovery index `id`, which must not be dropped
    fn state(&self, id: usize) -> &[u64] {
        let at = (id - self.history.base) * self.width;
        &self.words[at..at + self.width]
    }
}

/// The keys a display search holds as it expands a batch: earlier levels' and the level it
/// is discovering
struct SeenView<'a> {
    seen: &'a Keys,
    fresh: &'a Keys,
}

impl Seen for SeenView<'_> {
    fn contains(&self, key: u128) -> bool {
        self.seen.contains(&key)
    }

    fn in_level(&self, key: u128) -> bool {
        self.fresh.contains(&key)
    }
}

/// Where a goal's state was met: the state (or the parent of the successor it ends at) by
/// discovery index with its level and place there, how its path ends and its code
#[derive(Clone)]
struct Hit {
    id: usize,
    depth: usize,
    place: usize,
    end: End,
    code: Option<u32>,
}

/// What a goal's search does at the end of a batch
enum Judged {
    Wait,
    OverLimit,
    Resolve(Hit),
}

/// A goal the search is still after, with the first state it met for it, or its result
#[derive(Clone)]
enum Progress {
    Open(Option<Hit>),
    Done(Result<Reached, Missed>),
}

struct DisplaySearch<'a, 'g> {
    goals: &'a [Goal<'g>],
    progress: Vec<Progress>,
    keep: Keep,
    cut: Option<Cut>,
}

impl DisplaySearch<'_, '_> {
    /// Records `hit` for each open goal not yet met that `test` admits
    fn meet(&mut self, test: impl Fn(&Goal<'_>) -> bool, hit: impl Fn() -> Hit) {
        for (goal, state) in self.goals.iter().zip(&mut self.progress) {
            if let Progress::Open(found @ None) = state
                && test(goal)
            {
                *found = Some(hit());
            }
        }
    }

    fn reached(q: &Queue<Display>, hit: Hit, paths: Option<&Paths>) -> Reached {
        if let End::Pruned(PrunedEnd::Init(j)) = hit.end {
            return Reached {
                end: hit.end,
                code: hit.code,
                last: None,
                path: Some(pruned_init(j)),
            };
        }
        let last = Last {
            state: q.state(hit.id).to_vec(),
            depth: hit.depth,
            place: hit.place,
        };
        let path = paths.map(|paths| {
            let mut at = hit.id;
            let mut states = Vec::new();
            let mut slots = Vec::new();
            loop {
                states.push(q.state(at).to_vec());
                let Some(index) = at.checked_sub(q.history.roots) else {
                    break;
                };
                slots.push(paths.slots[index]);
                at = paths.parents[index];
            }
            states.reverse();
            slots.reverse();
            Path {
                states,
                slots,
                end: hit.end.clone(),
            }
        });
        Reached {
            end: hit.end,
            code: hit.code,
            last: Some(last),
            path,
        }
    }

    /// What an open goal does now, under the CPU runner's limits while the paths are kept
    fn judge(scan: bool, found: &mut Option<Hit>, q: &Queue<Display>, settled: bool) -> Judged {
        if q.history.paths.is_some() {
            if scan && found.is_none() && !settled {
                return Judged::Wait;
            }
            if (!scan || found.is_none()) && q.held > q.limit {
                return Judged::OverLimit;
            }
            if !settled && !scan {
                return Judged::Wait;
            }
            let pruned_end = found
                .as_ref()
                .is_some_and(|h| matches!(h.end, End::Pruned(PrunedEnd::Successor { .. })));
            if q.history.count as u64 > q.limit && !(pruned_end || scan && found.is_some()) {
                return Judged::OverLimit;
            }
        }
        found.take().map_or(Judged::Wait, Judged::Resolve)
    }
}

impl<X: Expand> Visit<X> for DisplaySearch<'_, '_> {
    type Output = ();
    type History = Display;
    fn advance(q: &mut Queue<Display>) -> usize {
        let h = &mut q.history;
        h.seen.absorb(&mut h.fresh);
        if h.paths.is_none() {
            // only the level about to be expanded is needed
            let cut = (q.level_end - h.base) * q.width;
            q.words.drain(..cut);
            h.base = q.level_end;
        }
        if h.levels > 0 {
            h.depth += 1;
        }
        h.levels += 1;
        h.level_start = q.level_end;
        h.count
    }

    fn seed(
        &mut self,
        mut x: Replay<'_, X>,
        q: &mut Queue<Self::History>,
    ) -> Result<(), Error<X::Error>> {
        if self.keep == Keep::Frontier {
            x.drop_paths();
        } else {
            q.history.paths = Some(Paths::default());
        }
        let init = x.seed()?;
        for root in init.roots(q.width)? {
            match root {
                Root::Trapped => {
                    self.cut = Some(Cut::Trapped);
                    break;
                }
                Root::Pruned(j, code) => {
                    self.meet(
                        |g| g.pruned(code),
                        || Hit {
                            id: 0,
                            depth: 0,
                            place: 0,
                            end: End::Pruned(PrunedEnd::Init(j)),
                            code: Some(code),
                        },
                    );
                }
                Root::Kept(i, kid) => {
                    if !q.history.seen.insert(kid.key) {
                        continue;
                    }
                    let id = q.history.roots;
                    q.history.roots += 1;
                    q.history.count += 1;
                    q.words.extend_from_slice(kid.state);
                    let codes = init.failures(i).unwrap_or(std::slice::from_ref(&kid.code));
                    for (goal, state) in self.goals.iter().zip(&mut self.progress) {
                        if let Progress::Open(found @ None) = state
                            && let Some(&code) = codes.iter().find(|&&c| goal.kept(c))
                        {
                            *found = Some(Hit {
                                id,
                                depth: 0,
                                place: id,
                                end: End::Last,
                                code: Some(code),
                            });
                        }
                    }
                }
            }
        }
        q.held = 0;
        Ok(())
    }

    fn batch(
        &mut self,
        x: Replay<'_, X>,
        q: &mut Queue<Display>,
        start: usize,
        len: usize,
    ) -> Result<usize, Error<X::Error>> {
        let w = q.width;
        let from = (start - q.history.base) * w;
        let view = SeenView {
            seen: &q.history.seen,
            fresh: &q.history.fresh,
        };
        let mut rows = x.display(&q.words[from..from + len * w], &view)?;
        let mut done = 0;
        let depth = q.history.depth;
        let truncates = matches!(self.keep, Keep::Paths(_));
        while let Some(mut row) = rows.next_row() {
            let parent = start + row.parent();
            done += 1;
            let place = parent - q.history.level_start;
            let hit = |end, code| Hit {
                id: parent,
                depth,
                place,
                end,
                code,
            };
            for event in row.events() {
                if truncates && q.held > q.limit {
                    continue;
                }
                match event {
                    Event::Pruned(p) => self.meet(
                        |g| g.pruned(p.code),
                        || {
                            hit(
                                End::Pruned(PrunedEnd::Successor {
                                    slot: p.slot,
                                    it: p.it.clone(),
                                }),
                                Some(p.code),
                            )
                        },
                    ),
                    Event::Kept { slot, kid } => {
                        let id = q.history.count;
                        if q.discover(kid.key, kid.state, parent, slot) {
                            self.meet(
                                |g| g.kept(kid.code),
                                || Hit {
                                    id,
                                    depth: depth + 1,
                                    place: id - q.level_end,
                                    end: End::Last,
                                    code: Some(kid.code),
                                },
                            );
                        }
                    }
                }
            }
            let overflow = match row.finish().map_err(Error::Evidence)? {
                RowEnd::Complete { dead, overflow } => {
                    if dead {
                        self.meet(|g| matches!(g, Goal::Deadlock), || hit(End::Last, None));
                    }
                    overflow
                }
                RowEnd::Cut(cut) => {
                    self.cut = Some(cut);
                    match cut {
                        Cut::Trapped => None,
                        Cut::Overflow(over) => Some(over),
                    }
                }
            };
            if let Some(Overflow { slot, site }) = overflow {
                self.meet(
                    |g| matches!(g, Goal::Overflow),
                    || hit(End::Overflow(slot, site), None),
                );
            }
        }
        Ok(done)
    }

    fn finish(
        &mut self,
        x: &mut X,
        q: &mut Queue<Display>,
        level_done: bool,
    ) -> Result<Option<()>, Error<X::Error>> {
        let mut over = false;
        for (goal, state) in self.goals.iter().zip(&mut self.progress) {
            let Progress::Open(found) = state else {
                continue;
            };
            // a goal met before a cut ends there, as nothing later is read, while
            // the rest of the level could still have met any other
            let settled = if self.cut.is_some() {
                found.is_some()
            } else {
                level_done
            };
            let result = match (Self::judge(goal.scans(), found, q, settled), self.keep) {
                (Judged::Wait, _) => continue,
                (Judged::Resolve(hit), _) => Ok(Self::reached(q, hit, q.history.paths.as_ref())),
                (Judged::OverLimit, Keep::Paths(limit)) => Err(Missed::Limit(limit)),
                (Judged::OverLimit, Keep::Settle(_) | Keep::Frontier) => {
                    over = true;
                    let Some(hit) = found.take() else { continue };
                    Ok(Self::reached(q, hit, None))
                }
            };
            *state = Progress::Done(result);
        }
        let open = |state: &Progress| matches!(state, Progress::Open(_));
        if let Some(cut) = self.cut
            && self.progress.iter().any(open)
        {
            return Err(Error::Evidence(match cut {
                Cut::Trapped => {
                    "the trace search reached a state whose fingerprint or invariants trapped"
                }
                Cut::Overflow(_) => "the trace search reached a build overflow before its goal",
            }));
        }
        let open_scan = self
            .goals
            .iter()
            .zip(&self.progress)
            .any(|(goal, state)| open(state) && goal.scans());
        if over && (level_done || !open_scan) {
            // the rest of the search keeps only its frontier, which no limit bounds
            q.history.paths = None;
            q.limit = u64::MAX;
            x.drop_paths();
        }
        Ok((!self.progress.iter().any(open)).then_some(()))
    }
}
