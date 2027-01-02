//! Admits claim evidence: counts, histories, check order, and stop payloads must agree

use super::*;

pub(super) fn admit(
    request: &Request,
    outcome: &SearchExit,
) -> ResultOf<(ClosingTotals, HistoryIndex)> {
    let mut context = AdmissionContext::new(request);
    let totals = context.exit(outcome)?;
    Ok((totals, context.index))
}

/// A diagnostic stop names a trap of its own class, and a stage only beside a trap
fn trap_provenance(
    trap: Option<TrapReason>,
    stage: Option<TrapStage>,
    class: TrapClass,
) -> ResultOf<()> {
    require(match trap {
        Some(trap) => trap.class() == class,
        None => stage.is_none(),
    })
}

fn counts(ok: bool) -> ResultOf<()> {
    if ok { Ok(()) } else { Err(ClaimError::Counts) }
}
fn at<T>(items: &[T], i: u64) -> ResultOf<&T> {
    items
        .get(usize::try_from(i).map_err(|_| ClaimError::Evidence)?)
        .ok_or(ClaimError::Evidence)
}
fn size<T>(items: &[T]) -> u64 {
    items.len() as u64
}

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
enum List {
    Invariant,
    Initial,
    Action,
    Constraint,
    ActionConstraint,
    Atom,
    Temporal,
}

struct AdmissionContext<'a> {
    request: &'a Request,
    mode: CheckMode,
    names: HashMap<(List, u32), &'a str>,
    graph: Graph<'a>,
    index: HistoryIndex,
}

// insertion order is both a stable ID and the serial BFS dequeue order.
// references into the original tape avoid copying or hashing path prefixes
#[derive(Default)]
struct Graph<'a> {
    // the discoveries carried, which a history with gaps does not number contiguously
    states: HashMap<u64, &'a [u64]>,
    // discoveries so far, those in rows left out included
    found: u64,
    // rows so far, those left out included
    dequeued: u64,
    identity: HashMap<&'a [u64], u64>,
    transitions: HashMap<(&'a [u64], &'a Occurrence), &'a [u64]>,
}

impl<'a> Graph<'a> {
    /// Whether `state` is one the search kept, rather than another of its view or none it met
    fn keeps(&self, state: &[u64]) -> bool {
        let id = self.identity.get(state);
        id.and_then(|id| self.states.get(id))
            .is_some_and(|kept| *kept == state)
    }

    fn insert(&mut self, c: &'a Candidate) -> ResultOf<()> {
        match c.admission {
            Admission::New => {
                require(self.identity.insert(&c.state, self.found).is_none())?;
                self.states.insert(self.found, &c.state);
                self.found = self.found.checked_add(1).ok_or(ClaimError::Counts)?;
            }
            Admission::Seen { discovery } => {
                self.discovery(discovery)?;
                self.identify(&c.state, discovery)?;
            }
            Admission::Visited => return Err(ClaimError::Evidence),
            Admission::Pruned | Admission::BeforeInsertion => {}
        }
        Ok(())
    }
    /// Admits a state the search never settled, which discovers nothing
    fn later(&mut self, later: &'a Later) -> ResultOf<()> {
        match &later.standing {
            Standing::Pruned {} => Ok(()),
            Standing::New {} => require(!self.identity.contains_key(later.state.as_slice())),
            Standing::Repeats {
                discovery,
                representative,
            } => {
                require(*discovery < self.found)?;
                let carried = self.states.get(discovery);
                require(carried.is_none_or(|state| *state == representative.as_slice()))?;
                self.identify(representative, *discovery)?;
                self.identify(&later.state, *discovery)
            }
            Standing::Visited {} => Err(ClaimError::Evidence),
        }
    }
    fn identify(&mut self, state: &'a [u64], discovery: u64) -> ResultOf<()> {
        require(*self.identity.entry(state).or_insert(discovery) == discovery)
    }
    fn discovery(&self, id: u64) -> ResultOf<&'a [u64]> {
        self.states.get(&id).copied().ok_or(ClaimError::Evidence)
    }
    /// Admits the place of a breadth-first `row`: the next dequeue
    fn dequeue(&mut self, row: &Expansion) -> ResultOf<()> {
        match row.visit {
            Visit::Dequeue => {
                require(row.parent == self.dequeued)?;
            }
            Visit::Iteration { .. } => return Err(ClaimError::WrongMode),
        }
        self.dequeued = row.parent.checked_add(1).ok_or(ClaimError::Counts)?;
        Ok(())
    }
    fn path(&self, path: &Path, history: &History) -> ResultOf<()> {
        self.root(path.initial.ordinal, &path.initial.state, history)?;
        let mut source = &path.initial.state;
        for step in &path.steps {
            require(
                self.transitions.get(&(source, &step.occurrence)) == Some(&step.state.as_slice()),
            )?;
            source = &step.state;
        }
        Ok(())
    }
    fn root(&self, ordinal: u64, state: &[u64], history: &History) -> ResultOf<()> {
        let root = at(&history.roots, ordinal)?;
        require(root.state == state && root.admission.kept())
    }
}

// a slot/cursor builds once per visit, not once for every multiplicity copy
#[derive(Default)]
struct Builds<'a> {
    results: HashMap<BuildKey<'a>, (u32, &'a [u64])>,
}
type BuildKey<'a> = (u32, &'a [u64]);
impl<'a> Builds<'a> {
    fn emit(
        &mut self,
        index: &mut HistoryIndex,
        o: &'a Occurrence,
        state: &'a [u64],
    ) -> ResultOf<()> {
        o.admit(index)?;
        let (next, result) = self
            .results
            .entry((o.slot, &o.cursor))
            .or_insert((0, state));
        require(*next == o.copy && *result == state)?;
        *next += 1;
        Ok(())
    }
    fn incomplete(&self, index: &mut HistoryIndex, o: &Occurrence) -> ResultOf<()> {
        o.admit(index)?;
        require(o.copy == 0 && !self.results.contains_key(&(o.slot, &o.cursor)))
    }
}

impl Admission {
    fn fate(&self) -> Option<Fate> {
        match self {
            Self::New => Some(Fate::Kept),
            Self::Seen { .. } | Self::Visited => Some(Fate::Seen),
            Self::Pruned => Some(Fate::Pruned),
            Self::BeforeInsertion => None,
        }
    }

    /// The earlier discovery a repeated state stands for
    pub fn repeats(&self) -> Option<u64> {
        match self {
            Self::Seen { discovery } => Some(*discovery),
            Self::New | Self::Visited | Self::Pruned | Self::BeforeInsertion => None,
        }
    }

    /// Whether this occurrence repeated an earlier visited state
    pub fn is_repeat(&self) -> bool {
        matches!(self, Self::Seen { .. } | Self::Visited)
    }

    /// Whether the constraints kept the state
    pub fn kept(&self) -> bool {
        matches!(self, Self::New | Self::Seen { .. } | Self::Visited)
    }
}

impl<'a> AdmissionContext<'a> {
    fn new(request: &'a Request) -> Self {
        Self {
            request,
            mode: request.search.mode(),
            names: HashMap::new(),
            graph: Graph::default(),
            index: HistoryIndex::default(),
        }
    }
    fn name(&mut self, list: List, check: &'a Check) -> ResultOf<()> {
        require(
            *self
                .names
                .entry((list, check.index))
                .or_insert(check.name.as_str())
                == check.name.as_str(),
        )
    }
    fn state(&self, state: &[u64]) -> ResultOf<()> {
        require(size(state) == self.request.words.get())
    }
    fn partial(&self, state: &PartialState) -> ResultOf<()> {
        require(
            size(&state.words) == self.request.words.get()
                && state.words.iter().any(Option::is_none),
        )
    }
    fn initial(
        &mut self,
        admission: &Admission,
        f: &'a InitialCheck,
    ) -> ResultOf<SearchContinuation> {
        let (list, check, fate) = match f {
            InitialCheck::Constraint { which, .. } => (List::Constraint, which, None),
            InitialCheck::View { .. } => {
                require(*admission == Admission::BeforeInsertion)?;
                return f.admit(self.mode);
            }
            InitialCheck::Atom { which, .. } => {
                require(self.request.liveness)?;
                (List::Atom, which, Some(Fate::Kept))
            }
            InitialCheck::Invariant { which, fate, .. } => (List::Invariant, which, Some(*fate)),
            InitialCheck::Property { which, fate, .. } => (List::Initial, which, Some(*fate)),
        };
        self.name(list, check)?;
        require(admission.fate() == fate)?;
        f.admit(self.mode)
    }
    fn register_successor(&mut self, f: &'a SuccessorCheck) -> ResultOf<Option<Fate>> {
        let (list, check, fate) = match f {
            SuccessorCheck::Constraint { which, .. } => (List::Constraint, which, None),
            SuccessorCheck::ActionConstraint { which, .. } => (List::ActionConstraint, which, None),
            SuccessorCheck::View { .. } => return Ok(None),
            SuccessorCheck::Invariant { which, fate, .. }
            | SuccessorCheck::Unclassified { which, fate, .. } => {
                (List::Invariant, which, Some(*fate))
            }
            SuccessorCheck::ActionProperty { which, fate, .. } => {
                (List::Action, which, Some(*fate))
            }
        };
        self.name(list, check)?;
        Ok(fate)
    }
    fn successor(
        &mut self,
        c: &Candidate,
        f: &'a SuccessorCheck,
        from: ExpandedState,
    ) -> ResultOf<SearchContinuation> {
        require(c.admission.fate() == self.register_successor(f)?)?;
        f.admit(self.mode, from)
    }

    // the row index already orders level and parent: BFS rows must dequeue the
    // next discovery
    fn events(
        &mut self,
        roots: &[Candidate],
        rows: &[Expansion],
        events: &'a [Event],
    ) -> ResultOf<Order> {
        let initial_count = root_count(roots);
        let mut order = Order::default();
        for event in events {
            let continuation = match event {
                Event::Initial { ordinal, failure } => {
                    order.init(*ordinal, failure)?;
                    self.initial(&at(roots, *ordinal)?.admission, failure)?
                }
                Event::Successor {
                    row,
                    emission,
                    failure,
                } => {
                    order.succ(*row, *emission, failure)?;
                    let parent = at(rows, *row)?;
                    self.successor(
                        &at(&parent.emissions, *emission)?.candidate,
                        failure,
                        source(parent.parent, initial_count),
                    )?
                }
            };
            if continuation != SearchContinuation::Continuing {
                return Err(ClaimError::Continuation);
            }
        }
        Ok(order)
    }

    fn init(&mut self, exit: &'a InitExit, events: &'a [Event]) -> ResultOf<ClosingTotals> {
        let mut order = self.events(&exit.checked, &[], events)?;
        let emitted = size(&exit.checked);
        let timing = match &exit.failure {
            InitFault::Generation(f) => {
                f.admit(FaultContext::State)?;
                InitEnd::Generation
            }
            InitFault::Incomplete(state) => {
                self.partial(state)?;
                InitEnd::Incomplete
            }
            InitFault::Check(f) => {
                let c = exit.checked.last().ok_or(ClaimError::Evidence)?;
                order.init(emitted - 1, f)?;
                require(self.initial(&c.admission, f)? == SearchContinuation::Ending)?;
                InitEnd::Check
            }
        };
        for (i, c) in exit.checked.iter().enumerate() {
            self.state(&c.state)?;
            require(
                c.admission != Admission::BeforeInsertion
                    || (i + 1 == exit.checked.len() && timing == InitEnd::Check),
            )?;
            self.graph.insert(c)?;
        }
        exit.tail
            .close(self.mode, emitted, self.graph.found, timing)
            .ok_or(ClaimError::Counts)
    }

    fn visit(&mut self, visit: VisitInput<'a>, order: &mut Order) -> ResultOf<ExpansionDelta> {
        let VisitInput {
            expansion,
            source,
            from,
            mut evidence,
            end,
        } = visit;
        let emissions = &expansion.emissions;
        let intermediates = expansion.intermediates;
        let (row, unchecked) = match evidence {
            VisitEvidence::History { row, unchecked } => (row, unchecked),
            VisitEvidence::Path(_) => (0, 0),
        };
        let before = self.graph.found;
        let mut builds = Builds::default();
        for (i, e) in emissions.iter().enumerate() {
            let c = &e.candidate;
            self.state(&c.state)?;
            builds.emit(&mut self.index, &e.occurrence, &c.state)?;
            require(
                c.admission != Admission::BeforeInsertion
                    || (i + 1 == emissions.len() && matches!(end, Some(ExpansionFault::Check(_)))),
            )?;
            match &mut evidence {
                VisitEvidence::History { .. } => {
                    self.graph.insert(c)?;
                    if c.admission == Admission::New {
                        let origin = Discovery::Successor {
                            row: usize::try_from(row).map_err(|_| ClaimError::Evidence)?,
                            emission: i,
                        };
                        self.index.origins.push((self.graph.found - 1, origin));
                    }
                }
                VisitEvidence::Path(seen) => match c.admission {
                    Admission::New => require(seen.insert(c.state.as_slice()))?,
                    Admission::Seen { .. } => return Err(ClaimError::Evidence),
                    Admission::Visited | Admission::Pruned | Admission::BeforeInsertion => {}
                },
            }
            // DFID re-evaluates Next at each depth and needs no temporal graph
            if self.mode != CheckMode::Dfid && c.admission.kept() {
                let target = self
                    .graph
                    .transitions
                    .entry((source, &e.occurrence))
                    .or_insert(&c.state);
                require(*target == c.state)?;
            }
        }
        let deadlocked = self.request.deadlock && emissions.is_empty() && intermediates == 0;
        require(!deadlocked || end.is_some())?;
        let placement = match end {
            None => VisitEnd::Settled,
            Some(ExpansionFault::Next { occurrence, fault }) => {
                builds.incomplete(&mut self.index, occurrence)?;
                fault.admit(FaultContext::Next)?;
                VisitEnd::Settled
            }
            Some(ExpansionFault::SuccessorUnassigned { occurrence, state }) => {
                builds.incomplete(&mut self.index, occurrence)?;
                state.iter().try_for_each(|state| self.partial(state))?;
                VisitEnd::Incomplete
            }
            Some(ExpansionFault::Constraint {
                occurrence,
                constraint,
                fault,
            }) => {
                builds.incomplete(&mut self.index, occurrence)?;
                fault.admit(constraint.context())?;
                require(self.mode.succ_order().contains(&constraint.step()))?;
                VisitEnd::Incomplete
            }
            Some(ExpansionFault::Fingerprint { occurrence, fault }) => {
                builds.incomplete(&mut self.index, occurrence)?;
                fault.admit(FaultContext::SuccessorState)?;
                VisitEnd::Incomplete
            }
            Some(ExpansionFault::Deadlock) => {
                require(deadlocked)?;
                VisitEnd::Settled
            }
            Some(ExpansionFault::Check(f)) => {
                let last = &emissions.last().ok_or(ClaimError::Evidence)?.candidate;
                order.succ(row, size(emissions) - 1, f)?;
                require(self.successor(last, f, from)? == SearchContinuation::Ending)?;
                if let SuccessorCheck::Unclassified { later, .. } = f {
                    require(later.is_empty() || last.admission == Admission::New)?;
                    for l in later {
                        self.state(&l.state)?;
                        match &evidence {
                            VisitEvidence::History { .. } => self.graph.later(l)?,
                            VisitEvidence::Path(seen) => match &l.standing {
                                Standing::Pruned {} | Standing::Visited {} => {}
                                Standing::New {} => require(!seen.contains(l.state.as_slice()))?,
                                Standing::Repeats { .. } => return Err(ClaimError::Evidence),
                            },
                        }
                    }
                }
                if last.admission == Admission::New {
                    VisitEnd::Inserted
                } else {
                    VisitEnd::Settled
                }
            }
        };
        counts(
            unchecked == 0
                || matches!(
                    end,
                    Some(
                        ExpansionFault::Check(_)
                            | ExpansionFault::Constraint { .. }
                            | ExpansionFault::SuccessorUnassigned { .. }
                            | ExpansionFault::Fingerprint { .. }
                    )
                ),
        )?;
        ExpansionDelta::from_visit(
            size(emissions)
                .checked_add(intermediates)
                .ok_or(ClaimError::Counts)?,
            unchecked,
            match evidence {
                VisitEvidence::History { .. } => self.graph.found - before,
                VisitEvidence::Path(seen) => {
                    u64::try_from(seen.len()).map_err(|_| ClaimError::Counts)?
                }
            },
            placement,
        )
        .ok_or(ClaimError::Counts)
    }

    fn history(
        &mut self,
        h: &'a History,
        events: &'a [Event],
        end: Option<&'a ExpansionFault>,
    ) -> ResultOf<ClosingTotals> {
        require(end.is_none() || !h.rows.is_empty())?;
        let mut order = self.events(&h.roots, &h.rows, events)?;
        for (ordinal, c) in h.roots.iter().enumerate() {
            if c.admission == Admission::New {
                let root = Discovery::Root(ordinal);
                self.index.origins.push((self.graph.found, root));
            }
            self.state(&c.state)?;
            require(!matches!(
                c.admission,
                Admission::BeforeInsertion | Admission::Visited
            ))?;
            self.graph.insert(c)?;
        }
        let init = InitPrefix {
            emitted: size(&h.roots),
            inserted: self.graph.found,
        };
        self.index.initial = init.inserted;
        let mut bfs = BreadthFirst::begin(init);
        let mut totals = match self.request.search {
            Search::Dfid { .. } => ClosingTotals::Dfid(
                InitBatch {
                    size: init.emitted,
                    inserted: init.inserted,
                }
                .close()
                .ok_or(ClaimError::Counts)?,
            ),
            Search::Bfs | Search::Continue => {
                ClosingTotals::Bfs(init.close().ok_or(ClaimError::Counts)?)
            }
            Search::Simulate(_) | Search::Generate(_) => return Err(ClaimError::WrongMode),
        };
        let mut marks = DepthMarks::default();
        for (i, row) in h.rows.iter().enumerate() {
            let parent = self.graph.discovery(row.parent)?;
            let unchecked = match row.visit {
                Visit::Dequeue => {
                    require(self.mode != CheckMode::Dfid)?;
                    self.graph.dequeue(row)?;
                    0
                }
                Visit::Iteration {
                    limit: current,
                    depth,
                    unchecked,
                } => {
                    let Search::Dfid { bound, .. } = self.request.search else {
                        return Err(ClaimError::WrongMode);
                    };
                    marks.enter(row.parent, depth, current, bound, init.inserted)?;
                    unchecked.known()
                }
            };
            let stop = if i + 1 == h.rows.len() { end } else { None };
            require(
                stop.is_some()
                    || !matches!(
                        row.visit,
                        Visit::Iteration {
                            unchecked: Unchecked::AtLeast(_),
                            ..
                        }
                    ),
            )?;
            let delta = self.visit(
                VisitInput {
                    expansion: row,
                    source: parent,
                    from: source(row.parent, init.inserted),
                    evidence: VisitEvidence::History {
                        row: i as u64,
                        unchecked,
                    },
                    end: stop,
                },
                &mut order,
            )?;
            if let Visit::Iteration { depth, .. } = row.visit {
                marks.record(depth, row, &self.graph)?;
            }
            totals = match totals {
                ClosingTotals::Bfs(_) => {
                    let bfs = bfs.as_mut().ok_or(ClaimError::Counts)?;
                    let counts = bfs.expand(delta).ok_or(ClaimError::Counts)?;
                    self.index.widest = self.index.widest.max(bfs.width());
                    ClosingTotals::Bfs(counts)
                }
                ClosingTotals::Dfid(t) => {
                    // TLC replays earlier action vectors only when a deeper iteration remains
                    let replay = matches!((stop, &row.visit, &self.request.search),
                        (Some(ExpansionFault::Next { .. }), Visit::Iteration { limit, .. }, Search::Dfid { bound, .. }) if limit < bound);
                    let generated = if replay {
                        delta.generated.checked_mul(2).ok_or(ClaimError::Counts)?
                    } else {
                        delta.generated
                    };
                    ClosingTotals::Dfid(
                        t.credit(generated, delta.inserted)
                            .ok_or(ClaimError::Counts)?,
                    )
                }
                ClosingTotals::Unavailable => return Err(ClaimError::Counts),
            };
        }
        Ok(totals)
    }

    fn temporal_next(
        &mut self,
        exit: &'a TemporalNextExit,
        earlier: &'a [Event],
    ) -> ResultOf<ClosingTotals> {
        require(
            self.request.liveness
                && self
                    .mode
                    .parent_order()
                    .contains(&ParentStep::TemporalNextAtoms),
        )?;
        // a complete row proves that generation and deadlock checks returned
        let totals = self.history(&exit.history, earlier, None)?;
        self.raised(&exit.history, &exit.raised)?;
        Ok(totals)
    }

    fn raised(&mut self, history: &'a History, step: &'a RaisedStep) -> ResultOf<()> {
        let parent = history.rows.last().ok_or(ClaimError::Evidence)?;
        let source = self.graph.discovery(parent.parent)?;
        self.raised_on(source, step)
    }

    fn raised_on(&mut self, source: &'a [u64], step: &'a RaisedStep) -> ResultOf<()> {
        self.name(List::Atom, &step.atom)?;
        step.fault.admit(FaultContext::TemporalAction)?;
        step.edge.admit(&mut self.index)?;
        if let Edge::Real { occurrence } = &step.edge {
            require(self.graph.transitions.contains_key(&(source, occurrence)))?;
        }
        Ok(())
    }

    /// Admits a breadth-first [`StopPath`], checking its stem shape, counts before `last`,
    /// and `last`'s emissions and terminal fault
    fn stop_path(
        &mut self,
        stop: &'a StopPath,
        end: Option<&'a ExpansionFault>,
    ) -> ResultOf<ClosingTotals> {
        require(self.mode == CheckMode::Bfs)?;
        require(stop.last.visit == Visit::Dequeue)?;
        let before = &stop.before;
        counts(
            before.roots > 0
                && before.roots <= before.level.initial
                && before.roots <= before.distinct,
        )?;
        counts(before.level.reachable_with_deadlock(self.request.deadlock))?;
        let init = InitPrefix {
            emitted: before.level.initial,
            inserted: before.roots,
        };
        let mut bfs = BreadthFirst::begin(init).ok_or(ClaimError::Counts)?;
        if stop.last.parent == 0 {
            counts(
                before.level.level.get() == 1
                    && before.level.width.get() == before.roots
                    && before.level.generated == before.level.initial
                    && before.level.distinct == before.roots
                    && before.generated == before.level.initial
                    && before.distinct == before.roots,
            )?;
        } else {
            bfs = bfs
                .resume(
                    before.level,
                    stop.last.parent,
                    before.generated,
                    before.distinct,
                )
                .ok_or(ClaimError::Counts)?;
        }
        counts(before.widest >= before.roots.max(before.level.width.get()))?;
        counts(stop.root < before.level.initial)?;
        self.state(&stop.root_state)?;
        require(size(&stop.steps) + 1 == before.level.level.get())?;
        for step in &stop.steps {
            self.state(&step.state)?;
            step.occurrence.admit(&mut self.index)?;
        }
        self.index.initial = before.roots;
        self.index.widest = before.widest;

        let delta = self.visit(
            VisitInput {
                expansion: &stop.last,
                source: stop.end_state(),
                from: source(stop.last.parent, before.roots),
                evidence: VisitEvidence::Path(HashSet::new()),
                end,
            },
            &mut Order::default(),
        )?;
        let counts = bfs.expand(delta).ok_or(ClaimError::Counts)?;
        self.index.widest = self.index.widest.max(bfs.width());
        Ok(ClosingTotals::Bfs(counts))
    }

    fn expansion_stop(&mut self, exit: &'a ExpansionStop) -> ResultOf<ClosingTotals> {
        let totals = self.stop_path(&exit.path, Some(&exit.failure))?;
        let stepped = self
            .mode
            .parent_order()
            .contains(&ParentStep::TemporalNextAtoms);
        match &exit.step {
            None => {}
            Some(step) => {
                require(self.request.liveness && stepped)?;
                match step {
                    StoppedStep::Passed => {}
                    StoppedStep::Raised(raised) => {
                        self.raised_on(exit.path.end_state(), raised)?;
                    }
                    StoppedStep::Violated { property, path } => {
                        self.stopped_walk(&exit.path, property, path)?;
                    }
                }
            }
        }
        Ok(totals)
    }

    fn temporal_next_stop(&mut self, exit: &'a TemporalNextStop) -> ResultOf<ClosingTotals> {
        require(
            self.request.liveness
                && self
                    .mode
                    .parent_order()
                    .contains(&ParentStep::TemporalNextAtoms),
        )?;
        let totals = self.stop_path(&exit.path, None)?;
        self.raised_on(exit.path.end_state(), &exit.raised)?;
        Ok(totals)
    }

    fn orbits_raised(&mut self, exit: &'a OrbitsRaised) -> ResultOf<ClosingTotals> {
        require(self.request.liveness)?;
        self.name(List::Atom, &exit.atom)?;
        exit.fault.admit(FaultContext::TemporalAction)?;
        Ok(ClosingTotals::Unavailable)
    }

    fn finite_stop(&mut self, exit: &'a FiniteTemporalStop) -> ResultOf<ClosingTotals> {
        require(self.request.liveness)?;
        let totals = self.stop_path(&exit.stop, None)?;
        if let ClosingTotals::Bfs(b) = totals {
            counts((b.queue == 0) == (exit.status == TemporalStatus::Complete))?;
        }
        self.stopped_walk(&exit.stop, &exit.property, &exit.path)?;
        Ok(totals)
    }

    /// Admits a finite counterexample of a search that holds only the path to its last row
    fn stopped_walk(
        &mut self,
        stop: &StopPath,
        property: &'a Check,
        path: &'a Path,
    ) -> ResultOf<()> {
        self.name(List::Temporal, property)?;
        counts(path.initial.ordinal < stop.before.level.initial)?;
        self.state(&path.initial.state)?;
        for step in &path.steps {
            self.state(&step.state)?;
            step.occurrence.admit(&mut self.index)?;
        }
        Ok(())
    }

    fn cycle_stop(&mut self, exit: &'a LassoStop) -> ResultOf<ClosingTotals> {
        require(self.request.liveness)?;
        let totals = self.stop_path(&exit.stop, None)?;
        if let ClosingTotals::Bfs(b) = totals {
            counts((b.queue == 0) == (exit.status == TemporalStatus::Complete))?;
        }
        counts(exit.lasso.initial < exit.stop.before.level.initial)?;
        self.lasso(&exit.lasso, None)?;
        Ok(totals)
    }

    /// A failed expansion, with the liveness step only a search with temporal checks makes
    fn expansion(
        &mut self,
        exit: &'a ExpansionExit,
        earlier: &'a [Event],
    ) -> ResultOf<ClosingTotals> {
        let totals = self.history(&exit.history, earlier, Some(&exit.failure))?;
        let stepped = self
            .mode
            .parent_order()
            .contains(&ParentStep::TemporalNextAtoms);
        match &exit.step {
            None => {}
            Some(step) => {
                require(self.request.liveness && stepped)?;
                match step {
                    StoppedStep::Passed => {}
                    StoppedStep::Raised(raised) => self.raised(&exit.history, raised)?,
                    StoppedStep::Violated { property, path } => {
                        self.name(List::Temporal, property)?;
                        self.graph.path(path, &exit.history)?;
                    }
                }
            }
        }
        Ok(totals)
    }

    fn lasso(&mut self, l: &'a Lasso, history: Option<&History>) -> ResultOf<u64> {
        require(self.request.liveness)?;
        self.name(List::Temporal, &l.property)?;
        let close = at(&l.nodes, l.close_to).map_err(|_| ClaimError::Lasso)?;
        if let Acceptance::Sets { witnesses } = &l.acceptance {
            let cycle = l.close_to..size(&l.nodes);
            if witnesses.is_empty() || witnesses.iter().any(|i| !cycle.contains(i)) {
                return Err(ClaimError::Lasso);
            }
        }
        if let Some(views) = &l.views {
            self.state(&views.arrival)?;
            let turn = usize::try_from(views.nodes).map_err(|_| ClaimError::Lasso)?;
            let turns = l.nodes[l.close_to as usize..].chunks(turn.max(1));
            let first = turns.clone().next().ok_or(ClaimError::Lasso)?;
            let alike = |t: &[Node]| {
                t.iter()
                    .map(|n| n.tableau)
                    .eq(first.iter().map(|n| n.tableau))
            };
            if turn == 0 || first.len() != turn || !turns.into_iter().all(alike) {
                return Err(ClaimError::Lasso);
            }
        }
        if let Some(h) = history {
            self.graph.root(l.initial, &l.nodes[0].state, h)?
        }
        let arrival = l.views.as_ref().map_or(&close.state, |v| &v.arrival);
        let mut edges = HashMap::new();
        for (i, n) in l.nodes.iter().enumerate() {
            self.state(&n.state)?;
            let target = l.nodes.get(i + 1).map_or(arrival, |n| &n.state);
            // the search expanded the states it kept, and a walk of views leaves those
            let listed = history.is_some() && (l.views.is_none() || self.graph.keeps(&n.state));
            n.edge.admit(&mut self.index)?;
            match &n.edge {
                Edge::Stutter {} => {
                    require(n.state == *target)?;
                    if listed {
                        // BFS dequeues a prefix of the discovery order
                        let id = *self
                            .graph
                            .identity
                            .get(n.state.as_slice())
                            .ok_or(ClaimError::Evidence)?;
                        require(id < self.graph.dequeued && self.graph.discovery(id)? == n.state)?;
                    }
                }
                Edge::Real { occurrence: o } => {
                    if listed {
                        require(
                            self.graph.transitions.get(&(&n.state, o)) == Some(&target.as_slice()),
                        )?
                    }
                    let (state, copies) = edges
                        .entry((&n.state, o.slot, &o.cursor))
                        .or_insert((target, 0));
                    require(*state == target)?;
                    *copies = (*copies).max(u64::from(o.copy) + 1);
                }
            }
        }
        edges.values().try_fold(0u64, |sum, (_, copies)| {
            sum.checked_add(*copies).ok_or(ClaimError::Counts)
        })
    }
    fn temporal(
        &mut self,
        h: &'a History,
        events: &'a [Event],
        status: &TemporalStatus,
    ) -> ResultOf<ClosingTotals> {
        require(self.request.liveness)?;
        let t = self.history(h, events, None)?;
        if let ClosingTotals::Bfs(b) = t {
            counts((b.queue == 0) == (*status == TemporalStatus::Complete))?
        }
        Ok(t)
    }
    fn cycle(&mut self, l: &'a LassoExit, events: &'a [Event]) -> ResultOf<ClosingTotals> {
        let t = self.temporal(&l.history, events, &l.status)?;
        self.lasso(&l.lasso, Some(&l.history))?;
        Ok(t)
    }
    fn finite(
        &mut self,
        f: &'a FiniteTemporalExit,
        events: &'a [Event],
    ) -> ResultOf<ClosingTotals> {
        let t = self.temporal(&f.history, events, &f.status)?;
        self.name(List::Temporal, &f.property)?;
        self.graph.path(&f.path, &f.history)?;
        Ok(t)
    }
    fn continued(&mut self, exit: &'a ContinueExit) -> ResultOf<ClosingTotals> {
        match exit {
            ContinueExit::Finished {
                violations,
                counts: finished,
            } => match finished {
                FinishedCounts::Recorded(h) => {
                    let t = self.history(h, violations, None)?;
                    counts(matches!(t,ClosingTotals::Bfs(b) if b.queue==0))?;
                    Ok(t)
                }
                FinishedCounts::Unavailable(h) => {
                    self.history(h, violations, None)?;
                    Ok(ClosingTotals::Unavailable)
                }
            },
            ContinueExit::Interrupted { earlier, terminal } => match terminal.as_ref() {
                FatalEvent::Expansion(e) => self.expansion(e, earlier),
                FatalEvent::Init(x) => self.init(x, earlier),
                FatalEvent::TemporalNext(x) => self.temporal_next(x, earlier),
                FatalEvent::SafetyTemporal(x) => self.finite(x, earlier),
                FatalEvent::Lasso(x) => self.cycle(x, earlier),
            },
        }
    }

    fn walk(&mut self, path: &Path, initial: u64) -> ResultOf<u64> {
        counts(path.initial.ordinal < initial)?;
        self.state(&path.initial.state)?;
        let mut needed = 0u64;
        for step in &path.steps {
            self.state(&step.state)?;
            step.occurrence.admit(&mut self.index)?;
            needed = needed
                .checked_add(u64::from(step.occurrence.copy) + 1)
                .ok_or(ClaimError::Counts)?;
        }
        Ok(needed)
    }
    fn simulation(&mut self, s: &'a SimulationExit, w: &WalkRequest) -> ResultOf<ClosingTotals> {
        let stats = s.stats;
        let requested = if w.selected_walk.is_some() {
            1
        } else {
            w.requested.get()
        };
        let available = stats.successors().ok_or(ClaimError::Simulation)?;
        counts(
            stats.max_depth_reached <= w.depth.get()
                && stats.max_depth_reached <= stats.total_depth
                && stats.total_depth
                    <= stats
                        .completed_walks
                        .saturating_mul(stats.max_depth_reached)
                && stats.total_depth <= available,
        )?;
        let init = stats.initial;
        match &s.end {
            WalkEnd::EmptyInit => {
                counts(init == 0 && available == 0 && stats.completed_walks == 0)?
            }
            WalkEnd::AllPrunedInit => {
                counts(init > 0 && available == 0 && stats.completed_walks == 0)?
            }
            WalkEnd::Init(failure) => {
                counts(stats.completed_walks == 0 && available == 0)?;
                match failure {
                    WalkInit::Generation(f) => {
                        counts(init == 0)?;
                        f.admit(FaultContext::State)?
                    }
                    WalkInit::Incomplete { ordinal, state } => {
                        counts(*ordinal < init)?;
                        self.partial(state)?
                    }
                    WalkInit::Check {
                        initial,
                        failure: f,
                    } => {
                        counts(initial.ordinal < init)?;
                        self.state(&initial.state)?;
                        let admission = match f {
                            InitialCheck::Constraint { .. } => Admission::BeforeInsertion,
                            InitialCheck::Invariant { .. } => Admission::New,
                            InitialCheck::View { .. }
                            | InitialCheck::Atom { .. }
                            | InitialCheck::Property { .. } => {
                                return Err(ClaimError::WrongMode);
                            }
                        };
                        self.initial(&admission, f)?;
                    }
                }
            }
            WalkEnd::Completed => counts(init > 0 && stats.completed_walks == requested)?,
            WalkEnd::Failure { .. }
            | WalkEnd::Lasso(_)
            | WalkEnd::TemporalEvalError { .. }
            | WalkEnd::SafetyTemporal { .. } => {
                counts(init > 0 && stats.completed_walks < requested)?;
                let needed = match &s.end {
                    WalkEnd::Lasso(l) => {
                        counts(l.initial < init)?;
                        self.lasso(l, None)?
                    }
                    WalkEnd::TemporalEvalError {
                        path,
                        property,
                        fault,
                    } => {
                        require(self.request.liveness)?;
                        self.name(List::Temporal, property)?;
                        fault.admit(FaultContext::TemporalAction)?;
                        self.walk(path, stats.initial)?
                    }
                    WalkEnd::SafetyTemporal { path, property } => {
                        require(self.request.liveness)?;
                        self.name(List::Temporal, property)?;
                        self.walk(path, stats.initial)?
                    }
                    WalkEnd::Failure {
                        path,
                        successors,
                        failure,
                    } => {
                        let mut builds = Builds::default();
                        for step in successors {
                            self.state(&step.state)?;
                            builds.emit(&mut self.index, &step.occurrence, &step.state)?;
                        }
                        match failure {
                            ExpansionFault::Next { occurrence, fault } => {
                                builds.incomplete(&mut self.index, occurrence)?;
                                fault.admit(FaultContext::Next)?;
                            }
                            ExpansionFault::SuccessorUnassigned { occurrence, state } => {
                                builds.incomplete(&mut self.index, occurrence)?;
                                state.iter().try_for_each(|state| self.partial(state))?;
                            }
                            ExpansionFault::Constraint {
                                occurrence,
                                constraint,
                                fault,
                            } => {
                                builds.incomplete(&mut self.index, occurrence)?;
                                fault.admit(constraint.context())?;
                                require(self.mode.succ_order().contains(&constraint.step()))?;
                            }
                            ExpansionFault::Check(f) => {
                                require(!successors.is_empty())?;
                                // the replay of a walk supplies no class
                                require(!matches!(f, SuccessorCheck::Unclassified { .. }))?;
                                self.register_successor(f)?;
                                f.admit(
                                    self.mode,
                                    if path.steps.is_empty() {
                                        ExpandedState::Initial
                                    } else {
                                        ExpandedState::Reached
                                    },
                                )?;
                            }
                            // the simulator fingerprints no state
                            ExpansionFault::Fingerprint { .. } => {
                                return Err(ClaimError::Simulation);
                            }
                            ExpansionFault::Deadlock => require(self.request.deadlock)?,
                        }
                        // the successor a constraint raised on was generated, but the
                        // claim holds no state for it
                        let raised = matches!(failure, ExpansionFault::Constraint { .. });
                        let generated = size(successors) + u64::from(raised);
                        if stats.completed_walks == 0 && path.steps.is_empty() {
                            counts(generated == available)?
                        }
                        self.walk(path, stats.initial)?
                            .checked_add(generated)
                            .ok_or(ClaimError::Counts)?
                    }
                    WalkEnd::Completed
                    | WalkEnd::Init(_)
                    | WalkEnd::EmptyInit
                    | WalkEnd::AllPrunedInit => return Err(ClaimError::Simulation),
                };
                counts(needed <= available - stats.total_depth)?;
            }
        }
        Ok(ClosingTotals::Unavailable)
    }

    fn exit(&mut self, x: &'a SearchExit) -> ResultOf<ClosingTotals> {
        // the arms below rely on this for the bound of a depth-limited search and its lack of
        // temporal checks
        self.request
            .admit_search()
            .map_err(|_| ClaimError::WrongMode)?;
        match x {
            SearchExit::Startup(start) => {
                if matches!(start, Startup::TemporalError { .. }) {
                    require(self.request.liveness)?
                }
                Ok(ClosingTotals::Unavailable)
            }
            SearchExit::Stopped(s) => {
                match &s.reason {
                    Stop::Fork { path } => {
                        let Progress::WorkerStop(at) = s.progress else {
                            return Err(ClaimError::Counts);
                        };
                        let depth = size(&path.steps) + 1;
                        let needed = self.walk(path, at.initial)?;
                        counts(
                            needed <= at.generated.saturating_sub(at.initial)
                                && (depth..=depth + 1).contains(&at.diameter)
                                && depth <= at.distinct.saturating_sub(at.queue),
                        )?;
                    }
                    Stop::Refusal { trap, stage, .. } => {
                        trap_provenance(*trap, *stage, TrapClass::Unsupported)?;
                    }
                    Stop::Unsettled { trap, stage, .. } => {
                        trap_provenance(*trap, *stage, TrapClass::Unsettled)?;
                    }
                    Stop::Capacity { .. } | Stop::Internal { .. } => {}
                    Stop::Encoding { site, reason, .. } => {
                        require(matches!(
                            classify_site(site.get()),
                            SiteRef::Table(_) | SiteRef::Fork | SiteRef::Truncated | SiteRef::None
                        ))?;
                        require(reason.is_none_or(TrapReason::is_encoding_limit))?;
                    }
                }
                let bfs = matches!(self.mode, CheckMode::Bfs | CheckMode::Continue);
                counts(match s.progress {
                    Progress::BeforeInit | Progress::Unavailable => true,
                    Progress::InitPrefix(p) => bfs && p.close().is_some(),
                    Progress::InitBatch(b) => {
                        !bfs && b.close().is_some()
                            && (self.mode == CheckMode::Dfid || b.inserted == 0)
                    }
                    Progress::BfsFrontier(f) => {
                        bfs && f.reachable_with_deadlock(self.request.deadlock)
                    }
                    Progress::DfidIteration(i) => {
                        matches!(self.request.search, Search::Dfid { bound, .. } if bound == i.bound)
                            && (2..=i.bound.get()).contains(&i.iteration.get())
                            && i.counts.distinct <= i.counts.generated
                    }
                    Progress::WorkerStop(t) => bfs && t.reachable(),
                })?;
                Ok(ClosingTotals::Unavailable)
            }
            SearchExit::Bfs(b) => {
                if self.mode != CheckMode::Bfs {
                    return Err(ClaimError::WrongMode);
                }
                match b {
                    BfsExit::Finished { totals, roots } => {
                        counts(totals.finished_with_roots(*roots, self.request.deadlock))?;
                        self.index.initial = *roots;
                        Ok(ClosingTotals::Bfs(*totals))
                    }
                    BfsExit::Paused(p) => {
                        counts(
                            p.frontier.reachable_with_deadlock(self.request.deadlock)
                                && p.frontier.fits_roots(p.roots),
                        )?;
                        Ok(ClosingTotals::Unavailable)
                    }
                    BfsExit::InitFailure(i) => self.init(i, &[]),
                    BfsExit::ExpansionFailure(e) => self.expansion(e, &[]),
                    BfsExit::ExpansionStop(e) => self.expansion_stop(e),
                    BfsExit::TemporalNext(x) => self.temporal_next(x, &[]),
                    BfsExit::TemporalNextStop(x) => self.temporal_next_stop(x),
                    BfsExit::Lasso(x) => self.cycle(x, &[]),
                    BfsExit::LassoStop(x) => self.cycle_stop(x),
                    BfsExit::OrbitsRaised(x) => self.orbits_raised(x),
                    BfsExit::SafetyTemporal(x) => self.finite(x, &[]),
                    BfsExit::SafetyTemporalStop(x) => self.finite_stop(x),
                }
            }
            SearchExit::Dfid(d) => {
                let Search::Dfid { bound, .. } = self.request.search else {
                    return Err(ClaimError::WrongMode);
                };
                match d {
                    DfidExit::Finished {
                        bound: b,
                        counts: t,
                        depth,
                        initial,
                        completion,
                    } => {
                        counts(*b == bound && t.distinct <= t.generated)?;
                        counts(
                            initial.close().is_some()
                                && initial.inserted <= t.distinct
                                && initial.size <= t.generated
                                && t.distinct - initial.inserted <= t.generated - initial.size
                                && (*depth == 0) == (initial.size == 0)
                                && (initial.inserted == 0) == (t.distinct == 0)
                                && *depth
                                    <= t.distinct - initial.inserted + u64::from(initial.size > 0),
                        )?;
                        match completion {
                            Completion::Exhausted => counts(*depth < bound.get())?,
                            Completion::BoundReached => counts(*depth == bound.get())?,
                        }
                        Ok(ClosingTotals::Dfid(*t))
                    }
                    DfidExit::InitFailure(i) => self.init(i, &[]),
                    DfidExit::ExpansionFailure(e) => self.expansion(e, &[]),
                }
            }
            SearchExit::Continue(c) => {
                if self.mode != CheckMode::Continue {
                    return Err(ClaimError::WrongMode);
                }
                self.continued(c)
            }
            SearchExit::Simulate(s) => match &self.request.search {
                Search::Simulate(w) | Search::Generate(w) => self.simulation(s, w),
                Search::Bfs | Search::Dfid { .. } | Search::Continue => Err(ClaimError::WrongMode),
            },
        }
    }
}

// DFID can revisit a discovery at its marked depth in a later iteration.
// the active DFS stack, not BFS dequeue order, determines the next legal parent
#[derive(Default)]
struct DepthMarks {
    limit: u64,
    depths: HashMap<u64, u64>,
    expanded: HashMap<u64, u64>,
    stack: Vec<u64>,
    children: HashSet<(u64, u64)>,
}
impl DepthMarks {
    fn enter(
        &mut self,
        id: u64,
        depth: NonZeroU64,
        current: NonZeroU64,
        bound: NonZeroU64,
        roots: u64,
    ) -> ResultOf<()> {
        let level = depth.get();
        require(current <= bound && depth < current)?;
        if current.get() != self.limit {
            require(current.get() == self.limit.max(1).saturating_add(1) && level == 1)?;
            self.limit = current.get();
            self.stack.clear();
            self.children.clear();
        }
        require(self.expanded.insert(id, self.limit) != Some(self.limit))?;
        let prior = usize::try_from(level - 1).map_err(|_| ClaimError::Evidence)?;
        require(prior <= self.stack.len())?;
        self.stack.truncate(prior);
        match self.stack.last() {
            None => require(id < roots)?,
            Some(parent) => require(
                self.depths.get(&id) == Some(&level) && self.children.contains(&(*parent, id)),
            )?,
        }
        self.stack.push(id);
        Ok(())
    }
    fn record(&mut self, depth: NonZeroU64, row: &Expansion, graph: &Graph<'_>) -> ResultOf<()> {
        for e in row
            .emissions
            .iter()
            .filter(|e| e.candidate.admission.kept())
        {
            let id = *graph
                .identity
                .get(e.candidate.state.as_slice())
                .ok_or(ClaimError::Evidence)?;
            if e.candidate.admission == Admission::New {
                self.depths.insert(id, depth.get() + 1);
            }
            self.children.insert((row.parent, id));
        }
        Ok(())
    }
}

// A stop path only proves uniqueness among this expansion's new states.
// A history additionally binds discovery IDs across rows.
enum VisitEvidence<'a> {
    History { row: u64, unchecked: u64 },
    Path(HashSet<&'a [u64]>),
}

struct VisitInput<'a> {
    expansion: &'a Expansion,
    source: &'a [u64],
    from: ExpandedState,
    evidence: VisitEvidence<'a>,
    end: Option<&'a ExpansionFault>,
}
fn root_count(roots: &[Candidate]) -> u64 {
    roots
        .iter()
        .filter(|r| r.admission == Admission::New)
        .count() as u64
}
fn source(parent: u64, roots: u64) -> ExpandedState {
    if parent < roots {
        ExpandedState::Initial
    } else {
        ExpandedState::Reached
    }
}
#[derive(Default)]
struct Order(Option<Position>);
#[derive(PartialOrd, Ord, PartialEq, Eq)]
enum Position {
    Init(u64, usize, u32),
    Successor(u64, u64, usize, u32),
}
impl Order {
    fn advance(&mut self, next: Position) -> ResultOf<()> {
        if self.0.as_ref().is_some_and(|prev| *prev >= next) {
            return Err(ClaimError::Continuation);
        }
        self.0 = Some(next);
        Ok(())
    }
    fn init(&mut self, k: u64, f: &InitialCheck) -> ResultOf<()> {
        let index = match f {
            InitialCheck::Invariant { which, .. }
            | InitialCheck::Property { which, .. }
            | InitialCheck::Constraint { which, .. }
            | InitialCheck::Atom { which, .. } => which.index,
            InitialCheck::View { .. } => 0,
        };
        let stage = CheckMode::Continue
            .init_order()
            .iter()
            .position(|s| *s == f.step())
            .ok_or(ClaimError::Evidence)?;
        self.advance(Position::Init(k, stage, index))
    }
    fn succ(&mut self, row: u64, k: u64, f: &SuccessorCheck) -> ResultOf<()> {
        let index = match f {
            SuccessorCheck::Invariant { .. }
            | SuccessorCheck::Unclassified { .. }
            | SuccessorCheck::ActionProperty { .. }
            | SuccessorCheck::View { .. } => 0,
            SuccessorCheck::Constraint { which, .. }
            | SuccessorCheck::ActionConstraint { which, .. } => which.index,
        };
        let stage = CheckMode::Continue
            .succ_order()
            .iter()
            .position(|s| *s == f.step())
            .ok_or(ClaimError::Evidence)?;
        self.advance(Position::Successor(row, k, stage, index))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec;

    #[test]
    fn simulation_registers_the_failed_successor_check() {
        let words = NonZeroU64::MIN;
        let walk = WalkRequest {
            seed: 1,
            depth: std::num::NonZeroU64::MIN,
            workers: std::num::NonZeroU32::MIN,
            requested: words,
            selected_walk: None,
            actions: 1,
            refuse_draws: false,
            keep_behaviors: false,
        };
        let request = Request {
            startup: crate::wire::claim::StartupId::fresh(),
            execution: crate::wire::claim::ExecutionId::fresh(),
            encoding: crate::wire::claim::Encoding::Scalar,
            model: NonEmpty::try_from(String::from("Counter")).unwrap(),
            words,
            deadlock: true,
            liveness: false,
            seen_states: false,
            search: Search::Simulate(walk.clone()),
        };
        let exit = SimulationExit {
            stats: WalkStats {
                initial: 1,
                generated: 2,
                completed_walks: 0,
                max_depth_reached: 0,
                total_depth: 0,
            },
            end: WalkEnd::Failure {
                path: Path {
                    initial: Initial {
                        ordinal: 0,
                        state: vec![0],
                    },
                    steps: vec![],
                },
                successors: vec![Step {
                    state: vec![1],
                    occurrence: Occurrence {
                        action: 1,
                        emission: 0,
                        slot: 1,
                        cursor: vec![],
                        copy: 0,
                    },
                }],
                failure: ExpansionFault::Check(SuccessorCheck::Invariant {
                    which: Check {
                        index: 3,
                        name: NonEmpty::try_from(String::from("Safe")).unwrap(),
                    },
                    fate: Fate::Kept,
                    predicate: Predicate::Violated {},
                }),
            },
        };
        let mut context = AdmissionContext::new(&request);
        assert_eq!(
            context.simulation(&exit, &walk).unwrap(),
            ClosingTotals::Unavailable
        );
        assert_eq!(context.names.get(&(List::Invariant, 3)), Some(&"Safe"));
    }
}
