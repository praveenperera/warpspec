//! What a worker thread runs: it takes over the coordinator's store and plan, then works
//! through the jobs of its pool in batches
//!
//! A worker collects its closures only as it opens a batch ([`Worker::open`]), when every result
//! it gave is bytes. Each job takes the [`CompletedBatch`] the last one left and gives back its
//! own, however it ends

use std::cell::{Cell, RefCell};
use std::ops::Range;
use std::sync::Arc;
use std::sync::atomic::Ordering;

use super::pool::{
    Carried, ExpandJob, INIT_WINDOW_BYTES, InitJob, InvJob, Job, Judging, PanicGuard, Shared,
    WORKER_STACK, WorkerInit, mark_init,
};
use super::results::{
    ActionId, InitMember, InvResult, ParentResult, SendBroken, SendFault, SuccEntry, Successors,
};
use super::wire::{
    decode_state, encodable, encode_key_with_refs, encode_state, encode_succ_state, encode_value,
    value_holds_filter,
};
use crate::action::{Sink, Succ, enumerate_counting};
use crate::check::{Breach, CheckError, Checks, InModel, NextCause, Permutations};
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{ClosureRoots, CompletedBatch, Machine, OpenBatch, St, Stage, TemporalRoots};
use crate::fingerprint::{self, State};
use crate::live::{ReadAhead, Reader, StepRow};
use crate::load::Program;
use crate::startup::{Installed, Invariant, Ordinal, ResolvedChecks};
use crate::value::{self, Atom, Cutoff, Value};

/// The most bytes of encoded states a worker holds for one member before it leaves the
/// member to the coordinator, so a window's states stay within a bounded footprint
const INIT_MEMBER_BYTES: usize = 32 << 20;

pub(super) fn worker_main(shared: Arc<Shared>, init: Arc<WorkerInit>) {
    let mut guard = PanicGuard {
        shared: &shared,
        armed: true,
    };
    // the worker's program shares the coordinator's frozen one, with an interner that starts
    // where the coordinator's stood and the coordinator's cfg constants
    let instance = Program::instance(Arc::clone(&init.program), &init.store);
    let prog = match instance {
        Ok(p) => p,
        Err(_) => {
            mark_init(&shared, true);
            guard.armed = false;
            return;
        }
    };
    let cutoff = Cutoff {
        deadline: Cell::new(init.deadline),
        cancel: init.limits.cancel.clone(),
    };
    let m = Machine::with_limits(
        &prog,
        // a worker reaches no host: the search it runs has no effect, and what IOUtils read
        // at startup comes to it with the coordinator's names
        init.denials.clone().worker_authority(),
        cutoff,
        init.limits.memory,
        WORKER_STACK,
    );
    let atoms: Vec<Atom> = init
        .store
        .names()
        .iter()
        .map(|n| prog.interner.atom(n))
        .collect();
    let base_ranked = atoms.len();

    if init.store.thaw(&m).is_err() {
        mark_init(&shared, true);
        guard.armed = false;
        return;
    }
    let Ok(Installed {
        checks: props,
        perms,
        reads,
    }) = init.handoff.plan.install(&m)
    else {
        mark_init(&shared, true);
        guard.armed = false;
        return;
    };
    m.scope_predicate_closures(&props);
    let carried = &init.handoff.carried;
    let reader = match (carried, reads) {
        (Carried::Settled(Some(plan)), Some((state, step))) => {
            Some(Reader::new(Arc::clone(plan), state, step))
        }
        (Carried::Settled(_) | Carried::Any, _) => None,
    };
    m.enter_stage(Stage::Search);
    let w = Worker {
        m: &m,
        prog: &prog,
        props: &props,
        perms: &perms,
        atoms: &atoms,
        base_ranked,
        carried,
        reader: reader.as_ref(),
    };
    mark_init(&shared, false);

    let mut local_epoch = 0u64;
    let mut idle = CompletedBatch::before_any();
    let mut buf = vec![None; prog.hir.vars.len()];

    loop {
        let job = {
            let mut st = shared.mu.lock().expect("pool mutex");
            while st.epoch == local_epoch && !st.shutdown {
                st = shared.cv_workers.wait(st).expect("pool mutex");
            }
            if st.shutdown {
                guard.armed = false;
                return;
            }
            local_epoch = st.epoch;
            st.job.clone()
        };

        if let Some(job) = job {
            let (took, done) = match job.as_ref() {
                Job::Expand(ej) => run_expand_job(w, &mut buf, ej, idle),
                Job::CheckInvs(ij) => run_inv_job(w, ij, idle),
                Job::Init(ij) => run_init_job(w, ij, idle),
            };
            idle = done;
            drop(job);
            let mut st = shared.mu.lock().expect("pool mutex");
            st.participants += usize::from(took);
            st.remaining = st.remaining.saturating_sub(1);
            if st.remaining == 0 {
                shared.cv_done.notify_one();
            }
        }
    }
}

fn fault_to_send(m: &Machine<'_>, f: Fault) -> SendFault {
    if let Some(why) = m.limits.memory.stopped() {
        return SendFault::Memory(why);
    }
    if m.expired() || m.past_deadline() {
        return SendFault::Limit;
    }
    match f {
        Fault::EffectRequired => SendFault::Unsupported(f.to_string()),
        Fault::Unsupported(w) => SendFault::Unsupported(w),
        Fault::MaybeEval(w) => SendFault::MaybeEval(w),
        other => SendFault::MaybeEval(format!("an evaluation error outside a state: {other}")),
    }
}

fn eval_invariants<'a>(
    m: &Machine<'a>,
    props: &ResolvedChecks<'a>,
    t: St<'_>,
    level: u64,
) -> R<Option<(Ordinal<Invariant>, Breach)>> {
    let _level = m.at_level(level);
    crate::check::first_invariant(m, props, t)
}

/// What one worker runs every job with
#[derive(Clone, Copy)]
struct Worker<'w, 'p> {
    m: &'w Machine<'p>,
    prog: &'p Program,
    props: &'w ResolvedChecks<'p>,
    perms: &'w Permutations,
    atoms: &'w [Atom],
    base_ranked: usize,
    carried: &'w Carried,
    reader: Option<&'w Reader<'p>>,
}

impl<'p> Worker<'_, 'p> {
    /// Opens the next batch, over what this worker keeps closures in between batches
    fn open(&self, done: CompletedBatch) -> (OpenBatch, R<()>) {
        let roots = ClosureRoots {
            states: &[],
            checks: self.props,
            temporal: self
                .reader
                .map_or(TemporalRoots::Unread, TemporalRoots::Reader),
        };
        self.m.open_batch(done, roots)
    }
}

/// Expands the parents of `job` this worker claims, a batch at a time. Whether it took any,
/// and the boundary its last batch left it at
fn run_expand_job(
    w: Worker<'_, '_>,
    buf: &mut Vec<Option<Value>>,
    job: &ExpandJob,
    mut done: CompletedBatch,
) -> (bool, CompletedBatch) {
    let mut took = false;
    let n = job.parents.ranges.len();
    let chunk = if n < 64 { 4 } else { 8 };
    loop {
        let start = job.cursor.fetch_add(chunk, Ordering::Relaxed);
        if start >= n {
            return (took, done);
        }
        let (batch, collected) = w.open(done);
        let ended = match collected {
            Ok(()) => expand_batch(w, buf, job, start..(start + chunk).min(n), &mut took),
            Err(f) => {
                took = true;
                let out = job.take_room(start);
                job.stop_at(start, ParentResult::stopped(out, fault_to_send(w.m, f)));
                true
            }
        };
        done = batch.complete();
        if ended {
            return (took, done);
        }
    }
}

/// Expands the parents `claimed`, and says whether the job ends there for this worker
fn expand_batch(
    w: Worker<'_, '_>,
    buf: &mut Vec<Option<Value>>,
    job: &ExpandJob,
    claimed: Range<usize>,
    took: &mut bool,
) -> bool {
    let Worker { m, prog, .. } = w;
    for idx in claimed {
        if idx > job.earliest_stop.load(Ordering::Relaxed) {
            return true;
        }
        if m.past_deadline() || m.limits.memory.stopped().is_some() {
            let fault = match m.limits.memory.stopped() {
                Some(why) => SendFault::Memory(why),
                None => SendFault::Limit,
            };
            job.stop_at(idx, ParentResult::stopped(job.take_room(idx), fault));
            return true;
        }
        *took = true;
        let pr = expand_one_parent(
            w,
            buf,
            &job.parents.buf[job.parents.ranges[idx].clone()],
            job.depth,
            job.judging,
            job.take_room(idx),
        );
        // Only update `earliest_stop` on unskippable stops (not on an un-deduplicated
        // `Kept` invariant failure, which may turn out to be a `Seen` duplicate whose
        // domain-form difference does not fail on the kept state).
        if pr.hand_back || pr.stops(prog, job.judging.checks()) {
            job.stop_at(idx, pr);
        } else {
            job.finish(idx, pr);
        }
    }
    false
}

fn expand_one_parent(
    w: Worker<'_, '_>,
    buf: &mut Vec<Option<Value>>,
    parent_wire: &[u8],
    depth: u64,
    judging: Judging,
    out: Successors,
) -> ParentResult {
    let Worker {
        m,
        prog,
        props,
        perms,
        atoms,
        base_ranked,
        carried,
        reader,
    } = w;
    let s = match decode_state(
        parent_wire,
        None,
        prog.hir.vars.len(),
        atoms,
        &prog.interner,
        m.budget(),
    ) {
        Ok(s) => s,
        Err(f) => {
            return ParentResult::stopped(out, fault_to_send(m, f));
        }
    };
    // Restore TLC's `Listed` marker on filters kept inside a state only when no VIEW is in
    // use. Under VIEW, if any state variable holds an unreduced `Origin::Filter`, fall back to
    // sequential execution so the per-filter `Listed` flag set by VIEW fingerprinting is exact.
    if prog.plan.view.is_some() && s.iter().any(value_holds_filter) {
        return ParentResult {
            out,
            count: 0,
            next_error: None,
            fault: None,
            hand_back: true,
        };
    }
    if prog.plan.view.is_none() {
        s.iter().for_each(value::fingerprinted);
    }

    let Successors {
        buf: mut wbuf,
        mut entries,
        mut composed,
        ahead,
    } = out;
    let (mut reading, unread) = match reader {
        Some(reader) => (Some(reader.read(m, &s, depth, ahead)), ReadAhead::default()),
        None => (None, ahead),
    };
    let mut count = 0u64;
    let composed_so_far = Cell::new(0);
    let mut fresh = false;
    let mut next_admit_bytes = 1usize << 20;
    let mut next_admit_entries = 4096usize;
    let _level = m.at_level(depth);

    let res = {
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| -> R<bool> {
            count += 1;
            composed.note(entries.len(), composed_so_far.get());
            // Enforce memory gate and deadline on high-fanout parents before buffering grows.
            if wbuf.len() >= next_admit_bytes {
                m.limits.memory.admit(wbuf.len() as u64, || {
                    format!("buffering {} successors of a state", entries.len())
                })?;
                next_admit_bytes = wbuf.len().saturating_add(1 << 20);
            }
            if entries.len() >= next_admit_entries {
                m.limits.memory.admit(
                    (entries.len().saturating_mul(size_of::<SuccEntry>())) as u64,
                    || format!("buffering {} successors of a state", entries.len()),
                )?;
                if m.past_deadline() {
                    return Err(Fault::unsupported("evaluation passed the time limit"));
                }
                next_admit_entries = entries.len().saturating_add(4096);
            }
            let action = ActionId::of(act.split());
            let kept = match m.judge(Some(&s), t.st(), depth + 1, known, judging.checks()) {
                Ok(InModel::Kept) => true,
                Ok(InModel::Pruned) => false,
                Ok(InModel::NotBoolean(by, why)) => {
                    let vars = t
                        .iter()
                        .map(|v| {
                            let st = wbuf.len();
                            encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                            Some(st..wbuf.len())
                        })
                        .collect();
                    entries.push(SuccEntry::ConstraintBroken {
                        action,
                        message: why,
                        cause: NextCause::ConstraintNotBoolean(by),
                        vars,
                    });
                    return Ok(false);
                }
                Err((by, f)) => {
                    let (message, cause) = CheckError::constraint(f, by)?;
                    let vars = t
                        .iter()
                        .map(|v| {
                            let st = wbuf.len();
                            encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                            Some(st..wbuf.len())
                        })
                        .collect();
                    entries.push(SuccEntry::ConstraintBroken {
                        action,
                        message,
                        cause,
                        vars,
                    });
                    return Ok(false);
                }
            };

            let mut stop_now = false;
            if kept {
                let derived = fingerprint::state_key(m, prog, perms, State::Held(t), depth + 1)?;
                let hash = derived.hash(State::Held(t));
                let eff_st = match &derived.state {
                    Some(v) => St::Full(v),
                    None => t.st(),
                };
                let settled = match &derived.state {
                    Some(v) => carried.takes(v.iter()),
                    None => carried.takes(t.iter()),
                };
                if !settled {
                    fresh = true;
                    return Ok(false);
                }
                let inv_breach = match judging {
                    Judging::All => eval_invariants(m, props, eff_st, depth + 1)?,
                    Judging::KeptInvariantsLater | Judging::Temporal => None,
                };
                // Action properties run on every generated step (Seen or New), but an error
                // evaluating an action property must not discard an earlier `inv_breach` on a
                // newly discovered state, so store the `Result` and resolve order at commit.
                let act_prop = match judging.checks() {
                    Checks::All => m
                        .action_properties(props, &s, eff_st, depth)
                        .map_err(|f| fault_to_send(m, f)),
                    Checks::Temporal => Ok(None),
                };
                if !matches!(act_prop, Ok(None)) {
                    stop_now = true;
                }
                let state = match &derived.state {
                    Some(v) => encode_state(&mut wbuf, v, base_ranked, &mut fresh),
                    None => encode_succ_state(&mut wbuf, &s, t, base_ranked, &mut fresh),
                };
                if prog.plan.view.is_some() && t.iter().any(value_holds_filter) {
                    fresh = true;
                    return Ok(false);
                }
                let derived_key = derived
                    .key
                    .as_ref()
                    .map(|k| encode_key_with_refs(&mut wbuf, k, t, base_ranked, &mut fresh));
                let ahead = match &mut reading {
                    Some(reading) if !stop_now && inv_breach.is_none() => {
                        reading.step(hash, || match &derived.state {
                            Some(v) => v.clone(),
                            None => t.to_list(),
                        })
                    }
                    Some(_) | None => StepRow::default(),
                };
                entries.push(SuccEntry::Kept {
                    state,
                    derived_key,
                    hash,
                    action,
                    inv_breach,
                    act_prop,
                    ahead,
                });
            } else {
                let inv_breach = match judging.checks() {
                    Checks::All => eval_invariants(m, props, t.st(), depth + 1)?,
                    Checks::Temporal => None,
                };
                let act_prop = match judging.checks() {
                    Checks::All if inv_breach.is_none() => m
                        .action_properties(props, &s, t.st(), depth)
                        .map_err(|f| fault_to_send(m, f)),
                    Checks::All | Checks::Temporal => Ok(None),
                };
                if inv_breach.is_some() || !matches!(act_prop, Ok(None)) {
                    stop_now = true;
                }
                let state = if stop_now {
                    encode_succ_state(&mut wbuf, &s, t, base_ranked, &mut fresh)
                } else {
                    0..0
                };
                entries.push(SuccEntry::Pruned {
                    state,
                    action,
                    inv_breach,
                    act_prop,
                });
            }
            if prog.interner.ranked() > base_ranked {
                fresh = true;
                return Ok(false);
            }
            Ok(!stop_now)
        };
        let mut sink = Sink::new(&mut emit);
        enumerate_counting(m, &s, buf, &mut sink, &composed_so_far)
    };
    buf.iter_mut().for_each(|x| *x = None);

    fresh |= prog.interner.ranked() > base_ranked;
    let ahead = match reading {
        Some(reading) if res.is_ok() && !fresh => reading.finish(),
        Some(reading) => reading.abandon(),
        None => unread,
    };
    fresh |= prog.interner.ranked() > base_ranked;

    match res {
        Ok(extra) => {
            count += extra;
            ParentResult {
                out: Successors {
                    buf: wbuf,
                    entries,
                    composed,
                    ahead,
                },
                count,
                next_error: None,
                fault: None,
                hand_back: fresh,
            }
        }
        Err(f) => {
            count += f.extra_generated;
            if f.partial.is_some() {
                count += 1;
            }
            if f.fault.is_refusal() {
                return ParentResult {
                    out: Successors {
                        buf: wbuf,
                        entries,
                        composed,
                        ahead,
                    },
                    count,
                    next_error: None,
                    fault: Some(fault_to_send(m, f.fault)),
                    hand_back: fresh,
                };
            }
            let (message, cause) =
                CheckError::generation(f.fault, f.partial.is_some(), f.in_compose)
                    .expect("refusals returned above");
            let partial = f.partial.map(|p| {
                let vars = p.vars.iter().map(|v| {
                    v.as_ref().map(|v| {
                        let st = wbuf.len();
                        encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                        st..wbuf.len()
                    })
                });
                (vars.collect(), ActionId::of(p.label.split))
            });
            ParentResult {
                out: Successors {
                    buf: wbuf,
                    entries,
                    composed,
                    ahead,
                },
                count,
                next_error: Some(SendBroken {
                    in_compose: f.in_compose,
                    action: f.split.map(ActionId::of),
                    message,
                    cause,
                    partial,
                }),
                fault: None,
                hand_back: fresh,
            }
        }
    }
}

/// The states one worker finds of the member of Init's first choice it is walking
#[derive(Default)]
struct MemberWalk {
    /// The member's place in the window
    at: usize,
    buf: Vec<u8>,
    states: Vec<(Range<usize>, bool)>,
    /// The bytes this member charged the window
    charged: usize,
    /// Why the walk stopped before the member's end, if it did
    left: Option<Left>,
}

/// Why a worker leaves a member of Init's first choice
#[derive(Clone, Copy)]
enum Left {
    GiveUp,
    Deferred,
}

/// The members of a window one worker claims, in order, as its one walk of Init asks for them
struct Claims<'j, 'm, 'p> {
    m: &'m Machine<'p>,
    prog: &'p Program,
    atoms: &'j [Atom],
    job: &'j InitJob,
    walk: &'j RefCell<MemberWalk>,
    took: bool,
    /// The member being walked
    at: Option<usize>,
}

impl Claims<'_, '_, '_> {
    /// Claims the next member, unless the window ends before it
    fn claim(&mut self) -> Option<usize> {
        let idx = self.job.cursor.fetch_add(1, Ordering::Relaxed);
        let within = idx < self.job.results.len() && idx <= self.job.last.load(Ordering::Relaxed);
        self.took |= within;
        self.at = within.then_some(idx);
        self.walk.borrow_mut().at = idx;
        self.at
    }

    /// Records what the member being walked came to, `whole` when its walk met no error
    fn settle(&mut self, whole: bool) {
        let Some(idx) = self.at.take() else {
            return;
        };
        let walk = self.walk.take();
        let fresh = self.prog.interner.ranked() > self.atoms.len();
        let left = if !whole || fresh {
            Some(Left::GiveUp)
        } else {
            walk.left
        };
        let result = match left {
            None => InitMember::States {
                buf: walk.buf,
                states: walk.states,
            },
            Some(left) => {
                // the states this worker drops leave the window's budget to the others
                self.job.bytes.fetch_sub(walk.charged, Ordering::Relaxed);
                self.job.last.fetch_min(idx, Ordering::Relaxed);
                match left {
                    Left::GiveUp => InitMember::GiveUp,
                    Left::Deferred => InitMember::Deferred,
                }
            }
        };
        *self.job.results[idx].lock().expect("init result slot") = Some(result);
    }
}

impl crate::action::MemberFeed for Claims<'_, '_, '_> {
    fn next(&mut self) -> R<Option<Value>> {
        self.settle(true);
        let Some(idx) = self.claim() else {
            return Ok(None);
        };
        let wire = &self.job.members.buf[self.job.members.ranges[idx].clone()];
        let member = decode_state(
            wire,
            None,
            1,
            self.atoms,
            &self.prog.interner,
            self.m.budget(),
        )?;
        Ok(member.first().cloned())
    }
}

/// Walks Init once as the coordinator's walk would, giving its first choice each member of
/// the window this worker claims and keeping the initial states each one gives
fn run_init_job(w: Worker<'_, '_>, job: &InitJob, done: CompletedBatch) -> (bool, CompletedBatch) {
    let Worker { m, prog, atoms, .. } = w;
    // the walk holds the members it claims on its stack, so the whole job is one batch
    let (batch, collected) = w.open(done);
    let walk = RefCell::new(MemberWalk::default());
    let mut claims = Claims {
        m,
        prog,
        atoms,
        job,
        walk: &walk,
        took: false,
        at: None,
    };
    let init = prog.plan.init.as_ref().filter(|_| collected.is_ok());
    let walked = init.is_some_and(|init| {
        let mut next = vec![None; prog.hir.vars.len()];
        let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
            let mut walk = walk.borrow_mut();
            let left = keep_init_state(w, job, &mut walk, t);
            walk.left = left;
            Ok(left.is_none())
        };
        let mut sink = Sink::new(&mut emit);
        let fork = Some(crate::action::Fork::Take(&mut claims));
        crate::action::enumerate_init(m, init, &mut next, &mut sink, fork).is_ok()
    });
    // a walk that failed before the choice found none of the states of the member it would
    // have taken first
    if !walked && claims.at.is_none() {
        claims.claim();
    }
    claims.settle(walked);
    (claims.took, batch.complete())
}

/// Keeps `t`, an initial state of the member `walk` is at, or says why the walk leaves the
/// member there
fn keep_init_state(
    w: Worker<'_, '_>,
    job: &InitJob,
    walk: &mut MemberWalk,
    t: Succ<'_>,
) -> Option<Left> {
    let Worker {
        m,
        prog,
        props,
        base_ranked,
        carried,
        ..
    } = w;
    // an earlier member's failure or deferral leaves this one to a later window, if any
    if walk.at > job.last.load(Ordering::Relaxed) {
        return Some(Left::Deferred);
    }
    let vals: Vec<Value> = t.iter().cloned().collect();
    // fingerprinting a state marks the filters it lists, and lazy/opaque state values
    // are normalized at fingerprint time on the coordinator
    if !vals.iter().all(encodable) || !carried.takes(&vals) {
        return Some(Left::GiveUp);
    }
    let mut fresh = false;
    let range = encode_state(&mut walk.buf, &vals, base_ranked, &mut fresh);
    let invariants_hold =
        job.check_invs && matches!(eval_invariants(m, props, St::Full(&vals), 1), Ok(None));
    // a value the coordinator has not interned has no rank it shares with this worker;
    // a state an invariant may fail on ends the walk here, and the coordinator walks
    // the member again itself, meeting the failure in the one-worker walk's order with
    // whatever the check then does, while the members after it stop at once
    if fresh
        || prog.interner.ranked() > base_ranked
        || walk.buf.len() > INIT_MEMBER_BYTES
        || (job.check_invs && !invariants_hold)
    {
        return Some(Left::GiveUp);
    }
    let len = range.len();
    walk.charged += len;
    let held = job.bytes.fetch_add(len, Ordering::Relaxed) + len;
    if walk.at > 0 && held > INIT_WINDOW_BYTES {
        return Some(Left::Deferred);
    }
    walk.states.push((range, invariants_hold));
    None
}

/// Checks the invariants on the states of `job` this worker claims, a batch at a time
fn run_inv_job(
    w: Worker<'_, '_>,
    job: &InvJob,
    mut done: CompletedBatch,
) -> (bool, CompletedBatch) {
    let mut took = false;
    let n = job.states.ranges.len();
    let chunk = if n < 64 { 8 } else { 16 };
    loop {
        let start = job.cursor.fetch_add(chunk, Ordering::Relaxed);
        if start >= n {
            return (took, done);
        }
        let (batch, collected) = w.open(done);
        let ended = match collected {
            Ok(()) => judge_batch(w, job, start..(start + chunk).min(n), &mut took),
            Err(f) => {
                took = true;
                job.fail_at(start, InvResult::Fault(fault_to_send(w.m, f)));
                true
            }
        };
        done = batch.complete();
        if ended {
            return (took, done);
        }
    }
}

/// Checks the invariants on the states `claimed`, and says whether the job ends there for this
/// worker
fn judge_batch(w: Worker<'_, '_>, job: &InvJob, claimed: Range<usize>, took: &mut bool) -> bool {
    for idx in claimed {
        if idx > job.earliest_fail.load(Ordering::Relaxed) {
            return true;
        }
        *took = true;
        match judge_state(
            w,
            &job.states.buf[job.states.ranges[idx].clone()],
            job.depth,
        ) {
            passed @ InvResult::Ok(None) => job.finish(idx, passed),
            failed @ (InvResult::Ok(Some(_)) | InvResult::InternedFresh | InvResult::Fault(_)) => {
                job.fail_at(idx, failed);
            }
        }
    }
    false
}

/// The invariants on the state `wire` holds, at depth `depth`
fn judge_state(w: Worker<'_, '_>, wire: &[u8], depth: u64) -> InvResult {
    let Worker { m, prog, .. } = w;
    let vars = prog.hir.vars.len();
    let s = match decode_state(wire, None, vars, w.atoms, &prog.interner, m.budget()) {
        Ok(s) => s,
        Err(f) => return InvResult::Fault(fault_to_send(m, f)),
    };
    if prog.plan.view.is_none() {
        s.iter().for_each(value::fingerprinted);
    }
    let judged = eval_invariants(m, w.props, St::Full(&s), depth);
    if prog.interner.ranked() > w.base_ranked {
        return InvResult::InternedFresh;
    }
    match judged {
        Ok(breach) => InvResult::Ok(breach),
        Err(f) => InvResult::Fault(fault_to_send(m, f)),
    }
}
