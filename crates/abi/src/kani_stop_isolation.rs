//! Proofs that a stop carries no answer, that a run with a skipped effect is never reused, and
//! that a manifest admits only the files it was recorded from
//!
//! The reuse proofs run the effect gate itself. The report and manifest proofs run models of
//! `close_stop` (`src/report/draft.rs`) and `load_warm_startup` (`src/cache.rs`), whose JSON,
//! hashing and file reads are outside what Kani can check. The report model leaves out the state
//! layout a stop keeps in `compile.state`, which is no part of an answer

use crate::check_order::CheckMode;
use crate::effect::DeniedEffect;
use crate::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, EffectGateError, ExternalEffect, FirstOwner,
    LiveExecutionPhase, Observation, ReuseBlockedReason, SpeculativeEffect, SpeculativeRun,
    StartupOutcome, StartupPhase, WorldEffect, can_reuse_speculative,
};
use crate::finalization::{CheckEnd, finalizers_follow};
use crate::stop::StopKind;

fn new_gate() -> EffectGate {
    EffectGate::new(AfterSearch::Nothing).unwrap()
}

fn run() -> SpeculativeRun {
    if kani::any() {
        SpeculativeRun::Tier0
    } else {
        SpeculativeRun::Generation
    }
}

fn outcome() -> StartupOutcome {
    if kani::any() {
        StartupOutcome::Evaluated
    } else {
        StartupOutcome::Failed
    }
}

fn world() -> WorldEffect {
    if kani::any() {
        WorldEffect::FileWrite
    } else {
        WorldEffect::ProcessRun
    }
}

fn external() -> ExternalEffect {
    if kani::any() {
        ExternalEffect::Print
    } else {
        ExternalEffect::World(world())
    }
}

fn observation() -> Observation {
    match kani::any::<u8>() % 4 {
        0 => Observation::RecordedDraw,
        1 => Observation::Recorded,
        2 => Observation::World,
        _ => Observation::Nondeterministic,
    }
}

fn denied() -> DeniedEffect {
    match kani::any::<u8>() % 4 {
        0 => DeniedEffect::Print,
        1 => DeniedEffect::HostChange,
        2 => DeniedEffect::RegisterWrite,
        _ => DeniedEffect::Observation(observation()),
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn a_denied_probe_is_never_reused() {
    let mut gate = new_gate();
    let kind = run();
    let mut probe = gate.probe_ledger(kind);
    let mut first = None;
    for _ in 0..3 {
        if kani::any() {
            let effect = denied();
            probe.deny(effect);
            first = first.or(Some(effect));
        }
    }
    assert!(probe.refusal() == first.map(ReuseBlockedReason::Denied));
    match (can_reuse_speculative(probe.complete(outcome())), first) {
        (Ok(proof), None) => {
            assert!(gate.adopt_speculative(proof).is_ok());
        }
        (Err(why), Some(effect)) => assert!(why == ReuseBlockedReason::Denied(effect)),
        _ => unreachable!(),
    }
    kani::cover!(first.is_none());
    kani::cover!(first.is_some());
}

/// Counts the lines a run kept without storing them
struct Lines(u32);

impl Extend<()> for Lines {
    fn extend<T: IntoIterator<Item = ()>>(&mut self, lines: T) {
        for () in lines {
            self.0 += 1;
        }
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn reuse_needs_every_effect_kept() {
    let kind = run();
    let mut gate = new_gate();
    let mut ledger = gate.speculative_ledger(kind);
    let mut lines = Lines(0);
    let (mut searching, mut skipped, mut printed) = (false, 0, 0);
    for _ in 0..4 {
        match kani::any::<u8>() % 6 {
            0 => {
                ledger.begin_search();
                searching = true;
            }
            1 => {
                ledger.buffer_print(&mut lines, ());
                printed += 1;
            }
            2 => {
                let effect = external();
                let handled = ledger.record(EffectEvent::External(effect));
                assert!(handled == SpeculativeEffect::Skipped(effect));
                skipped += 1;
            }
            3 => {
                let handled = ledger.record(EffectEvent::RegisterWrite);
                assert!(handled == SpeculativeEffect::PrivateRegisterWrite);
            }
            4 => {
                let read = observation();
                let handled = ledger.record(EffectEvent::Observe(read));
                assert!(handled == SpeculativeEffect::Observed(read));
            }
            _ => {}
        }
    }
    assert!(lines.0 == printed);
    let ended = outcome();
    let failed_late = searching && ended == StartupOutcome::Failed;
    match can_reuse_speculative(ledger.complete(ended)) {
        Err(ReuseBlockedReason::FailedAfterSearch) => assert!(failed_late),
        Err(ReuseBlockedReason::SkippedExternalEffect { skipped: counted }) => {
            assert!(!failed_late && skipped > 0 && counted.get() == skipped);
        }
        Err(ReuseBlockedReason::Denied(_)) => unreachable!(),
        Ok(proof) => {
            assert!(!failed_late && skipped == 0);
            assert!(gate.adopt_speculative(proof).is_ok());
            assert!(gate.startup() == StartupPhase::Adopted(ended));
            assert!(gate.live() == LiveExecutionPhase::Running { owner: kind.into() });
            kani::cover!(printed > 0 && searching);
            kani::cover!(ended == StartupOutcome::Failed);
        }
    }
    kani::cover!(failed_late);
    kani::cover!(!failed_late && skipped > 0);
}

#[kani::proof]
#[kani::unwind(3)]
fn only_an_unclaimed_check_adopts() {
    let mut gate = new_gate();
    let other = new_gate();
    let foreign = can_reuse_speculative(
        other
            .probe_ledger(SpeculativeRun::Tier0)
            .complete(outcome()),
    );
    let refused = gate.adopt_speculative(foreign.unwrap()).unwrap_err();
    assert!(refused.error == EffectGateError::ForeignGate);
    assert!(gate.live() == LiveExecutionPhase::Unowned);

    let proof = |gate: &EffectGate| {
        can_reuse_speculative(gate.probe_ledger(SpeculativeRun::Tier0).complete(outcome())).unwrap()
    };
    let (first, second) = (proof(&gate), proof(&gate));
    let claimed: bool = kani::any();
    if claimed {
        let owner = if kani::any() {
            FirstOwner::Tier0
        } else {
            FirstOwner::Compiled
        };
        assert!(gate.grant_live(owner).is_ok());
    } else {
        assert!(gate.adopt_speculative(first).is_ok());
    }
    let owner = gate.live();
    let refused = gate.adopt_speculative(second).unwrap_err();
    assert!(refused.error == EffectGateError::LiveAlreadyOwned);
    assert!(gate.live() == owner);
    kani::cover!(claimed);
    kani::cover!(!claimed);
}

const STOPS: [StopKind; 12] = [
    StopKind::Usage,
    StopKind::Spec,
    StopKind::Config,
    StopKind::InvariantLevel,
    StopKind::Tautology,
    StopKind::Generation,
    StopKind::Build,
    StopKind::GpuUnavailable,
    StopKind::Capacity,
    StopKind::RecountLimit,
    StopKind::EncodingOverflow,
    StopKind::Runner,
];

/// A place in [`STOPS`], with no wildcard so a new kind must take one
fn place(kind: StopKind) -> usize {
    match kind {
        StopKind::Usage => 0,
        StopKind::Spec => 1,
        StopKind::Config => 2,
        StopKind::InvariantLevel => 3,
        StopKind::Tautology => 4,
        StopKind::Generation => 5,
        StopKind::Build => 6,
        StopKind::GpuUnavailable => 7,
        StopKind::Capacity => 8,
        StopKind::RecountLimit => 9,
        StopKind::EncodingOverflow => 10,
        StopKind::Runner => 11,
    }
}

fn stop_kind() -> StopKind {
    let at = kani::any::<usize>() % STOPS.len();
    assert!(place(STOPS[at]) == at);
    STOPS[at]
}

/// The parts of a report that only an answer may fill
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct AnswerFields {
    totals: bool,
    violation: bool,
    trace: bool,
    simulation: bool,
    search_prints: bool,
}

/// What `Output` holds as a report is built. Each engine that ran leaves some of it behind
#[derive(Clone, Copy)]
struct Held {
    answer: AnswerFields,
    startup_prints: bool,
    checkpoint: bool,
    runner: bool,
    adopted_probe: bool,
}

/// The evidence a stop may show, as `StopExtras` lists it
#[derive(Clone, Copy, PartialEq, Eq)]
enum Evidence {
    None,
    Checks,
    ForkOverflow,
    InvariantOverflow,
    FullTable,
}

impl Evidence {
    /// The evidence that comes with a stop of `kind`, where `checked` says finalizers ran
    fn valid(self, kind: StopKind, checked: bool) -> bool {
        match self {
            Self::None => true,
            Self::Checks => checked && matches!(kind, StopKind::Runner | StopKind::Generation),
            Self::ForkOverflow | Self::InvariantOverflow => kind == StopKind::EncodingOverflow,
            Self::FullTable => kind == StopKind::Capacity,
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Report {
    answer: AnswerFields,
    error: Option<StopKind>,
    startup_prints: bool,
    table_prints: bool,
    postcondition: bool,
    overflow_path: bool,
    progress: bool,
    checkpoint: bool,
    runner: bool,
    speculative: bool,
}

/// Models `close_stop` over a fresh envelope, which names what ran only where the check gave
/// an error rather than stopped
fn close_stop(held: &Held, kind: StopKind, evidence: Evidence) -> Report {
    let stopped = !matches!(kind, StopKind::InvariantLevel | StopKind::Tautology);
    let mut out = Report {
        error: Some(kind),
        startup_prints: held.startup_prints,
        checkpoint: !stopped && held.checkpoint,
        runner: !stopped && held.runner,
        speculative: !stopped && held.adopted_probe,
        ..Report::default()
    };
    match evidence {
        Evidence::None => {}
        Evidence::Checks => out.postcondition = true,
        Evidence::ForkOverflow => out.overflow_path = true,
        Evidence::InvariantOverflow => {
            out.overflow_path = true;
            out.progress = true;
        }
        Evidence::FullTable => out.table_prints = held.answer.search_prints,
    }
    out
}

fn check_end() -> CheckEnd {
    match kani::any::<u8>() % 5 {
        0 => CheckEnd::Answered,
        1 => CheckEnd::InitIncomplete,
        2 => CheckEnd::Raised {
            before_deadlock: kani::any(),
            then_deadlocked: kani::any(),
        },
        3 => CheckEnd::LivenessViolated,
        _ => CheckEnd::Unanswered,
    }
}

/// The draft a search that ended with `end` leaves for the finalizers
fn drafted(end: CheckEnd) -> AnswerFields {
    let failed = match end {
        CheckEnd::Answered => kani::any(),
        CheckEnd::InitIncomplete | CheckEnd::Raised { .. } | CheckEnd::LivenessViolated => true,
        CheckEnd::Unanswered => return AnswerFields::default(),
    };
    AnswerFields {
        totals: true,
        violation: failed,
        trace: failed,
        simulation: kani::any(),
        search_prints: kani::any(),
    }
}

fn held(answer: AnswerFields) -> Held {
    Held {
        answer,
        startup_prints: kani::any(),
        checkpoint: kani::any(),
        runner: kani::any(),
        adopted_probe: kani::any(),
    }
}

#[kani::proof]
fn a_stop_carries_no_answer() {
    let kind = stop_kind();
    let end = check_end();
    let checked = finalizers_follow(CheckMode::Bfs, end);
    let evidence = match kani::any::<u8>() % 5 {
        0 => Evidence::None,
        1 => Evidence::Checks,
        2 => Evidence::ForkOverflow,
        3 => Evidence::InvariantOverflow,
        _ => Evidence::FullTable,
    };
    kani::assume(evidence.valid(kind, checked));
    let found = held(drafted(end));
    // these two end startup, before any engine leaves something behind
    if matches!(kind, StopKind::InvariantLevel | StopKind::Tautology) {
        kani::assume(!found.checkpoint && !found.runner && !found.adopted_probe);
    }
    let report = close_stop(&found, kind, evidence);
    let overflow = matches!(
        evidence,
        Evidence::ForkOverflow | Evidence::InvariantOverflow
    );
    assert!(
        report
            == Report {
                answer: AnswerFields::default(),
                error: Some(kind),
                startup_prints: found.startup_prints,
                table_prints: evidence == Evidence::FullTable && found.answer.search_prints,
                postcondition: evidence == Evidence::Checks,
                overflow_path: overflow,
                progress: evidence == Evidence::InvariantOverflow,
                checkpoint: false,
                runner: false,
                speculative: false,
            }
    );
    // nothing but startup's prints and a full table's own can tell two drafts apart
    let other = held(drafted(check_end()));
    if other.startup_prints == found.startup_prints
        && evidence != Evidence::FullTable
        && !matches!(kind, StopKind::InvariantLevel | StopKind::Tautology)
    {
        assert!(close_stop(&other, kind, evidence) == report);
    }
    kani::cover!(found.answer.violation && report.postcondition);
    kani::cover!(found.adopted_probe && found.answer.totals && kind == StopKind::Runner);
    kani::cover!(report.table_prints);
    kani::cover!(report.progress);
    kani::cover!(kind == StopKind::Tautology);
}

/// The files whose text or absence decides what startup loads, beside the spec and cfg
#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Module,
    EarlierModule,
    Possible,
    TlcTrace,
    TraceExtension,
    Override,
}

const SLOTS: [Slot; 6] = [
    Slot::Module,
    Slot::EarlierModule,
    Slot::Possible,
    Slot::TlcTrace,
    Slot::TraceExtension,
    Slot::Override,
];

/// What the disk holds: digests of the spec and cfg, and of each slot's file where it exists.
/// Digests stand for texts, so the proofs assume no collision
#[derive(Clone, Copy, PartialEq, Eq)]
struct Disk {
    root: [u8; 2],
    slots: [Option<u8>; SLOTS.len()],
}

impl Disk {
    fn any() -> Self {
        Self {
            root: kani::any(),
            slots: kani::any(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Entry {
    File(u8),
    Absent,
    Unprobed,
}

struct Manifest {
    root: [u8; 2],
    entries: [Entry; SLOTS.len()],
}

impl Manifest {
    /// Records the slots `probes` covers, none where startup refuses a Java override
    fn record(disk: &Disk, probes: [bool; SLOTS.len()]) -> Option<Self> {
        let mut entries = [Entry::Unprobed; SLOTS.len()];
        for (i, slot) in SLOTS.into_iter().enumerate() {
            if probes[i] {
                entries[i] = match disk.slots[i] {
                    Some(_) if slot == Slot::Override => return None,
                    Some(text) => Entry::File(text),
                    None => Entry::Absent,
                };
            }
        }
        Some(Self {
            root: disk.root,
            entries,
        })
    }

    fn admits(&self, now: &Disk) -> bool {
        if self.root != now.root {
            return false;
        }
        for (entry, found) in self.entries.iter().zip(now.slots) {
            match entry {
                Entry::File(text) if found != Some(*text) => return false,
                Entry::Absent if found.is_some() => return false,
                Entry::File(_) | Entry::Absent | Entry::Unprobed => {}
            }
        }
        true
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn a_full_manifest_admits_only_its_disk() {
    let (then, now) = (Disk::any(), Disk::any());
    let recorded = Manifest::record(&then, [true; SLOTS.len()]);
    assert!(recorded.is_none() == then.slots[Slot::Override as usize].is_some());
    if let Some(manifest) = recorded {
        assert!(manifest.admits(&now) == (then == now));
        kani::cover!(manifest.admits(&now));
        kani::cover!(!manifest.admits(&now) && then.root == now.root);
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn an_unprobed_slot_admits_a_changed_disk() {
    let missing = kani::any::<usize>() % SLOTS.len();
    let mut probes = [true; SLOTS.len()];
    probes[missing] = false;
    let then = Disk::any();
    kani::assume(then.slots[Slot::Override as usize].is_none());
    let manifest = Manifest::record(&then, probes).unwrap();
    let mut now = then;
    now.slots[missing] = kani::any();
    assert!(manifest.admits(&now));
    kani::cover!(now != then && SLOTS[missing] == Slot::Module);
    kani::cover!(now != then && SLOTS[missing] == Slot::Possible);
    kani::cover!(now != then && SLOTS[missing] == Slot::TlcTrace);
    kani::cover!(now != then && SLOTS[missing] == Slot::Override);
}
