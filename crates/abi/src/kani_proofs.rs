use core::num::NonZeroU64;

use crate::packed::{self, BuildOutcome, FORK_SITE, MULT_MAX, NO_SITE, StepEvent};
use crate::search_counts::{BfsFrontier, DfidCounts, ExpansionDelta, InitBatch, WorkerStop};
use crate::trace_recovery::{BuildOutcome as Event, TraceSlots};

fn outcome(tag: u32) -> BuildOutcome {
    match tag {
        0 => BuildOutcome::Built,
        1 => BuildOutcome::Constrained,
        2 => BuildOutcome::Disabled,
        3 => BuildOutcome::Overflow,
        _ => unreachable!(),
    }
}

#[kani::proof]
fn packed_build() {
    let tag = kani::any::<u32>() % 4;
    let count: u32 = kani::any();
    let first_word: u64 = kani::any();
    let kind = outcome(tag);
    let raw = packed::pack_build(kind, count);
    let decoded = packed::decode_build(raw);
    assert!(decoded.outcome == kind);
    assert!(u64::from(MULT_MAX) == u64::from(u32::MAX) / 4);
    let disabled = kind == BuildOutcome::Disabled;
    let overflow = kind == BuildOutcome::Overflow;
    let fork = !disabled && !(1..=MULT_MAX).contains(&count);
    if disabled {
        assert!(raw == packed::DISABLED && decoded.copies == 0);
    } else if fork {
        assert!(raw == tag && decoded.copies == 1);
    } else {
        assert!(u64::from(raw) == (u64::from(count) * 4 | u64::from(tag)));
        assert!(decoded.copies == count);
    }
    assert!(decoded.fork_overflow == fork);
    assert!(decoded.stops_search() == (overflow || fork));
    assert!(decoded.overflow_site(first_word) == if overflow { first_word } else { FORK_SITE });
    kani::cover!(disabled);
    kani::cover!(!disabled && count == MULT_MAX);
    kani::cover!(fork && count == 0);
    kani::cover!(fork && overflow && count > MULT_MAX);
}

#[kani::proof]
fn raw_build() {
    let raw: u32 = kani::any();
    let first_word: u64 = kani::any();
    let decoded = packed::decode_build(raw);
    let count = raw / 4;
    let disabled = raw % 4 == 2;
    let overflow = raw % 4 == 3;
    let fork = !disabled && count == 0;
    assert!(decoded.outcome == outcome(raw % 4));
    assert!(decoded.outcome == packed::build_outcome(raw));
    assert!(packed::build_raw_count(raw) == count);
    assert!(decoded.copies == if disabled { 0 } else { count.max(1) });
    assert!(decoded.fork_overflow == fork);
    assert!(packed::build_is_fork_overflow(raw) == fork);
    assert!(decoded.stops_search() == (overflow || fork));
    assert!(packed::build_stops_search(raw) == decoded.stops_search());
    let site = if overflow { first_word } else { FORK_SITE };
    assert!(decoded.overflow_site(first_word) == site);
    assert!(packed::build_overflow_site(raw, first_word) == site);
    kani::cover!(disabled && count > 0);
    kani::cover!(fork && !overflow);
}

#[kani::proof]
fn copies_add() {
    let a: u32 = kani::any();
    let b: u32 = kani::any();
    let sum = u64::from(a) + u64::from(b);
    let copies = packed::saturating_copies_add(a, b);
    assert!(u64::from(copies) == sum.min(u64::from(u32::MAX)));
    assert!((copies == 0) == (a == 0 && b == 0));
    kani::cover!(sum > u64::from(u32::MAX));
}

#[kani::proof]
fn step_event() {
    let tag: u32 = kani::any();
    let expected = match tag {
        0 => Some(StepEvent::Kept),
        1 => Some(StepEvent::Constrained),
        2 => Some(StepEvent::Overflow),
        3 => Some(StepEvent::Pruned),
        _ => None,
    };
    let event = StepEvent::from_u32(tag);
    assert!(event == expected);
    if let Some(step) = event {
        assert!(step.to_u32() == tag);
    }
    kani::cover!(event.is_some());
    kani::cover!(event.is_none());
}

#[kani::proof]
fn event_round_trip() {
    let event = match kani::any::<u32>() % 4 {
        0 => Event::Kept,
        1 => Event::Pruned { code: kani::any() },
        2 => Event::Failed {
            fault: kani::any(),
            site: kani::any(),
        },
        _ => Event::Fork,
    };
    let (tag, code, site) = event.operands();
    assert!(Event::of_event(tag, code, site) == Some(event));
}

#[kani::proof]
fn raw_event() {
    let tag: u32 = kani::any();
    let code: u32 = kani::any();
    let site: u64 = kani::any();
    let expected = match (tag, code, site) {
        (0, 0, NO_SITE) => Some(Event::Kept),
        (1, _, NO_SITE) => Some(Event::Pruned { code }),
        (2, _, _) => Some(Event::Failed { fault: code, site }),
        (3, 0, FORK_SITE) => Some(Event::Fork),
        _ => None,
    };
    let event = Event::of_event(tag, code, site);
    assert!(event == expected);
    if let Some(value) = event {
        assert!(value.operands() == (tag, code, site));
    }
    kani::cover!(event.is_some());
    kani::cover!(event.is_none() && tag <= 3);
    kani::cover!(event.is_none() && tag > 3);
}

#[kani::proof]
fn separate_tag_spaces() {
    assert!(packed::build_outcome(2) == BuildOutcome::Disabled);
    assert!(
        Event::of_event(2, 0, NO_SITE)
            == Some(Event::Failed {
                fault: 0,
                site: NO_SITE
            })
    );
    assert!(TraceSlots::from_model(true, true, false).is_err());
    assert!(matches!(
        TraceSlots::from_model(true, true, true),
        Ok(TraceSlots::WithPruned)
    ));
}

const LIMIT: u128 = u64::MAX as u128;

fn nonzero() -> NonZeroU64 {
    NonZeroU64::new(kani::any()).unwrap_or(NonZeroU64::MIN)
}

#[kani::proof]
fn bfs_stop() {
    let frontier = BfsFrontier {
        initial: kani::any(),
        generated: kani::any(),
        distinct: kani::any(),
        width: nonzero(),
        level: nonzero(),
    };
    let dequeued: u64 = kani::any();
    let delta = ExpansionDelta {
        generated: kani::any(),
        inserted: kani::any(),
        enqueued: kani::any(),
    };
    let width = frontier.width.get();
    let generated = u128::from(frontier.generated) + u128::from(delta.generated);
    let distinct = u128::from(frontier.distinct) + u128::from(delta.inserted);
    let diameter = u128::from(frontier.level.get()) + u128::from(delta.inserted > 0);
    let queued = u128::from(width) + u128::from(delta.enqueued);
    let valid = frontier.reachable()
        && (1..=width).contains(&dequeued)
        && delta.enqueued <= delta.inserted
        && delta.inserted <= delta.generated
        && u128::from(delta.inserted) <= u128::from(delta.enqueued) + 1;
    let fits = generated <= LIMIT
        && distinct <= LIMIT
        && diameter <= LIMIT
        && queued <= LIMIT + u128::from(dequeued);
    let result = frontier.at_stop(dequeued, delta);
    assert!(result.is_some() == (valid && fits));
    if let Some(stop) = result {
        assert!(stop.initial == frontier.initial);
        assert!(u128::from(stop.generated) == generated);
        assert!(u128::from(stop.distinct) == distinct);
        assert!(u128::from(stop.diameter) == diameter);
        assert!(u128::from(stop.queue) + u128::from(dequeued) == queued);
    }
    kani::cover!(result.is_some() && delta.inserted > delta.enqueued);
    kani::cover!(result.is_some() && delta.inserted == 0);
    kani::cover!(result.is_none() && valid && !fits);
    kani::cover!(result.is_none() && !valid && fits);
}

#[kani::proof]
fn finished_search() {
    let stop = WorkerStop {
        initial: kani::any(),
        generated: kani::any(),
        distinct: kani::any(),
        queue: kani::any(),
        diameter: kani::any(),
    };
    let roots: u64 = kani::any();
    let deadlock: bool = kani::any();
    let finished = stop.finished_with_roots(roots, deadlock);
    if finished {
        assert!(stop.queue == 0);
        assert!(roots <= stop.initial && stop.initial <= stop.generated);
        assert!(roots <= stop.distinct && stop.distinct <= stop.generated);
        assert!((stop.diameter == 0) == (stop.generated == 0));
        assert!(stop.diameter != 1 || stop.distinct == roots);
        assert!(
            !deadlock
                || u128::from(stop.initial) + u128::from(stop.distinct)
                    <= u128::from(stop.generated)
        );
    }
    kani::cover!(finished && deadlock && stop.diameter > 1);
    kani::cover!(finished && !deadlock && stop.diameter == 1);
    kani::cover!(finished && stop.generated == 0);
    kani::cover!(!finished);
}

#[kani::proof]
fn dfid_batch() {
    let batch = InitBatch {
        size: kani::any(),
        inserted: kani::any(),
    };
    let result = batch.close();
    assert!(result.is_some() == (batch.inserted <= batch.size));
    if let Some(counts) = result {
        assert!(counts.generated == batch.size && counts.distinct == batch.inserted);
    }
    kani::cover!(result.is_some());
    kani::cover!(result.is_none());
}

#[kani::proof]
fn dfid_credit() {
    let counts = DfidCounts {
        generated: kani::any(),
        distinct: kani::any(),
    };
    let vector: u64 = kani::any();
    let inserted: u64 = kani::any();
    let generated = u128::from(counts.generated) + u128::from(vector);
    let distinct = u128::from(counts.distinct) + u128::from(inserted);
    let result = counts.credit(vector, inserted);
    assert!(result.is_some() == (inserted <= vector && generated <= LIMIT && distinct <= LIMIT));
    if let Some(total) = result {
        assert!(u128::from(total.generated) == generated);
        assert!(u128::from(total.distinct) == distinct);
    }
    kani::cover!(result.is_some());
    kani::cover!(result.is_none() && inserted > vector);
    kani::cover!(inserted <= vector && generated > LIMIT && distinct <= LIMIT);
    kani::cover!(inserted <= vector && generated <= LIMIT && distinct > LIMIT);
}

#[kani::proof]
fn init_tail_counts() {
    use crate::check_order::CheckMode;
    use crate::search_counts::{ClosingTotals, InitEnd, InitTail};

    let modes = [
        CheckMode::Bfs,
        CheckMode::Continue,
        CheckMode::Dfid,
        CheckMode::Simulate,
        CheckMode::Generate,
        CheckMode::Conform,
    ];
    let ends = [InitEnd::Generation, InitEnd::Incomplete, InitEnd::Check];
    let mode = modes[kani::any::<usize>() % modes.len()];
    let end = ends[kani::any::<usize>() % ends.len()];
    let checked: u64 = kani::any();
    let inserted: u64 = kani::any();
    let remaining: u64 = kani::any();
    let batch: bool = kani::any();
    let tail = if batch {
        InitTail::Batch { remaining }
    } else {
        InitTail::Immediate
    };
    let result = tail.close(mode, checked, inserted, end);

    let emitted = u128::from(checked) + u128::from(end == InitEnd::Incomplete);
    let total = emitted + if batch { u128::from(remaining) } else { 0 };
    let stream = !batch && matches!(mode, CheckMode::Bfs | CheckMode::Continue);
    let vector = batch && mode == CheckMode::Dfid;
    let partial = vector && end == InitEnd::Generation && total != 0;
    let valid = (stream || vector) && !partial && inserted <= checked;
    assert!(result.is_some() == (valid && total <= LIMIT));
    match result {
        Some(ClosingTotals::Bfs(stop)) => {
            assert!(stream && u128::from(stop.initial) == total && stop.generated == stop.initial);
            assert!(stop.distinct == inserted && stop.queue == inserted);
            assert!(stop.diameter == u64::from(total != 0));
        }
        Some(ClosingTotals::Dfid(counts)) => {
            assert!(vector && u128::from(counts.generated) == total && counts.distinct == inserted);
        }
        Some(ClosingTotals::Unavailable) => unreachable!(),
        None => {}
    }
    kani::cover!(result.is_some() && stream && end == InitEnd::Incomplete && checked == 0);
    kani::cover!(result.is_some() && vector && end == InitEnd::Check && remaining > 0);
    kani::cover!(result.is_some() && vector && end == InitEnd::Generation);
    kani::cover!(partial && remaining > 0 && checked == 0);
    kani::cover!(valid && emitted > LIMIT);
    kani::cover!(valid && emitted <= LIMIT && total > LIMIT);
    kani::cover!(!stream && !vector && total == 0 && inserted == 0);
    kani::cover!(stream && inserted > checked && total <= LIMIT);
}

#[kani::proof]
fn visit_counts() {
    use crate::search_counts::VisitEnd;

    let ends = [VisitEnd::Settled, VisitEnd::Inserted, VisitEnd::Incomplete];
    let end = ends[kani::any::<usize>() % ends.len()];
    let complete: u64 = kani::any();
    let unchecked: u64 = kani::any();
    let inserted: u64 = kani::any();
    let result = ExpansionDelta::from_visit(complete, unchecked, inserted, end);
    let prefix = u128::from(complete) + u128::from(end == VisitEnd::Incomplete);
    let total = prefix + u128::from(unchecked);
    let unqueued = u128::from(end == VisitEnd::Inserted);
    let valid = inserted <= complete && u128::from(inserted) >= unqueued;
    assert!(result.is_some() == (valid && total <= LIMIT));
    if let Some(delta) = result {
        assert!(u128::from(delta.generated) == total && delta.inserted == inserted);
        assert!(u128::from(delta.enqueued) + unqueued == u128::from(inserted));
    }
    kani::cover!(result.is_some() && end == VisitEnd::Settled && unchecked != 0);
    kani::cover!(result.is_some() && end == VisitEnd::Incomplete && unchecked != 0);
    kani::cover!(result.is_some() && end == VisitEnd::Inserted && inserted == 1);
    kani::cover!(end == VisitEnd::Inserted && inserted == 0 && total <= LIMIT);
    kani::cover!(inserted > complete && total <= LIMIT);
    kani::cover!(valid && prefix > LIMIT);
    kani::cover!(valid && prefix <= LIMIT && total > LIMIT);
}

// decode the four wire flag positions and 4-bit trap field independently of the implementation masks
fn check_pruned_code(code: u32) {
    use crate::check_order::{PrunedCheck, is_fatal_invariant, is_violation};
    use crate::fault::{FaultCause, TrapReason};
    use crate::packed::{DecodedInvCode, DecodedPrunedCode, InvFailureKind, PrunedCodes};

    let number = code & 0x807f_ffff;
    let trap_id = (code >> 23) & 0xf;
    let truncated = code & (1 << 27) != 0;
    let property = code & (1 << 28) != 0;
    let flags = (code >> 29) & 3;
    let codes = PrunedCodes::CANONICAL;
    let inv = codes.decode_inv(code);
    let decoded = codes.decode_pruned(code);
    let check = PrunedCheck::from_code(code);
    assert!(is_fatal_invariant(code) == (flags != 0));
    assert!(
        is_violation(code)
            == (!truncated && !property && trap_id == 0 && number != 0 && flags == 0)
    );
    let detail = if trap_id == 0 || (property && flags == 2 && (9..=11).contains(&trap_id)) {
        Some(None)
    } else if flags == 1 {
        TrapReason::from_code(trap_id).map(Some)
    } else {
        None
    };
    if code == 1 << 27 {
        assert!(inv.is_none());
        assert!(decoded == Some(DecodedPrunedCode::Truncated));
        assert!(check == Some(PrunedCheck::Truncated));
    } else if truncated || number == 0 || (property && code >> 31 != 0) || detail.is_none() {
        assert!(inv.is_none() && decoded.is_none() && check.is_none());
    } else {
        let trap = detail.unwrap();
        let index = (number - 1) as usize;
        if property {
            let error = match (flags, trap_id) {
                (0, 0) => None,
                (1, 0) => Some(FaultCause::EncodingLimit),
                (1, _) => Some(FaultCause::Trap(trap.unwrap())),
                (2, 0) => Some(FaultCause::EvalError),
                (2, 9) => Some(FaultCause::ModuleError),
                (2, 10) => Some(FaultCause::UndefinedIdent),
                (2, 11) => Some(FaultCause::UnknownError),
                (3, 0) => Some(FaultCause::AssertFalse),
                _ => unreachable!(),
            };
            assert!(inv.is_none());
            assert!(decoded == Some(DecodedPrunedCode::Property { index, error }));
            if let Some(cause) = error {
                assert!(cause.check_code((1 << 28) | number) == code);
            }
            assert!(check == Some(PrunedCheck::Property { index, error }));
        } else {
            let kind = match flags {
                0 => InvFailureKind::Violated,
                2 => InvFailureKind::EvalError,
                1 | 3 => InvFailureKind::Overflow,
                _ => unreachable!(),
            };
            let expected = DecodedInvCode { index, kind, trap };
            assert!(inv == Some(expected));
            assert!(decoded == Some(DecodedPrunedCode::Invariant(expected)));
            assert!(
                check
                    == Some(PrunedCheck::Invariant {
                        code,
                        fatal: flags != 0
                    })
            );
        }
    }
    if let Some(failure) = check {
        assert!(failure.stops_simulation(true));
        assert!(failure.stops_simulation(false) == !property);
    }
}

#[kani::proof]
fn pruned_payload() {
    use crate::{
        INV_EVAL_ERROR as EVAL, INV_OVERFLOW as OVER, INV_TRAP_SHIFT, PRUNED_PROPERTY as PROP,
        PRUNED_TRUNCATED as CUT,
    };

    let code = kani::any::<u32>() >> 1;
    check_pruned_code(code);
    kani::cover!(code == 0);
    kani::cover!(code == CUT);
    kani::cover!(code == CUT | 1);
    kani::cover!(code == CUT | PROP);
    kani::cover!(code == CUT | EVAL);
    kani::cover!(code == PROP);
    kani::cover!(code == OVER);
    kani::cover!(code == 1);
    kani::cover!(code == OVER | 1);
    kani::cover!(code == OVER | (3 << INV_TRAP_SHIFT) | 1);
    kani::cover!(code == OVER | (9 << INV_TRAP_SHIFT) | 1);
    kani::cover!(code == EVAL | 1);
    kani::cover!(code == EVAL | (1 << INV_TRAP_SHIFT) | 1);
    kani::cover!(code == EVAL | OVER | 1);
    kani::cover!(code == PROP | 1);
    kani::cover!(code == PROP | OVER | 1);
    kani::cover!(code == PROP | OVER | (1 << INV_TRAP_SHIFT) | 1);
    kani::cover!(code == PROP | EVAL | 1);
    kani::cover!(code == PROP | EVAL | (9 << INV_TRAP_SHIFT) | 1);
    kani::cover!(code == PROP | EVAL | (10 << INV_TRAP_SHIFT) | 1);
    kani::cover!(code == PROP | EVAL | (11 << INV_TRAP_SHIFT) | 1);
    kani::cover!(code == PROP | EVAL | OVER | 1);
}

#[kani::proof]
fn pruned_host_bit() {
    let code = kani::any::<u32>() | (1 << 31);
    check_pruned_code(code);
    kani::cover!(code == 1 << 31);
    kani::cover!(code == (1 << 31) | (1 << 28));
    kani::cover!(code == (1 << 31) | (1 << 27));
}

#[kani::proof]
fn fault_kind_trap_round_trip() {
    use crate::fault::{
        FAULT_KIND_MASK, FAULT_OVERFLOW, FAULT_PRUNING, FAULT_TRAP_MASK, FAULT_TRAP_SHIFT,
        FAULT_VALID_MASK, FaultCause, FaultKind, NextFault, TrapReason,
    };

    let code: u32 = kani::any();
    if let Some(kind) = FaultKind::from_code(code) {
        assert!(code & !FAULT_VALID_MASK == 0);
        assert!(code & FAULT_PRUNING != FAULT_PRUNING);
        assert!(kind.to_code() == code);
        let trap_id = (code & FAULT_TRAP_MASK) >> FAULT_TRAP_SHIFT;
        if trap_id != 0 {
            assert!(code & FAULT_KIND_MASK == FAULT_OVERFLOW);
            let reason = TrapReason::from_code(trap_id).unwrap();
            assert!(kind.trap_reason() == Some(reason));
            assert!(kind.cause() == FaultCause::Trap(reason));
            assert!(kind.is_non_tlc_stop());
            assert!(kind.raised().is_none());
        } else {
            assert!(kind.trap_reason().is_none());
        }
        let next = NextFault::Check(kind.cause());
        assert!(NextFault::decode(next.code()) == Some(next));
    }
    assert!(NextFault::Fork.code() == 129);
    assert!(NextFault::decode(129) == Some(NextFault::Fork));
    assert!(FaultKind::from_code(129).is_none());
    kani::cover!(FaultKind::from_code(code).is_some_and(|k| k.is_trap()));
    kani::cover!(
        FaultKind::from_code(code).is_some_and(|k| k.cause() == FaultCause::EncodingLimit)
    );
    kani::cover!(FaultKind::from_code(code).is_none() && (code & FAULT_TRAP_MASK) != 0);
}

mod ordered {
    use super::*;
    use crate::check_order::OtherSuccessor;
    use crate::packed::{DecodedPrunedCode, PrunedCodes};
    use crate::search_counts::VisitEnd;
    use crate::{FaultKind, TRUNCATED_SITE};

    #[derive(Clone, Copy)]
    struct Slot {
        parent: u64,
        build: BuildOutcome,
        count: u32,
        tag: Option<u32>,
        code: u32,
    }

    fn slot() -> Slot {
        Slot {
            parent: kani::any::<u64>() % 2,
            build: outcome(kani::any::<u32>() % 4),
            count: kani::any(),
            tag: kani::any::<bool>().then_some(kani::any()),
            code: kani::any(),
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Stop {
        Fault(u32, u64),
        Pruned(u32),
    }

    #[derive(Default)]
    struct Batch {
        copies: [u64; 2],
        pruned: [u64; 2],
        inserted: u64,
        first: Option<(u64, Stop)>,
    }

    fn consume(slots: &[Slot], declared: usize) -> Option<Batch> {
        if slots.len() != declared {
            return None;
        }
        let mut batch = Batch::default();
        let mut prune = None;
        let mut fault = None;
        for (i, s) in slots.iter().enumerate() {
            let p = s.parent as usize;
            let rank = s.parent * 3 + i as u64;
            let b = packed::decode_build(packed::pack_build(s.build, s.count));
            batch.copies[p] += u64::from(b.copies);
            if b.outcome == BuildOutcome::Disabled {
                if s.tag.is_some() || s.code != 0 {
                    return None;
                }
                continue;
            }
            let step = StepEvent::from_u32(s.tag?)?;
            if b.stops_search() {
                if step != StepEvent::Overflow {
                    return None;
                }
                let code = if b.outcome == BuildOutcome::Overflow {
                    FaultKind::from_code(s.code)?.to_code()
                } else if s.code == 0 {
                    0
                } else {
                    return None;
                };
                if fault.is_none_or(|(at, _)| rank < at) {
                    fault = Some((rank, Stop::Fault(code, b.overflow_site(rank + 1))));
                }
            } else if b.outcome == BuildOutcome::Constrained {
                batch.pruned[p] += u64::from(b.copies);
                match step {
                    StepEvent::Constrained if s.code == 0 => {}
                    StepEvent::Pruned if s.code >> 31 == 0 => {
                        let failure = PrunedCodes::CANONICAL.decode_pruned(s.code)?;
                        if failure == DecodedPrunedCode::Truncated
                            && fault.is_none_or(|(at, _)| rank < at)
                        {
                            fault = Some((rank, Stop::Fault(0, TRUNCATED_SITE)));
                        }
                        if prune.is_none_or(|(at, _)| rank < at) {
                            prune = Some((rank, s.code));
                        }
                    }
                    _ => return None,
                }
            } else if step == StepEvent::Kept && s.code == 0 {
                batch.inserted += 1;
            } else {
                return None;
            }
        }
        batch.first = match OtherSuccessor::before(6, prune, fault.map(|f| f.0)) {
            Some(OtherSuccessor::Pruned(rank, code)) => Some((rank, Stop::Pruned(code))),
            Some(OtherSuccessor::Failed(rank)) => Some((rank, fault?.1)),
            None => None,
        };
        Some(batch)
    }

    fn valid_prune(code: u32) -> bool {
        let detail = (code >> 23) & 15;
        let flags = code >> 29;
        code == 1 << 27
            || (code & 0x8800_0000 == 0
                && code & 0x007f_ffff != 0
                && (detail == 0
                    || (flags == 1 && detail <= 8)
                    || (flags == 2 && code & (1 << 28) != 0 && (9..=11).contains(&detail))))
    }

    fn valid_fault(code: u32) -> bool {
        let cause = code & !12;
        code & 12 != 12
            && (matches!(cause, 1 | 2 | 3 | 18 | 34 | 66)
                || (cause & 255 == 1 && (1..=8).contains(&(cause >> 8))))
    }

    #[kani::proof]
    #[kani::unwind(4)]
    fn ordered_events() {
        let slots = [slot(), slot(), slot()];
        let n = kani::any::<usize>() % 4;
        let declared: usize = kani::any();
        let slots = &slots[..n];
        let actual = consume(slots, declared);
        let mut valid = n == declared;
        let mut copies = [0u128; 2];
        let mut pruned = [0u128; 2];
        let mut discoveries = 0u128;
        let mut first = None;
        for parent in 0..2 {
            for (i, s) in slots.iter().enumerate() {
                if s.parent != parent as u64 {
                    continue;
                }
                if s.build == BuildOutcome::Disabled {
                    valid &= s.tag.is_none() && s.code == 0;
                    continue;
                }
                let rank = (3 * parent + i) as u64;
                let sentinel = s.count == 0 || s.count >= 1 << 30;
                let count = if sentinel { 1 } else { u128::from(s.count) };
                copies[parent] += count;
                let stop = if s.build == BuildOutcome::Overflow {
                    valid &= s.tag == Some(2) && valid_fault(s.code);
                    Some(Stop::Fault(s.code, rank + 1))
                } else if sentinel {
                    valid &= s.tag == Some(2) && s.code == 0;
                    Some(Stop::Fault(0, u64::MAX - 2))
                } else if s.build == BuildOutcome::Built {
                    valid &= s.tag == Some(0) && s.code == 0;
                    discoveries += 1;
                    None
                } else {
                    pruned[parent] += count;
                    if s.code == 0 {
                        valid &= s.tag == Some(1);
                        None
                    } else {
                        valid &= s.tag == Some(3) && valid_prune(s.code);
                        Some(Stop::Pruned(s.code))
                    }
                };
                if first.is_none() {
                    first = stop.map(|reason| (rank, reason));
                }
            }
        }
        let pass = actual.as_ref().is_some_and(|b| b.first.is_none());
        assert!(pass == (valid && first.is_none()));
        assert!(actual.is_some() == valid);
        kani::cover!(!pass && n > declared);
        kani::cover!(!pass && n < declared);
        kani::cover!(!valid && n == declared && n == 3);
        kani::cover!(!pass && n == 1 && declared == 1 && slots[0].tag == Some(4));
        if let Some(b) = actual {
            assert!(b.first == first);
            for p in 0..2 {
                assert!(u128::from(b.copies[p]) == copies[p]);
                assert!(u128::from(b.pruned[p]) == pruned[p]);
            }
            let delta = ExpansionDelta::from_visit(
                b.copies[0] + b.copies[1],
                0,
                b.inserted,
                VisitEnd::Settled,
            )
            .unwrap();
            assert!(u128::from(delta.generated) == copies[0] + copies[1]);
            assert!(u128::from(delta.inserted) == discoveries && delta.enqueued == delta.inserted);
            kani::cover!(pass && n == 0);
            kani::cover!(pass && n == 3 && copies[0] == 1 && pruned[1] == (1 << 30) - 1);
            kani::cover!(first == Some((0, Stop::Pruned(1 << 27))));
            kani::cover!(
                first == Some((0, Stop::Fault(0, FORK_SITE))) && slots[0].count == 1 << 30
            );
            kani::cover!(first == Some((0, Stop::Fault(1, 1))) && slots[0].count == 0);
            kani::cover!(
                n == 3
                    && slots[0].parent == 1
                    && slots[0].build == BuildOutcome::Overflow
                    && first == Some((1, Stop::Pruned(1)))
            );
        }
    }
}
