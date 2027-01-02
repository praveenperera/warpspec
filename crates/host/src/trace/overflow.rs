//! The action that overflowed from a state, found by expanding the state again with its effects
//! off and its registers put back

use super::*;
use super::value::MissingValue;
use color_eyre::eyre::Result;
use warpspec_abi::wire::claim::ConstraintKind;
use crate::generated::{Failed, Fault, OverflowAction, Spec};

/// The action that overflows from `last`, the `n`th state of a behavior, expanded again at
/// its level as the search expanded it
pub(super) fn overflow_from<P: Spec>(last: &P::St, n: usize, checks: PrunedChecks) -> Option<OverflowAction> {
    overflow_and_successor::<P>(last, n, checks, false).0
}

/// The action that overflows from a state, and the variables of the successor TLC's trace
/// ends at when one was asked for and the action raised its error on it
type OverflowSuccessor = (Option<OverflowAction>, Option<Result<RenderOutcome<Vec<Val>>>>);

/// [`overflow_from`], and with `successor`, for an error TLC raised in a CONSTRAINT or
/// ACTION_CONSTRAINT check on a successor Next built, that successor's variables, decoded under
/// the same registers
pub(super) fn overflow_and_successor<P: Spec>(last: &P::St, n: usize, checks: PrunedChecks, successor: bool) -> OverflowSuccessor {
    // naming the action expands the last state again, which prints nothing a second time,
    // from the registers the search expanded it with; a slot reads what a sibling before it
    // wrote, as in the search, so its Assert fails as it did there, and the registers are
    // left as they were
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    crate::rt::set_level(n as u64);
    crate::rt::expand_begin();
    let action = P::overflow_action(last, checks);
    let raised_in_pruning = matches!(action, Some(OverflowAction::Slot { fault: Fault::Assert | Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, stage, .. }) if ConstraintKind::of(stage).is_some());
    let vals = (successor && raised_in_pruning).then(|| {
        let mut values = Vec::new();
        for (i, &var) in P::meta().var_names.iter().enumerate() {
            crate::rt::restore(&regs);
            crate::rt::expand_begin();
            match P::decode_overflow_var(last, checks, i) {
                Ok(value) => values.push(value),
                Err(e) if e.is::<MissingValue>() => return Ok(RenderOutcome::Unprintable(Unprintable { var })),
                Err(e) => return Err(e.wrap_err(format!("cannot decode the successor's {var}"))),
            }
        }
        Ok(RenderOutcome::Rendered(values))
    });
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    (action, vals)
}

/// Whether expanding `last`, the `n`th state of a behavior, failed a build before Next
/// generated any successor of it, kept or pruned. TLC then checks the state for a deadlock
/// too (`Worker.run` compares `statesGenerated` once `doNextFailed` returns), which without
/// `-continue` prints nothing more but runs the POSTCONDITIONs. Expanded again from the
/// registers the search expanded it with, as [`overflow_and_successor`] does
pub fn raised_before_any_successor<P: Spec>(last: &P::St, n: usize) -> bool {
    /// Counts the successors generated up to the first failed build, as TLC counts them
    #[derive(Default)]
    struct FirstBuild {
        generated: u64,
        building: bool,
        raised_first: Option<bool>,
    }
    impl<St> crate::generated::GenSink<St> for FirstBuild {
        fn generated(&mut self) {
            if self.raised_first.is_none() {
                self.generated += 1;
                self.building = true;
            }
        }
        fn emit(&mut self, _: &St) {
            self.building = false;
        }
        fn overflow(&mut self) {
            // a failed build undoes its own count
            if self.raised_first.is_none() {
                self.raised_first = Some(self.generated == u64::from(self.building));
            }
        }
        fn pruned(&mut self, _: u32) {
            self.building = false;
        }
    }
    crate::progress::pause();
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    crate::rt::set_level(n as u64);
    crate::rt::expand_begin();
    let mut sink = FirstBuild::default();
    P::successors(last, false, &mut sink);
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    sink.raised_first.unwrap_or(false)
}

/// How the successor of the last of `states` failed, for a behavior that stopped on an
/// overflow and printed no trace naming it
pub fn behavior_fault<P: Spec>(states: &[P::St], checks: PrunedChecks) -> Option<Failed> {
    crate::progress::pause();
    overflow_from::<P>(states.last()?, states.len(), checks)?.failed()
}
