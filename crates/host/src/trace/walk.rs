//! The slots of an already selected path, and the pruned state it ends in

use super::*;
use std::collections::BTreeMap;
use color_eyre::eyre::{Result, eyre};
use crate::generated::{BuildOutcome, GenSink, OverflowAction, Spec};

/// How TLC recovers `to` from `from` by its fingerprint, which the sink reads from Next in
/// the order TLC generates the successors
fn recover<P: Spec>(from: &P::St, to: &P::St, reached: Reached) -> Recover {
    struct Step<P: Spec> {
        want: P::Fp,
        generated: u64,
        kept_before: u64,
        matched: bool,
        pruned_before: bool,
        failed: bool,
        _model: std::marker::PhantomData<P>,
    }
    impl<P: Spec> GenSink<P::St> for Step<P> {

        fn generated(&mut self) {
            self.generated += 1;
        }

        fn emit(&mut self, t: &P::St) {
            if self.matched {
                return;
            }
            if P::fp(t) == self.want {
                self.matched = true;
                // every successor before this one that Next did not emit was pruned
                self.pruned_before = self.generated - 1 > self.kept_before;
            } else {
                self.kept_before += 1;
            }
        }

        fn overflow(&mut self) {
            // TLC generates the whole action, so a failure after the match fails it too
            self.failed = true;
        }

        fn pruned(&mut self, _: u32) {}
    }
    let mut step = Step::<P> { want: P::fp(to), generated: 0, kept_before: 0, matched: false, pruned_before: false, failed: false, _model: std::marker::PhantomData };
    P::successors(from, false, &mut step);
    let fingerprints_pruned = P::meta().view || P::meta().symmetry;
    let generated = if P::meta().tlc_action_ids.is_empty() || !P::meta().labels_each_copy || reached.kept > step.generated {
        step.generated
    } else {
        // pruned successors carry no slot, so conservatively charge all of them to the largest action
        reached.largest.saturating_add(step.generated - reached.kept)
    };
    Recover { generated, found: step.matched && !(fingerprints_pruned && step.pruned_before), failed: step.failed }
}

/// The path through `states`, each a successor of the one before, ending in a state that fails
/// as `target` says, with the slot of each step and the last state's place `end` in its level
pub fn path_through<P: Spec>(target: Target, states: Vec<P::St>, end: Option<usize>) -> Result<Path<P::St>> {
    path_through_with::<P>(target, states, end, false, |_| {})
}

/// `path_through` for a walk that saved `regs[j]`, the registers as state `j`'s expansion
/// started, for each state it expanded: each step is named under the registers the walk read
/// there, and the registers are left as the last state's expansion started
pub fn path_through_regs<P: Spec>(target: Target, states: Vec<P::St>, regs: &[BTreeMap<i64, i64>]) -> Result<Path<P::St>> {
    if regs.is_empty() {
        return path_through::<P>(target, states, None);
    }
    path_through_with::<P>(target, states, None, true, |j| {
        if let Some(r) = regs.get(j) {
            crate::rt::restore(r);
        }
    })
}

/// `path_through`, calling `before(j)` before naming the slot that leaves state `j`; with
/// `writes`, `before` puts the registers back as the search had them at state `j`, and the
/// slots write them as they are named
pub(super) fn path_through_with<P: Spec>(target: Target, states: Vec<P::St>, end: Option<usize>, writes: bool, mut before: impl FnMut(usize)) -> Result<Path<P::St>> {
    crate::progress::pause();
    let mut slots = Vec::with_capacity(states.len().saturating_sub(1));
    let mut recovers = Vec::with_capacity(states.len().saturating_sub(1));
    // naming a step's slot evaluates Next again, which prints nothing a second time; with the
    // registers put back for each step, a slot reads what a sibling before it wrote, as in the
    // search
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    let named = states.windows(2).enumerate().try_for_each(|(j, w)| {
        crate::rt::set_level(j as u64 + 1);
        before(j);
        crate::rt::expand_begin();
        let (k, reached) = slot_between::<P>(&w[0], &w[1]).ok_or_else(|| eyre!("no slot builds trace state {} from state {}", j + 2, j + 1))?;
        slots.push(k);
        before(j);
        crate::rt::expand_begin();
        recovers.push(recover::<P>(&w[0], &w[1], reached));
        Ok::<(), color_eyre::Report>(())
    });
    // the last state is expanded again to name an action that fails from it, under the
    // registers the search expanded it with
    if let (Ok(()), Some(last)) = (&named, states.len().checked_sub(1)) {
        before(last);
    }
    crate::rt::mute(was);
    named?;

    let expansion = if matches!(target, Target::Overflow) { ExpandFrom::now::<P>() } else { ExpandFrom::default() };
    Ok(Path { expansion, target, states, slots, end, pruned: None, recover: recovers })
}

/// Selects the same failing copy for stop placement and trace rendering
pub(crate) fn first_pruned<P: Spec, T>(from: &P::St, code: u32, select: impl Fn(u32, &[u64]) -> T) -> Option<T> {
    let mut found = None;
    P::traced_pruned(from, &mut |slot, c, cursor| {
        if found.is_none() && c == code {
            found = Some(select(slot, cursor));
        }
    });
    found
}

/// `path` extended past its last state to the first pruned successor that fails with `code`
pub fn ends_pruned<P: Spec>(mut path: Path<P::St>, code: u32) -> Result<Path<P::St>> {
    let last = path.states.last().ok_or_else(|| eyre!("a pruned successor with no state before it"))?;
    // Next runs again from the registers `path_to` left as the search expanded `last` with,
    // printing nothing a second time and leaving them as they were
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    // the saved expansion records this level, which a stale thread level would replace
    crate::rt::set_thread_level(None);
    crate::rt::set_level(path.states.len() as u64);
    crate::rt::expand_begin();
    let found = first_pruned::<P, _>(last, code, PrunedEnd::successor);
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    path.pruned = Some(found.ok_or_else(|| eyre!("no slot builds the pruned successor of trace state {}", path.states.len()))?);
    Ok(path)
}

/// The path to the initial state at index `j` of `SpecMeta::init_pruned`, which fails as `target` says
pub fn pruned_init<St>(target: Target, j: usize) -> Path<St> {
    Path {
        target,
        states: Vec::new(),
        slots: Vec::new(),
        end: None,
        pruned: Some(PrunedEnd::Init(j)),
        expansion: ExpandFrom::default(),
        recover: Vec::new(),
    }
}

/// The slots of one expansion of a state, as a second expansion names them
pub(crate) struct ExpansionSlots<St> {
    /// Each successor the constraints keep, with the slot that built it, in the order
    /// `successors` emits them and as many times
    pub kept: Vec<(u32, St)>,
    /// The slot and failure code of each pruned successor that fails a check TLC still makes
    /// on it, in the order `successors` reports them
    pub pruned: Vec<(u32, u32)>,
    /// The action that overflows first, kept and pruned successors alike
    pub overflow: Option<OverflowAction>,
}

/// The slots of the expansion of `s`, a state at TLC `level`, which the search just ran. None
/// for a model that writes TLC's registers, whose second expansion would read them as the
/// first left them
pub(crate) fn expansion_slots<P: Spec>(s: &P::St, level: u64) -> Option<ExpansionSlots<P::St>> {
    if crate::generated::writes_registers::<P>() {
        return None;
    }
    let was = crate::rt::mute(crate::rt::Mute::All);
    crate::rt::set_thread_level(None);
    crate::rt::set_level(level);
    let mut kept = Vec::new();
    crate::rt::expand_begin();
    P::traced_successors(s, &mut |k, t| kept.push((k, *t)));
    let mut pruned = Vec::new();
    crate::rt::expand_begin();
    P::traced_pruned(s, &mut |k, c, _| pruned.push((k, c)));
    crate::rt::expand_begin();
    let overflow = P::overflow_action(s, PrunedChecks::Checked);
    crate::rt::mute(was);
    Some(ExpansionSlots { kept, pruned, overflow })
}

/// Total kept successors and largest action count through the action that built the target
#[derive(Default)]
struct Reached {
    kept: u64,
    largest: u64,
}

/// The first slot that builds `to` and how many copies each reached action can contribute
fn slot_between<P: Spec>(from: &P::St, to: &P::St) -> Option<(u32, Reached)> {
    let mut slot = None;
    let mut reached = Reached::default();
    let mut previous = None;
    let mut count = 0u64;
    P::traced_successors(from, &mut |k, t| {
        reached.kept = reached.kept.saturating_add(1);
        let action = P::meta().action_key(k);
        if previous != Some(action) {
            if slot.is_some() { return; }
            previous = Some(action);
            count = 0;
        }
        count = count.saturating_add(1);
        reached.largest = reached.largest.max(count);
        if slot.is_none() && t.as_ref() == to.as_ref() { slot = Some(k); }
    });
    slot.map(|k| (k, reached))
}

/// The first slot whose successor of `from` has fingerprint `fp`, and that successor
fn successor_with<P: Spec>(from: &P::St, fp: P::Fp) -> Option<(u32, P::St)> {
    let mut found = None;
    P::traced_successors(from, &mut |k, t| {
        if found.is_none() && P::fp(t) == fp {
            found = Some((k, *t));
        }
    });
    found
}

/// Whether a build of `from` fails before one reaches fingerprint `fp`. TLC takes the successors
/// in this order, so what the failed build stood for may be the step it takes
fn fails_before<P: Spec>(from: &P::St, fp: P::Fp) -> bool {
    let mut failed = false;
    let was = crate::rt::mute(crate::rt::Mute::All);
    P::ordered_builds(from, &mut |b| match b.outcome {
        BuildOutcome::Intermediate | BuildOutcome::Pruned { .. } => false,
        BuildOutcome::Kept => P::fp(b.state) == fp,
        BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
            failed = true;
            true
        }
    });
    crate::rt::mute(was);
    failed
}

/// The step of a lasso from the state shown before it, `from`, to graph state `to`, and the
/// state it shows. Under VIEW the graph has a node per view, standing for every state with
/// it, so as TLC does the lasso goes from each state shown to the first successor in `to`'s
/// view, which may not be `to` itself. There is none where an earlier successor leaves the
/// encoding, as a hidden counter does in the end
pub(crate) fn lasso_step<P: Spec>(from: &P::St, to: &P::St) -> Option<(u32, P::St)> {
    if P::meta().view {
        let fp = P::fp(to);
        successor_with::<P>(from, fp).filter(|_| !fails_before::<P>(from, fp))
    } else {
        slot_between::<P>(from, to).map(|(k, _)| (k, *to))
    }
}
