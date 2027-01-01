//! Physical slots for an already selected walk.
use super::*;
use crate::row::{Cut, Event, Overflow, RowEnd};

const TRAPPED_STEP: &str =
    "the trace reached a state whose fingerprint or invariants trapped before its next step";

/// The path through `states` (`words` words each, from an initial state), each a successor
/// the CONSTRAINT keeps of the one before, as a random walk reached them, to where `target`
/// says the walk failed. Each step's slot is the first that builds the next state, as the CPU
/// runner names it (host/src/trace.rs `path_through`). Under an invariant code the path goes on
/// to the first successor of its last state that fails with it, as the walk checked every
/// successor of the state it failed at, or failing none, to the first pruned successor that
/// does; at an overflow it names the slot that overflowed from its last state; at a deadlock
/// it ends at its last state. Nothing past a trapped successor of a state is read, so a step
/// or failure that is not met before it is refused
pub fn label<X: Expand>(
    x: &mut X,
    mut states: Vec<Vec<u64>>,
    target: Target,
) -> Result<Path, Error<X::Error>> {
    let w = x.words().max(1);
    let n = states.len();
    if n == 0 {
        return Err(Error::Broken(0));
    }
    if let Some(i) = states.iter().position(|s| s.len() != w) {
        return Err(Error::Broken(i));
    }
    let run = x.max_run().max(1);
    let mut replay = Replay::new(x);
    let flat = states.concat();
    let mut slots = Vec::with_capacity(n);
    let mut start = 0;
    // the last state is expanded apart below, for how the walk ended there
    while start + 1 < n {
        let len = run.min(n - 1 - start);
        let mut batch = replay.labels(&flat[start * w..(start + len) * w])?;
        while let Some(mut row) = batch.next_row() {
            let i = start + row.parent();
            for event in row.events() {
                if let Event::Kept { slot, kid } = event
                    && slots.len() == i
                    && kid.state == states[i + 1]
                {
                    slots.push(slot);
                }
            }
            let end = row.finish().map_err(Error::Evidence)?;
            if slots.len() == i {
                return Err(missing(end, i));
            }
        }
        start = slots.len();
    }
    let end = match target {
        Target::Deadlock => End::Last,
        Target::Invariant(_) | Target::Overflow => {
            let mut batch = replay.labels(&flat[(n - 1) * w..])?;
            let mut row = batch.next_row().ok_or(Error::Broken(n - 1))?;
            for event in row.events() {
                match event {
                    Event::Kept { slot, kid } if target == Target::Invariant(kid.code) => {
                        states.push(kid.state.to_vec());
                        slots.push(slot);
                        return Ok(Path {
                            states,
                            slots,
                            end: End::Last,
                        });
                    }
                    Event::Pruned(p) if target == Target::Invariant(p.code) => {
                        let end = End::Pruned(PrunedEnd::Successor {
                            slot: p.slot,
                            it: p.it.clone(),
                        });
                        return Ok(Path { states, slots, end });
                    }
                    Event::Kept { .. } | Event::Pruned(_) => {}
                }
            }
            let end = row.finish().map_err(Error::Evidence)?;
            match end {
                RowEnd::Complete {
                    overflow: Some(Overflow { slot, site }),
                    ..
                }
                | RowEnd::Cut(Cut::Overflow(Overflow { slot, site }))
                    if target == Target::Overflow =>
                {
                    End::Overflow(slot, site)
                }
                RowEnd::Complete { .. } | RowEnd::Cut(Cut::Trapped | Cut::Overflow(_)) => {
                    return Err(missing(end, n - 1));
                }
            }
        }
    };
    Ok(Path { states, slots, end })
}

fn missing<E>(end: RowEnd, index: usize) -> Error<E> {
    match end {
        RowEnd::Cut(Cut::Trapped) => Error::Evidence(TRAPPED_STEP),
        RowEnd::Cut(Cut::Overflow(_)) => {
            Error::Evidence("the trace overflowed before its next step")
        }
        RowEnd::Complete { .. } => Error::Broken(index),
    }
}
