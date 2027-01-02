//! Whether a model writes TLC's registers, and when a search does what Init printed and set

use super::*;

/// Whether the model writes TLC's registers or draws with RandomElement as it searches,
/// which ties each check to the order TLC makes it in and the search to one worker
pub(crate) fn writes_registers<P: Spec>() -> bool {
    P::meta().runtime.is_some_and(|r| r.one_worker)
}

/// Whether Init itself, past what startup set, writes TLC's registers, which TLC does as it
/// generates each initial state, so a check of one reads what Init wrote up to it
pub(crate) fn init_writes_registers<P: Spec>() -> bool {
    P::meta().runtime.is_some_and(|r| crate::rt::init_writes(r.recovery.map_or(0, |e| e.seeds)))
}

/// Whether exploring the search's states again must start from the registers Init began with
/// and write them again as TLC did, on one worker: the model writes registers as it searches
/// ([`writes_registers`]), or Init does ([`init_writes_registers`])
pub(crate) fn replays_registers<P: Spec>() -> bool {
    writes_registers::<P>() || init_writes_registers::<P>()
}

/// Why a search that does not run TLC's runtime operators refuses a model that calls them
pub(crate) const RUNTIME_OPERATORS: &str = "the model calls TLC's TLCGet, TLCSet, Print or PrintT as it explores states";

/// Why a search that checks out of TLC's order refuses a model that writes registers or draws
/// as it searches
pub(crate) const WRITES_REGISTERS: &str = "the model writes TLC's registers with TLCSet or draws with RandomElement as it searches, so each successor's CONSTRAINT and invariants must be checked as Next generates it";

/// When a search does what the ASSUMEs set and Init printed and set ([`rt_begin`])
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitEffects {
    /// All of it before the search, for one that checks out of TLC's order
    Upfront,
    /// Each as it checks Init's states in TLC's order ([`crate::init_order`]), which does the
    /// rest and records the registers once Init is checked
    InOrder,
    /// Init's own before the search, and the CONSTRAINT's on each initial state as the search
    /// checks that state, which does the rest once Init is checked, as TLC's `-dfid` and
    /// `-simulate` compute all of Init before they check a state
    InitFirst,
}

/// Readies the checker's runtime (`crate::rt`) for a model that calls it, before its search:
/// keeps what the ASSUMEs set and Init printed and set, and does it as `fx` says, and gives
/// the workers the search runs on, one when the model writes TLC's registers or draws with
/// RandomElement as it searches, as every state's expansion shares the registers and the
/// random stream. Refuses a model that leaves out an order the run needs
/// ([`crate::init_order::unplaced`])
pub(crate) fn rt_begin<P: Spec>(threads: usize, fx: InitEffects) -> Result<usize> {
    let threads = begin_runtime::<P>(threads, fx);
    match crate::init_order::unplaced::<P>(fx) {
        Some(why) => Err(crate::HostStop::unsupported(format!("model {}: {why}", P::meta().name)).into()),
        None => Ok(threads),
    }
}

fn begin_runtime<P: Spec>(threads: usize, fx: InitEffects) -> usize {
    let Some(rt) = P::meta().runtime else {
        return threads;
    };
    crate::rt::set_level(0);
    // a run in the same process, as the host API's tests make, starts with no register set
    crate::rt::begin();
    crate::rt::set_init_in_order(matches!(fx, InitEffects::InOrder));
    crate::rt::record_start(rt.start);
    match fx {
        InitEffects::InOrder => {}
        InitEffects::InitFirst => crate::rt::start_init_own(),
        InitEffects::Upfront => {
            crate::rt::start_rest();
            crate::rt::started();
        }
    }
    if rt.one_worker && threads > 1 {
        eprintln!("note: the model writes TLC's registers with TLCSet or draws with RandomElement as it searches, so the search runs on one worker, as TLC's does");
        return 1;
    }
    threads
}

/// `f` on the thread count it may use, as the search's states are explored again to find a
/// trace: nothing prints a second time, and every exploration starts where the search did,
/// with `TLCGet("level")` at the initial states' and a model whose search or Init writes
/// registers ([`replays_registers`]) from the registers Init began with, in its order on one
/// worker, so each state reads the registers the search read there. The original registers
/// are restored before TLC recovery runs
pub(crate) fn exploring_again<P: Spec, T>(threads: usize, f: impl FnOnce(usize) -> T) -> T {
    if replays_registers::<P>() {
        return crate::rt::rehearse(|| {
            crate::rt::set_thread_level(None);
            crate::rt::set_level(0);
            crate::rt::replay_from_init();
            f(1)
        });
    }
    let was = crate::rt::mute(crate::rt::Mute::All);
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let r = f(threads);
    crate::rt::mute(was);
    r
}

/// Rebuilds a step of an existing path without walking Init. The first expansion reads
/// the registers Init left, and any later snapshot belongs to the path itself
pub(crate) fn after_init<P: Spec, T>(f: impl FnOnce() -> T) -> T {
    crate::rt::rehearse(|| {
        if replays_registers::<P>() {
            crate::rt::replay_from_start();
        } else {
            crate::rt::mute(crate::rt::Mute::All);
        }
        f()
    })
}
