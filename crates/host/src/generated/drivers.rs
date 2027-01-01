//! The `gen-*` commands' drivers and the totals line they print

use super::*;

/// The process's peak resident memory in bytes, from /proc/self/status
pub(crate) fn peak_rss() -> Option<u64> {
    let s = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = s.lines().find(|l| l.starts_with("VmHWM:"))?;
    Some(line.split_whitespace().nth(1)?.parse::<u64>().ok()? * 1024)
}

pub(crate) fn summary<P: Spec>(mode: &str, t: &Totals, secs: f64, extra: Value) -> Value {
    warpspec_abi::wire::RunnerTotals {
        init: t.init, init_generated: P::meta().init_generated, distinct: t.distinct,
        generated_all: t.gen_all, generated_in_model: Some(t.gen_in), depth: t.depth,
        widest_level: Some(t.widest), seconds: secs, queue: None, dfid: None,
        distinct_per_s: Some(t.distinct as f64 / secs.max(1e-9)), generated_per_s: Some(t.gen_all as f64 / secs.max(1e-9)),
    }.record(P::meta().name, mode, P::W * 8, extra)
}

/// A breadth-first stop's summary when warpspec cannot give TLC's totals at it, with why
pub fn unknown_totals(why: &str) -> Value {
    serde_json::json!({ "stopped_bfs_unknown": why })
}

/// Depth-first iterative deepening over behaviors of at most `max_depth` states, TLC's
/// `-dfid` (`dfid.rs`): safety only, on one thread, as TLC runs it
pub struct CpuDfid<'a> {
    pub args: &'a GenArgs,
    pub max_depth: u32,
}

impl WithModel for CpuDfid<'_> {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        let Self { args, max_depth } = self;
        if !args.skip_liveness && P::meta().live.on {
            return Err(Report::new(crate::HostStop::need_skip_liveness(
                "--dfid checks invariants, []P properties and deadlock only; the model has other PROPERTIES, so pass --skip-liveness",
            )));
        }
        // TLC's depth-first workers take successors in a random order, and under a VIEW the order
        // picks which state stands for each view, so its counts and verdict follow no fixed order;
        // the search also never stops at `INIT_ERROR`
        if P::meta().view {
            return Err(crate::HostStop::unsupported("--dfid under the cfg's VIEW is not supported: which state stands for each view depends on the depth-first order, which TLC randomizes").into());
        }
        if writes_registers::<P>() {
            return Err(crate::HostStop::unsupported(format!("{WRITES_REGISTERS}, which --dfid checks once a state's successors are all found; run without --dfid")).into());
        }
        rt_begin::<P>(1, InitEffects::InitFirst)?;

        crate::dfid::run::<P>(args.inline, max_depth, !args.trace.no_trace, args.deadlock::<P>())
    }
}

/// Walks random behaviors of one model, `crate::simulate::run`
pub struct Simulate<'a> {
    pub args: &'a GenArgs,
    pub threads: usize,
    pub sim: &'a crate::simulate::SimArgs,
}

impl WithModel for Simulate<'_> {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        // the generated Init keeps one state per view, so a walk could not start from the others
        if P::meta().view {
            return Err(crate::HostStop::unsupported("--simulate under the cfg's VIEW is not supported: the model's initial states are deduplicated by view, so a walk could not start from every one").into());
        }

        // TLC's simulator does Init's own effects before it checks a state, and the
        // CONSTRAINT's on each initial state once that state's invariants hold
        let threads = rt_begin::<P>(self.threads, InitEffects::InitFirst)?;
        crate::simulate::run::<P>(self.args, threads, self.sim)
    }
}
