//! Drivers for hand-compiled LamportMutex: a multi-threaded CPU BFS and a GPU BFS that
//! share one successor function (host/src/shared/lamport.rs) and one fingerprint-set design

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Result, bail};
use serde_json::{Value, json};

use super::{Totals, check_err, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL, MAX_PROBE};

#[path = "shared/lamport.rs"]
mod model;

use model::{Params, Sink, State, W};

#[derive(clap::Args, Clone, Copy)]
pub struct LmArgs {
    /// Number of processes (N)
    #[arg(long, default_value_t = 4)]
    n: u32,
    /// ClockConstraint bound; MaxNat is set to maxClock + 1
    #[arg(long, default_value_t = 4)]
    max_clock: u32,
    /// Ablation: emit code inlined at every action (`successors_inline`), not the mask loop
    #[arg(long)]
    pub inline: bool,
}

impl LmArgs {
    pub fn params(self) -> Result<Params> {
        if !(2..=model::MAX_N).contains(&self.n) || !(1..=model::MAX_CLOCK_ENC).contains(&self.max_clock) {
            bail!("parameters outside the 64-byte encoding");
        }

        Ok(Params { n: self.n, max_clock: self.max_clock, max_nat: self.max_clock + 1 })
    }
}

/// Open-addressing set of nonzero 64-bit fingerprints, the CPU twin of the kernel's set
struct FpTable(Box<[AtomicU64]>);

impl FpTable {
    fn new(cap: u64) -> Result<Self> {
        Ok(Self(crate::generated::zeroed_atomics(cap, 1, "the fingerprint table")?))
    }

    /// 0 = present, 1 = added, 2 = full
    fn insert(&self, fp: u64) -> u32 {
        let cap = self.0.len() as u64;
        let mut i = model::slot_of(fp, cap);
        for _ in 0..MAX_PROBE {
            let slot = &self.0[i as usize];
            let cur = slot.load(Ordering::Relaxed);
            if cur == fp {
                return 0;
            }

            if cur == 0 {
                match slot.compare_exchange(0, fp, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => return 1,
                    Err(actual) if actual == fp => return 0,
                    Err(_) => {}
                }
            }

            i += 1;
            if i == cap {
                i = 0;
            }
        }

        2
    }
}

struct CpuSink<'a> {
    table: &'a FpTable,
    next: Vec<State>,
    p: Params,
    gen_all: u64,
    gen_in: u64,
    added: u64,
    err: u64,
}

impl Sink for CpuSink<'_> {
    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: &State) {
        self.gen_in += 1;
        match self.table.insert(model::fingerprint(s)) {
            0 => {}
            1 => {
                self.added += 1;
                if !model::invariants_hold(s, &self.p) {
                    self.err |= ERR_INVARIANT;
                }

                self.next.push(*s);
            }
            _ => self.err |= ERR_TABLE_FULL,
        }
    }

    fn overflow(&mut self) {
        self.err |= ERR_ENCODING;
    }
}

fn summary(mode: &str, p: &Params, t: &Totals, secs: f64, extra: Value) -> Value {
    json!({
        "spec": "LamportMutex", "mode": mode, "n": p.n, "max_clock": p.max_clock, "max_nat": p.max_nat,
        "state_bytes": W * 8, "distinct": t.distinct,
        "generated_all": t.gen_all, "generated_in_model": t.gen_in,
        "depth": t.depth, "widest_level": t.widest, "seconds": secs,
        "distinct_per_s": t.distinct as f64 / secs, "generated_per_s": t.gen_all as f64 / secs,
        "extra": extra,
    })
}

pub fn cpu_bfs(p: Params, inline: bool, threads: usize, slots: u64) -> Result<Value> {
    let t_alloc = Instant::now();
    let table = FpTable::new(slots)?;
    let alloc_s = t_alloc.elapsed().as_secs_f64();
    let start = Instant::now();
    let mut tot = Totals::default();
    let mut seed = CpuSink { table: &table, next: Vec::new(), p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
    seed.generated();
    seed.emit(&model::init_state(&p));
    check_err(seed.err)?;
    tot.gen_all += seed.gen_all;
    tot.gen_in += seed.gen_in;
    tot.distinct += seed.added;

    // the frontier stays as each thread's own vector, so no level is copied into one
    // buffer; work is handed out in chunks of one segment
    let mut cur: Vec<Vec<State>> = vec![seed.next];
    const CHUNK: usize = 1024;
    loop {
        let width: usize = cur.iter().map(Vec::len).sum();
        if width == 0 {
            break;
        }

        tot.depth += 1;
        tot.widest = tot.widest.max(width as u64);
        let chunks: Vec<(usize, usize)> = cur.iter().enumerate().flat_map(|(g, v)| (0..v.len()).step_by(CHUNK).map(move |a| (g, a))).collect();
        let idx = AtomicUsize::new(0);
        let sinks: Vec<CpuSink> = std::thread::scope(|sc| {
            let handles: Vec<_> = (0..threads)
                .map(|_| {
                    sc.spawn(|| {
                        let mut sink = CpuSink { table: &table, next: Vec::new(), p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
                        loop {
                            let k = idx.fetch_add(1, Ordering::Relaxed);
                            let Some(&(g, a)) = chunks.get(k) else { break };
                            let seg = &cur[g];
                            for s in &seg[a..(a + CHUNK).min(seg.len())] {
                                if inline {
                                    model::successors_inline(s, &p, &mut sink);
                                } else {
                                    model::successors(s, &p, &mut sink);
                                }
                            }
                        }

                        sink
                    })
                })
                .collect();

            handles.into_iter().map(|h| h.join().expect("worker panicked")).collect()
        });

        let mut next = Vec::with_capacity(sinks.len());
        for s in sinks {
            check_err(s.err)?;
            tot.gen_all += s.gen_all;
            tot.gen_in += s.gen_in;
            tot.distinct += s.added;
            next.push(s.next);
        }

        cur = next;
    }

    let secs = start.elapsed().as_secs_f64();
    Ok(summary("cpu", &p, &tot, secs, json!({"threads": threads, "slots": slots, "alloc_s": alloc_s, "inline": inline})))
}

#[cfg(feature = "gpu")]
pub mod gpu {
    use super::*;
    use cudarc::driver::{CudaContext, LaunchConfig, PushKernelArg};
    use cudarc::nvrtc::Ptx;

    // the cuda-oxide kernels' PTX beside this crate, which build.rs finds
    const PTX: &str = include_str!(env!("WARPSPEC_KERNELS_PTX"));
    const BLOCK: u32 = 256;

    fn cfg(threads: u64) -> LaunchConfig {
        LaunchConfig { grid_dim: (threads.div_ceil(BLOCK as u64).max(1) as u32, 1, 1), block_dim: (BLOCK, 1, 1), shared_mem_bytes: 0 }
    }

    pub fn bfs(p: Params, inline: bool, slots: u64, frontier: u64, levels: bool) -> Result<Value> {
        let t_setup = Instant::now();
        let ctx = CudaContext::new(0)?;
        let stream = ctx.default_stream();
        let module = ctx.load_module(Ptx::from_src(PTX))?;
        let expand_fn = module.load_function(if inline { "lamport_expand_inline" } else { "lamport_expand" })?;
        let mut table = stream.alloc_zeros::<u64>(crate::buf_len(slots, 1)?)?;
        let mut cur = stream.alloc_zeros::<u64>(crate::buf_len(frontier, W)?)?;
        let mut next = stream.alloc_zeros::<u64>(crate::buf_len(frontier, W)?)?;
        let mut next_len = stream.alloc_zeros::<u64>(1)?;
        let mut stats = stream.alloc_zeros::<u64>(4)?;
        stream.synchronize()?;
        let setup_s = t_setup.elapsed().as_secs_f64();

        // Init is one state; seeding it from the host keeps the device to one kernel
        let start = Instant::now();
        let init = model::init_state(&p);
        let fp = model::fingerprint(&init);
        let i0 = model::slot_of(fp, slots) as usize;
        stream.memcpy_htod(&[fp], &mut table.slice_mut(i0..i0 + 1))?;
        stream.memcpy_htod(&init, &mut next.slice_mut(0..W))?;
        stream.memcpy_htod(&[1u64], &mut next_len)?;
        stream.memcpy_htod(&[1u64, 1, 1, 0], &mut stats)?;
        if !model::invariants_hold(&init, &p) {
            bail!("initial state violates an invariant");
        }

        let start_levels = Instant::now();
        let mut tot = Totals::default();
        let mut per_level = Vec::new();
        loop {
            let n_cur = stream.clone_dtoh(&next_len)?[0];
            let st = stream.clone_dtoh(&stats)?;
            check_err(st[3])?;
            if n_cur > frontier {
                return Err(color_eyre::Report::new(crate::HostStop::capacity(
                    warpspec_abi::CapacityKind::FrontierOverflow,
                    format!("frontier overflow: {n_cur} > {frontier}"),
                )));
            }

            if n_cur == 0 {
                tot.gen_all = st[0];
                tot.gen_in = st[1];
                tot.distinct = st[2];
                break;
            }

            tot.depth += 1;
            tot.widest = tot.widest.max(n_cur);
            std::mem::swap(&mut cur, &mut next);
            stream.memset_zeros(&mut next_len)?;
            let t_level = Instant::now();
            let mut l = stream.launch_builder(&expand_fn);
            l.arg(&cur).arg(&n_cur).arg(&mut next).arg(&mut next_len).arg(&frontier).arg(&mut table).arg(&slots).arg(&mut stats);
            l.arg(&p.n).arg(&p.max_clock).arg(&p.max_nat);
            // SAFETY: argument list matches lamport_expand; cur holds n_cur states of W words
            unsafe { l.launch(cfg(n_cur)) }?;
            if levels {
                stream.synchronize()?;
                let ms = t_level.elapsed().as_secs_f64() * 1e3;
                eprintln!("level {} states {} ms {:.3}", tot.depth, n_cur, ms);
                per_level.push(json!([tot.depth, n_cur, ms]));
            }
        }

        let secs = start.elapsed().as_secs_f64();
        let levels_s = start_levels.elapsed().as_secs_f64();
        let dev = ctx.name()?;
        Ok(summary("gpu", &p, &tot, secs, json!({"device": dev, "inline": inline, "slots": slots, "frontier": frontier, "setup_s": setup_s, "levels_s": levels_s, "levels": per_level})))
    }
}
