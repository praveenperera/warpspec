//! Cranelift against rustc on the same models: `bench [MODEL...]` (default ewd998_n3,
//! kvs_small, pc_a4, lm_c8)
//!
//! Each model runs through the same single-threaded BFS (`warpspec_cranelift::bfs`) twice:
//! once over its entry points JIT-compiled from model/gen/MODEL.rs by Cranelift, once over the
//! same file compiled into this binary by rustc at this build's opt-level. Both must reach the
//! same counts. Then a kernel pass times only the model code, `successors` plus
//! `fingerprint` and `invariants_hold` of every successor, over a fixed set of reachable
//! states, without the visited set. `BENCH_RUNS` (default 3) sets the timed runs, after one
//! warm-up; the report takes each side's fastest

use std::time::{Duration, Instant};

use warpspec_cranelift::bfs::{self, Model};
use warpspec_cranelift::{CompiledModel, StateBuf};

#[rustfmt::skip]
#[path = "../../../model/gen/ewd998_n3.rs"]
mod ewd998_n3;
#[rustfmt::skip]
#[path = "../../../model/gen/kvs_small.rs"]
mod kvs_small;
#[rustfmt::skip]
#[path = "../../../model/gen/lm_c8.rs"]
mod lm_c8;
#[rustfmt::skip]
#[path = "../../../model/gen/pc_a4.rs"]
mod pc_a4;

/// A rustc-compiled model behind the BFS's `Model`
macro_rules! rustc_model {
    ($ty:ident, $m:ident) => {
        struct $ty;

        impl Model for $ty {
            fn words(&self) -> usize {
                $m::W
            }

            fn init(&self) -> &[u64] {
                $m::INIT.as_flattened()
            }

            fn init_generated(&self) -> u64 {
                $m::INIT_GENERATED
            }

            fn check_deadlock(&self) -> bool {
                $m::CHECK_DEADLOCK
            }

            #[inline]
            fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
                struct K<'a>(&'a mut StateBuf);
                impl $m::Sink for K<'_> {
                    #[inline]
                    fn generated(&mut self) {
                        self.0.generated();
                    }
                    #[inline]
                    fn emit(&mut self, s: &$m::State) {
                        self.0.push(s);
                    }
                    #[inline]
                    fn overflow(&mut self) {
                        self.0.overflow();
                    }
                    // the JIT build has no pruned event, as a model library has none, so the rustc
                    // build it is compared with skips those checks too
                    const PRUNED: bool = false;
                    fn pruned(&mut self, _: u32) {}
                }
                let s: &$m::State = s.try_into().expect("a state");
                $m::successors(s, &$m::Params, &mut K(out))
            }

            #[inline]
            fn invariants_hold(&self, s: &[u64]) -> u32 {
                $m::invariants_hold(s.try_into().expect("a state"), &$m::Params)
            }

            #[inline]
            fn fingerprint(&self, s: &[u64]) -> u64 {
                $m::fingerprint(s.try_into().expect("a state"))
            }
        }
    };
}

rustc_model!(RustcEwd998N3, ewd998_n3);
rustc_model!(RustcKvsSmall, kvs_small);
rustc_model!(RustcLmC8, lm_c8);
rustc_model!(RustcPcA4, pc_a4);

/// The rustc build behind calls it cannot inline into the search, the boundary the JIT's
/// entry points have
struct Opaque<'a, M>(&'a M);

impl<M: Model> Model for Opaque<'_, M> {
    fn words(&self) -> usize {
        self.0.words()
    }

    fn init(&self) -> &[u64] {
        self.0.init()
    }

    fn init_generated(&self) -> u64 {
        self.0.init_generated()
    }

    fn check_deadlock(&self) -> bool {
        self.0.check_deadlock()
    }

    #[inline(never)]
    fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        self.0.successors(s, out)
    }

    #[inline(never)]
    fn invariants_hold(&self, s: &[u64]) -> u32 {
        self.0.invariants_hold(s)
    }

    #[inline(never)]
    fn fingerprint(&self, s: &[u64]) -> u64 {
        self.0.fingerprint(s)
    }
}

/// States the kernel pass expands, the first this many the BFS reaches
const KERNEL_STATES: usize = 1 << 20;

/// The first `limit` distinct states in BFS order
fn reachable<M: Model>(m: &M, limit: usize) -> Vec<u64> {
    let w = m.words();
    let mut seen = std::collections::HashSet::new();
    let mut all: Vec<u64> = Vec::new();
    for s in m.init().chunks_exact(w) {
        if seen.insert(m.fingerprint(s)) {
            all.extend_from_slice(s);
        }
    }
    let mut out = StateBuf::new(w);
    let mut i = 0;
    while i * w < all.len() && all.len() / w < limit {
        let s = all[i * w..(i + 1) * w].to_vec();
        out.clear();
        m.successors(&s, &mut out);
        for t in out.states() {
            if all.len() / w < limit && seen.insert(m.fingerprint(t)) {
                all.extend_from_slice(t);
            }
        }
        i += 1;
    }
    all
}

/// Expands every state of `states` and checks each successor, as a search does without its
/// visited set; gives a checksum both sides must agree on
fn kernel<M: Model>(m: &M, states: &[u64]) -> u64 {
    let w = m.words();
    let mut out = StateBuf::new(w);
    let mut sum = 0u64;
    for s in states.chunks_exact(w) {
        out.clear();
        sum = sum.wrapping_add(u64::from(m.successors(s, &mut out)));
        for t in out.states() {
            sum = sum
                .wrapping_mul(31)
                .wrapping_add(m.fingerprint(t) ^ u64::from(m.invariants_hold(t)));
        }
    }
    sum
}

/// Each entry point alone over `states`: successors, then fingerprint, then invariants_hold
fn split<M: Model>(m: &M, states: &[u64], runs: usize) -> [f64; 3] {
    let w = m.words();
    let mut out = StateBuf::new(w);
    let succ = fastest(runs, || {
        let mut n = 0u64;
        for s in states.chunks_exact(w) {
            out.clear();
            n += u64::from(m.successors(s, &mut out));
        }
        n
    });
    let fp = fastest(runs, || {
        states
            .chunks_exact(w)
            .fold(0u64, |a, s| a.wrapping_add(m.fingerprint(s)))
    });
    let inv = fastest(runs, || {
        states
            .chunks_exact(w)
            .fold(0u64, |a, s| a.wrapping_add(u64::from(m.invariants_hold(s))))
    });
    [succ.0, fp.0, inv.0].map(|d| d.as_secs_f64())
}

fn fastest<T: PartialEq + std::fmt::Debug>(runs: usize, mut f: impl FnMut() -> T) -> (Duration, T) {
    let first = f();
    let mut best = Duration::MAX;
    for _ in 0..runs {
        let start = Instant::now();
        let r = f();
        best = best.min(start.elapsed());
        assert_eq!(r, first, "a run disagreed with the warm-up");
    }
    (best, first)
}

fn run<R: Model>(name: &str, rustc: &R, runs: usize) {
    let path = format!("{}/../../model/gen/{name}.rs", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(&path).expect("read the model");
    let start = Instant::now();
    let module = warpspec_lir::lower(&src).expect("lowers");
    let lower_ms = start.elapsed().as_secs_f64() * 1e3;
    let jit = CompiledModel::compile_skipping_pruned_checks(&module)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    let compile_ms = jit.compile_time().as_secs_f64() * 1e3;

    let (t_jit, c_jit) = fastest(runs, || bfs::search(&jit));
    let (t_rs, c_rs) = fastest(runs, || bfs::search(rustc));
    assert_eq!(c_jit, c_rs, "{name}: the two compilations disagree");

    let states = reachable(rustc, KERNEL_STATES);
    let (k_jit, s_jit) = fastest(runs, || kernel(&jit, &states));
    let (k_rs, s_rs) = fastest(runs, || kernel(rustc, &states));
    assert_eq!(s_jit, s_rs, "{name}: the kernels' checksums disagree");

    if std::env::var_os("BENCH_NOINLINE").is_some() {
        let (t, c) = fastest(runs, || bfs::search(&Opaque(rustc)));
        assert_eq!(c, c_rs, "{name}: the opaque build disagrees");
        println!(
            "{name}\tsearch_rustc_noinline_s={:.3}\tjit_over_noinline={:.3}",
            t.as_secs_f64(),
            t_jit.as_secs_f64() / t.as_secs_f64()
        );
    }
    if std::env::var_os("BENCH_SPLIT").is_some() {
        let j = split(&jit, &states, runs);
        let r = split(rustc, &states, runs);
        println!(
            "{name}\tsplit successors {:.3}/{:.3} s fingerprint {:.3}/{:.3} s invariants {:.3}/{:.3} s (jit/rustc)",
            j[0], r[0], j[1], r[1], j[2], r[2]
        );
    }
    let ratio = t_jit.as_secs_f64() / t_rs.as_secs_f64();
    let kratio = k_jit.as_secs_f64() / k_rs.as_secs_f64();
    println!(
        "{name}\tlower_ms={lower_ms:.1}\tjit_compile_ms={compile_ms:.1}\tdistinct={}\tgenerated={}\tdepth={}\t\
         search_jit_s={:.3}\tsearch_rustc_s={:.3}\tsearch_ratio={ratio:.3}\t\
         kernel_jit_s={:.3}\tkernel_rustc_s={:.3}\tkernel_ratio={kratio:.3}\tkernel_states={}",
        c_jit.distinct,
        c_jit.generated,
        c_jit.depth,
        t_jit.as_secs_f64(),
        t_rs.as_secs_f64(),
        k_jit.as_secs_f64(),
        k_rs.as_secs_f64(),
        states.len() / jit.words(),
    );
}

fn main() {
    let runs: usize = std::env::var("BENCH_RUNS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3);
    let mut names: Vec<String> = std::env::args().skip(1).collect();
    if names.is_empty() {
        names = ["ewd998_n3", "kvs_small", "pc_a4", "lm_c8"]
            .map(String::from)
            .to_vec();
    }
    println!(
        "# rustc opt-level {}, {runs} timed runs after a warm-up, fastest kept",
        option_env!("BENCH_OPT_LEVEL").unwrap_or("of the release profile")
    );
    for name in &names {
        match name.as_str() {
            "ewd998_n3" => run(name, &RustcEwd998N3, runs),
            "kvs_small" => run(name, &RustcKvsSmall, runs),
            "pc_a4" => run(name, &RustcPcA4, runs),
            "lm_c8" => run(name, &RustcLmC8, runs),
            other => panic!("no rustc build of {other} in this benchmark"),
        }
    }
}
