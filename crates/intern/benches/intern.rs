//! Interning throughput on one thread and many: `cargo bench -p warpspec-intern`
//!
//! Times interning fresh nested values, interning values already held (the common case in
//! a search, where most successors repeat), resolving handles, and a set operator, then
//! interning shared values from 1 to 24 threads at once

#[allow(dead_code)]
#[path = "../tests/support/values.rs"]
mod values;

use std::hint::black_box;
use std::sync::Barrier;
use std::thread;
use std::time::Instant;

use values::nested;
use warpspec_intern::{DynVal, Handle, InternArena};

const VALUES: u64 = 20_000;

fn rate(what: &str, n: usize, secs: f64) {
    println!(
        "{what:<44} {:>10.2} M/s  ({n} in {:.1} ms)",
        n as f64 / secs / 1e6,
        secs * 1e3
    );
}

fn main() {
    let universe: Vec<DynVal> = (0..VALUES).map(|i| nested(i, 4)).collect();

    let a = InternArena::new();
    let t = Instant::now();
    let hs: Vec<Handle> = universe.iter().map(|v| a.intern(v).unwrap()).collect();
    rate(
        "intern nested values, fresh arena",
        hs.len(),
        t.elapsed().as_secs_f64(),
    );
    println!("{:<44} {:>10}", "distinct values held", a.len());

    let t = Instant::now();
    for v in &universe {
        black_box(a.intern(v).unwrap());
    }
    rate(
        "intern nested values, all held",
        hs.len(),
        t.elapsed().as_secs_f64(),
    );

    // the operation a successor most often takes: one new sequence of held handles
    let pairs: Vec<[Handle; 2]> = hs.windows(2).map(|w| [w[0], w[1]]).collect();
    for p in &pairs {
        a.intern_seq(p).unwrap();
    }
    let t = Instant::now();
    for p in &pairs {
        black_box(a.intern_seq(p).unwrap());
    }
    rate(
        "intern_seq of two held handles",
        pairs.len(),
        t.elapsed().as_secs_f64(),
    );

    let t = Instant::now();
    let mut n = 0usize;
    for _ in 0..20 {
        for &h in &hs {
            n += usize::from(matches!(
                black_box(a.get(h)),
                warpspec_intern::ArenaVal::Set(_)
            ));
        }
    }
    black_box(n);
    rate("resolve a handle", hs.len() * 20, t.elapsed().as_secs_f64());

    let s = a
        .intern_set((0..64).map(|i| a.intern_int(i).unwrap()).collect())
        .unwrap();
    let t = Instant::now();
    for i in 0..100_000 {
        let x = a.intern_int(i % 128).unwrap();
        black_box(a.rt_mem(x, s).unwrap());
    }
    rate(
        "x \\in S over a 64-member set",
        100_000,
        t.elapsed().as_secs_f64(),
    );

    for threads in [1, 4, 8, 16, 24] {
        let a = InternArena::new();
        let start = Barrier::new(threads);
        let t = Instant::now();
        thread::scope(|sc| {
            for k in 0..threads {
                let (a, universe, start) = (&a, &universe, &start);
                sc.spawn(move || {
                    start.wait();
                    // each thread starts at its own offset, so threads race on new values
                    let off = k * universe.len() / threads;
                    for i in 0..universe.len() {
                        black_box(a.intern(&universe[(i + off) % universe.len()]).unwrap());
                    }
                });
            }
        });
        let secs = t.elapsed().as_secs_f64();
        rate(
            &format!("{threads:>2} threads interning shared values"),
            threads * universe.len(),
            secs,
        );
    }
}
