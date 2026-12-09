//! Many threads interning overlapping nested values at once, and a breadth-first search
//! over interned states that must count the same on one thread as on many

#[allow(dead_code)]
#[path = "support/values.rs"]
mod values;

use std::collections::{HashMap, HashSet};
use std::sync::{Barrier, Mutex};
use std::thread;

use values::*;
use warpspec_intern::{DynVal, Handle, InternArena};

const THREADS: usize = 24;
const VALUES: u64 = 3000;

/// What one thread interns for value `v`: the value, a pair of it, and a set holding it
fn intern_all(a: &InternArena, v: &DynVal) -> [Handle; 3] {
    let x = a.intern(v).unwrap();
    let pair = a.intern_seq(&[x, x]).unwrap();
    let zero = a.intern_int(0).unwrap();
    let tagged = a.intern_seq(&[zero, x]).unwrap();
    let single = a.intern_set(vec![tagged, tagged]).unwrap();
    [x, pair, single]
}

#[test]
fn threads_interning_at_once_agree_on_every_handle() {
    let universe: Vec<DynVal> = (0..VALUES).map(|i| nested(i, 4)).collect();
    let reference = InternArena::new();
    let canon: Vec<[DynVal; 3]> = universe
        .iter()
        .map(|v| intern_all(&reference, v).map(|h| reference.decode(h)))
        .collect();

    let arena = InternArena::new();
    let start = Barrier::new(THREADS);
    let per_thread: Vec<Vec<[Handle; 3]>> = thread::scope(|sc| {
        let workers: Vec<_> = (0..THREADS)
            .map(|t| {
                let (arena, universe, start, canon) = (&arena, &universe, &start, &canon);
                sc.spawn(move || {
                    let mut order: Vec<usize> = (0..universe.len()).collect();
                    Lcg(t as u64 + 1).shuffle(&mut order);
                    start.wait();
                    let mut out = vec![[Handle::from_raw(0); 3]; universe.len()];
                    for &i in &order {
                        out[i] = intern_all(arena, &universe[i]);
                        // read back while other threads insert
                        if i % 7 == t % 7 {
                            assert_eq!(arena.decode(out[i][0]), canon[i][0]);
                        }
                    }
                    out
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });

    // every thread got the same handle for every value
    for hs in &per_thread[1..] {
        assert_eq!(hs, &per_thread[0]);
    }
    // handles and canonical values are in bijection
    let mut by_handle: HashMap<Handle, &DynVal> = HashMap::new();
    let mut by_value: HashMap<&DynVal, Handle> = HashMap::new();
    for (hs, vs) in per_thread[0].iter().zip(&canon) {
        for (h, v) in hs.iter().zip(vs) {
            assert_eq!(*by_handle.entry(*h).or_insert(v), v);
            assert_eq!(*by_value.entry(v).or_insert(*h), *h);
            // nothing was lost or corrupted
            assert_eq!(&arena.decode(*h), v);
            assert_eq!(
                arena.rt_fmt_tlc(*h),
                reference.rt_fmt_tlc(reference.intern(v).unwrap())
            );
            assert_eq!(
                arena.content_hash(*h),
                reference.content_hash(reference.intern(v).unwrap())
            );
        }
    }
    // the arenas hold the same values, each once
    assert_eq!(arena.len(), reference.len());
    assert_eq!(arena.str_count(), reference.str_count());
    assert_eq!(arena.model_count(), reference.model_count());
}

/// A state: a queue of at most `MAX_LEN` integers and the set of integers sent so far that
/// are not at its head, packed as two words of handles
type State = [u64; 2];

const MAX_LEN: usize = 6;

fn successors(a: &InternArena, st: State) -> Vec<State> {
    let q = Handle::from_raw(st[0] as u32);
    let s = Handle::from_raw(st[1] as u32);
    let mut out = Vec::new();
    if a.rt_len(q).unwrap() < MAX_LEN {
        for x in 1..=3 {
            let x = a.intern_int(x).unwrap();
            let q2 = a.rt_append(q, x).unwrap();
            let s2 = a.rt_union(s, a.intern_set(vec![x]).unwrap()).unwrap();
            out.push([u64::from(q2.raw()), u64::from(s2.raw())]);
        }
    }
    if a.rt_len(q).unwrap() > 0 {
        let head = a.rt_head(q).unwrap();
        let q2 = a.rt_tail(q).unwrap();
        let s2 = a.rt_diff(s, a.intern_set(vec![head]).unwrap()).unwrap();
        out.push([u64::from(q2.raw()), u64::from(s2.raw())]);
    }
    out
}

struct Counts {
    distinct: usize,
    generated: usize,
    depth: usize,
    /// every state as TLC prints it, which does not depend on the handle ids
    text: HashSet<String>,
}

fn bfs(threads: usize) -> Counts {
    let a = InternArena::new();
    let init = [
        u64::from(a.empty_seq().raw()),
        u64::from(a.empty_set().raw()),
    ];
    let seen = Mutex::new(HashSet::from([init]));
    let mut frontier = vec![init];
    let (mut generated, mut depth) = (1, 1);
    while !frontier.is_empty() {
        let chunk = frontier.len().div_ceil(threads);
        let next: Vec<State> = thread::scope(|sc| {
            let workers: Vec<_> = frontier
                .chunks(chunk)
                .map(|part| {
                    let (a, seen) = (&a, &seen);
                    sc.spawn(move || {
                        let mut new = Vec::new();
                        let mut gen_count = 0;
                        for &st in part {
                            for succ in successors(a, st) {
                                gen_count += 1;
                                if seen.lock().unwrap().insert(succ) {
                                    new.push(succ);
                                }
                            }
                        }
                        (new, gen_count)
                    })
                })
                .collect();
            let mut next = Vec::new();
            for w in workers {
                let (new, g) = w.join().unwrap();
                generated += g;
                next.extend(new);
            }
            next
        });
        if !next.is_empty() {
            depth += 1;
        }
        frontier = next;
    }
    let seen = seen.into_inner().unwrap();
    let text = seen
        .iter()
        .map(|st| {
            let q = Handle::from_raw(st[0] as u32);
            let s = Handle::from_raw(st[1] as u32);
            format!("/\\ q = {}\n/\\ s = {}", a.rt_fmt_tlc(q), a.rt_fmt_tlc(s))
        })
        .collect();
    Counts {
        distinct: seen.len(),
        generated,
        depth,
        text,
    }
}

#[test]
fn one_and_many_threads_count_the_same_states() {
    let one = bfs(1);
    let many = bfs(16);
    assert_eq!(one.distinct, many.distinct);
    assert_eq!(one.generated, many.generated);
    assert_eq!(one.depth, many.depth);
    assert_eq!(one.text, many.text);
    assert_eq!(one.text.len(), one.distinct);
    assert_eq!((one.distinct, one.generated, one.depth), (4726, 11299, 12));

    // the same search over owned values instead of handles
    let a = InternArena::new();
    let mut seen: HashSet<(DynVal, DynVal)> = HashSet::new();
    let init = [
        u64::from(a.empty_seq().raw()),
        u64::from(a.empty_set().raw()),
    ];
    let key = |st: State| {
        (
            a.decode(Handle::from_raw(st[0] as u32)),
            a.decode(Handle::from_raw(st[1] as u32)),
        )
    };
    seen.insert(key(init));
    let mut frontier = vec![init];
    while let Some(st) = frontier.pop() {
        for succ in successors(&a, st) {
            if seen.insert(key(succ)) {
                frontier.push(succ);
            }
        }
    }
    assert_eq!(seen.len(), one.distinct);
}
