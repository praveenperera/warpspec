//! The emitted PTX, run on the host simulator, against `warpspec_lir::interp`: the
//! differential fuzz cases of warpspec-lir (`lir/tests/diff_fuzz`), and packed models
//! compiled through recorded startup and verified LIR. Check each entry point on reachable
//! states and on those states with random bits flipped, then whole searches through the real
//! kernels, with the exact visited table and with the compact set; [`trace_sim`] runs the
//! pruned checks, the counterexample kernels and simulation. `WARPSPEC_PTX_MODELS` adds
//! external verified GPU wire modules separated as PATH is

use std::cell::RefCell;
use std::collections::HashSet;
use std::path::PathBuf;

use warpspec_gen::pipeline::DeclineReason;
use warpspec_lir::CheckCoverage;
use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::{Int, Module};
use warpspec_lir::{GpuModule, ProbeModule, Purpose, VerdictReady, Verified, verify};

use crate::Target;
use crate::isa::{Body, Class, Function, Inst, It, Kind, Module as Ptx, Reg, Src};
use crate::kernels::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_TABLE_FULL, abi,
};
use crate::lower::layout::reg_bits;
use crate::lower::{DataSet, ModuleCx, Val, translate};
use crate::test_support::{Machine, Stop};
use crate::wide;

// shared with warpspec-lir's differential tests, which use only part of each
#[allow(dead_code)]
#[path = "../../lir/tests/diff_fuzz/case.rs"]
mod case;
#[allow(dead_code)]
#[path = "../../lir/tests/diff_fuzz/curated.rs"]
mod curated;
#[allow(dead_code)]
#[path = "../../lir/tests/diff_fuzz/random.rs"]
mod random;

#[path = "../../gen/tests/support/each.rs"]
mod each;

/// `m` as the GPU emitters take it
fn gpu<P: Purpose>(m: &Verified<P>) -> GpuModule<P> {
    GpuModule::try_from(m.clone()).expect("a GPU module")
}

/// The probe `m`, which keeps its pruned checks, as a verdict's emitters take it
fn verdict(m: &ProbeModule) -> GpuModule<VerdictReady> {
    gpu(&verify(m.clone().into_module()).expect("a verdict module"))
}

#[path = "../tests/support/packed.rs"]
mod packed;

fn model(name: &str) -> warpspec_lir::VerifiedModule {
    packed::recorded(name)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .0
}

fn models() -> Vec<(String, ProbeModule)> {
    packed::corpus_probes().to_vec()
}

/// An LIR interpreter sized for deeply unrolled models (such as `Hanoi`'s `Bits!And`) on the
/// test thread's 2 MiB stack
fn interp(m: &Module) -> Interp<'_> {
    Interp::new(m)
        .expect("an interpreter")
        .with_stack_budget(1 << 20)
}

/// The kernels `emit` builds, optimizer included, as instructions the simulator runs; the
/// tests compare them with the interpreter of the unoptimized module
fn ptx<P: Purpose>(m: &Verified<P>) -> Ptx {
    crate::kernels::module(&gpu(m), Target::new(89).expect("sm_89")).expect("the kernels")
}

/// The codes of a pruned successor its slot cut short and of a failed property, 0 where `meta`
/// has no checks on pruned states
fn pruned_flags(meta: &warpspec_lir::ir::Meta) -> (u32, u32) {
    (meta.checks.pruned_codes()).map_or((0, 0), |codes| (codes.truncated, codes.property))
}

fn lowered_pruned_checks() -> CheckCoverage {
    CheckCoverage::Complete(warpspec_lir::PrunedChecks::Lowered(
        warpspec_lir::PrunedCodes::canonical(Vec::new()),
    ))
}

fn state(s: &[u64]) -> Value {
    Value::Array(
        s.iter()
            .map(|&w| Value::Int(Int::U64, i128::from(w)))
            .collect(),
    )
}

fn words(v: &Value) -> Vec<u64> {
    let Value::Array(ws) = v else {
        panic!("a state: {v:?}")
    };
    ws.iter()
        .map(|w| w.bits().expect("a word") as u64)
        .collect()
}

fn scalar(v: &Value) -> u64 {
    v.bits().expect("a scalar") as u64
}

mod trace_sim;
mod trap_parity;

/// One sink event recorded by [`Rec`] in emission order, paired with `Rec::generated`
#[derive(Clone, Copy)]
enum RecEvent {
    Emit,
    Pruned,
    Overflow { at_gen: u64 },
}

/// What `successors` reports, as the interpreter runs it
#[derive(Default)]
struct Rec {
    generated: u64,
    overflow: bool,
    emitted: Vec<Vec<u64>>,
    /// The codes of the failed checks on pruned successors, which only a module lowered with
    /// those checks reports
    pruned: Vec<u32>,
    /// Each pruned check code paired with how many kept successors were emitted before it
    pruned_at: Vec<(usize, u32)>,
    /// All events in emission order
    events: Vec<RecEvent>,
}

impl interp::Sink for Rec {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn overflow(&mut self) {
        self.overflow = true;
        self.events.push(RecEvent::Overflow {
            at_gen: self.generated,
        });
    }
    fn emit(&mut self, s: Value) {
        self.emitted.push(words(&s));
        self.events.push(RecEvent::Emit);
    }

    fn pruned(&mut self, code: u32) {
        self.pruned_at.push((self.emitted.len(), code));
        self.pruned.push(code);
        self.events.push(RecEvent::Pruned);
    }
}

/// A call's result: a value, or a panic of a release build
fn interp_call(it: &Interp, f: &str, s: &[u64], sink: Option<&mut Rec>) -> Option<Value> {
    let sink = sink.map(|r| r as &mut dyn interp::Sink);
    match it.call(f, &mut [state(s)], sink) {
        Ok(v) => Some(v),
        Err(interp::Error::Panic(_)) => None,
        Err(e) => panic!("{f}: {e}"),
    }
}

fn sim<T>(r: Result<T, Stop>) -> Option<T> {
    match r {
        Ok(v) => Some(v),
        Err(Stop::Trap) => None,
        Err(e) => panic!("the simulator stopped: {e:?}"),
    }
}

/// A small deterministic generator, so a failure reproduces
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Up to `n` states reachable from Init, breadth first, then each with a random bit flipped
fn sample(m: &Module, it: &Interp, n: usize) -> Vec<Vec<u64>> {
    let w = m.meta.words as usize;
    let mut seen = HashSet::new();
    let mut queue: std::collections::VecDeque<Vec<u64>> =
        m.meta.init.chunks(w).map(<[u64]>::to_vec).collect();
    let mut out = Vec::new();
    while let Some(s) = queue.pop_front() {
        if out.len() >= n {
            break;
        }
        if !seen.insert(s.clone()) {
            continue;
        }
        let mut rec = Rec::default();
        if interp_call(it, "successors", &s, Some(&mut rec)).is_some() {
            queue.extend(rec.emitted);
        }
        out.push(s);
    }
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let flipped: Vec<Vec<u64>> = out
        .iter()
        .map(|s| {
            let mut t = s.clone();
            let bit = rng.next() % (64 * w as u64);
            t[(bit / 64) as usize] ^= 1 << (bit % 64);
            t
        })
        .collect();
    out.extend(flipped);
    out
}

/// What one state gives under one build: fingerprint, invariant code, and from `successors`
/// the counters a level kernel flushes and the states it emitted
#[derive(Debug, PartialEq, Eq)]
struct Outcome {
    fingerprint: Option<u64>,
    invariants: Option<u64>,
    successors: Option<([u64; 5], Vec<Vec<u64>>)>,
}

/// Synthetic fingerprints and invariant codes for the `k`th emit of a state on a 4-slot table
/// with a 2-slot frontier, so `ws_expand`'s inlined emit path exercises new states, duplicates,
/// invariant failure folding (including high-bit eval errors), frontier overflow, table full,
/// and skipping probes once the table fills
const OUTCOME_TABLE_CAP: u64 = 4;
const OUTCOME_NEXT_CAP: u64 = 2;

fn made_up_fp(k: u64) -> u64 {
    match k {
        0 | 1 => 1,
        _ => k,
    }
}

fn made_up_inv(added_idx: u64) -> u64 {
    [0, 1 << 30 | 2, 5, 3][(added_idx % 4) as usize]
}

fn interp_outcome(m: &Module, it: &Interp, s: &[u64]) -> Outcome {
    let mut rec = Rec::default();
    let successors = interp_call(it, "successors", s, Some(&mut rec)).map(|n| {
        let mut st = [rec.generated, rec.emitted.len() as u64, 0, 0, 0];
        let mut inv = 0;
        let mut table = HashSet::new();
        let mut next_len = 0u64;
        // the kernel counts every emit, but skips probing once the table is full
        let mut emitted = Vec::new();
        for (k, t) in rec.emitted.into_iter().enumerate() {
            if st[3] & ERR_TABLE_FULL != 0 {
                break;
            }
            emitted.push(t);
            let fp = made_up_fp(k as u64);
            if table.contains(&fp) {
                continue;
            }
            if table.len() as u64 >= OUTCOME_TABLE_CAP {
                st[3] |= ERR_TABLE_FULL;
                continue;
            }
            table.insert(fp);
            let code = made_up_inv(st[2]);
            st[2] += 1;
            if code != 0 {
                st[3] |= ERR_INVARIANT;
                inv = if inv == 0 { code } else { inv.min(code) };
            }
            if next_len >= OUTCOME_NEXT_CAP {
                st[3] |= ERR_FRONTIER_FULL;
            }
            next_len += 1;
        }
        if rec.overflow {
            st[3] |= ERR_ENCODING;
        }
        if scalar(&n) == 0 && m.meta.check_deadlock {
            st[3] |= ERR_DEADLOCK;
        }
        if inv != 0 {
            st[4] = 0xffff_ffff - inv;
        }
        (st, emitted)
    });
    Outcome {
        fingerprint: interp_call(it, "fingerprint", s, None).map(|v| scalar(&v)),
        invariants: interp_call(it, "invariants_hold", s, None).map(|v| scalar(&v)),
        successors,
    }
}

fn ptx_outcome(p: &Ptx, w: u64, flags: u64, s: &[u64]) -> Outcome {
    let emitted = RefCell::new(Vec::new());
    let checked = std::cell::Cell::new(0u64);
    let mut mc = Machine::new(p);
    let fingerprint = sim(mc.call("ws_fingerprint", s)).map(|v| v.expect("a value"));
    let invariants = sim(mc.call("ws_invariants", s)).map(|v| v.expect("a value"));
    mc.hook(
        crate::kernels::FINGERPRINT_FN,
        Box::new(|_, args| {
            let mut e = emitted.borrow_mut();
            let k = e.len() as u64;
            e.push(args.to_vec());
            made_up_fp(k)
        }),
    );
    mc.hook(
        crate::kernels::INVARIANTS_FN,
        Box::new(|_, _| {
            let n = checked.get();
            checked.set(n + 1);
            made_up_inv(n)
        }),
    );
    let cur = mc.mem.buffer(w);
    mc.mem.write_words(cur, s);
    let (next, next_len, table, stats) = (
        mc.mem.buffer(OUTCOME_NEXT_CAP * w),
        mc.mem.buffer(1),
        mc.mem.buffer(OUTCOME_TABLE_CAP),
        mc.mem.buffer(5),
    );
    let ran = sim(mc.launch(
        "ws_expand",
        &[
            cur,
            1,
            next,
            next_len,
            OUTCOME_NEXT_CAP,
            table,
            OUTCOME_TABLE_CAP,
            stats,
            0,
            flags,
        ],
        1,
    ));
    let successors = ran.map(|()| {
        let st: [u64; 5] = mc.mem.words(stats, 5).try_into().expect("5 words");
        (st, emitted.take())
    });
    Outcome {
        fingerprint,
        invariants,
        successors,
    }
}

#[test]
fn entry_points_match_the_interpreter() {
    let mut failed = Vec::new();
    let mut checked = 0;
    for (name, m) in models() {
        let it = interp(&m);
        let p = ptx(&m);
        for s in sample(&m, &it, 60) {
            let (want, got) = (
                interp_outcome(&m, &it, &s),
                ptx_outcome(
                    &p,
                    m.meta.words,
                    u64::from(m.meta.check_deadlock) * abi::FLAG_DEADLOCK,
                    &s,
                ),
            );
            checked += 1;
            if want != got {
                failed.push(format!(
                    "{name} {s:x?}:\n  interp {want:?}\n  ptx    {got:?}"
                ));
                break;
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(checked > 3000, "{checked} states");
}

/// The counters after a launch: stats words, then the next frontier
type Level = ([u64; 5], Vec<u64>);

/// A search as the kernels run it, on the interpreter: the level table and its counters as
/// the expand kernel keeps them, level by level, until a level reports an error, a panic stops
/// it (`None`), the frontier empties or `limit` states are found
fn interp_search(m: &Module, it: &Interp, limit: u64, deadlock: bool) -> Vec<Option<Level>> {
    let w = m.meta.words as usize;
    let mut table = HashSet::new();
    let mut st = [0u64; 5];
    // shared by the emit closure and the pruned checks, which fold into it alike
    let inv = std::cell::Cell::new(0u64);
    let mut levels = Vec::new();
    let mut cur: Vec<Vec<u64>> = m.meta.init.chunks(w).map(<[u64]>::to_vec).collect();
    let mut seeding = true;
    loop {
        let mut next = Vec::new();
        let mut panicked = false;
        let mut emit = |t: Vec<u64>, st: &mut [u64; 5], next: &mut Vec<u64>| -> bool {
            st[1] += 1;
            let Some(fp) = interp_call(it, "fingerprint", &t, None) else {
                return false;
            };
            if !table.insert(scalar(&fp)) {
                return true;
            }
            st[2] += 1;
            let Some(c) = interp_call(it, "invariants_hold", &t, None) else {
                return false;
            };
            let c = scalar(&c);
            if c != 0 {
                st[3] |= ERR_INVARIANT;
                inv.set(if inv.get() == 0 { c } else { inv.get().min(c) });
            }
            next.extend(t);
            true
        };
        'states: for s in &cur {
            if seeding {
                if !emit(s.clone(), &mut st, &mut next) {
                    panicked = true;
                    break;
                }
                continue;
            }
            let mut rec = Rec::default();
            let Some(n) = interp_call(it, "successors", s, Some(&mut rec)) else {
                panicked = true;
                break;
            };
            st[0] += rec.generated;
            if rec.overflow {
                st[3] |= ERR_ENCODING;
            }
            // a pruned successor's failure, as host/src/generated.rs PrunedFail folds it
            let (trunc, prop) = pruned_flags(&m.meta);
            for c in rec.pruned {
                if trunc != 0 && c == trunc {
                    st[3] |= ERR_ENCODING;
                } else if c & prop == 0 {
                    st[3] |= ERR_INVARIANT;
                    let c = u64::from(c);
                    inv.set(if inv.get() == 0 { c } else { inv.get().min(c) });
                }
            }
            if scalar(&n) == 0 && deadlock {
                st[3] |= ERR_DEADLOCK;
            }
            for t in rec.emitted {
                if !emit(t, &mut st, &mut next) {
                    panicked = true;
                    break 'states;
                }
            }
        }
        if panicked {
            levels.push(None);
            return levels;
        }
        seeding = false;
        if inv.get() != 0 {
            st[4] = 0xffff_ffff - inv.get();
        }
        levels.push(Some((st, next.clone())));
        if st[3] != 0 || next.is_empty() || table.len() as u64 >= limit {
            return levels;
        }
        cur = next.chunks(w).map(<[u64]>::to_vec).collect();
    }
}

/// The same search through the PTX kernels on the simulator, each level on at most
/// `threads` threads, which then loop over the level grid-stride
fn ptx_search(m: &Module, p: &Ptx, limit: u64, flags: u64, threads: u64) -> Vec<Option<Level>> {
    ptx_search_in(m, p, limit, flags, threads, 8 * limit).0
}

/// [`ptx_search`] on a table of `slots` words, a fingerprint table's slots or under
/// `FLAG_DENSE` the bitmap's u64 words, with the table's words once it stops
fn ptx_search_in(
    m: &Module,
    p: &Ptx,
    limit: u64,
    flags: u64,
    threads: u64,
    slots: u64,
) -> (Vec<Option<Level>>, Vec<u64>) {
    let w = m.meta.words;
    let frontier = 4 * limit;
    let mut mc = Machine::new(p);
    let cur = mc.mem.buffer(frontier * w);
    let next = mc.mem.buffer(frontier * w);
    let (next_len, table, stats) = (mc.mem.buffer(1), mc.mem.buffer(slots), mc.mem.buffer(5));
    let init = &m.meta.init;
    let mut n = init.len() as u64 / w;
    mc.mem.write_words(cur, init);
    let mut kernel = "ws_seed";
    let mut levels = Vec::new();
    loop {
        mc.mem.zero(next_len, 1);
        let ran = mc.launch(
            kernel,
            &[
                cur, n, next, next_len, frontier, table, slots, stats, 0, flags,
            ],
            n.min(threads).max(1),
        );
        if sim(ran).is_none() {
            levels.push(None);
            return (levels, mc.mem.words(table, slots));
        }
        kernel = "ws_expand";
        let st: [u64; 5] = mc.mem.words(stats, 5).try_into().expect("5 words");
        n = mc.mem.words(next_len, 1)[0];
        assert!(n <= frontier, "frontier overflow");
        let states = mc.mem.words(next, n * w);
        levels.push(Some((st, states.clone())));
        let distinct = st[2];
        if st[3] != 0 || n == 0 || distinct >= limit {
            return (levels, mc.mem.words(table, slots));
        }
        mc.mem.write_words(cur, &states);
    }
}

/// The compact-set search (--compact) through the PTX kernels, invariants checked by
/// `ws_check` after the filter: each level's states after the filter, then the distinct count,
/// or the reason it stopped
fn ptx_compact_search(m: &Module, p: &Ptx, limit: u64, nb: u64) -> (Vec<Vec<u64>>, u64) {
    let w = m.meta.words;
    let (frontier, slots) = (4 * limit, 8 * limit);
    let mut mc = Machine::new(p);
    let set = mc.mem.buffer(nb * 8);
    let cur = mc.mem.buffer(frontier * w);
    let cand = mc.mem.buffer(frontier * w);
    let next = mc.mem.buffer(frontier * w);
    let (cand_len, next_len, table) = (mc.mem.buffer(1), mc.mem.buffer(1), mc.mem.buffer(slots));
    let (stats, fstats) = (mc.mem.buffer(5), mc.mem.buffer(4));
    let init = &m.meta.init;
    let n_init = init.len() as u64 / w;
    mc.mem.write_words(cur, init);
    let defer = abi::FLAG_DEFER_INV;
    let level = [
        cur, n_init, cand, cand_len, frontier, table, slots, stats, 0, defer,
    ];
    sim(mc.launch("ws_seed", &level, n_init)).expect("the seed runs");
    let mut levels = Vec::new();
    loop {
        let st = mc.mem.words(stats, 5);
        assert_eq!(st[3], 0, "an error in a level the exact search passed");
        let n_cand = mc.mem.words(cand_len, 1)[0];
        mc.mem.zero(next_len, 1);
        let filter = [cand, n_cand, next, next_len, frontier, set, nb, fstats];
        sim(mc.launch("ws_filter", &filter, n_cand)).expect("the filter runs");
        let n_next = mc.mem.words(next_len, 1)[0];
        let f = mc.mem.words(fstats, 4);
        assert_eq!(f[3], 0, "the filter's error bits");
        sim(mc.launch("ws_check", &[next, n_next, stats], n_next)).expect("the check runs");
        let st = mc.mem.words(stats, 5);
        assert_eq!(
            st[3], 0,
            "an invariant failed in a level the exact search passed"
        );
        sim(mc.launch("ws_vinsert", &[next, n_next, set, nb, fstats], n_next))
            .expect("the insert runs");
        let f = mc.mem.words(fstats, 4);
        assert_eq!((f[0], f[3]), (0, 0), "the compact set lost a state");
        let states = mc.mem.words(next, n_next * w);
        levels.push(states.clone());
        if n_next == 0 || f[2] >= limit {
            return (levels, f[2]);
        }
        mc.mem.zero(table, slots);
        mc.mem.zero(cand_len, 1);
        mc.mem.write_words(cur, &states);
        let level = [
            cur, n_next, cand, cand_len, frontier, table, slots, stats, 0, defer,
        ];
        sim(mc.launch("ws_expand", &level, n_next)).expect("the expand runs");
    }
}

#[test]
fn searches_match_the_interpreter() {
    const LIMIT: u64 = 400;
    let mut failed = Vec::new();
    let mut compared = 0;
    for (name, m) in models() {
        let it = interp(&m);
        let p = ptx(&m);
        let dl = m.meta.check_deadlock;
        let want = interp_search(&m, &it, LIMIT, dl);
        let got = ptx_search(&m, &p, LIMIT, u64::from(dl) * abi::FLAG_DEADLOCK, u64::MAX);
        if want != got {
            let at = want.iter().zip(&got).position(|(a, b)| a != b);
            failed.push(format!(
                "{name}: levels {} vs {}, first difference at {at:?}: {:?} vs {:?}",
                want.len(),
                got.len(),
                at.map(|i| &want[i]),
                at.map(|i| &got[i]),
            ));
            continue;
        }
        compared += 1;

        // a search with no error and no panic runs the compact set the same way
        let clean = want
            .iter()
            .all(|l| matches!(l, Some((st, _)) if st[3] == 0));
        if clean && want.len() > 1 {
            let (levels, distinct) = ptx_compact_search(&m, &p, LIMIT, 256);
            let exact: Vec<Vec<u64>> = want.iter().map(|l| l.clone().expect("a level").1).collect();
            let found = want.last().expect("a level").as_ref().expect("a level").0[2];
            if levels != exact || distinct != found {
                failed.push(format!(
                    "{name}: compact search found {distinct} in {} levels, exact {found} in {}",
                    levels.len(),
                    exact.len()
                ));
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(compared >= 30, "{compared} models");
}

/// Validates a model's declared `dense_key_bits` against `max_key` and returns the bitmap
/// width to simulate, or `None` when the width exceeds the host simulator's 20-bit cap.
/// Rejects an explicitly declared width (`declared > 0`) that cannot hold `max_key`
fn dense_bitmap_bits(declared: u32, max_key: u64) -> Result<Option<u32>, String> {
    const MAX_SIM_BITS: u32 = 20;
    if declared != 0 {
        if declared > 64 || (declared < 64 && max_key >= (1u64 << declared)) {
            return Err(format!(
                "declared dense_key_bits={declared} cannot hold reachable key {max_key:#x}"
            ));
        }
        return Ok((declared <= MAX_SIM_BITS).then_some(declared));
    }
    let bits = (64 - max_key.leading_zeros()).max(1);
    Ok((bits <= MAX_SIM_BITS).then_some(bits))
}

#[test]
fn dense_bitmap_bits_rejects_narrow_declared_width() {
    assert!(dense_bitmap_bits(4, 16).is_err());
    assert_eq!(dense_bitmap_bits(4, 15), Ok(Some(4)));
    assert!(dense_bitmap_bits(24, 1u64 << 24).is_err());
    assert_eq!(dense_bitmap_bits(24, 100), Ok(None));
    assert!(dense_bitmap_bits(65, 0).is_err());
    assert_eq!(dense_bitmap_bits(64, u64::MAX), Ok(None));
    assert_eq!(dense_bitmap_bits(0, 0), Ok(Some(1)));
    assert_eq!(dense_bitmap_bits(0, 15), Ok(Some(4)));
    assert_eq!(dense_bitmap_bits(0, 1u64 << 20), Ok(None));
}

/// Every one-word model without VIEW or SYMMETRY searched with `FLAG_DENSE` sets bits in a
/// bitmap sized to its reachable keys in place of probing a fingerprint table, and must find
/// the interpreter's levels state for state: the same counts, frontiers and errors. A bitmap
/// one word long holds only keys below 64, so a search that reaches a larger key stops with
/// `ERR_TABLE_FULL` instead of setting a bit that belongs to another state
#[test]
fn dense_searches_match_the_interpreter_and_a_short_bitmap_fills() {
    const LIMIT: u64 = 400;
    let mut failed = Vec::new();
    let (mut compared, mut filled) = (0, 0);
    for (name, m) in models() {
        if m.meta.words != 1 || m.meta.view || m.meta.symmetry {
            continue;
        }
        let it = interp(&m);
        let dl = m.meta.check_deadlock;
        let want = interp_search(&m, &it, LIMIT, dl);
        let mut keys: Vec<u64> = m.meta.init.clone();
        keys.extend(
            want.iter()
                .flatten()
                .flat_map(|(_, states)| states.iter().copied()),
        );
        // the simulator zeroes the bitmap word by word, so keep to widths it zeroes quickly
        let max_key = keys.iter().copied().max().unwrap_or(0);
        let bits = match dense_bitmap_bits(m.meta.dense_key_bits, max_key) {
            Ok(Some(bits)) => bits,
            Ok(None) => continue,
            Err(msg) => {
                failed.push(format!("{name}: {msg}"));
                continue;
            }
        };
        let distinct = want
            .last()
            .and_then(Option::as_ref)
            .map_or(0, |(st, _)| st[2]);
        let unique: HashSet<u64> = keys.iter().copied().collect();
        if distinct == 0 || unique.len() as u64 != distinct {
            continue;
        }
        let p = ptx(&m);
        let flags = (u64::from(dl) * abi::FLAG_DEADLOCK) | abi::FLAG_DENSE;
        let words = (1u64 << bits).div_ceil(64);
        let (got, bitmap) = ptx_search_in(&m, &p, LIMIT, flags, u64::MAX, words);
        if want != got {
            let at = want.iter().zip(&got).position(|(a, b)| a != b);
            failed.push(format!(
                "{name}: dense levels {} vs {}, first difference at {at:?}: {:?} vs {:?}",
                want.len(),
                got.len(),
                at.map(|i| &want[i]),
                at.map(|i| &got[i]),
            ));
            continue;
        }
        // the bitmap holds a bit at each state's own word, and nothing else
        let set = |k: u64| bitmap[(k >> 6) as usize] >> (k & 63) & 1 == 1;
        let ones: u64 = bitmap.iter().map(|w| u64::from(w.count_ones())).sum();
        if !keys.iter().all(|&k| set(k)) || ones != distinct {
            failed.push(format!(
                "{name}: {ones} bits set for {distinct} distinct states"
            ));
            continue;
        }
        compared += 1;
        let reaches_past_64 = want
            .iter()
            .flatten()
            .any(|(_, states)| states.iter().any(|&k| k >= 64));
        let init_below_64 = m.meta.init.iter().all(|&k| k < 64);
        if reaches_past_64 && init_below_64 {
            let (short, _) = ptx_search_in(&m, &p, LIMIT, flags, u64::MAX, 1);
            let last = short.last().and_then(Option::as_ref).map(|(st, _)| st[3]);
            if last.is_none_or(|e| e & ERR_TABLE_FULL == 0) {
                failed.push(format!("{name}: a one-word bitmap ended with {last:?}"));
            } else {
                filled += 1;
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(compared >= 10, "{compared} dense models");
    assert!(filled >= 1, "no model filled a one-word bitmap");
}

/// The totals of a finished search: stats words, depth and widest level
type Totals = ([u64; 5], u64, u64);

/// What the level-by-level search found, when it ran to its end clean before `limit`
fn finished_clean(levels: &[Option<Level>], w: u64, limit: u64) -> Option<Totals> {
    let mut depth = 0;
    let mut widest = 0;
    for l in levels {
        let (st, next) = l.as_ref()?;
        if st[3] != 0 {
            return None;
        }
        let n = next.len() as u64 / w;
        if n > 0 {
            depth += 1;
            widest = widest.max(n);
        }
    }
    let (st, next) = levels.last()?.as_ref()?;
    (next.is_empty() && st[2] < limit).then_some((*st, depth, widest))
}

/// The batched search as warpspec-cuda's host drives it, on the simulator: levels queued
/// `batch` at a time, each an expand that reads its size from the control words and a
/// `ws_step`, every expand on 3 threads; between batches a table that paused the search (at
/// `grow_at(slots)` states) or filled mid-level doubles through `ws_rehash`, and a filled
/// level runs again from its snapshot. The totals and how many times the table grew
fn ptx_batched_search(
    m: &Module,
    p: &Ptx,
    limit: u64,
    start_slots: u64,
    grow_at: impl Fn(u64) -> u64,
) -> (Totals, u32) {
    const BATCH: u64 = 4;
    let w = m.meta.words;
    let frontier = 4 * limit;
    let mut mc = Machine::new(p);
    let front = [mc.mem.buffer(frontier * w), mc.mem.buffer(frontier * w)];
    let (next_len, stats) = (mc.mem.buffer(1), mc.mem.buffer(5));
    let ctl = mc.mem.buffer(abi::CTL_WORDS as u64);
    let mut slots = start_slots;
    let mut table = mc.mem.buffer(slots);
    let init = &m.meta.init;
    let n_init = init.len() as u64 / w;
    mc.mem.write_words(front[0], init);
    let mut level = 0u64;
    let mut grows = 0;
    loop {
        for _ in 0..BATCH {
            let (cur, next) = (
                front[(level % 2) as usize],
                front[((level + 1) % 2) as usize],
            );
            let (kernel, n, c, threads) = if level == 0 {
                ("ws_seed", n_init, 0, n_init)
            } else {
                ("ws_expand", 0, ctl, 3)
            };
            let args = [cur, n, next, next_len, frontier, table, slots, stats, c, 0];
            sim(mc.launch(kernel, &args, threads)).expect("the level runs");
            let step = [next_len, stats, ctl, grow_at(slots), u64::MAX];
            sim(mc.launch("ws_step", &step, 1)).expect("the step runs");
            level += 1;
        }
        let c = mc.mem.words(ctl, abi::CTL_WORDS as u64);
        if c[abi::CTL_STOPPED] == 0 {
            continue;
        }
        let st = mc.mem.words(stats, 5);
        let paused = c[abi::CTL_STOPPED] == abi::STOP_PAUSE;
        let refill = st[3] == ERR_TABLE_FULL;
        if !(paused || refill) {
            assert_eq!(st[3], 0, "a clean search stopped on an error");
            let st: [u64; 5] = st.try_into().expect("5 words");
            return ((st, c[abi::CTL_DEPTH], c[abi::CTL_WIDEST]), grows);
        }
        let grown = mc.mem.buffer(2 * slots);
        let moved = mc.mem.buffer(4);
        let args = [table, slots, grown, 2 * slots, moved];
        sim(mc.launch("ws_rehash", &args, 5)).expect("the rehash runs");
        assert_eq!(mc.mem.words(moved, 4), [st[2], 0, 0, 0], "the rehash");
        (table, slots) = (grown, 2 * slots);
        grows += 1;
        if refill {
            let snap = &c[abi::CTL_SNAP..abi::CTL_SNAP + 2];
            mc.mem.write_words(stats, snap);
            mc.mem.write_words(stats + 24, &[0]);
        }
        mc.mem.write_words(ctl + 8 * abi::CTL_STOPPED as u64, &[0]);
        level = c[abi::CTL_DEPTH];
    }
}

/// Levels queued with no host round trip, sized by `ws_step`, find what the level-by-level
/// search finds, with a table that grows from 4 slots both before a level, once half full,
/// and after a level that filled it, which then runs again
#[test]
fn batched_searches_grow_the_table_and_match_the_interpreter() {
    const LIMIT: u64 = 300;
    let mut compared = 0;
    for (name, m) in models() {
        let it = interp(&m);
        let Some(want) = finished_clean(&interp_search(&m, &it, LIMIT, false), m.meta.words, LIMIT)
        else {
            continue;
        };
        let p = ptx(&m);
        let (got, grows) = ptx_batched_search(&m, &p, LIMIT, 4, |slots| slots / 2);
        assert_eq!(got, want, "{name}: paused growth");
        assert!(want.0[2] <= 2 || grows > 0, "{name}: the table never grew");
        let (got, _) = ptx_batched_search(&m, &p, LIMIT, 4, |_| u64::MAX);
        assert_eq!(got, want, "{name}: refilled levels");
        compared += 1;
    }
    assert!(compared >= 10, "{compared} models");
}

/// `p_flags` decides deadlock at run time, the same kernels reporting one with
/// FLAG_DEADLOCK and none without it, and an expand on fewer threads than its level covers
/// every state grid-stride
#[test]
fn deadlock_is_a_runtime_flag_and_levels_loop_grid_stride() {
    // the frontier, 4 * LIMIT states, holds every model's Init
    const LIMIT: u64 = 300;
    let (mut dead, mut compared) = (0, 0);
    for (name, m) in models() {
        let it = interp(&m);
        let p = ptx(&m);
        for deadlock in [false, true] {
            let want = interp_search(&m, &it, LIMIT, deadlock);
            let flags = if deadlock { abi::FLAG_DEADLOCK } else { 0 };
            // three threads take a level's states in another order than one at a time, and
            // under SYMMETRY the order picks which member of an orbit a level keeps
            let sorted = |ls: Vec<Option<Level>>| {
                let w = m.meta.words as usize;
                ls.into_iter()
                    .map(|l| {
                        l.map(|(st, next)| {
                            if m.meta.needs_ordered_representatives() {
                                return (st, vec![next.len() as u64]);
                            }
                            let mut states: Vec<&[u64]> = next.chunks(w).collect();
                            states.sort_unstable();
                            (st, states.concat())
                        })
                    })
                    .collect::<Vec<_>>()
            };
            let (got, exp) = (
                sorted(ptx_search(&m, &p, LIMIT, flags, 3)),
                sorted(want.clone()),
            );
            let at = got.iter().zip(&exp).position(|(a, b)| a != b);
            assert!(
                got == exp,
                "{name}: deadlock {deadlock}: {} vs {} levels, first difference at {at:?}: {:?} vs {:?}",
                got.len(),
                exp.len(),
                at.map(|i| got[i].as_ref().map(|l| l.0)),
                at.map(|i| exp[i].as_ref().map(|l| l.0)),
            );
            let last = want.last().and_then(|l| l.as_ref()).map(|(st, _)| st[3]);
            if deadlock && last.is_some_and(|e| e & ERR_DEADLOCK != 0) {
                dead += 1;
                let off = interp_search(&m, &it, LIMIT, false);
                assert!(
                    off.iter()
                        .flatten()
                        .all(|(st, _)| st[3] & ERR_DEADLOCK == 0),
                    "{name}: a deadlock without the flag"
                );
            }
        }
        compared += 1;
    }
    assert!(dead >= 1, "no model deadlocks");
    assert!(compared >= 30, "{compared} models");
}

/// The emitted PTX names `%nctaid.x` for the grid-stride loops and never the cfg's
/// CHECK_DEADLOCK, which the kernels take at run time
#[test]
fn level_kernels_take_their_size_and_deadlock_at_run_time() {
    let (_, m) = models()
        .into_iter()
        .find(|(n, _)| n == "kvs_small")
        .expect("kvs_small");
    let text = crate::emit(&verdict(&m), Target::parse("sm_80").expect("sm_80")).expect("PTX");
    for k in ["ws_seed", "ws_expand", "ws_step", "ws_rehash"] {
        assert!(text.contains(&format!(".entry {k}(")), "{k}");
    }
    assert!(text.contains("%nctaid.x"));
    assert!(text.contains("p_flags") && text.contains("p_ctl"));
}

/// A warp with no state of its level leaves before the warp reduction and the stats atomics:
/// the levels a batch queues after the search stopped, and the warps past a narrow level,
/// touch nothing. The simulator's threads are each lane 0 of their own block, so thread t
/// stands for a warp whose first index is t
#[test]
fn idle_warps_skip_the_stats_atomics() {
    let (_, m) = models()
        .into_iter()
        .find(|(n, _)| n == "kvs_small")
        .expect("kvs_small");
    let p = ptx(&m);
    let w = m.meta.words;
    let frontier = 64u64;
    let mut mc = Machine::new(&p);
    let (cur, next) = (mc.mem.buffer(frontier * w), mc.mem.buffer(frontier * w));
    let (next_len, stats, table) = (mc.mem.buffer(1), mc.mem.buffer(5), mc.mem.buffer(1 << 10));
    let ctl = mc.mem.buffer(abi::CTL_WORDS as u64);
    mc.mem.write_words(cur, &m.meta.init[..w as usize]);
    let mut c = vec![0; abi::CTL_WORDS];
    (c[abi::CTL_STOPPED], c[abi::CTL_N]) = (abi::STOP_DONE, 1);
    mc.mem.write_words(ctl, &c);
    let args = |kernel_ctl| {
        [
            cur,
            frontier,
            next,
            next_len,
            frontier,
            table,
            1 << 10,
            stats,
            kernel_ctl,
            0,
        ]
    };
    for k in ["ws_seed", "ws_expand"] {
        sim(mc.launch(k, &args(ctl), 64)).expect("the level runs");
    }
    sim(mc.launch("ws_rehash", &[table, 0, table, 1 << 10, stats], 64)).expect("the rehash runs");
    assert_eq!(
        mc.atomics, 0,
        "a stopped search's levels and an empty rehash flush nothing"
    );
    assert_eq!(mc.mem.words(stats, 5), [0; 5]);

    // one state on 64 threads: thread 0 inserts it, appends it and flushes its four counters
    let mut seed = args(0);
    seed[1] = 1;
    sim(mc.launch("ws_seed", &seed, 64)).expect("the seed runs");
    let st = mc.mem.words(stats, 5);
    assert_eq!(st[2], 1, "the seed adds its state");
    assert!(
        mc.atomics <= 8,
        "{} atomics from one busy thread",
        mc.atomics
    );
}

#[test]
fn fingerprints_kernel_matches_the_model() {
    let (name, m) = models()
        .into_iter()
        .find(|(n, _)| n == "kvs_small")
        .expect("kvs_small");
    let it = Interp::new(&m).expect("an interpreter");
    let states = sample(&m, &it, 50);
    let w = m.meta.words;
    let flat: Vec<u64> = states.concat();
    let n = states.len() as u64;
    let p = ptx(&m);
    let mut mc = Machine::new(&p);
    let (buf, out) = (mc.mem.buffer(n * w), mc.mem.buffer(n));
    mc.mem.write_words(buf, &flat);
    sim(mc.launch("ws_fingerprints", &[buf, n, out], n)).expect("runs");
    let want: Vec<u64> = states
        .iter()
        .map(|s| scalar(&interp_call(&it, "fingerprint", s, None).expect("a fingerprint")))
        .collect();
    assert_eq!(mc.mem.words(out, n), want, "{name}");
}

#[test]
fn targets_parse_to_the_nearest_known_arch() {
    let t = |a: &str| Target::parse(a).map(|t| (t.sm(), t.ptx_version()));
    assert_eq!(t("sm_89"), Some((89, (7, 8))));
    assert_eq!(t("sm_90a"), Some((90, (7, 8))));
    assert_eq!(t("compute_75"), Some((75, (6, 3))));
    // a GPU newer than every known arch runs the newest PTX
    assert_eq!(t("sm_130"), Some((121, (8, 8))));
    assert_eq!(t("sm_88"), Some((87, (7, 4))));
    assert_eq!(t("sm_61"), None);
    assert_eq!(t("gfx90a"), None);
}

/// A model with 128-bit arithmetic emits PTX whose 128-bit operations go through register
/// pairs and matches the LIR interpreter on search kernels; `variant_msgs` (a sequence of
/// variant records) declines on GPU rather than fabricating a packed layout
#[test]
fn wide_integer_models_emit() {
    assert!(
        matches!(
            packed::recorded("variant_msgs"),
            Err(packed::Refusal::Compiler(
                DeclineReason::InternedHandle { .. }
            ))
        ),
        "variant_msgs requires CPU interned handles on GPU"
    );
    let m = wide_integer_model();
    assert_eq!(m.widest_int(), 128);
    let ptx_text = crate::emit(&gpu(&m), Target::new(89).unwrap()).unwrap();
    assert!(
        ptx_text.contains("shl.b64"),
        "128-bit shifts of both halves"
    );
    let it = interp(&m);
    let p = ptx(&m);
    assert_eq!(
        ptx_search(&m, &p, 32, 0, u64::MAX),
        interp_search(&m, &it, 32, false)
    );
}

/// A model of two words whose fingerprint mixes them as one 128-bit integer
fn wide_integer_model() -> warpspec_lir::VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Int, Pass, Ty},
    };
    let mut raw = warpspec_gen::fixtures::width(2).into_module();
    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let u = Ty::Int(Int::U64);
    let state_ty = Ty::Array(Box::new(u.clone()), 2);
    b.func("fingerprint", u, false, |f| {
        let s = f.param("s", state_ty, Pass::Ref)?;
        let mut b = f.body();
        let lo = s.get().index(V::u64(0))?.cast(Int::U128)?;
        let hi = s.get().index(V::u64(1))?.cast(Int::U128)?;
        let wide = lo
            .bit_or(hi.shift_left(V::u32(64))?)?
            .wrapping_add(V::u128(0x9e37_79b9_7f4a_7c15_0100_0000_01b3))?;
        let mixed = wide
            .clone()
            .shift_left(V::u32(7))?
            .bit_xor(wide.shift_right(V::u32(61))?)?;
        let folded = mixed
            .clone()
            .cast(Int::U64)?
            .bit_xor(mixed.shift_right(V::u32(64))?.cast(Int::U64)?)?;
        b.ret(folded.bit_or(V::u64(1))?)
    })
    .unwrap();
    raw.funcs.retain(|f| f.name != "fingerprint");
    raw.funcs.extend(b.finish().unwrap().funcs);
    verify(raw).expect("verified 128-bit GPU module")
}

/// A device function computing fuzz case `c`'s function of its arguments, a bool result as
/// 0 or 1; a 128-bit argument or result is two registers, the low half first
fn case_function(cx: &ModuleCx, data: &mut DataSet, c: &case::Case) -> Result<Function, String> {
    let f = cx.func(&c.name)?;
    let mut b = Body::default();
    let class = |i: Int| {
        if i.bits() >= 64 {
            Class::B64
        } else {
            Class::B32
        }
    };
    let mut params = Vec::new();
    let mut args = Vec::new();
    for &i in &c.params {
        if i.bits() == 128 {
            let w = wide::var(&mut b);
            params.extend([w.lo, w.hi]);
            args.push(Val::W(w));
        } else {
            let r = b.reg(class(i));
            params.push(r);
            args.push(Val::S(r));
        }
    }
    let rets: Vec<Reg> = match c.ret {
        case::Ret::Int(i) if i.bits() == 128 => vec![b.reg(Class::B64), b.reg(Class::B64)],
        case::Ret::Int(i) => vec![b.reg(class(i))],
        case::Ret::Bool => vec![b.reg(Class::B32)],
    };
    let vals = match (c.ret, translate(cx, data, &mut b, f, args, None)?) {
        (case::Ret::Bool, Val::S(v)) => vec![b.selp(It::U32, 1u64, 0u64, v)],
        (case::Ret::Int(_), Val::S(v)) => vec![v],
        (case::Ret::Int(_), Val::W(w)) => vec![w.lo, w.hi],
        (_, v) => return Err(format!("a result {v:?}")),
    };
    if vals.len() != rets.len() {
        return Err(format!(
            "{} result registers for {}",
            vals.len(),
            rets.len()
        ));
    }
    for (&d, v) in rets.iter().zip(vals) {
        b.push(Inst::Mov { d, a: Src::Reg(v) });
    }
    b.push(Inst::Ret);
    Ok(Function {
        name: c.name.clone(),
        kind: Kind::Func { params, rets },
        body: b,
    })
}

/// `v` of type `i` as the registers that hold it: one, or a 128-bit value's two halves
fn int_regs(i: Int, v: i128) -> Vec<u64> {
    if i.bits() == 128 {
        let u = v as u128;
        vec![u as u64, (u >> 64) as u64]
    } else {
        vec![reg_bits(i, v)]
    }
}

fn env_num(name: &str) -> Option<u64> {
    let v = std::env::var(name).ok()?;
    let v = v.trim();
    let parsed = match v.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => v.parse(),
    };
    Some(parsed.unwrap_or_else(|_| panic!("{name}={v} is not a number")))
}

/// The ptxas of this machine: `WARPSPEC_PTXAS`, /usr/local/cuda/bin/ptxas or on PATH
fn ptxas() -> PathBuf {
    if let Some(p) = std::env::var_os("WARPSPEC_PTXAS") {
        return p.into();
    }
    let cuda = PathBuf::from("/usr/local/cuda/bin/ptxas");
    if cuda.is_file() {
        return cuda;
    }
    match std::process::Command::new("ptxas")
        .arg("--version")
        .output()
    {
        Ok(output) => {
            assert!(
                output.status.success(),
                "ptxas --version failed: {output:?}"
            );
            "ptxas".into()
        }
        Err(e) => panic!("cannot run ptxas: {e}"),
    }
}

/// The fuzz cases of warpspec-lir's differential tests, each row through the PTX on the
/// simulator against the interpreter
#[test]
fn fuzz_cases_match_the_interpreter() {
    let cases = fuzz_cases();
    let wide_cases = cases
        .iter()
        .filter(|c| {
            c.params.iter().any(|i| i.bits() == 128)
                || matches!(c.ret, case::Ret::Int(i) if i.bits()==128)
        })
        .count();
    assert!(wide_cases > 100, "{wide_cases} cases with 128-bit integers");
    let (rows, wide_rows, helpers) = run_cases(&cases);
    assert!(rows > 2000, "{rows} rows");
    assert!(wide_rows > 1000, "{wide_rows} rows with 128-bit integers");
    assert_eq!(helpers, 2, "both division helpers");
}

/// `WARPSPEC_LIR_FUZZ_SEED` and `WARPSPEC_LIR_FUZZ_CASES` pick the random cases, as in
/// warpspec-lir's tests
fn fuzz_cases() -> Vec<case::Case> {
    let seed = env_num("WARPSPEC_LIR_FUZZ_SEED").unwrap_or(0x5eed_1a5e_d1ff_f022);
    let count = env_num("WARPSPEC_LIR_FUZZ_CASES").unwrap_or(300) as usize;
    let mut cases = curated::all();
    cases.extend(random::cases(seed, count, "r", 24));
    cases
}

/// 128-bit integers where the fuzz cases seldom put them: in arrays and tuples kept in local
/// memory and written through an index known only at run time, in constant tables read from
/// global data, as a switch's scrutinee, as leaves of compared aggregates, and reversed
#[test]
fn wide_values_in_memory_match_the_interpreter() {
    let (rows, _, _) = run_cases(&wide_memory_cases());
    assert!(rows >= 300, "{rows} rows");
}

fn wide_memory_cases() -> Vec<case::Case> {
    use case::{boundary, cross};
    let small: Vec<i128> = (0..12).collect();
    let (u, i) = (boundary(Int::U128), boundary(Int::I128));
    let scrutinees = [
        0,
        1,
        2,
        3,
        0xffff_ffff_ffff_ffff_ffff,
        -1,
        1 << 64,
        i128::MAX,
    ];
    vec![
        wm(
            "wm_table",
            wide_cases::table,
            &[Int::U64],
            Int::U128,
            small.iter().map(|&a| vec![a]).collect(),
        ),
        wm(
            "wm_local",
            wide_cases::local,
            &[Int::U64, Int::U128],
            Int::U128,
            cross(&[small.clone(), u.clone()], 200),
        ),
        wm(
            "wm_tuple",
            wide_cases::tuple,
            &[Int::U64, Int::I128],
            Int::I128,
            cross(&[small.clone(), i.clone()], 200),
        ),
        wm(
            "wm_match",
            wide_cases::r#match,
            &[Int::U128],
            Int::U32,
            scrutinees.iter().chain(&u).map(|&v| vec![v]).collect(),
        ),
        wm(
            "wm_cmp",
            wide_cases::cmp,
            &[Int::I128, Int::I128],
            Int::U32,
            cross(&[i.clone(), i], 200),
        ),
        wm(
            "wm_rev",
            wide_cases::rev,
            &[Int::U128],
            Int::U128,
            u.iter().chain(&small).map(|&v| vec![v]).collect(),
        ),
    ]
}

mod wide_cases;
fn wm(
    name: &str,
    build: wide_cases::Build,
    params: &[Int],
    ret: Int,
    rows: Vec<Vec<i128>>,
) -> case::Case {
    case::Case {
        name: name.to_string(),
        src: name.to_owned(),
        program: case::Program::Custom(build),
        params: params.to_vec(),
        ret: case::Ret::Int(ret),
        rows,
    }
}

/// The PTX of `cases`, and the division helpers they needed
fn cases_ptx(m: &Module, cases: &[case::Case]) -> (Ptx, usize) {
    let cx = ModuleCx::new(m).expect("a context");
    let mut data = DataSet::default();
    let mut funcs = Vec::new();
    for c in cases {
        let f = case_function(&cx, &mut data, c).unwrap_or_else(|e| panic!("{}: {e}", c.name));
        funcs.push(f);
    }
    // the division helpers, before the cases that call them
    let mut all = data.functions(&cx).expect("private helpers");
    let helpers = data.helpers.len();
    all.extend(funcs);
    let target = Target::new(89).expect("sm_89");
    let p = Ptx {
        version: target.ptx_version(),
        sm: target.sm(),
        data: data.data,
        funcs: all,
    };
    (p, helpers)
}

/// Runs each row of `cases` through the PTX on the simulator against the interpreter; gives
/// the rows run, those of cases with 128-bit integers, and the division helpers the batch
/// needed
fn run_cases(cases: &[case::Case]) -> (usize, usize, usize) {
    let m = case::module(cases);
    let it = Interp::new(&m).expect("an interpreter");
    let (p, helpers) = cases_ptx(&m, cases);
    let mut mc = Machine::new(&p);
    let (mut failed, mut rows, mut wide_rows) = (Vec::new(), 0, 0);
    for c in cases {
        for row in &c.rows {
            let mut args: Vec<Value> = row
                .iter()
                .zip(&c.params)
                .map(|(&v, &i)| Value::int(i, v))
                .collect();
            let want = match it.call(&c.name, &mut args, None) {
                Ok(v) => Some(v.bits().expect("a scalar") as i128),
                Err(interp::Error::Panic(_)) => None,
                Err(interp::Error::OutOfFuel) => continue,
                Err(e) => panic!("{}: {e}", c.name),
            };
            let want = want.map(|v| match c.ret {
                case::Ret::Int(i) => int_regs(i, v),
                case::Ret::Bool => vec![v as u64],
            });
            let regs: Vec<u64> = row
                .iter()
                .zip(&c.params)
                .flat_map(|(&v, &i)| int_regs(i, v))
                .collect();
            mc.fuel = 1 << 26;
            let got = match mc.call_n(&c.name, &regs) {
                Ok(v) => Some(v),
                Err(Stop::Trap) => None,
                Err(Stop::OutOfFuel) => continue,
                Err(e) => panic!("{}: {e:?}\n{}", c.name, c.src),
            };
            rows += 1;
            if c.params.iter().any(|i| i.bits() == 128)
                || matches!(c.ret, case::Ret::Int(i) if i.bits()==128)
            {
                wide_rows += 1;
            }
            if want != got {
                failed.push(format!(
                    "{} {row:?}: interp {want:x?}, ptx {got:x?}\n{}",
                    c.name, c.src
                ));
            }
        }
    }
    assert!(
        failed.is_empty(),
        "{} mismatches:\n{}",
        failed.len(),
        failed[..failed.len().min(5)].join("\n")
    );
    (rows, wide_rows, helpers)
}

/// The programs the simulator runs in the tests here, which ptxas must take too
#[test]
#[ignore = "needs ptxas: run with --ignored where it is installed"]
fn every_simulated_program_assembles() {
    for (tag, cases) in [
        ("fuzz", fuzz_cases()),
        ("wide-memory", wide_memory_cases()),
        ("wide-arithmetic", wide_cases::arithmetic().0),
        ("guarded_i64_min_div_rem", guarded_division_cases()),
        ("calls", call_cases()),
    ] {
        assembles(&cases_ptx(&case::module(&cases), &cases).0, tag);
    }
    for (tag, p) in trap_parity::programs() {
        assembles(&p, tag);
    }
    assembles(&literal_indices(), "literal-indices");
    assembles(&ptx(&wide_integer_model()), "wide-int-model");
    let target = Target::new(89).unwrap();
    let live_range = crate::live::module(&model("live_range"), target).unwrap();
    assembles(&live_range, "live-range");
    let view = crate::kernels::module(&view_only_model(), target).expect("ptx module");
    assembles(&view, "view-only-ordered");
    let mut live = 0;
    for (name, m) in models() {
        if has_liveness_module(&m) {
            let p = crate::live::module(&m, target).unwrap_or_else(|e| panic!("{name}: {e}"));
            assembles(&p, &format!("live-{name}"));
            live += 1;
        }
    }
    assert!(live >= 15, "{live} liveness modules");
}

/// Assembles `p`'s functions for sm_89 with ptxas
fn assembles(p: &Ptx, tag: &str) {
    let ptxas = ptxas();
    let dir = std::env::temp_dir().join(format!("warpspec-ptx-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch dir");
    let path = dir.join(format!("{tag}.ptx"));
    std::fs::write(&path, p.print()).expect("write the PTX");
    let out = std::process::Command::new(ptxas)
        .args(["--gpu-name", "sm_89", "-c", "-o"])
        .arg(dir.join(format!("{tag}.cubin")))
        .arg(&path)
        .output()
        .expect("run ptxas");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "{tag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Dead writes and short-circuited reads whose indices fold to constants
fn traps() -> warpspec_lir::VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Int, Pass, Ty},
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let ty = Ty::Int(Int::U64);
    for name in [
        "dead_oob",
        "dead_oob_inner",
        "dead_in_bounds",
        "guarded_oob",
        "tabled_oob",
    ] {
        m.func(name, ty.clone(), false, |f| {
            let x = f.param("x", ty.clone(), Pass::Value)?.get();
            let mut b = f.body();
            let i = x
                .clone()
                .bit_and(V::u64(0))?
                .wrapping_add(V::u64(if name == "dead_oob_inner" { 2 } else { 1 }))?;
            let a = b.let_val("a", V::fill(V::u64(0), 1))?;
            match name {
                "guarded_oob" | "tabled_oob" => {
                    let read = a.get().index(i)?.eq(V::u64(0))?;
                    let cond = if name == "guarded_oob" {
                        x.ne(V::u64(0))?.and(read)?
                    } else {
                        read.and(V::bool(false))?
                    };
                    b.ret(cond.cast(Int::U64)?)
                }
                "dead_oob" => {
                    b.assign(a.place().index(i)?, V::u64(42))?;
                    b.ret(V::u64(7))
                }
                _ => {
                    let g = b.let_val("g", V::fill(V::fill(V::u64(0), 2), 1))?;
                    b.assign(g.place().index(V::u64(0))?.index(i)?, x)?;
                    b.ret(V::u64(7))
                }
            }
        })
        .unwrap();
    }
    verify(m.finish().unwrap()).unwrap()
}

/// A store nothing reads at an index out of its array's range still traps once the
/// optimizer has folded the index to a literal, and one in range goes; a read out of range
/// traps where Rust reaches it and nowhere else
#[test]
fn literal_indices_out_of_range_trap_where_reached() {
    let p = literal_indices();
    let mut mc = Machine::new(&p);
    for x in [0, 4, u64::MAX] {
        for name in ["dead_oob", "dead_oob_inner", "tabled_oob"] {
            let r = mc.call(name, &[x]);
            assert!(matches!(r, Err(Stop::Trap)), "{name}({x}): {r:?}");
        }
        assert_eq!(mc.call("dead_in_bounds", &[x]), Ok(Some(7)), "{x}");
        let r = mc.call("guarded_oob", &[x]);
        match x {
            0 => assert_eq!(r, Ok(Some(0)), "guarded_oob(0)"),
            _ => assert!(matches!(r, Err(Stop::Trap)), "guarded_oob({x}): {r:?}"),
        }
    }
}

/// The optimized PTX of [`traps`]
fn literal_indices() -> Ptx {
    let m = warpspec_lir::opt::optimize(&traps());
    let cx = ModuleCx::new(&m).expect("a context");
    let mut data = DataSet::default();
    let names = [
        "dead_oob",
        "dead_oob_inner",
        "dead_in_bounds",
        "guarded_oob",
        "tabled_oob",
    ];
    let funcs = names
        .iter()
        .map(|&name| {
            let c = case::Case {
                name: name.to_string(),
                src: String::new(),
                program: case::Program::Chain(vec![]),
                params: vec![Int::U64],
                ret: case::Ret::Int(Int::U64),
                rows: Vec::new(),
            };
            case_function(&cx, &mut data, &c).unwrap_or_else(|e| panic!("{name}: {e}"))
        })
        .collect();
    let target = Target::new(89).expect("sm_89");
    Ptx {
        version: target.ptx_version(),
        sm: target.sm(),
        data: data.data,
        funcs,
    }
}

/// Every checked-in model whose PROPERTIES need the liveness pass gets its liveness module:
/// the recording kernels and every check's sweeps, each named as the host launches them; a
/// SYMMETRY model is refused, as the pass keeps every state
#[test]
fn every_liveness_module_emits() {
    let target = Target::new(89).expect("sm_89");
    let mut emitted = 0;
    for (name, m) in models() {
        let warpspec_lir::ir::Liveness::Lowered(l) = &m.live else {
            continue;
        };
        if m.meta.checks.needs_pruned_checks() {
            continue;
        }
        if m.meta.symmetry {
            let e =
                crate::emit_live(&verdict(&m), target).expect_err("a SYMMETRY model is refused");
            assert!(e.reason.contains("SYMMETRY"), "{name}: {e}");
            continue;
        }
        if m.meta.view {
            let e = crate::emit_live(&verdict(&m), target).expect_err("a VIEW model is refused");
            assert!(e.reason.contains("VIEW"), "{name}: {e}");
            continue;
        }
        let p = crate::live::module(&m, target).unwrap_or_else(|e| panic!("{name}: {e}"));
        let checks = l.meta().expect("the tables").checks.len();
        let names: HashSet<&str> = p.funcs.iter().map(|f| f.name.as_str()).collect();
        for k in [crate::live::SEED, crate::live::EXPAND, crate::live::RESOLVE] {
            assert!(names.contains(k), "{name}: {k}");
        }
        for c in 0..checks {
            for s in crate::live::Sweep::ALL {
                assert!(names.contains(s.kernel(c).as_str()), "{name}: {s:?}");
            }
        }
        assert!(has_liveness_module(&m), "{name}");
        emitted += 1;
    }
    assert!(emitted >= 15, "{emitted} liveness modules");
}

/// Whether the liveness pass takes `m`, whose properties its kernels then check
fn has_liveness_module(m: &ProbeModule) -> bool {
    matches!(m.live, warpspec_lir::ir::Liveness::Lowered(_))
        && !(m.meta.checks.needs_pruned_checks() || m.meta.symmetry || m.meta.view)
}

/// The inlined emit path checks a new state's invariants unless `FLAG_DEFER_INV` leaves them
/// to `ws_check`, which takes the lowest failed code across its states grid-stride; a probe
/// that fills the table publishes it in the error bits at once, a probe 256 slots long stops
/// once they say the table is full, and an expand thread that finds it full there makes no
/// more emits, its successors still counted
#[test]
fn deferred_invariants_and_a_full_table_stop_the_probes() {
    use crate::kernels::{FINGERPRINT_FN, INVARIANTS_FN};
    use std::cell::Cell;

    // a model whose first initial state has two successors or more
    let (name, m, p) = models()
        .into_iter()
        .find_map(|(name, m)| {
            let w = m.meta.words;
            if m.meta.init.len() < w as usize {
                return None;
            }
            let p = ptx(&m);
            let mut mc = Machine::new(&p);
            let cur = mc.mem.buffer(w);
            mc.mem.write_words(cur, &m.meta.init[..w as usize]);
            let (next, next_len, table, stats) = (
                mc.mem.buffer(64 * w),
                mc.mem.buffer(1),
                mc.mem.buffer(1024),
                mc.mem.buffer(5),
            );
            let args = [cur, 1, next, next_len, 64, table, 1024, stats, 0, 0];
            sim(mc.launch("ws_expand", &args, 1))?;
            let st = mc.mem.words(stats, 5);
            let wide = st[1] >= 2 && st[3] == 0 && mc.mem.words(next_len, 1)[0] >= 2;
            drop(mc);
            wide.then_some((name, m, p))
        })
        .expect("a model with two successors");
    let w = m.meta.words;
    let s = m.meta.init[..w as usize].to_vec();

    // ws_seed on one state, every state failing invariant 3
    let failed = Cell::new(0u64);
    let publish_during_fp = Cell::new(false);
    let mut mc = Machine::new(&p);
    let fp = sim(mc.call(FINGERPRINT_FN, &s))
        .flatten()
        .expect("a fingerprint");
    const CAP: u64 = 1024;
    let (cur, table, next, next_len, stats) = (
        mc.mem.buffer(w),
        mc.mem.buffer(CAP),
        mc.mem.buffer(4 * w),
        mc.mem.buffer(1),
        mc.mem.buffer(5),
    );
    mc.mem.write_words(cur, &s);
    mc.hook(
        INVARIANTS_FN,
        Box::new(|_, _| {
            failed.set(failed.get() + 1);
            3
        }),
    );
    mc.hook(
        FINGERPRINT_FN,
        Box::new(|mem, _| {
            // simulates another warp publishing ERR_TABLE_FULL after adopt_full ran and right
            // before insert begins probing, so insert's 256-probe poll must stop it
            if publish_during_fp.get() {
                mem.write_words(stats + 24, &[ERR_TABLE_FULL]);
            }
            fp
        }),
    );
    let start = ((fp >> 32) * CAP) >> 32;
    // every slot taken by another key but `hole`
    let fill = |mc: &mut Machine, hole: Option<u64>| {
        let keys: Vec<u64> = (0..CAP)
            .map(|i| match hole {
                Some(h) if h == i => 0,
                _ => (i + 1) << 1 | 1 << 63,
            })
            .collect();
        assert!(!keys.contains(&fp), "{name}: a key collides");
        mc.mem.write_words(table, &keys);
        mc.mem.zero(next_len, 1);
    };
    let seed_one = |mc: &mut Machine, err_bits: u64, flags: u64| {
        mc.mem.write_words(stats, &[0, 0, 0, err_bits, 0]);
        let args = [cur, 1, next, next_len, 4, table, CAP, stats, 0, flags];
        sim(mc.launch("ws_seed", &args, 1)).expect("the seed runs");
        mc.mem.words(stats, 5)
    };
    mc.mem.zero(table, CAP);
    let st = seed_one(&mut mc, 0, 0);
    assert_eq!(
        st,
        [0, 1, 1, ERR_INVARIANT, 0xffff_ffff - 3],
        "{name}: checked"
    );
    assert_eq!(failed.get(), 1);
    mc.mem.zero(table, CAP);
    mc.mem.zero(next_len, 1);
    let st = seed_one(&mut mc, 0, abi::FLAG_DEFER_INV);
    assert_eq!(st, [0, 1, 1, 0, 0], "{name}: deferred");
    assert_eq!(
        failed.get(),
        1,
        "{name}: a deferred emit checked invariants"
    );

    // 300 probes find the hole, unless the error bits say the table filled
    let hole_idx = (start + 300) % CAP;
    fill(&mut mc, Some(hole_idx));
    let st = seed_one(&mut mc, 0, abi::FLAG_DEFER_INV);
    assert_eq!(st, [0, 1, 1, 0, 0], "{name}: the hole");
    fill(&mut mc, Some(hole_idx));
    publish_during_fp.set(true);
    let st = seed_one(&mut mc, 0, abi::FLAG_DEFER_INV);
    publish_during_fp.set(false);
    assert_eq!(st, [0, 1, 0, ERR_TABLE_FULL, 0], "{name}: the poll");
    assert_eq!(
        mc.mem.words(table + 8 * hole_idx, 1)[0],
        0,
        "{name}: poll stopped before the hole"
    );
    fill(&mut mc, None);
    let st = seed_one(&mut mc, ERR_INVARIANT, abi::FLAG_DEFER_INV);
    assert_eq!(
        st,
        [0, 1, 0, ERR_INVARIANT | ERR_TABLE_FULL, 0],
        "{name}: published"
    );
    drop(mc);

    // ws_check, one thread over three states: the lowest code of those that fail
    let codes = [5u64, 0, 3];
    let k = Cell::new(0usize);
    let mut mc = Machine::new(&p);
    mc.hook(
        INVARIANTS_FN,
        Box::new(|_, _| {
            k.set(k.get() + 1);
            codes[k.get() - 1]
        }),
    );
    let states = mc.mem.buffer(3 * w);
    mc.mem.write_words(states, &s.repeat(3));
    let stats = mc.mem.buffer(5);
    sim(mc.launch("ws_check", &[states, 3, stats], 1)).expect("the check runs");
    assert_eq!(k.get(), 3, "{name}: every state checked");
    assert_eq!(
        mc.mem.words(stats, 5),
        [0, 0, 0, ERR_INVARIANT, 0xffff_ffff - 3],
        "{name}: the check"
    );
    drop(mc);

    // two threads expand the state on a one-slot table: the first fills it, and the second,
    // run after it, takes the full table from the error bits and probes nothing
    let fps = Cell::new(0u64);
    let mut mc = Machine::new(&p);
    mc.hook(
        FINGERPRINT_FN,
        Box::new(|_, _| {
            fps.set(fps.get() + 1);
            fps.get()
        }),
    );
    let cur = mc.mem.buffer(2 * w);
    mc.mem.write_words(cur, &s.repeat(2));
    let (next, next_len, table, stats) = (
        mc.mem.buffer(64 * w),
        mc.mem.buffer(1),
        mc.mem.buffer(1),
        mc.mem.buffer(5),
    );
    let args = [cur, 2, next, next_len, 64, table, 1, stats, 0, 0];
    sim(mc.launch("ws_expand", &args, 2)).expect("the expand runs");
    let st = mc.mem.words(stats, 5);
    assert_eq!(fps.get(), 2, "{name}: probes after the table filled");
    assert_eq!(mc.mem.words(next_len, 1)[0], 1, "{name}: the next level");
    assert_eq!(st[3] & ERR_TABLE_FULL, ERR_TABLE_FULL, "{name}: {st:?}");
    assert!(
        st[1] >= 4 && st[1].is_multiple_of(2),
        "{name}: every successor counted: {st:?}"
    );
}

/// `ptx/fixtures/MembershipGuards.tla` compares heterogeneous tuple sets whose ordering
/// depends on TLC's Java receiver dispatch, so GPU compilation cleanly declines it rather
/// than fabricating a packed GPU verdict
#[test]
fn membership_guards_declines_on_gpu_target() {
    let err = packed::recorded("membership_guards").expect_err("GPU declines membership_guards");
    assert!(
        matches!(
            err,
            packed::Refusal::Compiler(DeclineReason::IdentitySensitive { .. })
        ),
        "expected IdentitySensitive GPU decline, got {err}"
    );
}

/// The function over `0..v` needs CPU interned handles, whatever TLC built of the constant ones
#[test]
fn normalized_fn_declines_on_gpu_target() {
    let err = packed::recorded("normalized_fn").expect_err("GPU declines normalized_fn");
<<<<<<< HEAD
    assert!(
        matches!(
            err,
            packed::Refusal::Compiler(DeclineReason::UnsupportedFeature { .. })
        ),
        "expected GPU UnsupportedFeature decline, got {err}"
    );
||||||| 3e86a7b80
    assert!(matches!(
        err,
        packed::Refusal::Snapshot(warpspec_interp::CompileDecline::OpaqueValue)
    ));
=======
    assert!(matches!(
        err,
        packed::Refusal::Snapshot(warpspec_interp::CompileDecline::OpaqueValue(_))
    ));
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}

/// A runtime-varying domain needs CPU interned handles even without EXCEPT
#[test]
fn varying_domain_declines_on_gpu_target() {
    let err = packed::recorded("varying_domain").expect_err("GPU declines varying_domain");
    assert!(
        matches!(
            err,
            packed::Refusal::Compiler(DeclineReason::UnsupportedFeature { .. })
        ),
        "expected GPU UnsupportedFeature decline, got {err}"
    );
}

/// GPU probes compile independently of GPU verdicts, so models with liveness and pruned states
/// stay covered in the probe catalog and emit valid search and trace PTX
#[test]
fn gpu_catalog_retains_probe_only_models() {
    let verdicts = packed::corpus();
    let probe_only = packed::probe_only_models();
    let all_probes = packed::corpus_probes();
    assert_eq!(probe_only.len(), packed::EXPECTED_PROBE_ONLY.len());
    assert_eq!(verdicts.len() + probe_only.len(), all_probes.len());
    let target = Target::new(89).expect("sm_89");
    for (name, probe) in probe_only {
        let ptx = crate::emit_skipping_pruned_checks(&gpu(probe), target)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(ptx.contains(".entry ws_expand("), "{name}");
        assert!(ptx.contains(".entry ws_tr_ordered("), "{name}");
    }
}

/// Direct PTX `ws_expand_sym` + `ws_sym_commit` on the SYMMETRY model `voting`: verifies
/// read-only `ws_contains` filtering, `(parent << 32) | ord` key generation, deterministic
/// winner selection, ordered frontier writes, and idempotent commit retry.
#[test]
fn symmetry_expand_and_commit_kernels_keep_earliest_orbit_member() {
    let m = model("voting");
    assert!(m.meta.symmetry, "voting is a SYMMETRY model");
    let p = ptx(&m);
    let w = m.meta.words;
    let init = &m.meta.init;
    assert!(!init.is_empty());

    let mut mc = Machine::new(&p);
    let slots = 64u64;
    let cap = 128u64;
    let n_init = (init.len() as u64) / w;
    let cur = mc.mem.buffer(cap * w);
    let next = mc.mem.buffer(cap * w);
    let next_len = mc.mem.buffer(1);
    let table = mc.mem.buffer(slots);
    let stats = mc.mem.buffer(5);
    mc.mem.write_words(cur, init);

    // Seed level 0 via ordered ws_seed
    sim(mc.launch(
        "ws_seed",
        &[cur, n_init, next, next_len, cap, table, slots, stats, 0, 0],
        1,
    ))
    .expect("ws_seed runs");
    let n1 = mc.mem.words(next_len, 1)[0];
    assert!(n1 >= 1);
    let seeded = mc.mem.words(stats, 5)[2];
    assert_eq!(seeded, n1);

    // Expand level 1 via ws_expand_sym against read-only `table`
    let cand = mc.mem.buffer(cap * w);
    let cand_fp = mc.mem.buffer(cap);
    let cand_key = mc.mem.buffer(cap);
    let cand_len = mc.mem.buffer(1);
    let exp_stats = mc.mem.buffer(5);
    sim(mc.launch(
        "ws_expand_sym",
        &[
            next, 0, n1, cand, cand_fp, cand_key, cand_len, cap, table, slots, exp_stats, 0,
        ],
        n1,
    ))
    .expect("ws_expand_sym runs");
    let n_cand = mc.mem.words(cand_len, 1)[0];
    let est = mc.mem.words(exp_stats, 5);
    assert_eq!(est[3], 0, "no expand error: {est:?}");
    assert!(
        n_cand > 0,
        "voting level 1 must emit non-visited candidates"
    );

    let fps = mc.mem.words(cand_fp, n_cand);
    let keys = mc.mem.words(cand_key, n_cand);
    // Select winners by (fp, key) keeping minimum key per fp, ordered by key
    let mut entries: Vec<(u64, u64, u32)> = fps
        .iter()
        .zip(keys.iter())
        .enumerate()
        .map(|(i, (&fp, &key))| (fp, key, i as u32))
        .collect();
    entries.sort_unstable();
    entries.dedup_by_key(|e| e.0);
    entries.sort_unstable_by_key(|e| e.1);
    let winners: Vec<u32> = entries.into_iter().map(|e| e.2).collect();
    let n_win = winners.len() as u64;
    assert!(n_win > 0);

    // Pack winners (u32[]) into u64 words and commit via ws_sym_commit
    let packed: Vec<u64> = winners
        .chunks(2)
        .map(|c| u64::from(c[0]) | (c.get(1).map_or(0, |&x| u64::from(x)) << 32))
        .collect();
    let win_buf = mc.mem.buffer(packed.len() as u64);
    mc.mem.write_words(win_buf, &packed);
    let out_front = mc.mem.buffer(cap * w);
    let cm_stats = mc.mem.buffer(5);
    sim(mc.launch(
        "ws_sym_commit",
        &[
            cand, cand_fp, win_buf, n_win, out_front, 0, cap, table, slots, cm_stats, 0,
        ],
        n_win,
    ))
    .expect("ws_sym_commit runs");
    let cst = mc.mem.words(cm_stats, 5);
    assert_eq!(cst[2], n_win, "all distinct winners inserted: {cst:?}");
    assert_eq!(cst[3], 0, "no commit error: {cst:?}");

    // Verify exact order of states written to out_front matches winners
    for (tid, &src) in winners.iter().enumerate() {
        let want = mc.mem.words(cand + u64::from(src) * w * 8, w);
        let got = mc.mem.words(out_front + (tid as u64) * w * 8, w);
        assert_eq!(got, want, "winner {tid} state mismatch");
    }

    // Re-running ws_sym_commit on the same winners is idempotent (adds 0 new keys)
    let cm_stats2 = mc.mem.buffer(5);
    sim(mc.launch(
        "ws_sym_commit",
        &[
            cand, cand_fp, win_buf, n_win, out_front, 0, cap, table, slots, cm_stats2, 0,
        ],
        n_win,
    ))
    .expect("idempotent ws_sym_commit runs");
    let cst2 = mc.mem.words(cm_stats2, 5);
    assert_eq!(cst2[2], 0, "retry adds 0 duplicate keys: {cst2:?}");
    assert_eq!(cst2[3], 0, "no retry error: {cst2:?}");
}

/// The trace kernels walk the model's pruned checks, so a model lowered with them but without
/// its `pruned` callback never verifies, and so never reaches an emitter
#[test]
fn trace_kernels_refuse_a_missing_pruned_callback() {
    let mut model = model("trace_pruned").into_module();
    model.funcs.retain(|f| f.name != "pruned");
    let err = verify(model).unwrap_err();
    assert!(
        matches!(&err, warpspec_lir::VerifyError::Malformed { reason, .. } if reason.contains("missing pruned successor callback")),
        "{err}"
    );
}

#[test]
fn guarded_i64_min_div_and_rem_do_not_trap_in_ptx() {
    let cases = guarded_division_cases();
    let (ran, _, _) = run_cases(&cases);
    assert_eq!(ran, 29);
    let m = case::module(&cases);
    let cx = ModuleCx::new(&m).expect("context");
    let mut data = DataSet::default();
    let funcs: Vec<_> = cases
        .iter()
        .map(|c| case_function(&cx, &mut data, c).expect("ptx func"))
        .collect();
    let target = Target::new(89).expect("sm_89");
    let ptx_mod = Ptx {
        version: target.ptx_version(),
        sm: target.sm(),
        data: data.data,
        funcs,
    };
    let mut mc = Machine::new(&ptx_mod);
    let min_bits = i64::MIN as u64;
    let neg1_bits = (-1i64) as u64;
    assert_eq!(mc.call_n("div_const_neg_one", &[min_bits]), Ok(vec![0]));
    assert_eq!(
        mc.call_n("div_const_neg_one", &[(-7i64) as u64]),
        Ok(vec![7])
    );
    assert_eq!(
        mc.call_n("div_var_guarded", &[min_bits, neg1_bits]),
        Ok(vec![0])
    );
    assert_eq!(
        mc.call_n("rem_var_guarded", &[min_bits, neg1_bits]),
        Ok(vec![0])
    );
}

fn guarded_division_cases() -> Vec<case::Case> {
    let rows = vec![
        vec![i128::from(i64::MIN), -1],
        vec![i128::from(i64::MIN), 0],
        vec![i128::from(i64::MIN), 1],
        vec![i128::from(i64::MIN), -2],
        vec![i128::from(i64::MIN), 3],
        vec![i128::from(i64::MAX), -1],
        vec![-7, -1],
        vec![-7, -3],
        vec![7, -3],
        vec![-7, 3],
        vec![0, -1],
        vec![0, 0],
    ];
    use warpspec_lir::{build::StagedVal as V, ir::Intrinsic};
    vec![
        wm(
            "div_const_neg_one",
            |_, args| {
                let a = args[0].clone();
                V::select(
                    a.clone().eq(V::i64(i64::MIN))?,
                    V::i64(0),
                    a.wrapping_neg()?,
                )
            },
            &[Int::I64],
            Int::I64,
            [i64::MIN, i64::MAX, -7, 0, 5]
                .map(|n| vec![i128::from(n)])
                .into(),
        ),
        wm(
            "div_var_guarded",
            |_, args| {
                let b = args[1].clone();
                let trap = args[0]
                    .clone()
                    .eq(V::i64(i64::MIN))?
                    .and(b.clone().eq(V::i64(-1))?)?;
                let zero = b.clone().eq(V::i64(0))?;
                let q = V::intrinsic(Intrinsic::DivEuclid, args.to_vec())?;
                let r = V::intrinsic(Intrinsic::RemEuclid, args.to_vec())?;
                let adjust = b.lt(V::i64(0))?.and(r.ne(V::i64(0))?)?.cast(Int::I64)?;
                V::select(zero.or(trap)?, V::i64(0), q.wrapping_sub(adjust)?)
            },
            &[Int::I64, Int::I64],
            Int::I64,
            rows.clone(),
        ),
        wm(
            "rem_var_guarded",
            |_, args| {
                V::select(
                    args[1].clone().le(V::i64(0))?,
                    V::i64(0),
                    V::intrinsic(Intrinsic::RemEuclid, args.to_vec())?,
                )
            },
            &[Int::I64, Int::I64],
            Int::I64,
            rows,
        ),
    ]
}

#[test]
fn nested_range_step_matches_the_interpreter() {
    let m = model("live_range");
    for dialect in [warpspec_lir::Dialect::Msl, warpspec_lir::Dialect::Cuda] {
        let gpu = warpspec_lir::lower_module(m.clone(), "live_range", dialect).unwrap();
        assert!(gpu.meta().liveness.is_some());
    }
    let interp = Interp::new(&m).unwrap();
    let p = crate::live::module(&m, Target::new(89).unwrap()).unwrap();
    let mut mc = Machine::new(&p);
    let bits = mc.mem.buffer(1);
    let ctl = mc.mem.buffer(crate::live::R_WORDS as u64);
    for (s, t) in [(0, 1), (1, 0)] {
        let mut args = [state(&[s]), state(&[t]), Value::Bool(true), state(&[0])];
        assert_eq!(
            interp.call("live_step", &mut args, None).unwrap(),
            Value::Int(Int::U32, 0)
        );
        assert_eq!(args[3], state(&[1]));
        mc.mem.zero(bits, 1);
        mc.mem.zero(ctl, crate::live::R_WORDS as u64);
        assert_eq!(mc.call("lv_step", &[bits, ctl, 0, 1, s, t]), Ok(None));
        assert_eq!(mc.mem.words(bits, 1), [1]);
    }
}

#[path = "../fixtures/calls/outlined.rs"]
mod outlined;
#[path = "../fixtures/calls/spill.rs"]
mod spill;

#[test]
fn recursive_calls_and_large_constant_index_locals_match_the_interpreter() {
    let (rows, _, _) = run_cases(&call_cases());
    assert_eq!(rows, 6);
}

fn call_cases() -> Vec<case::Case> {
    [
        ("outlined", case::Program::Functions(outlined::build)),
        ("spill", case::Program::Functions(spill::build)),
    ]
    .map(|(name, program)| case::Case {
        name: name.into(),
        src: name.into(),
        program,
        params: vec![Int::U64],
        ret: case::Ret::Int(Int::U64),
        rows: vec![vec![0x1234], vec![0xfeed_1234], vec![i128::from(u64::MAX)]],
    })
    .into()
}

#[test]
fn recursive_calls_must_fit_the_device_abi() {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedArg as A, StagedVal as V},
        ir::{Pass, Ty},
    };
    let u = Ty::Int(Int::U64);
    for (pass, ty, init) in [
        (Pass::RefMut, u.clone(), V::u64(1)),
        (
            Pass::Ref,
            Ty::Array(Box::new(Ty::Int(Int::U8)), 65537),
            V::fill(V::u8(0), 65537),
        ),
    ] {
        let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
        m.func("down", u.clone(), false, |f| {
            let a = f.param("a", ty, pass)?;
            let n = f.param("n", u.clone(), Pass::Value)?;
            let mut b = f.body();
            b.if_then(n.get().eq(V::u64(0))?, |b| b.ret(V::u64(0)))?;
            b.ret(b.call(
                "down",
                vec![A::local_ref(&a), A::value(n.get().wrapping_sub(V::u64(1))?)],
            )?)
        })
        .unwrap();
        m.func("probe", u.clone(), false, |f| {
            let n = f.param("n", u.clone(), Pass::Value)?;
            let mut b = f.body();
            let a = b.let_val("a", init)?;
            b.ret(b.call("down", vec![A::local_ref(&a), A::value(n.get())])?)
        })
        .unwrap();
        let m = m.finish().unwrap();
        let cx = ModuleCx::new(&m).unwrap();
        let mut b = Body::default();
        let arg = Val::S(b.imm(Class::B64, 2));
        let error = translate(
            &cx,
            &mut DataSet::default(),
            &mut b,
            cx.func("probe").unwrap(),
            vec![arg],
            None,
        )
        .unwrap_err();
        assert_eq!(
            error,
            "probe: down: a recursive call of down requires an inline-only signature"
        );
    }
}

/// Generate the searches under GPU target and run both kernel paths against TLC; `swap_keys`
/// stores functions on multiple domains, so GPU declines it via `InternedHandle`
#[test]
fn set_quantifiers_match_tlc_on_interp_and_ptx() {
    use warpspec_lir::{Dialect, lower_module};
    for (name, distinct, generated) in [
        ("QuantPacked", 2, 3),
        ("QuantSparse", 1, 65),
        ("QuantShapes", 1, 2),
        ("QuantMaps", 1, 2),
    ] {
        let m = model(name);
        for dialect in [Dialect::Msl, Dialect::Cuda] {
            let low = lower_module(m.clone(), name, dialect).unwrap();
            assert!(!low.code().is_empty());
        }
        let it = interp(&m);
        let levels = interp_search(&m, &it, 16, false);
        let optimized = warpspec_lir::opt::optimize(&m);
        let opt = interp(&optimized);
        assert_eq!(interp_search(&optimized, &opt, 16, false), levels, "{name}");
        let got = ptx_search(&m, &ptx(&m), 16, 0, u64::MAX);
        assert_eq!(got, levels, "{name}");
        let (stats, rest) = got.last().unwrap().as_ref().unwrap();
        assert_eq!(
            (stats[0] + 1, stats[2], stats[3]),
            (generated, distinct, 0),
            "{name}"
        );
        assert!(rest.is_empty());
    }
    let err = packed::recorded("swap_keys").expect_err("GPU declines multi-domain swap_keys");
    assert!(
        matches!(
            err,
            packed::Refusal::Compiler(DeclineReason::InternedHandle { .. })
        ),
        "expected InternedHandle GPU decline for swap_keys, got {err}"
    );
}

/// A `view = true, symmetry = false` module emits ordered `ws_seed`, `ws_expand_sym`, and
/// `ws_sym_commit`; running `ws_seed` with multiple threads keeps Init state 0 deterministically
/// when all initial states collide on the same VIEW key.
#[test]
fn view_only_emits_ordered_seed_and_sym_kernels() {
    let gpu = view_only_model();
    assert!(gpu.meta.view && !gpu.meta.symmetry);
    assert!(gpu.meta.needs_ordered_representatives());

    let text = crate::emit(&gpu, Target::new(89).unwrap()).expect("PTX");
    for k in ["ws_seed", "ws_expand_sym", "ws_sym_commit"] {
        assert!(text.contains(&format!(".entry {k}(")), "missing {k}");
    }

    let p = crate::kernels::module(&gpu, Target::new(89).unwrap()).expect("ptx module");

    let w = gpu.meta.words;
    let init = &gpu.meta.init;
    let n_init = (init.len() as u64) / w;
    assert_eq!(n_init, 8, "Init has 8 states colliding on VIEW = 0");

    let mut mc = Machine::new(&p);
    let (slots, cap) = (64u64, 32u64);
    let cur = mc.mem.buffer(cap * w);
    let next = mc.mem.buffer(cap * w);
    let next_len = mc.mem.buffer(1);
    let table = mc.mem.buffer(slots);
    let stats = mc.mem.buffer(5);
    mc.mem.write_words(cur, init);

    // Launch ws_seed with 8 threads: ordered_seed runs only on thread 0, keeping state 0 (h=0)
    // and skipping states 1..7 (which would fail Inv == h = 0).
    sim(mc.launch(
        "ws_seed",
        &[cur, n_init, next, next_len, cap, table, slots, stats, 0, 0],
        8,
    ))
    .expect("ws_seed runs");
    assert_eq!(mc.mem.words(next_len, 1), vec![1]);
    assert_eq!(mc.mem.words(next, w), init[..w as usize]);
    let st = mc.mem.words(stats, 5);
    assert_eq!(st[2], 1, "exactly 1 distinct VIEW root: {st:?}");
    assert_eq!(st[3], 0, "state 0 passes Inv, states 1..7 skipped: {st:?}");

    // Expand level 1 via ws_expand_sym and commit winner 0 via ws_sym_commit.
    let cand = mc.mem.buffer(cap * w);
    let cand_fp = mc.mem.buffer(cap);
    let cand_key = mc.mem.buffer(cap);
    let cand_len = mc.mem.buffer(1);
    let exp_stats = mc.mem.buffer(5);
    sim(mc.launch(
        "ws_expand_sym",
        &[
            next, 0, 1, cand, cand_fp, cand_key, cand_len, cap, table, slots, exp_stats, 0,
        ],
        1,
    ))
    .expect("ws_expand_sym runs");
    assert_eq!(mc.mem.words(cand_len, 1), vec![1]);
    assert_eq!(mc.mem.words(cand_key, 1), vec![0]);

    let win_buf = mc.mem.buffer(1);
    mc.mem.write_words(win_buf, &[0]);
    let commit_stats = mc.mem.buffer(5);
    sim(mc.launch(
        "ws_sym_commit",
        &[
            cand,
            cand_fp,
            win_buf,
            1,
            cur,
            0,
            cap,
            table,
            slots,
            commit_stats,
            0,
        ],
        1,
    ))
    .expect("ws_sym_commit runs");
    let cst = mc.mem.words(commit_stats, 5);
    assert_eq!(cst[2], 1, "winner inserted: {cst:?}");
    assert_eq!(cst[3], 0, "winner passes Inv: {cst:?}");
}

/// Eight initial states that share one view
fn view_only_model() -> GpuModule<VerdictReady> {
    use warpspec_gen::pipeline::{self, CompileOptions, CompileRequest, CompileTarget};
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("ViewDupInitB.tla");
    let cfg = dir.path().join("ViewDupInitB.cfg");
    std::fs::write(
        &spec,
        "---- MODULE ViewDupInitB ----\n\
         EXTENDS Integers\n\
         VARIABLES x, h\n\
         Init == x = 0 /\\ h \\in 0..7\n\
         Next == IF h = 0 THEN x < 2 /\\ x' = x + 1 /\\ h' = 0 ELSE x < 1 /\\ x' = x + 1 /\\ h' = h\n\
         View == x\n\
         Inv == h = 0\n\
         ====\n",
    )
    .expect("write spec");
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write cfg");
    let lir = startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| match outcome {
            StartupOutcome::Ready(ready) => {
                let snap = ready.snapshot().expect("snapshot");
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
                    .expect("compiler input");
                let pkg = pipeline::compile(&input, CompileOptions::default()).expect("compile");
                Ok(pkg.lir().expect("verdict module").clone())
            }
            StartupOutcome::Settled(r) => panic!("unexpected startup settlement: {r:?}"),
        },
    )
    .expect("startup");
    warpspec_lir::GpuModule::try_from(lir).expect("gpu module")
}
