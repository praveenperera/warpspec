//! The Cranelift build of a model against rustc's build of the same file, entry point by entry
//! point, on reachable states and on those states with random bits flipped (which break
//! invariants and encodings, so every path of `invariants_hold` and `successors` runs)

use std::panic::{AssertUnwindSafe, catch_unwind};

use warpspec_cranelift::bfs::Model;
use warpspec_cranelift::{CompiledModel, StateBuf};

#[rustfmt::skip]
#[path = "../../../model/gen/ewd998_n3.rs"]
mod ewd998_n3;
#[rustfmt::skip]
#[path = "../../../model/gen/kvs_medium.rs"]
mod kvs_medium;
#[rustfmt::skip]
#[path = "../../../model/gen/kvs_small.rs"]
mod kvs_small;
#[rustfmt::skip]
#[path = "../../../model/gen/lm_c8.rs"]
mod lm_c8;
#[rustfmt::skip]
#[path = "../../../model/gen/pc_a4.rs"]
mod pc_a4;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_wideseq.rs"]
mod trace_wideseq;
#[rustfmt::skip]
#[path = "../../../model/gen/voting.rs"]
mod voting;

/// What a state gives under one build: fingerprint, its second hash, invariant code,
/// successors generated, the sink's count and overflow flag, and the emitted states
type Outcome = (u64, u64, u32, u32, u64, bool, Vec<u64>);

macro_rules! rustc_build {
    ($m:ident) => {
        |s: &[u64]| -> Option<Outcome> {
            let st: $m::State = s.try_into().expect("a state");
            catch_unwind(AssertUnwindSafe(|| {
                struct K(StateBuf);
                impl $m::Sink for K {
                    fn generated(&mut self) {
                        self.0.generated();
                    }
                    fn emit(&mut self, s: &$m::State) {
                        self.0.push(s);
                    }
                    fn overflow(&mut self) {
                        self.0.overflow();
                    }
                    // the JIT build has no pruned event, as a model library has none, so the rustc
                    // build it is compared with skips those checks too
                    const PRUNED: bool = false;
                    fn pruned(&mut self, _: u32) {}
                }
                let mut k = K(StateBuf::new($m::W));
                let n = $m::successors(&st, &$m::Params, &mut k);
                (
                    $m::fingerprint(&st),
                    $m::fingerprint_hi(&st),
                    $m::invariants_hold(&st, &$m::Params),
                    n,
                    k.0.generated_count(),
                    k.0.overflowed(),
                    k.0.words().to_vec(),
                )
            }))
            .ok()
        }
    };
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

fn jit_outcome(m: &CompiledModel, s: &[u64]) -> Outcome {
    let mut out = StateBuf::new(m.words());
    let n = m.successors(s, &mut out);
    (
        m.fingerprint(s),
        m.fingerprint_hi(s)
            .expect("a generated model's build exports fingerprint_hi"),
        m.invariants_hold(s),
        n,
        out.generated_count(),
        out.overflowed(),
        out.words().to_vec(),
    )
}

/// The first `limit` reachable states in BFS order
fn reachable(m: &CompiledModel, limit: usize) -> Vec<Vec<u64>> {
    let mut seen = std::collections::HashSet::new();
    let mut all: Vec<Vec<u64>> = Vec::new();
    for s in Model::init(m).chunks_exact(m.words()) {
        if seen.insert(s.to_vec()) {
            all.push(s.to_vec());
        }
    }
    let mut i = 0;
    let mut out = StateBuf::new(m.words());
    while i < all.len() && all.len() < limit {
        out.clear();
        m.successors(&all[i].clone(), &mut out);
        for t in out.states() {
            if all.len() < limit && seen.insert(t.to_vec()) {
                all.push(t.to_vec());
            }
        }
        i += 1;
    }
    all
}

fn compare(name: &str, rustc: impl Fn(&[u64]) -> Option<Outcome>) {
    let src = std::fs::read_to_string(format!(
        "{}/../../model/gen/{name}.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("read the model");
    let m = CompiledModel::from_source_skipping_pruned_checks(&src)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    let states = reachable(&m, 3000);
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let (mut checked, mut failing, mut skipped) = (0u32, 0u32, 0u32);
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    for s in &states {
        for flips in 0..4 {
            let mut t = s.clone();
            for _ in 0..flips {
                let bit = rng.next() as usize % (64 * t.len());
                t[bit / 64] ^= 1 << (bit % 64);
            }
            // rustc's debug build panics where release wraps, and on an index a broken
            // state sends out of bounds; those states are left out
            let Some(want) = rustc(&t) else {
                skipped += 1;
                continue;
            };
            let got = jit_outcome(&m, &t);
            if got != want {
                std::panic::set_hook(prev);
                panic!("{name}: state {t:x?}: cranelift {got:?}, rustc {want:?}");
            }
            checked += 1;
            failing += u32::from(want.2 != 0);
        }
    }
    std::panic::set_hook(prev);
    eprintln!("{name}: {checked} states agree ({failing} break an invariant), {skipped} skipped");
    assert!(failing > 0, "{name}: no state broke an invariant");
    assert!(checked > 1000, "{name}: too few states compared");
}

#[test]
fn ewd998_n3_agrees_with_rustc() {
    compare("ewd998_n3", rustc_build!(ewd998_n3));
}

#[test]
fn kvs_small_agrees_with_rustc() {
    compare("kvs_small", rustc_build!(kvs_small));
}

#[test]
fn kvs_medium_agrees_with_rustc() {
    compare("kvs_medium", rustc_build!(kvs_medium));
}

/// A sequence held in four words, `[u64; 4]`, through the helpers the model defines
#[test]
fn trace_wideseq_agrees_with_rustc() {
    compare("trace_wideseq", rustc_build!(trace_wideseq));
}

#[test]
fn lm_c8_agrees_with_rustc() {
    compare("lm_c8", rustc_build!(lm_c8));
}

#[test]
fn pc_a4_agrees_with_rustc() {
    compare("pc_a4", rustc_build!(pc_a4));
}

#[test]
fn voting_agrees_with_rustc() {
    compare("voting", rustc_build!(voting));
}
