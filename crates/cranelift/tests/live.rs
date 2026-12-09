//! The Cranelift build of the liveness atoms against rustc's build of the same model's `live`
//! module: on every reachable state and on those states with random bits flipped, under both
//! values of `init`, and on every step Next generates and every stutter and random pair of
//! states, both compute the same atom bits and the same error code

use std::panic::{AssertUnwindSafe, catch_unwind};

use warpspec_cranelift::bfs::Model;
use warpspec_cranelift::{CompiledModel, LiveModel, StateBuf};

#[rustfmt::skip]
#[path = "../../../model/gen/live_anglestutter.rs"]
#[allow(dead_code)]
mod live_anglestutter;
#[rustfmt::skip]
#[path = "../../../model/gen/live_eachdone.rs"]
#[allow(dead_code)]
mod live_eachdone;
#[rustfmt::skip]
#[path = "../../../model/gen/live_idle.rs"]
#[allow(dead_code)]
mod live_idle;
#[rustfmt::skip]
#[path = "../../../model/gen/live_loop.rs"]
#[allow(dead_code)]
mod live_loop;
#[rustfmt::skip]
#[path = "../../../model/gen/live_source_atom.rs"]
#[allow(dead_code)]
mod live_source_atom;
#[rustfmt::skip]
#[path = "../../../model/gen/live_square_order.rs"]
#[allow(dead_code)]
mod live_square_order;
#[rustfmt::skip]
#[path = "../../../model/gen/live_stayslow.rs"]
#[allow(dead_code)]
mod live_stayslow;
#[rustfmt::skip]
#[path = "../../../model/gen/live_strong.rs"]
#[allow(dead_code)]
mod live_strong;
#[rustfmt::skip]
#[path = "../../../model/gen/live_unfair.rs"]
#[allow(dead_code)]
mod live_unfair;
#[rustfmt::skip]
#[path = "../../../model/gen/live_weak.rs"]
#[allow(dead_code)]
mod live_weak;

/// What one atom function gives: its code and the bits it set
type Bits = (u32, Vec<u64>);

/// rustc's build of a model's atoms, `None` where its debug build panics
struct Rustc {
    state: fn(&[u64], bool, usize) -> Option<Bits>,
    step: fn(&[u64], &[u64], bool, usize) -> Option<Bits>,
}

macro_rules! rustc_live {
    ($m:ident) => {
        Rustc {
            state: |s, init, n| {
                let st: $m::State = s.try_into().expect("a state");
                catch_unwind(AssertUnwindSafe(|| {
                    let mut out = vec![0u64; n];
                    let e = $m::live::state(&st, init, &mut out);
                    (e, out)
                }))
                .ok()
            },
            step: |s, t, real, n| {
                let (st, tt): ($m::State, $m::State) = (
                    s.try_into().expect("a state"),
                    t.try_into().expect("a state"),
                );
                catch_unwind(AssertUnwindSafe(|| {
                    let mut out = vec![0u64; n];
                    let e = $m::live::step(&st, &tt, real, &mut out);
                    (e, out)
                }))
                .ok()
            },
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

/// The reachable states in BFS order, with each one's successors
fn reachable(m: &CompiledModel, limit: usize) -> Vec<(Vec<u64>, Vec<Vec<u64>>)> {
    let mut seen = std::collections::HashSet::new();
    let mut all: Vec<Vec<u64>> = Vec::new();
    for s in Model::init(m).chunks_exact(m.words()) {
        if seen.insert(s.to_vec()) {
            all.push(s.to_vec());
        }
    }
    let mut edges = Vec::new();
    let mut out = StateBuf::new(m.words());
    let mut i = 0;
    while i < all.len() && i < limit {
        out.clear();
        m.successors(&all[i].clone(), &mut out);
        let succ: Vec<Vec<u64>> = out.states().map(<[u64]>::to_vec).collect();
        for t in &succ {
            if seen.insert(t.clone()) {
                all.push(t.clone());
            }
        }
        edges.push((all[i].clone(), succ));
        i += 1;
    }
    edges
}

/// Compares the two builds on `name`; the states, steps and calls that set a bit compared
fn compare(name: &str, rustc: Rustc) -> (u32, u32, u32) {
    let src = std::fs::read_to_string(format!(
        "{}/../../model/gen/{name}.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("read the model");
    let module = warpspec_lir::lower(&src).unwrap_or_else(|e| panic!("{name}: {e}"));
    let m = CompiledModel::compile(&module).unwrap_or_else(|e| panic!("{name}: {e}"));
    let live = LiveModel::compile(&module)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .unwrap_or_else(|| panic!("{name}: a model with liveness PROPERTIES"));
    let (sw, ew) = (live.state_words(), live.step_words());
    let edges = reachable(&m, 2000);
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let flip = |rng: &mut Rng, s: &[u64], flips: u32| {
        let mut t = s.to_vec();
        for _ in 0..flips {
            let bit = rng.next() as usize % (64 * t.len());
            t[bit / 64] ^= 1 << (bit % 64);
        }
        t
    };
    let (mut states, mut steps, mut set, mut skipped) = (0u32, 0u32, 0u32, 0u32);
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let fail = |what: String| -> ! {
        std::panic::set_hook(Box::new(|_| {}));
        panic!("{name}: {what}")
    };
    for (s, succ) in &edges {
        for k in 0..16 {
            let t = flip(&mut rng, s, k % 4);
            for init in [true, false] {
                let Some(want) = (rustc.state)(&t, init, sw) else {
                    skipped += 1;
                    continue;
                };
                let mut out = vec![0u64; sw];
                let got = (live.live_state(&t, init, &mut out), out);
                if got != want {
                    fail(format!(
                        "live_state({t:x?}, {init}): cranelift {got:?}, rustc {want:?}"
                    ));
                }
                states += 1;
                set += u32::from(want.1.iter().any(|&w| w != 0));
            }
        }
        // every step Next generates, the stutter, and random pairs either way
        let others: Vec<(Vec<u64>, bool)> = (0..16)
            .map(|k| (flip(&mut rng, s, 1 + k % 3), k % 2 == 0))
            .collect();
        let pairs = succ
            .iter()
            .map(|t| (t.clone(), true))
            .chain([(s.clone(), false), (s.clone(), true)])
            .chain(others);
        for (t, real) in pairs {
            let Some(want) = (rustc.step)(s, &t, real, ew) else {
                skipped += 1;
                continue;
            };
            let mut out = vec![0u64; ew];
            let got = (live.live_step(s, &t, real, &mut out), out);
            if got != want {
                fail(format!(
                    "live_step({s:x?}, {t:x?}, {real}): cranelift {got:?}, rustc {want:?}"
                ));
            }
            steps += 1;
            set += u32::from(want.1.iter().any(|&w| w != 0));
        }
    }
    std::panic::set_hook(prev);
    eprintln!(
        "{name}: {states} states and {steps} steps agree ({set} set a bit), {skipped} skipped"
    );
    assert!(states > 0 && steps > 0, "{name}: nothing compared");
    (states, steps, set)
}

#[test]
fn live_atoms_agree_with_rustc() {
    let all = [
        compare("live_anglestutter", rustc_live!(live_anglestutter)),
        compare("live_eachdone", rustc_live!(live_eachdone)),
        compare("live_idle", rustc_live!(live_idle)),
        compare("live_loop", rustc_live!(live_loop)),
        compare("live_source_atom", rustc_live!(live_source_atom)),
        compare("live_square_order", rustc_live!(live_square_order)),
        compare("live_stayslow", rustc_live!(live_stayslow)),
        compare("live_strong", rustc_live!(live_strong)),
        compare("live_unfair", rustc_live!(live_unfair)),
        compare("live_weak", rustc_live!(live_weak)),
    ];
    let (states, steps, set) = all
        .iter()
        .fold((0, 0, 0), |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2));
    assert!(
        states > 500 && steps > 300,
        "{states} states, {steps} steps"
    );
    // atoms that never hold would compare nothing but zeros
    assert!(set > 100, "{set} calls set a bit");
}

/// LiveSquareOrder's `[A]_y` evaluates A before it compares y, as TLC does: x = 1's stutter,
/// which leaves y unchanged, divides by zero in A, and x = 0 -> 1 sets the atom's bit, as A
/// is false there and y unchanged
#[test]
fn a_square_atom_evaluates_its_action_before_its_subscript() {
    let src = std::fs::read_to_string(format!(
        "{}/../../model/gen/live_square_order.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("read the model");
    let module = warpspec_lir::lower(&src).expect("the module");
    let live = LiveModel::compile(&module)
        .expect("the atoms compile")
        .expect("a model with liveness PROPERTIES");
    let mut out = vec![0u64; live.step_words()];
    // x in the low five bits, y in the next five
    assert_eq!(live.live_step(&[1], &[1], true, &mut out), 1);
    out.fill(0);
    assert_eq!(live.live_step(&[0], &[1], true, &mut out), 0);
    assert_eq!(out, [1]);
}

/// A model without liveness PROPERTIES has no atoms to compile
#[test]
fn a_model_without_liveness_has_no_atoms() {
    let src = std::fs::read_to_string(format!(
        "{}/../../model/gen/voting.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("read the model");
    let module = warpspec_lir::lower(&src).expect("lowers");
    assert!(LiveModel::compile(&module).expect("compiles").is_none());
}
