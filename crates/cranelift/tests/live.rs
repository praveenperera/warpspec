//! The Cranelift build of the liveness atoms against rustc's build of the same model's `live`
//! module: on every reachable state and on those states with random bits flipped, under both
//! values of `init`, and on every step Next generates and every stutter and random pair of
//! states, both compute the same atom bits and the same error code. The checked-in modules
//! keep the wider fields and the atom numbers they were generated with, so states are
//! widened, and atoms matched by name, before the two are compared

#[path = "support/source.rs"]
pub mod source;

use std::panic::{AssertUnwindSafe, catch_unwind};

use warpspec_cranelift::bfs::Model;
use warpspec_cranelift::{CompiledModel, LiveModel, StateBuf};
use warpspec_lir::VerifiedModule;
use warpspec_lir::ir::{Liveness, Table};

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
    names: &'static [&'static str],
    state: fn(&[u64], bool, usize) -> Option<Bits>,
    step: fn(&[u64], &[u64], bool, usize) -> Option<Bits>,
}

macro_rules! rustc_live {
    ($m:ident) => {
        Rustc {
            names: $m::live::ATOM_NAMES,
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

/// Where the module numbers each atom of the checked-in model. A model's state atoms come
/// first in both, but the order within them follows the plan the module was compiled from,
/// so atoms correspond by name
struct Numbering {
    states: usize,
    to: Vec<usize>,
}

impl Numbering {
    fn new(name: &str, module: &VerifiedModule, rustc: &Rustc) -> Self {
        let Liveness::Lowered(live) = &module.live else {
            panic!("{name}: a model with liveness")
        };
        let Some(Table::List(names)) = live.tables.get("atom_names") else {
            panic!("{name}: no atom names")
        };
        assert_eq!(names.len(), rustc.names.len(), "{name}: atoms");
        let to: Vec<usize> = rustc
            .names
            .iter()
            .map(|want| {
                let mut found = names
                    .iter()
                    .enumerate()
                    .filter(|(_, n)| matches!(n, Table::Str(n) if n == want));
                let (Some((at, _)), None) = (found.next(), found.next()) else {
                    panic!("{name}: {want:?} is not one of {names:?}")
                };
                at
            })
            .collect();
        let states = usize::try_from(live.state_atoms).expect("a count");
        for (from, &at) in to.iter().enumerate() {
            assert_eq!(from < states, at < states, "{name}: atom {from}'s kind");
        }
        Numbering { states, to }
    }

    /// The code and bits of the state atoms, as the module numbers them
    fn state(&self, got: Bits) -> Bits {
        Self::renumbered(&self.to[..self.states], 0, got)
    }

    /// The code and bits of the step atoms, as the module numbers them
    fn step(&self, got: Bits) -> Bits {
        Self::renumbered(&self.to[self.states..], self.states, got)
    }

    fn renumbered(to: &[usize], first: usize, (code, bits): Bits) -> Bits {
        let mut out = vec![0; bits.len()];
        for (from, &at) in to.iter().enumerate() {
            if bits[from / 64] >> (from % 64) & 1 != 0 {
                let at = at - first;
                out[at / 64] |= 1 << (at % 64);
            }
        }
        let code = match (code as usize).checked_sub(1) {
            None => 0,
            Some(from) => u32::try_from(to[from] + 1 - first).expect("an atom"),
        };
        (code, out)
    }
}

/// The fields of a model's one packed word, lowest first: the largest value each holds, and
/// the bits it has in the checked-in model. The module gives it only the bits that value needs
#[derive(Clone, Copy)]
struct Fields(&'static [(u64, u32)]);

impl Fields {
    fn width(hi: u64) -> u32 {
        64 - hi.leading_zeros()
    }

    /// The bits the module packs a state in
    fn bits(self) -> u32 {
        self.0.iter().map(|&(hi, _)| Self::width(hi)).sum()
    }

    /// `s` as the checked-in model packs it, none where a field is past its largest value
    fn widened(self, s: &[u64]) -> Option<Vec<u64>> {
        let [word] = s else {
            panic!("a state of one word: {s:?}")
        };
        let (mut from, mut to, mut out) = (0, 0, 0);
        for &(hi, wide) in self.0 {
            let width = Self::width(hi);
            let value = (word >> from) & ((1 << width) - 1);
            if value > hi {
                return None;
            }
            out |= value << to;
            from += width;
            to += wide;
        }
        assert_eq!(word >> from, 0, "a bit past the fields");
        Some(vec![out])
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
fn compare(name: &str, rustc: Rustc, fields: Fields) -> (u32, u32, u32) {
    let module = source::module(name);
    let m = CompiledModel::compile(&module).unwrap_or_else(|e| panic!("{name}: {e}"));
    let live = LiveModel::compile(&module)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .unwrap_or_else(|| panic!("{name}: a model with liveness PROPERTIES"));
    let atoms = Numbering::new(name, &module, &rustc);
    let (sw, ew) = (live.state_words(), live.step_words());
    let edges = reachable(&m, 2000);
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let flip = |rng: &mut Rng, s: &[u64], flips: u32| {
        let mut t = s.to_vec();
        for _ in 0..flips {
            if let Some(bit) = rng.next().checked_rem(fields.bits().into()) {
                t[0] ^= 1 << bit;
            }
        }
        t
    };
    let (mut states, mut steps, mut set, mut skipped) = (0u32, 0u32, 0u32, 0u32);
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let fail = |what: String| -> ! {
        // the default hook again, so the failure is shown
        drop(std::panic::take_hook());
        panic!("{name}: {what}")
    };
    for (s, succ) in &edges {
        for k in 0..16 {
            let t = flip(&mut rng, s, k % 4);
            let Some(wide) = fields.widened(&t) else {
                skipped += 1;
                continue;
            };
            for init in [true, false] {
                let Some(want) = (rustc.state)(&wide, init, sw) else {
                    skipped += 1;
                    continue;
                };
                let want = atoms.state(want);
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
        let from = fields.widened(s).expect("a reachable state");
        for (t, real) in pairs {
            let Some(want) = fields
                .widened(&t)
                .and_then(|t| (rustc.step)(&from, &t, real, ew))
            else {
                skipped += 1;
                continue;
            };
            let want = atoms.step(want);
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
        compare(
            "live_anglestutter",
            rustc_live!(live_anglestutter),
            Fields(&[(0, 5)]),
        ),
        compare(
            "live_eachdone",
            rustc_live!(live_eachdone),
            Fields(&[(2, 5), (1, 1), (1, 1), (1, 1)]),
        ),
        compare("live_idle", rustc_live!(live_idle), Fields(&[(1, 5)])),
        compare("live_loop", rustc_live!(live_loop), Fields(&[(2, 2)])),
        compare(
            "live_source_atom",
            rustc_live!(live_source_atom),
            Fields(&[(3, 5)]),
        ),
        compare(
            "live_square_order",
            rustc_live!(live_square_order),
            Fields(&[(1, 5), (0, 5)]),
        ),
        compare(
            "live_stayslow",
            rustc_live!(live_stayslow),
            Fields(&[(3, 5)]),
        ),
        compare(
            "live_strong",
            rustc_live!(live_strong),
            Fields(&[(1, 5), (1, 1)]),
        ),
        compare("live_unfair", rustc_live!(live_unfair), Fields(&[(3, 5)])),
        compare(
            "live_weak",
            rustc_live!(live_weak),
            Fields(&[(1, 5), (1, 1)]),
        ),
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
    let module = source::module("live_square_order");
    let live = LiveModel::compile(&module)
        .expect("the atoms compile")
        .expect("a model with liveness PROPERTIES");
    let mut out = vec![0u64; live.step_words()];
    // x has the one bit its two values need, and y, always 0, none
    assert_eq!(live.live_step(&[1], &[1], true, &mut out), 1);
    out.fill(0);
    assert_eq!(live.live_step(&[0], &[1], true, &mut out), 0);
    assert_eq!(out, [1]);
}

/// A model without liveness PROPERTIES has no atoms to compile
#[test]
fn a_model_without_liveness_has_no_atoms() {
    let module = source::module("inv_bound_kept");
    assert!(LiveModel::compile(&module).expect("compiles").is_none());
}
