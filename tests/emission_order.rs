//! A model's search and its ordered walk make a state's successors in one order
//!
//! `successors` hands the search every copy of a successor. The ordered walk, which decides which
//! failure comes first, reports a repeated successor once with its number of copies. The parallel
//! search counts a discovery's place by the first and confirms it by the second, so a difference
//! would move a failure. The JIT and the LIR interpreter are checked here, and rustc's build of
//! the same walks in the host crate's own tests

#[path = "support/harness.rs"]
mod harness;
#[path = "support/pipeline.rs"]
mod pipeline;

use std::collections::{HashSet, VecDeque};
use std::ops::ControlFlow;

use harness::repo;
use pipeline::Fixture;
use warpspec_cranelift::{CompiledModel, Hosts, StateBuf, TracedModel};
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant};
use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{Int, Pass, Ty};
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_lir::{VerifiedModule, verify};

/// Slots that make one successor several times over, at once and with another between, some of
/// which the CONSTRAINT prunes
const REPEATS: &str = "---- MODULE Repeats ----
EXTENDS Integers
VARIABLES x, y
Init == x \\in 0..2 /\\ y = 0
Same == \\E i \\in 1..4 : x' = (x + 1) % 8 /\\ y' = y
Halves == \\E i \\in 0..5 : x' = i \\div 2 /\\ y' = (y + (i % 2)) % 4
Apart == \\E i \\in 0..5 : x' = i % 2 /\\ y' = y
Past == \\E i \\in 1..3 : x' = 7 + i \\div 2 /\\ y' = 3
Next == Same \\/ Halves \\/ Same \\/ Apart \\/ Past
Keep == x <= 7
Inv == x <= 7
====
";
const REPEATS_CFG: &str =
    "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// States of a model compared, past which a graph is large enough
const LIMIT: usize = 2_000;

/// What one state's expansion made, in the order it made it, up to its first failure
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Made {
    kept: Vec<Vec<u64>>,
    /// The code of a pruned successor whose check fails, where the search leaves the state
    pruned: Vec<u32>,
    generated: u64,
}

/// The ordered walk's builds, each as many times as it was made
#[derive(Default)]
struct Walked {
    made: Made,
    /// Copies past the first of any build
    repeats: u64,
    /// Whether a build or a pruned successor's check failed, past which the search makes
    /// nothing
    left: bool,
    /// Whether a build failed, whose copies `successors` does not count
    failed: bool,
}

impl Walked {
    fn build(&mut self, ev: Event<'_>) {
        let Event::Build {
            mut copies,
            outcome,
            state,
            ..
        } = ev
        else {
            panic!("{ev:?}: an event the ordered walk does not report");
        };
        if self.left {
            return;
        }
        if let Outcome::Pruned { code: 1.. } = outcome {
            // the first copy already fails
            copies = 1;
        }
        self.repeats += copies as u64 - 1;
        self.made.generated += copies as u64;
        match outcome {
            Outcome::Kept => {
                let kept = std::iter::repeat_n(state.to_vec(), copies as usize);
                self.made.kept.extend(kept);
            }
            Outcome::Intermediate | Outcome::Pruned { code: 0 } => {}
            Outcome::Pruned { code } => {
                self.made.pruned.push(code);
                self.left = true;
            }
            Outcome::Failed { .. } | Outcome::Fork => {
                self.failed = true;
                self.left = true;
            }
        }
    }
}

/// The LIR interpreter's sink for either walk
#[derive(Default)]
struct Interpreted {
    made: Made,
    walked: Walked,
}

impl Sink for Interpreted {
    fn generated(&mut self) {
        self.made.generated += 1;
    }

    fn overflow(&mut self) {}

    fn emit(&mut self, state: Value) {
        let Value::Array(words) = state else {
            panic!("{state:?}: a state is an array of words");
        };
        let word = |w: Value| w.bits().expect("a word") as u64;
        self.made.kept.push(words.into_iter().map(word).collect());
    }

    fn pruned(&mut self, code: u32) {
        self.made.pruned.push(code);
    }

    fn trace(&mut self, ev: Event<'_>) -> Result<bool, Error> {
        self.walked.build(ev);
        Ok(false)
    }
}

fn module(name: &str, tla: &str, cfg: &str) -> VerifiedModule {
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let package = Fixture::load(name, tla, cfg)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .compile(request, CompileOptions::default())
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    package.lir().expect("a verdict's module").clone()
}

/// How much of what the walks may disagree on a comparison met
#[derive(Debug, Default)]
struct Met {
    kept: usize,
    pruned: usize,
    /// Multiplicity copies past the first in a single build
    repeats: u64,
    /// Consecutive identical kept successors emitted by a state
    consecutive: usize,
    /// States that make one successor again after another one
    apart: usize,
}

/// Synthetic model whose builds pack `copies > 1` for both kept and pruned successors,
/// exercising multiplicity expansion on the JIT and LIR interpreter walks
fn copies_module() -> VerifiedModule {
    let mut m = ModuleBuilder::new();
    let u = Ty::Int(Int::U64);
    let state = Ty::Array(Box::new(u.clone()), 1);
    let k = Ty::Int(Int::U32);
    m.set_init(1, vec![0], 1)
        .set_invariants(vec!["Small".into()], true);
    m.meta_mut().tlc_action_ids = vec![0, 1];
    m.meta_mut().pruned_checks = true;
    m.meta_mut().pruned_lowered = true;
    m.meta_mut().pruned_property = warpspec_abi::PRUNED_PROPERTY;
    m.meta_mut().pruned_truncated = warpspec_abi::PRUNED_TRUNCATED;
    m.add_abi_model_consts().unwrap();
    for (name, n) in [("W", 1), ("SLOTS", 2), ("MASK_WORDS", 1)] {
        m.add_u64_const(name, n).unwrap();
    }
    m.func("enabled", Ty::Array(Box::new(u.clone()), 1), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let mut b = f.body();
        let x = s.get().index(V::u64(0))?;
        let bits = V::select(x.lt(V::u64(3))?, V::u64(0b11), V::u64(0))?;
        b.ret(V::fill(bits, 1))
    })
    .unwrap();
    m.func("build", k.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let t = f.param("t", state.clone(), Pass::RefMut)?;
        let slot = f.param("k", k.clone(), Pass::Value)?.get();
        let mut b = f.body();
        let x = s.get().index(V::u64(0))?;
        b.assign(t.place().index(V::u64(0))?, x.wrapping_add(V::u64(1))?)?;
        let kept = V::u32((3 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::BUILT);
        let pruned = V::u32((2 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::CONSTRAINED);
        b.ret(V::select(slot.eq(V::u32(0))?, kept, pruned)?)
    })
    .unwrap();
    m.func("pruned", k.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let _slot = f.param("k", k.clone(), Pass::Value)?;
        let _cursor = f.param("c", Ty::Array(Box::new(u.clone()), 1), Pass::Ref)?;
        let mut b = f.body();
        let x = s.get().index(V::u64(0))?;
        b.ret(V::select(x.eq(V::u64(1))?, V::u32(1), V::u32(0))?)
    })
    .unwrap();
    m.func("successors", k.clone(), true, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let mut b = f.body();
        let n = b.let_val("n", V::u32(0))?;
        let x = s.get().index(V::u64(0))?;
        b.if_then(x.clone().lt(V::u64(3))?, |b| {
            let t = b.let_val("t", s.get())?;
            b.assign(
                t.place().index(V::u64(0))?,
                x.clone().wrapping_add(V::u64(1))?,
            )?;
            for _ in 0..3 {
                b.sink_generated()?;
                b.sink_emit(t.get())?;
            }
            b.assign(n.place(), V::u32(3))?;
            b.if_else(
                x.eq(V::u64(1))?,
                |b| {
                    b.sink_generated()?;
                    b.sink_pruned(V::u32(1))?;
                    b.assign(n.place(), V::u32(4))
                },
                |b| {
                    b.sink_generated()?;
                    b.sink_generated()?;
                    b.assign(n.place(), V::u32(5))
                },
            )
        })?;
        b.ret(n.get())
    })
    .unwrap();
    m.func("invariants_hold", k, false, |f| {
        let _s = f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(V::u32(0))
    })
    .unwrap();
    m.func("fingerprint", u, false, |f| {
        let s = f.param("s", state, Pass::Ref)?;
        f.body()
            .ret(s.get().index(V::u64(0))?.wrapping_add(V::u64(1))?)
    })
    .unwrap();
    verify(m.finish().unwrap()).unwrap()
}

/// Compares both walks of both engines over the states `m` reaches
fn compare(name: &str, m: &VerifiedModule, met: &mut Met) {
    let hosts = Hosts::new(m, None);
    let jit = CompiledModel::compile_in(m, &hosts).unwrap_or_else(|e| panic!("{name}: {e}"));
    let traced = TracedModel::compile_with(m, &hosts).unwrap_or_else(|e| panic!("{name}: {e}"));
    let interp = Interp::new(m).expect("the module's constants evaluate");
    let init = m.meta.init.chunks(jit.words()).map(<[u64]>::to_vec);
    let mut queue: VecDeque<Vec<u64>> = init.collect();
    let mut visited: HashSet<Vec<u64>> = queue.iter().cloned().collect();
    assert!(!queue.is_empty(), "{name}: no initial state");
    while let Some(s) = queue.pop_front() {
        let at = format!("{name}: state {s:x?}");
        let mut buf = StateBuf::new(jit.words());
        jit.successors(&s, &mut buf);
        let searched = Made {
            kept: buf.states().map(<[u64]>::to_vec).collect(),
            pruned: buf.pruned().iter().map(|p| p.code).collect(),
            generated: buf.generated_count(),
        };
        let mut walked = Walked::default();
        traced.walk(TraceWalk::Ordered, &s, &mut |ev| {
            walked.build(ev);
            ControlFlow::Continue(())
        });
        agree(&format!("{at} on the JIT"), &searched, &walked);

        let mut interpreted = Interpreted::default();
        for entry in ["successors", TraceWalk::Ordered.name()] {
            let words = s.iter().map(|&w| Value::Int(Int::U64, i128::from(w)));
            interp
                .call(
                    entry,
                    &mut [Value::Array(words.collect())],
                    Some(&mut interpreted),
                )
                .unwrap_or_else(|e| panic!("{at}: {entry}: {e}"));
        }
        assert_eq!(interpreted.made, searched, "{at}: the engines' searches");
        agree(
            &format!("{at} in the interpreter"),
            &searched,
            &interpreted.walked,
        );

        met.kept += searched.kept.len();
        met.pruned += searched.pruned.len();
        met.repeats += walked.repeats;
        let mut runs = searched.kept.clone();
        runs.dedup();
        met.consecutive += searched.kept.len() - runs.len();
        let distinct: HashSet<_> = runs.iter().collect();
        met.apart += usize::from(distinct.len() < runs.len());
        for t in searched.kept {
            if visited.len() < LIMIT && visited.insert(t.clone()) {
                queue.push_back(t);
            }
        }
    }
}

fn agree(at: &str, searched: &Made, walked: &Walked) {
    assert_eq!(walked.made.kept, searched.kept, "{at}: kept successors");
    assert_eq!(
        walked.made.pruned, searched.pruned,
        "{at}: failed checks of pruned ones"
    );
    if !walked.failed {
        assert_eq!(walked.made.generated, searched.generated, "{at}: generated");
    }
}

#[test]
fn the_search_and_the_ordered_walk_make_successors_in_one_order() {
    let mut met = Met::default();
    compare("Copies", &copies_module(), &mut met);
    compare(
        "Repeats",
        &module("Repeats", REPEATS, REPEATS_CFG),
        &mut met,
    );
    for stem in [
        "crates/ptx/fixtures/OrderedTrace",
        "specs/regress/FamilyCut",
        "specs/regress/PrunedKeptTrace",
        "specs/regress/PrunedUnshown",
        "specs/regress/SameLevel",
        "specs/regress/TracePruned",
    ] {
        let read = |ext| {
            let path = repo().join(stem).with_extension(ext);
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path:?}: {e}"))
        };
        let name = stem.rsplit('/').next().expect("a file name");
        compare(name, &module(name, &read("tla"), &read("cfg")), &mut met);
    }
    let Met {
        kept,
        pruned,
        repeats,
        consecutive,
        apart,
    } = met;
    assert!(
        kept > 100 && pruned > 0 && repeats > 0 && consecutive > 0 && apart > 0,
        "{met:?}"
    );
}
