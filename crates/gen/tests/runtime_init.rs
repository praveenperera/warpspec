//! Init as a run walks it, held to the states the compiler lists: every state in order with
//! its repeats, what the CONSTRAINTs say of each, and the place and site of the error that
//! ends the walk. The native walk and the LIR interpreter's must agree, whatever the size of
//! the blocks the states arrive in

use std::ops::ControlFlow;

use warpspec_abi::initial::{InitialEnd, InitialFault, InitialJudgment};
use warpspec_cranelift::Hosts;
use warpspec_cranelift::initial::InitialModel;
use warpspec_gen::pipeline::core_ir::verify_core;
use warpspec_gen::pipeline::lower::init::{InitEnd, InitStage, InitStates};
use warpspec_gen::pipeline::lower::{init_states, lower_raw};
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::types::CompiledArtifact;
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::Int;
use warpspec_lir::verify::{INITIAL_CONSTRAINT, INITIAL_STATES};

/// What a run sees of Init, in order
#[derive(Debug, PartialEq, Eq)]
struct Walked {
    states: Vec<(Vec<u64>, InitialJudgment)>,
    end: InitialEnd,
}

/// What a check does with the initial states, as the search does: it stops at the first
/// CONSTRAINT that raises
fn listed(init: &InitStates) -> Walked {
    let mut rows: Vec<(u32, Vec<u64>, InitialJudgment)> = (init.at.iter())
        .zip(init.kept())
        .map(|(at, words)| (*at, words.to_vec(), InitialJudgment::Keep))
        .collect();
    rows.extend(init.pruned.iter().map(|p| {
        let words = p.words.clone().expect("a pruned state the layout holds");
        (p.at, words, InitialJudgment::Prune)
    }));
    let end = match &init.end {
        InitEnd::Complete => InitialEnd::Complete,
        InitEnd::Fault(f) => {
            let fault = InitialFault {
                kind: f.fault,
                site: Some(f.site.0),
            };
            match &f.stage {
                InitStage::Init => InitialEnd::Fault(fault),
                InitStage::Constraint { index, state } => {
                    let index = u32::try_from(*index).unwrap();
                    rows.push((
                        f.after,
                        state.clone(),
                        InitialJudgment::Fault { index, fault },
                    ));
                    InitialEnd::Stopped
                }
            }
        }
        InitEnd::View { .. } => panic!("no case has a VIEW"),
    };
    rows.sort_by_key(|(at, ..)| *at);
    assert!((0u32..).zip(&rows).all(|(i, (at, ..))| i == *at));
    Walked {
        states: rows.into_iter().map(|(_, words, j)| (words, j)).collect(),
        end,
    }
}

fn words(v: &Value) -> Vec<u64> {
    let Value::Array(xs) = v else {
        panic!("a state that is no array: {v:?}")
    };
    (xs.iter())
        .map(|x| u64::try_from(x.bits().unwrap()).unwrap())
        .collect()
}

fn word(v: &Value) -> u64 {
    u64::try_from(v.bits().unwrap()).unwrap()
}

struct Collect<'a> {
    judge: &'a dyn Fn(&[u64]) -> InitialJudgment,
    states: Vec<(Vec<u64>, InitialJudgment)>,
}

impl Collect<'_> {
    fn take(&mut self, state: &[u64]) -> ControlFlow<()> {
        let judgment = (self.judge)(state);
        self.states.push((state.to_vec(), judgment));
        match judgment {
            InitialJudgment::Keep | InitialJudgment::Prune => ControlFlow::Continue(()),
            InitialJudgment::Fault { .. } => ControlFlow::Break(()),
        }
    }
}

impl Sink for Collect<'_> {
    fn generated(&mut self) {
        panic!("a successor in Init")
    }
    fn overflow(&mut self) {
        panic!("a successor's overflow in Init")
    }
    fn emit(&mut self, _: Value) {
        panic!("a successor in Init")
    }
    fn pruned(&mut self, _: u32) {
        panic!("a pruned successor in Init")
    }
    fn initial(&mut self, state: Value) -> Result<bool, Error> {
        Ok(self.take(&words(&state)).is_break())
    }
}

/// The listed states of a check, and the native and interpreted walks of each block size
fn walks(name: &str, body: &str, cfg: &str) -> Walked {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{name}.tla"));
    let source =
        format!("---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets\n{body}\n====\n");
    std::fs::write(&spec, source).unwrap();
    std::fs::write(spec.with_extension("cfg"), format!("{cfg}\n")).unwrap();
    let snapshot = startup(
        &spec,
        &spec.with_extension("cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| match outcome {
            StartupOutcome::Ready(ready) => Ok(ready.snapshot().unwrap().clone()),
            StartupOutcome::Settled(_) => panic!("{name}: settled at startup"),
        },
    )
    .unwrap();
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let input = snapshot.compiler_input(request).unwrap();
    let facts = analyze(&input, CompileOptions::default()).unwrap();
    let core = verify_core(specialize(infer_schema(facts).unwrap()).unwrap()).unwrap();
    if let Err(why) = &core.program().initial {
        panic!("{name}: no walk of Init: {why:?}");
    }
    let expected = listed(&init_states(&core).unwrap());
    let (CompiledArtifact::Verdict(m), _) = lower_raw(&core).unwrap() else {
        panic!("{name}: a probe")
    };

    let interp = Interp::new(m.module()).unwrap();
    let judge = |s: &[u64]| {
        let state = s.iter().map(|w| Value::int(Int::U64, i128::from(*w)));
        let mut args = [Value::Array(state.collect())];
        let code = interp.call(INITIAL_CONSTRAINT, &mut args, None).unwrap();
        InitialJudgment::from_code(word(&code)).unwrap()
    };
    let mut sink = Collect {
        judge: &judge,
        states: Vec::new(),
    };
    let code = interp.call(INITIAL_STATES, &mut [], Some(&mut sink)).unwrap();
    let interpreted = Walked {
        states: sink.states,
        end: InitialEnd::from_code(word(&code)).unwrap(),
    };
    assert_eq!(interpreted, expected, "{name}: interpreted");

    let native = InitialModel::compile(&m, &Hosts::default()).unwrap().unwrap();
    for block in [1, 2, 3, 64] {
        let judge = |s: &[u64]| native.judge(s).unwrap();
        let mut sink = Collect {
            judge: &judge,
            states: Vec::new(),
        };
        let end = native
            .walk(block, &mut |states| {
                assert!(!states.is_empty() && states.len() <= block * m.meta.words as usize);
                (states.chunks_exact(m.meta.words as usize)).try_for_each(|s| sink.take(s))
            })
            .unwrap();
        let native = Walked {
            states: sink.states,
            end,
        };
        assert_eq!(native, expected, "{name}: native, in blocks of {block}");
    }
    expected
}

const INIT_NEXT: &str = "INIT Init\nNEXT Next";

#[test]
fn every_initial_state_arrives_in_order_with_its_repeats() {
    let w = walks(
        "Repeats",
        "VARIABLES x, y\n\
         Init == (x = 1 /\\ y \\in {3, 2}) \\/ (x \\in {1, 0} /\\ y = 2)\n\
         Next == UNCHANGED <<x, y>>",
        INIT_NEXT,
    );
    assert_eq!(w.end, InitialEnd::Complete);
    assert_eq!(w.states.len(), 4);
    // x = 1, y = 2 comes from both disjuncts
    assert_eq!(w.states[0], w.states[3]);
    assert_ne!(w.states[0], w.states[1]);
    assert_ne!(w.states[0], w.states[2]);
}

#[test]
fn an_error_in_init_keeps_the_states_before_it() {
    let w = walks(
        "LateFault",
        "VARIABLE x\nInit == x = 1 \\/ x = 2 \\/ x = 1 \\div 0\nNext == UNCHANGED x",
        INIT_NEXT,
    );
    assert_eq!(w.states.len(), 2);
    assert!(matches!(w.end, InitialEnd::Fault(f) if f.kind.raised().is_some()));
}

#[test]
fn constraints_answer_for_each_state_as_listed() {
    let body = "VARIABLE x\nInit == x \\in 0..4\nNext == UNCHANGED x\n\
                Odd == x % 2 = 1\nSmall == 10 \\div (3 - x) > 0";
    let w = walks("Pruned", body, "INIT Init\nNEXT Next\nCONSTRAINT Odd");
    let judged: Vec<_> = w.states.iter().map(|(_, j)| *j).collect();
    use InitialJudgment::{Fault, Keep, Prune};
    assert_eq!(judged, [Prune, Keep, Prune, Keep, Prune]);

    // the second constraint raises on x = 3, which the first keeps
    let w = walks("Raises", body, "INIT Init\nNEXT Next\nCONSTRAINTS Odd Small");
    assert_eq!(w.end, InitialEnd::Stopped);
    assert_eq!(w.states.len(), 4);
    assert!(matches!(w.states[3].1, Fault { index: 1, .. }));
}

#[test]
fn structured_values_are_stored_as_listed() {
    let w = walks(
        "Structured",
        "VARIABLES f, s, r\n\
         Init == /\\ f \\in [1..2 -> {\"a\", \"b\"}]\n\
         \x20       /\\ s \\in {<<>>, <<1>>, <<2, 1>>}\n\
         \x20       /\\ r \\in [up: BOOLEAN, left: SUBSET {1, 2}]\n\
         Next == UNCHANGED <<f, s, r>>",
        INIT_NEXT,
    );
    assert_eq!(w.end, InitialEnd::Complete);
    assert_eq!(w.states.len(), 4 * 3 * 8);
}
