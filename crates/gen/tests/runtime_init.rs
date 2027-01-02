//! Init as a run walks it, held to the states the compiler lists: every state in order with
//! its repeats, what the CONSTRAINTs say of each, and the place and site of the error that
//! ends the walk. The native walk and the LIR interpreter's must agree, whatever the size of
//! the blocks the states arrive in

use std::ops::ControlFlow;

use warpspec_abi::initial::{InitialEnd, InitialFault, InitialJudgment};
use warpspec_cranelift::Hosts;
use warpspec_cranelift::initial::InitialModel;
use warpspec_gen::pipeline::core_ir::{FaultSite, verify_core};
use warpspec_gen::pipeline::lower::init::{InitEnd, InitStage, InitStates};
use warpspec_gen::pipeline::lower::{init_states, lower_raw};
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::types::{CompiledArtifact, LowerError};
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, startup};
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

fn same_error(a: &FaultSite, b: &FaultSite) -> bool {
    (a.cause, &a.label, a.expr) == (b.cause, &b.label, b.expr)
}

impl Walked {
    /// Each fault at the first site that reports the same error, as the listing and the walk
    /// each have sites of their own
    fn settled(mut self, sites: &[FaultSite]) -> Self {
        let first = |f: InitialFault| InitialFault {
            kind: f.kind,
            site: f.site.map(|at| {
                let same = sites
                    .iter()
                    .position(|s| same_error(s, &sites[at as usize]));
                u32::try_from(same.unwrap()).unwrap()
            }),
        };
        for (_, judgment) in &mut self.states {
            if let InitialJudgment::Fault { fault, .. } = judgment {
                *fault = first(*fault);
            }
        }
        if let InitialEnd::Fault(fault) = &mut self.end {
            *fault = first(*fault);
        }
        self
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

/// What startup leaves of a check
fn started(name: &str, body: &str, cfg: &str) -> std::sync::Arc<StartupSnapshot> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{name}.tla"));
    let source =
        format!("---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets\n{body}\n====\n");
    std::fs::write(&spec, source).unwrap();
    std::fs::write(spec.with_extension("cfg"), format!("{cfg}\n")).unwrap();
    startup(
        &spec,
        &spec.with_extension("cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| match outcome {
            StartupOutcome::Ready(ready) => Ok(ready.snapshot().unwrap().clone()),
            StartupOutcome::Settled(_) => panic!("{name}: settled at startup"),
        },
    )
    .unwrap()
}

/// Why no run walks the Init of a check
fn declined(name: &str, body: &str) -> DeclineReason {
    let snapshot = started(name, body, INIT_NEXT);
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let input = snapshot.compiler_input(request).unwrap();
    let layout = infer_schema(analyze(&input, CompileOptions::default()).unwrap()).unwrap();
    match specialize(layout) {
        Err(LowerError::Declined(why)) => why,
        Err(other) => panic!("{name}: {other:?}"),
        Ok(core) => (verify_core(core).unwrap().program().initial.clone()).unwrap_err(),
    }
}

/// The listed states of a check, and the native and interpreted walks of each block size
fn walks(name: &str, body: &str, cfg: &str) -> Walked {
    let snapshot = started(name, body, cfg);
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let input = snapshot.compiler_input(request).unwrap();
    let facts = analyze(&input, CompileOptions::default()).unwrap();
    let core = verify_core(specialize(infer_schema(facts).unwrap()).unwrap()).unwrap();
    if let Err(why) = &core.program().initial {
        panic!("{name}: no walk of Init: {why:?}");
    }
    let sites = &core.program().sites;
    let expected = listed(&init_states(&core).unwrap()).settled(sites);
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
    let code = interp
        .call(INITIAL_STATES, &mut [], Some(&mut sink))
        .unwrap();
    let interpreted = Walked {
        states: sink.states,
        end: InitialEnd::from_code(word(&code)).unwrap(),
    }
    .settled(sites);
    assert_eq!(interpreted, expected, "{name}: interpreted");

    let native = InitialModel::compile(&m, &Hosts::default())
        .unwrap()
        .unwrap();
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
        }
        .settled(sites);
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
    let w = walks(
        "Raises",
        body,
        "INIT Init\nNEXT Next\nCONSTRAINTS Odd Small",
    );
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

#[test]
fn sets_too_large_to_write_out_keep_their_order() {
    let last = |w: &Walked| w.states.last().unwrap().0.clone();
    let functions = walks(
        "Functions",
        "VARIABLE f\nInit == f \\in [1..7 -> 1..4]\nNext == UNCHANGED f",
        INIT_NEXT,
    );
    assert_eq!(functions.states.len(), 16_384);
    assert_ne!(functions.states[0].0, last(&functions));
    let nested = walks(
        "Nested",
        "VARIABLES t, n\n\
         Init == /\\ t \\in (1..20) \\X [a: BOOLEAN, b: SUBSET {1, 2, 3}] \\X {\"p\", \"q\"}\n\
         \x20       /\\ n \\in 1..9\n\
         Next == UNCHANGED <<t, n>>",
        INIT_NEXT,
    );
    assert_eq!(nested.states.len(), 20 * 16 * 2 * 9);
}

#[test]
fn a_large_powerset_is_walked_by_size_and_then_by_member() {
    let whole = walks(
        "Powerset",
        "VARIABLE s\nInit == s \\in SUBSET (1..13)\nNext == UNCHANGED s",
        INIT_NEXT,
    );
    assert_eq!(whole.states.len(), 8192);
    let factor = walks(
        "Factor",
        "VARIABLE s\n\
         Init == s \\in {3, 1} \\X SUBSET (4..16)\n\
         Next == UNCHANGED s",
        INIT_NEXT,
    );
    assert_eq!(factor.states.len(), 2 * 8192);
    let subsets = walks(
        "Subsets",
        "VARIABLE s\nInit == s \\subseteq {\"m\"} \\cup {\"a\", \"b\", \"c\", \"d\", \"e\", \"f\", \"g\", \"h\", \"i\", \"j\", \"k\", \"l\"}\nNext == UNCHANGED s",
        INIT_NEXT,
    );
    assert_eq!(subsets.states.len(), 8192);
}

#[test]
fn a_filter_of_a_large_set_keeps_its_members_as_listed() {
    let w = walks(
        "Filtered",
        "VARIABLE f\n\
         Init == f \\in {g \\in [1..7 -> 1..4] : \\A i \\in 1..6 : g[i] <= g[i + 1]}\n\
         Next == UNCHANGED f",
        INIT_NEXT,
    );
    // multisets of size 7 over 4 values
    assert_eq!(w.states.len(), 120);
}

#[test]
fn quantifiers_of_init_visit_contexts_as_listed() {
    let w = walks(
        "Contexts",
        "VARIABLES x, y, f\n\
         Init == \\E a \\in 1..30, b \\in {3, 1, 2}, g \\in [1..2 -> 0..1] :\n\
         \x20         /\\ x = a + b\n\
         \x20         /\\ y = b\n\
         \x20         /\\ f = g\n\
         Next == UNCHANGED <<x, y, f>>",
        INIT_NEXT,
    );
    assert_eq!(w.states.len(), 30 * 3 * 4);
}

#[test]
fn a_known_filter_inside_a_product_keeps_its_rows_as_listed() {
    for (name, init, states) in [
        ("Tuples", "x \\in {y \\in 1..4 : y # 2} \\X (1..2)", 6),
        ("Records", "x \\in [a : {y \\in 1..4 : y # 2}, b : 1..2]", 6),
        ("Maps", "x \\in [1..2 -> {y \\in 1..4 : y # 2}]", 9),
        ("Meet", "x \\in [a : (1..4) \\cap (2..6), b : 1..2]", 6),
        ("Minus", "x \\in ((1..6) \\ {2, 3}) \\X (1..2)", 8),
        (
            "Powerset",
            "x \\in {s \\in SUBSET (1..10) : Cardinality(s) = 3} \\X (1..2)",
            240,
        ),
        (
            "Functions",
            "x \\in [a : {f \\in [1..4 -> 1..4] : f[1] = f[2]}, b : 1..2]",
            128,
        ),
        (
            "Outer",
            "\\E n \\in 1..3 : x \\in {y \\in 1..4 : y # n} \\X (1..2)",
            18,
        ),
    ] {
        let body = format!("VARIABLE x\nInit == {init}\nNext == UNCHANGED x");
        let w = walks(name, &body, INIT_NEXT);
        assert_eq!(w.end, InitialEnd::Complete, "{name}");
        assert_eq!(w.states.len(), states, "{name}");
    }
}

/// TLC asks the filter inside a product for a member before it gives out the row built from the
/// member before, so an error in the filter comes one row sooner than nested loops would give
#[test]
fn a_filter_inside_a_product_is_left_to_the_interpreter() {
    for (name, set) in [
        ("Tuples", "{D \\in SUBSET (1..3) : P(D)} \\X {1, 2}"),
        ("Records", "[a : {1, 2}, b : {D \\in SUBSET (1..3) : P(D)}]"),
        ("Maps", "[{1, 2} -> {D \\in SUBSET (1..3) : P(D)}]"),
    ] {
        let body = format!(
            "VARIABLES s, n\n\
             P(E) == IF E = {{3}} THEN 1 \\div 0 = 1 ELSE E # {{1}}\n\
             Init == n = 0 /\\ s \\in {set}\n\
             Next == UNCHANGED <<s, n>>"
        );
        let why = declined(name, &body);
        assert!(
            matches!(
                why,
                DeclineReason::UnsupportedFeature { .. } | DeclineReason::IdentitySensitive { .. }
            ),
            "{name}: {why:?}"
        );
    }
}
