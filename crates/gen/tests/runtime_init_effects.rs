//! What Init prints, sets and reads as a run walks it: in TLC's order, in a loop or not, and
//! each state judged before the walk goes on

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ops::ControlFlow;

use warpspec_abi::initial::{InitialEnd, InitialJudgment};
use warpspec_cranelift::Hosts;
use warpspec_cranelift::initial::InitialModel;
use warpspec_gen::pipeline::core_ir::{InitialSource, verify_core};
use warpspec_gen::pipeline::lower::lower_raw;
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::types::CompiledArtifact;
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
use warpspec_lir::cpu::RuntimeHooks;

#[derive(Default)]
struct World {
    registers: BTreeMap<i64, i64>,
    line: String,
    log: Vec<String>,
}

thread_local! {
    static WORLD: RefCell<World> = RefCell::default();
}

fn world<T>(f: impl FnOnce(&mut World) -> T) -> T {
    WORLD.with_borrow_mut(f)
}

extern "C" fn level() -> i64 {
    unreachable!("no case reads the level")
}
extern "C" fn reg_has(fx: u64, _at: u64, i: i64) -> bool {
    assert_eq!(fx, 0);
    world(|w| w.registers.contains_key(&i))
}
extern "C" fn reg_get(fx: u64, _at: u64, i: i64) -> i64 {
    assert_eq!(fx, 0);
    world(|w| w.registers[&i])
}
extern "C" fn reg_set(on: bool, fx: u64, _at: u64, i: i64, v: i64) -> u64 {
    assert_eq!((on, fx), (true, 0));
    world(|w| {
        w.registers.insert(i, v);
        w.log.push(format!("set {i} {v}"));
    });
    0
}
extern "C" fn pr_begin(on: bool, fx: u64, _at: u64) -> u64 {
    assert_eq!((on, fx), (true, 0));
    0
}
extern "C" fn pr_text(tok: u64, _on: bool, word: u64, n: u32) -> u64 {
    let bytes = &word.to_le_bytes()[..n as usize];
    world(|w| w.line.push_str(std::str::from_utf8(bytes).unwrap()));
    tok
}
extern "C" fn pr_int(tok: u64, _on: bool, v: i64) -> u64 {
    world(|w| w.line.push_str(&v.to_string()));
    tok
}
extern "C" fn pr_next(tok: u64, _on: bool) -> u64 {
    world(|w| w.line.push(' '));
    tok
}
extern "C" fn pr_end(_tok: u64, _on: bool) -> u64 {
    world(|w| {
        let line = std::mem::take(&mut w.line);
        w.log.push(format!("print {line}"));
    });
    0
}
extern "C" fn expand_begin() -> u64 {
    unreachable!("Init expands no state")
}
extern "C" fn draw(_fx: u64, _bound: u32) -> u32 {
    unreachable!("no case draws")
}

const HOOKS: RuntimeHooks = RuntimeHooks {
    level,
    reg_has,
    reg_get,
    reg_set,
    pr_begin,
    pr_text,
    pr_int,
    pr_next,
    pr_end,
    expand_begin,
    draw,
};

struct Ran {
    source: InitialSource,
    states: Vec<Vec<u64>>,
    /// Each effect, and each state as it is generated with what the CONSTRAINT said of it
    log: Vec<String>,
    end: InitialEnd,
    labels: Vec<String>,
}

/// Walks Init from the registers `from`
fn run(name: &str, body: &str, cfg: &str, from: &[(i64, i64)]) -> Ran {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{name}.tla"));
    let source = format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\n{body}\n====\n");
    std::fs::write(&spec, source).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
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
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));
    let input = snapshot.compiler_input(request).unwrap();
    let facts = analyze(&input, CompileOptions::default()).unwrap();
    let core = verify_core(specialize(infer_schema(facts).unwrap()).unwrap()).unwrap();
    let initial = match &core.program().initial {
        Ok(initial) => initial,
        Err(why) => panic!("{name}: no walk of Init: {why:?}"),
    };
    assert!(initial.calls_runtime(), "{name}");
    let source = initial.source();
    let labels = (core.program().sites.iter())
        .map(|s| s.label.clone())
        .collect();
    let (CompiledArtifact::Verdict(m), _) = lower_raw(&core).unwrap() else {
        panic!("{name}: a probe")
    };
    let hosts = Hosts::new(m.module(), Some(HOOKS.into()));
    let native = InitialModel::compile(&m, &hosts).unwrap().unwrap();
    world(|w| {
        *w = World {
            registers: from.iter().copied().collect(),
            ..World::default()
        }
    });
    let mut states = Vec::new();
    let end = native
        .walk(1, &mut |state| {
            world(|w| w.log.push("state".into()));
            states.push(state.to_vec());
            let judgment = native.judge(state).unwrap();
            world(|w| w.log.push(format!("{judgment:?}")));
            match judgment {
                InitialJudgment::Keep | InitialJudgment::Prune => ControlFlow::Continue(()),
                InitialJudgment::Fault { .. } => ControlFlow::Break(()),
            }
        })
        .unwrap();
    Ran {
        source,
        states,
        log: world(|w| std::mem::take(&mut w.log)),
        end,
        labels,
    }
}

#[test]
fn init_counts_in_a_register_as_it_goes() {
    let r = run(
        "Counted",
        "VARIABLE s\nASSUME TLCSet(1, 0)\n\
         Init == \\E n \\in 1..40 : TLCSet(1, TLCGet(1) + 1) /\\ s = n * 10 + TLCGet(1)\n\
         Next == UNCHANGED s",
        "",
        &[(1, 0)],
    );
    assert_eq!(r.source, InitialSource::Registers);
    assert_eq!(r.end, InitialEnd::Complete);
    assert_eq!(r.states.len(), 40);
    let want: Vec<_> = (1..=40)
        .flat_map(|n| [format!("set 1 {n}"), "state".into(), "Keep".into()])
        .collect();
    assert_eq!(r.log, want);
}

#[test]
fn a_constraint_acts_on_a_state_before_init_goes_on() {
    let r = run(
        "Interleaved",
        "VARIABLE x\n\
         Init == x \\in 1..3 /\\ PrintT(<<\"made\", x>>)\n\
         Next == UNCHANGED x\n\
         Odd == TLCSet(7, x) /\\ x % 2 = 1",
        "CONSTRAINT Odd",
        &[],
    );
    assert_eq!(r.source, InitialSource::Model);
    let want: Vec<String> = [(1, "Keep"), (2, "Prune"), (3, "Keep")]
        .into_iter()
        .flat_map(|(x, judged)| {
            [
                format!("print <<\"made\", {x}>>"),
                "state".into(),
                format!("set 7 {x}"),
                judged.into(),
            ]
        })
        .collect();
    assert_eq!(r.log, want);
}

#[test]
fn a_register_no_path_has_set_fails_where_it_is_read() {
    let r = run(
        "Unset",
        "VARIABLE x\n\
         Init == \\/ x = 1\n\
         \x20       \\/ TLCSet(3, 5) /\\ x = TLCGet(3)\n\
         \x20       \\/ x = TLCGet(4)\n\
         \x20       \\/ TLCSet(4, 1) /\\ x = 9\n\
         Next == UNCHANGED x",
        "",
        &[],
    );
    assert_eq!(r.log, ["state", "Keep", "set 3 5", "state", "Keep"]);
    let InitialEnd::Fault(fault) = r.end else {
        panic!("{:?}", r.end)
    };
    assert!(fault.kind.raised().is_some());
    let label = &r.labels[fault.site.unwrap() as usize];
    assert!(label.contains("is not set"), "{label}");
}
