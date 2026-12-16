use std::{
    collections::{HashSet, VecDeque},
    fs,
};
use warpspec_gen::direct_lir::{self, lower, stage_model};
use warpspec_lir::{
    Dialect, GpuModule, VerifiedModule,
    gpu::Kind,
    interp::{Interp, Sink, Value},
    ir::{ArenaFn, HostFn, Int},
    opt::optimize,
    verify,
};

/// The optimizer's output for `m`, verified in turn; the optimizer takes the raw module because
/// a verified one carries the trace walks verification appends, which verifying again refuses
fn optimized(m: &VerifiedModule) -> VerifiedModule {
    verify(optimize(&m.clone().into_module())).expect("the optimized module verifies")
}

/// `m` as the GPU emitters take it
fn gpu_module(m: &VerifiedModule) -> GpuModule<warpspec_lir::VerdictReady> {
    GpuModule::try_from(m.clone()).expect("a GPU module")
}

#[derive(Debug, Default, PartialEq)]
struct Events {
    generated: usize,
    overflow: usize,
    states: Vec<Value>,
    pruned: Vec<u32>,
}
impl Sink for Events {
    fn generated(&mut self) {
        self.generated += 1
    }
    fn overflow(&mut self) {
        self.overflow += 1
    }
    fn emit(&mut self, s: Value) {
        self.states.push(s)
    }
    fn pruned(&mut self, _: u32) {
        panic!("unexpected pruned check")
    }
}
fn stage(body: &str, cfg: &str, flags: &[&str]) -> (warpspec_gen::Model, warpspec_gen::Report) {
    let d = tempfile::tempdir().unwrap();
    let file = |ext: &str| d.path().join(format!("Main.{ext}"));
    fs::write(
        file("tla"),
        format!("---- MODULE Main ----\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(file("cfg"), format!("INIT Init\nNEXT Next\n{cfg}\n")).unwrap();
    stage_model(
        ["gen".into(), file("tla"), file("cfg"), file("rs")]
            .into_iter()
            .chain(flags.iter().map(Into::into)),
    )
    .unwrap()
}
fn state(words: &[u64]) -> Value {
    Value::Array(
        words
            .iter()
            .map(|&w| Value::int(Int::U64, w.into()))
            .collect(),
    )
}
fn compare(body: &str, cfg: &str, flags: &[&str]) -> (usize, usize, usize) {
    let (model, _) = stage(body, cfg, flags);
    compare_staged(&model)
}
fn compare_staged(model: &warpspec_gen::Model) -> (usize, usize, usize) {
    let direct = lower(model).unwrap();
    let optimized = optimized(&direct);
    assert_eq!(direct.meta, optimized.meta);
    assert_eq!(direct.intern, optimized.intern);
    if !direct.meta.pruned_checks && direct.intern.is_none() {
        for dialect in [Dialect::Cuda, Dialect::Msl] {
            let gpu = warpspec_lir::lower_module(direct.clone(), "Main", dialect).unwrap();
            assert_eq!(gpu.meta.words, model.layout.words);
            let optimized = warpspec_lir::lower_module(optimized.clone(), "Main", dialect).unwrap();
            assert_eq!(gpu.meta, optimized.meta);
            assert_eq!(gpu.live_off, optimized.live_off);
            assert!(!gpu.code.is_empty());
        }
    }
    walk(&direct, &optimized, model.slots.len())
}
fn walk(
    direct: &VerifiedModule,
    optimized: &VerifiedModule,
    slots: usize,
) -> (usize, usize, usize) {
    let check_jit = (!direct.meta.pruned_checks).then(|| {
        let jit = warpspec_cranelift::CompiledModel::compile(direct).unwrap();
        let reference = warpspec_cranelift::CompiledModel::compile(optimized).unwrap();
        let traces = warpspec_cranelift::TracedModel::compile(direct).unwrap();
        let optimized_traces = warpspec_cranelift::TracedModel::compile(optimized).unwrap();
        move |s: &[u64]| {
            let trace = |tr: &warpspec_cranelift::TracedModel| {
                let mut edges = vec![];
                tr.traced_successors(s, &mut |k, t| edges.push((k, t.to_vec())));
                (edges, tr.first_failure(s, None))
            };
            assert_eq!(trace(&traces), trace(&optimized_traces));
            let mut a = warpspec_cranelift::StateBuf::new(direct.meta.words as usize);
            let mut b = warpspec_cranelift::StateBuf::new(direct.meta.words as usize);
            assert_eq!(jit.successors(s, &mut a), reference.successors(s, &mut b));
            assert_eq!(a.words(), b.words());
            assert_eq!(jit.invariants_hold(s), reference.invariants_hold(s));
            assert_eq!(jit.fingerprint(s), reference.fingerprint(s));
        }
    });
    let a = Interp::new(direct).unwrap();
    let b = Interp::new(optimized).unwrap();
    let mut queue: VecDeque<_> = direct
        .meta
        .init
        .chunks_exact(direct.meta.words as usize)
        .map(state)
        .collect();
    let mut seen = HashSet::new();
    let mut failures = 0;
    let mut faults = 0;
    while let Some(s) = queue.pop_front() {
        if !seen.insert(s.clone()) {
            continue;
        }
        assert!(seen.len() <= 1024);
        if let Some(check) = &check_jit {
            let Value::Array(xs) = &s else { unreachable!() };
            check(
                &xs.iter()
                    .map(|x| u64::try_from(x.bits().unwrap()).unwrap())
                    .collect::<Vec<_>>(),
            );
        }
        let same = |name: &str, mut args: Vec<Value>| {
            let mut copy = args.clone();
            let x = a.call(name, &mut args, None).unwrap();
            let y = b.call(name, &mut copy, None).unwrap();
            assert_eq!((name, &x, args), (name, &y, copy));
            x
        };
        if direct.meta.symmetry {
            same("canon", vec![s.clone()]);
        }
        for name in ["fingerprint", "fingerprint_hi", "enabled"] {
            same(name, vec![s.clone()]);
        }
        if let warpspec_lir::ir::Liveness::Lowered(l) = &direct.live {
            let warpspec_lir::ir::Liveness::Lowered(r) = &optimized.live else {
                panic!("missing optimized atoms")
            };
            assert_eq!(l.tables, r.tables);
            let empty = state(&vec![0; l.state_words() as usize]);
            same("live_init", vec![s.clone(), empty.clone()]);
            if direct.meta.view {
                same("live_tableau", vec![s.clone(), empty]);
            }
            for init in [false, true] {
                same(
                    "live_state",
                    vec![
                        s.clone(),
                        Value::Bool(init),
                        state(&vec![0; l.state_words() as usize]),
                    ],
                );
                for t in &seen {
                    same(
                        "live_step",
                        vec![
                            s.clone(),
                            t.clone(),
                            Value::Bool(init),
                            state(&vec![0; l.step_words() as usize]),
                        ],
                    );
                }
            }
        }
        let zero = Value::int(Int::U32, 0);
        failures += usize::from(same("invariants_hold", vec![s.clone()]) != zero);
        for k in 1..=direct.meta.invariant_names.len() {
            same(
                "invariant_failed",
                vec![s.clone(), Value::int(Int::U32, k as i128)],
            );
        }
        for k in 0..slots {
            let args = vec![s.clone(), s.clone(), Value::int(Int::U32, k as i128)];
            same("build", args.clone());
            faults += usize::from(same("fault", args) != zero);
        }
        let run = |it: &Interp<'_>| {
            let mut ev = Events::default();
            let n = it
                .call("successors", &mut [s.clone()], Some(&mut ev))
                .unwrap();
            assert_eq!(n.bits(), Some(ev.generated as u128));
            ev
        };
        let ev = run(&a);
        assert_eq!(ev, run(&b));
        queue.extend(ev.states);
    }
    (seen.len(), failures, faults)
}
#[test]
fn boolean_toggle() {
    assert_eq!(
        compare(
            r"VARIABLE x
Init == x = FALSE
Next == x' = ~x
OK == ~x",
            "INVARIANT OK",
            &[]
        ),
        (2, 1, 0)
    );
}
#[test]
fn counter() {
    assert_eq!(
        compare(
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 4 /\ x' = x+1
OK == x # 3",
            "INVARIANT OK",
            &[]
        )
        .0,
        5
    );
}
#[test]
fn view() {
    assert_eq!(
        compare(
            r"VARIABLES x,y
Init == /\ x = TRUE /\ y = FALSE
Next == /\ x' = y /\ y' = ~x
Key == x",
            "VIEW Key",
            &[]
        ),
        (4, 0, 0)
    );
}
#[test]
fn constraints() {
    assert_eq!(
        compare(
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x+1
Bound == x <= 4
Act == x' # 3",
            "CONSTRAINT Bound\nACTION_CONSTRAINT Act",
            &[]
        )
        .0,
        3
    );
}
#[test]
fn overflow() {
    assert_eq!(
        compare(
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x+1",
            "",
            &["--int-bits", "2"]
        ),
        (4, 0, 1)
    );
}
#[test]
fn evaluation_fault() {
    assert_eq!(
        compare(
            r#"EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\ x' = x+1 /\ Assert(x < 2, "stop")"#,
            "",
            &[]
        )
        .0,
        3
    );
}
fn wide(words: usize, slots: usize) -> String {
    let bits = words * 64;
    let actions = (1..=slots)
        .map(|i| format!(r"\/ f' = [f EXCEPT ![{i}] = ~@]"))
        .collect::<Vec<_>>()
        .join("\n    ");
    format!(
        r"EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..{bits} |-> FALSE]
Next ==
    {actions}
OK == ~f[1]"
    )
}
#[test]
fn wide_states() {
    for w in 1..=19 {
        let spec = wide(w, 2);
        let (m, _) = stage(&spec, "INVARIANT OK", &[]);
        assert_eq!(m.layout.words, w);
        assert_eq!(compare(&spec, "INVARIANT OK", &[]), (4, 2, 0));
    }
}
#[test]
fn wide_value_dispatch_matches_tlc() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            for width in [12, 18] {
                let entries = width * 2;
                let actions = (1..=513)
                    .map(|i| format!(r"\/ f' = [f EXCEPT ![1] = {i}]"))
                    .collect::<Vec<_>>()
                    .join("\n            ");
                let spec = format!(
                    r"EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..{entries} |-> 0]
Next == /\ f[1] = 0
        /\ (
            {actions}
           )
Value == CASE f[1] = 0 -> 0 [] f[1] = 1 -> 1 [] OTHER -> 2
OK == Value <= 2"
                );
                let (m, _) = stage(
                    &spec,
                    "INVARIANT OK\nCHECK_DEADLOCK FALSE",
                    &["--int-bits", "32"],
                );
                assert_eq!((m.layout.words, m.slots.len()), (width, 513));
                let module = lower(&m).unwrap();
                for dialect in [Dialect::Cuda, Dialect::Msl] {
                    let gpu = warpspec_lir::lower_module(module.clone(), "Wide", dialect).unwrap();
                    assert_eq!(gpu.meta.words, width);
                    assert!(!gpu.code.is_empty());
                }
                assert!(
                    !warpspec_ptx::emit(
                        &gpu_module(&module),
                        warpspec_ptx::Target::new(89).unwrap()
                    )
                    .unwrap()
                    .is_empty()
                );
                let init = vec![0; width];
                for module in [&module, &optimized(&module)] {
                    let jit = warpspec_cranelift::CompiledModel::compile(module).unwrap();
                    let traced = warpspec_cranelift::TracedModel::compile(module).unwrap();
                    let mut buf = warpspec_cranelift::StateBuf::new(width);
                    jit.successors(&init, &mut buf);
                    let mut edges = vec![];
                    traced.traced_successors(&init, &mut |k, s| edges.push((k, s.to_vec())));
                    assert_eq!(edges.len(), 513);
                    assert_eq!(buf.words().len(), 513 * width);
                    let mut ev = Events::default();
                    let n = Interp::new(module)
                        .unwrap()
                        .call("successors", &mut [state(&init)], Some(&mut ev))
                        .unwrap();
                    assert_eq!(n.bits(), Some(513));
                    assert_eq!((ev.generated, ev.states.len(), ev.overflow), (513, 513, 0));
                    for (i, x) in ev.states.iter().enumerate() {
                        let mut words = vec![0; width];
                        words[0] = i as u64 + 1;
                        assert_eq!(*x, state(&words));
                        assert_eq!(edges[i].1, words);
                        assert_eq!(&buf.words()[i * width..(i + 1) * width], words);
                        assert_eq!(jit.invariants_hold(&words), 0);
                    }
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
#[test]
fn packed_aggregates() {
    assert_eq!(
        compare(
            r"EXTENDS Naturals, FiniteSets
VARIABLES x, y
Init == /\ x = [a |-> TRUE, b |-> FALSE] /\ y = {1}
Next == /\ x' = [a |-> x.b, b |-> x.a]
        /\ y' = IF x.a THEN {1,2} ELSE {1}
OK == Cardinality(y) = 1",
            "INVARIANT OK",
            &[]
        ),
        (2, 1, 0)
    );
}
#[test]
fn sparse() {
    assert_eq!(
        compare(
            r"EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = {1, 4000}
Next == UNCHANGED x
TypeOK == /\ x \subseteq 1..10000 /\ Cardinality(x) <= 3
OK == Cardinality(x) = 2",
            "INVARIANT TypeOK OK",
            &[]
        ),
        (1, 0, 0)
    );
}
#[test]
fn sequence() {
    assert_eq!(
        compare(
            r"EXTENDS Naturals, Sequences
VARIABLE x
Init == x = <<1,2>>
Next == x' = <<x[2],x[1]>>
OK == Head(x) = 1",
            "INVARIANT OK",
            &[]
        ),
        (2, 1, 0)
    );
}
#[test]
fn symmetry() {
    assert_eq!(
        compare(
            r"EXTENDS TLC
CONSTANTS A,B
VARIABLE x
Init == x \in {A,B}
Next == x' \in {A,B}
Sym == Permutations({A,B})
OK == x = A",
            "CONSTANTS A = A B = B\nSYMMETRY Sym\nINVARIANT OK",
            &[]
        ),
        (2, 1, 0)
    );
}
#[test]
fn liveness() {
    assert_eq!(
        compare(
            r"VARIABLE x
Init == x = FALSE
Next == x' = ~x
Progress == []<>x
Changes == [][x' # x]_x",
            "PROPERTY Progress Changes",
            &[]
        ),
        (2, 0, 0)
    );
}

#[test]
fn view_with_temporal_checks() {
    let (m, _) = stage(
        r"VARIABLE x
Init == x = FALSE
Next == x' = ~x
Key == x
Starts == ~x
Progress == []<>x
OK == ~x",
        "VIEW Key\nPROPERTY Starts Progress\nINVARIANT OK",
        &[],
    );
    assert!(m.view.is_some() && !m.live.inits.is_empty());
    assert_eq!(compare_staged(&m), (2, 1, 0));
}

#[test]
fn interned_quantifiers() {
    use warpspec_cranelift::Arena;
    let d = tempfile::tempdir().unwrap();
    let file = |ext: &str| d.path().join(format!("Main.{ext}"));
    fs::write(
        file("tla"),
        r"---- MODULE Main ----
EXTENDS Naturals
VARIABLE x
Init == x = {1, 2, 3}
Next == UNCHANGED x
Some == \E i \in x : i = 2
All == \A i \in x : i # 3
====",
    )
    .unwrap();
    fs::write(file("cfg"), "INIT Init\nNEXT Next\nINVARIANT Some All").unwrap();
    let (m, _) = warpspec_gen::direct_lir::stage_with_handles(
        ["gen".into(), file("tla"), file("cfg"), file("rs")],
        &["x"],
    )
    .unwrap();
    let direct = lower(&m).unwrap();
    let optimized = optimized(&direct);
    assert_eq!(direct.intern, optimized.intern);
    let run = |module: &VerifiedModule| {
        let mut host = CorpusHost {
            arena: Some(Arena::new(module.intern.as_ref().unwrap())),
            events: Events::default(),
            rt: TestRuntime::default(),
        };
        let it = Interp::new(module).unwrap();
        let s = state(&module.meta.init);
        let inv = it
            .call("invariants_hold", &mut [s.clone()], Some(&mut host))
            .unwrap();
        let n = it.call("successors", &mut [s], Some(&mut host)).unwrap();
        (inv.bits(), n.bits(), host.events)
    };
    assert_eq!(run(&direct), run(&optimized));
    assert_eq!(
        run(&direct),
        (
            Some(2),
            Some(1),
            Events {
                generated: 1,
                overflow: 0,
                pruned: vec![],
                states: vec![state(&direct.meta.init)]
            }
        )
    );
}
#[test]
fn sparse_insert_remove() {
    let (m, _) = stage(
        r"EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = {4000}
Next == \/ x' = x \cup {1}
        \/ x' = x \ {1}
TypeOK == /\ x \subseteq 1..10000 /\ Cardinality(x) <= 3
OK == 1 \notin x",
        "INVARIANT TypeOK OK",
        &[],
    );
    assert!(m.layout.vars[0].1.holds_sparse());
    assert!(!m.sparse.build.is_empty());
    assert!(!m.sparse.keep.is_empty());
    assert_eq!(compare_staged(&m), (2, 1, 0));
}
#[test]
fn nullable_record() {
    assert_eq!(
        compare(
            r"CONSTANT None
VARIABLE x
Init == x = None
Next == x' = IF x = None THEN [a |-> TRUE] ELSE None
OK == x = None",
            "CONSTANT None = None\nINVARIANT OK",
            &[]
        ),
        (2, 1, 0)
    );
}

#[test]
fn regression_specs() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/regress");
    for (spec, cfg, count) in [
        ("LiveCounter", "LiveCounterUnfair", 4),
        ("LiveCounter", "LiveCounter", 4),
        ("GuardedEnumCounter", "GuardedEnumCounter", 4),
    ] {
        let (m, _) = stage_model([
            "gen".into(),
            dir.join(format!("{spec}.tla")),
            dir.join(format!("{cfg}.cfg")),
            "out.rs".into(),
        ])
        .unwrap();
        let direct = lower(&m).unwrap_or_else(|e| panic!("{spec}: {e}"));
        let optimized = optimized(&direct);
        assert_eq!(direct.meta, optimized.meta);
        assert_eq!(walk(&direct, &optimized, m.slots.len()).0, count);
    }
}

#[test]
fn print_events_are_ordered() {
    let (m, _) = stage(
        r"EXTENDS TLC
VARIABLE x
Init == x = FALSE
Next == /\ PrintT(x) /\ x' = ~x",
        "",
        &[],
    );
    let d = lower(&m).unwrap();
    let optimized = optimized(&d);
    assert!(d.meta.runtime && d.meta.prints);
    for module in [&d, &optimized] {
        let mut host = CorpusHost {
            rt: TestRuntime::default(),
            events: Events::default(),
            arena: None,
        };
        let n = Interp::new(module)
            .unwrap()
            .call("successors", &mut [state(&[0])], Some(&mut host))
            .unwrap();
        assert_eq!(n.bits(), Some(1));
        assert_eq!(host.events.states, vec![state(&[1])]);
        assert_eq!(host.rt.calls.first().unwrap().0, HostFn::ExpandBegin);
        assert_eq!(host.rt.calls.last().unwrap().0, HostFn::PrEnd);
        assert!(host.rt.calls.iter().any(|(f, args)| *f == HostFn::PrText
            && args[2].bits() == Some(u64::from_le_bytes(*b"FALSE\0\0\0").into())));
    }
}

#[test]
fn two_witnesses_are_two_successors() {
    let (m, _) = stage(
        r"EXTENDS Naturals
VARIABLE s
Init == s = 1..12
Next == /\ \E a \in s : a <= 2
        /\ UNCHANGED s",
        "",
        &[],
    );
    let direct = lower(&m).unwrap();
    for module in [&direct, &optimized(&direct)] {
        let it = Interp::new(module).unwrap();
        let mut ev = Events::default();
        let n = it
            .call("successors", &mut [state(&module.meta.init)], Some(&mut ev))
            .unwrap();
        assert_eq!(n.bits(), Some(2));
        assert_eq!((ev.generated, ev.overflow), (2, 0));
    }
}

#[test]
fn copy_counts() {
    let spec = r"EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == /\ \E a \in 1..3 : a > x
        /\ x' = 1";
    assert_eq!(compare(spec, "", &[]), (2, 0, 0));
    let spec = r"EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == /\ \A i \in 1..31 : (TRUE \/ TRUE)
        /\ x' = 1
OK == x = 0";
    for (cfg, expected) in [("", 1), ("INVARIANT OK", 0)] {
        let (m, _) = stage(spec, cfg, &[]);
        let direct = lower(&m).unwrap();
        let optimized = optimized(&direct);
        for module in [&direct, &optimized] {
            let it = Interp::new(module).unwrap();
            let mut ev = Events::default();
            let n = it
                .call("successors", &mut [state(&[0])], Some(&mut ev))
                .unwrap();
            assert_eq!(n.bits(), Some(1));
            assert_eq!(
                (ev.generated, ev.overflow, ev.states),
                (1, expected, vec![state(&[1])])
            );
        }
    }
}

#[test]
fn fallible_view() {
    let (m, _) = stage(
        r"EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 0
Key == 1 \div x",
        "VIEW Key",
        &[],
    );
    assert_eq!(compare_staged(&m), (1, 0, 1));
}

#[test]
fn factored_symmetry() {
    let (m, _) = stage(
        r"EXTENDS TLC
CONSTANTS a,b,c,d,e,f,g,h
P == {a,b,c,d}
R == {e,f,g,h}
VARIABLES x,y
Init == /\ x \in P /\ y \in R
Next == UNCHANGED <<x,y>>
Sym == Permutations(P) \cup Permutations(R)",
        "CONSTANTS a=a b=b c=c d=d e=e f=f g=g h=h\nSYMMETRY Sym",
        &[],
    );
    assert!(m.canon.is_some());
    assert_eq!(compare_staged(&m), (16, 0, 0));
}

#[test]
fn probe_before_guard() {
    let (m, _) = stage(
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ 1 \div x > 0 /\ x # 0 /\ x' = 1",
        "",
        &[],
    );
    assert!(m.slots.iter().any(|sl| sl.cx.probe));
    assert_eq!(compare_staged(&m), (1, 0, 2));
}

#[test]
fn constraint_faults() {
    for cfg in ["CONSTRAINT Bound", "ACTION_CONSTRAINT Act"] {
        assert_eq!(
            compare(
                r"EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 0
Bound == 1 \div x > 0
Act == 1 \div x' > 0",
                cfg,
                &[]
            ),
            (1, 0, 1)
        );
    }
}

#[test]
fn composed_fault() {
    assert_eq!(
        compare(
            r"EXTENDS Naturals
VARIABLE x
Init == x = 1
First == x' = x-1
Second == x' = 1 \div x
Next == First \cdot Second",
            "",
            &[]
        ),
        (1, 0, 1)
    );
}

#[test]
fn initial_faults() {
    for (init, cfg, kind) in [
        ("x = 0", "VIEW Key", 0),
        ("x = 0", "CONSTRAINT Bound", 1),
        ("x = 0 /\\ 1 \\div x > 0", "", 2),
    ] {
        let (m, _) = stage(
            &format!(
                r"EXTENDS Naturals
VARIABLE x
Init == x = 1 \/ ({init})
Next == UNCHANGED x
Key == 1 \div x
Bound == Key > 0"
            ),
            cfg,
            &[],
        );
        let direct = lower(&m).unwrap();
        assert_eq!(direct.meta.words as usize, m.layout.words);
        use warpspec_lir::ir::InitStop;
        assert_eq!(direct.meta.init_stop, m.init_error);
        assert!(matches!(
            (kind, direct.meta.init_stop.clone()),
            (0, Some(InitStop::View))
                | (1, Some(InitStop::Constraint(_)))
                | (2, Some(InitStop::Eval(_)))
        ));
    }
}

/// Bounded first-state comparison for each regression module with a matching configuration
#[test]
#[ignore = "full regression corpus"]
fn regression_corpus() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(compare_corpus)
        .unwrap()
        .join()
        .unwrap();
}
fn compare_corpus() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/regress");
    let mut specs: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "tla") && p.with_extension("cfg").exists())
        .collect();
    specs.sort();
    let mut compared = 0;
    let mut staging = 0;
    let mut unsupported = 0;
    for spec in &specs {
        eprint!("{}: ", spec.file_stem().unwrap().to_string_lossy());
        let Ok((m, _)) = stage_model([
            "gen".into(),
            spec.clone(),
            spec.with_extension("cfg"),
            "out.rs".into(),
        ]) else {
            staging += 1;
            eprintln!("not staged");
            continue;
        };
        let direct = lower(&m);
        let direct = match direct {
            Ok(module) => module,
            Err(e) => {
                unsupported += 1;
                eprintln!("direct refusal: {e}");
                continue;
            }
        };
        let optimized = optimized(&direct);
        assert_eq!(direct.meta, optimized.meta, "{spec:?}");
        assert_eq!(direct.intern, optimized.intern, "{spec:?}");
        compare_hooks(&m, &direct, &optimized, spec);
        compared += 1;
        eprintln!("matched");
    }
    eprintln!(
        "{} pairs: {compared} matched, {staging} not staged, {unsupported} direct refusals",
        specs.len()
    );
    assert!(
        compared >= 567 && unsupported == 0 && compared + staging == specs.len(),
        "regression coverage fell to {compared} pairs"
    );
}

struct CorpusHost {
    rt: TestRuntime,
    events: Events,
    arena: Option<std::sync::Arc<warpspec_cranelift::Arena>>,
}
impl Sink for CorpusHost {
    fn runtime(&mut self, f: HostFn, args: &[Value]) -> Result<Value, warpspec_lir::interp::Error> {
        Ok(self.rt.call(f, args))
    }
    fn generated(&mut self) {
        self.events.generated()
    }
    fn overflow(&mut self) {
        self.events.overflow()
    }
    fn emit(&mut self, s: Value) {
        self.events.emit(s)
    }
    fn pruned(&mut self, k: u32) {
        self.events.pruned.push(k)
    }
    fn arena(
        &mut self,
        op: warpspec_lir::ir::ArenaFn,
        args: &[Value],
    ) -> Result<Value, warpspec_lir::interp::Error> {
        if let Some(calls) = &mut self.rt.arena_calls {
            calls.push(op);
        }
        self.arena
            .as_ref()
            .unwrap()
            .eval(op, args)
            .map_err(warpspec_lir::interp::Error::Malformed)
    }
}

fn compare_hooks(
    m: &warpspec_gen::Model,
    direct: &VerifiedModule,
    optimized: &VerifiedModule,
    spec: &std::path::Path,
) {
    match (&direct.live, &optimized.live) {
        (warpspec_lir::ir::Liveness::Lowered(a), warpspec_lir::ir::Liveness::Lowered(b)) => {
            assert_eq!(a.tables, b.tables, "{spec:?}")
        }
        (a, b) => assert_eq!(a, b, "{spec:?}"),
    }
    let run = |module: &VerifiedModule| {
        let it = Interp::new(module).unwrap().with_stack_budget(32 << 20);
        let mut host = CorpusHost {
            events: Events::default(),
            rt: TestRuntime::default(),
            arena: module.intern.as_ref().map(warpspec_cranelift::Arena::new),
        };
        let mut outputs = vec![];
        if module.meta.runtime {
            outputs.push((
                it.call("rt_start", &mut [], Some(&mut host)).unwrap(),
                vec![],
            ));
        }
        if let Some(words) = m.init.first() {
            let s = state(words);
            let mut call = |name: &str, mut args: Vec<Value>| {
                let v = it
                    .call(name, &mut args, Some(&mut host))
                    .unwrap_or_else(|e| panic!("{spec:?} {name}: {e:?}"));
                outputs.push((v, args));
            };
            for name in ["enabled", "fingerprint", "invariants_hold", "successors"] {
                call(name, vec![s.clone()]);
            }
            if let warpspec_lir::ir::Liveness::Lowered(l) = &module.live {
                let empty = state(&vec![0; l.state_words() as usize]);
                call("live_init", vec![s.clone(), empty.clone()]);
                if module.meta.view {
                    call("live_tableau", vec![s.clone(), empty.clone()]);
                }
                for flag in [false, true] {
                    call(
                        "live_state",
                        vec![s.clone(), Value::Bool(flag), empty.clone()],
                    );
                    call(
                        "live_step",
                        vec![
                            s.clone(),
                            s.clone(),
                            Value::Bool(flag),
                            state(&vec![0; l.step_words() as usize]),
                        ],
                    );
                }
                call("live_step_fault", vec![s.clone(), s.clone()]);
                for k in 0..l.state_atoms + l.step_atoms {
                    call(
                        "live_atom_fault",
                        vec![s.clone(), s.clone(), Value::int(Int::U32, k.into())],
                    );
                }
            }
            let depth = m
                .slots
                .iter()
                .map(|x| x.cx.family.len())
                .max()
                .unwrap_or_default();
            for i in 0..m.slots.len() {
                let mut args = vec![s.clone(), s.clone(), Value::int(Int::U32, i as i128)];
                if depth > 0 {
                    args.push(state(&vec![0; depth]));
                }
                call("fault", args);
            }
        }
        (outputs, host.events, host.rt.calls)
    };
    let expected = run(optimized);
    assert_eq!(run(direct), expected, "{spec:?}");
}

#[derive(Default)]
struct TestRuntime {
    arena_calls: Option<Vec<ArenaFn>>,
    calls: Vec<(HostFn, Vec<Value>)>,
    regs: std::collections::HashMap<i64, i64>,
    reads: std::collections::HashMap<u64, Option<i64>>,
    done: HashSet<u64>,
}
impl TestRuntime {
    fn call(&mut self, f: HostFn, args: &[Value]) -> Value {
        self.calls.push((f, args.to_vec()));
        let a = |i: usize| args[i].bits().unwrap() as u64;
        match f {
            HostFn::ExpandBegin => {
                self.reads.clear();
                self.done.clear();
            }
            HostFn::Level => return Value::int(Int::I64, 1),
            HostFn::RegSet => {
                if a(0) != 0 && (a(1) == 0 || self.done.insert(a(1))) {
                    self.regs.insert(a(2) as i64, a(3) as i64);
                }
            }
            HostFn::RegHas | HostFn::RegGet => {
                let current = self.regs.get(&(a(1) as i64)).copied();
                let val = if a(0) == 0 {
                    current
                } else {
                    *self.reads.entry(a(0)).or_insert(current)
                };
                return if f == HostFn::RegHas {
                    Value::Bool(val.is_some())
                } else {
                    Value::int(Int::I64, val.unwrap_or_default().into())
                };
            }
            HostFn::PrBegin | HostFn::PrText | HostFn::PrInt | HostFn::PrNext | HostFn::PrEnd => {}
            _ => panic!("unexpected runtime call {f:?}"),
        }
        Value::int(Int::U64, 0)
    }
}

thread_local! {
    static RUNTIME:std::cell::RefCell<TestRuntime>=std::cell::RefCell::default();
}

fn jit_runtime() -> warpspec_cranelift::Runtime {
    // the test runtime records exactly the same typed calls as the interpreter sink
    macro_rules! entry {
        ($name:ident,$op:ident, $ret:ty, $($x:ident:$ty:ty),*)=>{
            extern "C" fn $name($($x:$ty),*)->$ret {
                let op=HostFn::$op;
                let args=op.sig().0.into_iter().zip([$($x as i128),*] as [i128; _]).map(|(ty,n)|match ty {
                    warpspec_lir::ir::Ty::Bool=>Value::Bool(n!=0),
                    warpspec_lir::ir::Ty::Int(i)=>Value::int(i,n),
                    _=>unreachable!()
                }).collect::<Vec<_>>();
                RUNTIME.with_borrow_mut(|rt|rt.call(op,&args).bits().unwrap() as $ret)
            }
        }
    }
    entry!(level, Level, i64,);
    entry!(has,RegHas,u8,x:u64,i:i64);
    entry!(get,RegGet,i64,x:u64,i:i64);
    entry!(set,RegSet,u64,on:u8,x:u64,i:i64,v:i64);
    entry!(begin,PrBegin,u64,on:u8,x:u64);
    entry!(text,PrText,u64,t:u64,on:u8,w:u64,n:u32);
    entry!(int,PrInt,u64,t:u64,on:u8,v:i64);
    entry!(next,PrNext,u64,t:u64,on:u8);
    entry!(end,PrEnd,u64,t:u64,on:u8);
    entry!(expand, ExpandBegin, u64,);
    // safety: the functions above have the C ABI of HostFn::ALL, with Boolean arguments in i8
    unsafe {
        warpspec_cranelift::Runtime::new(
            [
                level as *const (),
                has as *const (),
                get as *const (),
                set as *const (),
                begin as *const (),
                text as *const (),
                int as *const (),
                next as *const (),
                end as *const (),
                expand as *const (),
            ]
            .map(|p| p as usize),
        )
    }
}

fn compare_backends(name: &str, d: &VerifiedModule, optimized: &VerifiedModule) {
    use warpspec_cranelift::{CompiledModel, Hosts, LiveModel, StateBuf, TracedModel};
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        let emit = |m: &VerifiedModule| {
            warpspec_lir::lower_module(m.clone(), name, dialect)
                .map(|gpu| {
                    assert!(!gpu.code.is_empty());
                    (gpu.meta, gpu.live_off)
                })
                .map_err(|e| e.kind)
        };
        assert_eq!(emit(d), emit(optimized), "{name}");
    }
    let run = |m: &VerifiedModule| {
        RUNTIME.with_borrow_mut(|rt| *rt = TestRuntime::default());
        let hosts = Hosts::new(m, m.meta.runtime.then(jit_runtime));
        let jit = CompiledModel::compile_in(m, &hosts).unwrap();
        let trace = TracedModel::compile_with(m, &hosts).unwrap();
        let live = LiveModel::compile_with(m, &hosts).unwrap();
        if let Some(start) = jit.entry_points().rt_start {
            // safety: the compiled model owns the entry point for this call
            assert_eq!(unsafe { start() }, 0);
        }
        let mut results = vec![];
        let mut pending: VecDeque<_> = m
            .meta
            .init
            .chunks_exact(jit.words())
            .take(2)
            .map(<[_]>::to_vec)
            .collect();
        let mut seen = HashSet::new();
        while let Some(s) = pending.pop_front() {
            if !seen.insert(s.clone()) {
                continue;
            }
            let mut buf = StateBuf::new(jit.words());
            let n = jit.successors(&s, &mut buf);
            let mut edges = vec![];
            trace.traced_successors(&s, &mut |k, t| edges.push((k, t.to_vec())));
            let first = trace.first_failure(&s, None);
            let atoms = live.as_ref().map(|l| {
                let mut state = vec![0; l.state_words()];
                let mut step = vec![0; l.step_words()];
                let a = l.live_state(&s, true, &mut state);
                let b = l.live_step(&s, &s, true, &mut step);
                (a, b, state, step, l.step_fault(&s, &s))
            });
            results.push((
                jit.invariants_hold(&s),
                jit.fingerprint(&s),
                jit.fingerprint_hi(&s),
                n,
                buf.generated_count(),
                buf.overflow_count(),
                buf.words().to_vec(),
                buf.events().to_vec(),
                edges,
                first,
                atoms,
            ));
            if results.len() >= 4 {
                break;
            }
            pending.extend(
                buf.words()
                    .chunks_exact(jit.words())
                    .take(4)
                    .map(<[_]>::to_vec),
            );
        }
        assert!(m.meta.init.is_empty() || !results.is_empty());
        (
            results,
            RUNTIME.with_borrow_mut(|rt| std::mem::take(&mut rt.calls)),
        )
    };
    assert_eq!(run(d), run(optimized), "{name}");
}

#[test]
fn staged_backend_parity() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/regress");
            for name in [
                "JavaBits",
                "DyadicMsgs",
                "RecTailLoop",
                "AngleWitness",
                "SeqTailWord",
                "TraceWideSeq",
                "RuntimeRegisterIf",
                "RuntimePrintPrunedFamily",
                "InternLoopEffects",
                "InternLazyProduct",
                "InternLive",
                "InternShapes",
                "FamilyLoops",
                "FamilyCut",
                "InternActionNest",
                "LiveInitPropOrder",
                "LiveSquareOrder",
                "LiveStepEvalArena",
                "SymSparse",
                "InternSymSeqs",
                "InitPrunedInvError",
                "LiveInitPruneDiv",
                "SpillAllPruned",
                "LazyConstDom",
                "LazyMemoCheck",
            ] {
                eprintln!("checking {name}");
                let spec = dir.join(format!("{name}.tla"));
                let (m, _) = stage_model([
                    "gen".into(),
                    spec.clone(),
                    spec.with_extension("cfg"),
                    "out.rs".into(),
                ])
                .unwrap();
                let d = lower(&m).unwrap();
                let optimized = optimized(&d);
                assert_eq!(d.meta, optimized.meta, "{name}");
                assert_eq!(d.intern, optimized.intern, "{name}");
                if !m.init_pruned.is_empty() {
                    let direct = warpspec_lir::pruned::Decoder::new(&d).unwrap();
                    let reference = warpspec_lir::pruned::Decoder::new(&optimized).unwrap();
                    let expected = if name == "InitPrunedInvError" {
                        vec![warpspec_abi::INV_EVAL_ERROR | 1; 2]
                    } else {
                        vec![1]
                    };
                    assert_eq!(d.meta.init_pruned, expected);
                    for (j, p) in m.init_pruned.iter().enumerate() {
                        for i in 0..p.vals.len() {
                            assert!(!direct.init_var(j, i).is_empty());
                            assert_eq!(direct.init_var(j, i), reference.init_var(j, i));
                        }
                    }
                }
                compare_hooks(&m, &d, &optimized, &spec);
                compare_backends(name, &d, &optimized);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn universal_lazy_set_accepts_distinct_arena_types() {
    use warpspec_cranelift::Arena;
    use warpspec_lir::ir::{ArenaFn, Intern, LazySet};

    let arena = Arena::new(&Intern {
        lazies: vec![LazySet::Any, LazySet::Nat],
        ..Intern::default()
    });
    for (handle, comparable) in [
        (arena.get().intern_bool(false), false),
        (arena.get().intern_int(-1).unwrap(), true),
    ] {
        for (index, expected) in [(0, true), (1, false)] {
            let args = [
                Value::int(Int::U32, handle.raw().into()),
                Value::int(Int::U32, index),
            ];
            assert_eq!(
                arena.eval(ArenaFn::MemLazy, &args).unwrap(),
                Value::Tuple(vec![
                    Value::Bool(expected),
                    Value::Bool(expected || comparable)
                ])
            );
        }
    }
}

#[test]
fn long_enum_chains_in_constrained_sequences() {
    let (model, _) = stage(
        r#"EXTENDS Naturals, Sequences, TLC
VARIABLES q, x
Init == q = <<>> /\ x \in 1..2
Next == /\ Len(q) < 3
        /\ x' \in 1..2
        /\ \/ q' = Append(q, [p |-> ("a" :> x)])
           \/ q' = Append(q, [p |-> ("a" :> x) @@ ("b" :> x)])
Inv == Len(q) < 5
Con == Len(q) < 2"#,
        "INVARIANT Inv\nCONSTRAINT Con",
        &[],
    );
    let raw = lower(&model).unwrap();
    for module in [&raw, &optimized(&raw)] {
        let jit = warpspec_cranelift::CompiledModel::compile(module).unwrap();
        let mut queue: VecDeque<_> = module
            .meta
            .init
            .chunks_exact(jit.words())
            .map(<[_]>::to_vec)
            .collect();
        let mut generated = queue.len();
        let mut seen = HashSet::new();
        while let Some(s) = queue.pop_front() {
            if !seen.insert(s.clone()) {
                continue;
            }
            assert_eq!(jit.invariants_hold(&s), 0);
            let mut buf = warpspec_cranelift::StateBuf::new(jit.words());
            generated += jit.successors(&s, &mut buf) as usize;
            assert!(buf.pruned().is_empty());
            queue.extend(buf.words().chunks_exact(jit.words()).map(<[_]>::to_vec));
        }
        assert_eq!((generated, seen.len()), (42, 10));
    }
}

#[test]
fn packed_updates_from_interned_members() {
    check_set_trace("Unlift");
}

#[test]
fn packed_set_members_to_interned_sequence() {
    check_set_trace("Lift");
}

fn check_set_trace(name: &str) {
    let spec = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../specs/regress/{name}.tla"));
    let (model, _) = stage_model([
        "gen".into(),
        spec.clone(),
        spec.with_extension("cfg"),
        "out.rs".into(),
    ])
    .unwrap();
    let raw = lower(&model).unwrap();
    let optimized = optimized(&raw);
    compare_backends(name, &raw, &optimized);
    let run = |m: &VerifiedModule| {
        // arena handles require a host table, which no GPU path has
        for dialect in [Dialect::Cuda, Dialect::Msl] {
            let blocker = warpspec_lir::lower_module(m.clone(), name, dialect).unwrap_err();
            assert_eq!(blocker.kind, Kind::InternedHandle, "{blocker:?}");
        }
        // the GPU module type refuses the arena before any emitter sees the module
        let blocker = GpuModule::try_from(m.clone()).unwrap_err();
        assert_eq!(blocker.kind, Kind::InternedHandle, "{blocker:?}");
        let it = Interp::new(m).unwrap();
        let mut host = CorpusHost {
            events: Events::default(),
            rt: TestRuntime::default(),
            arena: Some(warpspec_cranelift::Arena::new(m.intern.as_ref().unwrap())),
        };
        let mut s = state(&m.meta.init);
        let mut trace = vec![s.clone()];
        for code in [0, 0, 2] {
            let inv = it
                .call("invariants_hold", &mut [s.clone()], Some(&mut host))
                .unwrap();
            assert_eq!(inv.bits(), Some(code));
            if code != 0 {
                break;
            }
            it.call("successors", &mut [s], Some(&mut host)).unwrap();
            assert_eq!(host.events.states.len(), 1);
            s = host.events.states.pop().unwrap();
            trace.push(s.clone());
        }
        assert_eq!((host.events.generated, host.events.overflow), (2, 0));
        trace
    };
    assert_eq!(run(&raw), run(&optimized));
}

/// Field membership on sparse records stays packed on both CPU and GPU
#[test]
fn packet_fields() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/specs");
    // fault tests each slot even when build skips it: an answer has no low field
    for (name, distinct, slot_faults) in [("PacketFields", 4, 0), ("GuardedPacket", 2, 1)] {
        let (model, _) = stage_model([
            "gen".into(),
            dir.join(format!("{name}.tla")),
            dir.join(format!("{name}.cfg")),
            "out.rs".into(),
        ])
        .unwrap();
        assert!(model.layout.vars[0].1.holds_sparse());
        assert_eq!(compare_staged(&model), (distinct, 0, slot_faults));
        let raw = lower(&model).unwrap();
        for module in [&raw, &optimized(&raw)] {
            assert!(module.intern.is_none());
            assert!(
                !warpspec_ptx::emit(&gpu_module(module), warpspec_ptx::Target::new(89).unwrap())
                    .unwrap()
                    .is_empty()
            );
        }
    }
}

#[test]
fn interned_symmetry_compares_values_before_packed_ties() {
    use warpspec_intern::DynVal::{Model, Seq};
    let d = tempfile::tempdir().unwrap();
    let spec = d.path().join("Tie.tla");
    fs::write(
        &spec,
        r"---- MODULE Tie ----
EXTENDS TLC
CONSTANTS p1, p2
VARIABLES q, flag
Sym == Permutations({p1,p2})
Init == q = << >> /\ flag = TRUE
Next == UNCHANGED <<q,flag>>
====
",
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nINIT Init\nNEXT Next\n",
    )
    .unwrap();
    let (m, _) = direct_lir::stage_with_handles(
        [
            "gen".into(),
            spec.clone(),
            spec.with_extension("cfg"),
            "out.rs".into(),
        ],
        &["q"],
    )
    .unwrap();
    let module = lower(&m).unwrap();
    let it = Interp::new(&module).unwrap();
    for order in [["p1", "p2"], ["p2", "p1"]] {
        let arena = warpspec_cranelift::Arena::new(module.intern.as_ref().unwrap());
        let intern = |n: &str| {
            u64::from(
                arena
                    .get()
                    .intern(&Seq(vec![Model(n.into())]))
                    .unwrap()
                    .raw(),
            )
        };
        let first = intern(order[0]);
        for i in 0..4096 {
            arena.get().intern_int(i).unwrap();
        }
        assert!(first < intern(order[1]));
        let mut host = CorpusHost {
            rt: TestRuntime::default(),
            events: Events::default(),
            arena: Some(arena.clone()),
        };
        let packed = |n| state(&[(m.init[0][0] & !u64::from(u32::MAX)) | intern(n)]);
        for name in order {
            assert_eq!(
                it.call("canon", &mut [packed(name)], Some(&mut host))
                    .unwrap(),
                packed("p1")
            );
        }
    }
}

#[test]
fn interned_symmetry_build_and_fault_agree() {
    use warpspec_abi as abi;
    let walk = include_str!("../../../specs/regress/SymWalk.tla");
    let body = walk
        .split_once('\n')
        .unwrap()
        .1
        .split_once("====")
        .unwrap()
        .0;
    let cfg = "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE";
    for (body, expected) in [
        (body.to_owned(), abi::FAULT_EVAL),
        (
            body.replace("VARIABLE q", "VARIABLES q, x")
                .replace("Init == q = << >>", r"Init == q = << >> /\ x = 0")
                .replace(
                    r"Next == Grow \/ Prune",
                    r"Next == (Grow \/ Prune) /\ UNCHANGED x",
                ),
            abi::FAULT_EVAL | abi::FAULT_UNKNOWN,
        ),
    ] {
        let (m, _) = stage(&body, cfg, &[]);
        let module = lower(&m).unwrap();
        for module in [&module, &optimized(&module)] {
            let it = Interp::new(module).unwrap();
            let mut host = CorpusHost {
                rt: TestRuntime::default(),
                events: Events::default(),
                arena: Some(warpspec_cranelift::Arena::new(
                    module.intern.as_ref().unwrap(),
                )),
            };
            let initial = state(&m.init[0]);
            let slot = m.slots.iter().position(|sl| !sl.writes.is_empty()).unwrap();
            let args = [initial.clone(), initial, Value::int(Int::U32, slot as i128)];
            let mut build = args.clone();
            assert_eq!(
                it.call("build", &mut build, Some(&mut host)).unwrap(),
                Value::int(Int::U32, ((1 << abi::COUNT_SHIFT) | abi::OVERFLOW).into())
            );
            let Value::Array(words) = &build[1] else {
                panic!()
            };
            assert_eq!(words[0], Value::int(Int::U64, abi::GENERATED_SITE.into()));
            assert_eq!(
                it.call("fault", &mut args.clone(), Some(&mut host))
                    .unwrap(),
                Value::int(Int::U32, expected.into())
            );
        }
    }
}

#[test]
fn recast_to_wide_sequence_keeps_only_present_elements() {
    let (model, _) = stage(
        r"EXTENDS Naturals, Sequences
VARIABLES src, dst
TypeOK == /\ src \in Seq(1..8) /\ Len(src) <= 16
          /\ dst \in Seq(0..1023) /\ Len(dst) <= 16
Init == src = <<1, 3, 8, 4, 5, 2, 6, 7, 1, 2, 4, 6, 8, 5>> /\ dst = <<>>
Next == dst' = src /\ UNCHANGED src
OK == dst = <<>> \/ dst = <<1, 3, 8, 4, 5, 2, 6, 7, 1, 2, 4, 6, 8, 5>>",
        "INVARIANT TypeOK\nINVARIANT OK",
        &[],
    );
    assert!(model.layout.words >= 3);
    assert_eq!(compare_staged(&model), (2, 0, 0));
}

#[test]
fn sort_wide_sequence_keeps_only_present_elements() {
    let (model, _) = stage(
        r"EXTENDS Naturals, Sequences, TLC
VARIABLE s
TypeOK == s \in Seq(0..65535) /\ Len(s) <= 9
Init == s = <<8, 2, 5, 1, 7, 3, 4, 6>>
Next == s' = SortSeq(s, LAMBDA a, b : a < b)
OK == s = <<8, 2, 5, 1, 7, 3, 4, 6>> \/ s = <<1, 2, 3, 4, 5, 6, 7, 8>>",
        "INVARIANT TypeOK\nINVARIANT OK",
        &[],
    );
    assert_eq!(model.layout.words, 3);
    assert_eq!(compare_staged(&model), (2, 0, 0));
}

#[test]
fn interned_sequence_decodes_only_present_elements() {
    check_arena_copy(
        "SequenceCopy",
        ArenaFn::Elems,
        "src",
        r"EXTENDS Naturals, Sequences
VARIABLES src, dst
TypeOK == /\ src \in Seq(1..3) /\ Len(src) <= 4
          /\ dst \in Seq(Seq(1..3)) /\ Len(dst) <= 4
Init == src = <<1, 3>> /\ dst = << <<1,2,3,1>> >>
Next == dst' = [dst EXCEPT ![1] = src] /\ UNCHANGED src
Inv == dst[1] # <<1, 3>>",
    );
}

#[test]
fn packed_function_lifts_only_keys_in_its_domain() {
    check_arena_copy(
        "FunctionCopy",
        ArenaFn::FunOfVec,
        "dst",
        r"EXTENDS Integers
VARIABLES src, dst
TypeOK == src \in UNION {[0..(n - 1) -> 0..2] : n \in 0..4}
Init == src = [k \in 0..1 |-> k + 1] /\ dst = [k \in {} |-> 0]
Next == dst' = src /\ UNCHANGED src
Inv == dst # [k \in 0..1 |-> k + 1]",
    );
}

#[test]
fn packed_variant_lifts_only_fields_of_its_shape() {
    check_arena_copy(
        "VariantCopy",
        ArenaFn::RecOfVec,
        "dst",
        r"EXTENDS Naturals
VARIABLES src, dst
TypeOK == src \in ([a : Nat] \cup [b : Nat] \cup [c : Nat])
Init == src = [b |-> 2] /\ dst = [a |-> 0]
Next == dst' = src /\ UNCHANGED src
Inv == dst # [b |-> 2]",
    );
}

fn check_arena_copy(name: &str, operation: ArenaFn, handle: &str, body: &str) {
    let d = tempfile::tempdir().unwrap();
    let file = |ext: &str| d.path().join(format!("Main.{ext}"));
    fs::write(file("tla"), format!("---- MODULE Main ----\n{body}\n====")).unwrap();
    fs::write(file("cfg"), "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv").unwrap();
    let (model, _) = direct_lir::stage_with_handles(
        ["gen".into(), file("tla"), file("cfg"), file("rs")],
        &[handle],
    )
    .unwrap();
    let direct = lower(&model).unwrap();
    let optimized = optimized(&direct);
    compare_backends(name, &direct, &optimized);
    for module in [&direct, &optimized] {
        let mut host = CorpusHost {
            arena: Some(warpspec_cranelift::Arena::new(
                module.intern.as_ref().unwrap(),
            )),
            events: Events::default(),
            rt: TestRuntime::default(),
        };
        let it = Interp::new(module).unwrap();
        let initial = state(&module.meta.init);
        assert_eq!(
            it.call("invariants_hold", &mut [initial.clone()], Some(&mut host))
                .unwrap()
                .bits(),
            Some(0)
        );
        host.rt.arena_calls = Some(Vec::new());
        it.call("successors", &mut [initial], Some(&mut host))
            .unwrap();
        assert_eq!(
            (
                host.events.generated,
                host.events.overflow,
                host.events.states.len()
            ),
            (1, 0, 1)
        );
        let calls = host.rt.arena_calls.take().unwrap();
        assert!(calls.contains(&operation), "{name}: {calls:?}");
        if operation == ArenaFn::FunOfVec {
            assert_eq!(
                calls.iter().filter(|op| **op == ArenaFn::VecPush2).count(),
                2
            );
        }
        let successor = host.events.states.pop().unwrap();
        assert_eq!(
            it.call("invariants_hold", &mut [successor], Some(&mut host))
                .unwrap()
                .bits(),
            Some(2)
        );
        if operation == ArenaFn::RecOfVec {
            // the fourth tag has no record shape and must report a failed construction
            let mut positions = Vec::new();
            model
                .layout
                .vars
                .iter()
                .find(|(n, _)| n == "src")
                .unwrap()
                .1
                .positions(&mut positions);
            let tag = positions[0];
            let mut invalid = module.meta.init.clone();
            invalid[tag.w] |= 3 << tag.off;
            let s = state(&invalid);
            let fault = it
                .call(
                    "fault",
                    &mut [s.clone(), s, Value::int(Int::U32, 0)],
                    Some(&mut host),
                )
                .unwrap();
            assert_eq!(fault, Value::int(Int::U32, warpspec_abi::FAULT_EVAL.into()));
        }
    }
}
