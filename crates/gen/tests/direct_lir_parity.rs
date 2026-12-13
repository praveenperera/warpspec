use std::{
    collections::{HashSet, VecDeque},
    fs,
};
use warpspec_gen::direct_lir::{lower, reference_source, stage_model};
use warpspec_lir::{
    Dialect,
    interp::{Interp, Sink, Value},
    ir::{Int, Module},
};

#[derive(Debug, Default, PartialEq)]
struct Events {
    generated: usize,
    overflow: usize,
    states: Vec<Value>,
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
    let (model, report) = stage(body, cfg, flags);
    compare_staged(&model, &report)
}
fn compare_staged(
    model: &warpspec_gen::Model,
    report: &warpspec_gen::Report,
) -> (usize, usize, usize) {
    let direct = lower(model).unwrap();
    let legacy = warpspec_lir::lower(&reference_source(model, report)).unwrap();
    assert_eq!(direct.meta, legacy.meta);
    assert_eq!(direct.intern, legacy.intern);
    if !direct.meta.pruned_checks {
        let jit = warpspec_cranelift::CompiledModel::compile(&direct).unwrap();
        let reference = warpspec_cranelift::CompiledModel::compile(&legacy).unwrap();
        let traces = warpspec_cranelift::TracedModel::compile(&direct).unwrap();
        let old_traces = warpspec_cranelift::TracedModel::compile(&legacy).unwrap();
        for s in &model.init {
            let trace = |tr: &warpspec_cranelift::TracedModel| {
                let mut edges = vec![];
                tr.traced_successors(s, &mut |k, t| edges.push((k, t.to_vec())));
                (edges, tr.first_failure(s, None))
            };
            assert_eq!(trace(&traces), trace(&old_traces));
            let mut a = warpspec_cranelift::StateBuf::new(model.layout.words);
            let mut b = warpspec_cranelift::StateBuf::new(model.layout.words);
            assert_eq!(jit.successors(s, &mut a), reference.successors(s, &mut b));
            assert_eq!(a.words(), b.words());
            assert_eq!(jit.invariants_hold(s), reference.invariants_hold(s));
            assert_eq!(jit.fingerprint(s), reference.fingerprint(s));
        }
    }
    if !direct.meta.pruned_checks && direct.intern.is_none() {
        for dialect in [Dialect::Cuda, Dialect::Msl] {
            let gpu = warpspec_lir::lower_module(direct.clone(), "Main", dialect).unwrap();
            assert_eq!(gpu.meta.words, model.layout.words);
            assert!(!gpu.code.is_empty());
        }
    }
    walk(&direct, &legacy, model.slots.len())
}
fn walk(direct: &Module, legacy: &Module, slots: usize) -> (usize, usize, usize) {
    let a = Interp::new(direct).unwrap();
    let b = Interp::new(legacy).unwrap();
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
        let same = |name: &str, mut args: Vec<Value>| {
            let mut copy = args.clone();
            let x = a.call(name, &mut args, None).unwrap();
            let y = b.call(name, &mut copy, None).unwrap();
            assert_eq!((name, &x, args), (name, &y, copy));
            x
        };
        for name in ["fingerprint", "fingerprint_hi", "enabled"] {
            same(name, vec![s.clone()]);
        }
        if let warpspec_lir::ir::Liveness::Lowered(l) = &direct.live {
            let warpspec_lir::ir::Liveness::Lowered(r) = &legacy.live else {
                panic!("missing legacy atoms")
            };
            assert_eq!(l.tables, r.tables);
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
fn wide_dispatch() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let actions = (1..=513)
                .map(|i| format!(r"\/ f' = [f EXCEPT ![1] = {i}]"))
                .collect::<Vec<_>>()
                .join("\n    ");
            let spec = format!(
                r"EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..36 |-> 0]
Next ==
    {actions}"
            );
            let (m, _) = stage(&spec, "", &["--int-bits", "32"]);
            assert_eq!((m.layout.words, m.slots.len()), (18, 513));
            let module = lower(&m).unwrap();
            let mut ev = Events::default();
            let n = Interp::new(&module)
                .unwrap()
                .call("successors", &mut [state(&[0; 18])], Some(&mut ev))
                .unwrap();
            assert_eq!(n.bits(), Some(513));
            assert_eq!((ev.generated, ev.states.len(), ev.overflow), (513, 513, 0));
            for (i, x) in ev.states.iter().enumerate() {
                let mut words = [0; 18];
                words[0] = i as u64 + 1;
                assert_eq!(*x, state(&words));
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
fn interned_quantifiers() {
    use warpspec_cranelift::Arena;
    use warpspec_lir::{interp::Error, ir::ArenaFn};
    struct Host(std::sync::Arc<Arena>, usize);
    impl Sink for Host {
        fn generated(&mut self) {
            self.1 += 1
        }
        fn overflow(&mut self) {
            panic!("unexpected overflow")
        }
        fn emit(&mut self, _: Value) {}
        fn pruned(&mut self, _: u32) {
            panic!("unexpected pruning")
        }
        fn arena(&mut self, op: ArenaFn, args: &[Value]) -> Result<Value, Error> {
            self.0.eval(op, args).map_err(Error::Malformed)
        }
    }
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
    let (m, r) = warpspec_gen::direct_lir::stage_with_handles(
        ["gen".into(), file("tla"), file("cfg"), file("rs")],
        &["x"],
    )
    .unwrap();
    let direct = lower(&m).unwrap();
    let legacy = warpspec_lir::lower(&reference_source(&m, &r)).unwrap();
    assert_eq!(direct.intern, legacy.intern);
    let run = |module: &Module| {
        let mut host = Host(Arena::new(module.intern.as_ref().unwrap()), 0);
        let it = Interp::new(module).unwrap();
        let s = state(&module.meta.init);
        let inv = it
            .call("invariants_hold", &mut [s.clone()], Some(&mut host))
            .unwrap();
        let n = it.call("successors", &mut [s], Some(&mut host)).unwrap();
        (inv.bits(), n.bits(), host.1)
    };
    assert_eq!(run(&direct), run(&legacy));
    assert_eq!(run(&direct), (Some(2), Some(1), 1));
}
#[test]
fn sparse_insert_remove() {
    let (m, r) = stage(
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
    assert_eq!(compare_staged(&m, &r), (2, 1, 0));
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
        let (m, r) = stage_model([
            "gen".into(),
            dir.join(format!("{spec}.tla")),
            dir.join(format!("{cfg}.cfg")),
            "out.rs".into(),
        ])
        .unwrap();
        let direct = lower(&m).unwrap_or_else(|e| panic!("{spec}: {e}"));
        let legacy = warpspec_lir::lower(&reference_source(&m, &r)).unwrap();
        assert_eq!(direct.meta, legacy.meta);
        assert_eq!(walk(&direct, &legacy, m.slots.len()).0, count);
    }
}

#[test]
fn refuses_effectful_models() {
    let (m, _) = stage(
        r"EXTENDS TLC
VARIABLE x
Init == x = FALSE
Next == /\ PrintT(x) /\ x' = ~x",
        "",
        &[],
    );
    let warpspec_gen::direct_lir::DirectLowerUnsupported(reason) = lower(&m).unwrap_err();
    assert!(reason.contains("host effects"), "{reason}");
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
        let (m, r) = stage(spec, cfg, &[]);
        let direct = lower(&m).unwrap();
        let legacy = warpspec_lir::lower(&reference_source(&m, &r)).unwrap();
        for module in [&direct, &legacy] {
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
    let (m, r) = stage(
        r"EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 0
Key == 1 \div x",
        "VIEW Key",
        &[],
    );
    assert_eq!(compare_staged(&m, &r), (1, 0, 1));
}
