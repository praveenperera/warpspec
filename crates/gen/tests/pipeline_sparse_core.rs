//! Bounded set expressions and the stored order shared by CPU and GPU models
#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use pipeline::Fixture;
use warpspec_cranelift::{CompiledModel, StateBuf};
use warpspec_gen::pipeline::core_ir::{
    Action, Block, Bound, Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal,
    CoreVerifyError, Def, Domain, End, IterPlan, SetExpr, SetOp, SetSource, Sort, Stmt, TempId,
    verify_program,
};
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, DeclineReason, EffectGrant, VarRepr, lower::LowerError,
};
use warpspec_interp::{InvariantErrorAt, Limits, Options, Report, Stop, Verdict};
use warpspec_lir::{
    interp::{Interp, Value},
    ir::Int,
};
use warpspec_trace::Val;
use warpspec_value::canon::{NameTable, Tree};

const CPU: CompileTarget = CompileTarget::Cpu(EffectGrant::Denied);

fn module(body: &str) -> String {
    format!("---- MODULE Sparse ----\nEXTENDS Naturals, FiniteSets\nVARIABLE s\n{body}\n====\n")
}

fn fixture(body: &str, config: &str) -> Fixture {
    Fixture::load(
        "Sparse",
        &module(body),
        &format!("INIT Init NEXT Next {config}\n"),
    )
    .unwrap()
}

/// TLC's `-maxSetSize`, small enough that a set's members before normalization pass it
const MAX_SET_SIZE: u64 = 10;

fn bounded_options() -> Options {
    Options {
        max_set_size: MAX_SET_SIZE,
        ..Options::default()
    }
}

/// The verdict of the reference interpreter, which a declined compile falls back to
fn reference_verdict(body: &str, options: &Options) -> Verdict {
    reference_check(body, options).unwrap().verdict
}

/// The reference interpreter's report, or the stop it refuses with
fn reference_check(body: &str, options: &Options) -> Result<Report, Stop> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Sparse.tla");
    let cfg = dir.path().join("Sparse.cfg");
    std::fs::write(&spec, module(body)).unwrap();
    std::fs::write(&cfg, "INIT Init NEXT Next INVARIANT Inv\n").unwrap();
    warpspec_interp::check(&spec, &cfg, options, Limits::default())
}

fn initial_error(v: &Verdict) -> bool {
    matches!(
        v,
        Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Inv"
    )
}

#[test]
fn stored_members_across_the_word_boundary_match_tlc() {
    for n in [63, 64, 65] {
        let f = fixture(
            &format!(
                r"Init == s = {{1000000}}
Next == s' = (1..{}) \cup s
Inv == /\ s \subseteq 1..1000000
       /\ \A i \in s : i > 0
       /\ Cardinality(s) < {n}",
                n - 1
            ),
            "INVARIANT Inv",
        );
        let p = f
            .compile(CompileRequest::verdict(CPU), Default::default())
            .unwrap();
        let gpu = f
            .compile(
                CompileRequest::verdict(CompileTarget::Gpu),
                Default::default(),
            )
            .unwrap();
        assert_eq!(p.layout(), gpu.layout());
        assert!(matches!(p.plan().schema.vars[0].repr, VarRepr::SparseSet { cap, .. } if cap == n));
        let m = p.lir().unwrap();
        let jit = CompiledModel::compile(m).unwrap();
        let init = &m.meta.init;
        let l = p.layout();
        assert_eq!(
            l.try_decode_var(init, 0),
            Ok(Val::Set(vec![Val::Int(1000000)]))
        );
        assert!(init[1..].iter().all(|w| *w == 0));
        assert_eq!(jit.invariants_hold(init), 0);
        let mut out = StateBuf::new(l.words());
        assert_eq!(jit.successors(init, &mut out), 1);
        assert_eq!(out.generated_count(), 1);
        let next = out.states().next().unwrap();
        let expected = (1..i64::from(n)).chain([1000000]).map(Val::Int).collect();
        assert_eq!(gpu.layout().try_decode_var(next, 0), Ok(Val::Set(expected)));
        assert_eq!(jit.invariants_hold(next), 1);
    }
}

#[test]
fn shrinking_a_set_clears_previous_members_in_the_output_word() {
    let p = fixture(
        r"Init == s = {1,1000000}
Next == s' = s \ {1}",
        "",
    )
    .compile(CompileRequest::verdict(CPU), Default::default())
    .unwrap();
    let m = p.lir().unwrap();
    let init = &m.meta.init;
    let state = |word: u64| Value::Array(vec![Value::int(Int::U64, word.into())]);
    let mut args = [
        state(init[0]),
        state(init[0]),
        Value::int(Int::U32, 0),
        state(0),
    ];
    let result = Interp::new(m)
        .unwrap()
        .call("build", &mut args, None)
        .unwrap();
    assert_eq!(
        result.bits(),
        Some(warpspec_abi::pack_build(warpspec_abi::BuildOutcome::Built, 1).into())
    );
    let mut out = StateBuf::new(p.layout().words());
    assert_eq!(
        CompiledModel::compile(m)
            .unwrap()
            .successors(init, &mut out),
        1
    );
    let actual = out.states().next().unwrap();
    assert_eq!(actual, &[1 | (999999 << 2)]);
    assert_eq!(args[1], state(actual[0]));
    assert_eq!(
        p.layout().try_decode_var(actual, 0),
        Ok(Val::Set(vec![Val::Int(1000000)]))
    );
}

#[test]
fn powersets_and_overlapping_assignment_streams_count_each_occurrence() {
    for (body, config, generated) in [
        (
            r"Init == s = {1,1000000}
Next == s' \in SUBSET s
Inv == \A p \in SUBSET s : p \subseteq s",
            "INVARIANT Inv",
            10,
        ),
        (
            r"Init == s = {1,1000000}
Next == s' \subseteq s",
            "",
            10,
        ),
        (
            r"Init == s = {1,1000000}
Next == s' \in (SUBSET s) \cup {{1}}",
            "",
            14,
        ),
        (
            r"Init == s = {}
Next == s' \in (SUBSET {1,1000000}) \cup {{1}}",
            "",
            21,
        ),
    ] {
        let p = fixture(body, config)
            .compile(CompileRequest::verdict(CPU), Default::default())
            .unwrap();
        let m = p.lir().unwrap();
        let jit = CompiledModel::compile(m).unwrap();
        let mut queue = vec![m.meta.init.clone()];
        let mut count = 1;
        let mut index = 0;
        while index < queue.len() {
            let mut out = StateBuf::new(p.layout().words());
            assert_eq!(jit.invariants_hold(&queue[index]), 0);
            jit.successors(&queue[index], &mut out);
            count += out.generated_count();
            for state in out.states() {
                if !queue.iter().any(|prior| prior == state) {
                    queue.push(state.to_vec());
                }
            }
            index += 1;
        }
        assert_eq!((count, queue.len()), (generated, 4));
    }
}

fn program(sort: Sort, expr: CoreExpr) -> CoreProgram {
    CoreProgram {
        vars: 1,
        init: Action::Disabled,
        next: vec![],
        invariants: vec![],
        live: None,
        sites: vec![],
        temps: vec![sort.clone()],
        view: Some(Block {
            stmts: vec![Stmt::Let {
                dst: TempId(0),
                sort: sort.clone(),
                def: Def::Expr(expr),
            }],
            end: End::Yield(CoreVal::Dynamic(TempId(0), sort)),
        }),
    }
}

fn producer(capacity: u32, source: SetSource) -> CoreExpr {
    CoreExpr::Set(Box::new(SetExpr { capacity, source }))
}

#[test]
fn listed_operands_keep_repetitions_until_the_set_is_built() {
    let t = Tree::new(NameTable::new(std::iter::empty()));
    let items: Vec<_> = [1000000, 1, 1000000]
        .map(|i| CoreVal::Static(t.int(i)))
        .into();
    let sort = Sort::Set(Box::new(Sort::Int));
    let listed = SetSource::Listed(items.clone());
    let verified = verify_program(program(sort.clone(), producer(3, listed.clone()))).unwrap();
    let Stmt::Let {
        def: Def::Expr(e), ..
    } = &verified.program().view.as_ref().unwrap().stmts[0]
    else {
        panic!("missing producer")
    };
    let mut operands = vec![];
    warpspec_gen::pipeline::core_ir::each_operand(e, &mut |x| operands.push(x.clone()));
    assert_eq!(operands, items);
    for expr in [
        producer(2, listed),
        producer(1, SetSource::Listed(vec![CoreVal::Static(t.bool(false))])),
        producer(0, SetSource::Power(CoreVal::Static(t.int(1)))),
        producer(1, SetSource::Flatten(CoreVal::Static(t.int(1)))),
        producer(
            1,
            SetSource::Combine(
                SetOp::Union,
                CoreVal::Static(t.int(1)),
                CoreVal::Static(t.int(2)),
            ),
        ),
        CoreExpr::Unary(CoreUnOp::Card, CoreVal::Static(t.int(1))),
        CoreExpr::Binary(
            CoreBinOp::In,
            CoreVal::Static(t.int(1)),
            CoreVal::Static(t.bool(true)),
        ),
    ] {
        assert_eq!(
            verify_program(program(sort.clone(), expr)).err(),
            Some(CoreVerifyError::InvalidSet(TempId(0)))
        );
    }
}

#[test]
fn comprehension_binders_are_local_and_predicates_are_boolean() {
    let tree = Tree::new(NameTable::new(std::iter::empty()));
    let elem = TempId(1);
    let domain = CoreVal::Static(tree.set(vec![tree.int(1)]).unwrap());
    let make = |v| {
        let source = SetSource::Comprehension {
            kind: Collect::Filter,
            plan: IterPlan {
                bounds: vec![Bound {
                    elem,
                    sort: Sort::Int,
                    domain: Domain::Set(domain.clone()),
                }],
            },
            body: Block {
                stmts: vec![],
                end: End::Yield(v),
            },
        };
        let mut p = program(Sort::Set(Box::new(Sort::Int)), producer(1, source));
        p.temps.push(Sort::Int);
        p
    };
    let mut valid = make(CoreVal::Static(tree.bool(true)));
    assert_eq!(
        verify_program(valid.clone()).unwrap().program().temps.len(),
        2
    );
    valid.view.as_mut().unwrap().end = End::Yield(CoreVal::Dynamic(elem, Sort::Int));
    assert_eq!(
        verify_program(valid).err(),
        Some(CoreVerifyError::NotInScope(elem))
    );
    assert_eq!(
        verify_program(make(CoreVal::Dynamic(elem, Sort::Int))).err(),
        Some(CoreVerifyError::YieldSort {
            want: Sort::Bool,
            found: Sort::Int
        })
    );
}

#[test]
fn set_maps_and_unions_bound_the_members_built_before_normalizing() {
    // TLC 2026.11.28 under -maxSetSize 10: a map over 4 x 4 contexts and a union of two
    // disjoint 6-member sets raise its set-size error on the initial state (exit 75), a map
    // over 3 x 3 contexts passes, and a union of two overlapping enumerations passes (exit 0)
    // as UnionValue skips members it already holds. Fingerprinting keeps every class, so the
    // compiled model knows an enumeration of enumerations flattens at once and compiles it
    for (body, tlc_raises, compiled) in [
        (
            r"Init == s = {1, 2, 3, 4}
Next == s' = s
Inv == Cardinality({x % 2 : x \in s, y \in s}) = 2",
            true,
            false,
        ),
        (
            r"Init == s = {{1, 2, 3, 4, 5, 6}, {7, 8, 9, 10, 11, 12}}
Next == s' = s
Inv == Cardinality(UNION s) = 12",
            true,
            false,
        ),
        (
            r"Init == s = {{1, 2, 3, 4, 5, 6}, {2, 3, 4, 5, 6, 7}}
Next == s' = s
Inv == Cardinality(UNION s) = 7",
            false,
            true,
        ),
        (
            r"Init == s = {1, 2, 3}
Next == s' = s
Inv == Cardinality({x % 2 : x \in s, y \in s}) = 2",
            false,
            true,
        ),
    ] {
        let verdict = reference_verdict(body, &bounded_options());
        if tlc_raises {
            assert!(initial_error(&verdict), "{body}: {verdict:?}");
        } else {
            assert_eq!(verdict, Verdict::Passed, "{body}");
        }
        let f = Fixture::load_with(
            "Sparse",
            &module(body),
            "INIT Init NEXT Next INVARIANT Inv\n",
            bounded_options(),
        )
        .unwrap();
        match f.compile(CompileRequest::verdict(CPU), Default::default()) {
            Ok(p) => {
                assert!(compiled, "{body}");
                let m = p.lir().unwrap();
                let jit = CompiledModel::compile(m).unwrap();
                assert_eq!(jit.invariants_hold(&m.meta.init), 0, "{body}");
            }
            Err(pipeline::CompileError::Compile(LowerError::Declined(
                DeclineReason::UnboundedSet {
                    limit: MAX_SET_SIZE,
                    ..
                },
            ))) => assert!(!compiled, "{body}"),
            Err(e) => panic!("{body}: {e}"),
        }
        // under TLC's default bound every one of them compiles
        fixture(body, "INVARIANT Inv")
            .compile(CompileRequest::verdict(CPU), Default::default())
            .unwrap();
    }
}

#[test]
fn record_set_fields_are_tested_in_name_table_order() {
    // TLC 2026.11.28 interns "b" before "a" here, so SetOfRcdsValue tests the field b first
    // and raises its comparison error for 1 against "bad" (exit 75); written order would test
    // a first and find the invariant false. The compiled walk follows TLC's order, so it
    // reaches the test of 1 against "bad" before any field is false and declines there
    let body = r#"Init == s = {[b |-> 1, a |-> 2]}
Next == s' = s
Inv == s \subseteq [a : {1}, b : {"bad"}]"#;
    assert!(initial_error(&reference_verdict(body, &Options::default())));
    match fixture(body, "INVARIANT Inv").compile(CompileRequest::verdict(CPU), Default::default()) {
        // a walk in written order would find a false first and return violation code 1;
        // following TLC's name order reaches b's comparison error first and either raises
        // INV_EVAL_ERROR or declines because Inv always raises an evaluation error
        Ok(p) => {
            let m = p.lir().unwrap();
            assert_eq!(
                CompiledModel::compile(m)
                    .unwrap()
                    .invariants_hold(&m.meta.init),
                warpspec_abi::INV_EVAL_ERROR | 1
            );
        }
        Err(pipeline::CompileError::Compile(LowerError::Declined(
            DeclineReason::UnsupportedFeature { why },
        ))) if why.contains("always raises an evaluation error") => {}
        Err(pipeline::CompileError::Compile(LowerError::Declined(
            DeclineReason::IdentitySensitive { .. },
        ))) => {}
        Err(e) => panic!("{e}"),
    }
    // when the state variable is dynamic, the incomparable field test declines instead of
    // short-circuiting on a written-earlier field
    let dynamic_body = r#"Init == s \in {{[b |-> 1, a |-> 2]}, {[b |-> 1, a |-> 1]}}
Next == s' = s
Inv == s \subseteq [a : {1}, b : {"bad"}]"#;
    assert!(initial_error(&reference_verdict(
        dynamic_body,
        &Options::default()
    )));
    match fixture(dynamic_body, "INVARIANT Inv")
        .compile(CompileRequest::verdict(CPU), Default::default())
    {
        Err(pipeline::CompileError::Compile(LowerError::Declined(
            DeclineReason::IdentitySensitive { .. },
        ))) => {}
        Ok(_) => panic!("compiled a dynamic record-set test TLC raises on"),
        Err(e) => panic!("{e}"),
    }
    // with both fields comparable the order decides nothing and the product compiles
    let body = r#"Init == s = {[b |-> 1, a |-> 2]}
Next == s' = s
Inv == s \subseteq [a : {2}, b : {1}]"#;
    let p = fixture(body, "INVARIANT Inv")
        .compile(CompileRequest::verdict(CPU), Default::default())
        .unwrap();
    let m = p.lir().unwrap();
    assert_eq!(
        CompiledModel::compile(m)
            .unwrap()
            .invariants_hold(&m.meta.init),
        0
    );
}

#[test]
fn sparse_variant_records_decode_in_model_value_order() {
    // TLC 2026.11.28 steps from {[type |-> "a", p |-> P2]} to
    // {[type |-> "a", p |-> P1], [type |-> "a", p |-> P2]} and reports Small violated
    // (exit 12). The 73 records s holds are listed as one enumeration, so two of them that
    // differ on a model value decode in the order of the model values' names
    let f = Fixture::load(
        "Sparse",
        r#"---- MODULE Sparse ----
EXTENDS Naturals, FiniteSets
CONSTANTS P1, P2
VARIABLE s
Init == s \in {{[type |-> "a", p |-> P2]}} \cup {{[type |-> "b", p |-> P1, n |-> i]} : i \in 0..70}
Next == s' = s \cup {[type |-> "a", p |-> P1]}
Small == Cardinality(s) < 2
===="#,
        "CONSTANTS P1 = P1 P2 = P2\nINIT Init NEXT Next INVARIANT Small\n",
    )
    .unwrap();
    let p = f
        .compile(CompileRequest::verdict(CPU), Default::default())
        .unwrap();
    assert!(
        matches!(p.plan().schema.vars[0].repr, VarRepr::SparseSet { .. }),
        "{:?}",
        p.plan().schema.vars[0].repr
    );
    let m = p.lir().unwrap();
    let jit = CompiledModel::compile(m).unwrap();
    let l = p.layout();
    let rec = |model: &str| {
        Val::Rec(vec![
            ("type".into(), Val::Str("a".into())),
            ("p".into(), Val::Model(model.into())),
        ])
    };
    let inits: Vec<&[u64]> = m.meta.init.chunks(l.words()).collect();
    assert_eq!(inits.len(), 72);
    let start = inits
        .iter()
        .find(|s| l.try_decode_var(s, 0) == Ok(Val::Set(vec![rec("P2")])))
        .expect("the initial state of one record of type a");
    let mut out = StateBuf::new(l.words());
    assert_eq!(jit.successors(start, &mut out), 1);
    let next = out.states().next().unwrap();
    assert_eq!(
        l.try_decode_var(next, 0),
        Ok(Val::Set(vec![rec("P1"), rec("P2")]))
    );
    assert_eq!(jit.invariants_hold(next), 1);
}

#[test]
fn sparse_sets_of_variant_record_bitsets_decode_in_field_name_order() {
    // `s` holds two sets of records on different domains, each a bitset over the record
    // alternatives inside the sparse set. TLC 2026.11.28 orders them by their members' field
    // names, `b` interned before `a`, and prints {{[b |-> 2]}, {[a |-> 1]}}
    let f = Fixture::load(
        "Sparse",
        r#"---- MODULE Sparse ----
VARIABLE s
Init == s = {{[b |-> 2]}, {[a |-> 1]}}
Next == UNCHANGED s
===="#,
        "INIT Init NEXT Next\n",
    )
    .unwrap();
    let p = f
        .compile(CompileRequest::verdict(CPU), Default::default())
        .unwrap();
    assert!(
        matches!(p.plan().schema.vars[0].repr, VarRepr::SparseSet { .. }),
        "{:?}",
        p.plan().schema.vars[0].repr
    );
    let m = p.lir().unwrap();
    let l = p.layout();
    let inits: Vec<&[u64]> = m.meta.init.chunks(l.words()).collect();
    assert_eq!(inits.len(), 1);
    let rec = |name: &str, v: i64| Val::Set(vec![Val::Rec(vec![(name.into(), Val::Int(v))])]);
    assert_eq!(
        l.try_decode_var(inits[0], 0),
        Ok(Val::Set(vec![rec("b", 2), rec("a", 1)]))
    );
}

#[test]
fn choosing_from_a_runtime_set_checks_it_is_nonempty_first() {
    // TLC 2026.11.28 raises its CHOOSE error on the initial state {} (exit 75) and takes 1,
    // the least member, from {1, 1000000}
    let p = fixture(
        r"Init == s \in {{}, {1, 1000000}}
Next == s' = s
Inv == (CHOOSE x \in s : TRUE) = 1",
        "INVARIANT Inv",
    )
    .compile(CompileRequest::verdict(CPU), Default::default())
    .unwrap();
    let m = p.lir().unwrap();
    let jit = CompiledModel::compile(m).unwrap();
    let l = p.layout();
    let mut codes: Vec<(Val, u32)> = m
        .meta
        .init
        .chunks(l.words())
        .map(|s| (l.try_decode_var(s, 0).unwrap(), jit.invariants_hold(s)))
        .collect();
    codes.sort_by_key(|(_, code)| *code);
    assert_eq!(
        codes,
        [
            (Val::Set(vec![Val::Int(1), Val::Int(1000000)]), 0),
            (Val::Set(vec![]), 1 | m.meta.inv_eval_error),
        ]
    );
    // the first member is partial: the check just before it must prove the set nonempty
    let t = Tree::new(NameTable::new(std::iter::empty()));
    let set = CoreVal::Static(t.set(vec![t.int(1)]).unwrap());
    assert_eq!(
        verify_program(program(Sort::Int, CoreExpr::First(set))).err(),
        Some(CoreVerifyError::UnguardedPartial(TempId(0)))
    );
}

/// How a compile under `-maxSetSize 10` must end for one set build
#[derive(Debug, PartialEq)]
enum Built {
    /// The facts prove the build stays within TLC's limit and the invariant holds
    Compiles,
    /// The facts count this many entries before normalizing, past TLC's limit
    Declines(Option<u64>),
}

#[test]
fn set_builds_charge_the_entries_tlc_adds_before_normalizing() {
    // TLC 2026.11.28 under -maxSetSize 10. A lazy union, cap, difference, filter or UNION
    // walks every member of every operand, repeats and all, into one vector before
    // normalizing, so a union of two 8-member powersets raises (exit 75) though it holds 8
    // members. An eager union copies its receiver and adds only members it lacks, so a
    // literal receiver before a 10-entry map passes where the map as receiver raises.
    // A cap of an 8-entry union passes once its 4 members fit. A variable's set passes as
    // TLC holds 1..8 built, but a set a variable holds may be a lazy union, whose union with
    // itself walks 16 entries, so the compiled model declines it
    let p = r"(SUBSET s)";
    let cases = [
        (
            "1..3",
            format!(r"Cardinality({p} \cup {p}) = 8"),
            true,
            Built::Declines(Some(16)),
        ),
        (
            "1..3",
            format!(r"{{}} \in ({p} \cup {p})"),
            false,
            Built::Compiles,
        ),
        (
            "1..2",
            format!(r"Cardinality(({p} \cup {p}) \cup {p}) = 4"),
            true,
            Built::Declines(Some(12)),
        ),
        (
            "1..3",
            format!(r"Cardinality({p} \cup {{{{1}},{{2}},{{3}}}}) = 8"),
            true,
            Built::Declines(Some(11)),
        ),
        (
            "1..10",
            r"Cardinality({1 : i \in s} \cup {2}) = 2".to_string(),
            true,
            Built::Declines(Some(11)),
        ),
        (
            "1..10",
            r"Cardinality({2} \cup {1 : i \in s}) = 2".to_string(),
            false,
            Built::Compiles,
        ),
        // fingerprinting keeps the interval, so its union with itself is built at once and
        // copies its 8 entries
        (
            "1..8",
            r"Cardinality(s \cup s) = 8".to_string(),
            false,
            Built::Compiles,
        ),
        (
            "1..3",
            format!(r"Cardinality(({p} \cup {p}) \cap {p}) = 8"),
            true,
            Built::Declines(Some(16)),
        ),
        (
            "1..3",
            format!(r"Cardinality(({p} \cup {p}) \ {{}}) = 8"),
            true,
            Built::Declines(Some(16)),
        ),
        (
            "1..3",
            format!(r"Cardinality({{y \in ({p} \cup {p}) : TRUE}}) = 8"),
            true,
            Built::Declines(Some(16)),
        ),
        (
            "1..2",
            format!(r"Cardinality(({p} \cup {p}) \cap {p}) = 4"),
            false,
            Built::Compiles,
        ),
        (
            "1..3",
            format!(r"Cardinality(UNION {{{p} \cup {p}}}) = 8"),
            true,
            Built::Declines(Some(16)),
        ),
        (
            "1..2",
            format!(r"Cardinality(UNION {{{p} \cup {p}, {{}}}}) = 4"),
            false,
            Built::Compiles,
        ),
        // UNION walks both members' entries, 6 and 6, though they share 5
        (
            "{}",
            r"Cardinality(UNION ({1..6} \cup {2..7})) = 7".to_string(),
            true,
            Built::Declines(Some(12)),
        ),
        (
            "1..10",
            r"Cardinality({1 : i \in s} \cap {1,2}) = 1".to_string(),
            false,
            Built::Compiles,
        ),
        // an empty receiver hands back the map itself, its 10 entries and all
        (
            "{}",
            r"Cardinality((s \cup {1 : i \in 1..10}) \cup {2}) = 2".to_string(),
            true,
            Built::Declines(Some(11)),
        ),
        // an eager cap keeps each of its receiver's 10 entries it admits
        (
            "{}",
            r"Cardinality(({1 : i \in 1..10} \cap {1}) \cup {2}) = 2".to_string(),
            true,
            Built::Declines(Some(11)),
        ),
    ];
    for (init, inv, tlc_raises, want) in cases {
        let body = format!("Init == s = {init}\nNext == s' = s\nInv == {inv}");
        if tlc_raises {
            let reference = reference_verdict(&body, &bounded_options());
            assert!(initial_error(&reference), "{body}: {reference:?}");
        } else {
            let reference = reference_verdict(&body, &bounded_options());
            assert_eq!(reference, Verdict::Passed, "{body}");
        }
        let f = Fixture::load_with(
            "Sparse",
            &module(&body),
            "INIT Init NEXT Next INVARIANT Inv\n",
            bounded_options(),
        )
        .unwrap();
        let got = match f.compile(CompileRequest::verdict(CPU), Default::default()) {
            Ok(p) => {
                let m = p.lir().unwrap();
                let jit = CompiledModel::compile(m).unwrap();
                assert_eq!(jit.invariants_hold(&m.meta.init), 0, "{body}");
                Built::Compiles
            }
            Err(pipeline::CompileError::Compile(LowerError::Declined(
                DeclineReason::UnboundedSet { entries, limit, .. },
            ))) => {
                assert_eq!(limit, MAX_SET_SIZE, "{body}");
                Built::Declines(entries)
            }
            Err(e) => panic!("{body}: {e}"),
        };
        assert_eq!(got, want, "{body}");
    }
}

#[test]
fn sparse_sets_of_record_sets_decode_strings_and_model_values_in_tlc_order() {
    // `s` holds three sets of records on one domain, two of the same size that compare by the
    // string or model value a record holds, so the sorted slots must follow TLC's order. TLC
    // 2026.11.28 orders strings by their text and model values by their declaration, and
    // prints
    // {{[a |-> "b"]}, {[a |-> "zz"]}, {[a |-> "b"], [a |-> "zz"]}} and
    // {{[a |-> m2]}, {[a |-> m1]}, {[a |-> m2], [a |-> m1]}}
    let cases = [
        (
            "VARIABLE s\nInit == s = {{[a |-> \"zz\"]}, {[a |-> \"b\"]}, {[a |-> \"b\"], [a |-> \"zz\"]}}",
            "",
            [Val::Str("b".into()), Val::Str("zz".into())],
        ),
        (
            "CONSTANTS m2, m1\nVARIABLE s\nInit == s = {{[a |-> m1]}, {[a |-> m2]}, {[a |-> m1], [a |-> m2]}}",
            "CONSTANTS m2 = m2 m1 = m1\n",
            [Val::Model("m2".into()), Val::Model("m1".into())],
        ),
    ];
    for (body, constants, [first, second]) in cases {
        let f = Fixture::load(
            "Sparse",
            &format!("---- MODULE Sparse ----\n{body}\nNext == UNCHANGED s\n===="),
            &format!("{constants}INIT Init NEXT Next\n"),
        )
        .unwrap();
        let p = f
            .compile(CompileRequest::verdict(CPU), Default::default())
            .unwrap();
        assert!(
            matches!(p.plan().schema.vars[0].repr, VarRepr::SparseSet { .. }),
            "{body}: {:?}",
            p.plan().schema.vars[0].repr
        );
        let m = p.lir().unwrap();
        let l = p.layout();
        let inits: Vec<&[u64]> = m.meta.init.chunks(l.words()).collect();
        assert_eq!(inits.len(), 1, "{body}");
        let rec = |v: &Val| Val::Rec(vec![("a".into(), v.clone())]);
        assert_eq!(
            l.try_decode_var(inits[0], 0),
            Ok(Val::Set(vec![
                Val::Set(vec![rec(&first)]),
                Val::Set(vec![rec(&second)]),
                Val::Set(vec![rec(&first), rec(&second)]),
            ])),
            "{body}"
        );
    }
}
