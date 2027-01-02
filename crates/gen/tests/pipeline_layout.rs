//! Packed states and trace metadata of the verified executable
#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use pipeline::Fixture;
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, CompiledArtifact, CompiledPackage, EffectGrant, ProbePlatform,
};
use warpspec_lir::{
    RunnerSource, VerifyError, emit_runner, ir::LayoutId, opt::optimize, verify, verify::MetaFault,
};
use warpspec_trace::{Layout, Val};

const VERDICT: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

fn compile(body: &str) -> CompiledPackage {
    Fixture::load(
        "Packed",
        &format!("---- MODULE Packed ----\nEXTENDS Naturals\n{body}\n====\n"),
        "INIT Init\nNEXT Next\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap()
}

#[test]
fn placement_decodes_initial_states_and_rejects_unused_bits_and_codes() {
    let p = compile(
        r#"VARIABLES x, y, z
Init == x = 42 /\ y \in {"a", "b", "c"} /\ z \in 0..2
Next == UNCHANGED <<x,y,z>>"#,
    );
    let layout = p.layout();
    let m = p.lir().unwrap();
    let schema = &p.plan().schema;
    assert_eq!(layout.words(), 1);
    assert_eq!(layout.words() as u64, schema.state_words);
    let positions: Vec<_> = schema
        .vars
        .iter()
        .map(|v| {
            let pos = v.placement().get(0).unwrap();
            (pos.word(), pos.offset(), pos.width().bits())
        })
        .collect();
    assert_eq!(positions, [(0, 0, 0), (0, 0, 2), (0, 2, 2)]);
    assert_eq!(m.meta.init, [0, 4, 8, 1, 5, 9, 2, 6, 10]);
    assert_eq!(
        layout.try_decode(&m.meta.init[8..]).unwrap(),
        [
            ("x", Val::Int(42)),
            ("y", Val::Str("c".into())),
            ("z", Val::Int(2))
        ]
    );
    for word in [3, 12, 16, 1 << 63] {
        assert_eq!(layout.try_decode(&[word]).ok(), None);
    }
    assert_eq!(layout.decode_var(&[0], 3), None);
    assert_eq!(layout.decode_var(&[], 0), None);
    assert_eq!(layout.decode_var(&[0, 0], 0), None);
}

#[test]
fn layout_identity_binds_slots_variables_and_universes() {
    let p = compile(
        r#"VARIABLES a, b
Init == a \in {"a", "b"} /\ b \in {"x", "y"}
Next == UNCHANGED <<a,b>>"#,
    );
    let layout = p.layout();
    let model = p.lir().unwrap();
    let id = LayoutId::of(layout);
    assert_eq!(model.meta.layout, Some(id));
    assert_eq!(layout.try_slot_name(1), None);
    let original = serde_json::to_value(layout).unwrap();
    let restored: Layout = serde_json::from_value(original.clone()).unwrap();
    assert_eq!(restored, *layout);
    assert_eq!(
        restored.try_decode(&[3]).unwrap(),
        [("a", Val::Str("b".into())), ("b", Val::Str("y".into()))]
    );
    let mut invalid = original.clone();
    invalid["vars"][0]["lay"]["Leaf"]["ty"]["Enum"]["univ"] = 2.into();
    assert_eq!(
        serde_json::from_value::<Layout>(invalid)
            .unwrap_err()
            .classify(),
        serde_json::error::Category::Data
    );
    assert_eq!(original["univs"].as_array().unwrap().len(), 2);
    for change in 0..5 {
        let mut json = original.clone();
        match change {
            0 => json["univs"].as_array_mut().unwrap().swap(0, 1),
            1 => json["vars"][0]["name"] = "other".into(),
            2 => json["slots"][0] = "other".into(),
            3 => json["vars"][0]["lay"]["Leaf"]["ty"] = "Bool".into(),
            _ => json["vars"][0]["lay"]["Leaf"]["at"]["off"] = 2.into(),
        }
        let wrong: Layout = serde_json::from_value(json).unwrap();
        assert_eq!(wrong.words(), layout.words());
        assert_ne!(LayoutId::of(&wrong), id);
        let err = emit_runner(
            model,
            &RunnerSource {
                header: &[],
                layout: &wrong,
            },
        )
        .err()
        .unwrap();
        assert_eq!(err.kind, warpspec_lir::gpu::Kind::UnsupportedConstruct);
    }
}

#[test]
fn ordered_splits_and_fault_sites_survive_optimization() {
    let p = Fixture::load(
        "PruningFault",
        include_str!("../../ptx/fixtures/PruningFault.tla"),
        include_str!("../../ptx/fixtures/PruningFault.cfg"),
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let m = p.lir().unwrap();
    assert_eq!(m.meta.tlc_action_ids, [0, 0, 1, 1]);
    assert_eq!(p.layout().slot_names(), ["Next", "Next", "Next", "Next"]);
    assert!(m.meta.optimized);
    assert!(m.meta.checks.verdict().is_ok());
    assert!(m.meta.sites.iter().any(|s| s.fault
        == warpspec_abi::FaultKind::ConstraintError(warpspec_abi::FaultCause::AssertFalse)));
    let mut broken = m.clone().into_module();
    broken.meta.sites[0].id = 1;
    assert!(matches!(
        verify(broken),
        Err(VerifyError::Metadata(MetaFault::FaultSiteOutOfPlace))
    ));
    let optimized = optimize(&m.clone().into_module());
    assert_eq!(optimized.meta.sites, m.meta.sites);
    assert_eq!(optimized.meta.layout, m.meta.layout);
    assert_eq!(optimized.meta.tlc_action_ids, [0, 0, 1, 1]);
    let actions = compile(
        r"VARIABLE x
Init == x = 0
A == x' = 1
B == x' = 2
Next == A \/ B",
    );
    assert_eq!(actions.layout().slot_names(), ["A", "B"]);
    assert_eq!(actions.lir().unwrap().meta.tlc_action_ids, [0, 1]);
}

#[test]
fn optimized_probe_never_becomes_a_verdict() {
    let request = CompileRequest::probe(ProbePlatform::Cpu);
    let p = Fixture::load(
        "Watched",
        r"---- MODULE Watched ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Back == []<>(x = 0)
Key == x
Sym == Permutations({a, b})
====",
        "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nPROPERTY Back\nVIEW Key\nSYMMETRY Sym\n",
    )
    .unwrap()
    .compile(request, Default::default())
    .unwrap();
    assert_eq!(p.request(), request);
    assert!(p.lir().is_none());
    let CompiledArtifact::Probe(m) = p.artifact() else {
        panic!("expected probe")
    };
    assert!(m.meta.optimized && m.meta.checks.verdict().is_err());
    assert_eq!(m.meta.layout, Some(LayoutId::of(p.layout())));
    assert_eq!(
        verify(m.clone().into_module()).err(),
        Some(VerifyError::DroppedChecks)
    );
}

#[test]
fn nested_values_use_their_own_universes_and_placements() {
    let p = compile(
        r#"VARIABLES rec, flags
Init == rec = [count |-> 42, label |-> "red"] /\ flags = {1, 3}
Next == rec' = [count |-> 43, label |-> "blue"] /\ flags' = {2}"#,
    );
    let m = p.lir().unwrap();
    assert_eq!(
        p.layout().try_decode(&m.meta.init).unwrap(),
        [
            (
                "rec",
                Val::Rec(vec![
                    ("count".into(), Val::Int(42)),
                    ("label".into(), Val::Str("red".into()))
                ])
            ),
            ("flags", Val::Set(vec![Val::Int(1), Val::Int(3)])),
        ]
    );
}

#[test]
fn non_identifier_string_keys_decode_as_functions_matching_tlc() {
    let p = compile(
        r#"VARIABLE f
Init == f = [s \in {"node-1", "ok"} |-> 0]
Next == f' = [f EXCEPT !["node-1"] = 1]"#,
    );
    let m = p.lir().unwrap();
    let decoded = p.layout().try_decode(&m.meta.init).unwrap();
    assert_eq!(
        decoded,
        [(
            "f",
            Val::Fun(vec![
                (Val::Str("node-1".into()), Val::Int(0)),
                (Val::Str("ok".into()), Val::Int(0)),
            ])
        )]
    );
    assert_eq!(decoded[0].1.to_tla(), r#"("node-1" :> 0 @@ "ok" :> 0)"#);
}

#[test]
fn sequence_and_sparse_set_layouts_decode_and_emit_rust_runners() {
    let p = Fixture::load(
        "SeqSparse",
        r#"---- MODULE SeqSparse ----
EXTENDS Naturals, Sequences
VARIABLES q, s, f
Init == q = <<1, 2>> /\ s = {1, 2} /\ f = [k \in {1, 2} |-> k]
Next == /\ Len(q) < 3 /\ q' = Append(q, 3)
        /\ s' = IF 65 \in s THEN s ELSE s \cup {65}
        /\ f' = f
====
"#,
        "INIT Init\nNEXT Next\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let m = p.lir().unwrap();
    let decoded = p.layout().try_decode(&m.meta.init).unwrap();
    assert_eq!(
        decoded,
        [
            ("q", Val::Seq(vec![Val::Int(1), Val::Int(2)])),
            ("s", Val::Set(vec![Val::Int(1), Val::Int(2)])),
            ("f", Val::Seq(vec![Val::Int(1), Val::Int(2)])),
        ]
    );
    let emitted = emit_runner(
        m,
        &RunnerSource {
            header: &[],
            layout: p.layout(),
        },
    )
    .unwrap();
    // Each Lay::Sequence and Lay::Members binds its count leaf once rather than per element
    assert!(emitted.code.contains("v.open(Kind::Seq);"));
    assert!(emitted.code.contains("v.open(Kind::Set);"));
    assert!(emitted.code.contains("let n"));
}

#[test]
fn stated_bounds_keep_widerow_ewd998_and_lamport_mutex_compact() {
    use std::path::Path;
    use warpspec_gen::pipeline::compile;
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (spec, cfg, want_words) in [
        ("specs/bench/WideRow.tla", "specs/bench/WideRow.cfg", 19u64),
        (
            "specs/ewd998/EWD998.tla",
            "specs/ewd998/EWD998_N3_safety.cfg",
            1u64,
        ),
        (
            "specs/lamport_mutex/MCLamportMutex.tla",
            "specs/lamport_mutex/MCLamportMutex.cfg",
            3u64,
        ),
    ] {
        let snap = startup(
            &root.join(spec),
            &root.join(cfg),
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| match outcome {
                StartupOutcome::Ready(ready) => Ok(ready.snapshot().unwrap().clone()),
                StartupOutcome::Settled(r) => panic!("{spec}: settled: {:?}", r.verdict),
            },
        )
        .unwrap();
        let input = snap.compiler_input(VERDICT).unwrap();
        let pkg = compile(&input, Default::default()).unwrap_or_else(|e| panic!("{spec}: {e}"));
        assert_eq!(pkg.plan().schema.state_words, want_words, "{spec}");
    }
}

#[test]
fn quantified_and_compound_bounds_narrow_without_over_narrowing_empty_domains() {
    let bounded = Fixture::load(
        "QuantBounds",
        r#"---- MODULE QuantBounds ----
EXTENDS Naturals, Sequences
VARIABLES clock, q, s
Init == /\ clock = [p \in 1..3 |-> 0]
        /\ q = [p \in 1..2 |-> <<>>]
        /\ s = {}
Next == /\ \E p \in 1..3 : clock' = [clock EXCEPT ![p] = @ + 1]
        /\ q' = [p \in 1..2 |-> IF Len(q[p]) < 3 THEN Append(q[p], 1) ELSE <<>>]
        /\ s' = IF s = {} THEN {1} ELSE {}
Keep == /\ \A p \in 1..3 : clock[p] <= 5
        /\ \A p \in 1..2 : Len(q[p]) <= 3
        /\ \A x \in s : clock[1] <= 1
TypeOK == clock \in [1..3 -> 0..255]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    // `s` can be empty, so `\A x \in s : clock[1] <= 1` must not over-narrow `clock` below 5
    let clock = bounded
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "clock")
        .unwrap();
    // three clocks up to 6, and no length: every value has three of them
    assert_eq!(clock.bit_width().bits(), 9, "clock={:?}", clock.repr);
}

/// An update keeps the length of the sequence it is made on, whatever bounds its elements
#[test]
fn an_update_keeps_a_sequence_at_one_length() {
    let row = "[i \\in 0..4 |-> 0]";
    for (name, init, next, bits) in [
        (
            "UpIntervals",
            "[j \\in 1..2 |-> 0]".to_string(),
            "[x EXCEPT ![1] = @ + 1]",
            12,
        ),
        (
            "UpTuple",
            format!("<<{row}, {row}>>"),
            "[x EXCEPT ![1][0] = @ + 1]",
            60,
        ),
        (
            "UpNested",
            format!("[j \\in 1..2 |-> {row}]"),
            "[x EXCEPT ![1] = [@ EXCEPT ![0] = @ + 1]]",
            60,
        ),
        (
            "UpPositions",
            "[j \\in 1..2 |-> [i \\in 1..5 |-> 0]]".to_string(),
            "[x EXCEPT ![1][1] = @ + 1]",
            60,
        ),
        (
            "UpRecords",
            "[j \\in 1..2 |-> [a |-> 0, b |-> 0]]".to_string(),
            "[x EXCEPT ![1].a = @ + 1]",
            12,
        ),
        // a sequence that grows has no one length, so it stores one of up to 64
        ("UpAppend", "<<0>>".to_string(), "Append(x, 0)", 7),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nVARIABLES x, n\n\
             Init == x = {init} /\\ n = 0\n\
             Next == n < 3 /\\ n' = n + 1 /\\ x' = {next}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let compiled = (Fixture::load(name, &tla, cfg).unwrap())
            .compile(VERDICT, Default::default())
            .unwrap();
        let vars = &compiled.plan().schema.vars;
        let x = vars.iter().find(|v| v.name == "x").unwrap();
        assert_eq!(x.bit_width().bits(), bits, "{name}: {:?}", x.repr);
    }
}

#[test]
fn nested_empty_quantifier_and_operator_arg_do_not_over_narrow_bounds() {
    // an inner quantifier over a possibly empty set `s` inside `\A i \in DOMAIN q` makes the
    // body vacuous when `s = {}`, so `q` must keep its full 0..255 element bound rather than
    // narrowing to 0..1
    let nested = Fixture::load(
        "NestedEmptyQuant",
        r#"---- MODULE NestedEmptyQuant ----
EXTENDS Naturals, Sequences
VARIABLES q, s
Init == q = <<0>> /\ s = {}
Next == /\ q' = <<IF q[1] < 10 THEN q[1] + 1 ELSE 0>>
        /\ s' = IF s = {} /\ q[1] = 0 THEN {1} ELSE {}
Keep == \A i \in DOMAIN q : \A j \in s : q[i] <= 1
TypeOK == q \in [1..1 -> 0..255]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let q = nested
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "q")
        .unwrap();
    assert!(
        q.bit_width().bits() >= 4,
        "q must not over-narrow to 0..1 when inner quantifier can be empty: {:?}",
        q.repr
    );

    // an operator argument `Ok(turn)` sharing the shape `1..3` with an enclosing `\A p \in 1..3`
    // must not alias the quantified binder and narrow all entries of `clock` to `<= 5`
    let op_arg = Fixture::load(
        "OpArgQuantAlias",
        r#"---- MODULE OpArgQuantAlias ----
EXTENDS Naturals
VARIABLES clock, turn
Ok(q) == clock[q] <= 5
Init == clock = [p \in 1..3 |-> 0] /\ turn = 1
Next == /\ \E p \in 1..3 : clock' = [clock EXCEPT ![p] = IF @ < 20 THEN @ + 1 ELSE 0]
        /\ turn' \in 1..3
Keep == \A p \in 1..3 : Ok(turn)
TypeOK == clock \in [1..3 -> 0..255]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let clock = op_arg
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "clock")
        .unwrap();
    assert!(
        clock.bit_width().bits() > 11,
        "clock must not narrow to 0..5 through operator argument turn: {:?}",
        clock.repr
    );

    let let_quant = Fixture::load(
        "LetQuantDomain",
        r#"---- MODULE LetQuantDomain ----
EXTENDS Naturals
VARIABLES n, f
Init == n \in 1..3 /\ f = [i \in 1..3 |-> 0]
Next == n' \in 1..3 /\ \E p \in 1..3 : f' = [f EXCEPT ![p] = IF @ < 9 THEN @ + 1 ELSE 0]
Keep == LET k == n IN \A b \in {3} : \A i \in 1..k : f[i] <= 5
TypeOK == f \in [1..3 -> 0..9]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let f_var = let_quant
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "f")
        .unwrap();
    assert!(
        f_var.bit_width().bits() >= 10,
        "f must keep 0..9, not narrow to 0..5 via shifted LET scope: {:?}",
        f_var.repr
    );

    let let_quant_comma = Fixture::load(
        "LetQuantDomainComma",
        r#"---- MODULE LetQuantDomainComma ----
EXTENDS Naturals
VARIABLES n, f
Init == n \in 1..3 /\ f = [i \in 1..3 |-> 0]
Next == n' \in 1..3 /\ \E p \in 1..3 : f' = [f EXCEPT ![p] = IF @ < 9 THEN @ + 1 ELSE 0]
Keep == LET k == n IN \A b \in {3}, i \in 1..k : f[i] <= 5
TypeOK == f \in [1..3 -> 0..9]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let f_comma = let_quant_comma
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "f")
        .unwrap();
    assert!(
        f_comma.bit_width().bits() >= 10,
        "f must keep 0..9, not narrow to 0..5 via shifted comma-quantifier LET scope: {:?}",
        f_comma.repr
    );

    // evaluating a nested conjunction inside `\A p` must not inherit the outer universal
    // binder into its local `assume` calls, or `flag[2]` would look unreachable and drop `y = 100`
    let eval_univ = Fixture::load(
        "EvalUnivIsolation",
        r#"---- MODULE EvalUnivIsolation ----
EXTENDS Naturals
VARIABLES clock, flag, y
Init == clock = [p \in 1..3 |-> 0] /\ flag = [p \in 1..3 |-> FALSE] /\ y = 0
Next == \/ /\ \E p \in 1..3 : clock' = [clock EXCEPT ![p] = IF @ < 9 THEN @ + 1 ELSE @]
           /\ flag' = [p \in 1..3 |-> clock'[p] > 5 /\ clock'[1] <= 5]
           /\ y' = y
        \/ flag[2] /\ y' = 100 /\ UNCHANGED <<clock, flag>>
Inv == \A p \in 1..3 : flag[p] = (clock[p] > 5 /\ clock[1] <= 5)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let y_var = eval_univ
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "y")
        .unwrap();
    assert!(
        y_var.bit_width().bits() > 0,
        "y = 100 must remain reachable in layout: {:?}",
        y_var.repr
    );
}

#[test]
fn open_next_preserves_initial_integer_bounds() {
    // initial values near i32::MAX must still fit the layout even when Next opens the upper
    // bound on the first exact round (either by overflowing i32 or via an unbounded set)
    for (name, body) in [
        (
            "OverflowRound",
            r#"EXTENDS Integers
VARIABLE x
Init == x \in {0, 2147483647}
Next == x' = IF x > 2147483647 THEN x ELSE IF x = 0 THEN 0 ELSE x + 1"#,
        ),
        (
            "OpenNatRound",
            r#"EXTENDS Naturals
VARIABLE r
Init == r = [a |-> 1000]
Next == \E v \in {0, 1} : r' = IF v = 0 THEN r ELSE [a |-> r.a + 2147483647]"#,
        ),
    ] {
        let tla = format!("---- MODULE {name} ----\n{body}\n====\n");
        let pkg = Fixture::load(name, &tla, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
            .unwrap()
            .compile(VERDICT, Default::default())
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let m = pkg.lir().unwrap();
        let w = pkg.plan().schema.state_words as usize;
        assert!(
            !m.meta.init.is_empty() && m.meta.init.len().is_multiple_of(w),
            "{name}: expected initial states to pack"
        );
        let first = pkg.layout().try_decode(&m.meta.init[..w]).unwrap();
        assert!(!first.is_empty(), "{name}: expected decoded initial state");
    }
}

#[test]
fn nested_and_comma_quantifiers_with_operator_calls_preserve_binder_identity() {
    // an inner quantifier over a different variable `q` must not alias `DOMAIN f[p]` from an
    // outer quantifier even when both binders have identical slot shapes (1..2)
    let shadowed_domain = Fixture::load(
        "ShadowedDomainOf",
        r#"---- MODULE ShadowedDomainOf ----
EXTENDS Naturals
VARIABLE f
Init == f = [p \in 1..2 |-> [i \in 1..2 |-> 0]]
Next == \E p \in 1..2, i \in 1..2 :
            f' = [f EXCEPT ![p][i] = IF @ < 9 THEN @ + 1 ELSE 0]
Inv == \A p \in 1..2 : \A i \in DOMAIN f[p] : \A q \in {1} : f[q][i] <= 5
TypeOK == f \in [1..2 -> [1..2 -> 0..9]]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Inv\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let f_shadow = shadowed_domain
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "f")
        .unwrap();
    // 2x2 entries of 0..9 need 4 bits each, and no length, which never varies; wrongly narrowing
    // f[2] would shrink the shared element width below 4 bits
    assert_eq!(
        f_shadow.bit_width().bits(),
        16,
        "f[2] must keep 0..9, not narrow through shadowed q in DOMAIN f[p]: {:?}",
        f_shadow.repr
    );

    // comma-separated quantifiers interleaved with operator calls of identical slot shape must
    // keep distinct binder frames so an operator parameter cannot alias a quantified variable
    let interleaved = Fixture::load(
        "CommaQuantOpCall",
        r#"---- MODULE CommaQuantOpCall ----
EXTENDS Naturals
VARIABLE clock
Init == clock = [p \in 1..3 |-> 0]
Next == \E p \in 1..3 : clock' = [clock EXCEPT ![p] = IF @ < 9 THEN @ + 1 ELSE 0]
CheckOne(k) == clock[k] <= 5
Keep == \A a \in 1..3, b \in 1..3 : (a = 1 => CheckOne(a)) /\ (b = 1 => CheckOne(b))
TypeOK == clock \in [1..3 -> 0..9]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let clock_var = interleaved
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "clock")
        .unwrap();
    // clock[2] and clock[3] still reach 9 (4 bits each), plus clock[1] <= 5 (3 bits) => >= 11
    assert!(
        clock_var.bit_width().bits() >= 11,
        "clock[2..3] must keep 0..9 across comma quantifiers and operator calls: {:?}",
        clock_var.repr
    );

    // positive scope-aware same_place: when inner quantifier uses the SAME outer binder `p`
    // in `DOMAIN f[p]` and `f[p][i] <= 5`, every entry narrows to 3-bit ints (0..6 after +1
    // before CONSTRAINT), strictly narrower than the shadowed case above (4-bit ints, 0..9)
    let scoped_narrow = Fixture::load(
        "ScopedDomainOfNarrow",
        r#"---- MODULE ScopedDomainOfNarrow ----
EXTENDS Naturals
VARIABLE f
Init == f = [p \in 1..2 |-> [i \in 1..2 |-> 0]]
Next == \E p \in 1..2, i \in 1..2 :
            f' = [f EXCEPT ![p][i] = IF @ < 9 THEN @ + 1 ELSE 0]
Inv == \A p \in 1..2 : \A i \in DOMAIN f[p] : f[p][i] <= 5
TypeOK == f \in [1..2 -> [1..2 -> 0..9]]
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Inv\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let f_narrow = scoped_narrow
        .plan()
        .schema
        .vars
        .iter()
        .find(|v| v.name == "f")
        .unwrap();
    assert!(
        f_narrow.bit_width().bits() < f_shadow.bit_width().bits(),
        "f must narrow strictly more when inner DOMAIN f[p] refers to the same outer p ({} bits) than when shadowed by q ({} bits): narrow={:?}, shadow={:?}",
        f_narrow.bit_width().bits(),
        f_shadow.bit_width().bits(),
        f_narrow.repr,
        f_shadow.repr
    );
}

#[test]
fn unprimed_let_reused_across_sixteen_primed_assignments_compiles_compactly() {
    // an expensive unprimed LET referenced across 16 primed assignments (and alongside a
    // sibling primed LET) must stay cached across every assignment instead of recompiling
    let two_assigns = Fixture::load(
        "UnprimedLetTwoAssigns",
        r#"---- MODULE UnprimedLetTwoAssigns ----
EXTENDS Naturals, FiniteSets
VARIABLES s1, s2, s3, v0, v1, chk
Init ==
    /\ s1 \in SUBSET (1..3)
    /\ s2 \in SUBSET (1..3)
    /\ s3 \in SUBSET (1..3)
    /\ v0 = 0 /\ v1 = 0 /\ chk = 0
Next ==
    LET m == Cardinality({k \in s1 : k % 2 = 1})
           + Cardinality({k \in s2 : k >= 2})
           + Cardinality({k \in s3 : k \in s1 \/ k \in s2})
           + Cardinality(s1 \cup s2)
           + Cardinality(s2 \cap s3)
        ok == m <= 12
        next_chk == v0' + 1
    IN /\ ok
       /\ s1' = s1 /\ s2' = s2 /\ s3' = s3
       /\ v0' = IF ok THEN m ELSE 0
       /\ v1' = m
       /\ chk' = next_chk
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let sixteen_assigns = Fixture::load(
        "UnprimedLetSixteenAssigns",
        r#"---- MODULE UnprimedLetSixteenAssigns ----
EXTENDS Naturals, FiniteSets
VARIABLES s1, s2, s3, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, chk
Init ==
    /\ s1 \in SUBSET (1..3)
    /\ s2 \in SUBSET (1..3)
    /\ s3 \in SUBSET (1..3)
    /\ v0 = 0 /\ v1 = 0 /\ v2 = 0 /\ v3 = 0
    /\ v4 = 0 /\ v5 = 0 /\ v6 = 0 /\ v7 = 0
    /\ v8 = 0 /\ v9 = 0 /\ v10 = 0 /\ v11 = 0
    /\ v12 = 0 /\ v13 = 0 /\ v14 = 0 /\ v15 = 0
    /\ chk = 0
Next ==
    LET m == Cardinality({k \in s1 : k % 2 = 1})
           + Cardinality({k \in s2 : k >= 2})
           + Cardinality({k \in s3 : k \in s1 \/ k \in s2})
           + Cardinality(s1 \cup s2)
           + Cardinality(s2 \cap s3)
        ok == m <= 12
        next_chk == v0' + 1
    IN /\ ok
       /\ s1' = s1 /\ s2' = s2 /\ s3' = s3
       /\ v0' = IF ok THEN m ELSE 0
       /\ v1' = m /\ v2' = m /\ v3' = m
       /\ v4' = m /\ v5' = m /\ v6' = m /\ v7' = m
       /\ v8' = m /\ v9' = m /\ v10' = m /\ v11' = m
       /\ v12' = m /\ v13' = m /\ v14' = m /\ v15' = m
       /\ chk' = next_chk
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let lir2 = format!("{:?}", two_assigns.lir().unwrap()).len();
    let lir16 = format!("{:?}", sixteen_assigns.lir().unwrap()).len();
    assert!(
        lir16 < lir2 * 3,
        "16-assignment unprimed LET should reuse cached m instead of recompiling: lir16={lir16}, lir2={lir2}"
    );
}

#[test]
fn six_operator_chain_and_member_shape_let_stay_compact() {
    // a 6-level operator DAG with small LETs calling Cardinality across 16 assignments must
    // stay cached across primed assignments without recomputing the chain
    let make_chain = |name: &str, vars: &str, init_vars: &str, assign_vars: &str| {
        format!(
            r#"---- MODULE {name} ----
EXTENDS Naturals, FiniteSets
VARIABLES s1, s2, {vars}
L0(a, b) == LET c == Cardinality({{k \in a : k % 2 = 1}}) + Cardinality(b) IN c + c
L1(a, b) == LET x == L0(a, b)
                y == L0(b, a)
            IN x + y + x
L2(a, b) == LET x == L1(a, b)
                y == L1(b, a)
            IN x + y + x
L3(a, b) == LET x == L2(a, b)
                y == L2(b, a)
            IN x + y + x
L4(a, b) == LET x == L3(a, b)
                y == L3(b, a)
            IN x + y + x
L5(a, b) == LET x == L4(a, b)
                y == L4(b, a)
            IN x + y + x
Init == s1 \in SUBSET (1..3) /\ s2 \in SUBSET (1..3) /\ {init_vars}
Next ==
    LET m == L5(s1, s2)
    IN /\ s1' = s1 /\ s2' = s2
       /\ {assign_vars}
====
"#
        )
    };
    let chain2 = Fixture::load(
        "OpChainTwo",
        &make_chain(
            "OpChainTwo",
            "v0, v1",
            r"v0 = 0 /\ v1 = 0",
            r"v0' = m /\ v1' = m",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let chain16 = Fixture::load(
        "OpChainSixteen",
        &make_chain(
            "OpChainSixteen",
            "v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15",
            "v0 = 0 /\\ v1 = 0 /\\ v2 = 0 /\\ v3 = 0 /\\ v4 = 0 /\\ v5 = 0 /\\ v6 = 0 /\\ v7 = 0 /\\ v8 = 0 /\\ v9 = 0 /\\ v10 = 0 /\\ v11 = 0 /\\ v12 = 0 /\\ v13 = 0 /\\ v14 = 0 /\\ v15 = 0",
            "v0' = m /\\ v1' = m /\\ v2' = m /\\ v3' = m /\\ v4' = m /\\ v5' = m /\\ v6' = m /\\ v7' = m /\\ v8' = m /\\ v9' = m /\\ v10' = m /\\ v11' = m /\\ v12' = m /\\ v13' = m /\\ v14' = m /\\ v15' = m",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let chain2_len = format!("{:?}", chain2.lir().unwrap()).len();
    let chain16_len = format!("{:?}", chain16.lir().unwrap()).len();
    assert!(
        chain16_len < chain2_len * 3,
        "6-operator chain LET must stay cached across 16 assignments: chain16={chain16_len}, chain2={chain2_len}"
    );

    // a LET inside a record-set membership test (`member_shape`) must receive a tracked
    // FrameId so sibling fields reuse the evaluated set instead of recomputing it
    let shared_let = Fixture::load(
        "MemberShapeSharedLet",
        r#"---- MODULE MemberShapeSharedLet ----
EXTENDS Naturals
VARIABLES s, r
Init == s \in SUBSET (1..4) /\ r = [a |-> <<1, 2>>, b |-> <<1, 2>>, c |-> <<1, 2>>, d |-> <<1, 2>>]
Next == s' = s /\ r' = r
Inv == r \in LET D == {<<k, k + 1>> : k \in s}
             IN [a : D \cup {<<1, 2>>}, b : D \cup {<<2, 3>>}, c : D \cup {<<3, 4>>}, d : D \cup {<<4, 5>>}]
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let distinct = Fixture::load(
        "MemberShapeDistinct",
        r#"---- MODULE MemberShapeDistinct ----
EXTENDS Naturals
VARIABLES s, r
Init == s \in SUBSET (1..4) /\ r = [a |-> <<1, 2>>, b |-> <<1, 2>>, c |-> <<1, 2>>, d |-> <<1, 2>>]
Next == s' = s /\ r' = r
Inv == r \in [
    a : {<<k, k + 1>> : k \in s} \cup {<<1, 2>>},
    b : {<<k, k + 2>> : k \in s} \cup {<<2, 3>>},
    c : {<<k, k + 3>> : k \in s} \cup {<<3, 4>>},
    d : {<<k, k + 4>> : k \in s} \cup {<<4, 5>>}
]
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let shared_len = format!("{:?}", shared_let.lir().unwrap()).len();
    let distinct_len = format!("{:?}", distinct.lir().unwrap()).len();
    assert!(
        shared_len < distinct_len,
        "member_shape LET frame must cache D across record-set fields: shared={shared_len}, distinct={distinct_len}"
    );
}

#[test]
fn let_recursive_unprimed_reused_across_twenty_assignments_stays_compact() {
    // a deeply nested LET RECURSIVE calling Cardinality on unprimed state must stay cached
    // across 20 primed assignments instead of hitting any static recursion cutoff
    let make_rec = |name: &str, vars: &str, init_vars: &str, assign_vars: &str| {
        format!(
            r#"---- MODULE {name} ----
EXTENDS Naturals, FiniteSets
VARIABLES s, {vars}
Red(k) ==
    LET RECURSIVE it(_)
        it(n) == IF n = 0 THEN 0
                 ELSE it(n - 1) + Cardinality({{i \in s : i <= n}})
    IN it(k)
Init == s \in SUBSET (1..4) /\ {init_vars}
Next ==
    LET m == Red(8)
    IN /\ s' = s
       /\ {assign_vars}
====
"#
        )
    };
    let rec2 = Fixture::load(
        "LetRecTwo",
        &make_rec(
            "LetRecTwo",
            "v0, v1",
            r"v0 = 0 /\ v1 = 0",
            r"v0' = m /\ v1' = m",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let rec20_vars = (0..20)
        .map(|i| format!("v{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let rec20_init = (0..20)
        .map(|i| format!("v{i} = 0"))
        .collect::<Vec<_>>()
        .join(" /\\ ");
    let rec20_assign = (0..20)
        .map(|i| format!("v{i}' = m"))
        .collect::<Vec<_>>()
        .join(" /\\ ");
    let rec20 = Fixture::load(
        "LetRecTwenty",
        &make_rec("LetRecTwenty", &rec20_vars, &rec20_init, &rec20_assign),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap()
    .compile(VERDICT, Default::default())
    .unwrap();
    let rec2_len = format!("{:?}", rec2.lir().unwrap()).len();
    let rec20_len = format!("{:?}", rec20.lir().unwrap()).len();
    assert!(
        rec20_len < rec2_len * 3,
        "LET RECURSIVE unprimed LET must stay cached across 20 assignments: rec20={rec20_len}, rec2={rec2_len}"
    );
}
