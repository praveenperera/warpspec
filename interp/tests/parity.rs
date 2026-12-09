//! Parity tests for lazy set membership/iteration, extra temporal conjuncts in
//! SPECIFICATION, tier-0 standard/community native overrides, and multi-threaded
//! parallel BFS determinism.

use std::path::{Path, PathBuf};
use std::time::Duration;

use warpspec_interp::{Limits, Options, Stop, Verdict, check};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("interp/ sits in the repository root")
        .to_path_buf()
}

fn check_temp(
    name: &str,
    tla: &str,
    cfg: &str,
    opts: &Options,
    limits: Limits,
) -> Result<warpspec_interp::Report, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_parity_{name}_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    let spec = dir.join(format!("{name}.tla"));
    let cfg_path = dir.join(format!("{name}.cfg"));
    std::fs::write(&spec, tla).expect("write tla");
    std::fs::write(&cfg_path, cfg).expect("write cfg");
    let res = check(&spec, &cfg_path, opts, limits);
    let _ = std::fs::remove_dir_all(&dir);
    res
}

#[test]
fn mc_inner_serial_matches_tlc_counts_and_verdict() {
    let base = repo().join("corpus/examples/specifications/SpecifyingSystems/AdvancedExamples");
    let r = check(
        &base.join("MCInnerSerial.tla"),
        &base.join("MCInnerSerial.cfg"),
        &Options {
            workers: 4,
            ..Options::default()
        },
        Limits::default(),
    )
    .expect("MCInnerSerial checks");
    assert_eq!(r.verdict, Verdict::Passed);
    // Confirmed against bundled tla2tools.jar:
    // 6181 states generated, 195 distinct states found, depth 5.
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (195, 6181, 5)
    );
}

#[test]
fn specification_extra_temporal_conjuncts_match_tlc() {
    let cases = [
        (
            "EventuallyInSpec",
            r#"---- MODULE EventuallyInSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x \/ x' = 1
Spec == Init /\ [][Next]_x /\ <>(x = 1)
Live == <>(x = 1)
====
"#,
            (2, 5, 2),
        ),
        (
            "LeadsToInSpec",
            r#"---- MODULE LeadsToInSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x \/ x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ ((x = 0) ~> (x = 1))
Live == <>(x = 1)
====
"#,
            (2, 5, 2),
        ),
        (
            "AlwaysEventuallyInSpec",
            r#"---- MODULE AlwaysEventuallyInSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x \/ x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ []<>(x = 1)
Live == <>(x = 1)
====
"#,
            (2, 5, 2),
        ),
        (
            "BoxLeadsToInSpec",
            r#"---- MODULE BoxLeadsToInSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x \/ x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ []((x = 0) => <>(x = 1))
Live == <>(x = 1)
====
"#,
            (3, 7, 3),
        ),
    ];
    for (name, tla, want) in cases {
        let r = check_temp(
            name,
            tla,
            "SPECIFICATION Spec\nPROPERTY Live\n",
            &Options::default(),
            Limits::default(),
        )
        .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            want,
            "{name}"
        );
    }

    // Bare `[]P` for a state predicate `P` in SPECIFICATION is rejected, matching TLC exit 255.
    let bad = check_temp(
        "AlwaysStateInSpec",
        r#"---- MODULE AlwaysStateInSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ [](x < 2)
Live == <>(x = 1)
====
"#,
        "SPECIFICATION Spec\nPROPERTY Live\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(bad, Err(Stop::Unsupported(_))), "{bad:?}");
}

#[test]
fn lazy_subset_and_funset_membership_and_filtered_iteration() {
    // 1. SpanTreeTest4Nodes uses `{E \in SUBSET (SUBSET Nodes) : \A e \in E : Cardinality(e) = 2}`
    let span = repo().join("corpus/examples/specifications/SpanningTree");
    let r = check(
        &span.join("SpanTreeTest.tla"),
        &span.join("SpanTreeTest4Nodes.cfg"),
        &Options::default(),
        Limits::default(),
    )
    .expect("SpanTreeTest4Nodes checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3984, 21784, 4)
    );

    // 2. SpanTreeTest5Nodes starts cleanly (all 1024 initial states generated without
    // materializing 2^32 subsets); full 410,112-state verification is tested in release.
    let r5 = check(
        &span.join("SpanTreeTest.tla"),
        &span.join("SpanTreeTest5Nodes.cfg"),
        &Options::default(),
        Limits {
            max_distinct: Some(2_000),
            ..Limits::default()
        },
    );
    assert!(
        matches!(r5, Err(Stop::Limit(ref m)) if m.contains("2000")),
        "SpanTreeTest5Nodes should enumerate initial states and hit state limit, not refuse: {r5:?}"
    );

    // 3. CarTalkPuzzle Model_1 and Model_2 match TLC exact verdicts & prints.
    let ct = repo().join("corpus/examples/specifications/CarTalkPuzzle/CarTalkPuzzle.toolbox");
    let m1 = check(
        &ct.join("Model_1/MC.tla"),
        &ct.join("Model_1/MC.cfg"),
        &Options::default(),
        Limits::default(),
    )
    .expect("Model_1 checks");
    assert_eq!(m1.verdict, Verdict::Passed);
    assert_eq!(
        m1.prints,
        vec![vec!["<<\"$!@$!@$!@$!@$!\", <<242, 121>>>>"]]
    );

    let m2 = check(
        &ct.join("Model_2/MC.tla"),
        &ct.join("Model_2/MC.cfg"),
        &Options::default(),
        Limits::default(),
    )
    .expect("Model_2 checks");
    assert_eq!(m2.verdict, Verdict::Passed);
    assert_eq!(
        (m2.stats.distinct, m2.stats.generated, m2.stats.depth),
        (0, 0, 0)
    );

    // 4. CarTalkPuzzle Model_3 streams lazily under deadline rather than refusing 25.9B FunSet.
    let m3 = check(
        &ct.join("Model_3/MC.tla"),
        &ct.join("Model_3/MC.cfg"),
        &Options::default(),
        Limits {
            max_elapsed: Some(Duration::from_millis(150)),
            ..Limits::default()
        },
    );
    assert!(
        matches!(m3, Err(Stop::Limit(_))),
        "CarTalkPuzzle Model_3 should stream lazily and stop at deadline rather than refuse: {m3:?}"
    );

    // 5. Membership in nested lazy SetPredValue over 25.9B FunSet (`[1..5 -> 1..121]`)
    // and 2^32 SUBSET succeeds instantaneously without materializing base sets.
    let r_mem = check_temp(
        "LazyMemHuge",
        r#"---- MODULE LazyMemHuge ----
EXTENDS Naturals, FiniteSets
VARIABLE x
BigFun == {f \in [1..5 -> 1..121] : f[1] + f[2] + f[3] + f[4] + f[5] = 121}
BigFun2 == {f \in BigFun : f[1] = 1 /\ f[5] = 81}
BigSub == {E \in SUBSET (SUBSET (1..5)) : \A e \in E : Cardinality(e) = 2}
Init == x = 0
Next == x' = IF <<1, 3, 9, 27, 81>> \in BigFun2
                /\ <<1, 3, 9, 27, 80>> \notin BigFun2
                /\ {{1, 2}, {3, 4}} \in BigSub
                /\ {{1, 2, 3}} \notin BigSub
             THEN 1 ELSE 2
Inv == x # 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("LazyMemHuge checks");
    assert_eq!(r_mem.verdict, Verdict::Passed);
    assert_eq!((r_mem.stats.distinct, r_mem.stats.generated), (2, 3));
}

#[test]
fn standard_and_community_native_overrides_match_tlc() {
    // 1. Bags!IsABag & BagsExt!FoldBag
    let r = check_temp(
        "BagsOverrides",
        r#"---- MODULE BagsOverrides ----
EXTENDS Integers, Sequences, Bags, BagsExt, TLC
VARIABLE x
ASSUME PrintT(<<"IsABag_empty", IsABag(<<>>)>>)
ASSUME PrintT(<<"IsABag_bag", IsABag((1 :> 2) @@ (2 :> 3))>>)
ASSUME PrintT(<<"IsABag_zero", IsABag(1 :> 0)>>)
ASSUME PrintT(<<"IsABag_neg", IsABag(1 :> -1)>>)
ASSUME PrintT(<<"IsABag_strval", IsABag(1 :> "a")>>)
ASSUME PrintT(<<"IsABag_int", IsABag(42)>>)
ASSUME PrintT(<<"IsABag_set", IsABag({1, 2})>>)
ASSUME PrintT(<<"IsABag_rec", IsABag([a |-> 1, b |-> 2])>>)
ASSUME PrintT(<<"IsABag_seq", IsABag(<<1, 2, 3>>)>>)
ASSUME PrintT(<<"FoldBag_sum", FoldBag(LAMBDA a, b : a + b, 0, (1 :> 2) @@ (2 :> 1) @@ (3 :> 3))>>)
ASSUME PrintT(<<"FoldBag_empty", FoldBag(LAMBDA a, b : a + b, 7, <<>>)>>)
ASSUME PrintT(<<"FoldBag_order", FoldBag(LAMBDA a, b : Append(a, b), <<>>, (1 :> 2) @@ (2 :> 1) @@ (3 :> 2))>>)
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("BagsOverrides checks");
    assert_eq!(r.verdict, Verdict::Passed);
    let prints: Vec<String> = r.prints.into_iter().map(|p| p.join("  ")).collect();
    assert_eq!(
        prints,
        vec![
            "<<\"IsABag_empty\", TRUE>>",
            "<<\"IsABag_bag\", TRUE>>",
            "<<\"IsABag_zero\", FALSE>>",
            "<<\"IsABag_neg\", FALSE>>",
            "<<\"IsABag_strval\", FALSE>>",
            "<<\"IsABag_int\", FALSE>>",
            "<<\"IsABag_set\", FALSE>>",
            "<<\"IsABag_rec\", TRUE>>",
            "<<\"IsABag_seq\", TRUE>>",
            "<<\"FoldBag_sum\", 13>>",
            "<<\"FoldBag_empty\", 7>>",
            "<<\"FoldBag_order\", <<1, 1, 2, 3, 3>>>>",
        ]
    );

    // 2. TLCExt!{TLCGetAndSet, AssertError, TLCDefer, TLCCache, TLCFP, PickSuccessor, Trace, CounterExample, ToTrace}
    let opts_fp0 = Options {
        fp: Some(0),
        seed: Some(1),
        workers: 4, // Trace must force 1-worker deterministic execution
        ..Options::default()
    };
    let r = check_temp(
        "TlcExtOverrides",
        r#"---- MODULE TlcExtOverrides ----
EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt
CONSTANT m1, m2
VARIABLE x

ASSUME PrintT(<<"AssertError_match", AssertError("The second argument of \\div is 0.", 1 \div 0)>>)
ASSUME PrintT(<<"AssertError_ok", AssertError("anything", 1 + 1)>>)
ASSUME PrintT(<<"AssertError_wrong", AssertError("wrong", 1 \div 0)>>)
ASSUME PrintT(<<"TLCGetAndSet_1", TLCGetAndSet(10, LAMBDA a, b : a + b, 5, 100)>>)
ASSUME PrintT(<<"TLCGetAndSet_2", TLCGetAndSet(10, LAMBDA a, b : a + b, 7, 100)>>)
ASSUME PrintT(<<"TLCGet_10", TLCGet(10)>>)
ASSUME PrintT(<<"TLCDefer", TLCDefer(TLCSet(99, 42)), TLCGetOrDefault(99, -1)>>)
ASSUME PrintT(<<"TLCCache", TLCCache(1 + 2, 0)>>)
ASSUME PrintT(<<"TLCFP", TLCFP(42), TLCFP("hello"), TLCFP(TRUE), TLCFP(m1), TLCFP(m2)>>)
ASSUME PrintT(<<"CE", CounterExample, ToTrace(CounterExample)>>)
ASSUME PrintT(<<"ToTrace_two", ToTrace([state |-> {<<1, [x |-> 0]>>, <<2, [x |-> 1]>>}, action |-> {}])>>)

Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ PrintT(<<"NextTrace", x, Trace>>) /\ PickSuccessor(TRUE)
Inv == PrintT(<<"InvTrace", x, Trace>>)
====
"#,
        "CONSTANT m1 = m1\nCONSTANT m2 = m2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &opts_fp0,
        Limits::default(),
    )
    .expect("TlcExtOverrides checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3, 3, 3)
    );
    let prints: Vec<String> = r.prints.into_iter().map(|p| p.join("  ")).collect();
    assert_eq!(
        prints,
        vec![
            "<<\"AssertError_match\", TRUE>>",
            "<<\"AssertError_ok\", FALSE>>",
            "<<\"AssertError_wrong\", FALSE>>",
            "<<\"TLCGetAndSet_1\", 100>>",
            "<<\"TLCGetAndSet_2\", 105>>",
            "<<\"TLCGet_10\", 112>>",
            "<<\"TLCDefer\", TRUE, -1>>",
            "<<\"TLCCache\", 3>>",
            "<<\"TLCFP\", 451678074, -1730004112, -767817129, -887695703, 935195129>>",
            "<<\"CE\", [state |-> {}, action |-> {}], <<>>>>",
            "<<\"ToTrace_two\", <<[x |-> 0], [x |-> 1]>>>>",
            "<<\"InvTrace\", 0, <<[x |-> 0]>>>>",
            "<<\"NextTrace\", 0, <<[x |-> 0]>>>>",
            "<<\"InvTrace\", 1, <<[x |-> 0], [x |-> 1]>>>>",
            "<<\"NextTrace\", 1, <<[x |-> 0], [x |-> 1]>>>>",
            "<<\"InvTrace\", 2, <<[x |-> 0], [x |-> 1], [x |-> 2]>>>>",
        ]
    );

    // 3. IOUtils!{IOSerialize, IODeserialize} (raw + gzip), GraphViz!DotDiGraph,
    // Randomization!{RandomSubset, RandomSetOfSubsets, TestRandomSetOfSubsets}, Statistics!ChiSquare
    let io_dir = std::env::temp_dir().join(format!(
        "warpspec_interp_io_overrides_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&io_dir);
    std::fs::create_dir_all(&io_dir).expect("io dir");
    let raw_file = io_dir.join("v.bin");
    let gz_file = io_dir.join("v.bin.gz");
    let tla = format!(
        r#"---- MODULE CommOverrides ----
EXTENDS Integers, Sequences, FiniteSets, IOUtils, GraphViz, Statistics, Randomization, TLC
VARIABLE x

ASSUME IOSerialize([a |-> 42, b |-> {{"x", "y"}}, c |-> <<TRUE, FALSE>>], "{}", FALSE)
ASSUME PrintT(<<"Raw", IODeserialize("{}", FALSE)>>)
ASSUME IOSerialize(<<1, "hi", {{TRUE, FALSE}}>>, "{}", TRUE)
ASSUME PrintT(<<"Gz", IODeserialize("{}", TRUE)>>)
ASSUME PrintT(<<"Dot", DotDiGraph([node |-> {{1, 2}}, edge |-> {{<<1, 2>>}}], LAMBDA n : [label |-> ToString(n)], LAMBDA e : [label |-> "go"])>>)
ASSUME PrintT(<<"ChiSq_eq", ChiSquare(<<10, 10, 10>>, <<10, 10, 10>>, "0.05")>>)
ASSUME PrintT(<<"ChiSq_diff", ChiSquare(<<100, 100, 100>>, <<10, 100, 190>>, "0.05")>>)
ASSUME PrintT(<<"RandSub", Cardinality(RandomSubset(2, {{1, 2, 3, 4}}))>>)
ASSUME PrintT(<<"RandSetSub", RandomSetOfSubsets(3, 2, {{1, 2, 3}}) \subseteq SUBSET {{1, 2, 3}}>>)
ASSUME PrintT(<<"TestRandLen", Len(TestRandomSetOfSubsets(3, 2, {{1, 2, 3}}))>>)

Init == x = 0
Next == x' = x
====
"#,
        raw_file.display(),
        raw_file.display(),
        gz_file.display(),
        gz_file.display(),
    );
    let opts_io = Options {
        fp: Some(0),
        seed: Some(42),
        effects: warpspec_interp::EffectPolicy::Perform,
        ..Options::default()
    };
    let r = check_temp(
        "CommOverrides",
        &tla,
        "INIT Init\nNEXT Next\n",
        &opts_io,
        Limits::default(),
    )
    .expect("CommOverrides checks");
    let _ = std::fs::remove_dir_all(&io_dir);
    assert_eq!(r.verdict, Verdict::Passed);
    assert!(r.changed_world);
    let prints: Vec<String> = r.prints.into_iter().map(|p| p.join("  ")).collect();
    assert_eq!(
        prints,
        vec![
            "<<\"Raw\", [a |-> 42, b |-> {\"x\", \"y\"}, c |-> <<TRUE, FALSE>>]>>",
            "<<\"Gz\", <<1, \"hi\", {FALSE, TRUE}>>>>",
            "<<\"Dot\", \"digraph MyGraph {-686636423115914061[label=[label |-> \\\"1\\\"]];-7115858903467826205[label=[label |-> \\\"2\\\"]];-686636423115914061->-7115858903467826205[label=[label |-> \\\"go\\\"]];}\">>",
            "<<\"ChiSq_eq\", TRUE>>",
            "<<\"ChiSq_diff\", FALSE>>",
            "<<\"RandSub\", 2>>",
            "<<\"RandSetSub\", TRUE>>",
            "<<\"TestRandLen\", 5>>",
        ]
    );
}

#[test]
fn parallel_bfs_matches_single_worker_deterministically() {
    let assert_same = |label: &str, r1: &warpspec_interp::Report, r4: &warpspec_interp::Report| {
        assert_eq!(r1.verdict, r4.verdict, "{label}: verdict");
        assert_eq!(r1.stats.distinct, r4.stats.distinct, "{label}: distinct");
        assert_eq!(r1.stats.generated, r4.stats.generated, "{label}: generated");
        assert_eq!(r1.stats.depth, r4.stats.depth, "{label}: depth");
        assert_eq!(r1.stats.queue, r4.stats.queue, "{label}: queue");
        assert_eq!(
            r1.stats.widest_level, r4.stats.widest_level,
            "{label}: widest_level"
        );
        assert_eq!(r1.stats.init, r4.stats.init, "{label}: init");
        assert_eq!(r1.trace, r4.trace, "{label}: trace");
        assert_eq!(r1.prints, r4.prints, "{label}: prints");
    };

    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    // 1. SpanTreeTest4Nodes (safety + liveness, 3984 distinct states)
    let span = repo().join("corpus/examples/specifications/SpanningTree");
    let r1 = check(
        &span.join("SpanTreeTest.tla"),
        &span.join("SpanTreeTest4Nodes.cfg"),
        &o1,
        Limits::default(),
    )
    .expect("SpanTreeTest4Nodes w1");
    let r4 = check(
        &span.join("SpanTreeTest.tla"),
        &span.join("SpanTreeTest4Nodes.cfg"),
        &o4,
        Limits::default(),
    )
    .expect("SpanTreeTest4Nodes w4");
    assert_same("SpanTreeTest4Nodes", &r1, &r4);

    // 2. Multiple violations on the same wide BFS level: 4 workers must pick the exact same
    // earliest counterexample trace, distinct, generated, and queue counts as 1 worker.
    let multi_viol_tla = r#"---- MODULE MultiViol ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..39 /\ y = 0
Next == /\ x' = x
        /\ y' \in {y + 1, y + 2}
Inv == ~(y = 3 /\ x >= 15)
====
"#;
    let r1 = check_temp(
        "MultiViol",
        multi_viol_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &o1,
        Limits::default(),
    )
    .expect("MultiViol w1");
    let r4 = check_temp(
        "MultiViol",
        multi_viol_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &o4,
        Limits::default(),
    )
    .expect("MultiViol w4");
    assert_eq!(
        r1.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_same("MultiViol", &r1, &r4);

    // 3. Wide VIEW spec with colliding views and violation
    let view_tla = r#"---- MODULE ParView ----
EXTENDS Naturals
VARIABLES x, y, step
Init == x \in 0..39 /\ y = 0 /\ step = 0
Next == step < 3 /\ x' = (x + 1) % 40 /\ y' = (y + x) % 10 /\ step' = step + 1
V == <<x % 15, step>>
Inv == ~(step = 3 /\ y = 7)
====
"#;
    let r1 = check_temp(
        "ParView",
        view_tla,
        "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &o1,
        Limits::default(),
    )
    .expect("ParView w1");
    let r4 = check_temp(
        "ParView",
        view_tla,
        "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &o4,
        Limits::default(),
    )
    .expect("ParView w4");
    assert_same("ParView", &r1, &r4);

    // 4. Wide SYMMETRY spec with an asymmetric invariant
    let sym_tla = r#"---- MODULE ParSymAsym ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES cur, cnt
Sym == Permutations(Nodes)
Init == cur \in Nodes /\ cnt \in 0..39
Next == cnt < 45 /\ cur' \in Nodes /\ cnt' = cnt + 1
Inv == ~(cnt = 42 /\ cur = CHOOSE n \in Nodes : TRUE)
====
"#;
    let sym_cfg = "CONSTANT Nodes = {n1, n2, n3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let r1 = check_temp("ParSymAsym", sym_tla, sym_cfg, &o1, Limits::default()).expect("ParSym w1");
    let r4 = check_temp("ParSymAsym", sym_tla, sym_cfg, &o4, Limits::default()).expect("ParSym w4");
    assert_same("ParSymAsym", &r1, &r4);

    // 5. Impure spec with PrintT / TLCSet must fall back to 1 worker and preserve exact print order
    let impure_tla = r#"---- MODULE ParImpure ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..39
Next == x < 42 /\ x' = x + 1 /\ PrintT(x) /\ TLCSet(1, x)
====
"#;
    let r1 = check_temp(
        "ParImpure",
        impure_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &o1,
        Limits::default(),
    )
    .expect("ParImpure w1");
    let r4 = check_temp(
        "ParImpure",
        impure_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &o4,
        Limits::default(),
    )
    .expect("ParImpure w4");
    assert_same("ParImpure", &r1, &r4);

    // 6. Deadlock on wide level
    let dead_tla = r#"---- MODULE ParDead ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..39 /\ y = 0
Next == (x # 27 \/ y < 2) /\ y < 5 /\ x' = x /\ y' = y + 1
====
"#;
    let r1 = check_temp(
        "ParDead",
        dead_tla,
        "INIT Init\nNEXT Next\n",
        &o1,
        Limits::default(),
    )
    .expect("ParDead w1");
    let r4 = check_temp(
        "ParDead",
        dead_tla,
        "INIT Init\nNEXT Next\n",
        &o4,
        Limits::default(),
    )
    .expect("ParDead w4");
    assert_eq!(r1.verdict, Verdict::Deadlock);
    assert_same("ParDead", &r1, &r4);
}
