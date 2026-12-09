//! Parity tests for lazy set membership/iteration, extra temporal conjuncts in
//! SPECIFICATION, tier-0 standard/community native overrides, and multi-threaded
//! parallel BFS determinism.

use std::path::{Path, PathBuf};
use std::time::Duration;

use warpspec_interp::{Limits, Options, Stop, Verdict, check};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/interp/ sits under the repository root")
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
ASSUME PrintT(<<"FoldBag_seq", FoldBag(LAMBDA a, b : Append(a, b), <<>>, <<2, 1, 2>>)>>)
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
            "<<\"FoldBag_seq\", <<1, 1, 2, 3, 3>>>>",
        ]
    );

    // 2. TLCExt!{TLCGetAndSet, AssertError, TLCDefer, TLCCache, TLCFP, PickSuccessor, Trace, CounterExample, ToTrace}
    let opts_fp0 = Options {
        fp: Some(0),
        workers: 4, // Trace must force 1-worker deterministic execution
        ..Options::default()
    };
    let r = check_temp(
        "TlcExtOverrides",
        r#"---- MODULE TlcExtOverrides ----
EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt
VARIABLE x

ASSUME PrintT(<<"AssertError_match", AssertError("The second argument of \\div is 0.", 1 \div 0)>>)
ASSUME PrintT(<<"AssertError_ok", AssertError("anything", 1 + 1)>>)
ASSUME PrintT(<<"AssertError_wrong", AssertError("wrong", 1 \div 0)>>)
ASSUME PrintT(<<"TLCGetAndSet_1", TLCGetAndSet(10, LAMBDA a, b : a + b, 5, 100)>>)
ASSUME PrintT(<<"TLCGetAndSet_2", TLCGetAndSet(10, LAMBDA a, b : a + b, 7, 100)>>)
ASSUME PrintT(<<"TLCGet_10", TLCGet(10)>>)
ASSUME PrintT(<<"TLCDefer", TLCDefer(TLCSet(99, 42)), TLCGetOrDefault(99, -1)>>)
ASSUME PrintT(<<"TLCCache", TLCCache(1 + 2, 0)>>)
ASSUME PrintT(<<"TLCFP", TLCFP(42), TLCFP("hello"), TLCFP(TRUE), TLCFP({1, 2}), TLCFP(<<1, 2>>)>>)
ASSUME PrintT(<<"CE", CounterExample, ToTrace(CounterExample)>>)

Init == x = 0 /\ Len(Trace) = 1
Next == x < 2 /\ x' = x + 1 /\ PrintT(<<"NextTrace", x, Trace>>) /\ PickSuccessor(TRUE)
Inv == PrintT(<<"InvTrace", x, Trace>>)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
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
            "<<\"TLCFP\", 451678074, -1730004112, -767817129, 2120042859, 690999242>>",
            "<<\"CE\", [state |-> {}, action |-> {}], <<>>>>",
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

    // 3. Wide VIEW spec with colliding views and violation (50 distinct keys/level >= 32
    // so parallel VIEW dedup and Phase A2 deferred invariants actually execute).
    let view_tla = r#"---- MODULE ParView ----
EXTENDS Naturals
VARIABLES x, y, step
Init == x \in 0..99 /\ y = 0 /\ step = 0
Next == step < 3 /\ x' = (x + 1) % 100 /\ y' = (y + x) % 10 /\ step' = step + 1
V == <<x % 50, step>>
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

    // 7. Parallel worker must never abandon a parent on an invariant failure of an already-seen
    // equal duplicate with a different domain form (`[i \in 2..2 |-> 0]` vs `(2 :> 0)`).
    let dom_dup_tla = r#"---- MODULE ParDomDup ----
EXTENDS Naturals, TLC
VARIABLES id, f, bad
PreIntern == <<"2..2", "{2}">>
Init == id \in 0..39 /\ f = [i \in 2..2 |-> 0] /\ bad = FALSE
Next ==
    \/ /\ id' = id /\ f' = (2 :> 0) /\ bad' = FALSE
    \/ /\ id = 5 /\ id' = id /\ f' = f /\ bad' = TRUE
Inv == (~bad) /\ ToString(DOMAIN f) = "2..2"
====
"#;
    let r1 = check_temp(
        "ParDomDup",
        dom_dup_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &o1,
        Limits::default(),
    )
    .expect("ParDomDup w1");
    let r4 = check_temp(
        "ParDomDup",
        dom_dup_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &o4,
        Limits::default(),
    )
    .expect("ParDomDup w4");
    assert_eq!(
        r1.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_same("ParDomDup", &r1, &r4);

    // 8. Empty intervals (`2..1` vs `3..1`) compare equal in parallel wire deduplication.
    let empty_intv_tla = r#"---- MODULE ParEmptyIntv ----
EXTENDS Naturals
VARIABLES id, iv
Init == id \in 0..39 /\ iv = 2..1
Next == id' = id /\ iv' = 3..1
====
"#;
    let r1 = check_temp(
        "ParEmptyIntv",
        empty_intv_tla,
        "INIT Init\nNEXT Next\n",
        &o1,
        Limits::default(),
    )
    .expect("ParEmptyIntv w1");
    let r4 = check_temp(
        "ParEmptyIntv",
        empty_intv_tla,
        "INIT Init\nNEXT Next\n",
        &o4,
        Limits::default(),
    )
    .expect("ParEmptyIntv w4");
    assert_eq!((r1.stats.distinct, r1.stats.depth), (40, 1));
    assert_same("ParEmptyIntv", &r1, &r4);
}

#[test]
fn parallel_interval_equals_kept_set_matches_counts_and_depth() {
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

    // 1. Non-empty interval successor `1..3` matches kept listed set `{1, 2, 3}` (40 init states
    //    > PAR_THRESHOLD so parallel workers expand level 0).
    let intv_set_tla = r#"---- MODULE ParIntvVsSet ----
EXTENDS Naturals
VARIABLES id, s
Init == id \in 0..39 /\ s = {1, 2, 3}
Next == id' = id /\ s' = 1..3
====
"#;
    let r1 = check_temp(
        "ParIntvVsSet",
        intv_set_tla,
        "INIT Init\nNEXT Next\n",
        &o1,
        Limits::default(),
    )
    .expect("ParIntvVsSet w1");
    let r4 = check_temp(
        "ParIntvVsSet",
        intv_set_tla,
        "INIT Init\nNEXT Next\n",
        &o4,
        Limits::default(),
    )
    .expect("ParIntvVsSet w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (40, 80, 1)
    );
    assert_same("ParIntvVsSet", &r1, &r4);

    // 2. Empty interval (`1..0` / `2..1`) and nested intervals in Rec/Seq/Set match kept sets.
    let empty_nested_tla = r#"---- MODULE ParEmptyIntvVsSet ----
EXTENDS Naturals
VARIABLES id, e, r
Init ==
    /\ id \in 0..39
    /\ e = {}
    /\ r = [a |-> {}, b |-> <<{1, 2, 3}>>, c |-> {{}, {1, 2, 3}}]
Next ==
    /\ id' = id
    /\ e' = 1..0
    /\ r' = [a |-> 2..1, b |-> <<1..3>>, c |-> {1..0, 1..3}]
====
"#;
    let r1 = check_temp(
        "ParEmptyIntvVsSet",
        empty_nested_tla,
        "INIT Init\nNEXT Next\n",
        &o1,
        Limits::default(),
    )
    .expect("ParEmptyIntvVsSet w1");
    let r4 = check_temp(
        "ParEmptyIntvVsSet",
        empty_nested_tla,
        "INIT Init\nNEXT Next\n",
        &o4,
        Limits::default(),
    )
    .expect("ParEmptyIntvVsSet w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (40, 80, 1)
    );
    assert_same("ParEmptyIntvVsSet", &r1, &r4);

    // 3. SYMMETRY canonicalization key comparing `1..3` against kept `{1, 2, 3}`.
    let sym_tla = r#"---- MODULE ParIntvSym ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES id, n, s
Sym == Permutations(Nodes)
Init == id \in 0..39 /\ n \in Nodes /\ s = {1, 2, 3}
Next == id' = id /\ n' = n /\ s' = 1..3
====
"#;
    let sym_cfg = "CONSTANT Nodes = {n1, n2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\n";
    let r1 =
        check_temp("ParIntvSym", sym_tla, sym_cfg, &o1, Limits::default()).expect("ParIntvSym w1");
    let r4 =
        check_temp("ParIntvSym", sym_tla, sym_cfg, &o4, Limits::default()).expect("ParIntvSym w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (40, 120, 1)
    );
    assert_same("ParIntvSym", &r1, &r4);
}

#[test]
fn parallel_interval_view_does_not_raise_spurious_invariant_violation() {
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
    let view_cfg = "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n";

    // 1. VIEW `<<id, s>>` with INVARIANT `~bad`: successor `s' = 1..3, bad' = TRUE` has the same
    //    view as kept `s = {1, 2, 3}, bad = FALSE` and must be deduplicated instead of raising a
    //    spurious invariant violation.
    let view_tla = r#"---- MODULE ParIntvViewNoFalseViol ----
EXTENDS Naturals
VARIABLES id, s, bad
Init == id \in 0..39 /\ s = {1, 2, 3} /\ bad = FALSE
Next ==
    \/ (bad = FALSE /\ id' = id /\ s' = 1..3 /\ bad' = TRUE)
    \/ (bad = TRUE /\ UNCHANGED <<id, s, bad>>)
V == <<id, s>>
Inv == ~bad
====
"#;
    let r1 = check_temp(
        "ParIntvViewNoFalseViol",
        view_tla,
        view_cfg,
        &o1,
        Limits::default(),
    )
    .expect("ParIntvViewNoFalseViol w1");
    let r4 = check_temp(
        "ParIntvViewNoFalseViol",
        view_tla,
        view_cfg,
        &o4,
        Limits::default(),
    )
    .expect("ParIntvViewNoFalseViol w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (40, 80, 1)
    );
    assert_same("ParIntvViewNoFalseViol", &r1, &r4);

    // 2. Empty interval under VIEW `<<id, s>>` with INVARIANT `~bad`.
    let view_empty_tla = r#"---- MODULE ParEmptyIntvViewNoFalseViol ----
EXTENDS Naturals
VARIABLES id, s, bad
Init == id \in 0..39 /\ s = {} /\ bad = FALSE
Next ==
    \/ (bad = FALSE /\ id' = id /\ s' = 1..0 /\ bad' = TRUE)
    \/ (bad = TRUE /\ UNCHANGED <<id, s, bad>>)
V == <<id, s>>
Inv == ~bad
====
"#;
    let r1 = check_temp(
        "ParEmptyIntvViewNoFalseViol",
        view_empty_tla,
        view_cfg,
        &o1,
        Limits::default(),
    )
    .expect("ParEmptyIntvViewNoFalseViol w1");
    let r4 = check_temp(
        "ParEmptyIntvViewNoFalseViol",
        view_empty_tla,
        view_cfg,
        &o4,
        Limits::default(),
    )
    .expect("ParEmptyIntvViewNoFalseViol w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (40, 80, 1)
    );
    assert_same("ParEmptyIntvViewNoFalseViol", &r1, &r4);
}

#[test]
fn soundness_regressions_for_cache_lazy_sets_and_overrides() {
    // TLCCache must not bleed cached values across states
    let r = check_temp(
        "CacheState",
        r#"---- MODULE CacheState ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == TLCCache(x, 0) = 0
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheState checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );

    // Normalized Product enumeration orders `<<{1}, 0>>` before `<<{2}, 0>>` (TLC normalized order)
    let r = check_temp(
        "NormProdOrder",
        r#"---- MODULE NormProdOrder ----
EXTENDS Naturals
VARIABLE x
Init == x = CHOOSE p \in ((SUBSET {2}) \cup (SUBSET {1})) \X {0} : p[1] # {}
Next == x' = x
Inv == x = <<{1}, 0>>
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("NormProdOrder checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // Raw FunSet `elements()` preserves repeats in unreduced union range (4 functions in TLC)
    let r = check_temp(
        "RawFunSetRepeats",
        r#"---- MODULE RawFunSetRepeats ----
EXTENDS Naturals
VARIABLES done, x
Init == done = FALSE /\ x = <<>>
Next == ~done /\ done' = TRUE /\ x' \in [1..1 -> (SUBSET {2}) \cup (SUBSET {1})]
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("RawFunSetRepeats checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (4, 5));

    // `[Nat -> {}]` is empty without listing `Nat`, and `[{} -> Nat]` has 1 element
    let r = check_temp(
        "EmptyRngFunSet",
        r#"---- MODULE EmptyRngFunSet ----
EXTENDS Naturals
VARIABLE x
ASSUME \A f \in [Nat -> {}] : FALSE
ASSUME \E f \in [{} -> Nat] : TRUE
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("EmptyRngFunSet checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // TLCGetAndSet reads oldVal before evaluating `val`
    let r = check_temp(
        "GetAndSetOrder",
        r#"---- MODULE GetAndSetOrder ----
EXTENDS Integers, TLC, TLCExt
VARIABLE x
ASSUME TLCSet(5, 10)
ASSUME PrintT(TLCGetAndSet(5, LAMBDA a, b : a + b, IF TLCSet(5, 999) THEN 1 ELSE 0, -1))
ASSUME PrintT(TLCGet(5))
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("GetAndSetOrder checks");
    assert_eq!(r.verdict, Verdict::Passed);
    let prints: Vec<String> = r.prints.into_iter().map(|p| p.join("  ")).collect();
    assert_eq!(prints, vec!["10", "11"]);

    // AssertError rejects computed (non-literal) error string before evaluating exp
    let r = check_temp(
        "AssertNonLit",
        r#"---- MODULE AssertNonLit ----
EXTENDS Naturals, TLCExt
VARIABLE x
S == "The second argument of \\div is 0."
ASSUME AssertError(S, 1 \div 0)
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("AssertNonLit checks");
    assert!(
        matches!(r.verdict, Verdict::Assumption { .. }),
        "{:?}",
        r.verdict
    );

    // PickSuccessor(FALSE) is refused rather than silently returning TRUE
    let r = check_temp(
        "PickSuccFalse",
        r#"---- MODULE PickSuccFalse ----
EXTENDS TLCExt
VARIABLE x
Init == x = 0
Next == x' = 1 /\ PickSuccessor(FALSE)
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");

    // ToTrace rejects ordinary user-constructed records
    let r = check_temp(
        "ToTracePlainRec",
        r#"---- MODULE ToTracePlainRec ----
EXTENDS TLCExt
VARIABLE x
ASSUME ToTrace([state |-> {<<1, [x |-> 0]>>}, action |-> {}]) = <<[x |-> 0]>>
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("ToTracePlainRec checks");
    assert!(
        matches!(r.verdict, Verdict::Assumption { .. }),
        "{:?}",
        r.verdict
    );

    // Seeded RandomSubset is refused rather than diverging from TLC's Java RandomGenerator
    let r = check_temp(
        "SeededRand",
        r#"---- MODULE SeededRand ----
EXTENDS Naturals, Randomization
VARIABLE x
ASSUME RandomSubset(2, 1..4) \subseteq 1..4
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options {
            seed: Some(42),
            ..Options::default()
        },
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");

    // Zero-arg constant definitions using Randomization are evaluated once at startup and kept
    // (matching TLC's SpecProcessor.processConstantDefns), so Pick = Pick holds and definitions
    // referenced only in Init still succeed without re-drawing during BFS.
    let r = check_temp(
        "KeptRandDef",
        r#"---- MODULE KeptRandDef ----
EXTENDS Naturals, FiniteSets, Randomization
VARIABLE x
Pick == RandomSubset(2, 1..5)
InitOnly == RandomSubset(2, 1..5)
ASSUME Cardinality(Pick) = 2 /\ Pick \subseteq 1..5 /\ Pick = Pick
Init == x \in InitOnly /\ Cardinality(Pick) = 2
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("KeptRandDef must succeed");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(r.stats.distinct, 2);

    // Non-commutative FoldBag on a multi-key function bag is refused rather than guessing order
    let r = check_temp(
        "FoldBagOrder",
        r#"---- MODULE FoldBagOrder ----
EXTENDS Naturals, Sequences, BagsExt, TLC
VARIABLE x
ASSUME FoldBag(LAMBDA a, b : Append(a, b), <<>>, (2 :> 1) @@ (1 :> 1)) = <<2, 1>>
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");

    // FoldBag with `+` that could overflow depending on key order is refused
    let r = check_temp(
        "FoldBagOverflow",
        r#"---- MODULE FoldBagOverflow ----
EXTENDS Integers, BagsExt, TLC
VARIABLE x
ASSUME FoldBag(LAMBDA a, b : a + b, 2147483647, (1 :> 1) @@ ((-1) :> 1)) = 2147483647
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");

    // TLCGetAndSet evaluates defaultVal eagerly (matching TLCGetOrDefault) even when set
    let r = check_temp(
        "GetAndSetDefaultEager",
        r#"---- MODULE GetAndSetDefaultEager ----
EXTENDS Integers, TLC, TLCExt
VARIABLE x
ASSUME TLCSet(5, 10)
ASSUME TLCGetAndSet(5, LAMBDA a, b : a + b, 1, 1 \div 0) = 10
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("GetAndSetDefaultEager checks");
    assert!(
        matches!(r.verdict, Verdict::Assumption { .. }),
        "{:?}",
        r.verdict
    );

    // TLCCache on action-level guard skips evaluating closure argument (`1 \div 0`)
    let r = check_temp(
        "CacheActionSkipDelay",
        r#"---- MODULE CacheActionSkipDelay ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1 /\ TLCCache(x' > x, 1 \div 0)
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheActionSkipDelay checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (2, 2));

    // TLCCache through a LET-bound state read caches per state (not constant)
    let r = check_temp(
        "CacheLetState",
        r#"---- MODULE CacheLetState ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == LET Read == x IN TLCCache(Read, 0) = x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheLetState checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // PickSuccessor evaluates and type-checks its guard even in state-level invariants
    let r = check_temp(
        "PickSuccGuardErr",
        r#"---- MODULE PickSuccGuardErr ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = x
Inv == PickSuccessor(1 \div 0 = 0)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("PickSuccGuardErr checks");
    assert!(
        matches!(r.verdict, Verdict::InvariantError { .. }),
        "{:?}",
        r.verdict
    );

    // Normalized nested Product over FunSet enforces -maxSetSize against raw element count (16 > 15)
    let r = check_temp(
        "NormFunSetRawCap",
        r#"---- MODULE NormFunSetRawCap ----
EXTENDS Naturals
VARIABLE x
ASSUME \E p \in ([1..1 -> ((SUBSET {1, 2, 3}) \cup (SUBSET {1, 2, 4}))] \X {0}) : p[1][1] = {}
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options {
            max_set_size: 15,
            ..Options::default()
        },
        Limits::default(),
    )
    .expect("NormFunSetRawCap checks");
    assert!(
        matches!(&r.verdict, Verdict::Assumption { message } if message.contains("too many elements (>15)")),
        "{:?}",
        r.verdict
    );

    // FoldBag validates interval-bag multiplicities lazily per key as TLC visits them
    let r = check_temp(
        "FoldBagLazyCount",
        r#"---- MODULE FoldBagLazyCount ----
EXTENDS Naturals, BagsExt, TLC
VARIABLE x
ASSUME FoldBag(LAMBDA a, b : Assert(FALSE, "hit first"), 0, <<1, 0>>) = 0
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("FoldBagLazyCount checks");
    assert!(
        matches!(&r.verdict, Verdict::Assumption { message } if message.contains("hit first")),
        "{:?}",
        r.verdict
    );

    // In BFS mode (`mainChecker != null`), TLC's PickSuccessor calls `s1.fingerPrint()` before
    // checking its guard, so calling PickSuccessor in an invariant (where `s1` is TLCState.Empty)
    // raises an InvariantError just as TLC does
    let r = check_temp(
        "PickSuccInInvariant",
        r#"---- MODULE PickSuccInInvariant ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == PickSuccessor(FALSE)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("PickSuccInInvariant checks");
    assert!(
        matches!(&r.verdict, Verdict::InvariantError { invariant, .. } if invariant == "Inv"),
        "{:?}",
        r.verdict
    );

    // Parallel liveness evaluates step atoms on the retained target state (not generated duplicate's Dom)
    let live_dom_tla = r#"---- MODULE ParLiveDom ----
EXTENDS Naturals, TLC
VARIABLES id, b, f
PreIntern == <<"2..2", "{2}">>
Init == id \in 0..39 /\ b \in BOOLEAN /\ f = [i \in 2..2 |-> 0]
Next == id' = id /\ b' = ~b /\ f' = (2 :> 0)
Spec == Init /\ [][Next]_<<id, b, f>>
Prop == <>[][ToString(DOMAIN f') = "2..2"]_b
====
"#;
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };
    let r1 = check_temp(
        "ParLiveDom",
        live_dom_tla,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
        &o1,
        Limits::default(),
    )
    .expect("ParLiveDom w1");
    let r4 = check_temp(
        "ParLiveDom",
        live_dom_tla,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
        &o4,
        Limits::default(),
    )
    .expect("ParLiveDom w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated),
        (r4.stats.distinct, r4.stats.generated)
    );

    // Empty product `{} \X Nat` enumerates 0 successors without listing `Nat`
    let r = check_temp(
        "EmptyProductInf",
        r#"---- MODULE EmptyProductInf ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in ({} \X Nat)
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("EmptyProductInf checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 1));

    // PickSuccessor skips guard on already-seen successor in ACTION_CONSTRAINT (matching TLC)
    let r = check_temp(
        "PickSuccSeenSkip",
        r#"---- MODULE PickSuccSeenSkip ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = x
AC == PickSuccessor(1 \div 0 = 0)
====
"#,
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("PickSuccSeenSkip checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // State-level TLCCache evaluates closure against current state only (rejecting `x'`)
    let r = check_temp(
        "CacheClosureNoPrime",
        r#"---- MODULE CacheClosureNoPrime ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1 /\ TLCCache(x, x') = x
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheClosureNoPrime checks");
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.verdict
    );

    // TLCCache on a formal parameter uses SANY lexical level 0 (constant), matching TLC
    let r = check_temp(
        "CacheParamLexical",
        r#"---- MODULE CacheParamLexical ----
EXTENDS Naturals, TLCExt
VARIABLE x
Cached(p) == TLCCache(p, 0)
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == Cached(x) = x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheParamLexical checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );

    // TLCFP caches filter enumeration (marking filter listed) so subsequent membership succeeds
    let fp_opts = Options {
        fp: Some(0),
        ..Default::default()
    };
    let r = check_temp(
        "TlcFpMarksFilter",
        r#"---- MODULE TlcFpMarksFilter ----
EXTENDS Naturals, TLCExt
VARIABLE x
F == {s \in SUBSET {1} : FALSE}
Init == x = F
Next == UNCHANGED x
Inv == TLCFP(x) = TLCFP({}) /\ 0 \notin x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &fp_opts,
        Limits::default(),
    )
    .expect("TlcFpMarksFilter checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // FoldBag on interval-backed Value::Fun (2..3) folds key 2 before rejecting count 0 at key 3,
    // and emits TLC's exact EC.TLC_MODULE_APPLYING_TO_WRONG_VALUE diagnostic
    let r = check_temp(
        "FoldBagIntervalDiag",
        r#"---- MODULE FoldBagIntervalDiag ----
EXTENDS Integers, TLC, BagsExt, TLCExt
ASSUME AssertError(
    "Applying FoldBag to the following value,\nwhich is not an element of Nat:\n-1 (in: \"b\":>-1)",
    ProductBag(("b" :> -1)) = 42
)
ASSUME AssertError(
    "Applying FoldBag to the following value,\nwhich is not an element of Nat:\n0 (in: 3:>0)",
    FoldBag(LAMBDA a, b: a + b, 0, [i \in 2..3 |-> IF i = 2 THEN 1 ELSE 0]) = 1
)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("FoldBagIntervalDiag checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // Nested primed TLCCache does not corrupt enclosing state's cache
    let r = check_temp(
        "NestedPrimeTlcCache",
        r#"---- MODULE NestedPrimeTlcCache ----
EXTENDS Naturals, TLCExt
VARIABLE x
Cached(p) == TLCCache(x + p, 0)
B == TLCCache(10 * x, 0)
Init == x = 0
Next == x = 0 /\ x' = 1 /\ Cached(B') = 10 /\ Cached(0)' = 1
Inv == x = 0
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("NestedPrimeTlcCache checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(r.stats.distinct, 2);

    // Higher-order formal operator param has SANY lexical level 0, while referenced LET def keeps its body's level
    let r = check_temp(
        "CacheHoParamLexical",
        r#"---- MODULE CacheHoParamLexical ----
EXTENDS Naturals, TLCExt
VARIABLE x
Cached(Op(_)) == TLCCache(Op(0), 0)
Read(p) == x + p
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == Cached(Read) = x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheHoParamLexical checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );

    let r = check_temp(
        "CacheLetRefLevel",
        r#"---- MODULE CacheLetRefLevel ----
EXTENDS Naturals, TLCExt
VARIABLE x
Read == TLCCache(LET R == x IN R, 0)
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == Read = x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheLetRefLevel checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // Constant-level TLCCache closure sees caller's full state/next context
    let r = check_temp(
        "CacheConstCallerState",
        r#"---- MODULE CacheConstCallerState ----
EXTENDS Naturals, TLCExt
VARIABLE x
Cached(p) == TLCCache(p, x)
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == Cached(x) = x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheConstCallerState checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // PickSuccessor in Next skips guard on seen self-loop, and ACTION_CONSTRAINT does not eagerly fingerprint x'
    let r = check_temp(
        "PickSuccInNext",
        r#"---- MODULE PickSuccInNext ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = x /\ PickSuccessor(1 \div 0 = 0)
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("PickSuccInNext checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // Without eager fingerprinting in ACTION_CONSTRAINT, `x'` remains an unlisted filter when
    // `0 \notin x'` is evaluated (matching TLC instead of passing as if already fingerprinted)
    let r = check_temp(
        "PickSuccNoEagerFp",
        r#"---- MODULE PickSuccNoEagerFp ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = {s \in SUBSET {1} : FALSE}
AC == 0 \notin x' \/ PickSuccessor(TRUE)
====
"#,
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(
            r,
            Err(warpspec_interp::Stop::Unsupported(_))
                | Ok(warpspec_interp::Report {
                    verdict: Verdict::NextError { .. },
                    ..
                })
        ),
        "{r:?}"
    );

    // Cartesian product validates left-to-right (`1 \X {}` errors) and skips infinite left factor when right is `[f : {}]`
    let r = check_temp(
        "ProductBadLeftFactor",
        r#"---- MODULE ProductBadLeftFactor ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in (1 \X {})
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("ProductBadLeftFactor checks");
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.verdict
    );

    let r = check_temp(
        "ProductEmptyRecSetRight",
        r#"---- MODULE ProductEmptyRecSetRight ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in (Nat \X [f : {}])
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("ProductEmptyRecSetRight checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 1));

    // Seeded TLCFP falls back to serial so shared constant filter caching agrees between 1T and 4T
    let seeded_1 = Options {
        fp: Some(0),
        workers: 1,
        ..Default::default()
    };
    let seeded_4 = Options {
        fp: Some(0),
        workers: 4,
        ..Default::default()
    };
    let seeded_spec = r#"---- MODULE SeededTlcFpSharedFilter ----
EXTENDS Naturals, TLCExt
VARIABLE x
F == {s \in SUBSET {1} : FALSE}
Init == x \in 0..31
Next == IF x = 0 THEN x' = (IF TLCFP(F) = TLCFP({}) THEN 100 ELSE 101)
        ELSE IF x \in 1..31 THEN x' = (IF 0 \notin F THEN 200 ELSE 201)
        ELSE UNCHANGED x
====
"#;
    let r1 = check_temp(
        "SeededTlcFpSharedFilter",
        seeded_spec,
        "INIT Init\nNEXT Next\n",
        &seeded_1,
        Limits::default(),
    )
    .expect("1T SeededTlcFpSharedFilter");
    let r4 = check_temp(
        "SeededTlcFpSharedFilter",
        seeded_spec,
        "INIT Init\nNEXT Next\n",
        &seeded_4,
        Limits::default(),
    )
    .expect("4T SeededTlcFpSharedFilter");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (34, 66));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (34, 66));

    // State-level TLCCache distinguishes current state `s` from equal-valued successor `t`
    let r = check_temp(
        "CacheEqualSelfLoop",
        r#"---- MODULE CacheEqualSelfLoop ----
EXTENDS Naturals, TLCExt
VARIABLE x
Cached(p) == TLCCache(x + p, 0)
Init == x = 0
Next == Cached(0) = 0 /\ x' = x /\ Cached(1)' = 1
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheEqualSelfLoop checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // Global op with unused state-level LET stays lexical level 0 in TLCCache
    let r = check_temp(
        "CacheGlobalUnusedLet",
        r#"---- MODULE CacheGlobalUnusedLet ----
EXTENDS Naturals, TLCExt
VARIABLE x
F(p) == LET Unused == x IN p
C(p) == TLCCache(F(p), 0)
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == C(x) = x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheGlobalUnusedLet checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );

    // PickSuccessor errors before guard on incomplete successor and inside ENABLED
    let r = check_temp(
        "PickSuccIncomplete",
        r#"---- MODULE PickSuccIncomplete ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == PickSuccessor(TRUE) /\ x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("PickSuccIncomplete checks");
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.verdict
    );

    let r = check_temp(
        "PickSuccEnabled",
        r#"---- MODULE PickSuccEnabled ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Act == x' = x /\ PickSuccessor(TRUE)
Next == ENABLED Act /\ x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("PickSuccEnabled checks");
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.verdict
    );

    // Product emptiness walks record-set fields in interned field order (`a` before `z`)
    let r = check_temp(
        "ProductRecSetInternOrder",
        r#"---- MODULE ProductRecSetInternOrder ----
EXTENDS Naturals
VARIABLE x
Dummy == [a |-> 0, z |-> 0]
Init == x = 0
Next == x' \in ([z : {}, a : 1] \X {0})
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("ProductRecSetInternOrder checks");
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.verdict
    );

    // Default BFS TLC (`TLCStateMut`) inherits no-op state caching, so state-level TLCCache
    // does not reuse values across distinct calls even within the same state
    let r = check_temp(
        "CacheDefaultNoStateCache",
        r#"---- MODULE CacheDefaultNoStateCache ----
EXTENDS Naturals, TLCExt
VARIABLE x
C(p) == TLCCache(x + p, 0)
Init == x = 0
Next == C(0) = 0 /\ C(1) = 0 /\ x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheDefaultNoStateCache checks");
    assert_eq!(r.verdict, Verdict::Deadlock);

    // SANY zero-weight parameter (`Ignore(a) == 0`) does not raise F's lexical level
    let r = check_temp(
        "CacheZeroWeightArg",
        r#"---- MODULE CacheZeroWeightArg ----
EXTENDS Naturals, TLCExt
VARIABLE x
Ignore(a) == 0
F(p) == Ignore(x) + p
C(p) == TLCCache(F(p), 0)
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == C(x) = x
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheZeroWeightArg checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );

    // State-level TLCCache evaluates expr twice under default BFS TLC (TLCStateMut.setCached -> null)
    let r = check_temp(
        "CacheStateEvalTwice",
        r#"---- MODULE CacheStateEvalTwice ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TLCCache(x = 0 /\ PrintT(x), 0)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheStateEvalTwice checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        r.prints.len(),
        2,
        "TLC evaluates state-level TLCCache expr twice: {:?}",
        r.prints
    );

    // Recursive parameterized LET inside a spec with TLCCache terminates in O(AST size)
    let r = check_temp(
        "CacheRecLetFast",
        r#"---- MODULE CacheRecLetFast ----
EXTENDS Naturals, TLCExt
VARIABLE x
RecOp(n) == LET RECURSIVE F(_) F(k) == IF k = 0 THEN 0 ELSE F(k - 1) IN F(n)
Init == x = 0
Next == UNCHANGED x
Inv == TLCCache(RecOp(3), 0) = 0
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheRecLetFast checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // TLCCache over a cfg-replaced operator refuses cleanly rather than using replacement's SANY level
    let r = check_temp(
        "CacheCfgReplacedRefused",
        r#"---- MODULE CacheCfgReplacedRefused ----
EXTENDS Naturals, TLCExt
VARIABLE x
F(p) == p
Ignore(p) == 0
Init == x = 0
Next == x' = x /\ TLCCache(F(x), x') = 0
====
"#,
        "CONSTANT F <- Ignore\nINIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(r, Err(warpspec_interp::Stop::Unsupported(_))),
        "expected Unsupported for TLCCache over cfg-replaced operator, got {r:?}"
    );

    // Nullary cfg replacement (`CONSTANT Before <- After`) is also caught by TLCCache guard
    let r = check_temp(
        "CacheNullaryCfgReplaced",
        r#"---- MODULE CacheNullaryCfgReplaced ----
EXTENDS Naturals, TLCExt
VARIABLE x
Before == x
After == TRUE
Init == x = 0
Next == x' = x /\ TLCCache(Before, x')
====
"#,
        "CONSTANT Before <- After\nINIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(r, Err(warpspec_interp::Stop::Unsupported(_))),
        "expected Unsupported for TLCCache over nullary cfg replacement, got {r:?}"
    );

    // EXCEPT `@` frame inside TLCCache when another op uses cfg replacement does not panic
    let r = check_temp(
        "CacheExceptAtWithCfgReplace",
        r#"---- MODULE CacheExceptAtWithCfgReplace ----
EXTENDS Naturals, TLCExt
VARIABLE x
Unused == x
After == 0
Init == x = 0
Next == UNCHANGED x
Inv == TLCCache([[v |-> x] EXCEPT !.v = @], 0).v = x
====
"#,
        "CONSTANT Unused <- After\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheExceptAtWithCfgReplace checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // Sibling LET parameter frames do not alias (`Id(a) == a` does not mark `Ignore(b)`'s `b` used)
    let r = check_temp(
        "CacheSiblingLetNoAlias",
        r#"---- MODULE CacheSiblingLetNoAlias ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = x /\ TLCCache(LET Id(a) == a Ignore(b) == Id(TRUE) IN Ignore(x), x')
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheSiblingLetNoAlias checks");
    assert_eq!(r.verdict, Verdict::Passed);

    // Enclosing LET alias over a literal `<-` replacement and unscoped `=` operator override are both refused
    let r = check_temp(
        "CacheLetAliasLiteralReplace",
        r#"---- MODULE CacheLetAliasLiteralReplace ----
EXTENDS Naturals, TLCExt
VARIABLE x
Before == x
Init == x = 0
Next == x' = x /\ LET Alias == Before IN TLCCache(Alias, x')
====
"#,
        "CONSTANT Before <- TRUE\nINIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(r, Err(warpspec_interp::Stop::Unsupported(_))),
        "expected Unsupported for LET alias over literal cfg replacement, got {r:?}"
    );

    let r = check_temp(
        "CacheEqOverrideRefused",
        r#"---- MODULE CacheEqOverrideRefused ----
EXTENDS Naturals, TLCExt
VARIABLE x
Before == x
Init == x = 0
Next == x' = x /\ TLCCache(Before, x')
====
"#,
        "CONSTANT Before = TRUE\nINIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(r, Err(warpspec_interp::Stop::Unsupported(_))),
        "expected Unsupported for unscoped `=` override in TLCCache, got {r:?}"
    );

    // Unnamed ASSUME with enclosing LET alias over a folded cfg replacement exercises `!any_op && env.is_some()`
    let r = check_temp(
        "CacheAssumeLetAliasReplace",
        r#"---- MODULE CacheAssumeLetAliasReplace ----
EXTENDS Naturals, TLCExt
VARIABLE x
Before == FALSE
ASSUME LET Alias == Before IN TLCCache(Alias, 0)
Init == x = 0
Next == UNCHANGED x
====
"#,
        "CONSTANT Before <- TRUE\nINIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(r, Err(warpspec_interp::Stop::Unsupported(_))),
        "expected Unsupported for unnamed ASSUME LET alias over cfg replacement, got {r:?}"
    );

    // Higher-order operator argument overridden by cfg `=` value is refused instead of calling original body
    let r = check_temp(
        "CacheHoArgCfgValRefused",
        r#"---- MODULE CacheHoArgCfgValRefused ----
EXTENDS Naturals, TLCExt
VARIABLE x
Before(a) == TRUE
Apply(P(_)) == P(0)
Init == x = 0
Next == UNCHANGED x
Inv == TLCCache(Apply(Before), 0)
====
"#,
        "CONSTANT Before = FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(r, Err(warpspec_interp::Stop::Unsupported(_))),
        "expected Unsupported for cfg-valued higher-order operator argument, got {r:?}"
    );
}

#[test]
fn parallel_stutter_step_atom_fresh_string_matches_serial() {
    let tla = r#"---- MODULE ParStutterFreshAtom ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, phase, chosen
vars == <<x, phase, chosen>>
Init == x \in 0..39 /\ phase = 0 /\ chosen = ""
Next ==
    \/ (x < 39 /\ UNCHANGED vars)
    \/ (x = 39 /\ phase = 0 /\ x' = x /\ phase' = 1 /\ chosen' = chosen)
    \/ (x = 39 /\ phase = 1 /\ x' = x /\ phase' = 2
        /\ chosen' = CHOOSE s \in {ToString(1000 + x), ToString(2000 + x)} : TRUE)
    \/ (x = 39 /\ phase = 2 /\ UNCHANGED vars)
StutAction == phase = 0 /\ phase' = 0 /\ x = 39 /\ Len(ToString(2000 + x)) = 4
Prop == <>[][StutAction]_vars
Inv == (phase = 2 /\ x = 39) => chosen = ToString(2000 + x)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\nINVARIANT Inv\n";
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };
    let r1 = check_temp("ParStutterFreshAtom", tla, cfg, &o1, Limits::default())
        .expect("ParStutterFreshAtom w1");
    let r4 = check_temp("ParStutterFreshAtom", tla, cfg, &o4, Limits::default())
        .expect("ParStutterFreshAtom w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (42, 82, 3)
    );
    assert_eq!(
        (r4.stats.distinct, r4.stats.generated, r4.stats.depth),
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth)
    );
}

#[test]
fn parallel_deferred_invariant_error_after_fresh_string_matches_serial() {
    let tla = r#"---- MODULE ParDeferredInvFreshErr ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, phase
Init == x \in 0..39 /\ phase = 0
Next ==
    \/ (phase = 0 /\ x' = 0 /\ phase' = 1)
    \/ (phase = 1 /\ Len(ToString(2000 + phase)) = 4 /\ x' \in 0..39 /\ phase' = 2)
    \/ (phase = 2 /\ x' = x /\ phase' = 3)
    \/ (phase = 3 /\ UNCHANGED <<x, phase>>)
V == <<x, phase>>
Inv ==
    (phase = 3) =>
        LET c == CHOOSE s \in {ToString(1000 + phase), ToString(1998 + phase)} : TRUE
        IN IF c = ToString(1998 + phase) THEN TRUE ELSE [<<>> EXCEPT !["a"] = 2] = <<>>
====
"#;
    let cfg = "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n";
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };
    let r1 = check_temp("ParDeferredInvFreshErr", tla, cfg, &o1, Limits::default())
        .expect("ParDeferredInvFreshErr w1");
    let r4 = check_temp("ParDeferredInvFreshErr", tla, cfg, &o4, Limits::default())
        .expect("ParDeferredInvFreshErr w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!(
        (r4.stats.distinct, r4.stats.generated, r4.stats.depth),
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth)
    );
}

#[test]
fn parallel_shared_cup_startup_memo_refuses_like_serial() {
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    let direct_tla = r#"---- MODULE ParSharedCupDirect ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
C == (SUBSET {1}) \cup (SUBSET {1})
Init == x \in 0..39 /\ y = {} /\ Cardinality(C) = 2
Next == x' = x /\ y' \in C
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let r1 = check_temp(
        "ParSharedCupDirect",
        direct_tla,
        cfg,
        &o1,
        Limits::default(),
    );
    let r4 = check_temp(
        "ParSharedCupDirect",
        direct_tla,
        cfg,
        &o4,
        Limits::default(),
    );
    match (&r1, &r4) {
        (Err(Stop::Unsupported(m1)), Err(Stop::Unsupported(m4))) => {
            assert!(m1.contains("walking the constant definition C"), "{m1}");
            assert_eq!(m4, m1);
        }
        _ => panic!("expected matching Unsupported refusals, got w1={r1:?}, w4={r4:?}"),
    }

    let nested_tla = r#"---- MODULE ParSharedCupNested ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
C == (SUBSET {1}) \cup (SUBSET {1})
D == C \cup {{2}}
Init == x \in 0..39 /\ y = {} /\ Cardinality(D) = 3
Next == x' = x /\ y' \in D
====
"#;
    let r1 = check_temp(
        "ParSharedCupNested",
        nested_tla,
        cfg,
        &o1,
        Limits::default(),
    );
    let r4 = check_temp(
        "ParSharedCupNested",
        nested_tla,
        cfg,
        &o4,
        Limits::default(),
    );
    match (&r1, &r4) {
        (Err(Stop::Unsupported(m1)), Err(Stop::Unsupported(m4))) => {
            assert!(m1.contains("walking the constant definition C"), "{m1}");
            assert_eq!(m4, m1);
        }
        _ => panic!("expected matching Unsupported refusals, got w1={r1:?}, w4={r4:?}"),
    }

    let record_tla = r#"---- MODULE ParSharedCupRecord ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
C == (SUBSET {1}) \cup (SUBSET {1})
R == [c |-> C]
Init == x \in 0..39 /\ y = {} /\ Cardinality(R.c) = 2
Next == x' = x /\ y' \in R.c
====
"#;
    let r1 = check_temp(
        "ParSharedCupRecord",
        record_tla,
        cfg,
        &o1,
        Limits::default(),
    );
    let r4 = check_temp(
        "ParSharedCupRecord",
        record_tla,
        cfg,
        &o4,
        Limits::default(),
    );
    match (&r1, &r4) {
        (Err(Stop::Unsupported(m1)), Err(Stop::Unsupported(m4))) => {
            assert_eq!(m4, m1);
        }
        _ => panic!("expected matching Unsupported refusals, got w1={r1:?}, w4={r4:?}"),
    }
}
