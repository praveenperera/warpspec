//! Parity tests for lazy set membership/iteration, extra temporal conjuncts in
//! SPECIFICATION, tier-0 standard/community native overrides, and multi-threaded
//! parallel BFS determinism.

use std::path::{Path, PathBuf};
use std::time::Duration;

use warpspec_interp::{
    IntegerPolicy, InvariantErrorAt, Limits, Options, PrintPhase, PropertyKind, RunConfig, Stop,
    Verdict, check,
};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/interp/ sits under the repository root")
        .to_path_buf()
}

/// The options of `warpspec tlc` and `--tlc-ints`, whose integers overflow at 32 bits
fn tlc_ints() -> Options {
    Options {
        integers: IntegerPolicy::Tlc32,
        ..Options::default()
    }
}

fn check_temp(
    name: &str,
    tla: &str,
    cfg: &str,
    opts: &Options,
    limits: Limits,
) -> Result<warpspec_interp::Report, Stop> {
    check_temp_with(name, tla, cfg, RunConfig::recorded(opts.clone(), limits))
}

fn check_temp_with<C: warpspec_interp::RunGrant + Send>(
    name: &str,
    tla: &str,
    cfg: &str,
    config: RunConfig<C>,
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
    let res = warpspec_interp::check_with(&spec, &cfg_path, config);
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
        // fail here if each candidate order walks the entire powerset again
        Limits {
            max_elapsed: Some(Duration::from_secs(300)),
            ..Limits::default()
        },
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

    // Bare `[]P` for a state predicate `P` in SPECIFICATION is rejected with TLC's EC 2213 (exit 255).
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
    )
    .expect("AlwaysStateInSpec should report TLC's temporal error rather than refuse");
    assert!(
        matches!(
            &bad.verdict,
            Verdict::TemporalError {
                property,
                failure: warpspec_interp::TableauError::CannotHandleFormula(loc),
            } if property == "Spec" && loc.contains("AlwaysStateInSpec")
        ),
        "{bad:?}"
    );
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
        m1.prints.values(),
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
    let prints: Vec<String> = r
        .prints
        .into_values()
        .into_iter()
        .map(|p| p.join("  "))
        .collect();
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
        ..tlc_ints()
    };
    let r = check_temp(
        "TlcExtOverrides",
        r#"---- MODULE TlcExtOverrides ----
EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt
VARIABLE x

ASSUME PrintT(<<"AssertError_match", AssertError("The second argument of \\div is 0.", 1 \div 0)>>)
ASSUME PrintT(<<"AssertError_ok", AssertError("anything", 1 + 1)>>)
ASSUME PrintT(<<"AssertError_overflow", AssertError("Overflow when computing 2147483647+1", 2147483647 + 1)>>)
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
    let prints: Vec<String> = r
        .prints
        .into_values()
        .into_iter()
        .map(|p| p.join("  "))
        .collect();
    assert_eq!(
        prints,
        vec![
            "<<\"AssertError_match\", TRUE>>",
            "<<\"AssertError_ok\", FALSE>>",
            "<<\"AssertError_overflow\", TRUE>>",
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
        ..Options::default()
    };
    let r = check_temp_with(
        "CommOverrides",
        &tla,
        "INIT Init\nNEXT Next\n",
        RunConfig {
            grant: effects::startup(),
            limits: Limits::default(),
            options: opts_io,
        },
    )
    .expect("CommOverrides checks");
    let _ = std::fs::remove_dir_all(&io_dir);
    assert_eq!(r.verdict, Verdict::Passed);
    assert!(r.changed_world);
    let prints: Vec<String> = r
        .prints
        .into_values()
        .into_iter()
        .map(|p| p.join("  "))
        .collect();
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
    let prints: Vec<String> = r
        .prints
        .into_values()
        .into_iter()
        .map(|p| p.join("  "))
        .collect();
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

    // an error worded otherwise than AssertError expects may be worded so by TLC, which
    // makes it TRUE, so it is refused rather than answered FALSE
    let r = check_temp(
        "AssertWording",
        r#"---- MODULE AssertWording ----
EXTENDS Naturals, TLCExt
VARIABLE x
ASSUME AssertError("wrong", 1 \div 0)
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");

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
        &tlc_ints(),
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

    // TLC caches a closure SANY levels constant: the inner `First` in an argument of the
    // outer one is no recursion, and its unused `x'` counts for nothing, so the cached value
    // stays 1 (TLC: 2 distinct, 3 generated, no error)
    let r = check_temp(
        "CacheNestedCall",
        r#"---- MODULE CacheNestedCall ----
EXTENDS Naturals, TLCExt
VARIABLE x
First(a, b) == a
Cached(v) == TLCCache(First(First(v, x'), TRUE), 0)
Init == x = 0
Next == x' = Cached(x) + 1
Inv == x < 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheNestedCall checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (2, 3));

    // the same through a LET operator, whose level is not kept across calls (TLC: 2
    // distinct, 3 generated, no error)
    let r = check_temp(
        "CacheNestedLet",
        r#"---- MODULE CacheNestedLet ----
EXTENDS Naturals, TLCExt
VARIABLE x
Cached(v) == LET First(a, b) == a IN TLCCache(First(First(v, x'), TRUE), 0)
Init == x = 0
Next == x' = Cached(x) + 1
Inv == x < 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("CacheNestedLet checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (2, 3));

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
        matches!(&r.verdict, Verdict::Assumption { message, .. } if message.contains("too many elements (>15)")),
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
        matches!(&r.verdict, Verdict::Assumption { message, .. } if message.contains("hit first")),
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

    // TLC reads the generated function's listed domain {2} on each step, even though
    // the equal initial function it kept has the interval domain 2..2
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
    for workers in [1, 4] {
        let r = check_temp(
            "ParLiveDom",
            live_dom_tla,
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            &Options {
                workers,
                ..Options::default()
            },
            Limits::default(),
        )
        .unwrap();
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (160, 80, 0)
        );
        let Verdict::LivenessViolated { property, lasso } = r.verdict else {
            panic!("ParLiveDom with {workers} workers: {:?}", r.verdict);
        };
        assert_eq!(property, "Prop");
        assert_eq!((lasso.stem, lasso.cycle), (0, 2));
        for (i, b) in [false, true].into_iter().enumerate() {
            assert_eq!(
                lasso.json["cycle"][i]["vars"],
                serde_json::json!({"id": 0, "b": b, "f": {"2": 0}})
            );
        }
        assert_eq!(
            lasso.json["back_to"],
            serde_json::json!({"state": 1, "action": "Next"})
        );
    }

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

/// A parallel Init walks the members of Init's first `x \in S` choice on the workers and takes
/// their states in member order, so every verdict, count and trace is the single worker's:
/// a violation or an error partway through the members, states pruned or repeated, states
/// emitted before and after the choice, and members the workers hand back (a string Init
/// makes, which the coordinator has not interned, or a filtered set, which fingerprinting marks)
#[test]
fn parallel_init_matches_single_worker() {
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };
    let cases: [(&str, &str, &str); 9] = [
        (
            "InitSlowViol",
            "Init == x \\in 0..1023 /\\ y \\in (IF x = 0 THEN 0..50000 ELSE {0})\nNext == UNCHANGED <<x, y>>\nInv == x # 0",
            "INVARIANT Inv",
        ),
        (
            "InitFirstViol",
            "Init == x \\in 0..1023 /\\ y \\in 0..999\nNext == UNCHANGED <<x, y>>\nInv == x # 0",
            "INVARIANT Inv",
        ),
        (
            "InitViol",
            "Init == x \\in 0..199 /\\ y \\in 0..49\nNext == UNCHANGED <<x, y>>\nInv == ~(x = 120 /\\ y = 7)",
            "INVARIANT Inv",
        ),
        (
            "InitErr",
            "Init == x \\in 0..199 /\\ y = 10 \\div (x - 150)\nNext == UNCHANGED <<x, y>>\nInv == TRUE",
            "INVARIANT Inv",
        ),
        (
            "InitPruned",
            "Init == x \\in 0..299 /\\ y \\in {x % 3, 0}\nNext == x' = (x + 1) % 300 /\\ y' = y\nInv == y < 3\nCons == x < 250",
            "INVARIANT Inv\nCONSTRAINT Cons",
        ),
        (
            "InitAround",
            "Init == \\/ (x = -1 /\\ y = 0)\n        \\/ (x \\in 0..199 /\\ y \\in 0..9)\n        \\/ (x = 500 /\\ y = 1)\nNext == UNCHANGED <<x, y>>\nInv == x # 500",
            "INVARIANT Inv",
        ),
        (
            "InitStrings",
            "Init == x \\in 0..199 /\\ y = ToString(x)\nNext == UNCHANGED <<x, y>>\nInv == y # \"150\"",
            "INVARIANT Inv",
        ),
        (
            "InitFilter",
            "Init == x \\in 0..199 /\\ y = {z \\in 0..(x % 7) : z % 2 = 0}\nNext == UNCHANGED <<x, y>>\nInv == TRUE",
            "INVARIANT Inv",
        ),
        (
            "InitNext",
            "Init == x \\in 0..999 /\\ y \\in 0..3\nNext == x' = (x * 7 + y) % 1000 /\\ y' = (y + 1) % 4\nInv == ~(x = 999 /\\ y = 3) \\/ TLCGet(\"level\") < 3",
            "INVARIANT Inv",
        ),
    ];
    for (name, body, checks) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Integers, TLC\nVARIABLES x, y\n{body}\n===="
        );
        let cfg = format!("INIT Init\nNEXT Next\n{checks}\n");
        let r1 = check_temp(name, &tla, &cfg, &o1, Limits::default());
        let r4 = check_temp(name, &tla, &cfg, &o4, Limits::default());
        let (r1, r4) = match (r1, r4) {
            (Ok(a), Ok(b)) => (a, b),
            (a, b) => panic!("{name}: {:?} / {:?}", a.err(), b.err()),
        };
        assert_eq!(r1.verdict, r4.verdict, "{name}: verdict");
        assert_eq!(r1.stats.distinct, r4.stats.distinct, "{name}: distinct");
        assert_eq!(r1.stats.generated, r4.stats.generated, "{name}: generated");
        assert_eq!(r1.stats.depth, r4.stats.depth, "{name}: depth");
        assert_eq!(r1.stats.queue, r4.stats.queue, "{name}: queue");
        assert_eq!(r1.stats.init, r4.stats.init, "{name}: init");
        assert_eq!(r1.trace, r4.trace, "{name}: trace");
        assert_eq!(r1.prints, r4.prints, "{name}: prints");
    }
}

#[test]
fn is_injective_follows_tlc_java_over_functions_and_record_sets() {
    // TLC's Java takes the values of a tuple, record or function, and the field sets of a
    // set of records, where the definition fails on `DOMAIN [a : 1, b : 2]`
    let r = check_temp(
        "IsInj",
        r#"---- MODULE IsInj ----
EXTENDS Integers, Sequences, Functions, TLC
VARIABLE x
ASSUME PrintT(<<"seq_dup", IsInjective(<<1, 2, 1>>)>>)
ASSUME PrintT(<<"seq_ok", IsInjective(<<3, 1, 2>>)>>)
ASSUME PrintT(<<"empty", IsInjective(<<>>)>>)
ASSUME PrintT(<<"rec_ok", IsInjective([a |-> 1, b |-> 2])>>)
ASSUME PrintT(<<"rec_dup", IsInjective([a |-> {1}, b |-> {1}])>>)
ASSUME PrintT(<<"fun_dup", IsInjective("a" :> 1 @@ "b" :> 1)>>)
ASSUME PrintT(<<"fun_ok", IsInjective([i \in {3, 5} |-> i])>>)
ASSUME PrintT(<<"rcdset_ok", IsInjective([a : 1, b : 2])>>)
ASSUME PrintT(<<"rcdset_dup", IsInjective([a : {1}, b : {1}])>>)
ASSUME PrintT(<<"rcdset_sets", IsInjective([a : {1}, b : {2}])>>)
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("IsInj checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    let prints: Vec<String> = r
        .prints
        .into_values()
        .into_iter()
        .map(|p| p.join("  "))
        .collect();
    assert_eq!(
        prints,
        vec![
            "<<\"seq_dup\", FALSE>>",
            "<<\"seq_ok\", TRUE>>",
            "<<\"empty\", TRUE>>",
            "<<\"rec_ok\", TRUE>>",
            "<<\"rec_dup\", FALSE>>",
            "<<\"fun_dup\", FALSE>>",
            "<<\"fun_ok\", TRUE>>",
            "<<\"rcdset_ok\", TRUE>>",
            "<<\"rcdset_dup\", FALSE>>",
            "<<\"rcdset_sets\", TRUE>>",
        ]
    );

    // TLC rejects the string argument and compares the function's images in
    // creation order, reaching TRUE and 1 before the duplicate 1s (exit 10)
    for (name, arg) in [
        ("IsInjStr", "\"ab\""),
        ("IsInjMixed", "<<1, \"a\">>"),
        ("IsInjOrder", "(30 :> TRUE) @@ (10 :> 1) @@ (20 :> 1)"),
    ] {
        let r = check_temp(
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Functions, TLC\nVARIABLE x\nASSUME IsInjective({arg})\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "INIT Init\nNEXT Next\n",
            &Options::default(),
            Limits::default(),
        );
        assert!(
            matches!(r, Ok(ref report) if matches!(report.verdict, Verdict::Assumption { .. })),
            "{name}: {r:?}"
        );
    }
}

#[test]
fn runtime_chisquare_and_bitwise_match_tlc() {
    let tla = r#"---- MODULE RuntimeChiSquare ----
EXTENDS Integers, Sequences, Statistics, Bitwise, Graphs

VARIABLE step

Init == step = 1
Next == step < 3 /\ step' = step + 1

G == [node |-> {1, 2, 3}, edge |-> {<<1, 2>>, <<2, 3>>}]

InvChi ==
    /\ ChiSquare(<<10, 10, 10>>, <<10, 10, 10>>, "0.05")
    /\ ~ChiSquare(<<100, 100, 100>>, <<10, 100, 190>>, "0.05")
    /\ ChiSquare([i \in 1..3 |-> 10 * step], [i \in 1..3 |-> 10 * step], "0.05")
    /\ Not(5) = 2
    /\ shiftR(16, 2) = 4
    /\ (6 & 3) = 2
    /\ (6 | 3) = 7
    /\ (6 ^^ 3) = 5
    /\ AreConnectedIn(1, 3, G)
    /\ ~AreConnectedIn(3, 1, G)
    /\ AreConnectedIn(2, 2, G)
    /\ ~AreConnectedIn(9, 9, G)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT InvChi\nCHECK_DEADLOCK FALSE\n";
    let r = check_temp(
        "RuntimeChiSquare",
        tla,
        cfg,
        &Options::default(),
        Limits::default(),
    )
    .expect("RuntimeChiSquare checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(r.stats.distinct, 3);
    assert_eq!(r.stats.generated, 3);
}

#[test]
fn constructor_lazy_args_and_conformance_invariants() {
    // 1. Parameterized function constructor keeps unused arguments lazy (no error or effect).
    let lazy_tla = r#"---- MODULE LazyFuncCons ----
EXTENDS Integers, TLC
VARIABLE x
F(unused) == [i \in {1} |-> 42]
Init == x = 0
Next == x' = x
Inv == F(1 \div 0)[1] = 42 /\ F(PrintT("never"))[1] = 42
====
"#;
    let r = check_temp(
        "LazyFuncCons",
        lazy_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("unused constructor arg must stay lazy");
    assert_eq!(r.verdict, Verdict::Passed);
    assert!(r.prints.is_empty(), "unused arg must not run PrintT");

    let run_conform = |name: &str, tla: &str, cfg: &str, log: &str, max_frontier: u64| {
        let dir =
            std::env::temp_dir().join(format!("ws-conform-reg-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join(format!("{name}.tla"));
        let cfg_p = dir.join(format!("{name}.cfg"));
        std::fs::write(&spec, tla).unwrap();
        std::fs::write(&cfg_p, cfg).unwrap();
        let opts = warpspec_interp::ConformOptions {
            log_text: log.to_string(),
            hidden: 0,
            stutter: false,
            invariants: true,
            max_frontier,
            nearest: 3,
            behavior: false,
        };
        let out = warpspec_interp::conform(
            &spec,
            &cfg_p,
            &opts,
            RunConfig::recorded(Options::default(), Limits::default()),
        );
        let _ = std::fs::remove_dir_all(&dir);
        out
    };

    // 2. Conformance restores TLCGet("level") to 0 between Init candidates.
    let level_tla = r#"---- MODULE InitLevel ----
EXTENDS Integers, TLC
VARIABLE x
Init == (x = 0) \/ (TLCGet("level") = 0 /\ x = 1)
Next == x' = x
====
"#;
    let level_res = run_conform(
        "InitLevel",
        level_tla,
        "INIT Init\nNEXT Next\n",
        "{\"x\": 1}\n",
        16,
    )
    .expect("InitLevel conform runs");
    assert_eq!(level_res["verdict"], "conforms", "{level_res}");

    // 3. Conformance enforces --max-frontier while streaming Init instead of collecting all states.
    let big_init_tla = r#"---- MODULE BigInit ----
EXTENDS Integers
VARIABLE x
Init == x \in 1..100000
Next == x' = x
====
"#;
    let big_res = run_conform("BigInit", big_init_tla, "INIT Init\nNEXT Next\n", "{}\n", 2);
    assert!(
        matches!(
            big_res,
            Err(warpspec_interp::ConformStop::Stop(Stop::Limit(_)))
        ),
        "expected Stop::Limit on streaming Init frontier overflow, got {big_res:?}"
    );

    // 4. Function #map and pair-array matchers require a 1-to-1 bijection of keys.
    let map_tla = r#"---- MODULE MapBijection ----
EXTENDS TLC
CONSTANT m
VARIABLE f
Init == f = (m :> 0 @@ "m" :> 0)
Next == f' = f
====
"#;
    let map_cfg = "CONSTANT m = m\nINIT Init\nNEXT Next\n";
    let bad_itf = run_conform(
        "MapBijection",
        map_tla,
        map_cfg,
        "{\"f\": {\"#map\": [[\"m\", 0], [\"unused\", 0]]}}\n",
        16,
    )
    .expect("bad #map runs");
    assert_eq!(bad_itf["verdict"], "init_mismatch", "{bad_itf}");

    let bad_pairs = run_conform(
        "MapBijection",
        map_tla,
        map_cfg,
        "{\"f\": [[\"m\", 0], [\"unused\", 0]]}\n",
        16,
    )
    .expect("bad pair-array runs");
    assert_eq!(bad_pairs["verdict"], "init_mismatch", "{bad_pairs}");

    let good_itf = run_conform(
        "MapBijection",
        map_tla,
        map_cfg,
        "{\"f\": {\"#map\": [[\"m\", 0], [\"m\", 0]]}}\n",
        16,
    )
    .expect("good #map runs");
    assert_eq!(good_itf["verdict"], "conforms", "{good_itf}");

    let good_pairs = run_conform(
        "MapBijection",
        map_tla,
        map_cfg,
        "{\"f\": [[\"m\", 0], [\"m\", 0]]}\n",
        16,
    )
    .expect("good pair-array runs");
    assert_eq!(good_pairs["verdict"], "conforms", "{good_pairs}");
}

#[test]
fn successor_liveness_atoms_run_after_parent_safety_checks() {
    let assert_same_report =
        |label: &str, r1: &warpspec_interp::Report, r4: &warpspec_interp::Report| {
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

    // 1. Successor violates INVARIANT while a temporal PROPERTY state atom errors on that same
    //    state (>32 initial states so workers=4 runs the parallel window path). TLC reports the
    //    invariant violation without evaluating successor liveness atoms first.
    let same_state_tla = r#"---- MODULE LiveSameStateInv ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..39 /\ y = 0
Next ==
    \/ (y = 0 /\ y' = 1 /\ x' = x)
    \/ (y = 1 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Inv == ~(y = 1 /\ x = 35)
Prop == <>((y = 1 /\ x = 35) => (1 \div (x - 35) = 0))
====
"#;
    let same_state_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let r1 = check_temp(
        "LiveSameStateInv",
        same_state_tla,
        same_state_cfg,
        &o1,
        Limits::default(),
    )
    .expect("LiveSameStateInv w1 must report Inv violation, not liveness atom refusal");
    let r4 = check_temp(
        "LiveSameStateInv",
        same_state_tla,
        same_state_cfg,
        &o4,
        Limits::default(),
    )
    .expect("LiveSameStateInv w4 must report Inv violation, not liveness atom refusal");
    assert_eq!(
        r1.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_same_report("LiveSameStateInv", &r1, &r4);

    // 2. Earlier sibling state-atom error vs later sibling invariant violation of the same parent.
    let earlier_sib_inv_tla = r#"---- MODULE LiveEarlierSiblingInv ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..39 /\ y = 0
Next ==
    \/ (y = 0 /\ x = 35 /\ y' \in {1, 2} /\ x' = x)
    \/ (y = 0 /\ x # 35 /\ y' = 1 /\ x' = x)
    \/ (y # 0 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Inv == ~(x = 35 /\ y = 2)
Prop == <>((x = 35 /\ y = 1) => (1 \div (x - 35) = 0))
====
"#;
    let earlier_sib_inv_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let r1 = check_temp(
        "LiveEarlierSiblingInv",
        earlier_sib_inv_tla,
        earlier_sib_inv_cfg,
        &o1,
        Limits::default(),
    )
    .expect("LiveEarlierSiblingInv w1 must report Inv violation");
    let r4 = check_temp(
        "LiveEarlierSiblingInv",
        earlier_sib_inv_tla,
        earlier_sib_inv_cfg,
        &o4,
        Limits::default(),
    )
    .expect("LiveEarlierSiblingInv w4 must report Inv violation");
    assert_eq!(
        r1.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_same_report("LiveEarlierSiblingInv", &r1, &r4);

    // 3. Earlier sibling state-atom error vs later sibling implied-action (`[][A]_v`) violation.
    let earlier_sib_act_tla = r#"---- MODULE LiveEarlierSiblingActionProp ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..39 /\ y = 0
Next ==
    \/ (y = 0 /\ x = 35 /\ y' \in {1, 2} /\ x' = x)
    \/ (y = 0 /\ x # 35 /\ y' = 1 /\ x' = x)
    \/ (y # 0 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
ActSafe == [][~(x = 35 /\ y = 0 /\ y' = 2)]_vars
Prop == <>((x = 35 /\ y = 1) => (1 \div (x - 35) = 0))
====
"#;
    let earlier_sib_act_cfg = "SPECIFICATION Spec\nPROPERTIES ActSafe Prop\n";
    let r1 = check_temp(
        "LiveEarlierSiblingActionProp",
        earlier_sib_act_tla,
        earlier_sib_act_cfg,
        &o1,
        Limits::default(),
    )
    .expect("LiveEarlierSiblingActionProp w1 must report ActSafe violation");
    let r4 = check_temp(
        "LiveEarlierSiblingActionProp",
        earlier_sib_act_tla,
        earlier_sib_act_cfg,
        &o4,
        Limits::default(),
    )
    .expect("LiveEarlierSiblingActionProp w4 must report ActSafe violation");
    assert_eq!(
        r1.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::Action,
            property: "ActSafe".into(),
        }
    );
    assert_same_report("LiveEarlierSiblingActionProp", &r1, &r4);

    // 4. Earlier sibling state-atom error vs later sibling Next evaluation error of the same parent.
    let earlier_sib_next_tla = r#"---- MODULE LiveEarlierSiblingNextErr ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..39 /\ y = 0
Next ==
    \/ (y = 0 /\ x = 35 /\ y' = 1 /\ x' = x)
    \/ (y = 0 /\ x = 35 /\ y' = 1 \div 0 /\ x' = x)
    \/ (y = 0 /\ x # 35 /\ y' = 1 /\ x' = x)
    \/ (y # 0 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Prop == <>((x = 35 /\ y = 1) => (1 % (x - 35) = 0))
====
"#;
    let earlier_sib_next_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    // the failed tableau check during recovery preserves the original Next error
    for o in [&o1, &o4] {
        let r = check_temp(
            "LiveEarlierSiblingNextErr",
            earlier_sib_next_tla,
            earlier_sib_next_cfg,
            o,
            Limits::default(),
        )
        .unwrap();
        assert!(matches!(
            r.verdict,
            Verdict::NextError {
                cause: warpspec_interp::NextCause::Module,
                ..
            }
        ));
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (76, 76, 40)
        );
        assert_eq!(
            r.trace.unwrap().json["trace"][0]["vars"],
            serde_json::json!({"x":35, "y":0})
        );
    }

    // 5. Deferred invariants (`TLCGet("level")`) with earlier sibling state-atom error.
    let deferred_inv_tla = r#"---- MODULE LiveDeferredInvEarlierSibling ----
EXTENDS Naturals, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..39 /\ y = 0
Next ==
    \/ (y = 0 /\ x = 35 /\ y' \in {1, 2} /\ x' = x)
    \/ (y = 0 /\ x # 35 /\ y' = 1 /\ x' = x)
    \/ (y # 0 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Inv == TLCGet("level") <= 1 \/ ~(x = 35 /\ y = 2)
Prop == <>((x = 35 /\ y = 1) => (1 \div (x - 35) = 0))
====
"#;
    let deferred_inv_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let r1 = check_temp(
        "LiveDeferredInvEarlierSibling",
        deferred_inv_tla,
        deferred_inv_cfg,
        &o1,
        Limits::default(),
    )
    .expect("LiveDeferredInvEarlierSibling w1 must report Inv violation");
    let r4 = check_temp(
        "LiveDeferredInvEarlierSibling",
        deferred_inv_tla,
        deferred_inv_cfg,
        &o4,
        Limits::default(),
    )
    .expect("LiveDeferredInvEarlierSibling w4 must report Inv violation");
    assert_eq!(
        r1.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_same_report("LiveDeferredInvEarlierSibling", &r1, &r4);

    // 6. Deadlock on a parent takes precedence over its stutter step-atom error.
    let deadlock_stutter_tla = r#"---- MODULE LiveDeadlockBeforeStutter ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..39
Next == x # 35 /\ x' = x
Spec == Init /\ [][Next]_x
Prop == <>[][x # 35 \/ (1 \div (x - 35) = 0)]_x
====
"#;
    let deadlock_stutter_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let r1 = check_temp(
        "LiveDeadlockBeforeStutter",
        deadlock_stutter_tla,
        deadlock_stutter_cfg,
        &o1,
        Limits::default(),
    )
    .expect("LiveDeadlockBeforeStutter w1 must report Deadlock");
    let r4 = check_temp(
        "LiveDeadlockBeforeStutter",
        deadlock_stutter_tla,
        deadlock_stutter_cfg,
        &o4,
        Limits::default(),
    )
    .expect("LiveDeadlockBeforeStutter w4 must report Deadlock");
    assert_eq!(r1.verdict, Verdict::Deadlock);
    assert_same_report("LiveDeadlockBeforeStutter", &r1, &r4);

    // 7. Earlier completed parent's tableau atom error still fires before a later parent's Inv.
    let earlier_parent_err_tla = r#"---- MODULE LiveEarlierParentErrBeforeLaterInv ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..39 /\ y = 0
Next ==
    \/ (y = 0 /\ y' = 1 /\ x' = x)
    \/ (y = 1 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Inv == ~(y = 1 /\ x = 35)
Prop == <>((y = 1 /\ x = 5) => (1 \div (x - 5) = 0))
====
"#;
    let earlier_parent_err_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    for o in [&o1, &o4] {
        let r = check_temp(
            "LiveEarlierParentErrBeforeLaterInv",
            earlier_parent_err_tla,
            earlier_parent_err_cfg,
            o,
            Limits::default(),
        )
        .unwrap();
        assert!(matches!(
            r.verdict,
            Verdict::LivenessError {
                error: warpspec_value::TlcError::Arithmetic(
                    warpspec_value::ArithmeticFault::DivisionByZero,
                    _
                ),
                ..
            }
        ));
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (46, 46, 40)
        );
        assert_eq!(
            r.trace.unwrap().json["trace"][0]["vars"],
            serde_json::json!({"x":5, "y":0})
        );
    }

    // 8a. Init ordering with tableau (`<>(...)`): TLC calls `TableauLiveChecker.addInitState`
    //     before initial-state invariants, so the tableau atom error fires first.
    let init_order_tla = r#"---- MODULE LiveInitAtomBeforeInv ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Inv == x # 0
Prop == <>(1 \div x = 0)
====
"#;
    let init_order_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    for (label, opts) in [("w1", &o1), ("w4", &o4)] {
        let r = check_temp(
            "LiveInitAtomBeforeInv",
            init_order_tla,
            init_order_cfg,
            opts,
            Limits::default(),
        )
        .expect("Init state tableau atom matches TLC second-pass error");
        assert_eq!(
            r.verdict,
            Verdict::InitTemporalError {
                atom: "Prop: state predicate 0".into(),
                error: warpspec_value::TlcError::Arithmetic(
                    warpspec_value::ArithmeticFault::DivisionByZero,
                    "The second argument of \\div is 0.".into()
                ),
                reported: Some(warpspec_interp::InitReported::Invariant("Inv".into())),
                totals: warpspec_interp::InitTotals::SoFar,
            },
            "{label}"
        );
        assert_eq!(
            (
                r.stats.generated,
                r.stats.distinct,
                r.stats.queue,
                r.stats.depth
            ),
            (1, 1, 1, 1),
            "{label}"
        );
    }

    // 8b. Init ordering WITHOUT tableau (`[]<>(...)`, source-state only): TLC's
    //     `LiveChecker.addInitState` evaluates no state atoms, so Init's invariant fires first.
    let init_source_only_tla = r#"---- MODULE LiveInitSourceAfterInv ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Inv == x # 0
Prop == []<>(1 \div x = 0)
====
"#;
    for (label, opts) in [("w1", &o1), ("w4", &o4)] {
        let r = check_temp(
            "LiveInitSourceAfterInv",
            init_source_only_tla,
            init_order_cfg,
            opts,
            Limits::default(),
        )
        .expect("Init source-only atom must not preempt Init invariant");
        assert_eq!(
            r.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{label}"
        );
    }

    // 9. Earlier kept sibling triggers a liveness state-atom error while a later pruned
    //    (CONSTRAINT) sibling of the same parent violates INVARIANT.
    let pruned_sib_tla = r#"---- MODULE LivePrunedSiblingInv ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..39 /\ y = 0
Next ==
    \/ (y = 0 /\ x = 35 /\ y' \in {1, 2} /\ x' = x)
    \/ (y = 0 /\ x # 35 /\ y' = 1 /\ x' = x)
    \/ (y # 0 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Bound == y < 2
Inv == ~(x = 35 /\ y = 2)
Prop == <>((x = 35 /\ y = 1) => (1 \div (x - 35) = 0))
====
"#;
    let pruned_sib_cfg = "SPECIFICATION Spec\nCONSTRAINT Bound\nINVARIANT Inv\nPROPERTY Prop\n";
    let r1 = check_temp(
        "LivePrunedSiblingInv",
        pruned_sib_tla,
        pruned_sib_cfg,
        &o1,
        Limits::default(),
    )
    .expect("LivePrunedSiblingInv w1 must report Inv violation");
    let r4 = check_temp(
        "LivePrunedSiblingInv",
        pruned_sib_tla,
        pruned_sib_cfg,
        &o4,
        Limits::default(),
    )
    .expect("LivePrunedSiblingInv w4 must report Inv violation");
    assert_eq!(
        r1.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_same_report("LivePrunedSiblingInv", &r1, &r4);

    // 10. VIEW + liveness: earlier sibling state-atom error vs later sibling invariant violation.
    let view_live_tla = r#"---- MODULE LiveViewEarlierSiblingInv ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next ==
    \/ (y = 0 /\ y' \in {1, 2} /\ x' = x)
    \/ (y # 0 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
V == <<x, y>>
Inv == y # 2
Prop == <>((y = 1) => (1 \div x = 0))
====
"#;
    let view_live_cfg = "SPECIFICATION Spec\nVIEW V\nINVARIANT Inv\nPROPERTY Prop\n";
    let rv = check_temp(
        "LiveViewEarlierSiblingInv",
        view_live_tla,
        view_live_cfg,
        &o1,
        Limits::default(),
    )
    .expect("LiveViewEarlierSiblingInv must report Inv violation");
    assert_eq!(
        rv.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
}

#[test]
fn source_only_liveness_atoms_evaluate_at_expansion_not_discovery() {
    // Verified against TLC (`tla2tools.jar`): `Prop` is `[]<>(...)` (source-state only, no
    // tableau), so TLC evaluates `Prop` on a state when that state is EXPANDED (after `Next`
    // and `Inv`), NOT when it is discovered. Evaluating at discovery would intern `"2001"`
    // before `"1001"` and flip `CHOOSE`, producing a false `Inv` violation (81/81 instead of
    // TLC's Pass 160 generated / 120 distinct).
    let live_intern_tla = r#"---- MODULE LiveIntern ----
EXTENDS Naturals, Sequences, TLC
VARIABLES id, phase, s
Init == id \in 0..39 /\ phase = 0 /\ s = ""
Next ==
    /\ UNCHANGED id
    /\ \/ phase = 0 /\ phase' = 1 /\ UNCHANGED s
       \/ phase = 1 /\ phase' = 2
          /\ s' = CHOOSE v \in {ToString(1000 + phase), ToString(2000 + phase)} : TRUE
       \/ phase = 2 /\ UNCHANGED <<phase, s>>
Inv == phase # 2 \/ s = ToString(999 + phase)
Prop == []<>(phase # 1 \/ Len(ToString(2000 + phase)) = 4)
====
"#;
    let live_intern_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";
    for workers in [1, 4] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check_temp(
            "LiveIntern",
            live_intern_tla,
            live_intern_cfg,
            &opts,
            Limits::default(),
        )
        .expect("LiveIntern must pass just like TLC");
        assert_eq!(r.verdict, Verdict::Passed, "workers={workers}");
        assert_eq!(r.stats.generated, 160, "workers={workers}");
        assert_eq!(r.stats.distinct, 120, "workers={workers}");
    }
}

/// The first parent's step error precedes later errors at either worker count
fn step_error_first(name: &str, tla: &str, cfg: &str) {
    for workers in [1, 4] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check_temp(name, tla, cfg, &opts, Limits::default()).unwrap();
        assert!(
            matches!(&r.verdict, Verdict::LivenessError { atom, error, .. } if atom.starts_with("StepProp") && error.class() == warpspec_value::FaultClass::Module && error.message() == r"The second argument of \div is 0."),
            "{name}: {:?}",
            r.verdict
        );
        assert_eq!((r.stats.generated, r.stats.distinct), (41, 41), "{name}");
        assert_eq!(
            r.trace.unwrap().json["trace"][0]["vars"],
            serde_json::json!({"x":0,"phase":0})
        );
    }
}

#[test]
fn ordered_liveness_preserves_cross_parent_step_vs_state_error_order() {
    // 1. Parent 0 step-atom `\div 0` takes precedence over parent 1 state-atom `% 0` across
    //    a wide level (>32 initial states), matching single-worker BFS and TLC.
    let cross_parent_tla = r#"---- MODULE LiveCrossParentStepVsState ----
EXTENDS Naturals
VARIABLES x, phase
vars == <<x, phase>>
Init == x \in 0..39 /\ phase = 0
Next ==
    \/ (phase = 0 /\ x' = x /\ phase' = 1)
    \/ (phase = 1 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
StepProp == []<><<phase = 0 /\ phase' = 1 /\ x = 0 /\ (1 \div x = 0)>>_vars
StateProp == []<>(phase = 1 /\ x = 1 => (1 % (x - 1) = 0))
====
"#;
    let cross_parent_cfg = "SPECIFICATION Spec\nPROPERTIES StepProp StateProp\n";
    step_error_first(
        "LiveCrossParentStepVsState",
        cross_parent_tla,
        cross_parent_cfg,
    );

    // 2. Within the same parent, TLC (`LiveCheck.addNextState`) evaluates `oos.checkAction`
    //    (`\div 0`) BEFORE `oos.checkState` (`% 0` on `phase = 1`, which is also source-only
    //    and not even evaluated until `(x = 0, phase = 1)` is expanded). Both w1 and w4 must
    //    report `\div 0` first, matching TLC (`tla2tools.jar`).
    let same_parent_tla = r#"---- MODULE LiveSameParentStepBeforeState ----
EXTENDS Naturals
VARIABLES x, phase
vars == <<x, phase>>
Init == x \in 0..39 /\ phase = 0
Next ==
    \/ (phase = 0 /\ x' = x /\ phase' = 1)
    \/ (phase = 1 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
StepProp == []<><<phase = 0 /\ phase' = 1 /\ x = 0 /\ (1 \div x = 0)>>_vars
StateProp == []<>(phase = 1 /\ x = 0 => (1 % x = 0))
====
"#;
    let same_parent_cfg = "SPECIFICATION Spec\nPROPERTIES StepProp StateProp\n";
    step_error_first(
        "LiveSameParentStepBeforeState",
        same_parent_tla,
        same_parent_cfg,
    );

    // the concrete duplicate has domain {2}, so the later StateProp error wins
    let seen_non_id_tla = r#"---- MODULE LiveSeenNonIdStepBeforeNextParentState ----
EXTENDS Naturals, TLC
VARIABLES id, f, phase
vars == <<id, f, phase>>
PreIntern == <<"2..2", "{2}">>
Init == id \in 0..39 /\ f = [i \in 2..2 |-> 0] /\ phase = 0
Next ==
    \/ (phase = 0 /\ id = 0 /\ id' = id /\ f' = (2 :> 0) /\ phase' = 0)
    \/ (phase = 0 /\ id > 0 /\ id' = id /\ f' = f /\ phase' = 1)
    \/ (phase = 1 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
StepProp == <>[][id # 0 \/ (ToString(DOMAIN f') = "2..2" /\ (1 \div id = 0))]_vars
StateProp == []<>(phase = 1 /\ id = 1 => (1 % (id - 1) = 0))
====
"#;
    let seen_non_id_cfg = "SPECIFICATION Spec\nPROPERTIES StepProp StateProp\n";
    for workers in [1, 4] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check_temp(
            "LiveSeenNonIdStepBeforeNextParentState",
            seen_non_id_tla,
            seen_non_id_cfg,
            &opts,
            Limits::default(),
        )
        .unwrap();
        assert_eq!(
            r.verdict,
            Verdict::LivenessError {
                atom: "StateProp: state predicate 0".into(),
                error: warpspec_value::TlcError::Arithmetic(
                    warpspec_value::ArithmeticFault::InvalidModulo,
                    "The second argument of % should be a positive number, but instead it \
                          is:\n0"
                        .into()
                ),
                stacked: true
            }
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (81, 79, 38)
        );
        let trace = r.trace.unwrap();
        let vars: Vec<_> = trace.json["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                (
                    row["vars"]["id"].as_i64().unwrap(),
                    row["vars"]["phase"].as_i64().unwrap(),
                )
            })
            .collect();
        assert_eq!(vars, [(1, 0), (1, 1)]);
    }

    // 4. Parent 0 step-atom `\div 0` takes precedence over parent 1's unsupported Next fault in
    //    the same wide level.
    let step_vs_fault_tla = r#"---- MODULE LiveStepBeforeLaterFault ----
EXTENDS Naturals
VARIABLES x, phase
vars == <<x, phase>>
Init == x \in 0..39 /\ phase = 0
Next ==
    \/ (phase = 0 /\ x = 1 /\ (CHOOSE s \in STRING : s = "a") = "a" /\ x' = x /\ phase' = 1)
    \/ (phase = 0 /\ x # 1 /\ x' = x /\ phase' = 1)
    \/ (phase = 1 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
StepProp == []<><<phase = 0 /\ phase' = 1 /\ x = 0 /\ (1 \div x = 0)>>_vars
====
"#;
    let step_vs_fault_cfg = "SPECIFICATION Spec\nPROPERTY StepProp\n";
    step_error_first(
        "LiveStepBeforeLaterFault",
        step_vs_fault_tla,
        step_vs_fault_cfg,
    );
}

#[test]
fn symmetry_incomparable_scalar_cycle_init_raises_eval_error() {
    let init_tla = r#"---- MODULE SymScalarCycleInit ----
EXTENDS TLC
CONSTANTS b_1, u, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> b_1)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> FALSE)
    \/ x = (p1 :> FALSE) @@ (p2 :> b_1) @@ (p3 :> u)
Next == UNCHANGED x
====
"#;
    let cfg = "CONSTANTS b_1 = b_1\n          u = u\n          p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    let r1 = check_temp("SymScalarCycleInit", init_tla, cfg, &o1, Limits::default())
        .expect("init eval error returns verdict");
    let r4 = check_temp("SymScalarCycleInit", init_tla, cfg, &o4, Limits::default())
        .expect("init eval error returns verdict");
    assert!(
        matches!(&r1.verdict, Verdict::InitError { message, .. } if message.contains("compare")),
        "expected InitError on scalar cycle (w1), got {:?}",
        r1.verdict
    );
    assert_eq!(r1.verdict, r4.verdict);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (0, 1));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (0, 1));
}

#[test]
fn symmetry_incomparable_scalar_cycle_parallel_raises_eval_error() {
    // >32 initial states so `workers = 4` enters `ParPool` and runs `worker_derived_key`
    let par_tla = r#"---- MODULE SymScalarCyclePar ----
EXTENDS Naturals, TLC
CONSTANTS b_1, u, p1, p2, p3
VARIABLES id, x
Sym == Permutations({p1, p2, p3})
Init == id \in 0..39 /\ x = 0
Next ==
    /\ id' = id
    /\ \/ x' = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> b_1)
       \/ x' = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> FALSE)
       \/ x' = (p1 :> FALSE) @@ (p2 :> b_1) @@ (p3 :> u)
====
"#;
    let cfg = "CONSTANTS b_1 = b_1\n          u = u\n          p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    let r1 = check_temp("SymScalarCyclePar", par_tla, cfg, &o1, Limits::default())
        .expect("next eval error returns verdict");
    let r4 = check_temp("SymScalarCyclePar", par_tla, cfg, &o4, Limits::default())
        .expect("next eval error returns verdict");
    assert!(
        matches!(
            &r1.verdict,
            Verdict::NextError {
                cause: warpspec_interp::NextCause::Eval,
                message,
                ..
            } if message.contains("compare")
        ),
        "expected NextError(Eval) on parallel scalar cycle (w1), got {:?}",
        r1.verdict
    );
    assert_eq!(r1.verdict, r4.verdict);
}

#[test]
fn symmetry_diff_len_function_cycle_passes_like_tlc() {
    // TLC compares function cardinality before domains (`FcnRcdValue.compareTo`), so this
    // orbit collapses cleanly with 4 generated / 1 distinct
    let init_tla = r#"---- MODULE SymFunCycleInit ----
EXTENDS Integers, TLC
CONSTANTS p1, p2, p3
VARIABLE x
F1 == (FALSE :> 1)
F2 == (0 :> 1 @@ 1 :> 1)
F3 == (-1 :> 1 @@ 2 :> 1)
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> F1) @@ (p2 :> F2) @@ (p3 :> F3)
    \/ x = (p1 :> F2) @@ (p2 :> F3) @@ (p3 :> F1)
    \/ x = (p1 :> F3) @@ (p2 :> F1) @@ (p3 :> F2)
Next == UNCHANGED x
====
"#;
    let cfg = "CONSTANTS p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    let r1 = check_temp("SymFunCycleInit", init_tla, cfg, &o1, Limits::default()).expect("w1");
    let r4 = check_temp("SymFunCycleInit", init_tla, cfg, &o4, Limits::default()).expect("w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (1, 4));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (1, 4));

    let par_tla = r#"---- MODULE SymFunCyclePar ----
EXTENDS Integers, TLC
CONSTANTS p1, p2, p3
VARIABLES id, x
F1 == (FALSE :> 1)
F2 == (0 :> 1 @@ 1 :> 1)
F3 == (-1 :> 1 @@ 2 :> 1)
Sym == Permutations({p1, p2, p3})
Init == id \in 0..39 /\ x = 0
Next ==
    /\ id' = id
    /\ \/ x' = (p1 :> F1) @@ (p2 :> F2) @@ (p3 :> F3)
       \/ x' = (p1 :> F2) @@ (p2 :> F3) @@ (p3 :> F1)
       \/ x' = (p1 :> F3) @@ (p2 :> F1) @@ (p3 :> F2)
====
"#;
    let r1 = check_temp("SymFunCyclePar", par_tla, cfg, &o1, Limits::default()).expect("par w1");
    let r4 = check_temp("SymFunCyclePar", par_tla, cfg, &o4, Limits::default()).expect("par w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!(r1.stats.distinct, 80);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (r4.stats.distinct, r4.stats.generated, r4.stats.depth)
    );
}

#[test]
fn symmetry_equal_len_incomparable_function_domain_raises_eval_error() {
    let init_tla = r#"---- MODULE SymFunEqLenInit ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
Init ==
    \/ x = (p1 :> (FALSE :> 1)) @@ (p2 :> (0 :> 1))
    \/ x = (p1 :> (0 :> 1)) @@ (p2 :> (FALSE :> 1))
Next == UNCHANGED x
====
"#;
    let cfg = "CONSTANTS p1 = p1\n          p2 = p2\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    let r1 = check_temp("SymFunEqLenInit", init_tla, cfg, &o1, Limits::default()).expect("w1");
    let r4 = check_temp("SymFunEqLenInit", init_tla, cfg, &o4, Limits::default()).expect("w4");
    assert!(
        matches!(&r1.verdict, Verdict::InitError { message, .. } if message.contains("compare")),
        "expected InitError on equal-sized incomparable domains (w1), got {:?}",
        r1.verdict
    );
    assert_eq!(r1.verdict, r4.verdict);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (0, 1));

    // TLC gives a tuple its source, which the permuted function keeps, so its second pass goes
    // past the error and counts 2 states where the tuple reads `y` (0 distinct, exit 75)
    let sourced_tla = r#"---- MODULE SymTupleSource ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLES y, x
Sym == Permutations({p1, p2})
Init ==
    /\ y = 1
    /\ \/ x = (p1 :> <<FALSE, y>>) @@ (p2 :> <<0, y>>)
       \/ x = (p1 :> <<0, y>>) @@ (p2 :> <<FALSE, y>>)
Next == UNCHANGED <<x, y>>
====
"#;
    let r = check_temp("SymTupleSource", sourced_tla, cfg, &o1, Limits::default()).expect("source");
    assert!(
        matches!(
            &r.verdict,
            Verdict::InitError { message, at: warpspec_interp::InitStep::State(warpspec_interp::StateCheck::Fingerprint, warpspec_interp::InitTotals::Replayed(2)) }
                if message.contains("compare")
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(r.stats.distinct, 0);

    let par_tla = r#"---- MODULE SymFunEqLenPar ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLES id, x
Sym == Permutations({p1, p2})
Init == id \in 0..39 /\ x = 0
Next ==
    /\ id' = id
    /\ \/ x' = (p1 :> (FALSE :> 1)) @@ (p2 :> (0 :> 1))
       \/ x' = (p1 :> (0 :> 1)) @@ (p2 :> (FALSE :> 1))
====
"#;
    let r1 = check_temp("SymFunEqLenPar", par_tla, cfg, &o1, Limits::default()).expect("par w1");
    let r4 = check_temp("SymFunEqLenPar", par_tla, cfg, &o4, Limits::default()).expect("par w4");
    assert!(
        matches!(
            &r1.verdict,
            Verdict::NextError {
                cause: warpspec_interp::NextCause::Eval,
                message,
                ..
            } if message.contains("compare")
        ),
        "expected NextError(Eval) on parallel equal-sized incomparable domains, got {:?}",
        r1.verdict
    );
    assert_eq!(r1.verdict, r4.verdict);
}

#[test]
fn symmetry_comparable_orbits_preserve_counts_and_representative() {
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    let int_tla = r#"---- MODULE SymCtrlInt ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> 1) @@ (p2 :> 2) @@ (p3 :> 3)
    \/ x = (p1 :> 2) @@ (p2 :> 3) @@ (p3 :> 1)
    \/ x = (p1 :> 3) @@ (p2 :> 1) @@ (p3 :> 2)
Next == UNCHANGED x
====
"#;
    let base_cfg = "CONSTANTS p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let r1 = check_temp("SymCtrlInt", int_tla, base_cfg, &o1, Limits::default()).expect("int w1");
    let r4 = check_temp("SymCtrlInt", int_tla, base_cfg, &o4, Limits::default()).expect("int w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (1, 4));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (1, 4));

    let model_tla = r#"---- MODULE SymCtrlModel ----
EXTENDS TLC
CONSTANTS a_1, a_2, a_3, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> a_1) @@ (p2 :> a_2) @@ (p3 :> a_3)
    \/ x = (p1 :> a_2) @@ (p2 :> a_3) @@ (p3 :> a_1)
    \/ x = (p1 :> a_3) @@ (p2 :> a_1) @@ (p3 :> a_2)
Next == UNCHANGED x
====
"#;
    let model_cfg = "CONSTANTS a_1 = a_1\n          a_2 = a_2\n          a_3 = a_3\n          p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let r1 =
        check_temp("SymCtrlModel", model_tla, model_cfg, &o1, Limits::default()).expect("model w1");
    let r4 =
        check_temp("SymCtrlModel", model_tla, model_cfg, &o4, Limits::default()).expect("model w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (1, 4));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (1, 4));

    let rec_tla = r#"---- MODULE SymCtrlRec ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> [k |-> 1, peer |-> p2]) @@ (p2 :> [k |-> 2, peer |-> p3]) @@ (p3 :> [k |-> 3, peer |-> p1])
    \/ x = (p1 :> [k |-> 3, peer |-> p2]) @@ (p2 :> [k |-> 1, peer |-> p3]) @@ (p3 :> [k |-> 2, peer |-> p1])
    \/ x = (p1 :> [k |-> 2, peer |-> p2]) @@ (p2 :> [k |-> 3, peer |-> p3]) @@ (p3 :> [k |-> 1, peer |-> p1])
Next == UNCHANGED x
====
"#;
    let r1 = check_temp("SymCtrlRec", rec_tla, base_cfg, &o1, Limits::default()).expect("rec w1");
    let r4 = check_temp("SymCtrlRec", rec_tla, base_cfg, &o4, Limits::default()).expect("rec w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (1, 4));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (1, 4));

    let par_ctrl_tla = r#"---- MODULE SymCtrlPar ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3
VARIABLES id, x
Sym == Permutations({p1, p2, p3})
Init == id \in 0..39 /\ x = [k |-> 0, peer |-> p1]
Next ==
    /\ id' = id
    /\ \/ x' = (p1 :> [k |-> 1, peer |-> p2]) @@ (p2 :> [k |-> 2, peer |-> p3]) @@ (p3 :> [k |-> 3, peer |-> p1])
       \/ x' = (p1 :> [k |-> 3, peer |-> p2]) @@ (p2 :> [k |-> 1, peer |-> p3]) @@ (p3 :> [k |-> 2, peer |-> p1])
       \/ x' = (p1 :> [k |-> 2, peer |-> p2]) @@ (p2 :> [k |-> 3, peer |-> p3]) @@ (p3 :> [k |-> 1, peer |-> p1])
====
"#;
    let r1 =
        check_temp("SymCtrlPar", par_ctrl_tla, base_cfg, &o1, Limits::default()).expect("par w1");
    let r4 =
        check_temp("SymCtrlPar", par_ctrl_tla, base_cfg, &o4, Limits::default()).expect("par w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!(r1.stats.distinct, 80);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (r4.stats.distinct, r4.stats.generated, r4.stats.depth)
    );
}

#[test]
fn view_with_symmetry_matches_tlc_semantics_serial_and_parallel() {
    let o1 = Options {
        workers: 1,
        ..Options::default()
    };
    let o4 = Options {
        workers: 4,
        ..Options::default()
    };

    // 1. Asymmetric VIEW on one orbit: TLC evaluates VIEW(min_orbit(s)) -> 1 distinct, 3 generated
    let asym1 = r#"---- MODULE ViewSymAsym1 ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLE x
Sym == Permutations({s1, s2})
V == IF x = s1 THEN 1 ELSE 2
Init == x \in {s1, s2}
Next == UNCHANGED x
====
"#;
    let cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let r1 = check_temp("ViewSymAsym1", asym1, cfg, &o1, Limits::default()).expect("asym1 w1");
    let r4 = check_temp("ViewSymAsym1", asym1, cfg, &o4, Limits::default()).expect("asym1 w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (1, 3));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (1, 3));

    // 2. Discriminating VIEW(min_orbit(s)) vs min_orbit(VIEW(s)) in a single tuple variable
    // (independent of SANY's Hashtable variable order):
    // <<s1, s2>> -> min_orbit <<s1, s2>> -> V = s2; <<s2, s2>> -> min_orbit <<s1, s1>> -> V = s1
    let asym2 = r#"---- MODULE ViewSymAsym2 ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLE st
Sym == Permutations({s1, s2})
V == st[2]
Init == st = <<s1, s2>> \/ st = <<s2, s2>>
Next == UNCHANGED st
====
"#;
    let r1 = check_temp("ViewSymAsym2", asym2, cfg, &o1, Limits::default()).expect("asym2 w1");
    let r4 = check_temp("ViewSymAsym2", asym2, cfg, &o4, Limits::default()).expect("asym2 w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (2, 4));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (2, 4));

    // dropping one of two moving variables can expose the choice of representative
    let multi_var_view = r#"---- MODULE ViewSymMultiVar ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLES b, a
Sym == Permutations({s1, s2})
V == a
Init == (b = s1 /\ a = s2) \/ (b = s2 /\ a = s2)
Next == UNCHANGED <<b, a>>
====
"#;
    let complete = multi_var_view.replace("V == a", "V == <<b, a>>");
    for options in [&o1, &o4] {
        let result = check_temp(
            "ViewSymMultiVar",
            &complete,
            cfg,
            options,
            Limits::default(),
        )
        .expect("the projection keeps both moving variables");
        assert_eq!(result.verdict, Verdict::Passed);
        assert_eq!((result.stats.distinct, result.stats.generated), (2, 4));
    }
    let rm1 = check_temp(
        "ViewSymMultiVar",
        multi_var_view,
        cfg,
        &o1,
        Limits::default(),
    );
    let rm4 = check_temp(
        "ViewSymMultiVar",
        multi_var_view,
        cfg,
        &o4,
        Limits::default(),
    );
    assert!(
        matches!(&rm1, Err(Stop::Unsupported(m)) if m.contains("SANY's internal variable order")),
        "expected Unsupported for multi-variable VIEW+SYMMETRY, got {rm1:?}"
    );
    assert!(matches!(&rm4, Err(Stop::Unsupported(_))));

    // 2c. Multi-moving-variable state where another SANY variable order chooses a running
    // `best` that forces an incomparable pair (b_1 vs FALSE) -> refused rather than passing
    let multi_incomp = r#"---- MODULE ViewSymMultiIncomp ----
EXTENDS TLC
CONSTANTS u, b_1, p1, p2, p3, p4
VARIABLES y, x, z
G == (p1 :> p4) @@ (p2 :> p3) @@ (p3 :> p1) @@ (p4 :> p2)
Sym == Permutations({p1, p2, p3, p4})
V == z
Init ==
    /\ y = (p1 :> u) @@ (p2 :> b_1) @@ (p3 :> FALSE) @@ (p4 :> b_1)
    /\ x = (p1 :> TRUE) @@ (p2 :> TRUE) @@ (p3 :> FALSE) @@ (p4 :> FALSE)
    /\ z = FALSE
Next == UNCHANGED <<x, y, z>>
====
"#;
    let multi_incomp_cfg = "CONSTANTS u = u\n          b_1 = b_1\n          p1 = p1\n          p2 = p2\n          p3 = p3\n          p4 = p4\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let rmi = check_temp(
        "ViewSymMultiIncomp",
        multi_incomp,
        multi_incomp_cfg,
        &o1,
        Limits::default(),
    );
    assert!(
        matches!(&rmi, Err(Stop::Unsupported(m)) if m.contains("another variable or permutation order") || m.contains("SANY's internal variable order")),
        "expected Unsupported when another SANY variable order exposes an incomparable pair, got {rmi:?}"
    );

    // 2d. Single moving variable with mixed incomparable cycle under 3-cycle SYMMETRY:
    // whether running-min hits (a_1 vs 1) depends on permutation order -> must either raise
    // Eval error or refuse cleanly, never silently exit 0
    let single_cycle_tla = r#"---- MODULE SymSingleCycle3 ----
EXTENDS Integers, TLC
CONSTANTS a_1, u, p1, p2, p3
VARIABLE x
G == (p1 :> p2) @@ (p2 :> p3) @@ (p3 :> p1)
G2 == (p1 :> p3) @@ (p2 :> p1) @@ (p3 :> p2)
Sym == Permutations({p1, p2, p3})
Init == x = (p1 :> a_1) @@ (p2 :> u) @@ (p3 :> 1)
Next == UNCHANGED x
====
"#;
    let single_cycle_cfg = "CONSTANTS a_1 = a_1\n          u = u\n          p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let rsc = check_temp(
        "SymSingleCycle3",
        single_cycle_tla,
        single_cycle_cfg,
        &o1,
        Limits::default(),
    );
    assert!(
        matches!(
            &rsc,
            Ok(r) if matches!(&r.verdict, Verdict::InitError { .. })
        ) || matches!(&rsc, Err(Stop::Unsupported(_))),
        "must raise InitError or refuse on incomparable 3-cycle, never pass: {rsc:?}"
    );

    // 3. TLCGet("level") inside VIEW with SYMMETRY:
    // When min_orbit != s, TLC constructs `new TLCStateMut(minvals)` whose level is 1.
    // When min_orbit == s, TLC passes `this`, keeping `level`.
    let lvl_both = r#"---- MODULE ViewSymLevelBoth ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, step
Sym == Permutations({s1, s2})
V == <<x, TLCGet("level")>>
Init == step = 0 /\ x = s1
Next ==
    \/ (step = 0 /\ step' = 1 /\ x' = s2)
    \/ (step = 0 /\ step' = 1 /\ x' = s1)
    \/ (step = 1 /\ step' = 2 /\ x' = s2)
====
"#;
    let r1 = check_temp("ViewSymLevelBoth", lvl_both, cfg, &o1, Limits::default()).expect("lvl w1");
    let r4 = check_temp("ViewSymLevelBoth", lvl_both, cfg, &o4, Limits::default()).expect("lvl w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!((r1.stats.distinct, r1.stats.generated), (2, 4));
    assert_eq!((r4.stats.distinct, r4.stats.generated), (2, 4));

    // 3b. TLCExt!Trace inside VIEW with SYMMETRY: fresh level-1 representative has singleton Trace
    let trace_tla = r#"---- MODULE ViewSymTrace ----
EXTENDS Sequences, TLC, TLCExt
CONSTANTS s1, s2
VARIABLE x
Sym == Permutations({s1, s2})
V == Len(Trace)
Init == x = s1
Next == x = s1 /\ x' = s2
====
"#;
    let rt = check_temp("ViewSymTrace", trace_tla, cfg, &o1, Limits::default()).expect("trace");
    assert_eq!(rt.verdict, Verdict::Passed);
    assert_eq!((rt.stats.distinct, rt.stats.generated), (1, 2));

    // 3c. Lazy filter beside a permuted variable under VIEW + SYMMETRY -> refused rather than
    // eagerly marking the filter listed
    let filter_tla = r#"---- MODULE ViewSymFilter ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES a, b
Sym == Permutations({s1, s2})
V == a
Init == a = s1 /\ b = {t \in ((1..2) \X (1..2)) : t[1] = 2}
Next == UNCHANGED <<a, b>>
Inv == ~(<<1, "a">> \in b)
====
"#;
    let filter_cfg = format!("{cfg}INVARIANT Inv\n");
    let rf = check_temp(
        "ViewSymFilter",
        filter_tla,
        &filter_cfg,
        &o1,
        Limits::default(),
    );
    assert!(
        matches!(&rf, Err(Stop::Unsupported(m)) if m.contains("lazy filter")),
        "expected Unsupported for lazy filter beside permuted variable under VIEW+SYMMETRY, got {rf:?}"
    );

    // 4. CONSTRAINT + ACTION_CONSTRAINT under VIEW + SYMMETRY -> 3 distinct, 8 generated, depth 3
    let con_tla = r#"---- MODULE ViewSymConstraint ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, y
Sym == Permutations({s1, s2})
V == y
C == x = s1
AC == x /= x' \/ y < 2
Init == x \in {s1, s2} /\ y = 0
Next == y < 3 /\ x' \in {s1, s2} /\ y' = y + 1
====
"#;
    let con_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nCONSTRAINT C\nACTION_CONSTRAINT AC\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let r1 = check_temp(
        "ViewSymConstraint",
        con_tla,
        con_cfg,
        &o1,
        Limits::default(),
    )
    .expect("con w1");
    let r4 = check_temp(
        "ViewSymConstraint",
        con_tla,
        con_cfg,
        &o4,
        Limits::default(),
    )
    .expect("con w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (3, 8, 3)
    );
    assert_eq!(
        (r4.stats.distinct, r4.stats.generated, r4.stats.depth),
        (3, 8, 3)
    );

    // 5. Liveness under VIEW + SYMMETRY:
    // neither a passing nor a failing property can use the projected orbit graph
    let live_tla = r#"---- MODULE ViewSymLive ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, step
Sym == Permutations({s1, s2})
V == <<x, step>>
Init == x = s1 /\ step = 0
Next == (step = 0 /\ x' = s2 /\ step' = 1)
     \/ (step = 1 /\ x' = s2 /\ step' = 2)
     \/ (step = 2 /\ x' = s1 /\ step' = 1)
Spec == Init /\ [][Next]_<<x, step>> /\ WF_<<x, step>>(Next)
PropPass == <>[](step \in {1, 2})
PropFail == <>(step = 3)
====
"#;
    let live_pass_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nSPECIFICATION Spec\nPROPERTIES PropPass\n";
    let live_fail_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nSPECIFICATION Spec\nPROPERTIES PropFail\n";
    for cfg in [live_pass_cfg, live_fail_cfg] {
        assert!(matches!(
            check_temp("ViewSymLive", live_tla, cfg, &o1, Limits::default()),
            Err(Stop::Unsupported(_))
        ));
    }

    // 5b. Asymmetric Next where TLC's VIEW+SYMMETRY graph aliases (s2, 0) to (s1, 0) and passes:
    let f5_tla = r#"---- MODULE ViewSymLiveAlias ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, phase
Sym == Permutations({s1, s2})
V == <<x, phase>>
Init == x = s1 /\ phase = 0
Next == (x = s1 /\ phase = 0 /\ x' = s2 /\ phase' = 0)
     \/ (x = s2 /\ phase = 0 /\ x' = s2 /\ phase' = 1)
     \/ (phase = 1 /\ UNCHANGED <<x, phase>>)
Spec == Init /\ [][Next]_<<x, phase>> /\ WF_<<x, phase>>(Next)
Prop == <>[](phase = 0)
====
"#;
    let f5_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nSPECIFICATION Spec\nPROPERTIES Prop\n";
    assert!(matches!(
        check_temp("ViewSymLiveAlias", f5_tla, f5_cfg, &o1, Limits::default()),
        Err(Stop::Unsupported(_))
    ));

    // 6. Parallel >32 initial states under VIEW + SYMMETRY (single moving tuple variable `st`)
    let par_tla = r#"---- MODULE ViewSymPar ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES id, st
Sym == Permutations({s1, s2})
V == <<id, st[2]>>
Init == id \in 0..39 /\ st = <<s1, s2>>
Next ==
    /\ id' = id
    /\ \/ st' = <<s2, s1>>
       \/ st' = <<s2, s2>>
====
"#;
    let r1 = check_temp("ViewSymPar", par_tla, cfg, &o1, Limits::default()).expect("par w1");
    let r4 = check_temp("ViewSymPar", par_tla, cfg, &o4, Limits::default()).expect("par w4");
    assert_eq!(r1.verdict, Verdict::Passed);
    assert_eq!(r4.verdict, Verdict::Passed);
    assert_eq!(r1.stats.distinct, 80);
    assert_eq!(
        (r1.stats.distinct, r1.stats.generated, r1.stats.depth),
        (r4.stats.distinct, r4.stats.generated, r4.stats.depth)
    );
}

#[test]
fn constant_views_are_refused_unless_they_read_checker_state() {
    // TLC: "Error: The view function V cannot be a constant." PrintT is a constant-level
    // operator whose effect does not lift the view to state level
    let r = check_temp(
        "ViewPrint",
        r#"---- MODULE ViewPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
V == PrintT(1)
====
"#,
        "INIT Init\nNEXT Next\nVIEW V\n",
        &Options::default(),
        Limits::default(),
    );
    match r {
        Err(Stop::Startup { stop, prints, .. }) => {
            assert!(
                matches!(&*stop, Stop::Config(m) if m.message.contains("view function V cannot be a constant")),
                "{stop:?}"
            );
            assert_eq!(prints, vec![vec!["1".to_owned()]]);
        }
        other => {
            panic!("expected the constant VIEW config error with startup print, got {other:?}")
        }
    }

    // TLC checks a view reading TLCGet("level"): 3 generated, 3 distinct, depth 3
    let r = check_temp(
        "ViewLevel",
        r#"---- MODULE ViewLevel ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
V == TLCGet("level")
====
"#,
        "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("a view reading the level checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3, 3, 3)
    );
}

#[test]
fn is_injective_over_a_long_tuple_stops_at_the_deadline() {
    let run = |inv: &str| {
        let start = std::time::Instant::now();
        let r = check_temp(
            "IsInjLong",
            &format!(
                "---- MODULE IsInjLong ----\nEXTENDS Naturals, Functions\nVARIABLE x\n\
                 Init == x = [i \\in 1..100000 |-> i]\nNext == x' = x\nInv == {inv}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            &Options::default(),
            Limits {
                max_elapsed: Some(Duration::from_secs(3)),
                ..Limits::default()
            },
        );
        (r, start.elapsed())
    };
    // the same search with a trivial invariant fits inside the deadline, so the deadline
    // below can only fall inside IsInjective's own loop
    let (r, _) = run("TRUE");
    let r = r.expect("the tuple builds in time");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    // every pair of 100000 values is 5e9 comparisons, far past the deadline without it
    let (r, elapsed) = run("IsInjective(x)");
    assert!(matches!(r, Err(Stop::Limit(_))), "{r:?}");
    assert!(
        elapsed < Duration::from_secs(10),
        "a 3 s budget stopped after {elapsed:?}"
    );
}

#[test]
fn chained_cdot_matches_tlc_counts_and_deadlock() {
    // 1. Exact `cdot/ChainedCdots` model: matches TLC (`-Dtlc2.tool.impl.Tool.cdot=true -workers 1`)
    //    on deadlock at depth 2 with 9 generated, 4 distinct, 2 left on queue, trace len 2
    let tla = r#"---- MODULE ChainedCdots ----
EXTENDS Naturals, TLC
ASSUME TLCSet(0, 0)
VARIABLE x
Init == x = 0
A(S) == \E n \in S : x' = x + n /\ TLCSet(0, TLCGet(0) + x')
Next == x = 0 /\ A({1, 2}) \cdot A({3, 4}) \cdot A({5})
Spec == Init /\ [][Next]_x
PostCondition == TLCSet(42, TLCGet("generated")) /\ TLCGet(0) = 63
====
"#;
    let cfg = "SPECIFICATION Spec\nPOSTCONDITION PostCondition\n";
    let r = check_temp(
        "ChainedCdots",
        tla,
        cfg,
        &Options::default(),
        Limits::default(),
    )
    .expect("chained cdot checks without refusal");
    assert_eq!(r.verdict, Verdict::Deadlock);
    assert_eq!(
        (
            r.stats.generated,
            r.stats.distinct,
            r.stats.queue,
            r.stats.depth
        ),
        (9, 4, 2, 2)
    );
    let trace = r.trace.expect("deadlock trace");
    let states = trace.json["trace"].as_array().expect("trace array");
    assert_eq!(states.len(), 2);

    // 2. When the left operand of `\cdot` produces intermediate states but the right operand
    //    produces none, TLC's `Worker.incrementStatesGenerated(sz)` advances `statesGenerated`
    //    past `preNext`, so TLC reports no deadlock (confirmed with tla2tools.jar: 15 generated,
    //    3 distinct, depth 2, exit 0)
    let no_deadlock = r#"---- MODULE CdotIntermediateNoDeadlock ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x' \in {x + 1, x + 2}
B == x' \in {x + 10, x + 20}
C == x < 15 /\ x' = x + 100
Next == A \cdot B \cdot C
====
"#;
    let r2 = check_temp(
        "CdotIntermediateNoDeadlock",
        no_deadlock,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("intermediate-only cdot matches TLC");
    assert_eq!(r2.verdict, Verdict::Passed);
    assert_eq!(
        (r2.stats.generated, r2.stats.distinct, r2.stats.depth),
        (15, 3, 2)
    );

    // 3. Right-nested `A \cdot (B \cdot C)`: TLC evaluates the right operand through an
    //    anonymous `INextStateFunctor` whose `incrementStatesGenerated` is a no-op, so only
    //    `A`'s intermediate states (2) count toward generated, not `B`'s (confirmed with
    //    tla2tools.jar: 7 generated, 5 distinct, depth 2, exit 0)
    let right_nested = r#"---- MODULE RightNestedCdot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x' \in {x + 1, x + 2}
B == x' \in {x + 10, x + 20}
C == x' = x + 100
Next == x = 0 /\ (A \cdot (B \cdot C))
====
"#;
    let r3 = check_temp(
        "RightNestedCdot",
        right_nested,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("right-nested cdot matches TLC");
    assert_eq!(r3.verdict, Verdict::Passed);
    assert_eq!(
        (r3.stats.generated, r3.stats.distinct, r3.stats.depth),
        (7, 5, 2)
    );
}

#[test]
fn tlcget_spec_config_sched_and_jvm_properties() {
    // 1. TLCGet("spec") exposes init/action name & location without `coverage` when coverage
    //    is disabled, matching TLC's `TLCGetSet.init2Value`/`action2Value`
    let spec_ok = r#"---- MODULE SpecMetaOk ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
ASSUME \E r \in TLCGet("spec").inits : r.name = "Init" /\ "coverage" \notin DOMAIN r
ASSUME \E r \in TLCGet("spec").actions : r.name = "Next" /\ "coverage" \notin DOMAIN r
====
"#;
    let r = check_temp(
        "SpecMetaOk",
        spec_ok,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("TLCGet(\"spec\") checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (2, 2));

    // Labeled `Next` (which TLC unwraps and may split), non-empty invariants (which TLC may
    // drop if constant TRUE), and non-empty constraints (which TLC locates on the full OpDefNode)
    // must be refused rather than return divergent metadata
    let spec_labeled = r#"---- MODULE SpecLabeled ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == L :: (x' = 1 \/ x' = 2)
ASSUME Cardinality(TLCGet("spec").actions) = 2
====
"#;
    let r = check_temp(
        "SpecLabeled",
        spec_labeled,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");

    let spec_const_inv = r#"---- MODULE SpecConstInv ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Always == TRUE
ASSUME TLCGet("spec").invariants = {}
====
"#;
    let r = check_temp(
        "SpecConstInv",
        spec_const_inv,
        "INIT Init\nNEXT Next\nINVARIANT Always\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(
        matches!(
            &r,
            Err(Stop::Startup { stop, warned, .. })
                if matches!(&**stop, Stop::Unsupported(_)) && warned == &["Always"]
        ),
        "{r:?}"
    );

    let spec_constraint = r#"---- MODULE SpecConstraint ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
C == x = 0
ASSUME TLCGet("spec").constraints # {}
====
"#;
    let r = check_temp(
        "SpecConstraint",
        spec_constraint,
        "INIT Init\nNEXT Next\nCONSTRAINT C\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");

    // 2. TLCGet("config").sched fails evaluation in BFS mode (nonexistent field), not refusal
    let cfg_sched = r#"---- MODULE CfgSchedBfs ----
EXTENDS TLC
VARIABLE x
ASSUME TLCGet("config").sched = "random"
Init == x = 0
Next == UNCHANGED x
====
"#;
    let r = check_temp(
        "CfgSchedBfs",
        cfg_sched,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("TLCGet(\"config\").sched evaluates to assumption error in BFS");
    assert!(
        matches!(r.verdict, Verdict::Assumption { ref message, .. } if message.contains("sched")),
        "{:?}",
        r.verdict
    );

    // 3. TLCGet("-D...") returns the bare key when unset, the configured value when set, and
    //    refuses JVM-owned properties
    let prop_unset = r#"---- MODULE PropUnset ----
EXTENDS TLC
VARIABLE x
ASSUME TLCGet("-DCustomProp") = "-DCustomProp"
Init == x = 0
Next == UNCHANGED x
====
"#;
    let r = check_temp(
        "PropUnset",
        prop_unset,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("unset -D key matches TLC");
    assert_eq!(r.verdict, Verdict::Passed);

    let prop_set = r#"---- MODULE PropSet ----
EXTENDS TLC
VARIABLE x
ASSUME TLCGet("-DCustomProp") = "hello"
Init == x = 0
Next == UNCHANGED x
====
"#;
    let jvm = warpspec_interp::JvmProperties::from_parts(
        warpspec_interp::JvmProfile::Native,
        std::collections::BTreeMap::from([("CustomProp".to_string(), "hello".to_string())]),
    );
    let r = check_temp(
        "PropSet",
        prop_set,
        "INIT Init\nNEXT Next\n",
        &Options {
            jvm,
            ..Options::default()
        },
        Limits::default(),
    )
    .expect("set -D key matches TLC");
    assert_eq!(r.verdict, Verdict::Passed);

    let prop_jvm = r#"---- MODULE PropJvm ----
EXTENDS TLC
VARIABLE x
ASSUME TLCGet("-Djava.version") # ""
Init == x = 0
Next == UNCHANGED x
====
"#;
    let r = check_temp(
        "PropJvm",
        prop_jvm,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    );
    assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");
}

#[test]
fn unseeded_random_subset_in_next_explores_and_recovers_trace() {
    // RandomSubset(2, {1, 2, 3}) always draws 2 distinct elements, so from s = {} every
    // draw reaches a 1-element set at depth 2 and a 2-element set at depth 3 regardless of seed
    let tla = r#"---- MODULE RandSubsetNext ----
EXTENDS Naturals, FiniteSets, Randomization
VARIABLE s
Init == s = {}
Next == \E e \in RandomSubset(2, {1, 2, 3}) : s' = s \cup {e}
Inv == Cardinality(s) < 2
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r = check_temp(
        "RandSubsetNext",
        tla,
        cfg,
        &Options::default(),
        Limits::default(),
    )
    .expect("unseeded RandomSubset in Next runs without refusal");
    assert!(
        matches!(r.verdict, Verdict::Violated { ref invariant } if invariant == "Inv"),
        "{:?}",
        r.verdict
    );
    let trace = r.trace.expect("violation trace");
    let states = trace.json["trace"].as_array().expect("trace array");
    assert_eq!(states.len(), 3, "trace must recover 3 states: {states:?}");

    // seeded run still refuses because TLC's Java Random PRNG sequence is not reproduced
    let seeded = check_temp(
        "RandSubsetNext",
        tla,
        cfg,
        &Options {
            seed: Some(7),
            ..Options::default()
        },
        Limits::default(),
    );
    assert!(matches!(seeded, Err(Stop::Unsupported(_))), "{seeded:?}");

    // Random draws inside an invariant checked on an earlier successor must not perturb Next's
    // replayable RNG stream when recovering a trace for a later branch
    let inv_draws_tla = r#"---- MODULE RandInvAndNext ----
EXTENDS Naturals, Randomization
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 0 /\ x' \in RandomSubset(1, {2, 3, 4, 5, 6, 7, 8, 9}))
Inv == (x = 1 /\ RandomSubset(3, {10, 20, 30, 40, 50, 60}) # {}) \/ x < 2
====
"#;
    let inv_draws_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for run_idx in 0..8 {
        let r = check_temp(
            "RandInvAndNext",
            inv_draws_tla,
            inv_draws_cfg,
            &Options::default(),
            Limits::default(),
        )
        .unwrap_or_else(|e| panic!("run {run_idx} failed trace recovery: {e:?}"));
        assert!(
            matches!(r.verdict, Verdict::Violated { ref invariant } if invariant == "Inv"),
            "run {run_idx}: {:?}",
            r.verdict
        );
        let trace = r.trace.expect("violation trace");
        let states = trace.json["trace"].as_array().expect("trace array");
        assert_eq!(states.len(), 2, "run {run_idx}: {states:?}");
    }
}

#[test]
fn instance_inheriting_tlcext_trace_evaluates_in_search() {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_parity_inst_trace_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    std::fs::write(
        dir.join("Base.tla"),
        "---- MODULE Base ----\nEXTENDS Naturals, TLCExt\n====\n",
    )
    .unwrap();
    let root = dir.join("Root.tla");
    let cfg = dir.join("Root.cfg");
    std::fs::write(
        &root,
        r#"---- MODULE Root ----
EXTENDS Naturals, Sequences
B == INSTANCE Base
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Len(B!Trace) < 3
====
"#,
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let r = check(&root, &cfg, &Options::default(), Limits::default())
        .expect("instantiated TLCExt!Trace evaluates in search");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let trace = r.trace.expect("trace");
    let states = trace.json["trace"].as_array().expect("trace array");
    assert_eq!(states.len(), 3);
}

#[test]
fn axiom_is_skipped_during_assumption_checks() {
    let tla = r#"---- MODULE AxiomSkipped ----
EXTENDS Naturals
VARIABLE x
AXIOM Unbounded == \A f : f = f
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
"#;
    let r = check_temp(
        "AxiomSkipped",
        tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("AXIOM is skipped matching TLC");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3, 3, 3)
    );
}

#[test]
fn enabled_in_partial_init_reads_assigned_and_rejects_unassigned() {
    // Reading a variable Init already assigned succeeds inside ENABLED
    let ok_tla = r#"---- MODULE EnabledInitAssigned ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 1 /\ ENABLED (x' = x + 1 /\ UNCHANGED y) /\ y = 0
Next == UNCHANGED <<x, y>>
====
"#;
    // y is not assigned yet when ENABLED evaluates UNCHANGED y, so TLC raises an error
    let r = check_temp(
        "EnabledInitAssigned",
        ok_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(r.verdict, Verdict::InitError { .. }),
        "expected InitError when UNCHANGED reads unassigned y in Init, got {:?}",
        r.verdict
    );

    let pass_tla = r#"---- MODULE EnabledInitPass ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 1 /\ ENABLED (x' = x + 1) /\ y = 2
Next == UNCHANGED <<x, y>>
====
"#;
    let r = check_temp(
        "EnabledInitPass",
        pass_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
}

#[test]
fn property_init_quantifier_and_enabled_and_standard_op_match_tlc() {
    // State-level \A whose domain fails with a TLCRuntimeException (CASE with no true arm)
    // is kept whole by SpecProcessor.processConfigProps and fails on the initial state
    let quant_tla = r#"---- MODULE PropQuantCase ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Prop == \A k \in {CASE FALSE -> x} : k = 0
====
"#;
    let r = check_temp(
        "PropQuantCase",
        quant_tla,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(r.verdict, Verdict::InitPropertyError { .. }),
        "expected InitPropertyError, got {:?}",
        r.verdict
    );

    // State-level ENABLED used directly as PROPERTY is checked on the initial states
    let enabled_tla = r#"---- MODULE PropEnabledInit ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Prop == ENABLED (x' = x + 1)
====
"#;
    let r = check_temp(
        "PropEnabledInit",
        enabled_tla,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));

    // Standard-module Java operator applied directly as a state-level PROPERTY
    let std_tla = r#"---- MODULE PropStdOp ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = {1}
Next == UNCHANGED x
Prop == IsFiniteSet(x)
====
"#;
    let r = check_temp(
        "PropStdOp",
        std_tla,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
}

#[test]
fn liveness_init_atom_error_follows_tlc_second_pass() {
    // Pass 1 fails in addInitState on the sole initial state; Pass 2 skips addInitState on
    // the seen state, Inv passes -> InitTemporalError (TLC exit 255)
    let pass2_clean = r#"---- MODULE LiveInitClean ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
Prop == <>(Head(<<>>) = x)
====
"#;
    let r = check_temp(
        "LiveInitClean",
        pass2_clean,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(r.verdict, Verdict::InitTemporalError { reported: None, .. }),
        "expected InitTemporalError without reported violation, got {:?}",
        r.verdict
    );

    // Pass 2 hits a failing invariant on the already-seen initial state -> InvariantError (exit 75)
    let pass2_inv_err = r#"---- MODULE LiveInitInvErr ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == <<1>>[x] = 1
Prop == <>(Head(<<>>) = x)
====
"#;
    let r = check_temp(
        "LiveInitInvErr",
        pass2_inv_err,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(
            r.verdict,
            Verdict::InvariantError {
                ref invariant,
                at: warpspec_interp::InvariantErrorAt::Initial(_),
                ..
            } if invariant == "Inv"
        ),
        "expected initial InvariantError from Pass 2, got {:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.queue),
        (1, 1, 1)
    );

    // Pass 2 skips seen state 1 and hits the atom error on unseen state 2 -> InitPropertyError
    // (exit 75, 2 distinct, 2 queue; Module error stops Pass 2 immediately at generated = 2)
    let pass2_second_state = r#"---- MODULE LiveInitSecondState ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x \in {0, 1, 2}
Next == UNCHANGED x
Inv == TRUE
Prop == <>(Head(<<>>) = x)
====
"#;
    let r = check_temp(
        "LiveInitSecondState",
        pass2_second_state,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(
            r.verdict,
            Verdict::InitPropertyError {
                totals: warpspec_interp::InitTotals::SoFar,
                ..
            }
        ),
        "expected InitPropertyError with SoFar, got {:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.queue),
        (2, 2, 2)
    );

    // Duplicate initial states: Pass 2 generates both copies and skips liveness checks on
    // the seen state -> TLC reports 2 generated, 1 distinct, 1 queue
    let pass2_dups = r#"---- MODULE LiveInitDups ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0 \/ x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == <>(Head(<<>>) = x)
====
"#;
    let r = check_temp(
        "LiveInitDups",
        pass2_dups,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(r.verdict, Verdict::InitTemporalError { reported: None, .. }),
        "expected InitTemporalError on duplicate Init states, got {:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.queue),
        (1, 2, 1)
    );

    // Duplicate + CONSTRAINT-pruned initial states: Pass 2 counts every emitted initial
    // state -> TLC reports 3 generated, 1 distinct, 1 queue
    let pass2_pruned = r#"---- MODULE LiveInitPruned ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0 \/ x = 1 \/ x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
C == x = 0
Prop == <>(Head(<<>>) = x)
====
"#;
    let r = check_temp(
        "LiveInitPruned",
        pass2_pruned,
        "SPECIFICATION Spec\nCONSTRAINT C\nPROPERTY Prop\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(r.verdict, Verdict::InitTemporalError { reported: None, .. }),
        "expected InitTemporalError on pruned Init states, got {:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.queue),
        (1, 3, 1)
    );
}

/// A temporal atom divides by zero on the first initial state. TLC reports it, then computes
/// Init again and prints again: Init, the CONSTRAINT and the invariants run on every state, a
/// tableau atom on each new one alone, and a register keeps what the first pass wrote. The
/// second pass's own error, where it meets one, follows its prints
#[test]
fn liveness_init_atom_error_prints_both_passes_over_init() {
    let model = |name: &str, assume: &str, init: &str, inv: &str, prop: &str, c: &str| {
        format!(
            r"---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME {assume}
Init == {init}
Next == x' = x
Inv == {inv}
Prop == <>({prop})
C == {c}
====
"
        )
    };
    let div = r"(1 \div x) = 0";
    let init = r"x \in 0..2 /\ PrintT(100 + x)";
    let atom_error = |v: &Verdict| matches!(v, Verdict::InitTemporalError { reported: None, .. });
    for (name, tla, verdict, counts, first, second) in [
        (
            "InitAgain",
            model("InitAgain", "TRUE", init, "TRUE", div, "TRUE"),
            &atom_error as &dyn Fn(&Verdict) -> bool,
            (3, 3, 3),
            &["100"][..],
            &["100", "101", "102"][..],
        ),
        (
            "InitAgainInv",
            model("InitAgainInv", "TRUE", init, "x # 0", div, "TRUE"),
            &|v| {
                matches!(
                    v,
                    Verdict::InitTemporalError {
                        reported: Some(_),
                        ..
                    }
                )
            },
            (1, 1, 1),
            &["100"],
            &["100"],
        ),
        (
            "InitAgainChecks",
            model(
                "InitAgainChecks",
                "TRUE",
                init,
                "PrintT(110 + x)",
                div,
                "PrintT(120 + x)",
            ),
            &atom_error,
            (3, 3, 3),
            &["100", "120"],
            &[
                "100", "120", "110", "101", "121", "111", "102", "122", "112",
            ],
        ),
        (
            "InitAgainAtom",
            model(
                "InitAgainAtom",
                "TRUE",
                init,
                "TRUE",
                r"PrintT(130 + x) /\ (1 \div x) = 0",
                "TRUE",
            ),
            &atom_error,
            (3, 3, 3),
            &["100", "130"],
            &["100", "101", "131", "102", "132"],
        ),
        (
            "InitAgainRegister",
            model(
                "InitAgainRegister",
                "TLCSet(1, 5)",
                r"x \in 0..1 /\ PrintT(TLCGet(1)) /\ TLCSet(1, TLCGet(1) + 1)",
                "TRUE",
                div,
                "TRUE",
            ),
            &atom_error,
            (2, 2, 2),
            &["5"],
            &["6", "7"],
        ),
        (
            "InitAgainInvRaises",
            model(
                "InitAgainInvRaises",
                "TRUE",
                init,
                r"1 \div (x - 1) # 7",
                div,
                "TRUE",
            ),
            &|v| matches!(v, Verdict::InvariantError { .. }),
            (2, 2, 2),
            &["100", "100", "101"],
            &[],
        ),
    ] {
        let r = check_temp(
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\nCONSTRAINT C\n",
            &Options::default(),
            Limits::default(),
        )
        .unwrap_or_else(|stop| panic!("{name}: {stop:?}"));
        assert!(verdict(&r.verdict), "{name}: {:?}", r.verdict);
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            counts,
            "{name}"
        );
        let printed = |at| r.prints.in_phase(at).concat();
        assert_eq!(printed(PrintPhase::Initial), first, "{name}");
        assert_eq!(printed(PrintPhase::Replay), second, "{name}");
    }
}

#[test]
fn action_property_error_and_liveness_if_guard_and_angle_action_match_tlc() {
    // `[][A]_v` error on a step in both 1-worker and multi-worker BFS
    let ap_tla = r#"---- MODULE ActPropErr ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = 1
Prop == [][<<1>>[0] = x']_x
====
"#;
    for workers in [1, 2] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check_temp(
            "ActPropErr",
            ap_tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            &opts,
            Limits::default(),
        )
        .expect("checked");
        assert!(
            matches!(
                r.verdict,
                Verdict::ActionPropertyError {
                    ref property,
                    cause: warpspec_interp::NextCause::Eval,
                    ..
                } if property == "Prop"
            ),
            "workers={workers}: expected ActionPropertyError(Eval), got {:?}",
            r.verdict
        );
    }

    // Liveness IF guard whose constant evaluation raises a CASE error falls through to
    // keeping both branches, matching TLC's `Liveness.astToLiveAppl`
    let guard_tla = r#"---- MODULE LiveIfGuardErr ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Prop == <>(x = 1) ~> (IF (CASE FALSE -> x) = 0 THEN <>(x = 1) ELSE TRUE)
====
"#;
    let r = check_temp(
        "LiveIfGuardErr",
        guard_tla,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(r.verdict, Verdict::InitTemporalError { .. }),
        "expected InitTemporalError after IF guard fallthrough, got {:?}",
        r.verdict
    );

    // `<<A>>_v` inside ENABLED and as a Next action
    let angle_tla = r#"---- MODULE AngleAction ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == <<x < 2 /\ x' \in {x, x + 1}>>_x
Inv == ENABLED (<<x' = x + 1>>_x) /\ ~ENABLED (<<x' = x>>_x)
====
"#;
    let r = check_temp(
        "AngleAction",
        angle_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3, 3, 3)
    );
}

#[test]
fn lazy_held_sets_failed_filters_unsorted_enums_and_non_enumerable_match_tlc() {
    // Held lazy UNION and \cup with duplicates succeed when only tested for membership
    let held_tla = r#"---- MODULE HeldLazySets ----
EXTENDS Naturals
VARIABLES uni, cup, i
Init == /\ uni = UNION SUBSET {0, 1}
        /\ cup = (SUBSET {0, 1}) \cup SUBSET {2}
        /\ i = 0
Next == i < 2 /\ i' = i + 1 /\ UNCHANGED <<uni, cup>>
View == i
Inv == 1 \in uni /\ 2 \notin uni /\ {2} \in cup /\ {0, 2} \notin cup
====
"#;
    let r = check_temp(
        "HeldLazySets",
        held_tla,
        "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3, 3, 3)
    );

    // Lazy SetPredValue whose predicate fails on a later element: unforced succeeds,
    // PrintT forces it and raises Eval, and ENABLED stops at an earlier witness
    let lazy_filter_tla = r#"---- MODULE LazyFilterPrint ----
EXTENDS TLC, Naturals
VARIABLE v
Max(s) == {x \in s : \A y \in s : x >= y}
Silly == {s \in SUBSET {1, 2} : \A x \in s : IF x = Max(s) THEN TRUE ELSE (x + 1) \in s}
Init == v = 0
Next == PrintT(Silly) = FALSE /\ v' = v
====
"#;
    let r = check_temp(
        "LazyFilterPrint",
        lazy_filter_tla,
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(
            r.verdict,
            Verdict::NextError {
                cause: warpspec_interp::NextCause::Eval,
                ..
            }
        ),
        "expected NextError(Eval) forcing lazy filter in PrintT, got {:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 1, 1)
    );

    // Lazy failed filter with a passing prefix member: `Value.isEmpty()` reads only the
    // first passing member, so empty-range function sets, products, record sets,
    // cardinalities, and comparisons match TLC without triggering the later filter error;
    // `ToString([F -> {}])` and an empty-prefix failed filter still raise the error
    let prefix_tla = r#"---- MODULE FailedFilterPrefix ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
F == {s \in SUBSET {1} : IF s = {} THEN TRUE ELSE Head(<<>>) = x}
F0 == {s \in SUBSET {1} : Head(<<>>) = x}
U == {t \in (({1} \X {1}) \cup ({"a"} \X {1})) : TRUE}
InvPass ==
    /\ Cardinality([F -> {}]) = 0
    /\ Cardinality([F -> {1}]) = 1
    /\ [F -> {}] = {}
    /\ Cardinality({[F -> {}], [{} -> {}]}) = 2
    /\ (F \X {}) = {}
    /\ Cardinality(F \X {}) = 0
    /\ [a : F, b : {}] = {}
    /\ Cardinality([a : F, b : {}]) = 0
    /\ [U -> {}] = {}
    /\ [({0} \cup F0) -> {}] = {}
    /\ IsFiniteSet(F \ {})
    /\ IsFiniteSet(F \cap SUBSET {1})
    /\ IsFiniteSet((SUBSET {1}) \cap F)
    /\ IsFiniteSet({y \in F : TRUE})
    /\ IsFiniteSet(F \cup {})
    /\ IsFiniteSet(SUBSET F)
    /\ IsFiniteSet([{0} -> F])
    /\ IsFiniteSet(DOMAIN [y \in F |-> 0])
InvFalse == [F -> {}] = [{} -> {}]
InvToString == ToString([F -> {}]) = "{}"
InvEmptyPrefix == Cardinality([F0 -> {}]) = 0
InvBadNestedDom == [[1 -> {0}] -> {}] = {}
InvBadProdDom == [(1 \X {}) -> {0}] = {<<>>}
InvF0CupEnabled == ~ENABLED (x' \in [(F0 \cup F0) -> {}])
InvBadCupEnabled == ~ENABLED (x' \in [({0} \cup [1 -> {0}]) -> {}])
InvBadCupEq == [({0} \cup [1 -> {0}]) -> {}] = {}
InvBigIntvEnabled == ~ENABLED (x' \in [(0..2147483647) -> {}])
InvCardDiff == Cardinality(F \ {}) = 0
InvSetMap == {y : y \in F} = {}
InvEnabledDirect ==
    /\ ENABLED (x' \in F)
    /\ ENABLED (x' \in (F \cup {0}))
    /\ ~ENABLED (x' \in [F -> {}])
    /\ ~ENABLED (x' \in (F \X {}))
    /\ ~ENABLED (x' \in [a : F, b : {}])
    /\ ~ENABLED (x' \in [({0} \cup F0) -> {}])
InvEnabledProd == ENABLED (x' \in ({0} \X F))
InvEnabledRec == ENABLED (x' \in [a : {0}, b : F])
InvEnabledFun == ENABLED (x' \in [{0} -> F])
InvEnabledFunDom == ENABLED (x' \in [F -> {0}])
InvCapRed == IsFiniteSet(F \cap {{}})
InvUnionFin == IsFiniteSet(UNION {F})
InvUnionSubsetFin == IsFiniteSet(UNION {SUBSET F})
InvUnionSubsetsFin == IsFiniteSet(UNION {SUBSET F, {{}}})
InvEnumSubset == {F, F0} \subseteq {{}, {{}}}
InvFilterSubsetFin == IsFiniteSet({y \in SUBSET F : TRUE})
InvWalkDiff == ENABLED (x' \in (F \ {}))
====
"#;
    for inv in [
        "InvPass",
        "InvEnabledDirect",
        "InvUnionFin",
        "InvUnionSubsetFin",
        "InvFilterSubsetFin",
    ] {
        let r = check_temp(
            "FailedFilterPrefix",
            prefix_tla,
            &format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n"),
            &Options::default(),
            Limits::default(),
        )
        .expect("checked");
        assert_eq!(r.verdict, Verdict::Passed, "{inv}");
        assert_eq!(
            (
                r.stats.distinct,
                r.stats.generated,
                r.stats.depth,
                r.stats.queue
            ),
            (1, 2, 1, 0),
            "{inv}"
        );
    }

    let r = check_temp(
        "FailedFilterPrefix",
        prefix_tla,
        "INIT Init\nNEXT Next\nINVARIANT InvFalse\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "InvFalse".into()
        }
    );

    for inv in [
        "InvToString",
        "InvEmptyPrefix",
        "InvBadNestedDom",
        "InvBadProdDom",
        "InvF0CupEnabled",
        "InvBadCupEnabled",
        "InvBadCupEq",
        "InvBigIntvEnabled",
        "InvCardDiff",
        "InvSetMap",
        "InvEnabledFunDom",
        // sorting two members compares them, which reads the failing filter
        "InvUnionSubsetsFin",
        "InvEnumSubset",
    ] {
        let r = check_temp(
            "FailedFilterPrefix",
            prefix_tla,
            &format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n"),
            &tlc_ints(),
            Limits::default(),
        )
        .expect("checked");
        assert!(
            matches!(
                r.verdict,
                Verdict::InvariantError {
                    ref invariant,
                    at: warpspec_interp::InvariantErrorAt::Initial(_),
                    ..
                } if invariant == inv
            ),
            "{inv}: expected initial InvariantError, got {:?}",
            r.verdict
        );
    }

    // `[0..2147483647 -> {}]` has a domain larger than a 32-bit size only under TLC's integers
    let r = check_temp(
        "FailedFilterPrefix",
        prefix_tla,
        "INIT Init\nNEXT Next\nINVARIANT InvBigIntvEnabled\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert_eq!(r.verdict, Verdict::Passed);

    // TLC lists the first member alone, which the filter keeps
    for inv in ["InvCapRed", "InvWalkDiff"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
        let (options, limits) = (Options::default(), Limits::default());
        let r = check_temp("FailedFilterPrefix", prefix_tla, &cfg, &options, limits);
        let r = r.expect("checked");
        assert_eq!(r.verdict, Verdict::Passed, "{inv}");
        assert_eq!((r.stats.distinct, r.stats.generated), (1, 2), "{inv}");
    }

    for inv in ["InvEnabledProd", "InvEnabledRec", "InvEnabledFun"] {
        let err = check_temp(
            "FailedFilterPrefix",
            prefix_tla,
            &format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n"),
            &Options::default(),
            Limits::default(),
        )
        .expect_err("lazy set builder over failed filter must refuse rather than raise");
        assert!(
            matches!(err, Stop::Unsupported(_) | Stop::MaybeEval(_)),
            "{inv}: expected Unsupported or MaybeEval, got {err:?}"
        );
    }

    // Unsorted SetEnumValue in an initial state exits with InitStep::Unprintable (exit 255)
    // even under VIEW, matching TLC's `TLCStateMut.fingerPrint()` + `errState.toString()`
    let unsorted_tla = r#"---- MODULE UnsortedInit ----
EXTENDS Integers, TLCExt
VARIABLES v, x
Init == v = {TLCModelValue("A_a"), TLCModelValue("B_a")} /\ x = 0
Next == UNCHANGED <<v, x>>
View == x
====
"#;
    let r = check_temp(
        "UnsortedInit",
        unsorted_tla,
        "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(
            r.verdict,
            Verdict::InitError {
                at: warpspec_interp::InitStep::Unprintable,
                ..
            }
        ),
        "expected InitStep::Unprintable, got {:?}",
        r.verdict
    );

    // Reducible filter `{x \in BOOLEAN : P}` evaluates P eagerly
    let eager_filter_tla = r#"---- MODULE EagerFilter ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == {b \in BOOLEAN : 0 ^ 0 = 0} = {}
====
"#;
    let r = check_temp(
        "EagerFilter",
        eager_filter_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(
            r.verdict,
            Verdict::InvariantError {
                at: warpspec_interp::InvariantErrorAt::Initial(_),
                ..
            }
        ),
        "expected initial InvariantError on eager BOOLEAN filter, got {:?}",
        r.verdict
    );

    // Non-enumerable quantifier bound `Int` raises an evaluation error
    let int_quant_tla = r#"---- MODULE IntQuant ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == \A y \in Int : TRUE
====
"#;
    let r = check_temp(
        "IntQuant",
        int_quant_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("checked");
    assert!(
        matches!(
            r.verdict,
            Verdict::InvariantError {
                at: warpspec_interp::InvariantErrorAt::Initial(_),
                ..
            }
        ),
        "expected initial InvariantError on Int quantifier, got {:?}",
        r.verdict
    );
}

#[test]
fn init_replay_incomplete_and_action_property_overflow_match_tlc() {
    // 1. Incomplete initial state reached during Pass-2 replay after an initial liveness-atom
    //    error must report InitStep::Incomplete with the partial-state trace and TLC's
    //    generated-state count (2 for `x = 0 \/ TRUE`, 3 for `x = 0 \/ x = 0 \/ TRUE`).
    for (name, init, want_gen) in [
        ("ReplayIncomplete1", "x = 0 \\/ TRUE", 2u64),
        ("ReplayIncomplete2", "x = 0 \\/ x = 0 \\/ TRUE", 3u64),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Sequences\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\nProp == <>(Head(<<>>) = x)\n====\n"
        );
        let r = check_temp(
            name,
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            &Options::default(),
            Limits::default(),
        )
        .expect("checked");
        assert!(
            matches!(
                r.verdict,
                Verdict::InitError {
                    at: warpspec_interp::InitStep::Incomplete,
                    ..
                }
            ),
            "{name}: expected InitStep::Incomplete, got {:?}",
            r.verdict
        );
        assert_eq!(r.stats.generated, want_gen, "{name} generated");
        assert_eq!(r.stats.distinct, 1, "{name} distinct");
        assert_eq!(r.stats.queue, 1, "{name} queue");
        let trace = r.trace.as_ref().expect("partial-state trace");
        assert!(
            trace.text.contains("x = null"),
            "{name}: expected partial state `x = null`, got:\n{}",
            trace.text
        );
    }

    // 2. Action property 32-bit overflow must stay NextCause::Overflow (distinct from
    //    NextCause::Module) in both serial and parallel BFS (>32 initial states).
    let overflow_tla = r#"---- MODULE ActPropOverflow ----
EXTENDS Integers
VARIABLE x
Init == x \in 1..40
Next == x' = x + 1
Prop == [][x' + 2147483647 = 0]_x
====
"#;
    let module_tla = r#"---- MODULE ActPropModule ----
EXTENDS Sequences, Integers
VARIABLE x
Init == x \in 1..40
Next == x' = x + 1
Prop == [][Head(<<>>) = x']_x
====
"#;
    for workers in [1u32, 2u32] {
        let opts = Options {
            workers,
            ..tlc_ints()
        };
        let r_ovf = check_temp(
            "ActPropOverflow",
            overflow_tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            &opts,
            Limits::default(),
        )
        .expect("checked overflow");
        assert!(
            matches!(
                r_ovf.verdict,
                Verdict::ActionPropertyError {
                    ref property,
                    cause: warpspec_interp::NextCause::Overflow,
                    ..
                } if property == "Prop"
            ),
            "workers={workers}: expected NextCause::Overflow, got {:?}",
            r_ovf.verdict
        );
        // 64 bits hold the sum, which is not 0
        let r_math = check_temp(
            "ActPropOverflow",
            overflow_tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            &Options {
                workers,
                ..Options::default()
            },
            Limits::default(),
        )
        .expect("checked in 64 bits");
        assert_eq!(
            r_math.verdict,
            Verdict::PropertyViolated {
                kind: PropertyKind::Action,
                property: "Prop".into()
            },
            "workers={workers}"
        );

        let r_mod = check_temp(
            "ActPropModule",
            module_tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            &opts,
            Limits::default(),
        )
        .expect("checked module");
        assert!(
            matches!(
                r_mod.verdict,
                Verdict::ActionPropertyError {
                    ref property,
                    cause: warpspec_interp::NextCause::Module,
                    ..
                } if property == "Prop"
            ),
            "workers={workers}: expected NextCause::Module, got {:?}",
            r_mod.verdict
        );
    }
}

#[path = "support/effects.rs"]
mod effects;

#[test]
fn a_time_limit_keeps_the_normalized_register_order() {
    let spec = r#"---- MODULE Registers ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, (<<2>> :> 1) @@ (<<1>> :> 2))
Init == x = 0 /\ DOMAIN TLCGet(1) = {<<1>>, <<2>>}
Next == x' = x
===="#;
    for max_elapsed in [None, Some(Duration::from_secs(30))] {
        let report = check_temp(
            "Registers",
            spec,
            "INIT Init\nNEXT Next\n",
            &Options::default(),
            Limits {
                max_elapsed,
                ..Limits::default()
            },
        )
        .unwrap();
        assert_eq!(report.verdict, Verdict::Passed);
        assert_eq!(
            report.regs.get(&1).map(String::as_str),
            Some("(<<1>> :> 2 @@ <<2>> :> 1)")
        );
    }
}

/// A VIEW reads `ToString(r)` of records the workers send over the wire: written in either
/// order, each successor's record is normalized once it is a state, so both views agree and
/// TLC finds 128 distinct states (TLC 2026.11.28: 256 generated, 128 distinct)
#[test]
fn a_view_of_records_from_parallel_workers_counts_as_tlc() {
    let tla = r#"---- MODULE ViewRecPar ----
EXTENDS TLC, Naturals
Ord == [a |-> 0, b |-> 0]
VARIABLES i, j, r
Init == i \in 1..64 /\ j = 0 /\ r = [a |-> 0, b |-> 0]
Next == \/ j = 0 /\ j' = 1 /\ i' = i /\ (r' = [b |-> 2, a |-> 1] \/ r' = [a |-> 1, b |-> 2])
        \/ j = 1 /\ UNCHANGED <<i, j, r>>
V == <<i, j, ToString(r)>>
====
"#;
    for workers in [1, 4] {
        let opts = Options {
            workers,
            ..Options::default()
        };
        let r = check_temp(
            "ViewRecPar",
            tla,
            "INIT Init\nNEXT Next\nVIEW V\n",
            &opts,
            Limits::default(),
        )
        .expect("ViewRecPar checks");
        assert_eq!(r.verdict, Verdict::Passed, "workers {workers}");
        assert_eq!(
            (r.stats.generated, r.stats.distinct),
            (256, 128),
            "workers {workers}"
        );
    }
}

/// TLC 2026.11.28 under `-maxSetSize 10` charges each entry it adds to a growing vector before
/// it normalizes: an enumeration keeps its written repeats until something normalizes it, so
/// an eager union with it as receiver copies all of them, and a lazy union's listing walks
/// every member of every operand. A literal receiver adds only the members it lacks, and a
/// cap keeps only the entries its test passes
#[test]
fn set_builds_charge_the_raw_entries_tlc_adds_before_normalizing() {
    let raised = "Attempted to construct a set with too many elements (>10).";
    let cases = [
        (
            r"Cardinality({1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1} \cup {2}) = 2",
            true,
        ),
        (r"Cardinality({1 : i \in 1..10} \cup {2}) = 2", true),
        (r"Cardinality({2} \cup {1 : i \in 1..10}) = 2", false),
        (r"Cardinality({1 : i \in 1..10} \cap {1, 2}) = 1", false),
        (
            r"Cardinality(((SUBSET (1..2)) \cup (SUBSET (1..2))) \cup (SUBSET (1..2))) = 4",
            true,
        ),
        (
            r"Cardinality(UNION {(SUBSET (1..2)) \cup (SUBSET (1..2)), {}}) = 4",
            false,
        ),
        (
            r"Cardinality(UNION {(SUBSET (1..3)) \cup (SUBSET (1..3))}) = 8",
            true,
        ),
    ];
    let opts = Options {
        max_set_size: 10,
        ..Options::default()
    };
    for (i, (cond, raises)) in cases.into_iter().enumerate() {
        let name = format!("RawEntries{i}");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
             Init == x = 0 /\\ {cond}\nNext == x' = x\n====\n"
        );
        let r = check_temp(
            &name,
            &tla,
            "INIT Init\nNEXT Next\n",
            &opts,
            Limits::default(),
        )
        .unwrap_or_else(|s| panic!("{cond}: {s:?}"));
        if raises {
            assert!(
                matches!(&r.verdict, Verdict::InitError { message, .. } if &**message == raised),
                "{cond}: {:?}",
                r.verdict
            );
            assert_eq!((r.stats.distinct, r.stats.generated), (0, 0), "{cond}");
        } else {
            assert_eq!(r.verdict, Verdict::Passed, "{cond}");
            assert_eq!(
                (r.stats.distinct, r.stats.generated, r.stats.depth),
                (1, 2, 1),
                "{cond}"
            );
        }
    }
}

/// Nested `TLCEval` conversions (`SUBSET U` and `[U -> {0}]`) charge `-maxSetSize` when
/// walking a lazy base or domain into a growing vector, while a preallocated literal stays
/// exempt
#[test]
fn tlceval_nested_conversions_enforce_max_set_size() {
    let raised = "Attempted to construct a set with too many elements (>10).";
    let copies = |n: usize| {
        std::iter::repeat_n("({x} \\X {0})", n)
            .collect::<Vec<_>>()
            .join(" \\cup ")
    };
    let lit11 = std::iter::repeat_n("<<x, 0>>", 11)
        .collect::<Vec<_>>()
        .join(", ");
    let cases = [
        (
            "NestedSubset11",
            format!("Cardinality(TLCEval(SUBSET ({}))) = 2", copies(11)),
            true,
        ),
        (
            "NestedFunction11",
            format!("Cardinality(TLCEval([({}) -> {{0}}])) = 1", copies(11)),
            true,
        ),
        (
            "NestedSubset10",
            format!("Cardinality(TLCEval(SUBSET ({}))) = 2", copies(10)),
            false,
        ),
        (
            "NestedFunction10",
            format!("Cardinality(TLCEval([({}) -> {{0}}])) = 1", copies(10)),
            false,
        ),
        (
            "LiteralSubset11",
            format!("Cardinality(TLCEval(SUBSET {{{lit11}}})) = 2"),
            false,
        ),
    ];
    let opts = Options {
        max_set_size: 10,
        ..Options::default()
    };
    for (name, inv, raises) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE x\n\
             Init == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        );
        let r = check_temp(
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            &opts,
            Limits::default(),
        )
        .unwrap_or_else(|s| panic!("{name}: {s:?}"));
        if raises {
            assert!(
                matches!(&r.verdict, Verdict::InvariantError { message, .. } if &**message == raised),
                "{name}: {:?}",
                r.verdict
            );
            assert_eq!(
                (r.stats.distinct, r.stats.generated, r.stats.queue),
                (1, 1, 1),
                "{name}"
            );
        } else {
            assert_eq!(r.verdict, Verdict::Passed, "{name}");
            assert_eq!(
                (r.stats.distinct, r.stats.generated, r.stats.depth),
                (1, 2, 1),
                "{name}"
            );
        }
    }
}

/// `TLCEval` of a record set walks fields in UniqueString name-rank order rather than written
/// order so the highest-ranked field varies fastest as in TLC
#[test]
fn tlceval_record_set_walks_fields_in_name_rank_order() {
    let cases = [
        (
            "RecordConvert",
            r"[aLater : {x, x+1}, zzfirst : {0} \cup (SUBSET {0})]",
        ),
        (
            "RecordConvertRanked",
            r"[zzfirst : {0} \cup (SUBSET {0}), aLater : {x, x+1}]",
        ),
    ];
    for (name, rec_set) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Anchor == \"zzfirst\"\n\
             Init == x = 0 /\\ [aLater |-> 1, zzfirst |-> 0] \\in TLCEval({rec_set})\n\
             Next == UNCHANGED x\n====\n"
        );
        let r = check_temp(
            name,
            &tla,
            "INIT Init\nNEXT Next\n",
            &Options::default(),
            Limits::default(),
        )
        .unwrap_or_else(|s| panic!("{name}: {s:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (1, 2, 1),
            "{name}"
        );
    }
}

/// Speculative normalization of tuple elements leaves a lazy product whose repeat walk passes
/// `-maxSetSize` lazy until an operation actually lists or fingerprints it
#[test]
fn unused_lazy_product_in_tuple_is_not_refused_until_listed() {
    let opts = Options {
        max_set_size: 10,
        ..Options::default()
    };
    let passing = [
        (
            "UnusedProduct",
            r"Len(<< ((SUBSET {x}) \cup (SUBSET {x}) \cup (SUBSET {x})) \X (SUBSET {x}) >>) = 1",
        ),
        (
            "UnusedProduct8",
            r"Len(<< ((SUBSET {x}) \cup (SUBSET {x})) \X (SUBSET {x}) >>) = 1",
        ),
    ];
    for (name, cond) in passing {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\n\
             Init == x = 0 /\\ {cond}\nNext == UNCHANGED x\n====\n"
        );
        let r = check_temp(
            name,
            &tla,
            "INIT Init\nNEXT Next\n",
            &opts,
            Limits::default(),
        )
        .unwrap_or_else(|s| panic!("{name}: {s:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (1, 2, 1),
            "{name}"
        );
    }

    // Storing the same tuple into a state variable fingerprints it and still refuses cleanly
    let stored_tla = r#"---- MODULE StoredProduct ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x = << ((SUBSET {0}) \cup (SUBSET {0}) \cup (SUBSET {0})) \X (SUBSET {0}) >>
Next == UNCHANGED x
====
"#;
    let stop = check_temp(
        "StoredProduct",
        stored_tla,
        "INIT Init\nNEXT Next\n",
        &opts,
        Limits::default(),
    )
    .expect_err("storing the repeating lazy product must still refuse");
    assert!(
        matches!(stop, warpspec_interp::Stop::Unsupported(_)),
        "expected Unsupported stop, got {stop:?}"
    );
}

#[test]
fn view_liveness_requires_a_concrete_cycle() {
    let model = r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x < 2 THEN x + 1 ELSE x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
V == x % 2
P == <>[](x = 2)
====
";
    let cfg = "SPECIFICATION Spec VIEW V PROPERTY P";
    let run = |source: &str| check_temp("M", source, cfg, &Options::default(), Limits::default());
    assert!(matches!(run(model), Err(Stop::Unsupported(_))));
    let collapsed = model.replace("x % 2", "x % 1");
    assert!(matches!(run(&collapsed), Err(Stop::Unsupported(_))));
    let still = collapsed.replace(r" /\ WF_x(Next)", "");
    let Verdict::LivenessViolated { lasso, .. } = run(&still).unwrap().verdict else {
        panic!("without fairness, x = 0 can stutter forever");
    };
    assert_eq!(
        (lasso.stem, lasso.cycle, lasso.back_action()),
        (0, 1, Some("Stuttering"))
    );
    assert_eq!(lasso.json["cycle"][0]["vars"]["x"], 0);
    let ring = model.replace("IF x < 2 THEN x + 1 ELSE x", "(x + 1) % 2");
    let Verdict::LivenessViolated { lasso, .. } = run(&ring).unwrap().verdict else {
        panic!("the concrete ring never reaches 2");
    };
    assert_eq!(
        (lasso.stem, lasso.cycle, lasso.back_action()),
        (0, 2, Some("Next"))
    );
    assert_eq!(lasso.json["cycle"][0]["vars"]["x"], 0);
    assert_eq!(lasso.json["cycle"][1]["vars"]["x"], 1);
    assert_eq!(lasso.json["back_to"]["state"], 1);
}

#[test]
fn view_aliases_preserve_temporal_atoms_and_close_at_a_concrete_entry() {
    let cfg = "SPECIFICATION Spec VIEW V PROPERTY P";
    let run = |model: &str| check_temp("M", model, cfg, &Options::default(), Limits::default());
    for (name, model) in [
        (
            "ViewAtomsBranch",
            include_str!("../../../specs/regress/ViewAtomsBranch.tla"),
        ),
        (
            "ViewPass",
            include_str!("../../../specs/regress/ViewPass.tla"),
        ),
    ] {
        assert!(matches!(
            run(&model.replace(name, "M")),
            Err(Stop::Unsupported(_))
        ));
    }
    let model = include_str!("../../../specs/regress/ViewLive.tla")
        .replace("ViewLive", "M")
        .replace("View ==", "V ==")
        .replace("Settles ==", "P ==");
    let Verdict::LivenessViolated { lasso, .. } = run(&model).unwrap().verdict else {
        panic!("the fair ring never settles");
    };
    assert_eq!((lasso.stem, lasso.cycle), (0, 4));
    for n in 0..4 {
        assert_eq!(lasso.json["cycle"][n]["vars"]["n"], n);
        assert_eq!(lasso.json["cycle"][n]["vars"]["x"], n % 2);
    }
    assert_eq!(lasso.json["back_to"]["state"], 1);
    // the search only sees n = 0, 1, 2; the next trip must check n = 3 too
    let changed = model.replace("P == <>[](x = 0)", "P == <>[](n = 3)");
    assert!(matches!(run(&changed), Err(Stop::Unsupported(_))));
    let changed_action = model.replace(
        "WF_vars(Next)",
        r"WF_vars((n # 2 /\ Next) \/ (n = 2 /\ x' = x /\ n' = 0))",
    );
    assert!(matches!(run(&changed_action), Err(Stop::Unsupported(_))));
    // n grows forever and nothing reads it: every trip repeats the first, as TLC answers
    let drifting = model.replace("(n + 1) % 4", "n + 1");
    let report = run(&drifting).unwrap();
    assert_eq!(
        (
            report.stats.generated,
            report.stats.distinct,
            report.stats.depth
        ),
        (3, 2, 2)
    );
    let Verdict::LivenessViolated { lasso, .. } = report.verdict else {
        panic!("x alternates forever");
    };
    assert_eq!(
        (lasso.stem, lasso.cycle, lasso.back_action()),
        (0, 2, Some("Next"))
    );
    for n in 0..2 {
        assert_eq!(lasso.json["cycle"][n]["vars"]["n"], n);
        assert_eq!(lasso.json["cycle"][n]["vars"]["x"], n);
    }
    assert_eq!(lasso.json["back_to"]["state"], 1);
    // TLC reports the same cycle where the growing n does reach the goal
    let reached = drifting.replace("P == <>[](x = 0)", "P == <>(n >= 5)");
    assert!(matches!(run(&reached), Err(Stop::Unsupported(_))));
    let transient = include_str!("../../../specs/regress/ViewPrunedInit.tla")
        .replace("ViewPrunedInit", "M")
        .replace("View ==", "V ==")
        .replace("Live ==", "P ==");
    let Verdict::LivenessViolated { lasso, .. } = check_temp(
        "M",
        &transient,
        &format!("{cfg} CONSTRAINT Constr"),
        &Options::default(),
        Limits::default(),
    )
    .unwrap()
    .verdict
    else {
        panic!("no state reaches 5");
    };
    assert_eq!((lasso.stem, lasso.cycle), (2, 2));
    assert_eq!(lasso.json["cycle"][0]["vars"]["y"], 3);
    assert_eq!(lasso.json["cycle"][1]["vars"]["y"], 4);
    assert_eq!(lasso.json["back_to"]["state"], 3);
}

#[cfg(unix)]
#[test]
fn simulation_output_distinguishes_denial_from_write_failure() {
    use warpspec_interp::{SimOptions, SimReport, simulate};

    let dir = std::env::temp_dir().join(format!("warpspec-sim-write-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let spec = dir.join("SimWrite.tla");
    let cfg = dir.join("SimWrite.cfg");
    std::fs::write(
        &spec,
        "---- MODULE SimWrite ----\nVARIABLE x\nInit == x = 0\nNext == x' = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init NEXT Next\n").unwrap();
    let run = |file, grant| {
        simulate(
            &spec,
            &cfg,
            &SimOptions {
                file: Some(file),
                traces: 1,
                depth: 1,
                seed: 1,
                startup_seed: 1,
                replay: None,
                refuse_draws: false,
                workers: 1,
                per_worker: Some(1),
            },
            RunConfig {
                grant,
                limits: Limits::default(),
                options: Options::default(),
            },
        )
    };
    let failed = run("/dev/null/SimWrite".into(), effects::startup());
    assert!(matches!(failed, Err(Stop::Fault(_))), "{failed:?}");
    let granted = run(dir.join("Allowed"), effects::startup());
    assert!(
        matches!(
            granted,
            Ok(SimReport {
                verdict: Verdict::Passed,
                ..
            })
        ),
        "{granted:?}"
    );
    let text = std::fs::read_to_string(dir.join("Allowed_0_0")).unwrap();
    assert!(
        text.contains("STATE_1 ==") && text.contains("x = 0"),
        "{text}"
    );
    let denied = run(dir.join("Denied"), effects::startup_denying_output());
    assert!(matches!(denied, Err(Stop::Unsupported(_))), "{denied:?}");
    assert!(!dir.join("Denied_0_0").exists());
    std::fs::write(
        &spec,
        "---- MODULE SimWrite ----\nEXTENDS TLC\nVARIABLE x\nASSUME PrintT(17)\nInit == x = 0\nNext == PrintT(23) /\\ x' = 1\n====\n",
    )
    .unwrap();
    let printed = run("/dev/null/SimWrite".into(), effects::startup());
    assert!(
        matches!(&printed, Err(Stop::Startup { stop, prints, .. }) if matches!(&**stop, Stop::Fault(_)) && *prints == [["17"]]),
        "{printed:?}"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn view_aliases_only_need_agreement_while_a_check_remains_live() {
    let dir = repo().join("specs/regress");
    let run = |model: &str, cfg: &str| {
        check(
            &dir.join(format!("{model}.tla")),
            &dir.join(format!("{cfg}.cfg")),
            &Options::default(),
            Limits::default(),
        )
    };
    for (model, cfg, counts) in [
        ("ViewAbi", "ViewAbi", (1, 2, 1)),
        ("ViewTableau", "ViewTableauReaches", (1, 2, 1)),
        ("ViewLive", "ViewLive", (2, 3, 2)),
    ] {
        let r = run(model, cfg).unwrap();
        assert_eq!(r.verdict, Verdict::Passed, "{cfg}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            counts,
            "{cfg}"
        );
    }
    for (model, cfg) in [
        ("ViewPass", "ViewPass"),
        ("ViewMixedAtoms", "ViewMixedAtoms"),
        ("ViewMixedAtoms", "ViewMixedAtomsRecurring"),
    ] {
        let r = run(model, cfg);
        assert!(matches!(r, Err(Stop::Unsupported(_))), "{cfg}: {r:?}");
    }
}

/// TLC bounds the level of a definition that passes an operator reading the state by the call's
/// arguments, so it computes one at startup, drops the error and evaluates it at each use
#[test]
fn a_definition_passing_a_state_reading_operator_is_evaluated_at_each_use() {
    let fold = r"Fold(op(_, _), set, base) ==
  LET f[s \in SUBSET set] ==
        IF s = {} THEN base ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
  IN  f[set]
Sum == Fold(LAMBDA n, a : snap[n] + a, {1, 2}, 0)
Inv == Sum = 2 + c";
    for (name, defs) in [
        ("StateFold", fold),
        (
            "StateFcn",
            r"App(op(_), s) == LET f[t \in s] == op(t) IN f[1]
Sum == App(LAMBDA n : snap[1], {1})
Inv == Sum = 1 + c",
        ),
        (
            "StateCall",
            r"App(op(_), s) == op(1)
Sum == App(LAMBDA n : snap[1], {1})
Inv == Sum = 1 + c",
        ),
        (
            "StateNamed",
            r"App(op(_), s) == LET f(t) == op(t) IN f(1)
R(n) == snap[1]
Sum == App(R, {1})
Inv == Sum = 1 + c",
        ),
        // an operator never applied raises no error, so TLC keeps the value startup computes
        (
            "StateUnread",
            r"App(op(_), s) == IF s = {} THEN 7 ELSE op(1)
Sum == App(LAMBDA n : c, {})
Inv == Sum = 7",
        ),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers
VARIABLES snap, c
{defs}
Init == snap = [n \in {{1, 2}} |-> 1] /\ c = 0
Next == c < 2 /\ c' = c + 1 /\ snap' = [snap EXCEPT ![1] = @ + 1]
====
"
        );
        let r = check_temp(
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &Options::default(),
            Limits::default(),
        )
        .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (3, 3, 3),
            "{name}"
        );
    }

    // TLC evaluates ENABLED at startup against an empty state: unprimed variable reads
    // raise an undefined-identifier error that startup drops (so unused definitions never
    // refuse the spec and used ones re-evaluate per state), while constant-only ENABLED
    // folds cleanly
    for (name, defs, cfg) in [
        (
            "UnusedEnabled",
            r"App(op(_)) == op(1)
Unused == App(LAMBDA n : ENABLED (x < 2 /\ x' = n))
Init == x = 0
Next == UNCHANGED x
Inv == x = 0",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "UsedEnabled",
            r"App(op(_)) == op(1)
Used == App(LAMBDA n : ENABLED (x < 2 /\ x' = n))
Init == x = 0
Next == UNCHANGED x
Inv == Used",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "UnusedPrintEnabled",
            r#"App(op(_)) == op(1)
UnusedPrint == IF PrintT("hi") THEN App(LAMBDA n : ENABLED (x < 2 /\ x' = n)) ELSE FALSE
Init == x = 0
Next == UNCHANGED x
Inv == x = 0"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "ConstantEnabled",
            r"App(op(_)) == op(1)
Folded == App(LAMBDA n : ENABLED (x' = n))
Init == x = 0
Next == UNCHANGED x
Inv == Folded",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
    ] {
        let tla =
            format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{defs}\n====\n");
        let r = check_temp(name, &tla, cfg, &Options::default(), Limits::default())
            .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (1, 2, 1),
            "{name}"
        );
    }
}

/// TLC computes a definition it bounds at constant level once at startup, on no state. One that
/// passes an operator reading the state fails there, and TLC drops the error and evaluates the
/// body at each use. Every row is TLC's own answer, with how often it printed
#[test]
fn a_startup_fold_that_reads_the_state_is_dropped_as_tlc_drops_it() {
    struct Case {
        name: &'static str,
        defs: &'static str,
        next: &'static str,
        inv: &'static str,
        /// Generated states, distinct states and depth
        counts: (u64, u64, u64),
        prints: usize,
        violated: bool,
    }
    let stays = |name, defs, inv| Case {
        name,
        defs,
        next: "UNCHANGED x",
        inv,
        counts: (2, 1, 1),
        prints: 0,
        violated: false,
    };
    let flips = |name, defs, inv, prints| Case {
        name,
        defs,
        next: "x' = 1 - x",
        inv,
        counts: (3, 2, 2),
        prints,
        violated: false,
    };
    let violated = |name, defs, inv| Case {
        counts: (2, 2, 2),
        violated: true,
        ..flips(name, defs, inv, 0)
    };
    let used = r"Used == App(LAMBDA n : [i \in D |-> x])";
    let print_then_fun =
        r#"P == App(LAMBDA n : IF PrintT("p") THEN [i \in D |-> x] ELSE [i \in D |-> 0])"#;
    for case in [
        // nothing reads the definition, so its error never shows
        stays(
            "FoldUnused",
            r"Unused == App(LAMBDA n : [i \in D |-> x])",
            "x = 0",
        ),
        stays(
            "FoldUnusedInline",
            r"Unused == App(LAMBDA n : [i \in {1} |-> x])",
            "x = 0",
        ),
        // each use reads its own state
        flips("FoldUsed", used, "Used[1] = x", 0),
        violated("FoldUsedViolated", used, "Used[1] = 0"),
        flips(
            "FoldUsedInline",
            r"Used == App(LAMBDA n : [i \in {1} |-> x])",
            "Used[1] = x",
            0,
        ),
        flips("FoldUsedWhole", used, "Used = <<x>>", 0),
        // TLC never evaluates an unread LET definition, so the fold succeeds
        flips(
            "FoldInnerUnused",
            r"I == App(LAMBDA n : LET f == [i \in D |-> x] IN 42)",
            "I = 42",
            0,
        ),
        flips(
            "FoldPrintAfterFun",
            r#"P == App(LAMBDA n : LET f == [i \in D |-> x] IN PrintT("p"))"#,
            "P",
            1,
        ),
        // a fold that prints before it fails prints again at each use
        flips("FoldPrintThenFun", print_then_fun, r"x \in 0..1", 1),
        flips("FoldPrintThenFunUsed", print_then_fun, "P[1] = x", 3),
        flips(
            "FoldPrintBefore",
            r#"P == App(LAMBDA n : IF PrintT("p") THEN x ELSE 0)"#,
            "P = x",
            3,
        ),
        // TLC holds a function on SUBSET unbuilt, so this fold keeps a value it never forces
        flips(
            "FoldLazyFun",
            r#"P == App(LAMBDA n : IF PrintT("p") THEN <<[i \in SUBSET D |-> x], 3>> ELSE 0)"#,
            "P[2] = 3",
            1,
        ),
        // a filter, intersection or difference TLC holds unlisted fails only where it is asked
        flips(
            "FoldFilterMember",
            r#"P == App(LAMBDA n : PrintT("p") /\ {1} \in {i \in SUBSET D : x = 1})"#,
            "P = (x = 1)",
            3,
        ),
        flips(
            "FoldFilterOther",
            r#"P == App(LAMBDA n : PrintT("p") /\ {} \in {i \in SUBSET D : i = {} \/ x = 0})"#,
            "P",
            1,
        ),
        flips(
            "FoldCap",
            r#"P == App(LAMBDA n : PrintT("p") /\ {1} \in ((SUBSET D) \cap {i \in SUBSET D : x = 0}))"#,
            "P = (x = 0)",
            3,
        ),
        flips(
            "FoldDiff",
            r#"P == App(LAMBDA n : PrintT("p") /\ Cardinality((SUBSET D) \ {i \in SUBSET D : x = 0}) = 0)"#,
            "P = (x = 0)",
            3,
        ),
        // a membership test reads a named set without computing it first
        flips(
            "FoldEnumMember",
            r"S == {App(LAMBDA n : x), 7}",
            r"x \in S /\ 1 - x \notin S",
            0,
        ),
        flips(
            "FoldFilterNamed",
            r"S == {i \in 0..3 : App(LAMBDA n : i = x)}",
            r"x \in S /\ 1 - x \notin S",
            0,
        ),
        // a recursive function keeps its domain alone
        flips(
            "FoldDomain",
            r"f[y \in App(LAMBDA n : {x, x + 1})] == IF y = x THEN 1 ELSE f[y - 1] + 1",
            "f[x + 1] = 2",
            0,
        ),
        // definitions that read one another fail and recover together
        flips(
            "FoldChain",
            "A == App(LAMBDA n : x)\nB == A + 1\nC == IF PrintT(\"p\") THEN B + A ELSE 0",
            "C = 2 * x + 1",
            3,
        ),
        // an action reads the definition where it stands
        Case {
            next: r"x' \in S",
            ..flips(
                "FoldAction",
                r"S == App(LAMBDA n : {1 - x})",
                r"x \in 0..1",
                0,
            )
        },
    ] {
        let Case {
            name,
            defs,
            next,
            inv,
            counts,
            prints,
            violated,
        } = case;
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, TLC, FiniteSets
VARIABLE x
D == {{1}}
App(op(_)) == op(0)
{defs}
Init == x = 0
Next == {next}
Inv == {inv}
====
"
        );
        // workers start from what the first machine's startup kept or dropped
        for workers in [1, 4] {
            let r = check_temp(
                name,
                &tla,
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                &Options {
                    workers,
                    ..Options::default()
                },
                Limits::default(),
            )
            .unwrap_or_else(|e| panic!("{name} on {workers}: {e:?}"));
            if violated {
                assert!(
                    matches!(&r.verdict, Verdict::Violated { invariant } if invariant == "Inv"),
                    "{name}: {:?}",
                    r.verdict
                );
            } else {
                assert_eq!(r.verdict, Verdict::Passed, "{name} on {workers}");
            }
            assert_eq!(
                (r.stats.generated, r.stats.distinct, r.stats.depth),
                counts,
                "{name} on {workers}"
            );
            assert_eq!(r.prints.len(), prints, "{name} on {workers}");
        }
    }
}

/// TLC keeps a function on a set it holds lazily without building an entry, so the definition
/// keeps the empty state it was computed on, and applying it later is TLC's error
#[test]
fn a_function_startup_kept_unbuilt_still_reads_no_state() {
    let r = check_temp(
        "FoldKeptUnbuilt",
        r"---- MODULE FoldKeptUnbuilt ----
EXTENDS Integers
VARIABLE x
App(op(_)) == op(0)
P == App(LAMBDA n : [i \in SUBSET {1} |-> x])
Init == x = 0
Next == x' = 1 - x
Inv == P[{1}] = x
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("TLC's evaluation error");
    assert!(
        matches!(
            &r.verdict,
            Verdict::InvariantError { message, at: InvariantErrorAt::Initial(_), .. }
                if message.to_string().contains("the identifier x is either undefined")
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (1, 1));
}

/// A filter TLC holds lazily keeps its value at startup though its predicate fails on a member,
/// and printing it lists the members and meets the error, which stops the next-state action
#[test]
fn printing_a_constant_filter_that_fails_on_a_member_is_tlcs_error() {
    let r = check_temp(
        "PrintFailedFilter",
        r"---- MODULE PrintFailedFilter ----
EXTENDS TLC, Naturals
VARIABLE v
Max(s) == {x \in s : \A y \in s : x >= y}
Silly == {s \in SUBSET {1, 2} : \A x \in s : IF x = Max(s) THEN TRUE ELSE (x + 1) \in s}
Init == v = 0
Next == PrintT(Silly) = FALSE /\ v' = v
====
",
        "INIT Init\nNEXT Next\n",
        &Options::default(),
        Limits::default(),
    )
    .expect("TLC's evaluation error");
    assert!(
        matches!(
            &r.verdict,
            Verdict::NextError {
                cause: warpspec_interp::NextCause::Eval,
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (1, 1, 1)
    );
}

/// TLC keeps a recursive function it bounds at constant level from startup, unbuilt and on no
/// state. A use shares its domain and any entry that needs no state, and an entry that reads
/// the state through an operator argument fails (exit 75) where the body evaluated in the state
/// of the use would answer. Every row is TLC's own answer, with how often it printed
#[test]
fn a_recursive_function_startup_kept_never_reads_the_state_of_a_use() {
    #[derive(Clone, Copy)]
    enum Tlc {
        /// Distinct and generated states, depth and prints
        Passes(u64, u64, u64, usize),
        /// Reading `x` where there is no state fails, with the distinct and generated states
        Undefined(u64, u64),
        /// `Inv` fails, with the distinct and generated states
        Violates(u64, u64),
    }
    use Tlc::{Passes, Undefined, Violates};
    let flips = Passes(2, 3, 2, 0);
    let fails = Undefined(1, 1);

    let flip = "x' = 1 - x";
    let stay = "UNCHANGED x";
    let bit = r"x \in 0..1";
    // `f[1]` reads the state through `f[0]`
    let deep = r"f[i \in {0, 1}] == IF i = 0 THEN App(LAMBDA n : x) ELSE f[i - 1]";
    // `f[1]` needs no state
    let mixed =
        r"f[i \in {0, 1}] == IF i = 0 THEN App(LAMBDA n : x) ELSE IF i = 1 THEN 42 ELSE f[i - 1]";
    // TLC builds this one, which never applies itself, and so keeps nothing where that fails
    let plain = r"f[i \in {0, 1}] == IF i = 0 THEN App(LAMBDA n : x) ELSE 42";
    let direct = r"f[i \in {0, 1}] == IF i = 0 THEN x ELSE f[i - 1]";
    let printed = r#"f[i \in IF PrintT("d") THEN {0, 1} ELSE {}] ==
  IF i = 0 THEN App(LAMBDA n : x) ELSE f[i - 1]"#;
    // an entry that is itself a function TLC leaves unbuilt
    let nested = r"f[i \in {0, 1, 2}] ==
  IF i = 0 THEN App(LAMBDA n : x)
  ELSE IF i = 1 THEN [j \in SUBSET {0} |-> IF j = {} THEN App(LAMBDA n : x) ELSE 42]
  ELSE f[i - 1]";
    let action = |read: &str| {
        format!(
            r"f[i \in {{0, 1, 2}}] ==
  IF i = 0 THEN App(LAMBDA n : x)
  ELSE IF i = 1 THEN App(LAMBDA n : x' = 1 - {read}) ELSE f[i - 1]"
        )
    };
    let with = |f: &str, more: &str| format!("{f}\n{more}");
    let and_bit = |inv: &str| format!(r"{inv} /\ {bit}");

    let cases: Vec<(&str, String, &str, String, Tlc)> = vec![
        // the domain and an entry that needs no state pass at every use
        (
            "KeptDomain",
            mixed.into(),
            flip,
            and_bit("DOMAIN f = {0, 1}"),
            flips,
        ),
        ("KeptEntry", mixed.into(), flip, and_bit("f[1] = 42"), flips),
        (
            "KeptArgument",
            mixed.into(),
            flip,
            and_bit("f[1 - x + x] = 42"),
            flips,
        ),
        (
            "KeptNextDomain",
            mixed.into(),
            r"x' \in DOMAIN f",
            bit.into(),
            Passes(2, 5, 2, 0),
        ),
        (
            "KeptNextEntry",
            mixed.into(),
            r"x' = 1 - x /\ f[1]' = 42",
            bit.into(),
            flips,
        ),
        (
            "KeptEnabledEntry",
            mixed.into(),
            flip,
            and_bit("ENABLED (x' = f[1])"),
            flips,
        ),
        (
            "KeptExcept",
            mixed.into(),
            flip,
            and_bit("[f EXCEPT ![1] = 99][1] = 99"),
            flips,
        ),
        (
            "KeptAlias",
            with(mixed, "h == f"),
            flip,
            and_bit(r"h[1] = 42 /\ DOMAIN h = {0, 1}"),
            flips,
        ),
        (
            "KeptUsedEntry",
            with(mixed, "Used == App(LAMBDA n : f[1])"),
            flip,
            and_bit("Used = 42"),
            flips,
        ),
        // an entry that reads the state fails, wherever the use forces it
        (
            "RecursiveFold",
            with(deep, "Used == App(LAMBDA n : f[1])"),
            flip,
            "Used = x".into(),
            fails,
        ),
        (
            "RecursiveDirect",
            deep.into(),
            flip,
            "f[1] = x".into(),
            fails,
        ),
        (
            "RecursivePrinted",
            printed.into(),
            flip,
            "f[1] = x".into(),
            fails,
        ),
        (
            "RecursiveArgument",
            mixed.into(),
            flip,
            "f[x] = x".into(),
            fails,
        ),
        (
            "RecursiveWhole",
            deep.into(),
            flip,
            r"f = [i \in {0, 1} |-> x]".into(),
            fails,
        ),
        (
            "RecursiveWholeConstant",
            mixed.into(),
            flip,
            r"f = [i \in {0, 1} |-> 42]".into(),
            fails,
        ),
        (
            "RecursiveExcept",
            deep.into(),
            flip,
            "[f EXCEPT ![0] = 5][1] = x".into(),
            fails,
        ),
        (
            "RecursiveExceptZero",
            mixed.into(),
            flip,
            "[f EXCEPT ![0] = 99][1] = 42".into(),
            fails,
        ),
        (
            "RecursiveExceptOne",
            mixed.into(),
            flip,
            "[f EXCEPT ![1] = 99][0] = x".into(),
            fails,
        ),
        (
            "RecursiveAlias",
            with(mixed, "h == f"),
            flip,
            "h[0] = x".into(),
            fails,
        ),
        (
            "RecursiveLet",
            mixed.into(),
            flip,
            "LET h == f IN h[0] = x".into(),
            fails,
        ),
        (
            "RecursiveEnabled",
            deep.into(),
            flip,
            "ENABLED (x' = f[1])".into(),
            fails,
        ),
        (
            "RecursiveNext",
            deep.into(),
            "x' = 1 - f[1]",
            bit.into(),
            fails,
        ),
        (
            "RecursivePrimed",
            deep.into(),
            r"x' = 1 - x /\ f[1]' = x'",
            bit.into(),
            fails,
        ),
        // a function an entry returns unbuilt holds no state either
        (
            "NestedEntry",
            nested.into(),
            flip,
            and_bit("f[2][{0}] = 42"),
            flips,
        ),
        (
            "NestedRead",
            nested.into(),
            flip,
            "f[2][{}] = x".into(),
            fails,
        ),
        (
            "NestedLet",
            nested.into(),
            flip,
            "LET h == f[2] IN h[{}] = x".into(),
            fails,
        ),
        // an entry applied as an action is walked on the step, and only a value in it is not
        (
            "ActionWalk",
            action("x"),
            r"f[2] /\ x \in 0..1",
            bit.into(),
            flips,
        ),
        (
            "ActionRead",
            action("f[0]"),
            r"f[2] /\ x \in 0..1",
            bit.into(),
            fails,
        ),
        // TLC keeps nothing of a function that reads the state itself, or never applies itself
        (
            "RecursiveState",
            with(direct, "Used == App(LAMBDA n : f[1])"),
            flip,
            "Used = x".into(),
            flips,
        ),
        (
            "StateWhole",
            direct.into(),
            flip,
            r"DOMAIN f = {0, 1} /\ f = [i \in {0, 1} |-> x]".into(),
            flips,
        ),
        (
            "DomainOnly",
            plain.into(),
            flip,
            and_bit("DOMAIN f = {0, 1}"),
            flips,
        ),
        (
            "ConstantEntry",
            plain.into(),
            flip,
            and_bit("f[1] = 42"),
            flips,
        ),
        ("PlainRead", plain.into(), flip, "f[0] = x".into(), flips),
        (
            "PlainWhole",
            plain.into(),
            flip,
            r"f # [i \in {0, 1} |-> 42]".into(),
            flips,
        ),
        (
            "KeptViolated",
            mixed.into(),
            flip,
            r"f[1] = 42 /\ x = 0".into(),
            Violates(2, 2),
        ),
        (
            "RecursiveConstant",
            r"f[i \in {0, 1}] == IF i = 0 THEN App(LAMBDA n : 42) ELSE f[i - 1]".into(),
            flip,
            "f[1] = 42".into(),
            flips,
        ),
        (
            "RecursiveUnused",
            deep.into(),
            stay,
            "x = 0".into(),
            Passes(1, 2, 1, 0),
        ),
        (
            "RecursiveUnusedPrint",
            printed.into(),
            stay,
            "x = 0".into(),
            Passes(1, 2, 1, 1),
        ),
        // startup itself drops the error of this application, and nothing else makes one
        (
            "RecursiveApplied",
            with(deep, r#"P == IF PrintT("p") THEN f[1] ELSE 0"#),
            stay,
            "x = 0".into(),
            Passes(1, 2, 1, 1),
        ),
        // the entry startup reads holds no state, so TLC keeps its value
        (
            "RecursiveEntry",
            r"f[i \in {0, 1}] ==
  IF i = 1 THEN 7 ELSE IF i = 0 THEN App(LAMBDA n : x) ELSE f[i - 1]
P == App(LAMBDA n : f[1])"
                .into(),
            flip,
            and_bit("P = 7"),
            flips,
        ),
        // the domain fails at startup, so TLC keeps nothing and evaluates it at each use
        (
            "RecursiveDomain",
            r"f[i \in App(LAMBDA n : {x, x + 1})] ==
  IF i = x THEN App(LAMBDA n : x) ELSE f[i - 1]"
                .into(),
            flip,
            r"f[x + 1] = x /\ DOMAIN f = {x, x + 1}".into(),
            flips,
        ),
    ];
    for (name, defs, next, inv, tlc) in cases {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE x
App(op(_)) == op(0)
{defs}
Init == x = 0
Next == {next}
Inv == {inv}
====
"
        );
        for workers in [1, 4] {
            let r = check_temp(
                name,
                &tla,
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                &Options {
                    workers,
                    ..Options::default()
                },
                Limits::default(),
            )
            .unwrap_or_else(|e| panic!("{name} on {workers}: {e:?}"));
            let states = (r.stats.distinct, r.stats.generated);
            match tlc {
                Passes(distinct, generated, depth, prints) => {
                    assert_eq!(r.verdict, Verdict::Passed, "{name} on {workers}");
                    assert_eq!(states, (distinct, generated), "{name} on {workers}");
                    assert_eq!(r.stats.depth, depth, "{name} on {workers}");
                    assert_eq!(r.prints.len(), prints, "{name} on {workers}");
                }
                Undefined(distinct, generated) => {
                    let (Verdict::InvariantError { message, .. }
                    | Verdict::NextError { message, .. }) = &r.verdict
                    else {
                        panic!("{name} on {workers}: {:?}", r.verdict);
                    };
                    assert!(
                        message
                            .to_string()
                            .contains("the identifier x is either undefined"),
                        "{name} on {workers}: {message}"
                    );
                    assert_eq!(states, (distinct, generated), "{name} on {workers}");
                }
                Violates(distinct, generated) => {
                    assert!(
                        matches!(&r.verdict, Verdict::Violated { invariant } if invariant == "Inv"),
                        "{name} on {workers}: {:?}",
                        r.verdict
                    );
                    assert_eq!(states, (distinct, generated), "{name} on {workers}");
                }
            }
        }
    }
}

/// A failure four workers meet is the one a single worker meets, down to the action's arguments
/// and the deadlock TLC reports after an error that comes before a state's first successor
#[test]
fn parallel_failures_carry_the_trace_one_worker_gives() {
    let run = |name: &str, body: &str, cfg: &str, workers| {
        let text = format!("---- MODULE {name} ----\nEXTENDS Naturals\n{body}\n====\n");
        let options = Options {
            workers,
            ..Options::default()
        };
        check_temp(name, &text, cfg, &options, Limits::default()).expect(name)
    };
    let step = |failing: &str| {
        format!(
            "VARIABLES x, y\nInit == x \\in 0..39 /\\ y = 0\n\
             Go(k, s) == y < 3 /\\ x' = x /\\ {failing}\n\
             Next == \\E k \\in 1..2 : Go(k, \"s\")\n\
             Fits == x # 25 \\/ y # 2 \\/ 1 \\div 0 = 1"
        )
    };
    let raises = |k: &str| step(&format!("y' = IF x = 25 /\\ {k} THEN 1 \\div 0 ELSE y + k"));
    let init_next = "INIT Init\nNEXT Next\n";
    for (name, body, cfg, args) in [
        ("ParFirst", raises("k = 1"), init_next.to_string(), None),
        ("ParSecond", raises("k = 2"), init_next.to_string(), None),
        (
            "ParIncomplete",
            step("(x = 25 \\/ y' = y + k)"),
            init_next.to_string(),
            Some("Go(1, \"s\")"),
        ),
        (
            "ParConstraint",
            step("y' = y + k"),
            format!("{init_next}CONSTRAINT Fits\n"),
            Some("Go(2, \"s\")"),
        ),
    ] {
        let one = run(name, &body, &cfg, 1);
        let four = run(name, &body, &cfg, 4);
        assert!(
            matches!(one.verdict, Verdict::NextError { .. }),
            "{name}: {:?}",
            one.verdict
        );
        assert_eq!(one.verdict, four.verdict, "{name}");
        assert_eq!(
            (one.stats.generated, one.stats.distinct, one.stats.queue),
            (four.stats.generated, four.stats.distinct, four.stats.queue),
            "{name}"
        );
        let (one, four) = (one.trace.expect(name), four.trace.expect(name));
        assert_eq!(one, four, "{name}");
        if let Some(call) = args {
            let last = four.json["trace"]
                .as_array()
                .expect(name)
                .last()
                .expect(name);
            assert_eq!(last["call"], call, "{name}: {last}");
        }
    }
}
