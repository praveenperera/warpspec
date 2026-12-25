//! Interpreter evaluation parity tests verified against `tla2tools.jar` with one worker

use std::fs;
use std::path::PathBuf;

use warpspec_interp::{
    CapturedInputs, CheckError, Limits, Options, Recorded, Report, RunConfig, Stop, Verdict,
    check_with,
};
use warpspec_value::error::TlcError;

/// How TLC ends a check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Pass,
    Violated,
    /// A false `Assert`, which exits 14
    Assert,
    /// An `EvalException` or another error TLC meets as it evaluates, which exits 75
    Eval,
    /// A module override's error, which exits 255
    Module,
}

/// A model beside the local modules it extends
struct Model {
    dir: PathBuf,
}

impl Model {
    fn new(name: &str, extends: &str, body: &str, cfg: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("warpspec_eval_{}_{name}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("M.tla"),
            format!("---- MODULE M ----\nEXTENDS {extends}\n{body}\n====\n"),
        )
        .unwrap();
        fs::write(
            dir.join("M.cfg"),
            format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
        )
        .unwrap();
        Self { dir }
    }

    fn beside(self, module: &str, body: &str) -> Self {
        fs::write(
            self.dir.join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\nEXTENDS Integers, TLC\n{body}\n====\n"),
        )
        .unwrap();
        self
    }

    fn run(&self) -> Result<Report, Stop> {
        let inputs = CapturedInputs::with_environment(vec![("a_key".into(), "1".into())]);
        let mut config = RunConfig::recorded(Options::default(), Limits::default());
        config.grant = Recorded::with_inputs(inputs);
        let report = check_with(&self.dir.join("M.tla"), &self.dir.join("M.cfg"), config);
        fs::remove_dir_all(&self.dir).unwrap();
        report
    }

    #[track_caller]
    fn ends(self, end: End, generated: u64, distinct: u64) -> Report {
        let name = self.dir.display().to_string();
        let report = self.run().unwrap_or_else(|stop| panic!("{name}: {stop:?}"));
        let got = match &report.verdict {
            Verdict::Passed => End::Pass,
            Verdict::Violated { .. } => End::Violated,
            Verdict::InitError { message, .. }
            | Verdict::NextError { message, .. }
            | Verdict::InvariantError { message, .. } => match message {
                CheckError::Raised(TlcError::Module(_)) => End::Module,
                CheckError::Raised(TlcError::Assert(_)) => End::Assert,
                _ => End::Eval,
            },
            other => panic!("{name}: {other:?}"),
        };
        assert_eq!(
            (got, report.stats.generated, report.stats.distinct),
            (end, generated, distinct),
            "{name}: {:?}",
            report.verdict
        );
        report
    }

    #[track_caller]
    fn refuses(self) {
        let name = self.dir.display().to_string();
        let stop = self
            .run()
            .expect_err(&format!("{name}: expected Stop::Unsupported"));
        let inner = match &stop {
            Stop::Startup { stop, .. } => stop.as_ref(),
            other => other,
        };
        assert!(
            matches!(inner, Stop::Unsupported(_)),
            "{name}: expected Stop::Unsupported, got {stop:?}"
        );
    }

    #[track_caller]
    fn refuses_maybe_eval(self) {
        let name = self.dir.display().to_string();
        let stop = self
            .run()
            .expect_err(&format!("{name}: expected Stop::MaybeEval"));
        let inner = match &stop {
            Stop::Startup { stop, .. } => stop.as_ref(),
            other => other,
        };
        assert!(
            matches!(inner, Stop::MaybeEval(_)),
            "{name}: expected Stop::MaybeEval, got {stop:?}"
        );
    }
}

/// An entry of a recursive function reads the parameters of the INSTANCE it belongs to, each
/// passed once however deep the recursion goes
#[test]
fn a_recursive_function_reads_the_parameters_of_its_instance() {
    let model = |name: &str, uses: &str| {
        Model::new(
            name,
            "Integers, TLC",
            &format!(
                "VARIABLE x\nP(a) == INSTANCE Rec\nD(n) == n * 2\nO(f(_), b) == INSTANCE RecOp\n\
                 Init == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => {uses})"
            ),
            "",
        )
        .beside(
            "Rec",
            "CONSTANT a\n\
             f[i \\in 0..3] == IF i = 0 THEN a ELSE f[i - 1] + 1\n\
             g[i \\in 0..3, j \\in 0..1] == IF i = 0 THEN a + j ELSE g[i - 1, j] + 1\n\
             upto[i \\in 0..a] == IF i = 0 THEN {i} ELSE upto[i - 1] \\cup {i}\n\
             unread[i \\in 0..3] == IF i = 0 THEN 0 ELSE unread[i - 1] + 1\n\
             fails[i \\in BOOLEAN] == IF i THEN Assert(FALSE, \"boom\") ELSE fails[~i]",
        )
        .beside(
            "RecOp",
            "CONSTANTS f(_), b\n\
             h[i \\in 0..3] == IF i = 0 THEN f(b) ELSE f(h[i - 1]) + 1",
        )
    };
    let whole = "(0 :> 5 @@ 1 :> 6 @@ 2 :> 7 @@ 3 :> 8)";
    for (name, uses, prints) in [
        ("entry", "PrintT(P(5)!f[2])", vec!["7"]),
        ("whole", "PrintT(P(5)!f)", vec![whole]),
        (
            "tuple",
            "PrintT({P(n)!g[n, 1] : n \\in 1..2})",
            vec!["{3, 5}"],
        ),
        (
            "domain",
            "PrintT(P(x)!upto)",
            vec!["(0 :> {0} @@ 1 :> {0, 1})"],
        ),
        ("nested", "PrintT(P(P(2)!f[1])!f[P(0)!f[3]])", vec!["6"]),
        (
            "once",
            "PrintT(P(IF PrintT(\"arg\") THEN 5 ELSE 6)!f)",
            vec!["\"arg\"", whole],
        ),
        (
            "unread",
            "PrintT(P(1 \\div 0)!unread)",
            vec!["(0 :> 0 @@ 1 :> 1 @@ 2 :> 2 @@ 3 :> 3)"],
        ),
        (
            "within_let",
            "LET Q(a) == INSTANCE Rec IN PrintT(Q(5)!f)",
            vec![whole],
        ),
        (
            "operator",
            "PrintT(O(D, x + 1)!h)",
            vec!["(0 :> 4 @@ 1 :> 9 @@ 2 :> 19 @@ 3 :> 39)"],
        ),
    ] {
        let report = model(name, uses).ends(End::Pass, 4, 4);
        let printed: Vec<String> = report.prints.into_values().into_iter().flatten().collect();
        assert_eq!(printed, prints, "{name}");
    }
    let raised = "P(1)!fails = [i \\in {TRUE} |-> TRUE]";
    model("fails", raised).ends(End::Assert, 2, 2);
}

/// Walking a nested lazy filter over an unorderable lazy `UNION` preserves
/// `WalkFault::UnionOrder`, so enumerating either `UNION F1` or a nested filter `F2` over an
/// overlapping union refuses, while unenumerated/membership-only uses and strictly sorted
/// unions match TLC
#[test]
fn a_nested_lazy_filter_over_an_unorderable_union_preserves_union_order_refusal() {
    // Enumerating `{z \in UNION F1 : z > 0}` where `F1` is a lazy filter over an overlapping
    // lazy `UNION` refuses: TLC generates 7 states raw vs 6 once `USets` is converted in place
    Model::new(
        "nested_filter_union_enum_refusal",
        "Integers",
        "VARIABLE x\n\
         USets == UNION {SUBSET {1}, SUBSET {1, 2}}\n\
         F1 == {s \\in (USets \\cup {{3}}) : TRUE}\n\
         F2 == {z \\in UNION F1 : z > 0}\n\
         Init == x = 0\n\
         Next == x = 0 /\\ x' \\in F2",
        "",
    )
    .refuses();

    // Keeping `{z \in UNION F1 : z > 0}` unenumerated matches TLC (2 generated, 2 distinct)
    Model::new(
        "nested_filter_union_unenumerated_pass",
        "Integers, Sequences",
        "VARIABLE x\n\
         USets == UNION {SUBSET {1}, SUBSET {1, 2}}\n\
         F1 == {s \\in (USets \\cup {{3}}) : TRUE}\n\
         F2 == {z \\in UNION F1 : z > 0}\n\
         Init == x = 0\n\
         Next == x = 0 /\\ Len(<<F2>>) = 1 /\\ x' = 1",
        "",
    )
    .ends(End::Pass, 2, 2);

    // Enumerating a nested lazy filter over an overlapping union refuses (TLC generates 4 states
    // raw vs 3 once `U` is converted in place)
    Model::new(
        "nested_filter_enum_refusal",
        "Integers",
        "VARIABLE x\n\
         U == UNION {1..2, 2..3}\n\
         F1 == {a \\in (U \\X {1}) : a[1] > 0}\n\
         F2 == {b \\in F1 : b[1] > 1}\n\
         Init == x = <<0, 0>>\n\
         Next == x = <<0, 0>> /\\ x' \\in F2",
        "",
    )
    .refuses();

    // Membership-only check on a nested lazy filter does not enumerate the union; TLC passes (2, 1)
    Model::new(
        "nested_filter_member_only",
        "Integers",
        "VARIABLE x\n\
         U == UNION {1..2, 2..3}\n\
         F1 == {a \\in (U \\X {1}) : a[1] > 0}\n\
         F2 == {b \\in F1 : b[1] > 1}\n\
         Init == x = 0 /\\ LET g == F2 IN <<2, 1>> \\in g\n\
         Next == UNCHANGED x",
        "",
    )
    .ends(End::Pass, 2, 1);

    // Neighboring supported case: strictly sorted disjoint `UNION` inside a nested lazy filter
    // has a unique walk order and matches TLC (4 generated, 4 distinct)
    Model::new(
        "nested_filter_sorted_union_supported",
        "Integers",
        "VARIABLE x\n\
         U == UNION {1..2, 3..4}\n\
         F1 == {a \\in (U \\X {1}) : a[1] > 0}\n\
         F2 == {b \\in F1 : b[1] > 1}\n\
         Init == x = <<0, 0>>\n\
         Next == x = <<0, 0>> /\\ x' \\in F2",
        "",
    )
    .ends(End::Pass, 4, 4);
}

const ALL: &str = "Naturals, Integers, Sequences, FiniteSets, TLC, Functions, SequencesExt";

/// TLC folds a definition without parameters to its value before Init, so its disjuncts are no
/// two states
#[test]
fn a_constant_definition_never_forks() {
    Model::new(
        "constant",
        ALL,
        "VARIABLE x\nWrite == TRUE \\/ TRUE\nInit == Write /\\ x = 0\nNext == UNCHANGED x",
        "",
    )
    .ends(End::Pass, 2, 1);
}

/// A wide universal guard is decided member by member, not member within member
#[test]
fn a_wide_universal_guard_is_decided() {
    Model::new(
        "wide",
        ALL,
        "VARIABLE x\nInit == x = 0\nNext == (\\A i \\in 1..60000 : x # i) /\\ x' = 0",
        "",
    )
    .ends(End::Pass, 2, 1);
}

/// A value TLC cannot compare with the members of a set is an evaluation error, however deep
/// the test meets it
#[test]
fn a_member_of_another_kind_raises() {
    for (i, (test, end)) in [
        // Integers tests its own set in Java, whose errors exit 255
        (r#""a" \in Int"#, End::Module),
        (r#""a" \in Nat \cup {1}"#, End::Eval),
        (r#"<<"a", 1>> \in Nat \X Nat"#, End::Eval),
        (r#"{"a", "b"} \subseteq Int"#, End::Eval),
        (r#"[a |-> {"q"}] \in [a : SUBSET Int]"#, End::Eval),
    ]
    .into_iter()
    .enumerate()
    {
        Model::new(
            &format!("kind{i}"),
            ALL,
            &format!(
                "VARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => {test})"
            ),
            "",
        )
        .ends(end, 2, 2);
    }
}

/// TLC compares two sets as it tests a function for injectivity, so members it cannot order
/// raise there, and an `Append` of such a set never orders it
#[test]
fn a_set_tlc_cannot_order_raises_only_where_it_is_compared() {
    for (name, inv, end) in [
        ("injective", r#"IsInjective(<<{1, "a"}, {1}>>)"#, End::Eval),
        (
            "inverse",
            r#"AntiFunction(<<{1, "a"}, {1}>>) # <<>>"#,
            End::Eval,
        ),
        ("prefix", r#"IsPrefix(<<{1, "a"}>>, <<{1}>>)"#, End::Eval),
        (
            "append",
            r#"Append(<<>>, {{1, "a"}, {1}}) # <<>>"#,
            End::Pass,
        ),
    ] {
        let model = Model::new(
            name,
            ALL,
            &format!("VARIABLE x\nInit == x \\in {{0, 1}}\nNext == UNCHANGED x\nInv == {inv}"),
            "INVARIANT Inv",
        );
        let (generated, distinct) = if end == End::Pass { (4, 2) } else { (1, 1) };
        model.ends(end, generated, distinct);
    }
}

/// A set operation TLC cannot list stays unlisted until something lists it: a state a
/// constraint drops is never fingerprinted, and one it keeps is
#[test]
fn a_set_no_step_lists_never_raises() {
    let lazy = r"((SUBSET {0}) \cap ({0} \X {0}))";
    let next = |set: &str| {
        format!(
            "VARIABLES x, y\nInit == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {set}\n\
             Keep == x = 0\nStep == x' = 0"
        )
    };
    Model::new("dropped", ALL, &next(lazy), "CONSTRAINT Keep").ends(End::Pass, 2, 1);
    Model::new("refused", ALL, &next(lazy), "ACTION_CONSTRAINT Step").ends(End::Pass, 2, 1);
    Model::new("kept", ALL, &next(&format!("{lazy} \\cup {{}}")), "").ends(End::Eval, 2, 1);
    Model::new(
        "member",
        ALL,
        &format!(
            "VARIABLES x, y\nInit == x = 0 /\\ y = {{}}\n\
             Next == x = 0 /\\ x' = (IF {{}} \\in ({{{{}}}} \\cup {lazy}) THEN 1 ELSE 2) /\\ y' = {{}}"
        ),
        "",
    )
    .ends(End::Pass, 2, 2);
}

/// Listing a set whose members TLC cannot order is an evaluation error, but TLC prints the
/// operands of an operation it cannot list, so an override's message about one is still its own
#[test]
fn a_failed_listing_raises_where_tlc_lists() {
    for (i, (value, end)) in [
        (r"SubSeq(<<SUBSET {1, TRUE}>>, 2, 2)", End::Eval),
        (r"SubSeq(<<[a : {1, TRUE}]>>, 2, 2)", End::Eval),
        (r"SubSeq(<<Nat \cup {1, TRUE}>>, 2, 2)", End::Eval),
        (
            r"SubSeq(<<(SUBSET {1}) \cap (SUBSET {TRUE})>>, 2, 2)",
            End::Module,
        ),
        (r"Cardinality(<<((SUBSET {1}) \cup {TRUE})>>)", End::Module),
        (r"\A f \in [{1, TRUE} -> {1}] : f[1] = 1", End::Eval),
        (r"UNION {{s} : s \in (SUBSET {1}) \cup {1}}", End::Eval),
        (r"Permutations({1, TRUE})", End::Eval),
    ]
    .into_iter()
    .enumerate()
    {
        Model::new(
            &format!("listed{i}"),
            ALL,
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = {value}"),
            "",
        )
        .ends(end, 1, 1);
    }
    Model::new(
        "overlaid",
        ALL,
        "VARIABLE x\nInit == x = 0\n\
         Next == x' = ([y \\in {1, 2} |-> (SUBSET {1}) \\cup {1}] @@ (3 :> 4))[3]",
        "",
    )
    .ends(End::Pass, 3, 2);
}

/// `TLCGet("config")` names the search it runs in
#[test]
fn the_search_mode_is_a_string() {
    Model::new(
        "mode",
        ALL,
        "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1 /\\ TLCGet(\"config\").mode = \"bfs\"",
        "",
    )
    .ends(End::Pass, 3, 3);
}

/// A local copy of a module TLC gives Java methods is read as written when it defines none of
/// the operators those methods replace
#[test]
fn a_local_copy_without_java_operators_is_read_as_written() {
    for (module, defs, inv) in [
        ("Bags", "Foo(b) == 9", "Foo(1) = 9"),
        ("Functions", "Range2(f) == 7", "Range2(<<1>>) = 7"),
        ("Json", "Zed(f) == ToString(f)", r#"Zed(1) = "1""#),
    ] {
        let model = |inv: &str| {
            Model::new(
                module,
                &format!("Integers, TLC, {module}"),
                &format!("VARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0 /\\ {inv}"),
                "INVARIANT Inv",
            )
            .beside(module, defs)
        };
        model(inv).ends(End::Pass, 2, 1);
        model(&format!("~({inv})")).ends(End::Violated, 1, 1);
    }
    // a `.cfg` operator replacement of a pure-TLA+ operator from a source-only local copy of a
    // Java-backed module applies to internal calls inside a `LET INSTANCE` while direct `H!Op`
    // calls still read the local copy's own body, matching TLC
    let let_override = |inv: &str| {
        Model::new(
            "bitwise_let_cfg",
            "Integers, TLC, Bitwise",
            &format!(
                "VARIABLE x\nRepl(a) == a + 10\nInit == x = 0\nNext == x' = x\n\
                 Inv == LET H == INSTANCE Bitwise IN {inv}"
            ),
            "INVARIANT Inv\nCONSTANT Op <- Repl",
        )
        .beside("Bitwise", "Op(a) == a + 1\nUse(n) == Op(n)")
    };
    let_override("H!Op(0) = 1 /\\ H!Use(0) = 10").ends(End::Pass, 2, 1);
    let_override("H!Use(0) # 10").ends(End::Violated, 1, 1);
}

/// A kept lazy `\cap` or `\` walks one member at a time in assignments, filters, emptiness
/// checks and `\subseteq`, yielding prefix elements and stopping early just as TLC does, while
/// normalized enumerators (`\E`, `\A`, `CHOOSE`, `{e : x \in S}`) still materialize and raise
#[test]
fn lazy_cap_and_diff_walk_prefixes_and_stop_early() {
    let cap = r#"((SUBSET {0}) \cap (SUBSET {"a"}))"#;
    let diff = r#"((SUBSET {0}) \ {{"a"}})"#;
    let inv = "INVARIANT Inv";
    for (tag, set) in [("cap", cap), ("diff", diff)] {
        // Next assignment yields {} first and violates Inv without reaching {0}
        Model::new(
            &format!("next_{tag}_inv"),
            ALL,
            &format!("VARIABLE x\nInit == x = {{1}}\nNext == x' \\in {set}\nInv == x # {{}}"),
            inv,
        )
        .ends(End::Violated, 2, 2);
        // Without Inv, Next generates x = {} before hitting the error on {0}
        Model::new(
            &format!("next_{tag}_no_inv"),
            ALL,
            &format!("VARIABLE x\nInit == x = {{1}}\nNext == x' \\in {set}"),
            "",
        )
        .ends(End::Eval, 2, 2);
        // Init assignment yields {} first and violates Inv
        Model::new(
            &format!("init_{tag}_inv"),
            ALL,
            &format!("VARIABLE x\nInit == x \\in {set}\nNext == UNCHANGED x\nInv == x # {{}}"),
            inv,
        )
        .ends(End::Violated, 1, 1);
        // Without Inv, Init admits x = {} before hitting the error on {0}
        Model::new(
            &format!("init_{tag}_no_inv"),
            ALL,
            &format!("VARIABLE x\nInit == x \\in {set}\nNext == UNCHANGED x"),
            "",
        )
        .ends(End::Eval, 1, 1);
        // Lazy filter over a failing \cap / \ yields {} first
        Model::new(
            &format!("filter_{tag}"),
            ALL,
            &format!(
                "VARIABLE x\nInit == x = {{1}}\nNext == x' \\in {{y \\in {set} : TRUE}}\nInv == x # {{}}"
            ),
            inv,
        )
        .ends(End::Violated, 2, 2);
        // Product emptiness checks first factor's first member {} then stops at empty {}
        Model::new(
            &format!("empty_prod_{tag}"),
            ALL,
            &format!(
                "VARIABLE x\nInit == x = 0\nNext == x' = 1 /\\ (\\E p \\in {set} \\X {{}} : TRUE)"
            ),
            "",
        )
        .ends(End::Pass, 1, 1);
        // Subseteq stops at {} (not in {{1}}) without reaching {0}
        Model::new(
            &format!("subseteq_{tag}"),
            ALL,
            &format!(
                "VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == ~({set} \\subseteq {{{{1}}}})"
            ),
            inv,
        )
        .ends(End::Pass, 2, 1);
        // Nested \cap emptiness stops at {} without reaching {0}
        Model::new(
            &format!("nested_cap_{tag}"),
            ALL,
            &format!(
                "VARIABLE x\nInit == x = 0\nNext == x' = 1 /\\ (\\E p \\in ({set} \\cap (SUBSET {{1}})) \\X {{}} : TRUE)"
            ),
            "",
        )
        .ends(End::Pass, 1, 1);
    }
    // Nested \ emptiness stops at {} without reaching {0}
    Model::new(
        "nested_diff_cap",
        ALL,
        &format!(
            "VARIABLE x\nInit == x = 0\nNext == x' = 1 /\\ (\\E p \\in ({cap} \\ {{{{1}}}}) \\X {{}} : TRUE)"
        ),
        "",
    )
    .ends(End::Pass, 1, 1);
    // Normalized enumerators still call toSetEnum and raise TLC's error
    for (name, expr) in [
        ("exists", format!(r"\E y \in {cap} : y = {{}}")),
        ("forall", format!(r"~(\A y \in {cap} : y # {{}})")),
        ("choose", format!(r"(CHOOSE y \in {cap} : y = {{}}) = {{}}")),
    ] {
        Model::new(
            &format!("norm_{name}"),
            ALL,
            &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}"),
            inv,
        )
        .ends(End::Eval, 1, 1);
    }
    // early-stopping `\subseteq` over products, record sets, and function sets with a lazy `\cap`
    // or `\` factor refuses safely instead of raising a full-listing error
    for (name, expr) in [
        (
            "subseteq_prod_cap",
            format!(r"~(({cap} \X {{0, 1}}) \subseteq {{<<{{1}}, 0>>}})"),
        ),
        (
            "subseteq_prod_diff",
            format!(r"~(({diff} \X {{0, 1}}) \subseteq {{<<{{1}}, 0>>}})"),
        ),
        (
            "subseteq_rec_cap",
            format!(r"~(([a : {cap}, b : {{0, 1}}]) \subseteq {{[a |-> {{1}}, b |-> 0]}})"),
        ),
        (
            "subseteq_fun_cap",
            format!(r"~(([{{0}} -> {cap}]) \subseteq {{[i \in {{0}} |-> {{1}}]}})"),
        ),
    ] {
        Model::new(
            name,
            ALL,
            &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}"),
            inv,
        )
        .refuses_maybe_eval();
    }
    // emptiness checks over `\cap` / `\` wrapping lazy products and record sets also refuse safely
    for (name, expr) in [
        (
            "empty_cap_prod",
            format!(r"((({cap} \X {{0, 1}}) \cap ((SUBSET {{1}}) \X {{0}})) \X {{}}) = {{}}"),
        ),
        (
            "empty_diff_prod",
            format!(r"((({cap} \X {{0, 1}}) \ {{<<{{1}}, 0>>}}) \X {{}}) = {{}}"),
        ),
        (
            "empty_cap_rec",
            format!(
                r"((([a : {cap}, b : {{0, 1}}]) \cap [a : SUBSET {{1}}, b : {{0}}]) \X {{}}) = {{}}"
            ),
        ),
    ] {
        Model::new(
            name,
            ALL,
            &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}"),
            inv,
        )
        .refuses();
    }
    // non-enumerable factors still fail at enumerator construction, matching TLC
    for (name, expr) in [
        (
            "subseteq_prod_non_enum",
            format!(r"(Nat \X {cap}) \subseteq {{}}"),
        ),
        (
            "subseteq_rec_non_enum",
            format!(r"[a : Nat, b : {cap}] \subseteq {{}}"),
        ),
        (
            "subseteq_fun_non_enum",
            r"[{0} -> Nat] \subseteq {}".to_string(),
        ),
    ] {
        Model::new(
            name,
            ALL,
            &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}"),
            inv,
        )
        .ends(End::Eval, 1, 1);
    }
    // empty products, record sets, and function sets with a non-enumerable factor return
    // `EMPTY_ENUMERATION` before constructing an enumerator, matching TLC
    for (name, expr) in [
        ("empty_prod_nat_subseteq", r"(Nat \X {}) \subseteq {}"),
        ("empty_fun_nat_subseteq", r"[Nat -> {}] \subseteq {}"),
        ("empty_rec_nat_subseteq", r"[a : Nat, b : {}] \subseteq {}"),
        ("empty_fun_nat_in_subset", r"([Nat -> {}]) \in SUBSET {}"),
        ("empty_cap_prod_nat", r"((Nat \X {}) \cap {<<1, 1>>}) = {}"),
        ("empty_union_prod_nat", r"(UNION {Nat \X {}}) = {}"),
    ] {
        Model::new(
            name,
            ALL,
            &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}"),
            inv,
        )
        .ends(End::Pass, 2, 1);
    }
    // listing a record set with two failing fields steps the last sorted (intern-ranked) field
    // first, matching `SetOfRcdsValue$Enumerator.nextElement`
    let cap_b = r#"((SUBSET {0}) \cap (SUBSET {"b"}))"#;
    let rec_inv = format!(r#"[b : {cap_b}, a : {cap}] = {{[a |-> {{}}, b |-> {{}}]}}"#);
    let report_ab = Model::new(
        "rec_part_error_ab",
        ALL,
        &format!("VARIABLE x\nInit == x = [a |-> 0]\nNext == UNCHANGED x\nInv == {rec_inv}"),
        inv,
    )
    .ends(End::Eval, 1, 1);
    let Verdict::InvariantError { message, .. } = &report_ab.verdict else {
        unreachable!()
    };
    assert!(
        message.to_string().contains("\"b\""),
        "expected field b (last sorted) to fail first: {message}"
    );
    let report_ba = Model::new(
        "rec_part_error_ba",
        ALL,
        &format!("VARIABLE x\nInit == x = [b |-> 0]\nNext == UNCHANGED x\nInv == {rec_inv}"),
        inv,
    )
    .ends(End::Eval, 1, 1);
    let Verdict::InvariantError { message, .. } = &report_ba.verdict else {
        unreachable!()
    };
    assert!(
        message.to_string().contains("\"a\""),
        "expected field a (last sorted) to fail first: {message}"
    );
}
