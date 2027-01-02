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
    environment: Vec<(String, String)>,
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
        Self {
            dir,
            environment: vec![("a_key".into(), "1".into())],
        }
    }

    fn in_environment(mut self, environment: Vec<(String, String)>) -> Self {
        self.environment = environment;
        self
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
        let inputs = CapturedInputs::with_environment(self.environment.clone());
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
            Verdict::NextError { message, .. } | Verdict::InvariantError { message, .. } => {
                match message {
                    CheckError::Raised(TlcError::Module(_)) => End::Module,
                    CheckError::Raised(TlcError::Assert(_)) => End::Assert,
                    _ => End::Eval,
                }
            }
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
    fn refuses_maybe_eval(self) {
        let name = self.dir.display().to_string();
        let stop = self
            .run()
            .expect_err(&format!("{name}: expected Stop::MaybeEval"));
        assert!(
            matches!(stop, Stop::MaybeEval(_)),
            "{name}: expected Stop::MaybeEval, got {stop:?}"
        );
    }

    #[track_caller]
    fn refuses(self) {
        let name = self.dir.display().to_string();
        let stop = self
            .run()
            .expect_err(&format!("{name}: expected Stop::Unsupported"));
        assert!(
            matches!(stop, Stop::Unsupported(_)),
            "{name}: expected Stop::Unsupported, got {stop:?}"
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

/// TLC evaluates the entries of a function it keeps unbuilt where an operation applies or
/// builds it, so what they print comes out there, once for each time
#[test]
fn a_function_kept_unbuilt_prints_its_entries_where_tlc_builds_it() {
    let model = |name: &str, step: &str| {
        Model::new(
            name,
            "Integers, TLC",
            &format!(
                "VARIABLES x, y\n\
                 f[i \\in 0..2] == IF PrintT(i) /\\ i = 0 THEN 4 ELSE f[i - 1] + 1\n\
                 L(a) == LET r[i \\in 0..2] == IF PrintT(i) /\\ i = 0 THEN a ELSE r[i - 1] + 1 IN r\n\
                 g == [i \\in 0..2 |-> IF PrintT(i) THEN i + x + 4 ELSE 0]\n\
                 Use(h) == PrintT(h[2]) /\\ PrintT(h) /\\ h = h\n\
                 Same(h) == h[2] = 6 /\\ h = h\n\
                 Twice(h) == Same(h) /\\ h = h /\\ h[2] = 6\n\
                 Init == x = 0 /\\ y = 0\n\
                 Next == x = 0 /\\ x' = 1 /\\ {step}"
            ),
            "",
        )
    };
    const WHOLE: &str = "(0 :> 4 @@ 1 :> 5 @@ 2 :> 6)";
    let whole = |prints: &[&str]| prints.iter().map(|p| p.replace('W', WHOLE)).collect();
    for (name, step, prints) in [
        ("applied", "y' = 0 /\\ PrintT(f[2])", "2 1 0 6"),
        ("printed", "y' = 0 /\\ PrintT(f)", "0 1 0 2 1 0 W"),
        (
            "named",
            "y' = 0 /\\ LET h == L(4) IN PrintT(h) /\\ PrintT(h)",
            "0 1 0 2 1 0 W 0 1 0 2 1 0 W",
        ),
        ("passed", "y' = 0 /\\ Use(g)", "2 6 0 1 2 W 0 1 2"),
        (
            "updated",
            "y' = 0 /\\ PrintT([L(4) EXCEPT ![1] = 5])",
            "1 0 0 1 0 2 1 0 W",
        ),
        (
            "stored",
            "y' = L(4) /\\ PrintT(y')",
            "0 1 0 2 1 0 W 0 1 0 2 1 0",
        ),
        (
            "shared with the definition",
            "y' = 0 /\\ Same(f) /\\ f[2] = 6",
            "2 1 0 0 1 0 2 1 0",
        ),
        (
            "shared with an argument",
            "y' = 0 /\\ Twice(L(4))",
            "2 1 0 0 1 0 2 1 0",
        ),
    ] {
        let report = model(name, step).ends(End::Pass, 2, 2);
        let printed: Vec<String> = report.prints.into_values().into_iter().flatten().collect();
        let expected: Vec<String> = whole(&prints.split(' ').collect::<Vec<_>>());
        assert_eq!(printed, expected, "{name}");
    }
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

/// A universal quantifier whose body is a guard walks wide domains without growing the Rust
/// stack for every member
#[test]
fn a_wide_universal_guard_is_decided() {
    Model::new(
        "wide",
        "Integers",
        "VARIABLE x\nInit == x = 0\nNext == (\\A i \\in 1..60000 : x # i) /\\ x' = 0",
        "",
    )
    .ends(End::Pass, 2, 1);
}

/// `TLCGet("config")` names the search it runs in, and TLC creates `"bfs"` before evaluating
/// the spec even when the spec never mentions `config` or `mode`
#[test]
fn the_search_mode_is_a_string() {
    Model::new(
        "mode",
        "Integers, TLC",
        "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1 /\\ TLCGet(\"config\").mode = \"bfs\"",
        "",
    )
    .ends(End::Pass, 3, 3);
    Model::new(
        "mode_intern_order",
        "Integers, Sequences",
        "VARIABLE x\n\
         Init == x = \"\"\n\
         Next == x = \"\" /\\ x' = CHOOSE y \\in {\"b\" \\o \"fz\", \"b\" \\o \"fs\"} : TRUE\n\
         Inv == x # (\"b\" \\o \"fz\")",
        "INVARIANT Inv",
    )
    .ends(End::Pass, 2, 2);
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

/// TLC's Java methods replace the operators of a local copy that defines them, whatever the copy
/// says of them
#[test]
fn a_local_copy_of_java_operators_keeps_the_java() {
    for (name, inv, end, generated) in [
        ("java_extends", "IsABag([a |-> 1])", End::Pass, 2),
        ("java_extends_not", "~IsABag([a |-> 1])", End::Violated, 1),
        ("java_count", "~IsABag([a |-> 0])", End::Pass, 2),
    ] {
        let model = Model::new(
            name,
            "Integers, Bags",
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0 /\\ {inv}"),
            "INVARIANT Inv",
        );
        fs::write(
            model.dir.join("Bags.tla"),
            "---- MODULE Bags ----\nIsABag(B) == FALSE\n====\n",
        )
        .unwrap();
        model.ends(end, generated, 1);
    }
}

/// The first call of an IOUtils method interns the environment's names, so a constant
/// definition nothing uses orders the strings a later one makes. TLC runs it at startup all
/// the same, and one whose method it never enters interns nothing
#[test]
#[cfg(unix)]
fn an_unused_definition_that_calls_io_utils_interns_the_environment() {
    let environment = || {
        (0..40)
            .map(|i| (format!("WS_TEST_{i}"), "1".to_string()))
            .chain([("z_key".into(), "1".into()), ("a_key".into(), "2".into())])
            .collect()
    };
    let names = r#"A1 == "z" \o "_key" A2 == "a" \o "_key""#;
    let model = |name: &str, body: String| {
        Model::new(
            name,
            "Naturals, TLC, IOUtils, Sequences, SequencesExt",
            &format!(
                "{body}\nASSUME PrintT(SetToSeq({{A1, A2}}))\nVARIABLE x\nInit == x = 0\nNext == x' = x"
            ),
            "",
        )
    };
    let environment_first = r#"<<"a_key", "z_key">>"#;
    let made_first = r#"<<"z_key", "a_key">>"#;
    for (name, definition, want) in [
        ("env_call", r#"N == atoi("1")"#, environment_first),
        (
            "env_let",
            r#"N == LET k == atoi("1") IN k + 1"#,
            environment_first,
        ),
        (
            "env_operator",
            r#"P(s) == atoi(s) N == P("3")"#,
            environment_first,
        ),
        (
            "env_function",
            r#"N == [i \in {1} |-> atoi("1")]"#,
            environment_first,
        ),
        ("env_error", r#"N == atoi("bad")"#, environment_first),
        ("env_argument_error", r#"N == atoi(1 + "a")"#, made_first),
        (
            "env_branch",
            r#"N == IF 1 = 2 THEN atoi("1") ELSE 0"#,
            made_first,
        ),
        ("env_parameter", "N(s) == atoi(s)", made_first),
        ("env_none", "N == 1", made_first),
    ] {
        let report = model(name, format!("{definition}\n{names}"))
            .in_environment(environment())
            .ends(End::Pass, 2, 1);
        assert_eq!(report.prints.values().concat(), [want], "{name}");
    }
    let report = model("env_after", format!("{names}\nN == atoi(\"1\")"))
        .in_environment(environment())
        .ends(End::Pass, 2, 1);
    assert_eq!(report.prints.values().concat(), [made_first]);
}

/// Names whose hashes collide in Java leave the environment's order unknown, which refuses the
/// two strings it would order and nothing else
#[test]
#[cfg(unix)]
fn an_unknown_environment_order_refuses_only_what_it_orders() {
    let environment = || {
        (0..16)
            .map(|i| {
                let name = (0..4).map(|bit| if i & (1 << bit) == 0 { "Aa" } else { "BB" });
                (name.collect(), "1".to_string())
            })
            .chain([("z_key".into(), "1".into()), ("a_key".into(), "2".into())])
            .chain((0..40).map(|i| (format!("WS_TEST_{i}"), "1".to_string())))
            .collect()
    };
    let model = |name: &str, assume: &str| {
        Model::new(
            name,
            "Naturals, TLC, IOUtils, Sequences, SequencesExt",
            &format!(
                "N == atoi(\"1\")\nASSUME {assume}\nVARIABLE x\nInit == x = 0\nNext == x' = x"
            ),
            "",
        )
        .in_environment(environment())
    };
    model(
        "env_unknown_order",
        r#"PrintT(SetToSeq({"z" \o "_key", "a" \o "_key"}))"#,
    )
    .refuses();
    model("env_unknown_unread", "N = 1").ends(End::Pass, 2, 1);
}

/// `SetCupValue.isEmpty()` opens both enumerators before short-circuiting on the left side,
/// and `SetCapValue`/`SetDiffValue`/`UnionValue` check `elements().nextElement() == null`
#[test]
fn lazy_cup_cap_diff_and_union_emptiness_match_tlc() {
    let check_inv = |name: &str, ext: &str, inv: &str, end: End, generated: u64, distinct: u64| {
        Model::new(
            name,
            ext,
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == {inv}"),
            "INVARIANT Inv",
        )
        .ends(end, generated, distinct);
    };

    // opening both sides of `SetCupValue$Enumerator` forces `SUBSET {x, "a"}` to normalize
    for (name, inv) in [
        (
            "cup_sub_prod",
            r#"(((SUBSET {x, "a"}) \cup {{1}}) \X {}) = {}"#,
        ),
        (
            "cup_sub_prod_rhs",
            r#"(({{1}} \cup (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
        (
            "cup_sub_recset",
            r#"[a : ((SUBSET {x, "a"}) \cup {{1}}), b : {}] = {}"#,
        ),
        (
            "cup_sub_funset",
            r#"[((SUBSET {x, "a"}) \cup {{1}}) -> {}] = {}"#,
        ),
        (
            "cup_sub_card",
            r#"Cardinality((((SUBSET {x, "a"}) \cup {{1}}) \X {})) = 0"#,
        ),
        (
            "cup_sub_subseteq",
            r#"(((SUBSET {x, "a"}) \cup {{1}}) \X {}) \subseteq {}"#,
        ),
        ("cup_nat_prod", r#"(({{1}} \cup Nat) \X {}) = {}"#),
        (
            "cup_diff_lhs_fail",
            r#"((((SUBSET {x}) \ (SUBSET {"a"})) \cup (SUBSET {1})) \X {}) = {}"#,
        ),
        (
            "cap_bad_lhs",
            r#"(((SUBSET {x, "a"}) \cap (SUBSET {})) \X {}) = {}"#,
        ),
        ("cap_nat_rhs", r#"(((SUBSET {0}) \cap Nat) \X {}) = {}"#),
        ("diff_bad_lhs", r#"(((SUBSET {x, "a"}) \ {}) \X {}) = {}"#),
        (
            "diff_bad_rhs_nonempty",
            r#"((({1}) \ (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
        (
            "union_bad_member",
            r#"((UNION {SUBSET {x, "a"}}) \X {}) = {}"#,
        ),
    ] {
        check_inv(name, "Naturals, FiniteSets", inv, End::Eval, 1, 1);
    }

    // short-circuiting after both enumerators open: left side yields a member before the right
    // diff advances; empty `[Nat -> {}]` returns `EMPTY_ENUMERATION` before touching `Nat`
    for (name, inv) in [
        (
            "cup_diff_rhs_ok",
            r#"(({{1}} \cup ((SUBSET {x}) \ (SUBSET {"a"}))) \X {}) = {}"#,
        ),
        (
            "cup_sub_diff_rhs_ok",
            r#"(((SUBSET {1}) \cup ((SUBSET {x}) \ (SUBSET {"a"}))) \X {}) = {}"#,
        ),
        (
            "cup_sub_empty_simpl",
            r#"(((SUBSET {x, "a"}) \cup {}) \X {}) = {}"#,
        ),
        (
            "cup_empty_funset_ok",
            r#"(([Nat -> {}] \cup {{1}}) \X {}) = {}"#,
        ),
        (
            "cap_ok_lhs",
            r#"(((SUBSET {}) \cap (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
        (
            "diff_empty_lhs_ok",
            r#"(({} \ (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
    ] {
        check_inv(name, "Naturals, FiniteSets", inv, End::Pass, 2, 1);
    }
}

/// TLC can fault while advancing before returning the first tuple, record or function.
/// A lazy component whose filter can raise makes that step uncertain even when TLC happens to
/// pass
#[test]
fn lazy_enumerator_read_ahead_stops_only_when_advanced() {
    let model = |name, next: &str| {
        Model::new(
            name,
            "Integers, FiniteSets",
            &format!(
                r#"VARIABLE x
                   Init == x = 0
                   F == {{s \in SUBSET {{x}} : IF s = {{}} THEN TRUE ELSE 1 \div 0 = 0}}
                   {next}"#
            ),
            "",
        )
    };
    let compound = |name, set: &str| {
        model(
            name,
            &format!(r"Next == x' \in ((({set}) \cup (SUBSET {{1}})) \X {{}})"),
        )
    };
    for (name, set) in [
        ("lazy_product", r"{0} \X F"),
        ("lazy_record", "[a : F]"),
        ("lazy_function", "[{0} -> F]"),
        ("lazy_interval_function", "[1..1 -> F]"),
        ("nested_product", r"{0} \X ({1} \X F)"),
        ("union_product", r"UNION {({0} \X F)}"),
        // the one member of the last factor is its last, so TLC steps the filter
        ("lazy_left_exhausted", r"F \X {0}"),
    ] {
        compound(name, set).refuses_maybe_eval();
    }
    for (name, set) in [
        ("passing_filter", r"{0} \X {s \in SUBSET {x} : TRUE}"),
        ("empty_domain", "[{} -> F]"),
        ("empty_interval", "[1..0 -> F]"),
        ("empty_product", r"F \X {}"),
        // TLC steps the last factor alone until it is exhausted
        ("lazy_left", r"F \X {0, 1}"),
        ("lazy_left_nested", r"F \X ({0, 1} \X {2})"),
        ("simple_product", r"{0} \X (SUBSET {x})"),
        ("simple_record", "[a : SUBSET (x..1)]"),
        ("simple_function", "[1..2 -> {x}]"),
    ] {
        compound(name, set).ends(End::Pass, 1, 1);
    }
    compound("opening_error", r#"{0} \X (SUBSET {x, "a"})"#).ends(End::Eval, 1, 1);
    model(
        "unadvanced_right",
        r"Next == x' \in (((SUBSET {1}) \cup ({0} \X F)) \X {})",
    )
    .ends(End::Pass, 1, 1);

    for (name, guard) in [
        ("sized_union", "Cardinality(U) = 2"),
        (
            "compared_union",
            r"({{x, x + 1}} \X {x}) \subseteq {<<U, x>>}",
        ),
        (
            "nested_union",
            r"IsFiniteSet((({0} \X ({0} \X ((SUBSET {}) \cup (UNION SUBSET {U})))) \cup (SUBSET {1})) \X {})",
        ),
    ] {
        model(
            name,
            &format!(
                r#"Check(U) == /\ {guard}
                           /\ x' \in ((({{2}} \X (F \X U)) \cup (SUBSET {{1}})) \X {{}})
               Next == Check(UNION SUBSET {{x, x + 1}})"#
            ),
        )
        .refuses_maybe_eval();
    }
}

/// Opening a product on the unused side of a union must leave the filter untouched
#[test]
fn unadvanced_product_preserves_registers_and_prints_nothing() {
    let report = Model::new(
        "unadvanced_effect",
        "Integers, FiniteSets, TLC",
        r#"VARIABLE x
           Init == x = 0
           G == {s \in SUBSET (x..63) : PrintT(s) /\ TLCSet(1, 42)}
           Next ==
               /\ TLCSet(1, 7)
               /\ IsFiniteSet((((SUBSET {1}) \cup ({0} \X ((SUBSET {x, x + 1}) \cup G))) \X {}))
               /\ TLCGet(1) = 7
               /\ x' = x"#,
        "",
    )
    .ends(End::Pass, 2, 1);
    assert!(report.prints.is_empty());
}
