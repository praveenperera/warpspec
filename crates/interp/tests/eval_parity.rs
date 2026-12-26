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

/// `SortSeq` and integer comparisons format invalid arguments before constructing module
/// `EvalException`, so incomparable sets like `{1, TRUE}` raise exit 75 while printable
/// non-integers like `"a"` or non-booleans like `1` raise exit 255
#[test]
fn sortseq_and_integer_comparison_exception_classes_match_tlc() {
    for (name, next, end, generated, distinct) in [
        (
            "sortseq_incomp_cmp",
            "x' = Len(SortSeq(<<1, {1, TRUE}>>, LAMBDA y, z : y < z))",
            End::Eval,
            1,
            1,
        ),
        (
            "sortseq_str_cmp",
            "x' = Len(SortSeq(<<1, \"a\">>, LAMBDA y, z : y < z))",
            End::Module,
            1,
            1,
        ),
        (
            "sortseq_incomp_ret",
            "x' = Len(SortSeq(<<1, 2>>, LAMBDA y, z : {1, TRUE}))",
            End::Eval,
            1,
            1,
        ),
        (
            "sortseq_int_ret",
            "x' = Len(SortSeq(<<1, 2>>, LAMBDA y, z : 1))",
            End::Module,
            1,
            1,
        ),
        (
            "sortseq_assert_cmp",
            "x' = Len(SortSeq(<<1, 2>>, LAMBDA y, z : Assert(FALSE, \"boom\")))",
            End::Assert,
            1,
            1,
        ),
        (
            "sortseq_nonseq_int",
            "x' = Len(SortSeq(1, LAMBDA y, z : y < z))",
            End::Module,
            1,
            1,
        ),
        (
            "sortseq_nonseq_incomp",
            "x' = Len(SortSeq({1, TRUE}, LAMBDA y, z : y < z))",
            End::Eval,
            1,
            1,
        ),
        (
            "mod_int_lt_incomp",
            "x' = IF 1 < {1, TRUE} THEN 1 ELSE 0",
            End::Eval,
            1,
            1,
        ),
        (
            "mod_int_lt_str",
            "x' = IF 1 < \"a\" THEN 1 ELSE 0",
            End::Module,
            1,
            1,
        ),
        (
            "sortseq_ok",
            "x' = Head(SortSeq(<<3, 1, 2>>, LAMBDA y, z : y < z))",
            End::Pass,
            3,
            2,
        ),
    ] {
        Model::new(
            name,
            "Integers, Sequences, TLC",
            &format!("VARIABLE x\nInit == x = 0\nNext == {next}"),
            "",
        )
        .ends(end, generated, distinct);
    }
}

/// `SetOfTuplesValue$Enumerator`, `SetOfRcdsValue$Enumerator`, and `SetOfFcnsValue$Enumerator`
/// read ahead inside `nextElement()` before returning their first element, including odometer
/// carries across single-element factors and nested enumerators; field-order-dependent multi-field
/// record-set read-ahead refuses cleanly
#[test]
fn product_recset_and_funset_enumerator_readahead_matches_tlc() {
    let model = |name: &str, expr: &str| {
        Model::new(
            name,
            "Integers",
            &format!(
                "VARIABLE x\n\
                 Init == x = 0\n\
                 F == {{s \\in SUBSET {{x}} : IF s = {{}} THEN TRUE ELSE 1 \\div 0 = 0}}\n\
                 F2 == {{s \\in SUBSET {{0, 1}} : IF s = {{}} \\/ s = {{0}} THEN TRUE ELSE 1 \\div 0 = 0}}\n\
                 Next == x' \\in ({expr})"
            ),
            "",
        )
    };

    // read-ahead hits `F`'s second element (or `F2`'s third element when nested) -> exit 75
    for (name, expr) in [
        ("prod_right_f", r#"(({0} \X F) \cup (SUBSET {1})) \X {}"#),
        ("prod_left_f", r#"((F \X {0}) \cup (SUBSET {1})) \X {}"#),
        (
            "prod_middle_f",
            r#"(({0} \X F \X {0}) \cup (SUBSET {1})) \X {}"#,
        ),
        ("rec_single_f", r#"(([a : F]) \cup (SUBSET {1})) \X {}"#),
        (
            "rec_two_left_f",
            r#"(([a : F, b : {0}]) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "rec_two_right_f",
            r#"(([a : {0}, b : F]) \cup (SUBSET {1})) \X {}"#,
        ),
        ("fun_single_f", r#"(([{0} -> F]) \cup (SUBSET {1})) \X {}"#),
        ("fun_two_f", r#"(([{0, 1} -> F]) \cup (SUBSET {1})) \X {}"#),
        (
            "nested_prod_f2",
            r#"(({0} \X ({1} \X F2)) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "nested_fun_f2",
            r#"(([{0} -> ({1} \X F2)]) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "cup_rhs_prod_f",
            r#"((SUBSET {1}) \cup (({0} \X F) \X {1})) \X {}"#,
        ),
        (
            "prod_cup_sub_f",
            r#"(({0} \X (F \cup (SUBSET {1}))) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "prod_cap_f",
            r#"(({0} \X (F \cap SUBSET {0})) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "prod_diff_f",
            r#"(({0} \X (F \ {{1}})) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "prod_union_f",
            r#"(({0} \X (UNION {F})) \cup (SUBSET {1})) \X {}"#,
        ),
    ] {
        model(name, expr).ends(End::Eval, 1, 1);
    }

    // read-ahead stops on a multi-element factor, empty function domain, or `F2`'s 2nd element
    for (name, expr) in [
        (
            "prod_left_f_two_right",
            r#"((F \X {0, 1}) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "prod_middle_f_two_right",
            r#"(({0} \X F \X {0, 1}) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "fun_empty_dom_f",
            r#"(([{} -> F]) \cup (SUBSET {1})) \X {}"#,
        ),
        ("prod_right_f2", r#"(({0} \X F2) \cup (SUBSET {1})) \X {}"#),
        ("prod_left_f2", r#"((F2 \X {0}) \cup (SUBSET {1})) \X {}"#),
        ("rec_single_f2", r#"(([a : F2]) \cup (SUBSET {1})) \X {}"#),
        (
            "fun_single_f2",
            r#"(([{0} -> F2]) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "fun_two_f2",
            r#"(([{0, 1} -> F2]) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "prod_cup_enum_f",
            r#"(({0} \X (F \cup {1})) \cup (SUBSET {1})) \X {}"#,
        ),
    ] {
        model(name, expr).ends(End::Pass, 1, 1);
    }

    // `[a : F, b : {0, 1}]` depends on which field TLC interned last, so refuse cleanly
    for (name, expr) in [
        (
            "rec_order_left_f",
            r#"(([a : F, b : {0, 1}]) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "rec_order_right_f",
            r#"(([a : {0, 1}, b : F]) \cup (SUBSET {1})) \X {}"#,
        ),
    ] {
        model(name, expr).refuses_maybe_eval();
    }
}

/// Caching a `UnionValue` or `SetCupValue` in place via `Cardinality` drops repeated entries
/// during `elements()`, causing an enclosing product odometer to carry into a faulting factor;
/// untracked lazy containers with repeats refuse cleanly instead of falsely passing
#[test]
fn cached_lazy_listings_and_untracked_repeat_carries_match_tlc() {
    let check_model = |name: &str, defs: &str| {
        Model::new(
            name,
            "Integers, FiniteSets",
            &format!(
                "VARIABLE x\n\
                 Init == x = 0\n\
                 F == {{s \\in SUBSET {{x}} : IF s = {{}} THEN TRUE ELSE 1 \\div 0 = 0}}\n\
                 {defs}"
            ),
            "",
        )
    };

    // the first product checks for repeats without listing U in place. Only an
    // explicit size check drops the repeated entries before the next product
    for (name, operand, cache, end) in [
        ("ProbeUnion", "UNION SUBSET {x, x + 1}", "", End::Pass),
        ("ProbeCup", r"(SUBSET {x}) \cup (SUBSET {x})", "", End::Pass),
        (
            "ProbeThenCache",
            "UNION SUBSET {x, x + 1}",
            r"/\ Cardinality(U) = 2",
            End::Eval,
        ),
    ] {
        check_model(
            name,
            &format!(
                r#"Check(U) ==
                    /\ IsFiniteSet(
                         (({{0}} \X ({{0}} \X ((SUBSET {{}}) \cup (UNION SUBSET {{U}}))))
                          \cup (SUBSET {{1}})) \X {{}})
                    {cache}
                    /\ x' \in ((({{2}} \X (F \X U)) \cup (SUBSET {{1}})) \X {{}})
                   Next == Check({operand})"#
            ),
        )
        .ends(end, 1, 1);
    }

    // cached `UNION SUBSET {x, x + 1}` drops from 4 walked entries to 2 cached members -> carry
    check_model(
        "cached_union_carry",
        r#"Check(U) == /\ Cardinality(U) = 2
                       /\ x' \in ((({2} \X (F \X U)) \cup (SUBSET {1})) \X {})
           Next == Check(UNION SUBSET {x, x + 1})"#,
    )
    .ends(End::Eval, 1, 1);

    // without `Cardinality(U)`, uncached `UNION SUBSET {x, x + 1}` walks 4 entries -> no carry
    check_model(
        "uncached_union_no_carry",
        r#"Check(U) == x' \in ((({2} \X (F \X U)) \cup (SUBSET {1})) \X {})
           Next == Check(UNION SUBSET {x, x + 1})"#,
    )
    .ends(End::Pass, 1, 1);

    // `Held` wrapping cached vs uncached `UNION` preserves the same distinction
    check_model(
        "held_cached_union_carry",
        r#"Check(U) == /\ Cardinality(U) = 2
                       /\ x' \in ((({2} \X (F \X (<<U>>[1]))) \cup (SUBSET {1})) \X {})
           Next == Check(UNION SUBSET {x, x + 1})"#,
    )
    .ends(End::Eval, 1, 1);

    check_model(
        "held_uncached_union_no_carry",
        r#"Check(U) == x' \in ((({2} \X (F \X (<<U>>[1]))) \cup (SUBSET {1})) \X {})
           Next == Check(UNION SUBSET {x, x + 1})"#,
    )
    .ends(End::Pass, 1, 1);

    // sizing through `<<U>>[1]` caches the held `UnionValue` too
    check_model(
        "held_sized_union_carry",
        r#"Check(H) == /\ Cardinality(H) = 2
                       /\ x' \in ((({2} \X (F \X H)) \cup (SUBSET {1})) \X {})
           Next == Check(<<UNION SUBSET {x, x + 1}>>[1])"#,
    )
    .ends(End::Eval, 1, 1);

    // cached `SetCupValue` drops repeats from 2 to 1 -> carry into `F`; uncached has no carry
    check_model(
        "cached_cup_carry",
        r#"Check(U) == /\ Cardinality(U) = 1
                       /\ x' \in (((F \X U) \cup (SUBSET {1})) \X {})
           Next == Check((SUBSET {}) \cup (SUBSET {}))"#,
    )
    .ends(End::Eval, 1, 1);

    check_model(
        "uncached_cup_no_carry",
        r#"Check(U) == x' \in (((F \X U) \cup (SUBSET {1})) \X {})
           Next == Check((SUBSET {}) \cup (SUBSET {}))"#,
    )
    .ends(End::Pass, 1, 1);

    // `Cardinality` on `{0} \X ((SUBSET {}) \cup (SUBSET {}))` caches the inner `SetCupValue`,
    // matching TLC's exit 75 directly; equality caches only `SetOfTuplesValue.tupleSet`, which
    // refuses cleanly rather than risking a false pass
    check_model(
        "cached_prod_card_carry",
        r#"Check(U) == /\ Cardinality(U) = 1
                       /\ x' \in (((F \X U) \cup (SUBSET {1})) \X {})
           Next == Check({0} \X ((SUBSET {}) \cup (SUBSET {})))"#,
    )
    .ends(End::Eval, 1, 1);

    check_model(
        "cached_prod_eq_carry",
        r#"Check(U) == /\ U = {<<0, {}>>}
                       /\ x' \in (((F \X U) \cup (SUBSET {1})) \X {})
           Next == Check({0} \X ((SUBSET {}) \cup (SUBSET {})))"#,
    )
    .refuses_maybe_eval();

    // untracked `convertAndCache` on `Cap`/`Diff`/`Filter` with duplicates refuses cleanly
    // rather than risking a false pass when TLC cached the listing
    for (name, expr) in [
        (
            "cached_cap_carry",
            r#"((SUBSET {}) \cup (SUBSET {})) \cap (SUBSET {})"#,
        ),
        (
            "cached_diff_carry",
            r#"((SUBSET {}) \cup (SUBSET {})) \ {}"#,
        ),
        (
            "cached_filter_carry",
            r#"{y \in ((SUBSET {}) \cup (SUBSET {})) : TRUE}"#,
        ),
    ] {
        check_model(
            name,
            &format!(
                r#"Check(U) == /\ Cardinality(U) = 1
                               /\ x' \in (((F \X U) \cup (SUBSET {{1}})) \X {{}})
                   Next == Check({expr})"#
            ),
        )
        .refuses_maybe_eval();
    }
}

/// TLC never reaches the right operand in either model. A repeated walk needs a
/// distinct count that cannot safely evaluate the opaque predicate to get it
#[test]
fn repeat_checks_do_not_run_lazy_filter_effects() {
    let model = |name, product: &str| {
        Model::new(
            name,
            "Integers, FiniteSets, TLC",
            &format!(
                r#"VARIABLE x
                   Init == x = 0
                   G == {{s \in SUBSET (x..63) : PrintT(s) /\ TLCSet(1, 42)}}
                   Next ==
                       /\ TLCSet(1, 7)
                       /\ IsFiniteSet((({product} \cup (SUBSET {{1}})) \X {{}}))
                       /\ TLCGet(1) = 7
                       /\ x' = x"#
            ),
            "",
        )
    };
    let product = r"({0} \X ((SUBSET {x, x + 1}) \cup G))";
    model("repeat_effect", &format!(r"({{0}} \X {product})")).refuses_maybe_eval();
    let report = model("single_effect", product).ends(End::Pass, 2, 1);
    assert!(report.prints.is_empty());
}
