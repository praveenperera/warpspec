//! Interpreter evaluation parity tests verified against `tla2tools.jar` with one worker

use std::fs;
use std::path::PathBuf;

use warpspec_interp::{
    CapturedInputs, CheckError, InitStep, Limits, Options, Recorded, Report, RunConfig, Stop,
    Verdict, check_with,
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

/// Held lazy sets whose raw enumeration differs from their normalized listing depend on TLC's
/// in-place `convertAndCache()` history (29 vs 21 generated states depending on element order)
/// and are refused cleanly, while direct and duplicate-free walks match TLC
#[test]
fn held_lazy_sets_with_conversion_dependent_repeats_refuse_cleanly() {
    // `UNION {F, {{1}}}` calls `{{1}}.compareTo(F)` which leaves `F` unconverted (29 gen), so
    // the held lazy set refuses cleanly, while `UNION {{{1}}, F}` calls `F.compareTo({{1}})`
    // which converts `F` in place (21 gen, 4 dist) and matches TLC
    for (name, next) in [
        (
            "held_pred_first",
            r#"x' \in UNION {{y \in ((SUBSET {1}) \cup (SUBSET {1, 2})) : TRUE}, {{1}}}"#,
        ),
        (
            "held_prod_first",
            r#"x' \in UNION {(((SUBSET {1}) \cup (SUBSET {1, 2})) \X {0}), {<<{1}, 0>>}}"#,
        ),
        (
            "held_cap_first",
            r#"x' \in UNION {(((SUBSET {1}) \cup (SUBSET {1, 2})) \cap (SUBSET {1, 2})), {{1}}}"#,
        ),
    ] {
        Model::new(
            name,
            "Integers",
            &format!("VARIABLE x\nInit == x = {{1}}\nNext == {next}"),
            "",
        )
        .refuses();
    }

    // neighboring supported cases: `UNION {{{1}}, F}` where sort converts `F` in place
    // (21 gen, 4 dist), direct `SetPred` over `SetCup` (25 gen, 4 dist), and held `SetPred`
    // whose raw walk is already sorted and duplicate-free (7 gen, 2 dist)
    Model::new(
        "held_pred_second",
        "Integers",
        r#"VARIABLE x
Init == x = {1}
Next == x' \in UNION {{{1}}, {y \in ((SUBSET {1}) \cup (SUBSET {1, 2})) : TRUE}}"#,
        "",
    )
    .ends(End::Pass, 21, 4);

    Model::new(
        "pred_over_cup_direct",
        "Integers",
        "VARIABLE x\nInit == x = {1}\nNext == x' \\in {y \\in ((SUBSET {1}) \\cup (SUBSET {1, 2})) : TRUE}",
        "",
    )
    .ends(End::Pass, 25, 4);

    Model::new(
        "held_pred_unique_union",
        "Integers",
        "VARIABLE x\nInit == x = {1}\nNext == x' \\in UNION {{y \\in ((SUBSET {1}) \\cup (SUBSET {2})) : y # {}}, {{1}}}",
        "",
    )
    .ends(End::Pass, 7, 2);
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

/// `IsFiniteSet` applies TLC's `Value.isFinite()` recursively (accepting tuples, records, and
/// materialized functions inside lazy sets) and `CHOOSE` runs `Value.normalize()` before
/// enumerating its domain
#[test]
fn isfiniteset_and_choose_normalization_match_tlc() {
    let check_inv = |name: &str, ext: &str, inv: &str, end: End, generated: u64, distinct: u64| {
        Model::new(
            name,
            ext,
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == {inv}"),
            "INVARIANT Inv",
        )
        .ends(end, generated, distinct);
    };

    for (name, inv) in [
        ("fin_sub_tup", "IsFiniteSet(SUBSET <<1, 2>>)"),
        ("fin_sub_rec", "IsFiniteSet(SUBSET [a |-> 1])"),
        ("fin_sub_fcn", "IsFiniteSet(SUBSET [y \\in {1} |-> y])"),
        ("fin_tup_cup_nat", "~IsFiniteSet(<<1, 2>> \\cup Nat)"),
        ("fin_nat_cap_tup", "IsFiniteSet(Nat \\cap <<1, 2>>)"),
        ("fin_tup_diff_nat", "IsFiniteSet(<<1, 2>> \\ Nat)"),
        ("fin_nat_diff_tup", "~IsFiniteSet(Nat \\ <<1, 2>>)"),
        ("fin_union_tup", "IsFiniteSet(UNION {<<1, 2>>})"),
        ("fin_sub_mixed", r#"IsFiniteSet(SUBSET {x, "a"})"#),
        (
            "fin_cap_mixed",
            r#"IsFiniteSet((SUBSET {0}) \cap (SUBSET {"a"}))"#,
        ),
        (
            "choose_cap_ok",
            "(CHOOSE y \\in ((SUBSET {1}) \\cap (SUBSET {1, 2})) : y # {}) = {1}",
        ),
        (
            "choose_cap_nat_ok",
            "(CHOOSE y \\in ({0, 1} \\cap Nat) : TRUE) = 0",
        ),
    ] {
        check_inv(
            name,
            "Naturals, FiniteSets, Sequences",
            inv,
            End::Pass,
            2,
            1,
        );
    }

    for (name, inv) in [
        (
            "fin_sub_lambda_err",
            "IsFiniteSet(SUBSET [y \\in SUBSET {1} |-> y])",
        ),
        ("fin_tup_prod_err", "IsFiniteSet(<<1, 2>> \\X {})"),
        ("fin_tup_funset_err", "IsFiniteSet([<<1, 2>> -> {}])"),
        ("fin_seq_tup_err", "IsFiniteSet(Seq(<<1, 2>>))"),
        (
            "fin_cup_prod_err",
            r#"IsFiniteSet(((SUBSET {x, "a"}) \cup {{1}}) \X {})"#,
        ),
        (
            "choose_cap_norm",
            r#"(CHOOSE y \in ((SUBSET {}) \cap (SUBSET {x, "a"})) : TRUE) = {}"#,
        ),
        (
            "choose_diff_norm",
            r#"(CHOOSE y \in ((SUBSET {}) \ (SUBSET {x, "a"})) : TRUE) = {}"#,
        ),
        (
            "choose_prod_norm",
            r#"(CHOOSE y \in ({} \X (SUBSET {x, "a"})) : TRUE) = {}"#,
        ),
        (
            "choose_funset_norm",
            r#"(CHOOSE y \in [{} -> (SUBSET {x, "a"})] : TRUE) = {}"#,
        ),
        (
            "choose_recset_norm",
            r#"(CHOOSE y \in [a : {}, b : (SUBSET {x, "a"})] : TRUE) = {}"#,
        ),
        (
            "choose_pred_norm",
            r#"(CHOOSE y \in {z \in ({} \X (SUBSET {x, "a"})) : TRUE} : TRUE) = {}"#,
        ),
        (
            "choose_cup_incomp",
            r#"(CHOOSE y \in ((SUBSET {1}) \cup (SUBSET {x, "a"})) : TRUE) = {}"#,
        ),
        (
            "choose_cap_nat_err",
            "(CHOOSE y \\in ((SUBSET {0}) \\cap Nat) : TRUE) = {}",
        ),
        // `SetOfFcnsValue.size()` does not cache, and `{} # S` dispatches on `{}` without caching `S`
        (
            "choose_funset_after_card_err",
            r#"LET S == [{} -> (SUBSET {x, "a"})] IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
        (
            "choose_funset_after_rhs_neq_err",
            r#"LET S == [{} -> (SUBSET {x, "a"})] IN {} # S /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
    ] {
        check_inv(
            name,
            "Naturals, FiniteSets, Sequences",
            inv,
            End::Eval,
            1,
            1,
        );
    }

    // after `Cardinality(S)` (on Cap/Diff/Pred) or left-receiver `S # {}` (on FunSet) converts
    // `S` in place, TLC's `normalize()` leaves the raw operands alone and `CHOOSE` succeeds
    for (name, inv) in [
        (
            "choose_cap_after_card_ok",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
        ),
        (
            "choose_funset_after_lhs_neq_ok",
            r#"LET S == [{} -> (SUBSET {x, "a"})] IN S # {} /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
        (
            "choose_pred_cap_after_card_ok",
            r#"LET S == {z \in ((SUBSET {}) \cap (SUBSET {x, "a"})) : TRUE} IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
        ),
        (
            "choose_pred_funset_after_card_ok",
            r#"LET S == {z \in [{} -> (SUBSET {x, "a"})] : TRUE} IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
        (
            "diff_after_card_ok",
            r#"LET S == (SUBSET {}) \ (SUBSET {x, "a"}) IN Cardinality(S) = 0 /\ (S = {})"#,
        ),
    ] {
        check_inv(
            name,
            "Naturals, FiniteSets, Sequences",
            inv,
            End::Pass,
            2,
            1,
        );
    }
}

/// Recursive functions stay `FcnLambdaValue` in TLC even over reducible domains like `1..3`,
/// so `IsFiniteSet` rejects them directly, inside lazy sets, and when stored in a state,
/// while non-recursive functions over reducible domains still pass
#[test]
fn recursive_functions_remain_fcn_lambda_for_isfiniteset() {
    for (name, body, end, generated, distinct) in [
        (
            "rec_let_sub_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(SUBSET f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_let_plain_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_let_cup_nat_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN ~IsFiniteSet(f \\cup Nat)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_let_nat_cap_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(Nat \\cap f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_let_after_apply_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN f[3] = 1 /\\ IsFiniteSet(f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_top_sub_err",
            "VARIABLE x\nf[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1]\nInit == x = 0\nNext == x' = 0\nInv == IsFiniteSet(SUBSET f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_in_state_err",
            "VARIABLE x\nf[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1]\nInit == x = f\nNext == x' = x\nInv == IsFiniteSet(x)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_str_dom_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in {\"a\", \"b\"}] == IF y = \"a\" THEN 1 ELSE f[\"a\"] IN IsFiniteSet(f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_multi_arg_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[a \\in 1..2, b \\in 1..2] == IF a = 1 THEN b ELSE f[a - 1, b] IN IsFiniteSet(f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_empty_dom_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in {}] == f[y] IN IsFiniteSet(f)",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_empty_dom_domain_ok",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in {}] == f[y] IN DOMAIN f = {}",
            End::Pass,
            2,
            1,
        ),
        (
            "rec_except_is_finite_err",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet([f EXCEPT ![1] = 2])",
            End::Eval,
            1,
            1,
        ),
        (
            "rec_except_oob_ok",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN [f EXCEPT ![4] = 9] = f",
            End::Pass,
            2,
            1,
        ),
        (
            "nonrec_let_ok",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == y IN IsFiniteSet(f) /\\ IsFiniteSet(SUBSET f)",
            End::Pass,
            2,
            1,
        ),
        (
            "nonrec_top_ok",
            "VARIABLE x\nf[y \\in 1..3] == y\nInit == x = 0\nNext == x' = 0\nInv == IsFiniteSet(f) /\\ IsFiniteSet(SUBSET f)",
            End::Pass,
            2,
            1,
        ),
    ] {
        Model::new(name, "Integers, FiniteSets", body, "INVARIANT Inv")
            .ends(end, generated, distinct);
    }
}

/// State-fingerprinted lazy sets are converted in place by TLC so later walks follow their
/// settled order, while constant-level held lazy sets whose raw walk differs still refuse
#[test]
fn state_fingerprinted_lazy_sets_walk_settled_while_constant_containers_refuse() {
    for (name, body, generated, distinct) in [
        (
            "state_product_cup",
            "VARIABLES x, y\nInit == x = ([t : {\"b\"}] \\cup [t : {\"a\"}]) \\X {0} /\\ y = <<[t |-> \"a\"], 0>>\nNext == y' \\in x /\\ x' = x",
            5,
            2,
        ),
        (
            "state_rec_field_product",
            "VARIABLES x, y\nInit == x = [m |-> (([t : {\"b\"}] \\cup [t : {\"a\"}]) \\X {0})] /\\ y = <<[t |-> \"a\"], 0>>\nNext == y' \\in x.m /\\ x' = x",
            5,
            2,
        ),
        (
            "state_diff_cup",
            "VARIABLES x, y\nInit == x = ((SUBSET {1}) \\cup (SUBSET {1, 2})) \\ {{2}} /\\ y = {}\nNext == y' \\in x /\\ x' = x",
            10,
            3,
        ),
        (
            "state_recset_cup",
            "VARIABLES x, y\nInit == x = [a : ((SUBSET {1}) \\cup (SUBSET {1, 2}))] /\\ y = [a |-> {}]\nNext == y' \\in x /\\ x' = x",
            17,
            4,
        ),
        (
            "state_funset_cup",
            "VARIABLES x, y\nInit == x = [{1} -> ((SUBSET {1}) \\cup (SUBSET {1, 2}))] /\\ y = [k \\in {1} |-> {}]\nNext == y' \\in x /\\ x' = x",
            17,
            4,
        ),
        (
            "state_cap_cup",
            "VARIABLES x, y\nInit == x = ((SUBSET {1}) \\cup (SUBSET {1, 2})) \\cap (SUBSET {1, 2}) /\\ y = {}\nNext == y' \\in x /\\ x' = x",
            17,
            4,
        ),
    ] {
        Model::new(name, "Integers", body, "").ends(End::Pass, generated, distinct);
    }

    // constant-level container is never fingerprinted as a state variable, so TLC walks its
    // raw product with repeats (25 generated) rather than settled (17); refuse cleanly
    Model::new(
        "const_container_product_refused",
        "Integers",
        "VARIABLE x\nS == <<((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0}>>\nInit == x = <<{1}, 0>>\nNext == x' \\in S[1]",
        "",
    )
    .refuses();
}

/// TLC's `compareTo` converts and caches the left-hand lazy set (`SetCap`, `SetOfFcns`,
/// `SetPred`, `SetOfTuples`, etc.) just as `equals` does, so sorting `{{{}}, S}` or
/// `{<<{{}}>>, <<S>>}` marks `S` converted while the reversed order `{S, {{}}}` does not
#[test]
fn compare_to_conversion_cache_matches_tlc() {
    for (name, inv, end, generated, distinct) in [
        (
            "cmp_cap_second_converts",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {{{}}, S} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            End::Pass,
            2,
            1,
        ),
        (
            "cmp_cap_first_unconverted",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {S, {{}}} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            End::Eval,
            1,
            1,
        ),
        (
            "cmp_cap_in_tuple",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {<<{{}}>>, <<S>>} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            End::Pass,
            2,
            1,
        ),
        (
            "cmp_cap_in_record",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {[k |-> {{}}], [k |-> S]} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            End::Pass,
            2,
            1,
        ),
        (
            "cmp_cap_in_function",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {[i \in {1} |-> {{}}], [i \in {1} |-> S]} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            End::Pass,
            2,
            1,
        ),
        (
            "cmp_filter_over_cap",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) F == {z \in S : TRUE} T == {{{}}, F} IN Cardinality(T) = 1 /\ (CHOOSE y \in F : TRUE) = {}"#,
            End::Pass,
            2,
            1,
        ),
        (
            "cmp_funset_second_converts",
            r#"LET S == [{} -> SUBSET {x, "a"}] T == {{<<>>}, S} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = <<>>"#,
            End::Pass,
            2,
            1,
        ),
        (
            "cmp_funset_first_unconverted",
            r#"LET S == [{} -> SUBSET {x, "a"}] T == {S, {<<>>}} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = <<>>"#,
            End::Eval,
            1,
            1,
        ),
        (
            "cmp_filter_over_funset",
            r#"LET S == [{} -> SUBSET {x, "a"}] F == {z \in S : TRUE} T == {{<<>>}, F} IN Cardinality(T) = 1 /\ (CHOOSE y \in F : TRUE) = <<>>"#,
            End::Pass,
            2,
            1,
        ),
    ] {
        Model::new(
            name,
            "Integers, FiniteSets",
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == {inv}"),
            "INVARIANT Inv",
        )
        .ends(end, generated, distinct);
    }

    // constant-level held product/cap/diff/filter converted via left-hand `compareTo` or
    // `Cardinality` sizing inner factors matches TLC's exact 21/5 count
    for (name, body, generated, distinct) in [
        (
            "const_prod_converted_by_sort",
            "VARIABLES x, y\nS == <<((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0}>>\nInit == x = 0 /\\ y = 0\nNext == Cardinality({{}, S[1]}) = 2 /\\ x' = 1 /\\ y' \\in S[1]",
            21,
            5,
        ),
        (
            "const_cap_converted_by_sort",
            "VARIABLES x, y\nS == <<((SUBSET {1}) \\cup (SUBSET {1, 2})) \\cap (SUBSET {1, 2})>>\nInit == x = 0 /\\ y = 0\nNext == Cardinality({{}, S[1]}) = 2 /\\ x' = 1 /\\ y' \\in S[1]",
            21,
            5,
        ),
        (
            "const_diff_converted_by_sort",
            "VARIABLES x, y\nS == <<((SUBSET {1}) \\cup (SUBSET {1, 2})) \\ {{9}}>>\nInit == x = 0 /\\ y = 0\nNext == Cardinality({{}, S[1]}) = 2 /\\ x' = 1 /\\ y' \\in S[1]",
            21,
            5,
        ),
        (
            "const_filter_converted_by_sort",
            "VARIABLES x, y\nS == <<{z \\in ((SUBSET {1}) \\cup (SUBSET {1, 2})) : TRUE}>>\nInit == x = 0 /\\ y = 0\nNext == Cardinality({{}, S[1]}) = 2 /\\ x' = 1 /\\ y' \\in S[1]",
            21,
            5,
        ),
        (
            "const_prod_converted_by_check_card",
            "VARIABLES x, y\nS == <<((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0}>>\nCheck(u) == Cardinality(u[1]) = 4\nInit == x = 0 /\\ y = 0\nNext == Check(S) /\\ x' = 1 /\\ y' \\in S[1]",
            21,
            5,
        ),
        (
            "bare_const_filter_after_card",
            "VARIABLES x, y\nS == {z \\in ((SUBSET {1}) \\cup (SUBSET {1, 2})) : TRUE}\nInit == x = 0 /\\ y = 0\nNext == Cardinality(S) > 0 /\\ x' = 1 /\\ y' \\in S",
            21,
            5,
        ),
        (
            "bare_const_cap_after_card",
            "VARIABLES x, y\nS == ((SUBSET {1}) \\cup (SUBSET {1, 2})) \\cap (SUBSET {1, 2})\nInit == x = 0 /\\ y = 0\nNext == Cardinality(S) > 0 /\\ x' = 1 /\\ y' \\in S",
            21,
            5,
        ),
        (
            "bare_const_diff_after_card",
            "VARIABLES x, y\nS == ((SUBSET {1}) \\cup (SUBSET {1, 2})) \\ {{9}}\nInit == x = 0 /\\ y = 0\nNext == Cardinality(S) > 0 /\\ x' = 1 /\\ y' \\in S",
            21,
            5,
        ),
    ] {
        Model::new(name, "Integers, FiniteSets", body, "").ends(End::Pass, generated, distinct);
    }
}

/// TLC's `getInitStates` and `getNextStatesImpl` evaluate `LET` definitions fresh at each use
/// without sharing `LazyValue` conversion caches across conjuncts, so action/init `LET` tuples
/// and records never reuse a prior conjunct's conversion mark to drop duplicate states
#[test]
fn action_and_init_let_bindings_do_not_share_lazy_conversion_state() {
    // action/init LET containers with unconverted lazy sets refuse cleanly rather than
    // reporting 21 or 4 states where TLC generates 31 or 6
    for (name, body) in [
        (
            "next_let_tuple_cup_card",
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == LET S == <<((SUBSET {1}) \\cup (SUBSET {1, 2}))>> IN Cardinality(S[1]) = 4 /\\ x' = 1 /\\ y' \\in S[1]",
        ),
        (
            "next_let_tuple_union_card",
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == LET S == <<UNION {SUBSET {1}, SUBSET {1, 2}}>> IN Cardinality(S[1]) = 4 /\\ x' = 1 /\\ y' \\in S[1]",
        ),
        (
            "next_let_record_cup_card",
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == LET S == [a |-> ((SUBSET {1}) \\cup (SUBSET {1, 2}))] IN Cardinality(S.a) = 4 /\\ x' = 1 /\\ y' \\in S.a",
        ),
        (
            "next_let_tuple_cup_neq",
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == LET S == <<((SUBSET {1}) \\cup (SUBSET {1, 2}))>> IN S[1] # {} /\\ x' = 1 /\\ y' \\in S[1]",
        ),
        (
            "init_let_tuple_cup_card",
            "VARIABLE x\nInit == LET S == <<((SUBSET {1}) \\cup (SUBSET {1, 2}))>> IN Cardinality(S[1]) = 4 /\\ x \\in S[1]\nNext == x' = x",
        ),
    ] {
        Model::new(name, "Integers, FiniteSets", body, "").refuses();
    }

    // bare product inside an action LET evaluates fresh on `y' \in S`, yielding TLC's 31/5
    Model::new(
        "next_let_product_fresh",
        "Integers, FiniteSets",
        "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == LET S == ((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0} IN Cardinality(S) > 0 /\\ x' = 1 /\\ y' \\in S",
        "",
    )
    .ends(End::Pass, 31, 5);

    // action LET `S` is not shared across `Cardinality(S)` and `CHOOSE y \in S`, so TLC exits 75
    Model::new(
        "next_let_cap_choose_fresh_err",
        "Integers, FiniteSets",
        "VARIABLE x\nInit == x = 0\nNext == LET S == (SUBSET {}) \\cap (SUBSET {x, \"a\"}) IN Cardinality(S) = 1 /\\ (CHOOSE y \\in S : TRUE) = {} /\\ x' = 0",
        "",
    )
    .ends(End::Eval, 1, 1);
}

/// `TLCEval` converts `FcnLambdaValue` (recursive and unbuilt functions) to `FcnRcdValue` via
/// `toFcnRcd`, so `IsFiniteSet(TLCEval(f))` and `IsFiniteSet(SUBSET TLCEval(f))` succeed
#[test]
fn tlc_eval_converts_recursive_and_unbuilt_functions_to_fcn_rcd() {
    for (name, body) in [
        (
            "tlceval_rec_interval",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(TLCEval(f)) /\\ IsFiniteSet(SUBSET TLCEval(f)) /\\ ToString(TLCEval(f)) = \"<<1, 1, 1>>\"",
        ),
        (
            "tlceval_rec_enum_int",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in {0, 1}] == IF y = 0 THEN 0 ELSE f[y - 1] IN IsFiniteSet(TLCEval(f)) /\\ IsFiniteSet(SUBSET TLCEval(f))",
        ),
        (
            "tlceval_rec_enum_str",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in {\"a\", \"b\"}] == IF y = \"a\" THEN 0 ELSE f[\"a\"] IN IsFiniteSet(TLCEval(f)) /\\ IsFiniteSet(SUBSET TLCEval(f))",
        ),
        (
            "tlceval_rec_prod",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in (1..2) \\X {0}] == IF y[1] = 1 THEN 1 ELSE f[<<y[1] - 1, 0>>] IN IsFiniteSet(TLCEval(f))",
        ),
        (
            "tlceval_unbuilt",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in SUBSET {1}] == y IN IsFiniteSet(TLCEval(f)) /\\ IsFiniteSet(SUBSET TLCEval(f))",
        ),
        (
            "tlceval_rec_top",
            "VARIABLE x\nf[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1]\nInit == x = 0\nNext == x' = 0\nInv == IsFiniteSet(TLCEval(f)) /\\ IsFiniteSet(SUBSET TLCEval(f))",
        ),
    ] {
        Model::new(name, "Integers, FiniteSets, TLC", body, "INVARIANT Inv").ends(End::Pass, 2, 1);
    }
}

/// `FcnLambdaValue.takeExcept` checks `if (this.fcnRcd != null)` and delegates to
/// `this.fcnRcd.takeExcept`, returning a finite `FcnRcdValue`, while an unconverted
/// `FcnLambdaValue` returns a fresh non-finite `FcnLambdaValue` and `isFinite()` always fails
#[test]
fn converted_fcn_lambda_except_matches_tlc() {
    let f_def = "f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1]";
    let unbuilt_def = "f == [y \\in (SUBSET {1}) \\cup (SUBSET {1, 2}) |-> 1]";

    // State fingerprinting, `=`, `\in` (function/record/const sets), and `ToString` convert
    // `FcnLambdaValue` in place so a subsequent in-domain `EXCEPT` yields a finite `FcnRcdValue`
    Model::new(
        "lambda_state_fp_except",
        "Naturals, FiniteSets",
        &format!("VARIABLE x\n{f_def}\nInit == x = f\nNext == IsFiniteSet([x EXCEPT ![1] = 5]) /\\ x' = x"),
        "",
    )
    .ends(End::Pass, 2, 1);

    Model::new(
        "lambda_state_fp_except_next_inv",
        "Naturals, FiniteSets",
        &format!("VARIABLE x\n{f_def}\nInit == x = f\nNext == x' = [x EXCEPT ![1] = 5]\nInv == x[1] = 5 => IsFiniteSet(x)"),
        "INVARIANT Inv",
    )
    .ends(End::Pass, 3, 2);

    for (name, body) in [
        (
            "lambda_eq_self_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == f = f /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_member_funset_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == f \\in [1..3 -> {{1}}] /\\ IsFiniteSet([f EXCEPT ![2] = 1])"),
        ),
        (
            "lambda_tostring_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString(f) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_const_set_member_except",
            format!("VARIABLE x\n{f_def}\nT == {{<<1, 1, 1>>}}\nInit == x = 0\nNext == x' = 0\nInv == f \\in T /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_rec_eq_except",
            "VARIABLE x\nf[y \\in {\"a\", \"b\"}] == IF y = \"a\" THEN 1 ELSE f[\"a\"]\nInit == x = 0\nNext == x' = 0\nInv == [a |-> 1, b |-> 1] = f /\\ IsFiniteSet([f EXCEPT ![\"a\"] = 5])".to_string(),
        ),
        (
            "lambda_tuple_fallback_neq_except",
            "VARIABLE x\nf[y \\in {0, 1}] == IF y = 0 THEN 1 ELSE f[0]\nInit == x = 0\nNext == x' = 0\nInv == <<1, 1>> # f /\\ IsFiniteSet([f EXCEPT ![0] = 5])".to_string(),
        ),
        (
            "unbuilt_eq_except",
            format!("VARIABLE x\n{unbuilt_def}\nInit == x = 0\nNext == x' = 0\nInv == f = f /\\ IsFiniteSet([f EXCEPT ![{{}}] = 5])"),
        ),
        (
            "let_lambda_eq_except",
            "VARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == LET f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN f = f /\\ IsFiniteSet([f EXCEPT ![1] = 5])".to_string(),
        ),
        // `ToString` expands non-empty lazy sets and converts shared `FcnLambdaValue` inside
        (
            "lambda_tostring_subset_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString(SUBSET {{f}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_prod_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString({{f}} \\X {{1}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_funset_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString([{{1}} -> {{f}}]) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_recset_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString([a : {{f}}]) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_union_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString(UNION {{{{f}}}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_filter_true_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString({{y \\in {{f}} : TRUE}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        // `PrintT` calls `deepCopy()`: sets, lazy sets, and function domain keys share `f`
        (
            "lambda_printt_set_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT({{f}}) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_printt_subset_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT(SUBSET {{f}}) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_printt_fun_key_except",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT([k \\in {{f}} |-> 1]) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "unbuilt_printt_set_except",
            format!("VARIABLE x\n{unbuilt_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT({{f}}) /\\ IsFiniteSet([f EXCEPT ![{{}}] = 5])"),
        ),
    ] {
        Model::new(name, "Naturals, FiniteSets, TLC", &body, "INVARIANT Inv")
            .ends(End::Pass, 2, 1);
    }

    // Conversion on a startup-kept recursive function persists across states (TLC's `defns`)
    Model::new(
        "lambda_cross_state_eq_except",
        "Naturals, FiniteSets",
        &format!(
            "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 1 - x\nInv == (x = 0 => f = f) /\\ (x = 1 => IsFiniteSet([f EXCEPT ![1] = 5]))"
        ),
        "INVARIANT Inv",
    )
    .ends(End::Pass, 3, 2);

    Model::new(
        "unbuilt_state_fp_except",
        "Naturals, FiniteSets",
        &format!("VARIABLE x\n{unbuilt_def}\nInit == x = f\nNext == IsFiniteSet([x EXCEPT ![{{}}] = 5]) /\\ x' = x"),
        "",
    )
    .ends(End::Pass, 2, 1);

    // Unconverted `EXCEPT`, `IsFiniteSet(f)` directly even after `=`, `TupleValue.equals` on a
    // `1..n` lambda (uses `toTuple()`), and out-of-domain `EXCEPT` still fail `IsFiniteSet`
    for (name, body) in [
        (
            "lambda_unconverted_except_err",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
        ),
        (
            "lambda_converted_still_nonfinite",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == f = f /\\ IsFiniteSet(f)"
            ),
        ),
        (
            "lambda_tuple_lhs_eq_no_convert",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == <<1, 1, 1>> = f /\\ IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
        ),
        (
            "lambda_out_of_domain_except_err",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == f = f /\\ IsFiniteSet([f EXCEPT ![99] = 5])"
            ),
        ),
        (
            "unbuilt_unconverted_except_err",
            format!(
                "VARIABLE x\n{unbuilt_def}\nInit == x = 0\nNext == x' = 0\nInv == IsFiniteSet([f EXCEPT ![{{}}] = 5])"
            ),
        ),
        (
            "state_level_lambda_eq_except_err",
            "VARIABLE x\nf[y \\in 1..3] == IF y = 1 THEN x ELSE f[y - 1]\nInit == x = 0\nNext == x' = 0\nInv == f = f /\\ IsFiniteSet([f EXCEPT ![1] = 5])".to_string(),
        ),
        // `Print` / `PrintT` call `deepCopy()`, which copies `FcnLambdaValue`, tuples, records,
        // and function images without converting the original `f`
        (
            "unbuilt_printt_no_convert_err",
            format!("VARIABLE x\n{unbuilt_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT(f) /\\ IsFiniteSet([f EXCEPT ![{{}}] = 5])"),
        ),
        (
            "unbuilt_print_no_convert_err",
            format!("VARIABLE x\n{unbuilt_def}\nInit == x = 0\nNext == x' = 0\nInv == Print(f, TRUE) /\\ IsFiniteSet([f EXCEPT ![{{}}] = 5])"),
        ),
        (
            "lambda_printt_no_convert_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT(f) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_print_no_convert_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == Print(f, TRUE) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_printt_tuple_no_convert_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT(<<f>>) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_printt_rec_no_convert_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT([a |-> f]) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_printt_fun_val_no_convert_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT([k \\in {{1}} |-> f]) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        // Empty lazy sets never visit `f` during `ToString`, leaving `f` unconverted
        (
            "lambda_tostring_empty_prod_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString({{}} \\X {{f}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_empty_funset_dom_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString([{{}} -> {{f}}]) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_empty_funset_ran_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString([{{f}} -> {{}}]) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_empty_recset_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString([a : {{}}, b : {{f}}]) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_empty_cap_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString({{}} \\cap {{f}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
        (
            "lambda_tostring_filter_false_err",
            format!("VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString({{y \\in {{f}} : FALSE}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"),
        ),
    ] {
        Model::new(name, "Naturals, FiniteSets, TLC", &body, "INVARIANT Inv").ends(End::Eval, 1, 1);
    }
}

/// `TLCEval` on an already-normalized `SetEnumValue` (`Origin::Enum`) does not re-sort it or
/// mutate inner lazy sets' conversion state, while reversed element order converts during
/// initial normalization and matches TLC's 31/6 counts
#[test]
fn tlc_eval_on_constant_set_of_lazy_sets_preserves_conversion_state() {
    for (tag, expr) in [
        ("cup", "((SUBSET {1}) \\cup (SUBSET {1, 2}))"),
        (
            "cap",
            "((SUBSET {1}) \\cup (SUBSET {1, 2})) \\cap SUBSET {1, 2}",
        ),
        (
            "filter",
            "{s \\in ((SUBSET {1}) \\cup (SUBSET {1, 2})) : TRUE}",
        ),
        ("product", "((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0}"),
    ] {
        // Unconverted element first: TLC gives 43/6; interpreter refuses cleanly rather than
        // re-sorting via `TLCEval` and giving a wrong 31/6 count
        for (suffix, body) in [
            (
                "neq",
                format!(
                    "VARIABLES x, y\nT == {{{expr}, {{{{9}}}}}}\nInit == x = 0 /\\ y = 0\nNext == TLCEval(T) # {{{{7}}}} /\\ x' = 1 /\\ \\E q \\in T : y' \\in q"
                ),
            ),
            (
                "const",
                format!(
                    "VARIABLES x, y\nT == TLCEval({{{expr}, {{{{9}}}}}})\nInit == x = 0 /\\ y = 0\nNext == x' = 1 /\\ \\E q \\in T : y' \\in q"
                ),
            ),
            (
                "walk",
                format!(
                    "VARIABLES x, y\nT == {{{expr}, {{{{9}}}}}}\nInit == x = 0 /\\ y = 0\nNext == x' = 1 /\\ \\E q \\in TLCEval(T) : y' \\in q"
                ),
            ),
        ] {
            Model::new(
                &format!("tlceval_set_{tag}_{suffix}"),
                "Naturals, TLC",
                &body,
                "",
            )
            .refuses();
        }

        // Reversed order: `T`'s initial sort puts `expr` on the left of `compareTo`, converting
        // it in place so TLC yields 31 generated / 6 distinct
        let rev_body = format!(
            "VARIABLES x, y\nT == {{{{{{9}}}}, {expr}}}\nInit == x = 0 /\\ y = 0\nNext == TLCEval(T) # {{{{7}}}} /\\ x' = 1 /\\ \\E q \\in T : y' \\in q"
        );
        Model::new(
            &format!("tlceval_set_{tag}_rev"),
            "Naturals, TLC",
            &rev_body,
            "",
        )
        .ends(End::Pass, 31, 6);
    }
}

/// Initial states holding any unsortable lazy set fail both fingerprinting and `errState.toString()`,
/// producing `InitStep::Unprintable` (TLC exit 255), while empty short-circuits succeed (exit 0)
/// and `Next`-state equivalents produce `Verdict::NextError` (TLC exit 75)
#[test]
fn initial_state_unsortable_lazy_sets_are_unprintable_while_next_is_eval_error() {
    for (tag, expr) in [
        ("funset", "[(SUBSET {3, \"a\"}) -> {0}]"),
        ("cap", "(SUBSET {3, \"a\"}) \\cap (SUBSET {1})"),
        ("cup", "(SUBSET {3, \"a\"}) \\cup (SUBSET {1})"),
        ("diff", "(SUBSET {3, \"a\"}) \\ (SUBSET {1})"),
        ("union", "UNION {SUBSET {3, \"a\"}}"),
        ("product", "(SUBSET {3, \"a\"}) \\X {0}"),
        ("recset", "[a : SUBSET {3, \"a\"}]"),
        ("subset", "SUBSET {3, \"a\"}"),
        ("seq", "Seq({3, \"a\"})"),
        ("filter", "{y \\in SUBSET {3, \"a\"} : TRUE}"),
    ] {
        let init_report = Model::new(
            &format!("init_unsortable_{tag}"),
            "Naturals, Sequences",
            &format!("VARIABLE x\nInit == x = {expr}\nNext == x' = x"),
            "",
        )
        .run()
        .unwrap_or_else(|stop| panic!("init_unsortable_{tag}: {stop:?}"));
        assert!(
            matches!(
                init_report.verdict,
                Verdict::InitError {
                    message: CheckError::Unprintable(_),
                    at: InitStep::Unprintable,
                }
            ),
            "init_unsortable_{tag}: expected Unprintable initial error, got {:?}",
            init_report.verdict
        );

        Model::new(
            &format!("next_unsortable_{tag}"),
            "Naturals, Sequences",
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = {expr}"),
            "",
        )
        .ends(End::Eval, 2, 1);
    }

    // Empty short-circuits succeed in Init without sorting the other operand
    for (tag, expr) in [
        ("empty_funset", "[{} -> {3, \"a\"}]"),
        ("empty_product", "{} \\X {3, \"a\"}"),
        ("empty_recset", "[a : {}, b : {3, \"a\"}]"),
        ("empty_cap", "{} \\cap {3, \"a\"}"),
    ] {
        Model::new(
            &format!("init_{tag}_ok"),
            "Naturals",
            &format!("VARIABLE x\nInit == x = {expr}\nNext == x' = x"),
            "",
        )
        .ends(End::Pass, 2, 1);
    }

    // `[{} -> {3, "a"}]` prints cleanly as `{<<>>}`, so when `y = Nat` fails fingerprinting,
    // TLC reports a normal InitError (exit 75), NOT Unprintable (exit 255)
    let printable_report = Model::new(
        "init_empty_funset_with_nat",
        "Naturals",
        "VARIABLES x, y\nInit == x = [{} -> {3, \"a\"}] /\\ y = Nat\nNext == x' = x /\\ y' = y",
        "",
    )
    .run()
    .expect("runs");
    assert!(
        matches!(
            printable_report.verdict,
            Verdict::InitError {
                at: InitStep::State(_),
                ..
            }
        ),
        "expected printable InitError (exit 75), got {:?}",
        printable_report.verdict
    );
}
