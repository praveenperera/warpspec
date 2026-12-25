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

const ALL: &str = "Naturals, Integers, Sequences, FiniteSets, TLC, Functions, SequencesExt";

/// TLC keeps a function on a powerset or on `Nat` unbuilt, so applying one walks its body and
/// each true disjunct is a successor, while a function it has built holds one value
#[test]
fn an_unbuilt_function_is_walked_as_an_action() {
    let model = |name: &str, defs: &str, call: &str| {
        let body = format!("VARIABLE x\n{defs}\nInit == x = 0\nNext == {call} /\\ x' = 0");
        Model::new(name, ALL, &body, "")
    };
    let on_sets = r"F == [S \in SUBSET {1} |-> TRUE \/ TRUE]";
    for (name, defs, call, generated) in [
        ("sets", on_sets, "F[{}]", 3),
        (
            "naturals",
            r"F == [n \in Nat |-> n = 1 \/ TRUE \/ TRUE]",
            "F[0]",
            3,
        ),
        (
            "nested",
            r"F == [S \in SUBSET {1} |-> [g |-> [b \in 1..2 |-> TRUE \/ TRUE]]]",
            "F[{}].g[1]",
            3,
        ),
        (
            "held",
            r"G == [i \in 1..1 |-> [S \in SUBSET {1} |-> [b \in 1..2 |-> TRUE \/ TRUE]]]",
            "G[1][{}][2]",
            3,
        ),
        (
            "built",
            r"F == [i \in 1..2 |-> [b \in 1..2 |-> TRUE \/ TRUE]]",
            "F[1][1]",
            2,
        ),
    ] {
        model(name, defs, call).ends(End::Pass, generated, 1);
    }
}

/// A second name for an unbuilt function shares the value, which TLC may have built through the
/// other name by the time an action applies it, so nothing says how often it forks
#[test]
fn a_shared_unbuilt_function_is_refused_as_an_action() {
    let why = "the constant function F, which another expression shares";
    for (name, other, call) in [
        ("argument", "S0(f) == f[{}]", "S0(F)"),
        ("compared", "G == F", "(G = F) /\\ F[{}]"),
        ("updated", "G == [F EXCEPT ![{1}] = FALSE]", "G[{}]"),
    ] {
        let body = format!(
            "VARIABLE x\nF == [S \\in SUBSET {{1}} |-> TRUE \\/ TRUE]\n{other}\n\
             Init == x = 0\nNext == {call} /\\ x' = 0"
        );
        let refused = Model::new(name, ALL, &body, "").run();
        assert!(
            matches!(&refused, Err(Stop::Unsupported(m)) if m.contains(why)),
            "{refused:?}"
        );
    }
}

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

/// A module an `INSTANCE` instantiates reads its own definitions, and what the instance
/// substitutes, as written, so a disjunction there forks. The copy the root names is a definition
/// of the root's, which TLC computes at startup, as it does one of a module without parameters
#[test]
fn an_instance_reads_its_definitions_as_written() {
    const OPEN: &str = r"VARIABLE y
Z == TRUE \/ TRUE
F == [i \in {1} |-> Z]
R == [a |-> F]
A == Z /\ y' = y
B == F[1] /\ y' = y
D == R.a[1] /\ y' = y
Start == Z /\ y = 0";
    const SUBSTITUTED: &str = r"CONSTANT C
VARIABLE y
Z == C
A == Z /\ y' = y
D == C = TRUE /\ y' = y";
    let bare = "INSTANCE N WITH y <- x\nInit == x = 0";
    let named = "I == INSTANCE N WITH y <- x\nInit == x = 0";
    let written = r"INSTANCE N WITH C <- TRUE \/ TRUE, y <- x
Init == x = 0";
    let computed = r"W == TRUE \/ TRUE
INSTANCE N WITH C <- W, y <- x
Init == x = 0";
    for (name, module, root, next, generated) in [
        ("own", OPEN, bare, "A", 3),
        ("own_entry", OPEN, bare, "B", 3),
        ("own_nested_entry", OPEN, bare, "D", 3),
        ("own_named", OPEN, named, "I!A", 3),
        ("copied", OPEN, bare, "Z /\\ x' = x", 2),
        ("copied_named", OPEN, named, "I!Z /\\ x' = x", 2),
        ("copied_entry", OPEN, named, "I!F[1] /\\ x' = x", 2),
        (
            "initial",
            OPEN,
            "INSTANCE N WITH y <- x\nInit == Start",
            "x' = x",
            3,
        ),
        ("substituted", SUBSTITUTED, written, "A", 3),
        ("substituted_value", SUBSTITUTED, written, "D", 2),
        ("substituted_copy", SUBSTITUTED, written, "Z /\\ x' = x", 2),
        ("substituted_definition", SUBSTITUTED, computed, "A", 2),
    ] {
        Model::new(
            name,
            ALL,
            &format!("VARIABLE x\n{root}\nNext == {next}"),
            "",
        )
        .beside("N", module)
        .ends(End::Pass, generated, 1);
    }
    // a named instance is a definition of the module that makes it, while a bare one of a module
    // without parameters shares that module's definitions, which TLC computes once
    Model::new(
        "extended",
        ALL,
        &format!("VARIABLE x\n{bare}\nNext == A"),
        "",
    )
    .beside("N", "J == INSTANCE U\nVARIABLE y\nA == J!Z /\\ y' = y")
    .beside("U", r"Z == TRUE \/ TRUE")
    .ends(End::Pass, 3, 1);
    Model::new("shared", ALL, &format!("VARIABLE x\n{bare}\nNext == A"), "")
        .beside("N", "INSTANCE U\nVARIABLE y\nA == Z /\\ y' = y")
        .beside("U", r"Z == TRUE \/ TRUE")
        .ends(End::Pass, 2, 1);
}

/// A definition read as written prints at each use, not only at startup
#[test]
fn an_instance_repeats_the_effects_of_its_definitions() {
    for (name, next, prints) in [("repeated", "A", 2), ("computed", "Z /\\ x' = x", 1)] {
        let report = Model::new(
            name,
            ALL,
            &format!("VARIABLE x\nINSTANCE N WITH y <- x\nInit == x = 0\nNext == {next}"),
            "",
        )
        .beside("N", "VARIABLE y\nZ == PrintT(\"hi\")\nA == Z /\\ y' = y")
        .ends(End::Pass, 2, 1);
        assert_eq!(
            report.prints.into_values().concat(),
            vec![r#""hi""#; prints],
            "{name}"
        );
    }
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

/// TLC orders strings by when it first met each. The names of the environment, here `a_key`, are
/// met only once the spec reads it, so a string the spec computes before that comes first
#[test]
fn environment_names_follow_the_strings_computed_before_them() {
    let strings = r#"A1 == "z" \o "_key" A2 == "a" \o "_key""#;
    let rest = "ASSUME PrintT(SetToSeq({A1, A2}))\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x";
    let printed = |name: &str, first: &str, last: &str| {
        let body = format!("{first}\n{strings}\n{last}\n{rest}");
        let model = Model::new(name, &format!("{ALL}, IOUtils"), &body, "");
        model.ends(End::Pass, 2, 1).prints.into_values()
    };
    let env = r#"N == atoi("1")"#;
    assert_eq!(printed("atoi", env, ""), [[r#"<<"a_key", "z_key">>"#]]);
    assert_eq!(
        printed("environment", "", "Env == IOEnv"),
        [[r#"<<"z_key", "a_key">>"#]]
    );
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
}
