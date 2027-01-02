//! `pipeline::compile` against the reference interpreter: every check it compiles gives TLC's
//! counts and verdict from the raw and the optimized LIR, on the LIR interpreter, Cranelift and
//! rustc, and every check it does not compile gives a typed decline
//!
//! The counts are TLC's, from `tla2tools.jar` with one worker

#[path = "support/parity.rs"]
mod parity;

use parity::{
    Answer, Case, Decline, End, each_gives, invariant_error, on_checker_stack, rustc_agrees,
    violated,
};
use warpspec_cranelift::Arena;
use warpspec_gen::pipeline::{TrapReason, VarRepr};
use warpspec_lir::interp::Value;
use warpspec_lir::ir::{ArenaFn, Int, Intern, LazySet};

const SEARCH: &str = "INIT Init\nNEXT Next\n";

fn case(name: &str, body: &str, checks: &str) -> Case {
    Case::new(name, body, &format!("{SEARCH}{checks}\n"))
}

#[test]
fn scalar_states() {
    let models = [
        case(
            "BooleanToggle",
            r"VARIABLE x
Init == x = FALSE
Next == x' = ~x
OK == ~x",
            "INVARIANT OK",
        )
        .compiles(violated("OK"), (2, 2, 2)),
        case(
            "Counter",
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 4 /\ x' = x+1
OK == x # 3",
            "INVARIANT OK",
        )
        .compiles(violated("OK"), (4, 4, 4)),
        case(
            "CounterDeadlock",
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 4 /\ x' = x+1",
            "",
        )
        .compiles(End::Deadlock, (5, 5, 5)),
        case(
            "CounterDone",
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 4 /\ x' = x+1",
            "CHECK_DEADLOCK FALSE",
        )
        .compiles(End::Pass, (5, 5, 5)),
    ];
    rustc_agrees(&models.iter().collect::<Vec<_>>());
    for m in &models {
        m.runs_on_gpus();
    }
}

#[test]
fn a_view_keys_the_states() {
    case(
        "View",
        r"VARIABLES x,y
Init == /\ x = TRUE /\ y = FALSE
Next == /\ x' = y /\ y' = ~x
Key == x",
        "VIEW Key",
    )
    .compiles(End::Pass, (2, 3, 2));
    // six initial states under a view of three, and one that tells them all apart
    let main = r#"EXTENDS Naturals, Sequences
VARIABLES x, tag, hist
Init == x \in 0..2 /\ tag \in {"a", "b"} /\ hist = <<>>
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED tag /\ hist' = Append(hist, x)
W == [i \in 0..2 |-> i * 10]
Plain == x
Picky == W[x]
Pair == <<x, {x, 3 - x}, [k |-> tag]>>"#;
    for (v, answer) in [
        ("Plain", Answer::Compiles(End::Pass, (4, 9, 2))),
        ("Picky", Answer::Compiles(End::NextError, (3, 9, 1))),
        ("Pair", Answer::Compiles(End::Pass, (8, 12, 2))),
    ] {
        case(
            &format!("View{v}"),
            main,
            &format!("CHECK_DEADLOCK FALSE\nVIEW {v}"),
        )
        .gives(answer);
    }
    // the first of the states sharing a view is kept, in TLC's order of strings
    case(
        "ViewStrings",
        r#"VARIABLE x
Init == x \in {"zz_kept", "aa_dropped"}
Next == UNCHANGED x
V == 0
Inv == x # "aa_dropped""#,
        "INVARIANT Inv\nVIEW V",
    )
    .compiles(End::Pass, (1, 3, 1));
    case(
        "ViewStringsPlaces",
        r#"VARIABLE x
Init == x \in {"zz_kept", "aa_dropped", "mm_new"}
Next == UNCHANGED x
V == x = "mm_new"
Inv == x # "aa_dropped""#,
        "INVARIANT Inv\nVIEW V",
    )
    .compiles(End::Pass, (2, 5, 1));
}

/// `a` grows past what the layout can bound, yet its first values are known, and the key
/// has to hold them
#[test]
fn a_view_holds_the_initial_values_of_a_growing_variable() {
    let main = r"EXTENDS Integers
VARIABLES a, b
Init == a \in 1..60 /\ b = 0
Next == b < 2 /\ b' = b + 1 /\ a' = IF b = 0 /\ a > 30 THEN a + 100 ELSE a
Both == <<b, a>>
Merged == IF b = 0 THEN <<0, a>> ELSE <<b, a % 5>>
Inv == ~(b = 2 /\ a = 3)";
    for (view, inv, end, counts) in [
        ("Both", "", End::Pass, (180, 180, 3)),
        ("Merged", "", End::Pass, (70, 125, 3)),
        ("Merged", "\nINVARIANT Inv", violated("Inv"), (68, 123, 3)),
    ] {
        case(
            &format!("ViewGrowing{view}"),
            main,
            &format!("CHECK_DEADLOCK FALSE\nVIEW {view}{inv}"),
        )
        .compiles(end, counts);
    }
}

#[test]
fn a_view_that_fails_stops_the_check() {
    case(
        "FallibleView",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 0
Key == 1 \div x",
        "VIEW Key",
    )
    .compiles(End::NextError, (1, 2, 1));
    let main = r#"EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
Zero == 0
Pass == x
NatPair == <<x, Nat>>
Mixed == {TRUE, x}
Picky == Assert(x < 2, "bad view")
DivZero == 1 \div 0
Low == x < 5
None == x > 5
Sometimes == IF x = 0 THEN {TRUE} ELSE {TRUE, 1}
Shown == IF PrintT(1 \div x) THEN x ELSE 0"#;
    for (name, answer, checks) in [
        (
            "ViewSubstituted",
            Answer::Compiles(End::Pass, (4, 6, 2)),
            "VIEW Zero\nCONSTANT Zero <- Pass",
        ),
        (
            "ViewLiteral",
            Answer::Compiles(End::Pass, (1, 4, 1)),
            "VIEW Zero",
        ),
        (
            "ViewInfinite",
            Answer::Declines(End::InitError, (0, 1, 1), Decline::Feature),
            "VIEW NatPair",
        ),
        (
            "ViewUnlikeMembers",
            Answer::DeclinesUncounted(End::InitError, Decline::Identity),
            "VIEW Mixed",
        ),
        (
            "ViewLaterFailure",
            Answer::Compiles(End::InitError, (1, 3, 1)),
            "VIEW Picky",
        ),
        (
            "ViewAlwaysFails",
            Answer::Compiles(End::InitError, (0, 1, 1)),
            "VIEW DivZero\nCONSTRAINT Low",
        ),
        (
            "ViewNoStateKept",
            Answer::Compiles(End::Pass, (0, 3, 1)),
            "VIEW DivZero\nCONSTRAINT None",
        ),
        (
            "ViewUnlikeInOneBranch",
            Answer::DeclinesUncounted(End::InitError, Decline::Interned),
            "VIEW Sometimes",
        ),
        (
            "ViewPrints",
            Answer::Declines(End::InitError, (0, 1, 1), Decline::Effect),
            "VIEW Shown",
        ),
    ] {
        case(name, main, &format!("CHECK_DEADLOCK FALSE\n{checks}")).gives(answer);
    }
}

#[test]
fn constraints_prune_states_and_steps() {
    case(
        "Constraints",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x+1
Bound == x <= 4
Act == x' # 3",
        "CONSTRAINT Bound\nACTION_CONSTRAINT Act",
    )
    .compiles(End::Pass, (3, 4, 3));
    // TLC checks the invariant on the state the constraint prunes
    case(
        "PrunedEnabled",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Bound == x <= 1
Inv == ENABLED Next",
        "CONSTRAINT Bound\nINVARIANT Inv",
    )
    .compiles(End::Pass, (2, 3, 2));
    // the guard reads the length the Append gives, past what the constraint keeps
    case(
        "CutShortGuard",
        r"EXTENDS Integers, Sequences
VARIABLES s, x
Init == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>> /\ x = 0
Next == Len(Append(s, 1)) > 12 /\ UNCHANGED s /\ x' = 1
Bound == Len(s) <= 12 /\ x <= 0
TypeOK == s \in Seq(Int)",
        "CONSTRAINT Bound\nINVARIANT TypeOK",
    )
    .compiles(End::Pass, (1, 2, 1));
    for (name, answer, check) in [
        (
            "ConstraintFault",
            Answer::Compiles(End::NextError, (1, 2, 1)),
            "CONSTRAINT Bound",
        ),
        (
            "ActionConstraintFault",
            Answer::Compiles(End::NextError, (1, 2, 1)),
            "ACTION_CONSTRAINT Act",
        ),
    ] {
        case(
            name,
            r"EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 0
Bound == 1 \div x > 0
Act == 1 \div x' > 0",
            check,
        )
        .gives(answer);
    }
}

/// A value past the width asked for stops the search as an encoding overflow, never wraps
#[test]
fn an_integer_past_its_width_overflows() {
    let probed = case(
        "Overflow",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x+1",
        "",
    )
    .int_bits(2)
    .compile_only();
    let model = probed.expect("a compiled model");
    let VarRepr::Int { min: 0, max, .. } = model.package.plan().schema.vars[0].repr else {
        panic!("an integer from 0");
    };
    // every value the width holds is reached, and the one step past it is the overflow
    assert_eq!(model.failures(), (max as usize + 1, 0, 1));
    model.engines_agree();
    let probed = case(
        "IntRoom",
        r"EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == \/ x = 0 /\ x' = -1
        \/ x = 1 /\ x' = 4
        \/ x \in {-1, 4} /\ UNCHANGED x",
        "",
    )
    .int_bits(2);
    probed.compiles(End::Pass, (4, 6, 2));
}

#[test]
fn an_error_in_next_stops_where_tlc_stops() {
    case(
        "AssertInNext",
        r#"EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\ x' = x+1 /\ Assert(x < 2, "stop")"#,
        "",
    )
    .compiles(End::NextError, (3, 3, 3));
    case(
        "FaultBeforeGuard",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ 1 \div x > 0 /\ x # 0 /\ x' = 1",
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
    case(
        "GuardBeforeFault",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x # 0 /\ 1 \div x > 0 /\ x' = 1",
        "CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (1, 1, 1));
    case(
        "ComposedFault",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 1
First == x' = x-1
Second == x' = 1 \div x
Next == First \cdot Second",
        "",
    )
    .compiles(End::NextError, (1, 2, 1));
    case(
        "Composed",
        r"EXTENDS Naturals
VARIABLE x
a \oslash b == a + b
A == x' = x \oslash 1
Init == x = 0
Next == x < 2 /\ (A \cdot A)",
        "CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 3, 2));
}

#[test]
fn a_composition_in_a_property_alone_leaves_its_steps_checked() {
    let steps = r"EXTENDS Integers
VARIABLE x
Init == x = 0
Inc == x' = x + 1
Dec == x' = x - 1
";
    case(
        "ComposedUnread",
        &format!(
            r"{steps}Prop == [][x' > x \/ Inc \cdot Dec]_x
Next == x < 2 /\ x' = x + 1"
        ),
        "CHECK_DEADLOCK FALSE PROPERTY Prop",
    )
    .compiles(End::Pass, (3, 3, 3));
    case(
        "ComposedStepChecked",
        &format!(
            r"{steps}Prop == [][x' > x]_x
Next == x < 3 /\ (Inc \cdot Inc)"
        ),
        "CHECK_DEADLOCK FALSE PROPERTY Prop",
    )
    .declines(End::Pass, (3, 5, 3), Decline::Feature);
}

#[test]
fn an_error_in_init_keeps_the_states_before_it() {
    for (name, answer, init, check) in [
        (
            "InitViewFault",
            Answer::Compiles(End::InitError, (1, 2, 1)),
            "x = 0",
            "VIEW Key",
        ),
        (
            "InitConstraintFault",
            Answer::Compiles(End::InitError, (1, 2, 1)),
            "x = 0",
            "CONSTRAINT Bound",
        ),
        (
            "InitFault",
            Answer::Compiles(End::InitError, (1, 1, 1)),
            r"x = 0 /\ 1 \div x > 0",
            "",
        ),
    ] {
        case(
            name,
            &format!(
                r"EXTENDS Naturals
VARIABLE x
Init == x = 1 \/ ({init})
Next == UNCHANGED x
Key == 1 \div x
Bound == Key > 0"
            ),
            check,
        )
        .gives(answer);
    }
    case(
        "InitConstraintAssert",
        "EXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2\nNext == UNCHANGED x\nKeep == IF x = 2 THEN Assert(FALSE, \"l\u{e9}te\") ELSE TRUE\nInv == TRUE",
        "CONSTRAINT Keep\nINVARIANT Inv",
    )
    .compiles(End::InitError, (2, 3, 1));
    case(
        "InitUndisturbed",
        r"EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
Inv == x \in 0..2",
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (3, 6, 1));
}

/// Init keeps a state once and counts it each time it generates it, while a disjunction after
/// every variable is assigned is a guard that generates nothing
#[test]
fn init_counts_repeats_and_keeps_one() {
    case(
        "InitDup",
        r"EXTENDS Naturals
VARIABLE x
Init == (x \in 0..1) \/ (x \in 1..2)
Next == x' = x",
        "",
    )
    .compiles(End::Pass, (3, 7, 1));
    case(
        "InitGuard",
        r"EXTENDS Naturals
VARIABLE x
Init == x \in 0..2 /\ (x = 0 \/ x = 0)
Next == x' = x",
        "",
    )
    .compiles(End::Pass, (1, 2, 1));
    for (name, init) in [
        (
            "FilteredInit",
            r"can \in {c \in Can : c.black + c.white \in 1..40}",
        ),
        (
            "WalkedInit",
            r"\E c \in Can : c.black + c.white \in 1..40 /\ can = c",
        ),
    ] {
        case(
            name,
            &format!(
                r"EXTENDS Naturals
VARIABLE can
Can == [black : 0..40, white : 0..40]
Init == {init}
Next == UNCHANGED can
TypeOK == can \in Can"
            ),
            "INVARIANT TypeOK",
        )
        .compiles(End::Pass, (860, 1720, 1));
    }
}

/// `words` words of state: two 31-bit integers to a word
struct Words(usize);

impl Words {
    fn each(&self, f: impl Fn(usize) -> String, by: &str) -> String {
        (1..=2 * self.0).map(f).collect::<Vec<_>>().join(by)
    }

    fn names(&self) -> String {
        self.each(|k| format!("w{k}"), ", ")
    }

    fn init(&self) -> String {
        self.each(|k| format!("w{k} = {k}"), r" /\ ")
    }

    /// Every integer replaced by `by` less itself
    fn flip(&self, by: usize) -> String {
        self.each(|k| format!("w{k}' = {by} - w{k}"), r" /\ ")
    }
}

/// 18 words is past what a GPU register file holds unspilled, and 19 past the widest corpus
/// state
#[test]
fn states_of_one_to_nineteen_words() {
    for words in 1..=19 {
        let w = Words(words);
        let last = 2 * words;
        let m = case(
            &format!("Wide{words}"),
            &format!(
                "EXTENDS Integers\nVARIABLES {}\nInit == {}\nNext == w1 < 100 /\\ {}\nOK == w{last} = {last}",
                w.names(),
                w.init(),
                w.flip(i32::MAX as usize),
            ),
            "INVARIANT OK",
        )
        .compiles(violated("OK"), (2, 2, 2));
        assert_eq!(m.package.layout().words(), words);
    }
}

/// 513 actions, past any table of 512, over states of 12 and 18 words
#[test]
fn many_actions_over_wide_states() {
    for width in [12, 18] {
        let actions = (1..=513)
            .map(|i| format!("            \\/ f' = [f EXCEPT ![1] = {i}]"))
            .collect::<Vec<_>>()
            .join("\n");
        case(
            &format!("Dispatch{width}"),
            &format!(
                "EXTENDS Naturals\nVARIABLE f\nInit == f = [i \\in 1..{} |-> 0]\nNext == /\\ f[1] = 0\n        /\\ (\n{actions}\n           )\nValue == CASE f[1] = 0 -> 0 [] f[1] = 1 -> 1 [] OTHER -> 2\nOK == Value <= 2",
                width * 2
            ),
            "INVARIANT OK\nCHECK_DEADLOCK FALSE",
        )
        .compiles(End::Pass, (514, 514, 2));
    }
    // as many successors of one state
    for (name, answer, next) in [
        (
            "DispatchFamily",
            Answer::Compiles(End::Pass, (514, 514, 2)),
            r"\E i \in 1..513 : x' = i".to_string(),
        ),
        (
            "DispatchActions",
            Answer::Compiles(End::Pass, (514, 514, 2)),
            (1..=513)
                .map(|i| format!("\n           \\/ x' = {i}"))
                .collect(),
        ),
    ] {
        case(
            name,
            &format!("EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == /\\ x = 0\n        /\\ {next}\nValue == CASE x = 0 -> 0 [] x = 1 -> 1 [] OTHER -> 2\nOK == Value <= 2"),
            "INVARIANT OK\nCHECK_DEADLOCK FALSE",
        )
        .gives(answer);
    }
}

#[test]
fn records_and_sets_pack() {
    case(
        "PackedAggregates",
        r"EXTENDS Naturals, FiniteSets
VARIABLES x, y
Init == /\ x = [a |-> TRUE, b |-> FALSE] /\ y = {1}
Next == /\ x' = [a |-> x.b, b |-> x.a]
        /\ y' = IF x.a THEN {1,2} ELSE {1}
OK == Cardinality(y) = 1",
        "INVARIANT OK",
    )
    .compiles(violated("OK"), (2, 2, 2));
    case(
        "NullableRecord",
        r"CONSTANT None
VARIABLE x
Init == x = None
Next == x' = IF x = None THEN [a |-> TRUE] ELSE None
OK == x = None",
        "CONSTANT None = None\nINVARIANT OK",
    )
    .compiles(violated("OK"), (2, 2, 2));
}

#[test]
fn sets_of_a_wide_base_stay_sparse() {
    for (name, answer, init, next, ok) in [
        (
            "SparseKept",
            Answer::Compiles(End::Pass, (1, 2, 1)),
            "{1, 4000}",
            "UNCHANGED x",
            "Cardinality(x) = 2",
        ),
        (
            "SparseInsertRemove",
            Answer::Compiles(violated("OK"), (2, 2, 2)),
            "{4000}",
            r"x' = x \cup {1} \/ x' = x \ {1}",
            r"1 \notin x",
        ),
    ] {
        let m = case(
            name,
            &format!(
                r"EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = {init}
Next == {next}
TypeOK == /\ x \subseteq 1..1000000 /\ Cardinality(x) <= 3
OK == {ok}"
            ),
            "INVARIANT TypeOK OK",
        )
        .gives(answer)
        .expect("a compiled model");
        assert!(matches!(
            m.package.plan().schema.vars[0].repr,
            VarRepr::SparseSet { .. }
        ));
    }
    // both of Next's disjuncts test the fields a member of the set has
    let cases = [
        ("PacketFields", Answer::Compiles(End::Deadlock, (4, 5, 3))),
        ("GuardedPacket", Answer::Compiles(End::Deadlock, (2, 2, 2))),
    ];
    each_gives(cases.map(|(name, answer)| (Case::repo("tests/specs", name, name), answer)));
}

#[test]
fn sequences_pack_and_widen() {
    case(
        "SequenceSwap",
        r"EXTENDS Naturals, Sequences
VARIABLE x
Init == x = <<1,2>>
Next == x' = <<x[2],x[1]>>
OK == Head(x) = 1",
        "INVARIANT OK",
    )
    .compiles(violated("OK"), (2, 2, 2));
    case(
        "RecastWide",
        r"EXTENDS Naturals, Sequences
VARIABLES src, dst
TypeOK == /\ src \in Seq(1..8) /\ Len(src) <= 16
          /\ dst \in Seq(0..1023) /\ Len(dst) <= 16
Init == src = <<1, 3, 8, 4, 5, 2, 6, 7, 1, 2, 4, 6, 8, 5>> /\ dst = <<>>
Next == dst' = src /\ UNCHANGED src
OK == dst = <<>> \/ dst = <<1, 3, 8, 4, 5, 2, 6, 7, 1, 2, 4, 6, 8, 5>>",
        "INVARIANT TypeOK\nINVARIANT OK",
    )
    .compiles(End::Pass, (2, 3, 2));
    case(
        "SortWide",
        r"EXTENDS Naturals, Sequences, TLC
VARIABLE s
TypeOK == s \in Seq(0..65535) /\ Len(s) <= 9
Init == s = <<8, 2, 5, 1, 7, 3, 4, 6>>
Next == s' = SortSeq(s, LAMBDA a, b : a < b)
OK == s = <<8, 2, 5, 1, 7, 3, 4, 6>> \/ s = <<1, 2, 3, 4, 5, 6, 7, 8>>",
        "INVARIANT TypeOK\nINVARIANT OK",
    )
    .declines(End::Pass, (2, 3, 2), Decline::Feature);
    case(
        "SequenceCopy",
        r"EXTENDS Naturals, Sequences
VARIABLES src, dst
TypeOK == /\ src \in Seq(1..3) /\ Len(src) <= 4
          /\ dst \in Seq(Seq(1..3)) /\ Len(dst) <= 4
Init == src = <<1, 3>> /\ dst = << <<1,2,3,1>> >>
Next == dst' = [dst EXCEPT ![1] = src] /\ UNCHANGED src
Inv == dst[1] # <<1, 3>>",
        "INVARIANT TypeOK Inv",
    )
    .compiles(violated("Inv"), (2, 2, 2));
    case(
        "FunctionCopy",
        r"EXTENDS Integers
VARIABLES src, dst
TypeOK == src \in UNION {[0..(n - 1) -> 0..2] : n \in 0..4}
Init == src = [k \in 0..1 |-> k + 1] /\ dst = [k \in {} |-> 0]
Next == dst' = src /\ UNCHANGED src
Inv == dst # [k \in 0..1 |-> k + 1]",
        "INVARIANT TypeOK Inv",
    )
    .compiles(violated("Inv"), (2, 2, 2));
    case(
        "VariantCopy",
        r"EXTENDS Naturals
VARIABLES src, dst
TypeOK == src \in ([a : Nat] \cup [b : Nat] \cup [c : Nat])
Init == src = [b |-> 2] /\ dst = [a |-> 0]
Next == dst' = src /\ UNCHANGED src
Inv == dst # [b |-> 2]",
        "INVARIANT TypeOK Inv",
    )
    .compiles(violated("Inv"), (2, 2, 2));
    case(
        "EmptyLogs",
        r"EXTENDS Naturals, Sequences
VARIABLES logs, x
Init == logs = [i \in 1..2 |-> <<>>] /\ x = 0
Next == logs' = logs /\ x' = 1 - x
TypeOK == logs \in [1..2 -> {<<>>}] /\ x \in 0..1
Empty == /\ SubSeq(logs[1], 1, x - x) = <<>>
         /\ SubSeq([i \in 1..Len(logs[2]) |-> i], 1, 0) = <<>>",
        "INVARIANTS TypeOK Empty",
    )
    .compiles(End::Pass, (2, 3, 2));
    case(
        "ConstrainedEnumChain",
        r#"EXTENDS Naturals, Sequences, TLC
VARIABLES q, x
Init == q = <<>> /\ x \in 1..2
Next == /\ Len(q) < 3
        /\ x' \in 1..2
        /\ \/ q' = Append(q, [p |-> ("a" :> x)])
           \/ q' = Append(q, [p |-> ("a" :> x) @@ ("b" :> x)])
Inv == Len(q) < 5
Con == Len(q) < 2"#,
        "INVARIANT Inv\nCONSTRAINT Con",
    )
    .compiles(End::Pass, (10, 42, 2));
}

#[test]
fn a_sequence_grows_to_its_bound() {
    for k in [5, 11, 12, 40] {
        let states = k as u64 + 1;
        case(
            &format!("Grow{k}"),
            &format!(
                r"EXTENDS Naturals, Sequences
VARIABLE s
TypeOK == s \in Seq(0..1023) /\ Len(s) <= {k}
Init == s = <<>>
Next == Len(s) < {k} /\ s' = Append(s, 1023)"
            ),
            "INVARIANT TypeOK\nCHECK_DEADLOCK FALSE",
        )
        .compiles(End::Pass, (states, states, states));
    }
}

#[test]
fn symmetry() {
    case(
        "SymmetryScalar",
        r"EXTENDS TLC
CONSTANTS A,B
VARIABLE x
Init == x \in {A,B}
Next == x' \in {A,B}
Sym == Permutations({A,B})
OK == x = A",
        "CONSTANTS A = A B = B\nSYMMETRY Sym\nINVARIANT OK",
    )
    .compiles(End::Pass, (1, 4, 1));
    case(
        "SymmetryFactored",
        r"EXTENDS TLC
CONSTANTS a,b,c,d,e,f,g,h
P == {a,b,c,d}
R == {e,f,g,h}
VARIABLES x,y
Init == /\ x \in P /\ y \in R
Next == UNCHANGED <<x,y>>
Sym == Permutations(P) \cup Permutations(R)",
        "CONSTANTS a=a b=b c=c d=d e=e f=f g=g h=h\nSYMMETRY Sym",
    )
    .compiles(End::Pass, (1, 17, 1));
    case(
        "SymmetryInternedTie",
        r"EXTENDS TLC
CONSTANTS p1, p2
VARIABLES q, flag
Sym == Permutations({p1,p2})
Init == q = << >> /\ flag = TRUE
Next == UNCHANGED <<q,flag>>",
        "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym",
    )
    .compiles(End::Pass, (1, 2, 1));
    case(
        "SymmetryView",
        r"EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, y
Sym == Permutations({s1, s2})
V == y
Init == x \in {s1, s2} /\ y = 0
Next == y < 2 /\ x' \in {s1, s2} /\ y' = y + 1",
        "CONSTANTS s1 = s1 s2 = s2\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 6, 3));
    // the view leaves out the variable whose value TLC cannot fingerprint
    case(
        "SymmetryViewOmitted",
        r"EXTENDS TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, TRUE}",
        "CONSTANTS s1 = s1 s2 = s2\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE",
    )
    .declines(End::NextError, (1, 2, 1), Decline::Identity);
    for (spec, answer, cfg) in [
        (
            "SymBounds",
            Answer::Compiles(End::Pass, (3, 7, 1)),
            "SymBounds",
        ),
        (
            "InternSymSeqs",
            Answer::Compiles(End::Pass, (115, 223, 8)),
            "InternSymSeqs",
        ),
        (
            "SymWalk",
            Answer::Stops(End::NextError, (1, 2, 1), Some(TrapReason::OutsideUniverse)),
            "SymWalk",
        ),
        (
            "SymSparse",
            Answer::Compiles(End::Pass, (7, 13, 3)),
            "SymSparse",
        ),
        (
            "SymFactor",
            Answer::Compiles(End::Pass, (280, 1961, 13)),
            "SymFactor",
        ),
        (
            "SymFactorCoupled",
            Answer::Compiles(End::Pass, (43, 159, 13)),
            "SymFactorCoupled",
        ),
    ] {
        Case::regress(spec, cfg).gives(answer);
    }
}

/// Images TLC cannot compare stop it, and ones it orders by size alone do not
#[test]
fn symmetry_over_values_of_unlike_types() {
    let two = "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let three = "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let cycle = |values: [&str; 3]| {
        let [a, b, c] = values;
        format!(
            r"Init ==
    \/ x = (p1 :> {a}) @@ (p2 :> {b}) @@ (p3 :> {c})
    \/ x = (p1 :> {b}) @@ (p2 :> {c}) @@ (p3 :> {a})
    \/ x = (p1 :> {c}) @@ (p2 :> {a}) @@ (p3 :> {b})
Next == UNCHANGED x"
        )
    };
    let swap = |a: &str, b: &str| {
        format!(
            "EXTENDS Integers, TLC\nCONSTANTS p1, p2\nVARIABLE x\nSym == Permutations({{p1, p2}})\nInit ==\n    \\/ x = (p1 :> {a}) @@ (p2 :> {b})\n    \\/ x = (p1 :> {b}) @@ (p2 :> {a})\nNext == UNCHANGED x"
        )
    };
    case(
        "SymScalars",
        &format!(
            "EXTENDS TLC\nCONSTANTS b_1, u, p1, p2, p3\nVARIABLE x\nSym == Permutations({{p1, p2, p3}})\n{}",
            cycle(["u", "FALSE", "b_1"])
        ),
        &format!("CONSTANTS b_1 = b_1 u = u\n{three}"),
    )
    .stops(End::InitError, Some((0, 1, 1)), None);
    case("SymEqualFunctions", &swap("(FALSE :> 1)", "(0 :> 1)"), two).stops(
        End::InitError,
        Some((0, 1, 1)),
        None,
    );
    // TLC compares the images as it fingerprints the state, which it has counted by then
    case("SymEqualTuples", &swap("<<FALSE>>", "<<0>>"), two).stops(
        End::InitError,
        Some((0, 2, 1)),
        None,
    );
    for (name, answer, values) in [
        (
            "SymFunctionSizes",
            Answer::Compiles(End::Pass, (1, 4, 1)),
            ["(FALSE :> 1)", "(0 :> 1 @@ 1 :> 1)", "(-1 :> 1 @@ 2 :> 1)"],
        ),
        (
            "SymTupleSizes",
            Answer::Compiles(End::Pass, (1, 4, 1)),
            ["<<FALSE>>", "<<0, 1>>", "<<-1, 2>>"],
        ),
    ] {
        case(
            name,
            &format!(
                "EXTENDS Integers, TLC\nCONSTANTS p1, p2, p3\nVARIABLE x\nSym == Permutations({{p1, p2, p3}})\n{}",
                cycle(values)
            ),
            three,
        )
        .gives(answer);
    }
    case(
        "SymInternedImage",
        r"EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2
VARIABLE q
F == (p1 :> 0) @@ (p2 :> FALSE)
Sym == Permutations({p1, p2})
Init == q = <<<<F>>>>
Grow == Len(q) < 2 /\ q' = Append(q, <<F>>)
Prune == q # << >> /\ q' = SelectSeq(Tail(q), LAMBDA s : Len(s) > 0)
Next == Grow \/ Prune
TypeOK == q \in Seq(Seq({F}))",
        &format!("{two}INVARIANT TypeOK"),
    )
    .stops(
        End::InitError,
        Some((0, 1, 1)),
        Some(TrapReason::OutsideUniverse),
    );
}

/// Every kind of PROPERTY compiles into the module's liveness tables, beside the safety search
#[test]
fn properties_compile_beside_the_search() {
    case(
        "Liveness",
        r"VARIABLE x
Init == x = FALSE
Next == x' = ~x
Progress == []<>x
Changes == [][x' # x]_x",
        "PROPERTY Progress Changes",
    )
    .compiles(End::LivenessViolated("Progress".into()), (2, 3, 2));
    case(
        "ViewLiveness",
        r"VARIABLE x
Init == x = FALSE
Next == x' = ~x
Key == x
Starts == ~x
Progress == []<>x
OK == ~x",
        "VIEW Key\nPROPERTY Starts Progress\nINVARIANT OK",
    )
    .compiles(violated("OK"), (2, 2, 2));
    // a call of a state predicate is checked on the initial states, by the operator's name
    case(
        "PropertyCall",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Drop(a, b) == a
Property == Drop(x = 1, x' = 0)",
        "PROPERTY Property",
    )
    .compiles(End::PropertyViolated("Drop".into()), (1, 1, 1));
    case(
        "ActionProperty",
        r"VARIABLE x
Init == x = FALSE
Next == x' = ~x
Changes == [][x' # x]_x",
        "PROPERTY Changes",
    )
    .compiles(End::Pass, (2, 3, 2));
    for (cfg, answer) in [
        (
            "LiveCounterUnfair",
            Answer::Compiles(End::LivenessViolated("ReachesN".into()), (4, 5, 4)),
        ),
        ("LiveCounter", Answer::Compiles(End::Pass, (4, 5, 4))),
    ] {
        Case::regress("LiveCounter", cfg).gives(answer);
    }
    let cases = [
        ("InternLive", Answer::Compiles(End::Pass, (4, 5, 4))),
        (
            // `Next` reads the level, which the compiled search does not keep
            "LiveInitPropOrder",
            Answer::Declines(
                End::PropertyViolated("First".into()),
                (1, 1, 1),
                Decline::Effect,
            ),
        ),
        (
            "LiveSquareOrder",
            Answer::Compiles(End::LivenessError, (2, 2, 2)),
        ),
        ("LiveStepEvalArena", Answer::Compiles(End::Pass, (3, 3, 3))),
        (
            "LiveInitPruneDiv",
            Answer::Compiles(End::InitTemporalError, (1, 2, 1)),
        ),
    ];
    each_gives(cases.map(|(name, answer)| (Case::regress(name, name), answer)));
}

#[test]
fn prints_are_made_in_order() {
    let m = case(
        "PrintToggle",
        r"EXTENDS TLC
VARIABLE x
Init == x = FALSE
Next == /\ PrintT(x) /\ x' = ~x",
        "",
    )
    .compiles(End::Pass, (2, 3, 2));
    assert_eq!(m.prints(), [["FALSE"], ["TRUE"]]);
    let meta = &m.lir().meta;
    assert!(meta.runtime && meta.prints && !meta.one_worker);
}

/// TLC walks the first context of a universal action and then the others from the last, the
/// first bound varying fastest
#[test]
fn a_universal_action_prints_in_tlcs_order() {
    let contexts = case(
        "Contexts",
        r"EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\ x < 1 /\ \A a \in {1,2}, b \in {1,2} : PrintT(10 * a + b)
        /\ x' = x + 1",
        "CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 2, 2));
    assert_eq!(contexts.prints().concat(), ["11", "22", "12", "21"]);
}

/// TLC generates a successor for each witness of a quantifier that assigns nothing
#[test]
fn a_witness_is_a_successor() {
    case(
        "TwoWitnesses",
        r"EXTENDS Naturals
VARIABLE s
Init == s = 1..12
Next == /\ \E a \in s : a <= 2
        /\ UNCHANGED s",
        "",
    )
    .compiles(End::Pass, (1, 3, 1));
    case(
        "CopyCounts",
        r"EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == /\ \E a \in 1..3 : a > x
        /\ x' = 1",
        "",
    )
    .compiles(End::Pass, (2, 7, 1));
    case(
        "SetWitnesses",
        r"EXTENDS Naturals
VARIABLE x
Init == x = {1, 2, 3}
Next == UNCHANGED x
Some == \E i \in x : i = 2
All == \A i \in x : i # 3",
        "INVARIANT Some All",
    )
    .compiles(violated("All"), (1, 1, 0));
}

/// 2^31 copies of one successor, which neither TLC nor an engine can list, and the counts
/// either side of the 30 bits a packed count takes. A universal guard past them compiles as
/// one factored count, so the first copy is checked before the count overflows
#[test]
fn a_fork_past_the_packed_count() {
    let fork = |n: u32| {
        (0..3)
            .map(|i| format!("/\\ \\E a{i} \\in 1..{n} : TRUE"))
            .collect::<Vec<_>>()
            .join("\n    ")
    };
    for (name, forks) in [
        ("ForkWide", fork(1024)),
        ("ForkFits", fork(1023)),
        (
            "ForkNested",
            r"/\ \A i \in 1..31 : (TRUE \/ TRUE)".to_owned(),
        ),
    ] {
        let r = case(
            name,
            &format!(
                "EXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext ==\n    {forks}\n    /\\ x' = 1\nInv == x = 0"
            ),
            "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
        )
        .compile_only();
        assert!(r.is_ok(), "{name}: {:?}", r.err());
    }
}

/// Actions of one name keep their own TLC index
#[test]
fn repeated_action_names_keep_their_ids() {
    let m = case(
        "ActionIds",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Step(n) == x' = (x + n) % 3
Next == Step(1) \/ Step(2)",
        "",
    )
    .compiles(End::Pass, (3, 7, 2));
    assert_eq!(m.lir().meta.tlc_action_ids, [0, 1]);
}

#[test]
fn recursion() {
    let cases = [
        (
            "RecursiveRoot",
            Answer::Compiles(invariant_error("Inv"), (3, 3, 2)),
            r#"EXTENDS Naturals, TLC
Nodes == 1..2
RECURSIVE Root(_, _)
Root(p, n) == IF Assert(p[n] # n + 1, "root check") /\ p[n] = n THEN n ELSE Root(p, p[n])
VARIABLE parent
Init == parent = [n \in Nodes |-> n]
Next == \E a, b \in Nodes : parent[a] = a /\ Root(parent, b) # a /\ parent' = [parent EXCEPT ![a] = b]
Inv == \A n \in Nodes : parent[Root(parent, n)] = Root(parent, n)"#,
            "INVARIANT Inv",
        ),
        (
            "RecursiveSum",
            Answer::Compiles(End::Pass, (100, 101, 100)),
            r"EXTENDS Integers
VARIABLE x
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Init == x = 0
Next == x' = IF x >= 93 THEN x - 93 ELSE x + 7
TypeOK == x \in 0..99
Inv == Sum(x) >= 0",
            "INVARIANT TypeOK\nINVARIANT Inv",
        ),
        (
            "TailRecursiveSum",
            Answer::Compiles(End::Pass, (100, 101, 100)),
            r"EXTENDS Integers
VARIABLE n
RECURSIVE SumTo(_, _)
SumTo(k, acc) == IF k = 0 THEN acc ELSE SumTo(k - 1, acc + k)
Init == n = 0
Next == n' = IF n >= 93 THEN n - 93 ELSE n + 7
TypeOK == n \in 0..99
Inv == SumTo(n, 0) >= 0",
            "INVARIANT TypeOK\nINVARIANT Inv",
        ),
        (
            "NoBaseCase",
            Answer::Refused(Decline::Recursion),
            r"EXTENDS Integers
VARIABLE x
RECURSIVE R(_)
R(n) == R(n + 1)
Init == x = 0
Next == UNCHANGED x
Inv == R(x)",
            "INVARIANT Inv",
        ),
    ];
    on_checker_stack(|| {
        each_gives(cases.map(|(name, answer, body, checks)| (case(name, body, checks), answer)));
    });
}

/// A SUBSET family whose continuation forks, over 2^5 and 2^10 subsets of a state's set
#[test]
fn a_subset_family_forks() {
    for (size, some, most, counts) in [(5, 2, 4, (33, 850, 2)), (10, 4, 7, (1025, 914_882, 2))] {
        case(
            &format!("FamilyFork{size}"),
            &format!(
                r#"EXTENDS Naturals, FiniteSets
VARIABLES s, pc, rcvd
Init == s = 1..{size} /\ pc = "V0" /\ rcvd = {{}}
Step == /\ \E m \in SUBSET s : rcvd' = rcvd \cup m
        /\ \/ (pc = "V0" /\ Cardinality(rcvd') >= {some} /\ pc' = "SE")
           \/ (pc = "V0" /\ Cardinality(rcvd') >= {most} /\ pc' = "AC")
           \/ (pc = "SE" /\ Cardinality(rcvd') >= {most} /\ pc' = "AC")
           \/ (pc = "AC" /\ pc' = "AC")
Next == (Step /\ UNCHANGED s) \/ UNCHANGED <<s, pc, rcvd>>
TypeOK == s \subseteq 1..{size} /\ pc \in {{"V0", "SE", "AC"}} /\ rcvd \subseteq 1..{size}"#
            ),
            "INVARIANT TypeOK",
        )
        .compiles(End::Pass, counts);
    }
}

/// A filter that ranges over subsets reads each whole subset, so an error on one stops TLC
#[test]
fn a_filter_over_subsets() {
    for (name, answer, pred) in [
        (
            "SubsetMembers",
            Answer::Compiles(End::Pass, (2, 4, 1)),
            "e % 7 = 0",
        ),
        (
            "SubsetWhole",
            Answer::Compiles(End::Pass, (256, 512, 1)),
            r"e \in E",
        ),
        (
            "SubsetAssert",
            Answer::Declines(End::InitError, (2, 2, 1), Decline::Identity),
            "Assert(e # 2, \"e = 2\")",
        ),
        (
            "SubsetInt",
            Answer::Declines(End::InitError, (1, 1, 1), Decline::Identity),
            "e",
        ),
    ] {
        case(
            name,
            &format!(
                "EXTENDS Naturals, TLC\nVARIABLE s\nInit == s \\in {{E \\in SUBSET (1..8) : \\A e \\in E : {pred}}}\nNext == s' = s"
            ),
            "",
        )
        .gives(answer);
    }
}

/// Operations that need a value from TLC's own run, which no compiled search keeps
#[test]
fn java_operators_that_read_the_run() {
    let main = |extends: &str, next: &str, inv: &str| {
        format!(
            "EXTENDS Naturals, {extends}\nVARIABLE x\nInit == x = 0\nNext == {next}\nInv == {inv}"
        )
    };
    for (name, answer, extends, next, inv) in [
        (
            "ReadsTrace",
            Answer::Declines(End::Pass, (2, 3, 2), Decline::Feature),
            "TLCExt",
            "x' = 1 - x",
            "Trace # <<>>",
        ),
        (
            "ReadsLevel",
            Answer::Declines(End::Pass, (2, 3, 2), Decline::Effect),
            "TLC",
            "x' = 1 - x",
            r#"TLCGet("level") < 9"#,
        ),
        (
            "WritesRegister",
            Answer::Compiles(End::Pass, (2, 3, 2)),
            "TLC",
            r"x' = 1 - x /\ TLCSet(1, x)",
            "TRUE",
        ),
    ] {
        case(name, &main(extends, next, inv), "INVARIANT Inv").gives(answer);
    }
}

#[test]
fn regression_specs() {
    let cases = [
        ("JavaBits", Answer::Compiles(End::Pass, (5, 5, 5))),
        (
            "DyadicMsgs",
            Answer::Stops(End::Pass, (10, 22, 6), Some(TrapReason::Unsupported)),
        ),
        ("RecTailLoop", Answer::Compiles(End::Pass, (1296, 4321, 5))),
        ("AngleWitness", Answer::Compiles(End::Pass, (2, 4, 1))),
        ("SeqTailWord", Answer::Compiles(End::Pass, (7, 22, 4))),
        (
            "TraceWideSeq",
            Answer::Compiles(violated("Bad"), (35, 36, 4)),
        ),
        (
            "RuntimeRegisterIf",
            Answer::Declines(End::Pass, (4, 4, 4), Decline::Effect),
        ),
        (
            "RuntimePrintPrunedFamily",
            Answer::Compiles(violated("Inv"), (2, 5, 2)),
        ),
        (
            "InternLoopEffects",
            Answer::Declines(End::Pass, (4, 4, 4), Decline::Effect),
        ),
        ("InternLazyProduct", Answer::Compiles(End::Pass, (2, 2, 2))),
        ("InternShapes", Answer::Compiles(End::Pass, (107, 152, 9))),
        ("FamilyLoops", Answer::Compiles(End::Pass, (42, 1476, 11))),
        ("FamilyCut", Answer::Compiles(violated("Safe"), (1, 2, 1))),
        (
            "InternActionNest",
            Answer::Compiles(End::Pass, (158, 727, 8)),
        ),
        (
            "InitPrunedInvError",
            Answer::Compiles(invariant_error("Inv"), (0, 2, 1)),
        ),
        (
            "SpillAllPruned",
            Answer::Compiles(violated("Inv"), (0, 1, 0)),
        ),
        ("LazyConstDom", Answer::Compiles(End::Pass, (2, 3, 2))),
        (
            "LazyMemoCheck",
            Answer::Compiles(invariant_error("Inv"), (1, 1, 1)),
        ),
        (
            "GuardedEnumCounter",
            Answer::Compiles(violated("Inv"), (2, 2, 2)),
        ),
        ("Unlift", Answer::Compiles(violated("Inv"), (3, 3, 3))),
        ("Lift", Answer::Compiles(violated("Inv"), (3, 3, 3))),
        (
            "SparseSet",
            Answer::Searched(End::Pass, (18810, 101421, 22)),
        ),
        (
            "SparseInts",
            Answer::Compiles(End::Pass, (11396, 15976, 15)),
        ),
        ("SparseNested", Answer::Compiles(End::Pass, (350, 1163, 15))),
        ("SparseMem", Answer::Compiles(End::Pass, (2292, 7727, 5))),
        (
            "SparseStoreWide",
            Answer::Compiles(End::Pass, (598, 1130, 8)),
        ),
        (
            "SparseBitsetUnion",
            Answer::Stops(End::Pass, (301, 301, 301), None),
        ),
        (
            "SparseNatField",
            Answer::Compiles(End::Pass, (590, 2270, 15)),
        ),
        (
            "SparseGuardedCup",
            Answer::Compiles(End::Pass, (25, 100, 14)),
        ),
        (
            "SparseUnionNewBitset",
            Answer::Compiles(End::Pass, (4, 4, 4)),
        ),
        ("SanyFront", Answer::Compiles(End::Pass, (20, 36, 8))),
        ("InvBoundLt", Answer::Compiles(violated("Inv"), (3, 3, 3))),
        ("InvBoundIn", Answer::Compiles(violated("Inv"), (3, 3, 3))),
        ("InvBoundLe", Answer::Compiles(violated("Inv"), (3, 4, 2))),
        ("InvBoundNat", Answer::Compiles(violated("Inv"), (6, 7, 3))),
        ("InvBoundInit", Answer::Compiles(violated("Inv"), (2, 2, 0))),
        ("InvBoundKept", Answer::Compiles(End::Pass, (4, 5, 4))),
        ("InvBoundCon", Answer::Compiles(violated("Inv"), (1, 2, 1))),
        (
            "InvBoundConPred",
            Answer::Compiles(violated("Inv"), (1, 2, 1)),
        ),
        (
            "InvBoundConViol",
            Answer::Compiles(violated("Inv"), (3, 3, 3)),
        ),
        (
            "InvBoundSeen",
            Answer::Compiles(violated("TypeOK"), (2, 2, 2)),
        ),
    ];
    on_checker_stack(|| {
        each_gives(cases.map(|(name, answer)| (Case::regress(name, name), answer)));
    });
    Case::regress("ParamAssume", "ParamAssume").settles(End::Pass);
    Case::regress("ParamAssume", "ParamAssumeFalse").settles(End::AssumeFailed);
}

/// Definitions reached through an instance or a LET keep their parameters apart
#[test]
fn instances_and_lets() {
    Case::with_modules(
        "Nested",
        &[
            (
                "Nested",
                r"EXTENDS Naturals
VARIABLES x, y
Two == 2
A == INSTANCE Mid WITH v <- x, step <- 1
B == INSTANCE Mid WITH v <- y, step <- Two
Init == x = 0 /\ y = 0
Next == (A!Go /\ UNCHANGED y) \/ (B!Go /\ UNCHANGED x)
Inv == A!Low /\ B!Low",
            ),
            (
                "Mid",
                r"EXTENDS Naturals
CONSTANT step
VARIABLE v
In == INSTANCE Leaf WITH w <- v, by <- step
Go == In!Add
Low == In!Small",
            ),
            (
                "Leaf",
                r"EXTENDS Naturals
CONSTANT by
VARIABLE w
Add == w' = (w + by) % 4
Small == w < 2 + by",
            ),
        ],
        &format!("{SEARCH}INVARIANT Inv\n"),
    )
    .compiles(violated("Inv"), (6, 8, 4));
    case(
        "LetFunction",
        r"EXTENDS Naturals
VARIABLE x
Leaf(a) == LET twice(b) == a + b IN twice(a)
Init == x = 0
Next == x' = LET x1 == Leaf(x)  f[n \in 0..3] == IF n = 0 THEN x1 ELSE f[n - 1] + 1 IN f[2] % 5
Inv == x \in 0..4",
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (4, 5, 4));
}

/// Constant arithmetic, sequences, powersets and CHOOSE fold at startup to TLC's values
#[test]
fn constants_fold_to_tlcs_values() {
    case(
        "Folds",
        r#"EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS m1, m2
VARIABLE x
ASSUME Tail(<<1, 2, 3>>) = <<2, 3>> /\ SubSeq(<<1, 2, 3>>, 2, 2) = <<2>> /\ SubSeq(<<1>>, 2, 1) = <<>>
ASSUME (CHOOSE n \in {3, 1, 2} : n > 1) = 2 /\ (CHOOSE t \in {<<2>>, <<1, 1>>} : TRUE) = <<2>>
ASSUME Cardinality(SUBSET (1..10)) = 1024 /\ UNION SUBSET {1, 2} = {1, 2}
ASSUME (-7) \div 2 = -4 /\ (-7) % 2 = 1 /\ 2^10 = 1024
ASSUME {m1, m2} \ {m1} = {m2} /\ [a : {1}, b : {2}] = {[b |-> 2, a |-> 1]}
C == CHOOSE s \in SUBSET {1, 2, 3} : Cardinality(s) = 2
Init == x \in C
Next == x' = IF x = 1 THEN Cardinality([C -> C]) ELSE 1
Inv == x \in {1, 2, 4}"#,
        "CONSTANTS m1 = m1 m2 = m2\nINVARIANT Inv",
    )
    .compiles(End::Pass, (3, 5, 2));
}

/// The arena tests a value of another kind against `Any` and `Nat`, saying whether TLC can
/// compare the two at all
#[test]
fn lazy_set_membership_takes_values_of_every_kind() {
    let arena = Arena::new(&Intern {
        lazies: vec![LazySet::Any, LazySet::Nat],
        ..Intern::default()
    });
    for (handle, comparable) in [
        (
            arena.get().intern_bool(false).expect("an interned Boolean"),
            false,
        ),
        (
            arena.get().intern_int(-1).expect("an interned integer"),
            true,
        ),
    ] {
        for (index, expected) in [(0, true), (1, false)] {
            let args = [
                Value::int(Int::U32, handle.raw().into()),
                Value::int(Int::U32, index),
            ];
            assert_eq!(
                arena.eval(ArenaFn::MemLazy, &args).expect("a test"),
                Value::Tuple(vec![
                    Value::Bool(expected),
                    Value::Bool(expected || comparable)
                ])
            );
        }
    }
}

/// TLC keeps a recursive function it bounds at constant level from startup, on no state, so a
/// compiled body reading the searched state would pass where TLC stops (exit 75). A search that
/// reaches one declines, whichever entry it reads, and the interpreter gives TLC's answer
#[test]
fn a_recursive_function_startup_kept_is_left_to_the_interpreter() {
    let spec = |entry: &str| {
        format!(
            r"EXTENDS Integers
VARIABLE x
App(op(_)) == op(0)
f[i \in {{0, 1}}] == IF i = 0 THEN App(LAMBDA n : {entry}) ELSE f[i - 1]
Used == App(LAMBDA n : f[1])
Init == x = 0
Next == x' = 1 - x"
        )
    };
    for (name, inv, end, counts) in [
        ("KeptDirect", "f[1] = x", invariant_error("Inv"), (1, 1, 1)),
        ("KeptThrough", "Used = x", invariant_error("Inv"), (1, 1, 1)),
        (
            "KeptDomain",
            r"DOMAIN f = {0, 1} /\ x \in 0..1",
            End::Pass,
            (2, 3, 2),
        ),
    ] {
        case(
            name,
            &format!("{}\nInv == {inv}", spec("x")),
            "INVARIANT Inv",
        )
        .declines(end, counts, Decline::Identity);
    }
    for (name, entry, inv) in [
        ("KeptUnused", "x", r"x \in 0..1"),
        ("KeptConstant", "42", r"f[1] = 42 + x - x"),
    ] {
        case(
            name,
            &format!("{}\nInv == {inv}", spec(entry)),
            "INVARIANT Inv",
        )
        .compiles(End::Pass, (2, 3, 2));
    }
}

/// Arena and Convert expressions carry their own runtime checks and must never constant-fold
/// to a singleton shape value and drop an evaluation error
#[test]
fn arena_and_convert_nodes_never_fold_away_runtime_faults() {
    case(
        "ArenaBindApply",
        r#"VARIABLE s
Init == s = <<5>>
Next == s' = <<>>
Inv == s["a"] = 5"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (1, 1, 1));
    case(
        "ArenaBindHead",
        r"EXTENDS Sequences
VARIABLE s
Init == s = <<5>>
Next == s' = <<>>
Inv == Head(s) = 5",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (2, 2, 2));
    case(
        "ArenaBindFirst",
        r"VARIABLE s
Init == s = {5}
Next == s' = {}
Inv == (CHOOSE x \in s : TRUE) = 5",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (2, 2, 2));
    case(
        "ArenaBindConvert",
        r#"EXTENDS Naturals
VARIABLE s
Init == s = <<5>>
Next == s' = <<>>
Inv == s["a"] + 1 = 6"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (1, 1, 1));
    case(
        "ConvertShapeMismatch",
        r#"EXTENDS Naturals
VARIABLE x
Init == x = "a"
Next == x' = 1
Inv == x + 1 = 2"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (1, 1, 1));
}

/// UNCHANGED on a tuple short-circuits at the first differing member even for dynamic values
#[test]
fn unchanged_tuple_short_circuits_dynamic_comparisons() {
    case(
        "UnchangedShortCircuit",
        r#"VARIABLES x, y
Init == x = 0 /\ y = 1
Next == (x' = 1 /\ y' = "a" /\ ~UNCHANGED <<x, y>>) \/ (x' = x /\ y' = y)"#,
        "CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 4, 2));
}

/// Comparing variant records under SYMMETRY must not touch inactive handle payloads
#[test]
fn symmetry_over_variant_records_with_handles_skips_inactive_payloads() {
    case(
        "SymVariantHandle",
        r"EXTENDS TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
Init == x \in {[a |-> 1], [a |-> p1], [b |-> p2]}
Next == x' = x",
        "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 6, 1));
}

/// CHOOSE over a set represented as a universe bitmask decodes the first set bit
#[test]
fn choose_first_lowers_mask_represented_sets() {
    case(
        "MaskChooseFirst",
        r"VARIABLE msgs
Init == msgs = {[a |-> 1], [a |-> 2]}
Next == msgs # {} /\ msgs' = msgs \ {CHOOSE m \in msgs : TRUE}",
        "CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 3, 3));
}

/// Pruned initial-state checks run with an arena sink when invariants call arena operations
#[test]
fn pruned_initial_checks_run_with_arena_sink() {
    // exact repro: pruned ordinal-0 state (x = m1) violates Inv without ICE
    let viol = case(
        "PrunedInitArenaViol",
        r"CONSTANT m1
VARIABLE x
Init == x \in {1, m1}
Next == x' = x
C == x = 1
Inv == x = 1",
        "CONSTANT m1 = m1\nCONSTRAINT C\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .run();
    assert_eq!(viol.reference.end, violated("Inv"));
    assert_eq!(viol.reference.counts, Some((0, 1, 0)));
    let model = viol
        .compiled
        .expect("startup gives snapshot")
        .expect("compiles with arena sink");
    assert_eq!(model.lir().meta.init_pruned, vec![1]);
    assert_eq!(model.lir().meta.init_at, vec![1, 0]);
    assert_eq!(
        model.found().stop,
        Some(warpspec_cranelift::bfs::Stop::Pruned(1))
    );
    model.engines_agree();
    // pruned ordinal-1 state (x = 1) violates Inv after kept x = m1
    case(
        "PrunedInitArenaViolLast",
        r"CONSTANT m1
VARIABLE x
Init == x \in {1, m1}
Next == x' = x
C == x = m1
Inv == x = m1",
        "CONSTANT m1 = m1\nCONSTRAINT C\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(violated("Inv"), (1, 2, 0));
    case(
        "PrunedInitArenaPass",
        r"CONSTANT m1
VARIABLE x
Init == x \in {1, m1}
Next == x' = x
C == x = 1
Inv == x = 1 \/ x = m1",
        "CONSTANT m1 = m1\nCONSTRAINT C\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (1, 3, 1));
}

/// Mutually recursive LET groups of three or more definitions propagate effects to fixpoint
#[test]
fn mutually_recursive_let_effects_reach_fixpoint() {
    case(
        "LetMutRecEffectsNext",
        r"EXTENDS Naturals, TLC
VARIABLE x
SetViaLet(n) ==
  LET RECURSIVE A(_), B(_), C(_)
      A(k) == IF k = 0 THEN TRUE ELSE B(k)
      B(k) == C(k)
      C(k) == TLCSet(1, k) /\ A(k - 1)
  IN A(n)
Init == x = 0
Next == (x = 0 /\ SetViaLet(1) /\ x' = 1) \/ (x = 1 /\ x' = TLCGet(1))",
        "CHECK_DEADLOCK FALSE",
    )
    .declines(End::Pass, (2, 3, 2), Decline::Effect);
}

/// Negative divisors use floor division for `\div` and never form inverted spans for `%`
#[test]
fn negative_divisor_div_and_mod_match_tlc() {
    case(
        "NegDivStep",
        r"EXTENDS Integers
VARIABLE y
Init == y = 0
Next == y' \in {-2, -1, 0}
Inv == y = 0 \/ (0 - 7) \div y >= 4",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(violated("Inv"), (2, 2, 2));
    case(
        "NegModStep",
        r"EXTENDS Integers
VARIABLE y
Init == y = 0
Next == y > -2 /\ y' = y - 1
Inv == y = 0 \/ (0 - 7) % y >= 0",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (2, 2, 2));
}

/// Reflexive `\subseteq` never folds to TRUE on non-set or dynamic operands
#[test]
fn subseteq_on_non_set_raises_eval_error() {
    case(
        "NonSetSubset",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x \subseteq x",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (1, 1, 1));
    case(
        "NonSetSubsetLater",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x = 0 \/ x \subseteq x",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (2, 2, 2));
    case(
        "DynamicNonSetSubset",
        r"EXTENDS Integers
VARIABLE x
Init == x = {1}
Next == x' = 0
Inv == x \subseteq x",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (2, 2, 2));
}

/// An invariant that raises, or whose value is no Boolean, compiles to TLC's evaluation error
/// on the states where it does, whether its sort says so at once or only its value does
#[test]
fn raising_and_non_boolean_invariants_match_tlc() {
    case(
        "AlwaysRaisingInvDiv",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == (1 \div 0) = 0",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (1, 1, 1));
    case(
        "NonBooleanInvStatic",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x + 1",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (1, 1, 1));
    case(
        "NonBooleanInvConditional",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == IF x = 0 THEN TRUE ELSE 1",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (2, 2, 2));
}

/// Non-empty tuples stored in sequence-sorted temporaries prove Head/Tail total without
/// failing Core IR verification with UnguardedPartial, and non-empty sets prove CHOOSE total
#[test]
fn non_empty_seq_and_set_shapes_pass_partial_verification() {
    case(
        "NonEmptySeqHeadTail",
        r"EXTENDS Integers, Sequences
VARIABLE s
Init == s = <<1, 2>>
Next == \/ s' = <<1, 2>>
        \/ s' = <<1, 2, 3>>
Inv == LET r == [a |-> IF s = <<1, 2>> THEN <<10>> ELSE <<20, 30>>]
       IN Head(r.a) > 0 /\ Len(Tail(r.a)) >= 0",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 5, 2));
    case(
        "NonEmptyChooseShape",
        r"EXTENDS Integers
VARIABLE x
Init == x \in {1, 2}
Next == x' = x
Inv == (CHOOSE y \in {x} : TRUE) = x",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 4, 1));
}

/// Conversions across differing function-key reps without an arena lower cleanly rather than
/// crashing LIR construction with an undefined handle table constant
#[test]
fn missing_handle_table_without_arena_does_not_crash_lowering() {
    case(
        "NoArenaOneOfFunRep",
        r#"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv ==
    LET f == [a \in {<<1>>} |-> 1]
        g == [a \in {<<1, 2>>} |-> 2]
        h == IF x = 0 THEN f ELSE g
    IN DOMAIN h # {}"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 3, 2));
}

/// Comma-separated universal quantifier domains and nested `eval` expressions under `\A` keep
/// sound bounds and match TLC on compiled execution without encoding overflow
#[test]
fn universal_quantifier_domains_and_eval_isolation_match_tlc() {
    case(
        "LetQuantDomainComma",
        r#"EXTENDS Naturals
VARIABLES n, f
Init == n \in 1..3 /\ f = [i \in 1..3 |-> 0]
Next == n' \in 1..3 /\ \E p \in 1..3 : f' = [f EXCEPT ![p] = IF @ < 9 THEN @ + 1 ELSE 0]
Keep == LET k == n IN \A b \in {3}, i \in 1..k : f[i] <= 5
TypeOK == f \in [1..3 -> 0..9]"#,
        "CONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (1176, 10587, 24));
    case(
        "EvalUnivIsolation",
        r#"EXTENDS Naturals
VARIABLES clock, flag, y
Init == clock = [p \in 1..3 |-> 0] /\ flag = [p \in 1..3 |-> FALSE] /\ y = 0
Next == \/ /\ \E p \in 1..3 : clock' = [clock EXCEPT ![p] = IF @ < 9 THEN @ + 1 ELSE @]
           /\ flag' = [p \in 1..3 |-> clock'[p] > 5 /\ clock'[1] <= 5]
           /\ y' = y
        \/ flag[2] /\ y' = 100 /\ UNCHANGED <<clock, flag>>
Inv == \A p \in 1..3 : flag[p] = (clock[p] > 5 /\ clock[1] <= 5)"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (1400, 4681, 29));
}

/// Testing membership of a sequence in a set of fixed-length tuples or of a set in a set of
/// smaller-capacity sets answers FALSE on length/capacity mismatch instead of overflowing
#[test]
fn membership_and_comparison_across_seq_tuple_and_set_capacities_match_tlc() {
    case(
        "SeqInSetOfTuples",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, x, hits
Init == q = <<>> /\ x \in 1..2 /\ hits = 0
Next == /\ x' = x
        /\ \/ /\ Len(q) < 3
              /\ \E v \in 1..2 : q' = Append(q, v)
              /\ hits' = IF q' \in {<<x, 1>>, <<x, 2>>} /\ hits < 2 THEN hits + 1 ELSE hits
           \/ /\ Len(q) = 3
              /\ q' = <<>>
              /\ hits' = hits
Inv == (q \in {<<x, 1>>, <<x, 2>>} \/ Len(q) <= 3) /\ hits <= 2"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (78, 118, 12));
    case(
        "SetInSetOfSmallerSets",
        r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES s, seen
All == {<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}
Small == {{<<1>>}, {<<1, 1>>, <<1, 2>>}}
Init == s = {} /\ seen = FALSE
Next == /\ \E x \in All : s' = s \cup {x}
        /\ seen' = (seen \/ s' \in Small)
Inv == (s \in Small => Cardinality(s) <= 2) /\ (s = {<<1>>, <<1, 2>>} => FALSE)"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (19, 77, 5));
    case(
        "NarrowingIfYieldInNext",
        r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES t, x, c, n
Small(k) == {<<k, 1>>, <<k, 2>>}
Big(k) == {<<k, 1>>, <<k, 2>>, <<k + 1, 1>>, <<k + 1, 2>>}
Pick(flag, sm) == IF flag THEN sm ELSE t
Init == x \in 1..2 /\ t = {<<x>>, <<x, 2>>} /\ c \in BOOLEAN /\ n = 0
Next == LET sm == Small(x) IN
        \/ /\ n = 0 /\ n' = 1
           /\ c' = ~c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ Cardinality(Big(x)) = 4
           /\ UNCHANGED <<t, x>>
        \/ /\ n = 1 /\ n' = 0
           /\ c' = ~c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ UNCHANGED <<t, x>>
        \/ /\ n = 0 /\ n' = 0
           /\ c' = c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ UNCHANGED <<t, x>>
        \/ /\ n = 1 /\ n' = 1
           /\ c' = c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ UNCHANGED <<t, x>>"#,
        "CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (8, 20, 2));
}

/// LET and lazy operator arguments must not reuse cached evaluations across Demand, Raising,
/// Mode, or primed-assignment boundaries
#[test]
fn local_name_cache_respects_demand_raising_mode_and_primed_boundaries() {
    // Demand::Value (yielding a variant Bool|Int) must not be reused as Demand::Truth
    case(
        "LetDemandValueThenTruth",
        r#"EXTENDS Naturals, Sequences
VARIABLE x
Init == x \in {0, 1}
Next == x' = 1 - x
Inv ==
    LET p == IF x = 0 THEN TRUE ELSE 1
    IN Len(<<p>>) = 1 /\ (x = 0 => p)"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 4, 1));

    // LET evaluated across Mode::Next and Mode::Primed in the same scope must not alias
    // `cur` with `cur'` (reusing the Mode::Next value would set y' = 2 and violate Inv)
    case(
        "LetNextAndPrimedModeDistinct",
        r#"EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next ==
    LET cur == x
    IN /\ x' = 1 - x
       /\ y' = IF cur = 0 /\ cur' = 1 THEN 1 ELSE 2
Inv == (x = 1 => y = 1) /\ (x = 0 => y \in {0, 2})"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 4, 3));

    // LET evaluated across Raising::Own and Raising::Entry and Mode::Next / Mode::Primed
    case(
        "LetAcrossRaisingAndMode",
        r#"EXTENDS Integers
VARIABLES x, y
Init == x = 1 /\ y = 0
Next ==
    LET cur == x
    IN /\ x' = 0
       /\ y' = IF cur = 1 /\ cur' = 0 THEN 1 ELSE 2
Inv ==
    LET q == 1 \div x
        f == [i \in {1} |-> q]
    IN q = 1 /\ f = [i \in {1} |-> 1]"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (2, 2, 2));

    // Unprimed LET reused across 16 primed assignments alongside a sibling primed LET in the
    // same LET group must compile cleanly and keep exact parity with TLC
    case(
        "UnprimedLetSixteenAssignsParity",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES s, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, chk
Init ==
    /\ s \in SUBSET (1..3)
    /\ v0 = 0 /\ v1 = 0 /\ v2 = 0 /\ v3 = 0
    /\ v4 = 0 /\ v5 = 0 /\ v6 = 0 /\ v7 = 0
    /\ v8 = 0 /\ v9 = 0 /\ v10 = 0 /\ v11 = 0
    /\ v12 = 0 /\ v13 = 0 /\ v14 = 0 /\ v15 = 0
    /\ chk = 0
Next ==
    LET m == Cardinality({k \in s : k % 2 = 1})
           + Cardinality({k \in s : k >= 2})
           + Cardinality(s)
        ok == m <= 10
        after_v0 == v0' + 1
    IN /\ ok
       /\ s' = s
       /\ v0' = IF ok THEN m ELSE 0
       /\ v1' = m /\ v2' = m /\ v3' = m
       /\ v4' = m /\ v5' = m /\ v6' = m /\ v7' = m
       /\ v8' = m /\ v9' = m /\ v10' = m /\ v11' = m
       /\ v12' = m /\ v13' = m /\ v14' = m /\ v15' = m
       /\ chk' = after_v0
Inv == v0 = v15 /\ (v0 = 0 \/ chk = v0 + 1)"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (16, 24, 2));

    // Raising::Entry before Raising::Own on the same LET in one scope
    case(
        "LetEntryBeforeOwnRaising",
        r#"EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x' = 1 - x
Inv ==
    LET q == 4 \div (x + 1)
        f == [i \in {1} |-> q]
    IN f = [i \in {1} |-> q] /\ q > 0"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (2, 3, 2));

    // Lazy operator argument reused across primed variable assignments
    case(
        "LazyArgAcrossPrimedAssignments",
        r#"EXTENDS Naturals
VARIABLES x, y, z
Step(e) ==
    /\ x' = IF x = 0 THEN 1 ELSE 0
    /\ (x = 0 => e = 1)
    /\ y' = x' + 1
    /\ z' = e + y'
Init == x = 0 /\ y = 0 /\ z = 0
Next == Step(IF x' = 1 THEN 1 ELSE y')"#,
        "CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 4, 3));

    // Nested quantifier with shadowed binder over DOMAIN f[p] and interleaved operator calls
    case(
        "ShadowedDomainOfParity",
        r#"EXTENDS Naturals
VARIABLE f
Init == f = [p \in 1..2 |-> [i \in 1..2 |-> 0]]
Next == \E p \in 1..2, i \in 1..2 :
            f' = [f EXCEPT ![p][i] = IF @ < 2 THEN @ + 1 ELSE 0]
Check(k, v) == k = 1 => v <= 1
Keep == \A p \in 1..2 : \A i \in DOMAIN f[p] : \A q \in {1} : Check(q, f[q][i])
TypeOK == f \in [1..2 -> [1..2 -> 0..2]]"#,
        "CONSTRAINT Keep\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (36, 145, 7));

    // LET RECURSIVE that reads a primed variable must track that primed read dynamically
    case(
        "LetRecursivePrimedParity",
        r#"EXTENDS Naturals
VARIABLES x, y, z
Red(k) ==
    LET RECURSIVE it(_)
        it(n) == IF n = 0 THEN x' ELSE it(n - 1) + 1
    IN it(k)
Init == x = 0 /\ y = 0 /\ z = 0
Next ==
    LET r == Red(5)
    IN \/ (x' = 1 /\ y' = r /\ z' = r + 1)
       \/ (x' = 2 /\ y' = r /\ z' = r + 2)
Inv == (x = 1 => y = 6 /\ z = 7) /\ (x = 2 => y = 7 /\ z = 9)"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 7, 2));

    // Nested operator calls passing primed arguments through a LET must track primed reads
    case(
        "NestedOpPrimedLetParity",
        r#"EXTENDS Naturals
VARIABLES x, y
Inner(a) == LET d == a + 1 IN d + d
Outer(e) == Inner(e)
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 4 /\ y' = Outer(Outer(x'))
Inv == y = 0 \/ y = 4 * x + 6"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (5, 6, 5));

    // Nested LET hitting a cached primed LET and dynamic IF catching an unassigned primed read
    // inside a LET must propagate both primed slots and `changing` sensitivity
    case(
        "NestedLetDynamicIfPrimedParity",
        r#"EXTENDS Naturals
VARIABLES flag, y, z
Init == flag = TRUE /\ y = 0 /\ z = 0
Next ==
    LET inner == y' + 1
        outer == IF flag THEN 10 ELSE inner
        wrap == outer + 1
    IN /\ flag' = ~flag
       /\ \/ (flag /\ wrap = 11 /\ y' = 5 /\ z' = wrap)
          \/ (~flag /\ y' = 5 /\ z' = wrap)
Inv == (flag = FALSE => z = 11) /\ (flag = TRUE => z \in {0, 7})"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 4, 3));

    // Dynamic IF catching an unassigned primed read inside a LET before and inside
    // ENABLED <<...>>_v must distinguish `changing = false` vs `changing = true`
    case(
        "LetEnabledChangingSensitivity",
        r#"EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Inv == ENABLED (
    LET inner == y + 1
        outer == IF x = 0 THEN 10 ELSE inner
    IN <<x' = 1 - x /\ outer' = 10>>_outer
)"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(invariant_error("Inv"), (1, 1, 1));

    // ENABLED inside a LET must isolate its witness primed reads from the enclosing LET
    case(
        "EnabledInsideLetParity",
        r#"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv ==
    LET en == ENABLED (x < 2 /\ x' = x + 1)
    IN en = (x < 2) /\ (en \/ x = 2)"#,
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 4, 3));
}

/// Unlike `\cup` and `\cap`, `S \ {}` still checks `S` and exits 75 (TLC core `EvalError`) when
/// `S` is not a set (verified with `tools/tla2tools.jar`: exit 75, 2 distinct / 2 generated /
/// depth 2). Checked directly on compiled raw/opt LIR + Cranelift because the reference
/// interpreter currently refuses `listing S \ T` on non-reducible `S`.
#[test]
fn diff_right_empty_non_set_raises_core_eval_error() {
    use warpspec_abi::FaultKind;

    for (name, expr) in [
        (
            "DiffRightEmptyNonSet",
            "((IF x = 0 THEN {1} ELSE 3) \\ {}) = {}",
        ),
        (
            "DiffDynRightEmptyNonSet",
            "((IF x = 0 THEN {1} ELSE 3) \\ (IF x = 0 THEN {2} ELSE {})) = {}",
        ),
    ] {
        let body = format!(
            "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ ({expr}) /\\ x' = 2)"
        );
        let ran = case(name, &body, "CHECK_DEADLOCK FALSE").run();
        let compiled = ran
            .compiled
            .expect("startup succeeds")
            .unwrap_or_else(|d| panic!("{name}: declined: {d:?}"));
        compiled.checks(End::NextError, (2, 2, 2));
        let faults: Vec<FaultKind> = compiled.lir().meta.sites.iter().map(|s| s.fault).collect();
        assert!(
            faults.contains(&FaultKind::EvalError),
            "{name}: expected core EvalError fault site, got {faults:?}"
        );
        assert!(
            !faults.contains(&FaultKind::ModuleError),
            "{name}: unexpected ModuleError fault site: {faults:?}"
        );
    }
}

/// Converting a larger source set into a wider target sort via `IF`, `CASE`, or set-combine
/// (`\cup`, `\cap`, `\`) must reserve enough `SetRooms` capacity for the converted operands
#[test]
fn converted_set_target_sorts_reserve_source_room() {
    case(
        "ConvertedSetIfAndCombine",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES flag, x
Big == {[a |-> x + i] : i \in 1..4}
Small == {[b |-> 1]}
Init == flag = TRUE /\ x \in {0, 1}
Next ==
    /\ flag' = ~flag
    /\ x' = x
InvIf ==
    LET chosen == IF flag THEN Big ELSE Small
    IN Cardinality(chosen) >= 1
InvCase ==
    LET chosen == CASE flag -> Big [] ~flag -> Small
    IN Cardinality(chosen) >= 1
InvInter == (Big \cap Small) = {}
InvDiffLeftSmall == (Small \ Big) = Small
InvDiffLeftBig == Cardinality(Big \ Small) = Cardinality(Big)
InvUnion == Cardinality(Big \cup Small) = Cardinality(Big) + 1"#,
        "INVARIANT InvIf InvCase InvInter InvDiffLeftSmall InvDiffLeftBig InvUnion\n\
         CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (4, 6, 2));
}

/// Liveness atoms derive stop ownership from lowering: non-stopping atoms stay inlined with
/// no helper function, while atoms that emit a stop compile cleanly with exact TLC parity
#[test]
fn liveness_and_shared_regions_use_emitted_stops() {
    // non-stopping state and step atoms must not force helper functions in the module
    let compiled = case(
        "SilentLivenessInlined",
        r#"VARIABLE x
Init == x = FALSE
Next == x' = ~x
Progress == []<>x
Changes == [][x' # x]_x"#,
        "PROPERTY Progress Changes",
    )
    .compiles(End::LivenessViolated("Progress".into()), (2, 3, 2));
    let helpers: Vec<&str> = compiled
        .lir()
        .funcs
        .iter()
        .map(|f| f.name.as_str())
        .filter(|n| n.starts_with("state_atom_") || n.starts_with("step_atom_"))
        .collect();
    assert!(
        helpers.is_empty(),
        "expected non-stopping liveness atoms to stay inlined, found helpers {helpers:?}"
    );

    // a liveness property whose atom builds a set / performs a stopping check must compile
    // cleanly, outline only stopping atoms, and match TLC
    let compiled = Case::new(
        "LivenessAtomWithSetAndNarrowingStop",
        r#"EXTENDS Naturals, FiniteSets
VARIABLE x
Big == {[a |-> x + i] : i \in 1..4}
Small == {[b |-> 1]}
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Silent == []<>(x = 2)
SetProp == []<>(Cardinality((IF x = 0 THEN Big ELSE Small) \cup Small) >= 1)
DivStep == [][(x' + 1) \div (x + 1) >= 0]_x"#,
        "SPECIFICATION Spec\nPROPERTY Silent SetProp DivStep\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (3, 4, 3));
    let stopping_helpers: Vec<&str> = compiled
        .lir()
        .funcs
        .iter()
        .map(|f| f.name.as_str())
        .filter(|n| n.starts_with("state_atom_") || n.starts_with("step_atom_"))
        .collect();
    assert!(
        !stopping_helpers.is_empty(),
        "expected stopping liveness atoms to outline helper functions"
    );
}

/// TLC 2026.11.28 builds a function over a listed set before `Init` applies it, so an entry no
/// key asks for can fail. It enters the selected entry alone over a set it keeps lazily, in a
/// value, once every variable is assigned, and in `Next`
#[test]
fn init_builds_every_entry_of_a_function_it_applies() {
    let applied = |set: &str, first: &str, other: &str| {
        format!(r"[i \in {set} |-> IF i = {first} THEN TRUE ELSE {other}][{first}]")
    };
    let zero = r"1 \div 0 = 1";
    let kept = applied("{1,2}", "1", zero);
    let step = "UNCHANGED <<x, y>>";
    let fails = || Answer::Declines(End::InitError, (0, 0, 0), Decline::InitialEvaluation);
    let passes = || Answer::Compiles(End::Pass, (1, 2, 1));
    for (name, answer, init, next) in [
        (
            "Listed",
            fails(),
            format!(r"x = 0 /\ {kept} /\ y = 1"),
            step,
        ),
        (
            "Interval",
            fails(),
            format!(r"x = 0 /\ {} /\ y = 1", applied("1..2", "1", zero)),
            step,
        ),
        (
            "Assigned",
            fails(),
            format!(
                r"x = 0 /\ {} /\ y = 1",
                applied("{1,2}", "1", r"1 \div x = 1")
            ),
            step,
        ),
        (
            "NoFailure",
            passes(),
            format!(r"x = 0 /\ {} /\ y = 1", applied("{1,2}", "1", "x = 1")),
            step,
        ),
        (
            "Lazy",
            passes(),
            format!(r"x = 0 /\ {} /\ y = 1", applied("SUBSET {1}", "{}", zero)),
            step,
        ),
        (
            "Condition",
            passes(),
            format!(r"x = 0 /\ (IF {kept} THEN y = 1 ELSE y = 2)"),
            step,
        ),
        ("Value", passes(), format!(r"x = 0 /\ y = {kept}"), step),
        (
            "Complete",
            passes(),
            format!(r"x = 0 /\ y = 1 /\ {kept}"),
            step,
        ),
        (
            "Step",
            passes(),
            r"x = 0 /\ y = 1".into(),
            &format!(r"{kept} /\ {step}"),
        ),
    ] {
        let body = format!("EXTENDS Integers\nVARIABLES x, y\nInit == {init}\nNext == {next}");
        Case::new(name, &body, "INIT Init NEXT Next CHECK_DEADLOCK FALSE").gives(answer);
    }
}

/// A pair of two empty sets has a sequence's sort and one of a set of integers a tuple's, so
/// the keys' joined form holds sequences no value of that sort was written as
#[test]
fn a_domain_lists_keys_that_join_as_sequences() {
    for (name, keys) in [
        ("MappedPairs", r"{<<w, {}>> : w \in SUBSET {n}}"),
        ("ConvertedPairs", r"TLCEval((SUBSET {n}) \X {{}})"),
    ] {
        let body = format!(
            r"EXTENDS Integers, TLC
VARIABLE n
Init == n = 0
Next == n = 0 /\ n' = IF DOMAIN [z \in {keys} |-> 1] # {{}} THEN 1 ELSE 2
Inv == n < 2"
        );
        let cfg = "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE";
        Case::new(name, &body, cfg).compiles(End::Pass, (2, 2, 2));
    }
}

#[test]
fn product_key_receivers() {
    use warpspec_gen::pipeline::{
        self, CompileRequest, CompileTarget, DeclineReason, lower::LowerError,
    };
    let symmetry = case(
        "ProductSymmetry",
        r#"EXTENDS TLC, Naturals
CONSTANTS a,b
VARIABLE f
Keys == {a,b} \X (1..2) \X (1..2)
Init == f = [t \in Keys |-> FALSE]
Next == \E v \in {a,b} : f' = [f EXCEPT ![<<v,1,2>>] = TRUE]
Sym == Permutations({a,b})
TypeOK == f \in [Keys -> BOOLEAN]"#,
        "CONSTANTS a=a b=b\nSYMMETRY Sym\nINVARIANT TypeOK",
    );
    let model = symmetry.compiles(End::Pass, (3, 7, 3));
    assert_eq!(model.lir().meta.words, 1);
    assert!(
        matches!(&model.package.plan().schema.vars[0].repr, VarRepr::Function { keys, .. } if keys.len() == 8)
    );
    symmetry.with_input(CompileRequest::verdict(CompileTarget::Gpu), |input| {
        assert!(matches!(
            pipeline::compile(input, Default::default()),
            Err(LowerError::Declined(
                DeclineReason::UnsupportedFeature { .. }
            ))
        ));
    });
    rustc_agrees(&[&model]);

    case(
        "ProductTemporal",
        r"EXTENDS Naturals
VARIABLE f
Keys == (1..2) \X (1..2) \X (1..2)
Init == f = [t \in Keys |-> FALSE]
Next == f' = [f EXCEPT ![<<1,1,2>>] = ~@]
Safe == [] (f[<<1,1,2>>] \in BOOLEAN)",
        "PROPERTY Safe",
    )
    .compiles(End::Pass, (2, 3, 2));
}

#[test]
fn view_adds_no_state_layout_words() {
    let main = r#"EXTENDS Naturals, Sequences
VARIABLES x, tag, hist
Init == x \in 0..2 /\ tag \in {"a", "b"} /\ hist = <<>>
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED tag /\ hist' = Append(hist, x)
W == [i \in 0..2 |-> i * 10]
Plain == x
Picky == W[x]
Pair == <<x, {x, 3 - x}, [k |-> tag]>>"#;
    let base = case("ViewBaseLayout", main, "CHECK_DEADLOCK FALSE")
        .compile_only()
        .expect("base compiles");
    for (view, answer) in [
        ("Plain", Answer::Compiles(End::Pass, (4, 9, 2))),
        ("Picky", Answer::Compiles(End::NextError, (3, 9, 1))),
        ("Pair", Answer::Compiles(End::Pass, (8, 12, 2))),
    ] {
        let compiled = case(
            &format!("ViewLayout{view}"),
            main,
            &format!("CHECK_DEADLOCK FALSE\nVIEW {view}"),
        )
        .gives(answer)
        .expect("VIEW compiles");
        assert_eq!(
            compiled.lir().meta.words,
            base.lir().meta.words,
            "{view}: VIEW must not add state layout words"
        );
    }
}
