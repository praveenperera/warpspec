//! The library operators TLC computes in Java, on values known only at run time: each gives
//! TLC's value, or TLC's error for the operand TLC rejects first. TLC was run on each row

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};

/// An invariant, TLC's exit code, and the distinct states, states generated and depth
type Row = (&'static str, i64, (u64, u64, u64));

/// Checks each invariant of `rows` on states where `x` counts, `s` is a sequence and `S` a set.
/// The compiled search keeps them in memory, in a compact table and on disk
fn check(module: &str, rows: &[Row]) {
    std::thread::scope(|scope| {
        for chunk in rows.chunks(rows.len().div_ceil(4)) {
            scope.spawn(move || {
                for row in chunk {
                    answers(module, row);
                }
            });
        }
    });
}

fn answers(module: &str, &(inv, code, totals): &Row) {
    let tmp = tempfile::tempdir().unwrap();
    let spec = tmp.path().join("M.tla");
    let body = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, {module}\n\
         VARIABLES x, s, S\nInit == x = 0 /\\ s = <<>> /\\ S = {{}}\n\
         Next == x < 3 /\\ x' = x + 1\n  /\\ \\E k \\in 1..2 : s' = Append(s, k) /\\ S' = S \\cup {{k + x}}\n\
         Con == x <= 2\nInv == {inv}\n====\n"
    );
    std::fs::write(&spec, body).unwrap();
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    let runs = tmp.path().join("runs");
    std::fs::create_dir_all(&runs).unwrap();
    let spill = ["--compact", "65536", "--spill", runs.to_str().unwrap()];
    let jit = ["--cpu-backend", "jit"];
    for flags in [
        ["--cpu-backend", "interp"].to_vec(),
        jit.to_vec(),
        [&jit[..], &spill[..2]].concat(),
        [&jit[..], &spill[..]].concat(),
    ] {
        let args = ["check", spec.to_str().unwrap(), "--cpu", "--json"];
        let v = json(&run(&[&args[..], &["--threads", "1"], &flags].concat()));
        assert_eq!(v["exit_code"], code, "{inv} {flags:?}: {v}");
        assert_eq!(counts(&v), totals, "{inv} {flags:?}: {v}");
    }
}

#[test]
fn sequences_answer() {
    check(
        "SequencesExt",
        &[
            (
                r#"SelectInSubSeq(s, 2, 1, LAMBDA e : e = "a") = 0"#,
                0,
                (7, 15, 3),
            ),
            (
                r"\A k \in 1..2 : LET i == SelectInSeq(s, LAMBDA e : e = k) j == SelectLastInSeq(s, LAMBDA e : e = k) IN IF k \in {s[n] : n \in DOMAIN s} THEN s[i] = k /\ s[j] = k /\ i <= j ELSE <<i, j>> = <<0, 0>>",
                0,
                (7, 15, 3),
            ),
            (
                r"RemoveFirst(s \o <<1, 1>>, 1) = s \o <<1>> \/ 1 \in {s[n] : n \in DOMAIN s}",
                0,
                (7, 15, 3),
            ),
            (
                r"Len(RemoveFirst(<<[a |-> x], [a |-> 1]>>, [a |-> 1])) = 1",
                0,
                (7, 15, 3),
            ),
            (
                r"LET q == [i \in 1..x |-> <<i, {i}>>] IN RemoveFirstMatch(q, LAMBDA e : e[1] = 2) = [i \in 1..(IF x > 1 THEN x - 1 ELSE x) |-> <<IF i > 1 THEN i + 1 ELSE i, {IF i > 1 THEN i + 1 ELSE i}>>]",
                0,
                (7, 15, 3),
            ),
            (r"[a |-> {SetToSeqs(S)}] # [a |-> {{<<9>>}}]", 0, (7, 15, 3)),
            (
                r"LET q == SetToSeq(SUBSET S) IN Len(q) = Cardinality(SUBSET S) /\ {q[i] : i \in DOMAIN q} = SUBSET S",
                0,
                (7, 15, 3),
            ),
            (
                r"<<SetToSeq({3, x, 1})[1], {SetToSeq(S)}>> = <<IF x = 0 THEN 0 ELSE 1, {SetToSeq(S)}>>",
                0,
                (7, 15, 3),
            ),
            (
                r"Len(SetToSeq({[a |-> x, b |-> y] : y \in S})) = Cardinality(S)",
                0,
                (7, 15, 3),
            ),
            (
                r"LongestCommonPrefix({<<1, k>> \o s : k \in S \cup {5}}) \in {<<1>>, <<1, 5>> \o s}",
                0,
                (7, 15, 3),
            ),
            (
                r"FoldRight(LAMBDA a, b : <<a>> \o b, s, <<>>) = s",
                0,
                (7, 15, 3),
            ),
            (
                r"FoldLeft(LAMBDA a, b : Append(a, b), <<>>, s) = s",
                0,
                (7, 15, 3),
            ),
            (
                r"Contains(s, 1) = (1 \in {s[i] : i \in DOMAIN s})",
                0,
                (7, 15, 3),
            ),
            (r"LongestCommonPrefix({s, s \o <<7>>}) = s", 0, (7, 15, 3)),
            (
                r#"LongestCommonPrefix({"abc", IF x = 1 THEN "abd" ELSE "abcd"}) \in {"ab", "abc"}"#,
                0,
                (7, 15, 3),
            ),
            (
                r"Len(RemoveFirst(s, 1)) \in {Len(s), Len(s) - 1}",
                0,
                (7, 15, 3),
            ),
            (
                r"Len(RemoveFirstMatch(s, LAMBDA e : e = 1)) \in {Len(s), Len(s) - 1}",
                0,
                (7, 15, 3),
            ),
            (r"SelectInSeq(s, LAMBDA e : e = 1) \in 0..3", 0, (7, 15, 3)),
            (
                r"s = <<>> \/ SelectInSubSeq(s, 1, Len(s), LAMBDA e : e = 1) \in 0..3",
                0,
                (7, 15, 3),
            ),
            (
                r"SelectLastInSeq(s, LAMBDA e : e = 1) \in 0..3",
                0,
                (7, 15, 3),
            ),
            (
                r"s = <<>> \/ SelectLastInSubSeq(s, 1, Len(s), LAMBDA e : e = 1) \in 0..3",
                0,
                (7, 15, 3),
            ),
            (
                r"Cardinality(SetToSeqs(S)) >= 1 /\ \A q \in SetToSeqs(S) : Len(q) = Cardinality(S)",
                0,
                (7, 15, 3),
            ),
        ],
    );
}

#[test]
fn sequences_fail() {
    check(
        "SequencesExt",
        &[
            (
                r#"x < 2 \/ SelectInSubSeq(s, "a", S, LAMBDA e : e = 1) = 0"#,
                255,
                (5, 4, 3),
            ),
            (
                r#"x < 2 \/ SelectInSubSeq(x, "a", S, LAMBDA e : e = 1) = 0"#,
                255,
                (5, 4, 3),
            ),
            (
                r"x < 2 \/ SelectInSubSeq(s, 0, 1, LAMBDA e : e = 1) = 0",
                255,
                (5, 4, 3),
            ),
            (
                r"x < 2 \/ SelectLastInSubSeq(s, 1, 3, LAMBDA e : e = 1) = 0",
                255,
                (5, 4, 3),
            ),
            (r"x < 2 \/ SelectInSeq(s, LAMBDA e : e) = 0", 255, (5, 4, 3)),
            (
                r#"x < 2 \/ SelectLastInSeq(<<"a", 1, x>>, LAMBDA e : e = 2) = 3"#,
                75,
                (7, 8, 3),
            ),
            (
                r#"x < 2 \/ SelectInSeq(<<"a", 1, x>>, LAMBDA e : e = 2) = 3"#,
                75,
                (5, 4, 3),
            ),
            (
                r"x < 2 \/ Cardinality(SetToSeqs({S, {x}, {}})) = 6",
                12,
                (6, 6, 3),
            ),
            (r"x < 2 \/ SetToSeqs(s) # {}", 255, (5, 4, 3)),
            (r"SetToSeq({2, 1}) = <<1, 2>> /\ x < 2", 12, (4, 4, 3)),
            (
                r"x < 2 \/ LongestCommonPrefix({x, 1}) = <<>>",
                255,
                (5, 4, 3),
            ),
            (r"x < 2 \/ LongestCommonPrefix(s) = <<>>", 255, (5, 4, 3)),
            (
                r"x < 2 \/ FoldLeft(LAMBDA a, b : a + b, 0, x) = 0",
                255,
                (5, 4, 3),
            ),
            (
                r"x < 2 \/ FoldRight(LAMBDA a, b : a + b, x, 0) = 0",
                255,
                (5, 4, 3),
            ),
            (r"x < 2 \/ LongestCommonPrefix({}) = <<>>", 255, (5, 4, 3)),
            (r"x < 2 \/ SetToSeq(x) = <<>>", 255, (5, 4, 3)),
            (r"x < 2 \/ Contains(x, 1)", 255, (5, 4, 3)),
            (r#"x < 2 \/ ~Contains(s, "a")"#, 75, (5, 4, 3)),
        ],
    );
}

#[test]
fn sort_seq_answer() {
    check(
        "TLC",
        &[
            (
                r"LET q == SortSeq(s, >) IN \A i \in 1..(Len(q) - 1) : q[i] >= q[i + 1]",
                0,
                (7, 15, 3),
            ),
            (
                r#"SortSeq(<<<<1, "b">>, <<x, "a">>, <<1, "c">>>>, LAMBDA a, b : a[1] < b[1])[3][2] \in {"c", "a"}"#,
                0,
                (7, 15, 3),
            ),
            (
                r"{SortSeq(s, <)} = {SortSeq(s, LAMBDA a, b : b > a)}",
                0,
                (7, 15, 3),
            ),
            (
                r"SortSeq(s, <) = SortSeq(s, LAMBDA a, b : a < b)",
                0,
                (7, 15, 3),
            ),
        ],
    );
}

#[test]
fn sort_seq_fail() {
    check(
        "TLC",
        &[
            (
                r"x < 2 \/ SortSeq(s, LAMBDA a, b : a) = <<>>",
                255,
                (5, 4, 3),
            ),
            (r"x < 2 \/ SortSeq(x, <) = <<>>", 255, (5, 4, 3)),
        ],
    );
}

#[test]
fn finite_sets_answer() {
    check(
        "FiniteSetsExt",
        &[
            (r"Quantify(SUBSET S, LAMBDA e : e = {}) = 1", 0, (7, 15, 3)),
            (
                r"Quantify(0..x, LAMBDA e : e % 2 = 0) = 1 + x \div 2",
                0,
                (7, 15, 3),
            ),
            (
                r"FoldSet(LAMBDA a, b : a + b, 0, S) >= Cardinality(S)",
                0,
                (7, 15, 3),
            ),
            (
                r"Quantify(S, LAMBDA e : e > 1) <= Cardinality(S)",
                0,
                (7, 15, 3),
            ),
        ],
    );
}

#[test]
fn finite_sets_fail() {
    check(
        "FiniteSetsExt",
        &[
            (r"x < 2 \/ Quantify(S, LAMBDA e : e) = 0", 255, (5, 4, 3)),
            (r"x < 2 \/ Quantify(x, LAMBDA e : TRUE) = 0", 255, (5, 4, 3)),
            (
                r"x < 2 \/ FoldSet(LAMBDA a, b : a + b, 0, x) = 0",
                75,
                (5, 4, 3),
            ),
        ],
    );
}

#[test]
fn bags_answer() {
    check(
        "Bags",
        &[
            (
                r"BagOfAll(LAMBDA e : e % 2, SetToBag(S)) = [k \in {e % 2 : e \in S} |-> Cardinality({e \in S : e % 2 = k})]",
                0,
                (7, 15, 3),
            ),
            (
                r#"x < 2 \/ BagOfAll(LAMBDA e : e, <<"a", "b">>) = <<"a", "b">>"#,
                0,
                (7, 15, 3),
            ),
            (
                r"~(SetToBag(S \cup {9}) \sqsubseteq SetToBag(S))",
                0,
                (7, 15, 3),
            ),
            (
                r"SetToBag(S) \sqsubseteq SetToBag(S \cup {1})",
                0,
                (7, 15, 3),
            ),
            (
                r"LET Sq(e) == e * e IN BagOfAll(Sq, SetToBag(S)) \in {BagOfAll(Sq, SetToBag(S))}",
                0,
                (7, 15, 3),
            ),
        ],
    );
}

#[test]
fn bags_fail() {
    check(
        "Bags",
        &[
            (
                r#"x < 2 \/ BagOfAll(LAMBDA e : 1, <<"a", "b">>) = <<>>"#,
                255,
                (5, 4, 3),
            ),
            (r"x < 2 \/ BagOfAll(LAMBDA e : e, x) = <<>>", 255, (5, 4, 3)),
            (r"x < 2 \/ (x \sqsubseteq S)", 255, (5, 4, 3)),
            (r"x < 2 \/ (SetToBag(S) \sqsubseteq S)", 255, (5, 4, 3)),
            (r#"x < 2 \/ (<<"a">> \sqsubseteq <<2>>)"#, 75, (5, 4, 3)),
            (
                r"(s \sqsubseteq <<1, 1>>) = \A i \in DOMAIN s : s[i] <= 1",
                12,
                (7, 8, 3),
            ),
        ],
    );
}

#[test]
fn undirected_graphs_answer() {
    check(
        "UndirectedGraphs",
        &[
            (
                r"ConnectedComponents([node |-> S, edge |-> {S}]) # {{9}}",
                0,
                (7, 15, 3),
            ),
            (
                r"UNION ConnectedComponents([node |-> 0..x, edge |-> {{i, i + 1} : i \in S}]) = 0..x",
                0,
                (7, 15, 3),
            ),
            (
                r"Cardinality(ConnectedComponents([node |-> 0..3, edge |-> {{0, x}}])) \in 3..4",
                0,
                (7, 15, 3),
            ),
        ],
    );
}

#[test]
fn undirected_graphs_fail() {
    check(
        "UndirectedGraphs",
        &[
            (r"x < 2 \/ ConnectedComponents(x) = {}", 255, (5, 4, 3)),
            (
                r"x < 2 \/ ConnectedComponents([node |-> x, edge |-> {}]) = {}",
                255,
                (5, 4, 3),
            ),
            (
                r"x < 2 \/ ConnectedComponents([node |-> S, edge |-> x]) = {}",
                255,
                (5, 4, 3),
            ),
        ],
    );
}

#[test]
fn graphs_answer() {
    check(
        "Graphs",
        &[
            (
                r"IsStronglyConnected([node |-> 0..x, edge |-> {<<i, (i + 1) % (x + 1)>> : i \in 0..x}])",
                0,
                (7, 15, 3),
            ),
            (
                r"IsStronglyConnected([node |-> 0..x, edge |-> {<<i, i + 1>> : i \in 0..x}]) = (x = 0)",
                0,
                (7, 15, 3),
            ),
            (
                r"IsStronglyConnected([node |-> S \ S, edge |-> {x}])",
                0,
                (7, 15, 3),
            ),
            (
                r"IsStronglyConnected([node |-> {0}, edge |-> {<<0, 0>>}])",
                0,
                (7, 15, 3),
            ),
        ],
    );
}

#[test]
fn graphs_fail() {
    check(
        "Graphs",
        &[
            (r"x < 2 \/ IsStronglyConnected(S)", 255, (5, 4, 3)),
            (
                r"x < 2 \/ IsStronglyConnected([node |-> S])",
                255,
                (5, 4, 3),
            ),
            (
                r"IsStronglyConnected([node |-> S \ S, edge |-> x])",
                75,
                (1, 1, 1),
            ),
        ],
    );
}

#[test]
fn dyadic_rationals_answer() {
    check(
        "DyadicRationals",
        &[
            (
                r"LET h == Half([num |-> x, den |-> 4]) IN <<h, {h}>> = <<[num |-> IF x = 2 THEN 1 ELSE x, den |-> IF x = 2 THEN 4 ELSE IF x = 0 THEN 1 ELSE 8], {h}>>",
                0,
                (7, 15, 3),
            ),
            (
                r"Half([num |-> x, den |-> 2]).den \in {1, 2, 4}",
                0,
                (7, 15, 3),
            ),
            (r#"Half([num |-> "a", den |-> x]) # 1"#, 75, (1, 1, 1)),
            (r"Half([num |-> x, den |-> x = 1]).den # x", 75, (1, 1, 1)),
            (r"Half([num |-> TRUE, den |-> 0]) # 1", 75, (1, 1, 1)),
            (
                r"Half([num |-> x - 2, den |-> x - 2]).num # 7",
                75,
                (5, 4, 3),
            ),
            (
                r#"Half([num |-> IF x = 1 THEN "a" ELSE x, den |-> 2]).den # 7"#,
                75,
                (3, 2, 2),
            ),
        ],
    );
}

/// `SortSeq` beside an insertion sort written with a recursive function, whose steps read the
/// sequence sorted so far by name several times. Each name is expanded once on a path, as the
/// work would grow with a power of the length otherwise
#[test]
fn a_sort_agrees_with_one_a_recursive_function_makes() {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/specs/regress/SortSeqRuntime.tla"
    );
    let tmp = tempfile::tempdir().unwrap();
    let runs = tmp.path().to_str().unwrap();
    for storage in [&[][..], &["--compact", "65536", "--spill", runs]] {
        let args = ["check", root, "--cpu", "--json", "--cpu-backend", "jit"];
        let v = json(&run(&[&args[..], storage].concat()));
        assert_eq!(v["exit_code"], 0, "{storage:?}: {v}");
        assert_eq!(counts(&v), (4665, 4665, 5), "{storage:?}: {v}");
    }
}

/// The text of a scalar the search computes is a string TLC may first see there. Two of those
/// compare as equal or not, and are kept in states, tuples and functions
#[test]
fn to_string_of_a_scalar() {
    check(
        "TLC",
        &[
            (r#"ToString(x + 1000) # "1002""#, 12, (4, 4, 3)),
            (r#"ToString(x - 7) \notin {"-6", "-4"}"#, 12, (2, 2, 2)),
            (r#"<<ToString(x = 1)>> # <<"TRUE">>"#, 12, (2, 2, 2)),
            (r#"ToString(ToString(x + 500)) # "\"502\"""#, 12, (4, 4, 3)),
            (r#"(ToString(x + 500) :> x) # ("501" :> 1)"#, 12, (2, 2, 2)),
            (
                r#"ToString(x + 98) \o "" # "100" /\ Len(ToString(x + 98)) < 4"#,
                12,
                (4, 4, 3),
            ),
            (
                r#"ToString(IF x = 1 THEN "t" ELSE x + 40) # "42""#,
                12,
                (4, 4, 3),
            ),
            (r#"ToString(x) = ToString(x + 1000 - 1000)"#, 0, (7, 15, 3)),
            (r#"ToString(1000 \div (1 - x)) # "a""#, 255, (3, 2, 2)),
        ],
    );
}

/// TLC builds such a set and fails where a method lists or prints it
#[test]
fn a_set_tlc_cannot_list_is_rejected_as_an_operand() {
    check(
        "SequencesExt",
        &[
            (r"x = 0 \/ Len(SetToSeq(UNION {Nat})) = x", 75, (3, 2, 2)),
            (r"x = 0 \/ SetToSeq(Nat \cup Nat) # s", 75, (3, 2, 2)),
            (r"x = 0 \/ SetToSeq(Nat) # s", 255, (3, 2, 2)),
            (r"x = 0 \/ Cardinality(UNION {Nat}) = x", 75, (3, 2, 2)),
            (r"x = 0 \/ Cardinality({} \cup Seq(S)) = x", 255, (3, 2, 2)),
            (
                r"x = 0 \/ Cardinality(<<x, UNION {Nat}>>) = x",
                75,
                (3, 2, 2),
            ),
            (
                r"x = 0 \/ SelectInSeq(Nat, LAMBDA e : TRUE) = x",
                255,
                (3, 2, 2),
            ),
        ],
    );
}
