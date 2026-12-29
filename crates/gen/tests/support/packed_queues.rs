pub const VIEW: (&str, &str, &str) = (
    "TupleViewInts",
    r#"EXTENDS Naturals, Sequences
VARIABLES x, y, clock
Init == x = 0 /\ y = 0 /\ clock = 0
Next == x' \in 0..3 /\ y' = (x + y) % 5 /\ clock' = (clock + 1) % 10
V == <<x, y>>"#,
    "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
);

pub const FOLDS: [(&str, &str, &str); 4] = [
    (
        "FoldSetSum",
        r#"EXTENDS Naturals, Sequences, FiniteSetsExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Inv == /\ Append(q, FoldSet(LAMBDA a, b : a + b, x, 1..5))[Len(q) + 1] = x + 15
       /\ Append(q, SumSet(1..5))[Len(q) + 1] = 15"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    ),
    (
        "FoldLeftSum",
        r#"EXTENDS Naturals, Sequences, SequencesExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Inv == LET total == FoldLeft(LAMBDA a, b : a + b, 0, q) IN
       /\ Append(q, total)[Len(q) + 1] = total
       /\ total <= 6"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    ),
    (
        "FoldLeftPrefixSums",
        r#"EXTENDS Naturals, Sequences, SequencesExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Prefix(s) == FoldLeft(LAMBDA acc, b : Append(acc, IF acc = <<>> THEN b ELSE acc[Len(acc)] + b), <<>>, s)
Inv == LET p == Prefix(q) IN
       /\ Len(p) = Len(q)
       /\ (Len(q) > 0 => p[Len(p)] = FoldLeft(LAMBDA a, b : a + b, 0, q))"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    ),
    (
        "FoldRecordCounter",
        r#"EXTENDS Naturals, Sequences, FiniteSetsExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Accum == FoldSet(
           LAMBDA e, r : [r EXCEPT !.sum = r.sum + e, !.cnt = r.cnt + 1],
           [sum |-> x, cnt |-> 0],
           1..5
         )
Inv == /\ Append(q, Accum.sum)[Len(q) + 1] = x + 15
       /\ Append(q, Accum.cnt)[Len(q) + 1] = 5"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    ),
];
