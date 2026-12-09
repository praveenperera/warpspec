---- MODULE SeqEmptyCard ----
EXTENDS Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x
Inv == (x = 0) /\ (Cardinality(Seq({})) = 1)
====
