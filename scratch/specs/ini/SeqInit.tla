---- MODULE SeqInit ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE q
Init == q = [i \in 1..90 |-> i % 3]
Next ==
  Len(q) < 93 /\ q' = Append(q, 1)
Inv == Len(q) < 94
====
