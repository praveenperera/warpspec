---- MODULE SeqInitRec ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE q
Init == q = [a |-> [i \in 1..90 |-> i % 3]]
Next ==
  Len(q.a) < 93 /\ q' = [q EXCEPT !.a = Append(@, 1)]
Inv == Len(q.a) < 94
====
