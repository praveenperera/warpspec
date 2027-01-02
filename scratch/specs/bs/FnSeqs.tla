---- MODULE FnSeqs ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [k \in 1..20 |-> {<<>>}]
Next ==
  \E k \in {1, 20}, c \in 1..3 : \E s \in x[k] : Len(s) < 2 /\ x' = [x EXCEPT ![k] = (@ \ {s}) \cup {Append(s, c)}]
Inv == \A k \in 1..20 : x[k] \in SUBSET Seq(1..3) /\ \A s \in x[k] : Len(s) < 3
====
