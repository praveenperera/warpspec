---- MODULE FnPieces ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [k \in 1..20 |-> {{<<0, 0>>, <<0, 1>>}, {<<2, 2>>}}]
Next ==
  \E k \in {1, 20} : \E p \in x[k] : x' = [x EXCEPT ![k] = (@ \ {p}) \cup {{<<(c[1] + 1) % 4, c[2]>> : c \in p}}]
Inv == \A k \in 1..20 : x[k] \in SUBSET SUBSET ((0..3) \X (0..3))
====
