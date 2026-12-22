---- MODULE WrittenSwap ----
CONSTANTS A, B
VARIABLE x
Init == x = A
Next == x' = B
Sym == {[v \in {A, B} |-> v], [v \in {A, B} |-> IF v = A THEN B ELSE A]}
Safe == x = A
====
