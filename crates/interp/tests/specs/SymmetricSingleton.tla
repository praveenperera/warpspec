---- MODULE SymmetricSingleton ----
CONSTANTS A, B
VARIABLE x
Init == x \in {A, B}
Next == UNCHANGED x
Sym == {[v \in {A, B} |-> IF v = A THEN B ELSE A]}
Safe == x \in {A, B}
====
