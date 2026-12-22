---- MODULE NotPerm ----
EXTENDS TLC
CONSTANTS a,b,S
VARIABLE x
Init == x = a
Next == x' = b
Sym == {[m \in S |-> IF same THEN m ELSE a] : same \in BOOLEAN}
Safe == x = a
====
