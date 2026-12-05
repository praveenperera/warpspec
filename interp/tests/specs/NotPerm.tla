---- MODULE NotPerm ----
EXTENDS TLC
CONSTANTS a,b,S
VARIABLE x
Init == x = a
Next == x' = b
Sym == { [m \in S |-> m], [m \in S |-> a] }
Safe == x = a
====
