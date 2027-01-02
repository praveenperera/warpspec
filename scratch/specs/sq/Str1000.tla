---- MODULE Str1000 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
S(n) == [y \in 1..n |-> y + x]
T(n) == [y \in 1..n |-> <<y, x>>]
Inv == [y \in 1..1000 |-> IF y = 3 THEN "a" ELSE "b"][x] \in {"a", "b"}
====
