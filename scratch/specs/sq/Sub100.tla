---- MODULE Sub100 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
S(n) == [y \in 1..n |-> y + x]
T(n) == [y \in 1..n |-> <<y, x>>]
Inv == SubSeq(S(100), 2, x + 2) = [i \in 1..(x + 1) |-> i + 1 + x]
====
