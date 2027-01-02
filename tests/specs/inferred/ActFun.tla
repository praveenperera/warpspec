---- MODULE ActFun ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES f, g
Init == f = [i \in 1..2 |-> <<"a", 0>>] /\ g = 0
Inv == \A i \in 1..2 : f[i][2] \in 0..2
Set(i) == f' = [f EXCEPT ![i] = <<"b", (@[2] + 1) % 3>>]
Keep(A) == g = 0 /\ A /\ UNCHANGED g
Next == \E i \in 1..2 : Keep(Set(i))
====
