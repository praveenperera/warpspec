---- MODULE Sq1000000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
S == [i \in 1..1000000 |-> i + x]
Inv == S[1000000] = 1000000+x /\ Len(Append(S,x)) = 1000001
====
