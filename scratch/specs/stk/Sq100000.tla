---- MODULE Sq100000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
S == [i \in 1..100000 |-> i + x]
Inv == S[100000] = 100000+x /\ Len(Append(S,x)) = 100001
====
