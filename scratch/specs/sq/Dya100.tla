---- MODULE Dya100 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x \in {1,100}
Next == x < 100 /\ x' \in {99,100}
Inv == LET s == Append([i \in 1..x |-> i * x], 7) IN Len(s) = x + 1 /\ s[x+1] = 7
====
