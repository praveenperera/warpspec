---- MODULE Dya64 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x \in {1,64}
Next == x < 64 /\ x' \in {63,64}
Inv == LET s == Append([i \in 1..x |-> i * x], 7) IN Len(s) = x + 1 /\ s[x+1] = 7
====
