---- MODULE Dya65 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x \in {1,65}
Next == x < 65 /\ x' \in {64,65}
Inv == LET s == Append([i \in 1..x |-> i * x], 7) IN Len(s) = x + 1 /\ s[x+1] = 7
====
