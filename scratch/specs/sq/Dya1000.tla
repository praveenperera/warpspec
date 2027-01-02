---- MODULE Dya1000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x \in {1,1000}
Next == x < 1000 /\ x' \in {999,1000}
Inv == LET s == Append([i \in 1..x |-> i * x], 7) IN Len(s) = x + 1 /\ s[x+1] = 7
====
