---- MODULE TwoAct ----
EXTENDS Integers, Sequences
VARIABLES s, n
Init == s = <<>> /\ n = 0
A == n < 60 /\ n' = n + 1 /\ s' = s \o <<1, 2>>
B == n < 60 /\ n' = n + 1 /\ s' = Append(s, 3)
Next == A \/ B
Inv == Len(s) >= 0
====
