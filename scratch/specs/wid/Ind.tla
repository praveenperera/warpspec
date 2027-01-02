---- MODULE Ind ----
EXTENDS Integers, Sequences
VARIABLES s, n
Init == s = <<>> /\ n = 0
Next == n < 60 /\ n' = n + 1 /\ s' = s \o <<1, 2>>
Inv == Len(s) >= 0
====
