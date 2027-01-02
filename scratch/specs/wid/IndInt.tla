---- MODULE IndInt ----
EXTENDS Integers, Sequences
VARIABLES s, n
Init == s = 1 /\ n = 0
Next == n < 28 /\ n' = n + 1 /\ s' = 2 * s
Inv == s >= 0
====
