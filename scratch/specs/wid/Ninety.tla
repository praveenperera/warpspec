---- MODULE Ninety ----
EXTENDS Integers, Sequences
VARIABLES n, q
Init == n = 0 /\ q = <<>>
Next == n < 90 /\ n' = n + 1 /\ q' = q \o <<n % 2, 0, 1>>
Inv == n < 100
====
