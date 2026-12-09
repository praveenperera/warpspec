---- MODULE Prefix ----
\* A and B build x = 1 once each before Bad divides by zero, and C three more times, so a
\* dump that stops at Bad writes A's and B's steps, not two of A's
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x <= 0 /\ x' = 1
Bad == x' = 1 \div x
C == (x = 0 \/ x < 1 \/ x <= 0) /\ x' = 1
Next == A \/ B \/ Bad \/ C
====
