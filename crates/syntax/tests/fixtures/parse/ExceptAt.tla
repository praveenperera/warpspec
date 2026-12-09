---- MODULE ExceptAt ----
EXTENDS Naturals
A == [[i \in {1} |-> i] EXCEPT ![1] = @ + 1, ![1] = 3]
====
