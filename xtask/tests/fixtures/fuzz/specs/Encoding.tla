---- MODULE Encoding ----
\* s holds 101 elements and Tail(Append(s, 0)) passes through a sequence of 102:
\* TLC and every warpspec CPU backend pass with 2 states generated and 1 distinct
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = [i \in 1..101 |-> 0]
Next == s' = Tail(Append(s, 0))
TypeOK == s \in Seq(0..1023)
Cap == Len(s) <= 101
Spec == Init /\ [][Next]_s
====
