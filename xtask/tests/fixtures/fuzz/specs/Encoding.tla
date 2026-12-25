---- MODULE Encoding ----
\* s holds 101 elements and Tail(Append(s, 0)) passes through a sequence of 102:
\* TLC and automatic selection pass with 2 states generated and 1 distinct, while a forced
\* compiled backend refuses functions over more than 64 keys
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = [i \in 1..101 |-> 0]
Next == s' = Tail(Append(s, 0))
TypeOK == s \in Seq(0..1023)
Cap == Len(s) <= 101
Spec == Init /\ [][Next]_s
====
