---- MODULE SparseOverflow ----
\* A set over 0..9999 is encoded as a sorted list of its members. With no Cardinality bound
\* that list holds 16, and the set grows to 17, so SparseOverflow.cfg must stop with an
\* encoding overflow and never drop a member; SparseOverflowBounded.cfg gives the bound
EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = {}
Next == \E i \in 0..16 : /\ \A j \in s : j < i * 500
                         /\ s' = s \cup {i * 500}
TypeOK == s \subseteq 0..9999
Bounded == Cardinality(s) <= 17
====
