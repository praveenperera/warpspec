---- MODULE VoteApply ----
\* the receiver is an application
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS a, b
VARIABLE msgs
A == {a, b}
votes == [p \in A |-> {<<m.n, 0>> : m \in {mm \in msgs : mm.by = p}}]
Init == msgs = {}
Next == \E p \in A, k \in 1..2 : msgs' = msgs \cup {[by |-> p, n |-> k]}
Cast == \A p \in A : Cardinality(votes[p] \cup {<<3, 0>>}) <= 3
====
