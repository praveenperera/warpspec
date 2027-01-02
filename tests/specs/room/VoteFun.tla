---- MODULE VoteFun ----
\* the receiver is what an EXCEPT selects from a function of mapped sets
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS a, b
VARIABLE msgs
A == {a, b}
votes == [p \in A |-> {<<m.n, 0>> : m \in {mm \in msgs : mm.by = p}}]
Init == msgs = {}
Next == \E p \in A, k \in 1..2 : msgs' = msgs \cup {[by |-> p, n |-> k]}
Cast == [][\E p \in A, k \in 1..2 : votes' = [votes EXCEPT ![p] = @ \cup {<<k, 0>>}]]_votes
====
