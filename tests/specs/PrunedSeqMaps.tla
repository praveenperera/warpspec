---- MODULE PrunedSeqMaps ----
\* Inv fails on the successor Con prunes, which TLC still checks, so the trace ends in a
\* pruned state whose sequence of maps only the pruned trace decoder prints
EXTENDS Sequences, Naturals
VARIABLE s
Init == s = <<>>
Keys == IF s = <<>> THEN {"a"} ELSE {"a", "b"}
Grow == /\ Len(s) < 3
        /\ \E d \in SUBSET {"a", "b"} : d = Keys /\ s' = Append(s, [k \in d |-> Len(s)])
Next == Grow
Con == Len(s) < 2
Inv == Len(s) < 2
====
