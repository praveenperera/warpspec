---- MODULE PickSubsetView ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES S, X, r
Init == S \in {{{1, 2}, {2}}, {{1, 2}, {1}, {}}} /\ X \in {{1, 2, 3}, {1, 2}} /\ r = {}
Inv == r \subseteq X
Next == \/ S # {} /\ S' = S \ {CHOOSE t \in S : TRUE} /\ UNCHANGED <<X, r>>
        \/ r = {} /\ r' = (CHOOSE E \in SUBSET X : E = {1, 2} \/ E = {3} \/ E = X) /\ UNCHANGED <<X, S>>
View == <<S, r>>
====
