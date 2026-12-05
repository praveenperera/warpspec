---- MODULE SymFactor ----
\* SYMMETRY over two sets of model values no variable mixes: lvl counts by process, held is a
\* subset of the resources and last a resource or none, so the least image under the product
\* of the two groups is each group's least image in its own fields, found factor by factor.
\* With C a third set, the group has three factors
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, r1, r2, r3, c1, c2, none
P == {p1, p2, p3}
R == {r1, r2, r3}
C == {c1, c2}
VARIABLES lvl, held, last, col
vars == <<lvl, held, last, col>>
Init == /\ lvl = [p \in P |-> 0]
        /\ held = {}
        /\ last = none
        /\ col = [c \in C |-> FALSE]
Step(p) == /\ lvl[p] < 2
           /\ lvl' = [lvl EXCEPT ![p] = @ + 1]
           /\ UNCHANGED <<held, last, col>>
Take(r) == /\ r \notin held
           /\ held' = held \cup {r}
           /\ last' = r
           /\ UNCHANGED <<lvl, col>>
Drop(r) == /\ r \in held
           /\ held' = held \ {r}
           /\ UNCHANGED <<lvl, last, col>>
Paint(c) == /\ col' = [col EXCEPT ![c] = ~@]
            /\ UNCHANGED <<lvl, held, last>>
Next == \/ \E p \in P : Step(p)
        \/ \E r \in R : Take(r) \/ Drop(r)
        \/ \E c \in C : Paint(c)
Spec == Init /\ [][Next]_vars
TypeOK == /\ lvl \in [P -> 0..2]
          /\ held \subseteq R
          /\ last \in R \cup {none}
          /\ col \in [C -> BOOLEAN]
\* steps never decrease the level sum or empty held all at once
Monotone == [][\A p \in P : lvl'[p] >= lvl[p]]_vars
Perms2 == Permutations(P) \cup Permutations(R)
Perms3 == Permutations(P) \cup Permutations(R) \cup Permutations(C)
====
