---- MODULE SymFactorCoupled ----
\* SYMMETRY over two sets of model values that variables mix: owner maps each process to a
\* resource or none, and pairs holds process-resource pairs, so an element of one group moves
\* a field whose value the other group remaps, and the least image is taken over the whole
\* product group, whose ties between the sets no single factor settles
EXTENDS TLC
CONSTANTS p1, p2, p3, r1, r2, none
P == {p1, p2, p3}
R == {r1, r2}
VARIABLES owner, pairs
vars == <<owner, pairs>>
Init == /\ owner = [p \in P |-> none]
        /\ pairs = {}
Grab(p, r) == /\ owner[p] = none
              /\ \A q \in P : owner[q] # r
              /\ owner' = [owner EXCEPT ![p] = r]
              /\ pairs' = pairs \cup {<<p, r>>}
Free(p) == /\ owner[p] # none
           /\ owner' = [owner EXCEPT ![p] = none]
           /\ UNCHANGED pairs
Next == \E p \in P : Free(p) \/ \E r \in R : Grab(p, r)
Spec == Init /\ [][Next]_vars
TypeOK == /\ owner \in [P -> R \cup {none}]
          /\ pairs \subseteq P \X R
Perms == Permutations(P) \cup Permutations(R)
====
