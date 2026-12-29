---- MODULE SymBitsetWide ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
Slots == 1..18
VARIABLES s, step, cur
Sym == Permutations(P)
TypeOK == s \subseteq (P \X Slots) /\ step \in 0..3 /\ cur \in P
Init == s = {} /\ step = 0 /\ cur = p1
Next ==
  /\ step < 3
  /\ \E p \in P, k \in {1, 18} :
       /\ s' = s \cup {<<p, k>>}
       /\ cur' = p
       /\ step' = step + 1
====
