---- MODULE MapOrder ----
EXTENDS Naturals, TLC, Folds
VARIABLE x
Pick(S) == CHOOSE a \in S : TRUE
Map(a) == IF TLCSet(0, a) THEN a ELSE a
Fold(a,b) == a+b
Init == x = 0 /\ TLCSet(0, 9)
Next == UNCHANGED x
Inv == x = 0 /\ MapThenFoldSet(Fold, 0, Map, Pick, {1,2}) = 3 /\ TLCGet(0) = 1
====
