---- MODULE TemporaryMasks ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Pairs == {<<i, x = 1>> : i \in 0..2}
Kept == {p \in Pairs : p[1] <= x}
Next == /\ x < 3
        /\ <<x, x = 1>> \in Pairs
        /\ x' = Cardinality(Kept)
Keep == x < 3
Inv == /\ Kept \subseteq Pairs
       /\ (Pairs \ Kept) \cap Kept = {}
       /\ (Pairs \ Kept) \cup Kept = Pairs
       /\ <<x + 3, FALSE>> \notin Pairs
       /\ Cardinality(Pairs) = 3
       /\ (CHOOSE p \in Pairs : TRUE) = <<0, x = 1>>
       /\ x < 3
====
