---- MODULE LazyStoredFilt ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
VARIABLE y
Init == x = 0 /\ y = {p \in (1..2) \X (1..2) : p[1] = 2}
Next == x = 0 /\ x' = (IF <<1, "a">> \in y THEN 1 ELSE 2) /\ UNCHANGED y
Inv == TRUE
====
