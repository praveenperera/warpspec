---- MODULE PrunedFamily ----
\* A family slot, one successor per subset of what is on the boat's bank: CONSTRAINT prunes
\* every successor of three or more, and those of exactly three fail the invariant, some right
\* after a build the CONSTRAINT keeps, so the counterexample kernels must report each with
\* the cursor its slot built it from
EXTENDS Naturals, FiniteSets
VARIABLES side, bank, x

Init == side = "E" /\ bank = [i \in {"E", "W"} |-> IF i = "E" THEN {1, 2, 3, 4, 5, 6} ELSE {}] /\ x = 0
Other(b) == IF b = "E" THEN "W" ELSE "E"
Next == \E s \in SUBSET bank[side] :
          /\ s # {}
          /\ side' = Other(side)
          /\ bank' = [i \in {"E", "W"} |-> IF i = side THEN bank[side] \ s ELSE bank[i] \cup s]
          /\ x' = x + Cardinality(s)

Small == x <= 2
Inv == x # 3
====
