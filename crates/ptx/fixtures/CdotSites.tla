---- MODULE CdotSites ----
\* From x = 0, y = 0 the first action of the composition divides by zero, which TLC raises
\* as its general error (COMPOSED_SITE); from x = 0, y = 1 the composition builds x = 3. From
\* x = 1, Part leaves y unassigned, which TLC generates and then rejects (INCOMPLETE_SITE).
\* The intermediate x = 2 counts even though Inv would fail on it.
EXTENDS Integers
VARIABLES x, y
Init == x \in 0..1 /\ y \in 0..1
Comp == x = 0 /\ ((x' = 2 /\ y' = 1 \div y) \cdot (x' = 3 /\ y' = 0))
Part == x = 1 /\ x' = 3
Next == Comp \/ Part
Inv == x # 2
====
