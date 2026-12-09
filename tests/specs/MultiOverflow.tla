---- MODULE MultiOverflow ----
\* At x = 2 several successors fail at once: DivA once and DivB once per i, both dividing by
\* zero (TLC's exit 75), beside Grow's kept successors, one of which violates NoY1 at the same
\* level (MultiOverflowInv.cfg), where TLC meets DivA's error first, so the run stops on it
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Inc == x < 2 /\ x' = x + 1 /\ y' = y
DivA == 10 \div (2 - x) > 0 /\ UNCHANGED <<x, y>>
DivB == \E i \in 1..3 : 10 \div (2 - x) > i /\ x' = x /\ y' = i
Grow == x = 2 /\ y < 3 /\ y' = y + 1 /\ x' = x
Next == DivA \/ Inc \/ DivB \/ Grow
NoY1 == ~(x = 2 /\ y = 1)
====
