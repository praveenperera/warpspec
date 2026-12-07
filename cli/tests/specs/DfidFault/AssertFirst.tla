---- MODULE AssertFirst ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Crash == x = 0 /\ Assert(FALSE, "boom") /\ x' = 2
Bad == x = 0 /\ x' = 1
Next == Crash \/ Bad
Inv == x # 1
====
