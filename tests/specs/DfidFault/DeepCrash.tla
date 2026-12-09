---- MODULE DeepCrash ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 10}
Step == x < 3 /\ x' = x + 1
Side == x = 1 /\ x' = 7
Crash == x = 2 /\ Assert(FALSE, "boom") /\ x' = 2
Bad == x = 2 /\ x' = 9
Next == Step \/ Side \/ Crash \/ Bad
Inv == x # 9
====
