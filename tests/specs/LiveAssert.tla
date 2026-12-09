---- MODULE LiveAssert ----
\* Evaluating Prop's action conjunct fails on the first step
EXTENDS Naturals, TLC

VARIABLE x

Init == x = 0

Next == x' \in 0..1

Spec == Init /\ [][Next]_x

Prop == [][Assert(FALSE, "boom") /\ x' = 1]_x
====
