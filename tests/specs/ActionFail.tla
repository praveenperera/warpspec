---- MODULE ActionFail ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == x < 2 /\ x' = x + 1
B == x = 0 /\ x' = 2
Next == A \/ B
Spec == Init /\ [][Next]_x
Prop == [][Assert(x' # 1, "boom") /\ x' > 0]_x
====
