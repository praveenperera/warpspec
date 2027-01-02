---- MODULE PrintAroundViolation ----
EXTENDS Integers, TLC

VARIABLE x

Init == x = 0
Put(v) == PrintT(<<"put", x, v>>) /\ x' = v
Other == PrintT(<<"other", x>>) /\ x < 2 /\ x' = x + 4
Next == (\E v \in 1..3 : Put(v)) \/ Other
Inv == PrintT(<<"inv", x>>) /\ x # 2
====
