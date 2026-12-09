---- MODULE RecFaultOrder ----
EXTENDS Naturals, TLC
VARIABLE x
RECURSIVE F(_)
F(n) == IF Assert(n # 1, "first") /\ (1 \div (n - 1) = 0) THEN 0 ELSE F(n - 1)
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = F(x))
====
