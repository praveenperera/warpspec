---- MODULE AssertMsgFirst ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x /\ Assert(TRUE, 1 \div 0)
====
