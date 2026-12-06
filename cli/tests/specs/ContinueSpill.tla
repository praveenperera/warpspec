---- MODULE ContinueSpill ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Keep == x < 500
Inv == x < 500 \/ Assert(FALSE, "stop")
====
