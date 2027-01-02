---- MODULE PrintOnDeadlock ----
EXTENDS Integers, TLC

VARIABLE x

Init == x = 0
Next == PrintT(<<"from", x>>) /\ x < 3 /\ x' = x + 1
Show == [x |-> x, seen |-> PrintT(<<"alias", x>>)]
Done == PrintT(<<"post", TLCGet("distinct")>>)
====
