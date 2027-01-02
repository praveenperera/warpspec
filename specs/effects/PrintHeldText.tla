---- MODULE PrintHeldText ----
\* TLC writes a record in the order it holds it under ToString, and sorted by name under PrintT.
\* It writes an interval as 1..2, and lists a small powerset and a union
EXTENDS Naturals, TLC
Names == [a |-> 0, b |-> 0]
VARIABLES x, r
Pair(v) == [b |-> v, a |-> 7]
Bounds == 1..3
Init == x = 0 /\ r = [b |-> 1, a |-> 2]
Next ==
    /\ x < 2
    /\ x' = x + 1
    /\ UNCHANGED r
    /\ PrintT(<<"built", ToString([b |-> x, a |-> 1]), [b |-> x, a |-> 1]>>)
    /\ PrintT(<<"called", ToString(Pair(x))>>)
    /\ PrintT(<<"nested", ToString(<<x, [b |-> [b |-> 1, a |-> x], a |-> r]>>)>>)
    /\ PrintT(<<"stored", ToString(r), ToString(r.b)>>)
    /\ PrintT(<<"interval", ToString(1..3), ToString(Bounds), ToString(2..1)>>)
    /\ PrintT(<<1..3, {1..2}, [b |-> 1..2, a |-> x]>>)
    /\ Print(1..2, TRUE)
    /\ PrintT(SUBSET (1..2))
    /\ PrintT(<<(1..2) \cup {x + 2}, {1, x}>>)
====
