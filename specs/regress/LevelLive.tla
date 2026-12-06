---- MODULE LevelLive ----
\* a CONSTRAINT bounding TLCGet("level") in a run that checks liveness
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Bound == TLCGet("level") < 4
Reaches == <>(x = 10)
Climbs == <>(x = 2)
====
