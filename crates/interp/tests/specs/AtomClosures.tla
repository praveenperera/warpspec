---- MODULE AtomClosures ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Late == [](\A f \in {[i \in Nat |-> i + 3]} : <>(f[x] = 6))
Inv == LET g == [i \in Nat |-> i + x + 50] IN g[2] = x + 52
====
