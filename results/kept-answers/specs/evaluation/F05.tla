---- MODULE F05 ----
EXTENDS Integers
VARIABLES p, q
Init == p = {} /\ q = [a |-> {}]
Next ==
  \/ p' = p \cup {<<1, 1>>} /\ UNCHANGED q
  \/ (\A z \in q.a : z[1] < 3) /\ q' = [a |-> {<<y[1] + 1, y[2]>> : y \in q.a \cup p}] /\ UNCHANGED p
Inv == (p = q.a => p = {}) /\ \A z \in q.a : z[1] <= 3
====
