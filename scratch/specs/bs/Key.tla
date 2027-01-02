---- MODULE Key ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [s \in {1..300, 2..299} |-> 0]
Next ==
  \E s \in DOMAIN x : x[s] < 2 /\ x' = [x EXCEPT ![s] = @ + 1]
Inv == x[1..300] < 3
====
