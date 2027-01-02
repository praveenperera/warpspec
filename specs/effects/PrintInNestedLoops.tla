---- MODULE PrintInNestedLoops ----
EXTENDS Naturals, TLC
VARIABLES boxes, n
Init == boxes = {} /\ n = 0
Put == n < 3 /\ boxes' = boxes \cup {{n, n + 4}} /\ n' = n + 1
Take == \E b \in boxes : \E x \in b : \E i \in 1..n :
          /\ PrintT(<<"take", b, x, i>>)
          /\ x + i > 4
          /\ boxes' = boxes \ {b}
          /\ n' = n
Next == Put \/ Take
====
