---- MODULE Cycle ----
\* A counter around 0, 1, 2: weakly fair it returns to 0 forever, yet never settles there,
\* and with no fairness it may stop at 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x
OneLeadsToZero == (x = 1) ~> (x = 0)
Often == []<>(x = 0)
Settles == <>[](x = 0)
Low == x < 2
====
