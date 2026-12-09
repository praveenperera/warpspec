---- MODULE WideFork ----
\* From x = 0 and x = 2 each \E forks 1024 ways, 2^30 copies of one successor, past what
\* `build` packs; from x = 1 each forks once. Small prunes x = 3, which fails Inv
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next ==
    /\ x < 3
    /\ \E a \in 1..1024 : IF x # 1 THEN TRUE ELSE a = 1
    /\ \E b \in 1..1024 : IF x # 1 THEN TRUE ELSE b = 1
    /\ \E c \in 1..1024 : IF x # 1 THEN TRUE ELSE c = 1
    /\ x' = x + 1
Small == x <= 2
Inv == x # 3
====
