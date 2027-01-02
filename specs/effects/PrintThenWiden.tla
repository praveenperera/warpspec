---- MODULE PrintThenWiden ----
\* Every step prints before the counter passes the range first inferred for it, so a search
\* that starts again with wider integers has already proposed lines
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 100 /\ PrintT(<<"step", x>>) /\ x' = x + 1
Inv == x < 200
====
