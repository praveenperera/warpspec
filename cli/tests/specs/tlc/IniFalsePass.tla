---- MODULE IniFalsePass ----
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == x \in {0, 1} /\ (x = 0 \/ TRUE)
Next == UNCHANGED x
P == x = 0
Show == PrintT(_Counts) /\ _Counts["P"] = 3
====
