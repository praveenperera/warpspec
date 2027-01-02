---- MODULE CoverPrints ----
(* A VIEW that raises on a successor whose action prints *)
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x < 3 /\ x' = x + 1 /\ y' = y /\ PrintT(<<"A", x>>)
B == x = 2 /\ x' = 3 /\ y' = 1 /\ PrintT(<<"B", x>>)
Next == A \/ B
V == <<x, y, 6 \div (3 - x)>>
====
