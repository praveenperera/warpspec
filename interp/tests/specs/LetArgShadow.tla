---- MODULE LetArgShadow ----
EXTENDS Integers
VARIABLE x, y

Set(p) == LET a == y IN p' = 1 /\ a' = 2
Init == x = 0 /\ y = 0
Next == LET a == x IN Set(a)
Inv == ~(x = 1 /\ y = 2)
====
