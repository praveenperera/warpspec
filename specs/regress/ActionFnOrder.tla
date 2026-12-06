---- MODULE ActionFnOrder ----
\* TLC evaluates an action function, and so its domain, once, before the argument it is
\* applied to
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
F[i \in IF PrintT(<<"domain", x>>) THEN {1} ELSE {}] == x' = i
Next == F[IF PrintT(<<"arg", x>>) THEN 1 ELSE 2]
====
