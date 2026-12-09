---- MODULE InvariantsInOrder ----
\* TLC checks the invariants of the successor Bound prunes in order, so it reports First on
\* x = 1 before Second could divide by zero
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Bound == x % 2 = 0
First == x = 0
Second == 1 \div (1 - x) = 1
====
