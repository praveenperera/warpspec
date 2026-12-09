---- MODULE ConstraintOutOfRange ----
\* TLC checks Inv on x = 9999 and prunes it, so a successor the encoding
\* cannot hold reports the violation, not an overflow
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 9999
Bound == x % 2 = 0
Inv == x = 0
====
