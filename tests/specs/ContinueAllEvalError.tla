---- MODULE ContinueAllEvalError ----
EXTENDS Integers
VARIABLES s
Init == s = 0
Next == UNCHANGED s
\* evaluating Inv1 divides by zero on the initial state, which stops TLC -continue before
\* Inv2, which that state also violates
Inv1 == 10 \div s > 0
Inv2 == s # s
====
