---- MODULE ActionConstraintsInOrder ----
\* TLC evaluates the ACTION_CONSTRAINTs in order and stops at the first that is false: First
\* prunes the step to x = 1, so Second never divides by zero on it, and the check passes
\* whether the step's value is a constant (Jump) or computed (Step)
EXTENDS Integers
VARIABLE x
Init == x = 0
Jump == x' = 1
Step == x' = x + 1
First == x' = 0
Second == 10 \div (x' - 1) > 0
Inv == x \in 0..1
====
