---- MODULE InitConstraintListed ----
\* an error checking an initial state's CONSTRAINT, which TLC raises as a fingerprint error
\* and closes with totals the interpreter does not reproduce (3 generated, 1 distinct)
EXTENDS Integers
VARIABLE x
Init == x \in 1..3
Next == UNCHANGED x
Con == x = 1 \/ ~(x \in {"a"})
====
