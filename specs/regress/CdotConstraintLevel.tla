---- MODULE CdotConstraintLevel ----
\* A \cdot B tested as a Boolean, here in an ACTION_CONSTRAINT: TLC builds A's successor in
\* an empty state at the initial level, so TLCGet("level")' in A is 1 whatever the step,
\* the step to x = 1 is kept and the one to x = 2 fails the invariant
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = IF x < 2 THEN x + 1 ELSE x
A == x' = x + 1 /\ TLCGet("level")' = 1
B == x' = x
Con == A \cdot B
Inv == x < 2
====
