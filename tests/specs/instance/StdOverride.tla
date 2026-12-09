---- MODULE StdOverride ----
\* The cfg replaces Len, but not the Len of a named INSTANCE of Sequences
EXTENDS Sequences
VARIABLE x
Q == INSTANCE Sequences
Over(s) == 5

Init == x = 1
Next == x' = IF x = 1 THEN 2 ELSE 1
Inv == Q!Len(<<x, x>>) = 2 /\ Len(<<x, x>>) = 5
====
