---- MODULE LetUnchangedAssign ----
EXTENDS Integers
VARIABLE x, y

Init == x = 0 /\ y = 0
Next == (LET a == x b == y IN UNCHANGED a /\ UNCHANGED b)
        \/ (LET a == x b == y IN UNCHANGED <<a, b>>)
Inv == x = 0 /\ y = 0
====
