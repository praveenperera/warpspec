---- MODULE PrintOnceInManyStates ----
\* One line in a search large enough that its time shows whether printing slowed the rest
EXTENDS Integers, TLC
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == \/ a < 99 /\ a' = a + 1 /\ UNCHANGED <<b, c>>
        \/ b < 99 /\ b' = b + 1 /\ UNCHANGED <<a, c>>
        \/ c < 99 /\ c' = c + 1 /\ UNCHANGED <<a, b>>
Inv == (a = 99 /\ b = 99 /\ c = 99) => PrintT("end")
====
