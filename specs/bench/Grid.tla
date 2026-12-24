---- MODULE Grid ----
EXTENDS Naturals
VARIABLES a, b, c, d
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0
Next == \/ a < 36 /\ a' = a + 1 /\ UNCHANGED <<b, c, d>>
        \/ b < 36 /\ b' = b + 1 /\ UNCHANGED <<a, c, d>>
        \/ c < 36 /\ c' = c + 1 /\ UNCHANGED <<a, b, d>>
        \/ d < 36 /\ d' = d + 1 /\ UNCHANGED <<a, b, c>>
        \/ UNCHANGED <<a, b, c, d>>
TypeOK == a \in 0..36 /\ b \in 0..36 /\ c \in 0..36 /\ d \in 0..36
Spec == Init /\ [][Next]_<<a, b, c, d>>
====
