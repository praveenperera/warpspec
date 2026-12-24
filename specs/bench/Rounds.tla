---- MODULE Rounds ----
EXTENDS Naturals
VARIABLES a, b, c
vars == <<a, b, c>>
Init == a = 0 /\ b = 0 /\ c = 0
A == a < 40 /\ a' = a + 1 /\ UNCHANGED <<b, c>>
B == b < 40 /\ b' = b + 1 /\ UNCHANGED <<a, c>>
C == c < 40 /\ c' = c + 1 /\ UNCHANGED <<a, b>>
Done == a = 40 /\ b = 40 /\ c = 40 /\ UNCHANGED vars
Next == A \/ B \/ C \/ Done
TypeOK == a \in 0..40 /\ b \in 0..40 /\ c \in 0..40
Finishes == <>(a = 40 /\ b = 40 /\ c = 40)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
====
