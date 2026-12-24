---- MODULE GridView ----
EXTENDS Naturals
VARIABLES a, b, c, last
vars == <<a, b, c, last>>
Init == a = 0 /\ b = 0 /\ c = 0 /\ last = "none"
Next == \/ a < 60 /\ a' = a + 1 /\ last' = "a" /\ UNCHANGED <<b, c>>
        \/ b < 60 /\ b' = b + 1 /\ last' = "b" /\ UNCHANGED <<a, c>>
        \/ c < 60 /\ c' = c + 1 /\ last' = "c" /\ UNCHANGED <<a, b>>
        \/ UNCHANGED vars
TypeOK == a \in 0..60 /\ b \in 0..60 /\ c \in 0..60 /\ last \in {"none", "a", "b", "c"}
Position == <<a, b, c>>
Spec == Init /\ [][Next]_vars
====
