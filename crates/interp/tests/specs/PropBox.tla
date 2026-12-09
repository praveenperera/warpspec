---- MODULE PropBox ----
\* a PROPERTY that is []P of a named state predicate
VARIABLE x
Init == x = 0
Next == x' = 1
Spec == Init /\ [][Next]_x
Safe == x = 0
Prop == []Safe
====
