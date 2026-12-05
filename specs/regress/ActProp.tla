---- MODULE ActProp ----
\* a PROPERTY that is an action, which TLC rejects reading the cfg
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Grows == x' >= x
====
