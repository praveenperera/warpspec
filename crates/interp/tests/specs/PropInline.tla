---- MODULE PropInline ----
\* a PROPERTY that is []P of an inline state predicate
VARIABLE x
Init == x = 0
Next == x' = 1
Spec == Init /\ [][Next]_x
Prop == [](x = 0)
====
