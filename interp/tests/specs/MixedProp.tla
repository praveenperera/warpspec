---- MODULE MixedProp ----
\* a PROPERTY that conjoins []Safe and a liveness formula
VARIABLE x
Init == x = 0
Next == x' = 1
Spec == Init /\ [][Next]_x
Safe == x = 0
Live == <>(x = 1)
Prop == []Safe /\ Live
====
