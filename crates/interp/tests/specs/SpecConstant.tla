---- MODULE SpecConstant ----
VARIABLE x
Next == x' = x
Spec == TRUE /\ [][Next]_x

====
