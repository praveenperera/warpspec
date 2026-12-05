---- MODULE SkipForall ----
VARIABLE x
Init == x = 0
Next == x' = x
Prop == \A k \in {0, 1}: [](x # k)
====
