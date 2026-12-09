---- MODULE SkipParam ----
VARIABLE x
Init == x = 0
Next == x' = x
Check(k) == [](x # k)
Prop == Check(0)
====
