---- MODULE SkipLet ----
VARIABLE x
Init == x = 0
Next == x' = x
Prop == LET P == x # 0 IN []P
====
