---- MODULE BoxVar ----
VARIABLE b
Init == b = TRUE
Next == b' = FALSE
Prop == []b
====
