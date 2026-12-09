---- MODULE ConstInit ----
\* a constant-level Init on a spec with variables
VARIABLE x
Init == FALSE
Next == x' = x
====
