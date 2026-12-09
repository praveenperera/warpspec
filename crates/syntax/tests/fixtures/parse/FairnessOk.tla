---- MODULE FairnessOk ----
VARIABLE x
A == WF_x(x' = x) /\ SF_<<x>>(x' = x)
====
