---- MODULE PostOnCliDuplicate ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == FALSE
====
