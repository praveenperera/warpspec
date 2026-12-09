---- MODULE NoInitCounts ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Keep == x = 1
====
