---- MODULE PossibleInitCopies ----
EXTENDS _Possible
VARIABLE x
Init == (x = 0) \/ (x = 0)
Next == UNCHANGED x
Zero == x = 0
Count == _Counts["Zero"] = 2
====
