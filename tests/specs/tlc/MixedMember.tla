---- MODULE MixedMember ----
\* TLC scans a set of mixed kinds in the order the spec wrote it and stops at the first
\* equal member, so here it never compares 1 with "a"
EXTENDS Naturals
ASSUME 1 \in {1, "a"}
VARIABLE x
Init == x = 0
Next == x' = IF 1 \in {1, "a"} THEN 1 ELSE 2
====
