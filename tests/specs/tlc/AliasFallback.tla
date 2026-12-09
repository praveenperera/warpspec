---- MODULE AliasFallback ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0
V == x + 10
A == IF x = 0 THEN [alias |-> x] ELSE x
\* under -view TLC prints a state whose ALIAS is no record through the VIEW
====
