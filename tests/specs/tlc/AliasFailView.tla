---- MODULE AliasFailView ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0
V == x + 10
A == IF x = 0 THEN [alias |-> x] ELSE [alias |-> 1 \div (x - 1)]
\* a state whose ALIAS fails prints its variables and _ALIASEvalError, -view or not
====
