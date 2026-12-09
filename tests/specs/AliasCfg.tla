---- MODULE AliasCfg ----
\* ALIAS operators the cfg replaces or gives a value, and a variable holding a function with
\* an empty domain
EXTENDS Naturals

VARIABLES x, f

Init == x = 0 /\ f = [i \in {} |-> 0]

Next == x' = x + 1 /\ f' = f

Small == x < 2

EmptyVar == f

Valued == [before |-> x]

Orig == [before |-> x]

Repl == [value |-> 0]

Konst == [k |-> 1]
====
