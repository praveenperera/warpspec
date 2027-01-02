---- MODULE PrintReplacesImportedInit ----
\* The configuration replaces an imported Init with a predicate that prints
EXTENDS TLC, PrintReplacesImportedInitBase
D == {0, 1} \X {0, 1} \X {0, 1}
G == [k \in D |-> k[1] + 1]
P == x = 0 /\ PrintT("p")
Next == x' = (x + 1) % 2
Applied == G[x % 2, 1, 1] = x + 1
====
