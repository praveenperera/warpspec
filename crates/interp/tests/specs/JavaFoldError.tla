---- MODULE JavaFoldError ----
\* An error the operator raises inside a Java fold is TLC's evaluation error, which TLC
\* reports on the successor x = 1 after replaying its step
EXTENDS Naturals, Sequences, FiniteSetsExt
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x = 0 \/ FoldSet(LAMBDA a, b : <<1>>[a] + b, 0, {1, 2}) > 0
====
