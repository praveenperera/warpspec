---- MODULE SemanticError ----
\* SANY's semantic analysis rejects the undefined y: TLC exits 150
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = y
====
