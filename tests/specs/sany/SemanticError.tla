---- MODULE SemanticError ----
\* y is undefined: SANY exits 4 under -error-codes
EXTENDS Naturals
VARIABLE x
Next == x' = y + 1
====
