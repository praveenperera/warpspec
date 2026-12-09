---- MODULE SparseConstraintJump ----
\* A CONSTRAINT Cardinality(s) <= 1 leaves room for two members; a step to three is pruned
\* after the invariants are checked on it, as TLC checks them, which Small fails
EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = {}
Next == s' = {1, 2, 3}
TypeOK == s \subseteq 0..9999
Small == Cardinality(s) <= 2
Bound == Cardinality(s) <= 1
====
