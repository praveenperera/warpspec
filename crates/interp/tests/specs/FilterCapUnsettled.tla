---- MODULE FilterCapUnsettled ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == x < 2 /\ x' = x + 1
\* TLC lists the intersection over a lazy filter whose predicate divides by zero on {1}
\* (exit 76); tier 0 stops as unsettled (Stop::MaybeEval) because forcing a failed lazy
\* filter inside \cap depends on TLC's evaluation order
Inv == x < 1 \/ Cardinality({y \in SUBSET {x} : IF y = {} THEN TRUE ELSE (1 \div 0) = 0} \cap (SUBSET {x})) # 1
====
