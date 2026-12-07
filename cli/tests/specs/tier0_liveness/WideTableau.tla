---- MODULE WideTableau ----
\* a disjunction of nine <>[] whose tableau takes seconds to expand: TLC passes it (exit 0, 1
\* distinct of 2 generated, depth 1)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == <>[](x = 0) \/ <>[](x = 1) \/ <>[](x = 2) \/ <>[](x = 3) \/ <>[](x = 4) \/ <>[](x = 5) \/ <>[](x = 6) \/ <>[](x = 7) \/ <>[](x = 8)
====
