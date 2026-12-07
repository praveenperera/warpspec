---- MODULE Partial ----
\* Step assigns only x, and Next keeps y beside it. TLC tests WF_x(Step) on the successor
\* Step alone gives, whatever it leaves unassigned, and fails where the fairness subscript
\* reads a variable Step does not assign
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == x < 2 /\ x' = x + 1
Next == Step /\ UNCHANGED y
Fair == Init /\ [][Next]_vars /\ WF_x(Step)
Both == Init /\ [][Next]_vars /\ WF_vars(Step)
Done == <>(x = 2)
====
