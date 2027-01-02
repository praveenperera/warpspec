---- MODULE ViewBoxLasso ----
\* Forward holds on every step and Lands fails on the cycle of views 1 and 2. The steps of that
\* cycle change n, so no two trips round it pass the same states
EXTENDS Naturals
VARIABLES x, n
vars == <<x, n>>
Init == x = 0 /\ n = 0
Next == \/ x < 2 /\ x' = x + 1 /\ n' = (n + 1) % 3
        \/ x = 2 /\ x' = 1 /\ n' = (n + 1) % 3
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
Forward == [][x' # 0]_x
Lands == []<>(x = 4)
====
