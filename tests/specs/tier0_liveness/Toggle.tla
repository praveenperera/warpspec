---- MODULE Toggle ----
\* Hit is enabled only when x is 1, which Toggle keeps leaving, so weak fairness on Hit lets
\* it be skipped forever while strong fairness takes it
EXTENDS Naturals
VARIABLES x, done
vars == <<x, done>>
Init == x = 0 /\ done = FALSE
Toggle == ~done /\ x' = 1 - x /\ UNCHANGED done
Hit == ~done /\ x = 1 /\ done' = TRUE /\ UNCHANGED x
Next == Toggle \/ Hit
Weak == Init /\ [][Next]_vars /\ WF_vars(Toggle) /\ WF_vars(Hit)
Strong == Init /\ [][Next]_vars /\ WF_vars(Toggle) /\ SF_vars(Hit)
Finish == <>done
====
