---- MODULE UsesLib ----
\* extends Helper, found only in lib/, so it needs --lib, TLA_PATH or -DTLA-Library
EXTENDS Naturals, Helper
VARIABLE x
Init == x = Zero
Next == x' = Succ(x) % 3
Spec == Init /\ [][Next]_x
Small == x < 3
====
