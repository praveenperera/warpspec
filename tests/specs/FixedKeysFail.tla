---- MODULE FixedKeysFail ----
\* A function with two entries that fail: TLC reports the one it builds first
EXTENDS Integers, TLC
CONSTANTS Asserted, Divided
VARIABLE n
F(k) == [i \in 1..100 |->
  IF i = Asserted THEN IF Assert(k = 0, "asserted") THEN k ELSE 0
  ELSE 10 \div (IF i = Divided THEN 2 - k ELSE k + 1)]
Init == n = 0
Next == n < 3 /\ n' = n + 1 /\ (n = 2 => F(n) # F(n + 1))
====
