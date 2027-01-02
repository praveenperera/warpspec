---- MODULE Pairs ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..600 |-> <<IF i = 1 THEN 2000000000 ELSE i * 3000000, i % 2 = 0>>]
Next ==
  \E j \in {1, 300, 600} : x' = [x EXCEPT ![j] = <<@[1] - 1000000, ~@[2]>>] /\ x[j][1] > 1799000000
Inv == Len(x) = 600
====
