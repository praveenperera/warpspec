---- MODULE Lens ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..300 |-> IF i < 4 THEN <<1, 2, 3, 4, 5, 6, 7, 8>> ELSE <<i>>]
Next ==
  \E j \in {2, 9} : Len(x[j]) < 9 /\ x' = [x EXCEPT ![j] = Append(@, 300)]
Inv == Len(x) = 300
====
