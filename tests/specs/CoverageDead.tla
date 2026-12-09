---- MODULE CoverageDead ----
\* Reset and Step(5) can never be taken, which the generator proves, so no slot counts them;
\* TLC still lists each at 0:0 where Next names it
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x < 2 /\ x' = x + 1
Reset == x = 7 /\ x' = 0
Step(i) == x = i /\ x' = x
Down == x > 0 /\ x' = x - 1
Next == Up \/ Reset \/ (\E i \in {5} : Step(i)) \/ Down
TypeOK == x \in 0..2
====
