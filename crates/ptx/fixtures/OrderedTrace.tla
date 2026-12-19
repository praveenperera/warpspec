---- MODULE OrderedTrace ----
\* Every outcome the ordered trace walk reports, for the trace kernels' parity: kept
\* successors, a state Stay reaches three times over, a slot whose cursor walks a set the
\* state holds, successors CONSTRAINT prunes that pass the invariant and that fail it, and a
\* build that raises a standard module's error
EXTENDS Integers
VARIABLES x, bank

Init == x = 0 /\ bank = {1, 2, 3}
Take == \E i \in bank : bank' = bank \ {i} /\ x' = x + i
Stay == /\ x = 0
        /\ \E i \in 1..3 : TRUE
        /\ UNCHANGED <<x, bank>>
Back == x > 0 /\ x < 4 /\ x' = x - 1 /\ UNCHANGED bank
\* x = 3 divides by zero
Split == x < 4 /\ x' = x + 6 \div (3 - x) - 6 \div (3 - x) /\ UNCHANGED bank
Next == Take \/ Stay \/ Back \/ Split

Keep == x <= 3
Inv == x # 4 \/ 1 \in bank
====
