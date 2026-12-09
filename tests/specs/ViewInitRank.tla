---------------------------- MODULE ViewInitRank ----------------------------
\* Init's states in order are x = 0, 1 and 2: evaluating A on x = 0 divides by zero,
\* B fails on x = 1, and the VIEW cannot evaluate on x = 2. TLC checks Init's states
\* one at a time and stops on the first failure, the error evaluating A on x = 0
\* (exit 75), which a search that ranks a batch of initial states by invariant
\* would replace with B's violation on x = 1
EXTENDS Naturals

VARIABLE x

Init == x \in 0..2

Next == UNCHANGED x

F == [i \in 0..1 |-> i]

View == F[x]

A == 1 \div x > 0

B == x # 1
=============================================================================
