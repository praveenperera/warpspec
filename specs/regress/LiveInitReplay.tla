---- MODULE LiveInitReplay ----
\* Bad raises on every initial state. TLC raises it on x = 0 as it adds that state to the
\* liveness graph, then computes Init again and raises it once more on x = 1, a state it had
\* not yet added: the second error is the run's (exit 75), after 2 states generated and 2 found
EXTENDS Integers
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Bad == 1 \div (x - x) = x
Live == <> Bad
====
