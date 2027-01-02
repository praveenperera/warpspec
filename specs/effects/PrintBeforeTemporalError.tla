---- MODULE PrintBeforeTemporalError ----
\* The property divides by zero on the second initial state. TLC then computes Init again to report
\* the error, and prints its lines again
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..2 /\ PrintT(<<"init", x>>)
Next == PrintT(<<"from", x>>) /\ x < 4 /\ x' = x + 1
Reaches == <>(IF x = 1 THEN x \div 0 = 1 ELSE x > 3)
====
