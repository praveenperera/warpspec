---- MODULE InitErrOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..1 /\ (IF x = 1 THEN 1 \div (x - 1) = 0 ELSE TRUE)
Next == x' = x
Seen == x = 0 /\ Assert(FALSE, "possible-before-init-error")
\* TLC evaluates the _POSSIBLE predicate on x = 0 before Init fails on x = 1
====
