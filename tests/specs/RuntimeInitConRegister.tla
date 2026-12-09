---- MODULE RuntimeInitConRegister ----
\* TLC runs the CONSTRAINT on x = 0 before Init finds x = 1, which reads 10; the generator
\* evaluates Init whole first, so it refuses
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(0, 0)
Init == x \in {0, 1} /\ PrintT(<<"init", x, TLCGet(0)>>)
Next == x' = x
Con == TLCSet(0, x + 10)
====
