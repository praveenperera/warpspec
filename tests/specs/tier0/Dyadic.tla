---- MODULE Dyadic ----
\* DyadicRationals!Reduce is TLC's Java: Half(Zero) reduces 0/2 to Zero, where the
\* definition's GCD takes the Max of no divisors
EXTENDS Naturals, DyadicRationals
VARIABLE x
Init == x = One
Next == x' = IF x.den < 4 THEN Half(x) ELSE Half(Zero)
Inv == x = Zero \/ x = One \/ Add(x, x).num = 1
====
