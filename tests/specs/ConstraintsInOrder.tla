---- MODULE ConstraintsInOrder ----
\* TLC evaluates the CONSTRAINTs in order and stops at the first that is false: First prunes
\* x = 0, so Second never divides by it, and the check passes
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
First == x = 1
Second == 10 \div x > 0
Inv == x \in 0..1
====
