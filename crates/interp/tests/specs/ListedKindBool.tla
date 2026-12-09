---- MODULE ListedKindBool ----
EXTENDS Integers
VARIABLE x

Init == x \in {FALSE, TRUE}
Next == UNCHANGED x
\* TLC searches {0, 1} comparing FALSE with its integers, which it cannot
Inv == ~(x \in {0, 1})
====
