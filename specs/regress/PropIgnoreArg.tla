---- MODULE PropIgnoreArg ----
\* a PROPERTY calling an operator with an action argument its body never reads is a state
\* predicate, as SANY levels it, checked on the initial states
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Ignore(a) == x = 0
Prop == Ignore(x' = 1)
====
