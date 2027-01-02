--------------------------- MODULE MapTupleModel ----------------------------
\* a tuple compares its domain 1..n with a function's as large by testing each key an
\* integer, so a model value key stops TLC; a constant tuple may be a function on a set of
\* integers instead, which finds the model value only unequal, so the JIT stops there
EXTENDS Integers
CONSTANT m
VARIABLES d, x
Init == /\ d \in {{m}, {m, 0}}
        /\ x = 0
Next == UNCHANGED <<d, x>>
Tuple == [k \in d |-> 0] /= <<x>>
Const == [k \in d |-> 0] /= <<0>>
=============================================================================
