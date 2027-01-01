---- MODULE Packing ----
EXTENDS Naturals
CONSTANT Width
VARIABLE bits
Init == bits = [i \in 1..Width |-> FALSE]
Next == bits' = [i \in 1..Width |-> ~bits[i]]
Uniform == \A i \in 1..Width : bits[i] = bits[1]
====
