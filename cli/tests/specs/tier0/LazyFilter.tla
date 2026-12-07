---- MODULE LazyFilter ----
\* TLC tests membership in a filter of a function set member by member, x \in S and then
\* P(x), and never meets the members whose P divides by zero
EXTENDS Naturals
VARIABLE f
Ones == {g \in [1 .. 2 -> 0 .. 1] : 1 \div g[1] = f[1]}
Init == f = [i \in 1 .. 2 |-> 1]
Next == f' = [f EXCEPT ![2] = 1 - @]
Inv == /\ f \in Ones
       /\ f \in {g \in [1 .. 2 -> 0 .. 1] : g[2] \div g[1] = f[2]}
====
