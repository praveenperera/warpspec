---- MODULE RecSubsetOrderErr ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = {[b |-> 0, a |-> 2]}
Next == x' = {[b |-> 1, a |-> 2]} /\ x = {[b |-> 0, a |-> 2]}
Inv == x = {[b |-> 0, a |-> 2]} \/ x \subseteq [a : {1}, b : {"bad"}]
====
