---- MODULE RawSetUnion ----
EXTENDS Naturals
VARIABLES x, t
Init == x \in {1, 2} /\ t = {}
Next == t' = ({x,x,x,x,x,x} \cup {1,3,4,5,6}) /\ FALSE /\ x' = x
====
