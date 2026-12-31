---- MODULE Closures ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == /\ x < N
        /\ x' = [f |-> [i \in Nat |-> x+i]].f[1]
Check(j) == [f |-> [i \in Nat |-> x+i]].f[j] > x
A == Check(1)
B == Check(2)
C == Check(3)
D == Check(4)
E == Check(5)
F == Check(6)
G == Check(7)
H == Check(8)
====
