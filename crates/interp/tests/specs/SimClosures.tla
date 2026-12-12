---- MODULE SimClosures ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == LET a == [s |-> {i \in Nat : i >= x}]
        IN /\ x \in a.s
           /\ x' = x + 1
Saved == [f |-> [i \in Nat |-> i + 10], s |-> {i \in Nat : i > 1}]
Prop == /\ \A f \in {[i \in Nat |-> i + 20]} : [](f[x] = x + 20)
        /\ \A s \in {{i \in Nat : i > 99}} : [][100 \in s]_x
Inv == LET r == [f |-> [i \in Nat |-> i + x], s |-> {i \in Nat : i >= x}]
       IN /\ r.f[2] = x + 2
          /\ x \in r.s
          /\ (LET t == [f |-> [i \in Nat |-> i + x]] IN t.f)[2] = x + 2
          /\ Saved.f[2] = 12
          /\ 2 \in Saved.s
====
