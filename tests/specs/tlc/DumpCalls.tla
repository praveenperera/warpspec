---- MODULE DumpCalls ----
\* A step called with a model value, a tuple, a record and a function, whose text holds commas
EXTENDS Naturals, TLC
CONSTANT p1
VARIABLE x

Send(p, t, r, f) == x = 0 /\ x' = x + f[3]
Next == \E p \in {p1}, t \in {<<0, "a,b">>}, r \in {[k |-> {1, 2}]}, f \in {(1 :> 2 @@ 3 :> 4)} :
            Send(p, t, r, f)
Init == x = 0
Small == x < 1
====
