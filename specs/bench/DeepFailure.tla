---- MODULE DeepFailure ----
EXTENDS Naturals
VARIABLES step, lane
Init == step = 0 /\ lane \in 0..63
Next == step < 4000 /\ step' = step + 1 /\ lane' = (lane + 1) % 64
TypeOK == step \in 0..4000 /\ lane \in 0..63
NotReached == step < 3000 \/ lane # 7
Spec == Init /\ [][Next]_<<step, lane>>
====
