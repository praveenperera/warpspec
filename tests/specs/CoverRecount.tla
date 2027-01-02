---- MODULE CoverRecount ----
(* Failures whose recovery TLC counts: where Init, Next or the VIEW reads a register, and where
   a successor's own values have no fingerprint *)
EXTENDS Naturals, TLC
VARIABLES x, y

ASSUME TLCSet(1, 2)

Init == x \in 0..3 /\ y = 0 /\ x # 2 /\ TLCGet(1) = 2
Up == x < 3 /\ x' = x + 1 /\ y' = y
Back == x = 3 /\ x' = 0 /\ y' = 2 - y
Next == Up \/ Back
ReadUp == x < 3 /\ x' = x + TLCGet(1) - 1 /\ y' = y
ReadNext == ReadUp \/ Back
Vars == <<x, y>>
Spec == Init /\ [][Next]_Vars

Low == ~(x = 2 /\ y = 2)
Steps == [][~(x' = 2 /\ y' = 2)]_Vars
Keyed == <<x, y, TLCGet(1)>>

Start == x = 0 /\ y = 0
Mixed == x = 2 /\ x' = 3 /\ y' = {1, "a"}
Endless == x = 2 /\ x' = 3 /\ y' = SUBSET Nat
Climb == x < 2 /\ x' = x + 1 /\ y' = y
MixedNext == Climb \/ Mixed
EndlessNext == Climb \/ Endless
Returns == []<>(x = 0)
====
