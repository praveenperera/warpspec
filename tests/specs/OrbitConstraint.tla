---- MODULE OrbitConstraint ----
EXTENDS TLC
CONSTANTS a, b
VARIABLES x, phase
P == {a, b}
Sym == Permutations(P)
v == <<x, phase>>
Init == x \in P /\ phase = "start"
EnterL == phase = "start" /\ phase' = "L" /\ UNCHANGED x
EnterR == phase = "start" /\ phase' = "R" /\ x' \in P \ {x}
StepL == phase = "L" /\ phase' = "R" /\ UNCHANGED x
StepR == phase = "R" /\ phase' = "S" /\ UNCHANGED x
StepS == phase = "S" /\ phase' = "L" /\ UNCHANGED x
Next == EnterL \/ EnterR \/ StepL \/ StepR \/ StepS
Spec == Init /\ [][Next]_v /\ WF_v(Next)
Prop == []<>(phase = "start")
Filter == phase # "R" \/ x = b
====
