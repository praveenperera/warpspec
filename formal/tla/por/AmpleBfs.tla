----------------------------- MODULE AmpleBfs -----------------------------
EXTENDS Naturals
CONSTANT Fault
VARIABLES toggle, guarded, bad, preferred, full, layer, seen, frontier
State == <<toggle, guarded, bad, preferred, full, layer, seen, frontier>>

\* Two processes with one action each. Process 1 can reset its local bit.
States == {0, 1} \X {0, 1}
Start == {<<0, 0>>}
Enabled(s) ==
    {p \in 1..2 : IF p = 1 THEN toggle \/ s[1] = 0
                  ELSE s[2] = 0 /\ (~guarded \/ s[1] = 0)}
Step(s, p) ==
    IF p = 1 THEN <<1 - s[1], s[2]>> ELSE <<s[1], 1>>

\* Check independence over the whole graph, including postponed transitions.
C1 ==
    \A s \in States :
        /\ \A p \in Enabled(s) :
               (3 - p \in Enabled(s)) <=> (3 - p \in Enabled(Step(s, p)))
        /\ Enabled(s) = {1, 2} =>
               Step(Step(s, 1), 2) = Step(Step(s, 2), 1)
C2(p) ==
    \A s \in States : p \in Enabled(s) => ((s \in bad) <=> (Step(s, p) \in bad))
\* A proper reduction must advance to a strictly later BFS layer.
C3(s, p) == Step(s, p) \notin seen

Ample(s) ==
    IF /\ Enabled(s) = {1, 2}
       /\ (Fault = "DropC1Independence" \/ C1)
       /\ (Fault = "DropC2Invisibility" \/ C2(preferred))
       /\ (Fault = "DropC3CycleClosing" \/ C3(s, preferred))
    THEN {preferred} ELSE Enabled(s)

Init ==
    /\ toggle \in (IF Fault = "None" THEN BOOLEAN ELSE {Fault = "DropC3CycleClosing"})
    /\ guarded \in (IF Fault = "None" THEN BOOLEAN ELSE {Fault = "DropC1Independence"})
    /\ bad \in (IF Fault = "None" THEN SUBSET States
                ELSE IF Fault = "DropC2Invisibility" THEN { {<<0, 1>>} }
                ELSE { {<<0, 1>>, <<1, 1>>} })
    /\ preferred \in (IF Fault = "None" THEN 1..2 ELSE {1})
    /\ full = Start /\ layer = Start
    /\ seen = Start /\ frontier = Start

\* Complete both searches, even when one frontier empties early.
Exact(s) == {Step(s, p) : p \in Enabled(s)}
Reduced(s) == {Step(s, p) : p \in Ample(s)}
Next ==
    /\ layer' = (UNION {Exact(s) : s \in layer}) \ full
    /\ full' = full \cup layer'
    /\ frontier' = (UNION {Reduced(s) : s \in frontier}) \ seen
    /\ seen' = seen \cup frontier'
    /\ UNCHANGED <<toggle, guarded, bad, preferred>>

C0 == \A s \in frontier : (Ample(s) = {}) <=> (Enabled(s) = {})
OnlyReachable == seen \subseteq full
SafetyReachability ==
    layer = {} /\ frontier = {} => ((full \cap bad = {}) <=> (seen \cap bad = {}))
=============================================================================
