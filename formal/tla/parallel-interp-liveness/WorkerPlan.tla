---------------------------- MODULE WorkerPlan ----------------------------
\* The coordinator resolves the configured checks once and hands each worker the active ones.
\* A worker names a failed check by its position among those, and the coordinator names it
\* again. A plan that cannot be carried to a worker leaves the search to one thread
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Fault     \* "none", "schedule", "resolve", "late" or "first"

VARIABLES schedule, portable, phase, startups, thawed, todo, found, report

vars == <<schedule, portable, phase, startups, thawed, todo, found, report>>

Workers == 1..2
States == 1..2

\* a configured check folds to TRUE at startup, or is active and fails from one state on. State
\* 3 is never reached, so such a check holds
Folded == 0
Kinds == {Folded} \cup States \cup {3}
Schedules == {s \in [1..3 -> Kinds] : Cardinality({i \in 1..3 : s[i] = Folded}) \in {1, 2}}

RECURSIVE ActiveFrom(_, _)
ActiveFrom(s, i) ==
    IF i > Len(s) THEN <<>>
    ELSE (IF s[i] = Folded THEN <<>> ELSE <<i>>) \o ActiveFrom(s, i + 1)
Active == ActiveFrom(schedule, 1)

Fails(check, state) == schedule[check] # Folded /\ state >= schedule[check]
Least(S) == CHOOSE x \in S : \A y \in S : x <= y
None == 0

\* the position in `list` of the first check that `state` breaks
FirstIn(list, state) ==
    LET bad == {i \in 1..Len(list) : Fails(list[i], state)} IN
    IF bad = {} THEN None ELSE Least(bad)
Everything == [i \in 1..Len(schedule) |-> i]

Init ==
    /\ schedule \in Schedules /\ portable \in BOOLEAN
    /\ phase = "startup" /\ startups = 0
    /\ thawed = {} /\ todo = States /\ found = [s \in States |-> None] /\ report = <<>>

Startup ==
    /\ phase = "startup" /\ startups' = startups + 1
    /\ phase' = IF portable \/ Fault = "late" THEN "workers" ELSE "serial"
    /\ UNCHANGED <<schedule, portable, thawed, todo, found, report>>

\* a worker reads the frozen plan. The fault resolves the configuration again
Thaw(w) ==
    /\ phase = "workers" /\ w \notin thawed
    /\ thawed' = thawed \cup {w}
    /\ startups' = IF Fault = "resolve" THEN startups + 1 ELSE startups
    /\ UNCHANGED <<schedule, portable, phase, todo, found, report>>

\* a state's first failure is the active position, encoded from 1
Check(w) ==
    /\ phase = "workers" /\ w \in thawed
    /\ \E s \in todo :
        /\ todo' = todo \ {s}
        /\ found' = [found EXCEPT ![s] =
                        FirstIn(IF Fault = "schedule" THEN Everything ELSE Active, s)]
        /\ report' = IF Fault = "first" /\ report = <<>> /\ found'[s] # None
                        THEN <<s, Active[found'[s]]>> ELSE report
    /\ UNCHANGED <<schedule, portable, phase, startups, thawed>>

\* the fault finds the plan cannot be carried only after a worker used it
Withdraw ==
    /\ phase = "workers" /\ ~portable /\ todo # States
    /\ phase' = "serial"
    /\ UNCHANGED <<schedule, portable, startups, thawed, todo, found, report>>

Name(position) == IF position \in 1..Len(Active) THEN Active[position] ELSE None
Join ==
    /\ phase = "workers" /\ todo = {} /\ thawed = Workers
    /\ phase' = "done"
    /\ LET bad == {s \in States : found[s] # None} IN
       report' = IF Fault = "first" THEN report
                 ELSE IF bad = {} THEN <<>>
                 ELSE <<Least(bad), Name(found[Least(bad)])>>
    /\ UNCHANGED <<schedule, portable, startups, thawed, todo, found>>

Serial ==
    /\ phase = "serial" /\ phase' = "done"
    /\ LET bad == {s \in States : FirstIn(Everything, s) # None} IN
       report' = IF bad = {} THEN <<>> ELSE <<Least(bad), FirstIn(Everything, Least(bad))>>
    /\ UNCHANGED <<schedule, portable, startups, thawed, todo, found>>

Next == Startup \/ (\E w \in Workers : Thaw(w) \/ Check(w)) \/ Withdraw \/ Join \/ Serial
        \/ (phase = "done" /\ UNCHANGED vars)

\* startup has effects, so the run that answers evaluates it once and no worker repeats it
StartupOnce == startups <= 1 /\ (phase # "startup" => startups = 1)
\* one thread takes over only before any worker saw the plan
FallbackClean == phase = "serial" => thawed = {} /\ todo = States
\* the report names the configured check, in the configured order, that one thread would
NamesExact ==
    phase = "done" =>
        LET bad == {s \in States : \E i \in 1..3 : Fails(i, s)} IN
        report = IF bad = {} THEN <<>>
                 ELSE <<Least(bad), Least({i \in 1..3 : Fails(i, Least(bad))})>>
===========================================================================
