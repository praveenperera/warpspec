---- MODULE DfidOrdering ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Bounds, Failures, Fault
VARIABLES bound, bad, depth, seen, frontier, stack, children, batch, generated, result, failed
vars == <<bound, bad, depth, seen, frontier, stack, children, batch, generated, result, failed>>

\* Each row is one action. The leaves return to the root, so no subtree gets a done mark
Rows == << <<2,3,4>>, <<5,6>>, <<1>>, <<1>>, <<1>>, <<1>> >>
Distance == <<1,2,2,2,3,3>>

Init ==
    /\ bound \in Bounds /\ bad \in Failures
    /\ depth = 1 /\ seen = {} /\ frontier = {}
    /\ stack = <<>> /\ children = <<>> /\ batch = <<1>>
    /\ generated = 1 /\ result = "running" /\ failed = 0

\* Count the whole action on generation, but insert only through its first failed check
Check ==
    /\ batch # <<>>
    /\ LET t == Head(batch)
           fresh == t \notin seen
           hit == fresh /\ t \in bad
       IN /\ seen' = seen \cup {t}
          /\ frontier' = IF fresh THEN frontier \cup {t} ELSE frontier
          /\ children' = IF fresh \/ t = 1 THEN children ELSE Append(children, t)
          /\ failed' = IF hit THEN t ELSE failed
          /\ result' = IF hit /\ (Fault # "late" \/ depth = bound)
                        THEN "violation" ELSE "running"
    /\ batch' = Tail(batch)
    /\ UNCHANGED <<bound, bad, depth, stack, generated>>

\* Revisit only older children one level down. The only back edges go to state 1
Work == children \o stack
Expand ==
    /\ batch = <<>> /\ Work # <<>>
    /\ batch' = Rows[Head(Work)]
    /\ generated' = generated + Len(batch')
    /\ stack' = Tail(Work) /\ children' = <<>>
    /\ UNCHANGED <<bound, bad, depth, seen, frontier, result, failed>>

EndRound ==
    /\ batch = <<>> /\ Work = <<>>
    /\ IF frontier # {} /\ depth < bound
       THEN /\ depth' = depth + 1 /\ stack' = <<1>> /\ frontier' = {}
            /\ UNCHANGED result
       ELSE /\ result' = IF frontier = {} \/ Fault = "accept" THEN "ok" ELSE "bounded"
            /\ UNCHANGED <<depth, stack, frontier>>
    /\ UNCHANGED <<bound, bad, seen, children, batch, generated, failed>>

Next == \/ result = "running" /\ (Check \/ Expand \/ EndRound)
        \/ result # "running" /\ UNCHANGED vars

Exhaustion ==
    /\ depth <= bound
    /\ (result = "ok" => frontier = {} /\ seen = 1..6 /\ depth = 4)
    /\ (result = "bounded" => depth = bound /\ depth < 4 /\ frontier # {})
    /\ (result \in {"ok", "bounded"} => \A t \in bad : Distance[t] > depth)

ShallowestFirst ==
    result = "violation" =>
        /\ failed \in bad /\ Distance[failed] = depth
        /\ \A t \in bad : depth <= Distance[t]

\* Independent totals include repeat expansions and the unchecked suffix of a failed action
Counts ==
    /\ (result = "violation" =>
            <<generated, Cardinality(seen)>> = CASE failed = 1 -> <<1,1>>
                                                [] failed = 3 -> <<4,3>>
                                                [] failed = 5 -> <<9,5>>)
    /\ (result \in {"ok", "bounded"} =>
            generated = <<1,4,11,20>>[depth] /\ Cardinality(seen) = <<1,4,6,6>>[depth])
====
