---- MODULE WorkerCancel ----
EXTENDS Naturals, FiniteSets

CONSTANTS Capacities, Fault
VARIABLES capacity, active, ready, first, exhausted, committed, result
vars == <<capacity, active, ready, first, exhausted, committed, result>>

Rows == 1..4
Failures == {2, 4}

Init ==
    /\ capacity \in Capacities
    /\ active = Rows /\ ready = {} /\ first = 5 /\ exhausted = FALSE
    /\ committed = {} /\ result = "pending"

\* Each active worker owns one row. Only rows before a reported failure
\* can still improve it. Exhaustion cancels even those workers.
Leave(i) ==
    /\ active' = active \ {i}
    /\ CASE exhausted \/ i > first -> UNCHANGED <<ready, first, exhausted>>
         [] ~exhausted /\ i < first /\ Cardinality(ready) = capacity ->
                /\ exhausted' = TRUE /\ UNCHANGED <<ready, first>>
         [] OTHER ->
                /\ ready' = ready \cup {i}
                /\ first' = IF i \in Failures THEN i ELSE first
                /\ UNCHANGED exhausted
    /\ UNCHANGED <<capacity, committed, result>>

Publish ==
    /\ active = {} /\ result = "pending"
    /\ IF exhausted /\ Fault # "ignore"
       THEN /\ result' = "stopped" /\ committed' = {}
       ELSE /\ result' = "failure"
            /\ committed' = IF Fault = "all" THEN ready ELSE ready \cap (1..first)
    /\ UNCHANGED <<capacity, active, ready, first, exhausted>>

Next == (\E i \in active : Leave(i)) \/ Publish \/ (result # "pending" /\ UNCHANGED vars)

Joined == result # "pending" => active = {}
FailClosed == exhausted /\ result # "pending" => result = "stopped" /\ committed = {}
SerialPrefix == result = "failure" /\ ~exhausted => first = 2 /\ committed = 1..2
====
