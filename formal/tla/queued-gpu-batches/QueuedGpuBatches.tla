---- MODULE QueuedGpuBatches ----
EXTENDS Naturals, Sequences

CONSTANTS Stops, Fault
VARIABLES stopAt, submitted, issued, events, front, generation, generated, stopped,
          observed, counted, total, hostFront, mode
vars == <<stopAt, submitted, issued, events, front, generation, generated, stopped,
          observed, counted, total, hostFront, mode>>

Init ==
    /\ stopAt \in Stops
    /\ submitted = 1 /\ issued = 0 /\ events = <<>>
    /\ front = <<0, 0>> /\ generation = 0 /\ generated = 0 /\ stopped = FALSE
    /\ observed = 0 /\ counted = 0 /\ total = 0 /\ hostFront = 1 /\ mode = "run"

\* Poll can still see the initial running flag. A fresh stop closes submission.
Poll ==
    /\ mode = "run" /\ submitted = 1
    /\ mode' \in IF stopped THEN {"run", "closing"} ELSE {"run"}
    /\ submitted' = IF mode' = "run" THEN 2 ELSE 1
    /\ UNCHANGED <<stopAt, issued, events, front, generation, generated, stopped,
                   observed, counted, total, hostFront>>

\* Each buffer issues two levels. A skipped dispatch still uses its command.
Level ==
    /\ mode \in {"run", "closing"} /\ Len(events) < submitted /\ issued < 2 * (Len(events) + 1)
    /\ issued' = issued + 1
    /\ IF stopped /\ Fault # "miss"
       THEN UNCHANGED <<front, generation, generated, stopped>>
       ELSE /\ generation' = front[1 + (issued % 2)] + 1
            /\ front' = [front EXCEPT ![2 - (issued % 2)] = generation']
            /\ generated' = generated + generation'
            /\ stopped' = (stopped \/ generation' = stopAt)
    /\ UNCHANGED <<stopAt, submitted, events, observed, counted, total, hostFront, mode>>

Complete ==
    /\ Len(events) < submitted /\ issued = 2 * (Len(events) + 1)
    /\ events' = Append(events, <<generation, generated>>)
    /\ UNCHANGED <<stopAt, submitted, issued, front, generation, generated, stopped,
                   observed, counted, total, hostFront, mode>>

\* Consume a frozen cumulative snapshot, even if the device is already ahead.
Wait ==
    /\ observed < Len(events)
    /\ observed' = observed + 1
    /\ LET snap == events[observed']
           delta == snap[1] - counted
       IN /\ counted' = counted + delta
          /\ total' = total + (snap[2] - (IF observed = 0 \/ Fault = "sum" THEN 0 ELSE events[observed][2]))
          /\ hostFront' = IF Fault = "even" \/ delta % 2 = 0 THEN hostFront ELSE 3 - hostFront
    /\ UNCHANGED <<stopAt, submitted, issued, events, front, generation, generated, stopped, mode>>

Recover ==
    /\ mode \in {"run", "closing"} /\ stopped
    /\ observed = submitted \/ Fault = "early"
    /\ mode' \in IF observed < submitted THEN {"reallocated"} ELSE {"reallocated", "resumed"}
    /\ UNCHANGED <<stopAt, submitted, issued, events, front, generation, generated, stopped,
                   observed, counted, total, hostFront>>

Next == Poll \/ Level \/ Complete \/ Wait \/ Recover
        \/ (mode \in {"reallocated", "resumed"} /\ UNCHANGED vars)

Frozen ==
    stopped => /\ generation = stopAt /\ generated = (stopAt * (stopAt + 1)) \div 2
               /\ front[1 + (stopAt % 2)] = stopAt /\ front[2 - (stopAt % 2)] = stopAt - 1
Drained ==
    mode \in {"reallocated", "resumed"} =>
        issued = 2 * submitted /\ Len(events) = submitted /\ observed = submitted
CountedOnce ==
    /\ counted = (IF 2 * observed < stopAt THEN 2 * observed ELSE stopAt)
    /\ total = (counted * (counted + 1)) \div 2
ResumeFrontier == mode = "resumed" => front[hostFront] = generation
====
