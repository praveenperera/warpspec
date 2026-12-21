---- MODULE ReportStopFinalization ----
EXTENDS Sequences

CONSTANTS Outcomes, Stops, Fault
VARIABLES pending, stopAt, stage, startup, search, draft, cause, result, fields, prints
vars == <<pending, stopAt, stage, startup, search, draft, cause, result, fields, prints>>

Init ==
    /\ pending \in Outcomes
    /\ stopAt \in Stops
    /\ stopAt = "traceWrite" => pending = "violation"
    /\ stage = "search" /\ startup = <<"start">> /\ search = <<>>
    /\ draft = {} /\ cause = "none"
    /\ result = "pending" /\ fields = {} /\ prints = <<>>

SearchStops == {"ordinary", "encoding_overflow", "table_full"}
Finalizers == {"postcondition", "flush", "traceWrite"}

Search ==
    /\ stage = "search"
    /\ search' \in IF stopAt \in SearchStops THEN {<<>>, <<"step">>} ELSE {<<"step">>}
    /\ draft' = IF stopAt \in SearchStops THEN {}
                ELSE IF pending = "violation" THEN {"totals", "violation", "trace"}
                ELSE {"totals"}
    /\ cause' = IF stopAt \in SearchStops THEN stopAt ELSE "none"
    /\ stage' = IF cause' = "none" THEN "postcondition" ELSE "close"
    /\ UNCHANGED <<pending, stopAt, startup, result, fields, prints>>

Finalize ==
    /\ stage \in Finalizers
    /\ cause' = IF stage = stopAt THEN stage ELSE "none"
    /\ stage' = CASE cause' # "none" -> "close"
                  [] stage = "postcondition" -> "flush"
                  [] stage = "flush" /\ pending = "violation" -> "traceWrite"
                  [] OTHER -> "publish"
    /\ UNCHANGED <<pending, stopAt, startup, search, draft, result, fields, prints>>

\* Build a fresh stopped envelope, keeping diagnostic evidence separate from the answer
CloseStop ==
    /\ stage = "close"
    /\ result' = "stopped"
    /\ fields' = CASE Fault = "leak" /\ cause \in Finalizers -> draft
                   [] cause = "postcondition" -> {"postcondition"}
                   [] cause = "encoding_overflow" -> {"overflowPath"}
                   [] OTHER -> {}
    /\ prints' = (IF Fault = "drop" THEN <<>> ELSE startup)
                 \o (IF cause \in {"encoding_overflow", "table_full"} THEN search ELSE <<>>)
    /\ stage' = "done"
    /\ UNCHANGED <<pending, stopAt, startup, search, draft, cause>>

Publish ==
    /\ stage = "publish"
    /\ result' = pending /\ fields' = draft /\ prints' = startup \o search
    /\ stage' = "done"
    /\ UNCHANGED <<pending, stopAt, startup, search, draft, cause>>

Next == Search \/ Finalize \/ CloseStop \/ Publish \/ (stage = "done" /\ UNCHANGED vars)

AtomicPublication ==
    IF stage # "done" THEN result = "pending" /\ fields = {} /\ prints = <<>>
    ELSE IF stopAt # "none" THEN result = "stopped" /\ cause = stopAt
    ELSE /\ result = pending /\ prints = <<"start", "step">>
         /\ fields = IF pending = "ok" THEN {"totals"} ELSE {"totals", "violation", "trace"}

StartupPreserved == result = "stopped" => prints \in {<<"start">>, <<"start", "step">>}
StopEvidence ==
    result = "stopped" =>
        /\ fields = CASE stopAt = "encoding_overflow" -> {"overflowPath"}
                       [] stopAt = "postcondition" -> {"postcondition"}
                       [] OTHER -> {}
        /\ (prints = <<"start", "step">>) <=>
            (search # <<>> /\ stopAt \in {"encoding_overflow", "table_full"})
====
