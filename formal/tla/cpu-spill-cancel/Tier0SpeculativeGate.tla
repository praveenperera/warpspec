---------------------- MODULE Tier0SpeculativeGate ----------------------
VARIABLES probe, main, skipped, leaked, startup, answer
State == <<probe, main, skipped, leaked, startup, answer>>
CONSTANT Fault

Init ==
    /\ probe = "running" /\ main = "preparing"
    /\ skipped = {} /\ leaked = FALSE /\ startup = FALSE /\ answer = "none"

Attempt(e) ==
    /\ probe = "running" /\ e \notin skipped
    /\ skipped' = skipped \cup {e}
    /\ leaked' = (leaked \/ (Fault = "leak" /\ e = "print"))
    /\ UNCHANGED <<probe, main, startup, answer>>
Complete ==
    /\ probe = "running" /\ probe' = "done"
    /\ UNCHANGED <<main, skipped, leaked, startup, answer>>
Ready ==
    /\ main = "preparing" /\ main' = "ready"
    /\ UNCHANGED <<probe, skipped, leaked, startup, answer>>

\* only a completed private answer can win before live startup
Select ==
    /\ main = "ready"
    /\ IF probe = "done" /\ (skipped = {} \/ Fault = "reuse")
          THEN /\ answer' = "probe" /\ main' = "finished"
               /\ UNCHANGED <<probe, startup>>
          ELSE /\ main' = "live" /\ startup' = TRUE
               /\ probe' = IF probe = "running" THEN "cancelled" ELSE probe
               /\ UNCHANGED answer
    /\ UNCHANGED <<skipped, leaked>>
EndLive ==
    /\ main = "live" /\ main' \in {"finished", "stopped"}
    /\ answer' = IF main' = "finished" THEN "live" ELSE "none"
    /\ UNCHANGED <<probe, skipped, leaked, startup>>

Next ==
    \/ \E e \in {"print", "write", "draw"} : Attempt(e)
    \/ Complete \/ Ready \/ Select \/ EndLive
    \/ /\ main \in {"finished", "stopped"} /\ UNCHANGED State

Private == ~leaked
CleanReuse == answer = "probe" => skipped = {}
NoPartial == /\ (answer = "probe" => probe = "done")
             /\ (answer # "none" => main = "finished")
KeepStartup == (main \in {"live", "stopped"} \/ answer = "live") => startup
========================================================================
