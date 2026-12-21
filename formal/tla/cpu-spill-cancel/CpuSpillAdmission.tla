----------------------- MODULE CpuSpillAdmission -----------------------
EXTENDS Naturals, FiniteSets
CONSTANT Fault
VARIABLES todo, ready, ram, disk, flushing, frontier, failure, result
State == <<todo, ready, ram, disk, flushing, frontier, failure, result>>

\* each worker submits key 1 first, then its own distinct key
Key(r) == IF r <= 2 THEN 1 ELSE r - 1
Keys(rs) == {Key(r) : r \in rs}
Visible == ram \cup (UNION disk)
Init ==
    /\ todo = {1,2,3,4} /\ ready = {}
    /\ ram = {} /\ disk = {} /\ flushing = FALSE
    /\ frontier = {} /\ failure = "none" /\ result = "running"

\* a read can discard a hit, but two misses can race for the same key
Submit(r) ==
    /\ r \in todo
    /\ (r <= 2 \/ (r - 2 \notin todo \cup ready))
    /\ todo' = todo \ {r} /\ ready' = IF Key(r) \in Visible THEN ready ELSE ready \cup {r}
    /\ UNCHANGED <<ram, disk, flushing, frontier, failure, result>>

\* one owner checks both tiers before consuming a frontier slot
Admit(r) ==
    /\ ~flushing /\ r \in ready
    /\ ready' = ready \ {r}
    /\ UNCHANGED <<todo, disk, flushing, failure, result>>
    /\ IF Key(r) \in Visible
          THEN UNCHANGED <<ram, frontier>>
          ELSE /\ ram = {}
               /\ ram' = {Key(r)} /\ frontier' = frontier \cup {r}

\* a full bucket can spill or stop if spill is unavailable
NeedRoom == ~flushing /\ ram # {} /\ ~(Keys(ready) \subseteq Visible)
StartFlush ==
    /\ NeedRoom /\ flushing' = TRUE
    /\ ram' = IF Fault = "clear" THEN {} ELSE ram
    /\ UNCHANGED <<todo, ready, disk, frontier, failure, result>>
Publish ==
    /\ flushing /\ flushing' = FALSE
    /\ disk' = disk \cup {ram} /\ ram' = {}
    /\ UNCHANGED <<todo, ready, frontier, failure, result>>
Fail ==
    /\ (NeedRoom \/ flushing)
    /\ failure' = IF flushing THEN "io" ELSE "full"
    /\ result' = IF flushing /\ Fault = "ignore" THEN "running" ELSE "stopped"
    /\ flushing' = FALSE
    /\ UNCHANGED <<todo, ready, ram, disk, frontier>>
Finish ==
    /\ todo = {} /\ ready = {} /\ ~flushing
    /\ result' = "ok"
    /\ UNCHANGED <<todo, ready, ram, disk, flushing, frontier, failure>>

Next ==
    IF result # "running" THEN UNCHANGED State
    ELSE \/ \E r \in todo : Submit(r)
         \/ \E r \in ready : Admit(r)
         \/ StartFlush \/ Publish \/ Fail \/ Finish

Retained == Keys(frontier) \subseteq Visible
Unique == Cardinality(frontier) = Cardinality(Keys(frontier))
FailClosed == failure # "none" => result # "ok"
Complete == result = "ok" => Keys(frontier) = {1,2,3}
========================================================================
