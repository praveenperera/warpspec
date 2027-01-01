-------------------------- MODULE ProbeOwnership --------------------------
\* One check, the live run that may own it and two speculative probes that race it. A probe has
\* a ledger from a gate and no right to cause an effect. Its answer is adopted whole, or the
\* probe is discarded whole
EXTENDS Naturals, FiniteSets

CONSTANTS
    SpecEffects,    \* the effects evaluating this spec causes, any of them
    Fault           \* "none", "owned", "denied", "leak", "input", "gate" or "cache"

VARIABLES effects, owner, owners, startup, caused, disk, probe, answer, cached

vars == <<effects, owner, owners, startup, caused, disk, probe, answer, cached>>

Probes == {1, 2}
Before == [stage |-> "idle", gate |-> 0, input |-> 0, left |-> {}, ledger |-> "clean"]

\* probe 2 may hold a ledger that another check's gate issued
Init ==
    /\ effects \in SUBSET SpecEffects
    /\ owner = "none" /\ owners = 0 /\ startup = "pending" /\ caused = [e \in SpecEffects |-> 0]
    /\ disk = 1 /\ probe = [p \in Probes |-> Before] /\ answer = "none" /\ cached = {}

\* the input both runs read: text, configuration, missing files and the draw position
Edit ==
    /\ disk = 1 /\ startup = "pending" /\ disk' = 2
    /\ UNCHANGED <<effects, owner, owners, startup, caused, probe, answer, cached>>

Start(p) ==
    /\ probe[p].stage = "idle" /\ owner = "none"
    /\ \E gate \in IF p = 2 THEN {1, 2} ELSE {1} :
        probe' = [probe EXCEPT ![p] = [stage |-> "running", gate |-> gate, input |-> disk,
                                       left |-> effects, ledger |-> "clean"]]
    /\ UNCHANGED <<effects, owner, owners, startup, caused, disk, answer, cached>>

\* an effect is skipped and counted, or denied. Evaluation may catch a denial and go on to
\* return a value, which one fault takes for a clean run. Another lets the effect happen
Reach(p, e) ==
    /\ probe[p].stage = "running" /\ e \in probe[p].left
    /\ probe' = [probe EXCEPT ![p].left = @ \ {e},
                              ![p].ledger = IF Fault = "denied" /\ e = "process" THEN @ ELSE "spoiled"]
    /\ caused' = IF Fault = "leak" THEN [caused EXCEPT ![e] = @ + 1] ELSE caused
    /\ UNCHANGED <<effects, owner, owners, startup, disk, answer, cached>>
Finish(p) ==
    /\ probe[p].stage = "running" /\ probe[p].left = {}
    /\ probe' = [probe EXCEPT ![p].stage = "done"]
    /\ UNCHANGED <<effects, owner, owners, startup, caused, disk, answer, cached>>

\* the run that takes the check reads the input and evaluates startup itself
Load ==
    /\ startup = "pending" /\ startup' = "loaded"
    /\ UNCHANGED <<effects, owner, owners, caused, disk, probe, answer, cached>>
Discard(q) == [q EXCEPT !.stage = IF @ \in {"idle", "done"} THEN @ ELSE "cancelled"]
TakeLive ==
    /\ startup = "loaded" /\ owner = "none"
    /\ owner' = "live" /\ owners' = owners + 1
    /\ probe' = [p \in Probes |-> Discard(probe[p])]
    /\ UNCHANGED <<effects, startup, caused, disk, answer, cached>>
Cause(e) ==
    /\ owner = "live" /\ answer = "none" /\ e \in effects /\ caused[e] = 0
    /\ caused' = [caused EXCEPT ![e] = 1]
    /\ UNCHANGED <<effects, owner, owners, startup, disk, probe, answer, cached>>
EndLive ==
    /\ owner = "live" /\ answer = "none" /\ \A e \in effects : caused[e] = 1
    /\ answer' = "live" /\ cached' = cached \cup {"live"}
    /\ UNCHANGED <<effects, owner, owners, startup, caused, disk, probe>>

Clean(q) == q.ledger = "clean"
OwnGate(q) == q.gate = 1 \/ Fault = "gate"
SameInput(q) == q.input = disk \/ Fault = "input"
Adopt(p) ==
    /\ startup = "loaded" /\ probe[p].stage = "done" /\ answer = "none"
    /\ owner = "none" \/ Fault = "owned"
    /\ Clean(probe[p]) /\ OwnGate(probe[p]) /\ SameInput(probe[p])
    /\ owner' = "probe" /\ owners' = owners + 1 /\ answer' = "probe"
    /\ cached' = cached \cup {"probe"}
    /\ probe' = [[q \in Probes |-> Discard(probe[q])] EXCEPT ![p].stage = "adopted"]
    /\ UNCHANGED <<effects, startup, caused, disk>>

\* a discarded probe leaves nothing. The fault keeps a cache entry it wrote on the way
Leave(p) ==
    /\ Fault = "cache" /\ probe[p].stage = "cancelled" /\ "probe" \notin cached
    /\ cached' = cached \cup {"probe"}
    /\ UNCHANGED <<effects, owner, owners, startup, caused, disk, probe, answer>>

Next ==
    \/ Edit \/ Load \/ TakeLive \/ EndLive
    \/ \E e \in SpecEffects : Cause(e)
    \/ \E p \in Probes : Start(p) \/ Finish(p) \/ Adopt(p) \/ Leave(p)
    \/ \E p \in Probes, e \in SpecEffects : Reach(p, e)
    \/ answer # "none" /\ UNCHANGED vars

Adopted == {p \in Probes : probe[p].stage = "adopted"}

\* a check has one owner for its whole life, a live run or one adopted probe
OneOwner == owners <= 1 /\ Cardinality(Adopted) <= 1
\* an adopted run reached no effect. Otherwise the check would lose one it must cause
NothingLost == answer # "none" => \A e \in effects : caused[e] = 1
\* an effect happens once, and only because the live run caused it
CausedOnce == \A e \in SpecEffects : caused[e] <= 1 /\ (caused[e] = 1 => owner = "live")
\* the adopted answer is for the input the check loaded, under the check's own gate
AdoptedInput == \A p \in Adopted : probe[p].input = disk
AdoptedGate == \A p \in Adopted : probe[p].gate = 1
\* only the run that owns the check publishes a cache entry
OwnerPublishes == "probe" \in cached => Adopted # {}

\* this must fail, or adoption never happened
NeverAdopted == Adopted = {}
===========================================================================
