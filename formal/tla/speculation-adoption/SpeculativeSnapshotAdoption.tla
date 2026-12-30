------------------ MODULE SpeculativeSnapshotAdoption ------------------
\* One check from its warm-cache lookup to its report. A version of the input is the set of
\* dependencies that differ from what the disk held as the check began
EXTENDS Naturals

CONSTANTS
    Compared,   \* the dependencies a manifest or source digest covers
    Unguarded,  \* the stages that open a pipe a second time
    Fault       \* "none", "interner", "effect" or "stop"

VARIABLES
    pipe, opens,            \* whether the root input is a pipe, and how often it was opened
    disk, manifest,         \* the current version, and the version a warm entry recorded
    pc, snapshot, loaded,   \* the check's stage, its source digest and what startup loaded
    probe, probed, skipped, \* the probe's stage, what it loaded and whether it skipped an effect
    names, draft, cause, report

control == <<pipe, manifest>>
side == <<probe, probed, skipped>>
answer == <<names, draft, cause, report>>
vars == <<opens, disk, pc, snapshot, loaded, control, side, answer>>

Deps == {"root", "cfg", "module", "possible", "tlctrace", "override"}
Answer == {"totals", "violation", "trace"}
Versions == {{}} \cup {{d} : d \in Deps}

Empty == [by |-> "none", input |-> {}, fields |-> {}, prints |-> {}]
Pending == [result |-> "pending", by |-> "none", input |-> {}, fields |-> {}, prints |-> {}]

Same(a, b) == a \cap Compared = b \cap Compared
MayOpen(stage) == ~pipe \/ stage \in Unguarded
Open == opens' = IF pipe THEN opens + 1 ELSE opens

\* `manifest`, `snapshot`, `loaded` and `probed` hold at most one version, none before it is read
Init ==
    /\ pipe \in BOOLEAN /\ opens = 0
    /\ disk = {} /\ manifest \in {{}} \cup {{v} : v \in Versions}
    /\ pc = "warm" /\ snapshot = {} /\ loaded = {}
    /\ probe = "idle" /\ probed = {} /\ skipped = FALSE
    /\ names = "none" /\ draft = Empty /\ cause = "none" /\ report = Pending

\* somebody edits one dependency, or creates a file that shadows a built-in module
Edit ==
    /\ pc # "done" /\ disk = {}
    /\ \E d \in Deps : disk' = {d}
    /\ UNCHANGED <<opens, pc, snapshot, loaded, control, side, answer>>

Warm ==
    /\ pc = "warm"
    /\ IF MayOpen("warm") THEN Open ELSE UNCHANGED opens
    /\ IF MayOpen("warm") /\ \E m \in manifest : Same(m, disk)
          THEN /\ draft' = [by |-> "warm", input |-> manifest, fields |-> {"totals"}, prints |-> {}]
               /\ pc' = "final"
          ELSE pc' = "snapshot" /\ UNCHANGED draft
    /\ UNCHANGED <<disk, snapshot, loaded, control, side, names, cause, report>>

\* a probe starts only beside a digest, which reads every source
Snapshot ==
    /\ pc = "snapshot" /\ pc' = "startup"
    /\ IF MayOpen("probe")
          THEN Open /\ snapshot' = {disk} /\ probe' = "starting"
          ELSE UNCHANGED <<opens, snapshot, probe>>
    /\ UNCHANGED <<disk, loaded, control, probed, skipped, answer>>

ProbeLoad ==
    /\ probe = "starting" /\ probe' = "running"
    /\ Open /\ probed' = {disk}
    /\ UNCHANGED <<disk, pc, snapshot, loaded, control, skipped, answer>>
ProbeSkip ==
    /\ probe = "running" /\ ~skipped /\ skipped' = TRUE
    /\ UNCHANGED <<opens, disk, pc, snapshot, loaded, control, probe, probed, answer>>
ProbeDone ==
    /\ probe = "running" /\ probe' = "done"
    /\ UNCHANGED <<opens, disk, pc, snapshot, loaded, control, probed, skipped, answer>>

Startup ==
    /\ pc = "startup" /\ pc' = "intern"
    /\ Open /\ loaded' = {disk}
    /\ UNCHANGED <<disk, snapshot, control, side, answer>>

\* a pipe's names come from the text startup holds. A file may be read again, which can fail
\* or find another version, and either one stops the check
Intern ==
    /\ pc = "intern"
    /\ IF MayOpen("intern") THEN Open ELSE UNCHANGED opens
    /\ \E readable \in IF MayOpen("intern") THEN BOOLEAN ELSE {TRUE} :
        LET whole == readable /\ (~MayOpen("intern") \/ disk \in loaded) IN
        /\ names' = IF whole THEN "full" ELSE IF Fault = "interner" THEN "empty" ELSE "none"
        /\ cause' = IF names' = "none" THEN "reload" ELSE "none"
        /\ pc' = IF names' = "none" THEN "close" ELSE "race"
    /\ UNCHANGED <<disk, snapshot, loaded, control, side, draft, report>>

\* the sources must still match the digest from before either run loaded them
Adopt ==
    /\ pc = "race" /\ probe = "done"
    /\ Open /\ probe' = "ended"
    /\ IF (~skipped \/ Fault = "effect") /\ \E s \in snapshot : Same(s, disk)
          THEN /\ draft' = [by |-> "probe", input |-> probed, fields |-> {"totals"},
                            prints |-> {"startup"} \cup IF skipped THEN {"probe"} ELSE {}]
               /\ pc' = "final"
          ELSE UNCHANGED <<draft, pc>>
    /\ UNCHANGED <<disk, snapshot, loaded, control, probed, skipped, names, cause, report>>

Compile ==
    /\ pc = "race" /\ pc' = "search"
    /\ probe' = IF probe = "idle" THEN "idle" ELSE "ended"
    /\ UNCHANGED <<opens, disk, snapshot, loaded, control, probed, skipped, answer>>

Search ==
    /\ pc = "search"
    /\ \E fields \in {{"totals"}, Answer} :
        draft' = [by |-> "live", input |-> loaded, fields |-> fields,
                  prints |-> {"startup", "search"}]
    /\ cause' \in {"none", "ordinary", "overflow", "table_full"}
    /\ pc' = IF cause' = "none" THEN "hook" ELSE "close"
    /\ UNCHANGED <<opens, disk, snapshot, loaded, control, side, names, report>>

\* recording a warm entry digests the sources once more
Hook ==
    /\ pc = "hook" /\ pc' = "final"
    /\ IF MayOpen("hook") THEN Open ELSE UNCHANGED opens
    /\ UNCHANGED <<disk, snapshot, loaded, control, side, answer>>

Finalize ==
    /\ pc = "final"
    /\ cause' \in {"none", "postcondition", "write"}
    /\ pc' = IF cause' = "none" THEN "publish" ELSE "close"
    /\ UNCHANGED <<opens, disk, snapshot, loaded, control, side, names, draft, report>>

Publish ==
    /\ pc = "publish" /\ pc' = "done"
    /\ report' = [result |-> "answered", by |-> draft.by, input |-> draft.input,
                  fields |-> draft.fields, prints |-> draft.prints]
    /\ UNCHANGED <<opens, disk, snapshot, loaded, control, side, names, draft, cause>>

Evidence(why) ==
    CASE why = "postcondition" -> {"postcondition"}
      [] why = "overflow" -> {"path", "progress"}
      [] OTHER -> {}
Printed(why) ==
    (IF loaded = {} THEN {} ELSE {"startup"})
        \cup IF why = "table_full" THEN {"search"} ELSE {}

\* a stop builds its own report and never edits the draft
CloseStop ==
    /\ pc = "close" /\ pc' = "done"
    /\ report' =
        [result |-> "stopped",
         by |-> IF Fault = "stop" THEN draft.by ELSE "none",
         input |-> {},
         fields |-> Evidence(cause) \cup IF Fault = "stop" THEN draft.fields ELSE {},
         prints |-> Printed(cause) \cup IF Fault = "stop" THEN draft.prints ELSE {}]
    /\ UNCHANGED <<opens, disk, snapshot, loaded, control, side, names, draft, cause>>

Next ==
    \/ Edit \/ Warm \/ Snapshot \/ ProbeLoad \/ ProbeSkip \/ ProbeDone
    \/ Startup \/ Intern \/ Adopt \/ Compile \/ Search \/ Hook \/ Finalize
    \/ Publish \/ CloseStop
    \/ pc = "done" /\ UNCHANGED vars

Answered == report.result = "answered"
Stopped == report.result = "stopped"

PipeOpenedOnce == pipe => opens <= 1

\* a warm answer is for a version the disk held during this check, and any other answer is
\* for the version startup loaded
AdoptedInputMatches ==
    Answered =>
        IF report.by = "warm" THEN report.input \subseteq {{}, disk}
        ELSE report.input = loaded

InternerComplete == Answered /\ report.by # "warm" => names = "full"

SpeculativeEffectsPrivate ==
    /\ "probe" \notin report.prints
    /\ Answered /\ report.by = "probe" => ~skipped

StopCarriesNoAnswer ==
    Stopped =>
        /\ report.by = "none" /\ report.input = {}
        /\ report.fields = Evidence(cause)
        /\ report.prints = Printed(cause)

PublishedAtOnce == (pc = "done") <=> (report # Pending)

\* each of these must fail, or the checks above would hold for want of a case
NoWarmAnswer == ~(Answered /\ report.by = "warm")
NoProbeAnswer == ~(Answered /\ report.by = "probe")
NoPipeAnswer == ~(Answered /\ pipe)
NoStopAfterAdoption == ~(Stopped /\ draft.by = "probe")
========================================================================
