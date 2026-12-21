---- MODULE GpuInitEvidenceFallback ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT Fault
VARIABLES sample, forced, stage, seen, kept, first, result, count
vars == <<sample, forced, stage, seen, kept, first, result, count>>

\* Each occurrence carries a key, a keep flag and an invariant code.
Streams == << <<>>,
              << <<1,FALSE,0>> >>,
              << <<1,TRUE,0>>, <<1,TRUE,0>> >>,
              << <<1,TRUE,0>>, <<2,FALSE,0>>, <<1,TRUE,0>> >>,
              << <<1,FALSE,2>>, <<2,TRUE,1>> >>,
              << <<1,FALSE,2>> >>,
              << <<1,TRUE,0>> >> >>
Stream == Streams[sample]
Generated == IF sample = 7 THEN 0 ELSE Len(Stream)
ExpectedFirst == IF sample \in {5,6} THEN 2 ELSE 0
Omitted == sample \in {2,4,5,6}

Init ==
    /\ sample \in (CASE Fault = "damage" -> {2}
                     [] Fault = "count" -> {4}
                     [] Fault = "minimum" -> {5}
                     [] OTHER -> 1..7)
    /\ forced \in (IF Fault = "none" THEN BOOLEAN ELSE {FALSE})
    /\ stage = 1 /\ seen = {} /\ kept = 0 /\ first = 0
    /\ result = "pending" /\ count = 0

Read ==
    /\ stage <= Len(Stream)
    /\ LET item == Stream[stage]
           code == item[3]
       IN /\ seen' = IF item[2] THEN seen \cup {item[1]} ELSE seen
          /\ kept' = IF item[2] THEN kept + 1 ELSE kept
          /\ first' = IF code # 0 /\ (first = 0 \/ (Fault = "minimum" /\ code < first))
                      THEN code ELSE first
    /\ stage' = stage + 1
    /\ UNCHANGED <<sample, forced, result, count>>

Settle ==
    /\ stage = Len(Stream) + 1
    /\ result' = CASE kept > Generated -> "fault"
                   [] kept = Generated -> "gpu"
                   [] OTHER -> IF Fault = "damage" THEN "fault"
                               ELSE IF forced THEN "unsupported" ELSE "cpu"
    /\ count' = IF result' \in {"gpu","cpu"}
                THEN IF Fault = "count" THEN kept ELSE Generated
                ELSE 0
    /\ stage' = stage + 1
    /\ UNCHANGED <<sample, forced, seen, kept, first>>

Done == stage = Len(Stream) + 2
Next == Read \/ Settle \/ (Done /\ UNCHANGED vars)

Dispatch == Done => result = IF sample = 7 THEN "fault"
                             ELSE IF Omitted THEN IF forced THEN "unsupported" ELSE "cpu"
                             ELSE "gpu"
Counts == Done => /\ count = (IF result \in {"cpu","gpu"} THEN Len(Stream) ELSE 0)
                  /\ Cardinality(seen) = (IF sample \in {1,2,6} THEN 0 ELSE 1)
FirstFailure == Done => first = ExpectedFirst
====
