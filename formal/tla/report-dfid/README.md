# Stopped reports and depth-first iterative deepening

[ReportStopFinalization](ReportStopFinalization.tla) keeps the search answer
private until the final checks succeed. A stop keeps the startup print.
A full table can also retain search prints. An encoding overflow can retain
the path to the overflow and any search prints. A postcondition refusal
retains the postcondition report. A false postcondition is a check result
and is outside this refusal case.

The model follows the separate answer and stop paths in
[report.rs](../../../src/report.rs) and [stop.rs](../../../src/report/stop.rs).
It checks the publication rule for a failed flush or trace write without
performing file operations. It omits partial progress counters and models
a visible overflow path with a separate field to distinguish it from an
answer trace.

[DfidOrdering](DfidOrdering.tla) follows the [host traversal](../../../crates/host/src/dfid.rs)
on a six-state graph. Depth counts states, starting at one for the root.
The root generates states 2, 3 and 4 in one action. State 2 generates
5 and 6. All leaves return to the root. A failure at 3 takes precedence
over a failure at 5, even though the search visits branch 2 first.
The action that reaches 3 counts all three successors as generated.
Only 2 and 3 join the root in the set of distinct states before the stop.

The model tries bounds from one to five. A round that discovers new states
at the bound gives a bounded result. Only a round with no discoveries
establishes completion. The model checks invariant failures and counts
in a fixed order. It omits deadlocks, evaluation errors and replay.

## Reproduce the checks

Run these commands from the repository root. Choose the model and
configuration from the table. Both checkers return 0 for a pass and 12
for an invariant violation. The table counts states of the protocol
model. For each fault, the depth is also the shortest trace length.

```sh
dir=formal/tla/report-dfid
model=ReportStopFinalization
config=ReportStopFinalization
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```

| Model | Configuration | Pass or failed invariant | Generated | Distinct | Depth |
| --- | --- | --- | ---: | ---: | ---: |
| ReportStopFinalization | ReportStopFinalization | Pass | 84 | 65 | 6 |
| ReportStopFinalization | LeakFinalizerAnswer | StopEvidence | 6 | 6 | 6 |
| ReportStopFinalization | DropStartupPrints | StartupPreserved | 5 | 5 | 5 |
| DfidOrdering | DfidOrdering | Pass | 245 | 220 | 36 |
| DfidOrdering | AcceptTruncatedFrontier | Exhaustion | 8 | 8 | 8 |
| DfidOrdering | DeeperFailureFirst | ShallowestFirst | 14 | 14 | 14 |
