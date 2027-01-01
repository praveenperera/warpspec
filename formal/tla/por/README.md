# Ample-set breadth-first search

WarpSpec does not reduce partial orders, so no code uses this yet. The model
records the conditions that a reduction would have to check.

[AmpleBfs](AmpleBfs.tla) runs full and reduced BFS from the same initial state. The baseline
covers both choices of preferred process, both reset and guard settings, and
all 16 sets of bad states on two bits. It compares violation reachability
after both frontiers drain. Counts and shortest witnesses can differ.

C0 preserves dead ends. For a proper singleton, C1 checks mutual preservation
of enabledness and the commutation diamond everywhere. C2 preserves the
safety predicate across every step of the preferred process. C3 rejects a
successor already discovered, including the current layer. Each reduced edge
then increases BFS depth, so every cycle contains a full expansion.

Each fault selects a baseline case where taking process 1 first misses a
violation at `<<0, 1>>`. Without C1 it disables process 2. Without C2 it
changes which states count as bad. Without C3 it toggles forever in the
reduced graph while BFS stops at the already visited start.

| Configuration | Result | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| AmpleBfs | Pass | 644 | 516 | 5 |
| DropC1Independence | SafetyReachability | 4 | 4 | 4 |
| DropC2Invisibility | SafetyReachability | 4 | 4 | 4 |
| DropC3CycleClosing | SafetyReachability | 4 | 4 | 4 |

The model has two processes, four states and no fairness or temporal
properties. No fault breaks `C0` or `OnlyReachable`.

Run from the repository root with any configuration above. The baseline exits
with 0 and each fault exits with 12.

```sh
dir=formal/tla/por
model=AmpleBfs
config=$model
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```
