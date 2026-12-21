-------------------------- MODULE GpuBfsPauseRefill --------------------------
EXTENDS Naturals, FiniteSets
CONSTANT Mutation
VARIABLES profile, bad, dead, slots, cap, phase, depth, left, right, seen,
          pos, peer, gen, snap, tableFull, frontFull, inv, lock,
          prior, owedInv, owedLock, swapOK, retryOK, ticks

\* origin/master 0960518f1, paths relative to crates
\* gpu/src/abi.rs:4-16,58-60, gpu/src/bfs.rs:150-192
Run == 0
StopDone == 1
StopPause == 2
Ok == 3
Failed == 4
Stopped == 5
Terminal == phase \in {Ok, Failed, Stopped}
Full == tableFull \/ frontFull
Failure == inv \/ lock
Input == <<profile, bad, dead>>
Device == <<depth, left, right, seen, pos, peer, gen, snap,
            tableFull, frontFull, inv, lock>>
State == <<Input, Device, slots, cap, phase, prior, owedInv, owedLock, swapOK, retryOK, ticks>>

\* gpu/src/mock.rs:815-873, with extra cases for failure timing and caps
\* 0 both grow, 1 both fixed, 2 table fixed, 3 frontier fixed,
\* 4 table refill only, 5 proactive growth, 6 frontier restart only
MaxSlots == IF profile \in {1,2} THEN 16 ELSE 64
MaxCap == IF profile \in {1,3} THEN 12 ELSE 64
Leaves == (10..29) \cup {99}
All == {0,1,2} \cup Leaves

\* cuda/src/search.rs:761-782,795-818 seed front[0] and alternate buffers
Seed ==
    /\ depth = 0 /\ left = {0} /\ right = {} /\ seen = {}
    /\ pos = 0 /\ peer = FALSE /\ gen = 0 /\ snap = 0
    /\ tableFull = FALSE /\ frontFull = FALSE /\ inv = FALSE /\ lock = FALSE
Init ==
    /\ profile \in (IF Mutation = 1 THEN {4} ELSE IF Mutation = 2 THEN {0} ELSE 0..6)
    /\ bad \in (IF Mutation = 1 THEN {10} ELSE IF Mutation = 2 THEN {0} ELSE {0,10,22,99})
    /\ dead \in (IF Mutation = 0 THEN BOOLEAN ELSE {FALSE})
    /\ slots = (IF profile \in {5,6} THEN 32 ELSE 16)
    /\ cap = (IF profile \in {4,5} THEN 48 ELSE 12)
    /\ phase = Run /\ Seed
    /\ prior = {} /\ owedInv = FALSE /\ owedLock = FALSE /\ ticks = 0
    /\ swapOK = TRUE /\ retryOK = TRUE

Even == depth % 2 = 0
Current == IF Even THEN left ELSE right
Output == IF Even THEN right ELSE left
Quota == IF depth = 0 THEN 1 ELSE IF depth = 1 THEN 2 ELSE 21
Drained == pos = Quota /\ ~peer
\* state 2 races with any emission by state 1, either deadlocking or repeating 10
Child == IF depth = 0 THEN 0 ELSE IF depth = 1 THEN pos + 1
         ELSE IF pos = 20 THEN 99 ELSE pos + 10
New(x) == ~tableFull /\ x \notin seen
Add(x) == New(x) /\ Cardinality(seen) < slots
Space == Cardinality(Output) < cap
Push(x) == IF Add(x) /\ Space THEN Output \cup {x} ELSE Output

\* cuda/cu/bfs.cuh:189-228,309-329 and metal/msl/bfs.metal:219-258
\* insertion and checking precede the bounded store, deadlock survives a full table
Emit(other, x) ==
    /\ phase = Run /\ depth < 3
    /\ IF other THEN peer /\ 2 \in Current /\ (IF Mutation = 0 THEN TRUE ELSE pos = Quota)
       ELSE pos < Quota /\ (IF depth = 2 THEN 1 ELSE 0) \in Current
    /\ pos' = IF other THEN pos ELSE pos + 1
    /\ peer' = (peer /\ ~other)
    /\ gen' = IF depth = 0 \/ (other /\ dead) THEN gen ELSE gen + 1
    /\ lock' = (lock \/ (other /\ dead))
    /\ IF other /\ dead
       THEN UNCHANGED <<seen, inv, tableFull, frontFull, left, right>>
       ELSE /\ seen' = IF Add(x) THEN seen \cup {x} ELSE seen
            /\ inv' = (inv \/ (Add(x) /\ bad # 0 /\ x = bad))
            /\ tableFull' = (tableFull \/ (New(x) /\ Cardinality(seen) = slots))
            /\ frontFull' = (frontFull \/ (Add(x) /\ ~Space))
            /\ left' = IF Even THEN left ELSE Push(x)
            /\ right' = IF Even THEN Push(x) ELSE right
    /\ UNCHANGED <<slots, cap, phase, depth, snap>>

\* each leaf emits only itself, so all probes hit
DrainLeaves ==
    /\ phase = Run /\ depth = 3 /\ pos = 0
    /\ pos' = Cardinality(Current) /\ gen' = gen + Cardinality(Current)
    /\ UNCHANGED <<slots, cap, phase, depth, left, right, seen, peer, snap,
                   tableFull, frontFull, inv, lock>>

\* gpu/src/bfs.rs:32-75, cuda/cu/bfs.cuh:332-354, metal/msl/bfs.metal:414-435
GrowTable == slots < MaxSlots /\ Cardinality(seen) >= slots \div 2
GrowFront(n) == cap < MaxCap /\ n >= cap \div 4
Step ==
    /\ phase = Run /\ Drained
    /\ IF Full \/ Failure \/ Output = {}
       THEN /\ phase' = StopDone /\ UNCHANGED Device
       ELSE /\ phase' = IF GrowTable \/ GrowFront(Cardinality(Output)) THEN StopPause ELSE Run
            /\ depth' = depth + 1 /\ snap' = gen
            /\ pos' = 0 /\ peer' = (depth = 1)
            /\ left' = IF Even THEN {} ELSE left
            /\ right' = IF Even THEN right ELSE {}
            /\ UNCHANGED <<seen, gen, tableFull, frontFull, inv, lock>>
    /\ UNCHANGED <<slots, cap>>

\* gpu/src/bfs.rs:686-724, cuda/src/search.rs:859-905 preserve the active buffer
Larger(n, limit) == IF 4 * n < limit THEN 4 * n ELSE limit
Grow ==
    /\ phase = StopPause
    /\ slots' = IF GrowTable THEN Larger(slots, MaxSlots) ELSE slots
    /\ cap' = IF GrowFront(Cardinality(Current)) THEN Larger(cap, MaxCap) ELSE cap
    /\ phase' = Run /\ UNCHANGED Device

\* gpu/src/bfs.rs:725-785, cuda/src/search.rs:907-919 reset counts only
\* for refill, preserve the partial output, the table and all other error bits
RetryTable == tableFull /\ ~frontFull /\ slots < MaxSlots
RetryFront == frontFull /\ cap < MaxCap
Refill ==
    /\ phase = StopDone /\ RetryTable
    /\ slots' = Larger(slots, MaxSlots) /\ phase' = Run
    /\ pos' = 0 /\ peer' = (depth = 2) /\ gen' = snap /\ tableFull' = FALSE
    /\ inv' = IF Mutation = 1 THEN FALSE ELSE inv
    /\ UNCHANGED <<cap, depth, left, right, seen, snap, frontFull, lock>>
Restart ==
    /\ phase = StopDone /\ RetryFront /\ Mutation # 2
    /\ cap' = Larger(cap, MaxCap) /\ phase' = Run
    /\ depth' = 0 /\ left' = {0} /\ right' = {} /\ seen' = {}
    /\ pos' = 0 /\ peer' = FALSE /\ gen' = 0 /\ snap' = 0
    /\ tableFull' = FALSE /\ frontFull' = FALSE /\ inv' = FALSE /\ lock' = FALSE
    /\ UNCHANGED slots

\* gpu/src/lib.rs:165-189 and gpu/src/bfs.rs:256-295,786-800
Decide ==
    /\ phase = StopDone /\ ~RetryTable /\ (~RetryFront \/ Mutation = 2)
    /\ phase' = IF Mutation = 2 THEN Ok ELSE IF Full THEN Stopped
                ELSE IF Failure THEN Failed ELSE Ok
    /\ UNCHANGED <<slots, cap, Device>>

Next ==
    \/ /\ ~Terminal
       /\ (Emit(FALSE, Child) \/ Emit(TRUE, 10) \/ DrainLeaves \/ Step
           \/ Grow \/ Refill \/ Restart \/ Decide)
       /\ prior' = IF phase = StopDone /\ RetryFront /\ phase' = Run THEN {} ELSE seen
       /\ owedInv' = (owedInv \/ inv)
       /\ owedLock' = (owedLock \/ lock)
       /\ swapOK' = (depth' > depth => Drained /\ ~Full /\ ~Failure /\ Output # {}
                     /\ Current' = Output /\ snap' = gen /\ depth' = depth + 1)
       /\ retryOK' =
            (IF phase # StopDone THEN TRUE
             ELSE IF frontFull /\ cap < MaxCap
                  THEN phase' = Run /\ depth' = 0 /\ cap' > cap /\ seen' = {}
             ELSE IF tableFull /\ ~frontFull /\ slots < MaxSlots
                  THEN phase' = Run /\ depth' = depth /\ slots' > slots
                       /\ gen' = snap /\ pos' = 0 /\ seen' = seen /\ Output' = Output
             ELSE phase' \in {Ok, Failed, Stopped})
       /\ ticks' = ticks + 1 /\ UNCHANGED Input
    \/ /\ Terminal /\ UNCHANGED State

\* independent graph and accounting checks at every boundary
Expected == IF depth < 2 THEN {0} ELSE IF depth = 2 THEN {1,2} ELSE Leaves
ThroughLevel == IF depth = 0 THEN {} ELSE IF depth = 1 THEN {0}
                ELSE IF depth = 2 THEN {0,1,2} ELSE All
ExpectedCount == IF dead THEN 23 ELSE 24
LevelCompletionSoundness ==
    /\ swapOK /\ prior \subseteq seen /\ Current = Expected
    /\ ThroughLevel \subseteq seen /\ Output \subseteq seen
    /\ (~frontFull => seen = ThroughLevel \cup Output)
    /\ (phase = StopPause => ~Full /\ ~Failure /\ pos = 0)
    /\ (depth = 3 => ~dead /\ bad = 0 /\ snap = 24)
    /\ (phase = StopDone => Drained)
NoSilentDropOnOverflow ==
    /\ retryOK /\ slots <= MaxSlots /\ cap <= MaxCap
    /\ Cardinality(seen) <= slots /\ Cardinality(Output) <= cap
    /\ (Terminal /\ Full => phase = Stopped)
    /\ (Terminal => (phase = Stopped) = (profile \in {1,2,3}))
    /\ (phase = Stopped => tableFull /\ (frontFull = (profile # 2)))
    /\ (phase = Stopped => (frontFull /\ cap = MaxCap)
                            \/ (~frontFull /\ tableFull /\ slots = MaxSlots))
    /\ (phase = Ok => depth = 3 /\ Drained /\ seen = All /\ gen = 45 /\ Output = {})
FailureNotMaskedByPauseOrOverflow ==
    /\ (bad # 0 /\ bad \in seen => inv)
    /\ (depth = 2 /\ ~peer /\ dead => lock)
    /\ (Terminal => (owedInv => inv) /\ (owedLock => lock))
    /\ (phase = Ok => ~Failure /\ ~dead /\ bad = 0)
    /\ (phase = Failed => depth = 2 /\ seen = All /\ gen = ExpectedCount
                         /\ Failure /\ inv = (bad # 0) /\ lock = dead)
Termination == ticks <= 90
=============================================================================
