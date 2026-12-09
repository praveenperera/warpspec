---- MODULE Unbounded ----
\* Sets the compiled model cannot enumerate or bound: membership in Seq(S), Int, Nat and
\* SUBSET of a variable, a set TLC builds while it checks, and a counter with no bound but
\* the CONSTRAINT. TLC: 6 distinct states, 7 generated, depth 6
EXTENDS Integers, Sequences, FiniteSets
VARIABLES s, n, seen
Init == s = <<>> /\ n = 0 /\ seen = {}
Next == /\ n' \in {k \in 0..(n + 1) : k > n}
        /\ s' = Append(s, n - 2)
        /\ seen' = seen \cup {n}
TypeOK == /\ s \in Seq(Int)
          /\ n \in Nat
          /\ seen \in SUBSET Nat
          /\ seen \in SUBSET (seen \cup {n})
          /\ {t \in SUBSET seen : Cardinality(t) = 1} = {{e} : e \in seen}
          /\ \A e \in seen : -e \in Int /\ e \notin Nat \ seen
          /\ \A i \in 1..Len(s) : SubSeq(s, 1, i) \in Seq((Int \ Nat) \cup Nat)
Small == n < 6
====
