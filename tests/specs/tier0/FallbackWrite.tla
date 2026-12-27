---- MODULE FallbackWrite ----
\* Unbounded's sets of no bound, one of them a bound variable's value, which the generator
\* refuses, and a write TLC makes once,
\* at startup. TLC: 6 distinct states, 7 generated, depth 6; out.csv holds the one line 1
EXTENDS Integers, Sequences, FiniteSets, TLC, CSV
VARIABLES s, n, seen
Init == s = <<>> /\ n = 0 /\ seen = {}
Next == /\ n' \in {k \in 0..(n + 1) : k > n}
        /\ s' = Append(s, n - 2)
        /\ seen' = seen \cup {n}
TypeOK == /\ s \in Seq(Int)
          /\ n \in Nat
          /\ \E S \in {Nat} : n \in S
          /\ seen \in SUBSET Nat
          /\ seen \in SUBSET (seen \cup {n})
          /\ {t \in SUBSET seen : Cardinality(t) = 1} = {{e} : e \in seen}
          /\ \A e \in seen : -e \in Int /\ e \notin Nat \ seen
          /\ \A i \in 1..Len(s) : SubSeq(s, 1, i) \in Seq((Int \ Nat) \cup Nat)
Small == n < 6
ASSUME CSVWrite("%1$s", <<1>>, "out.csv")
====
