---- MODULE SymQueue ----
EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2, N
VARIABLES q, x
F == (p1 :> 0) @@ (p2 :> FALSE)
Sym == Permutations({p1, p2})
Init == q = << >> /\ x = 0
Next == x < N /\ x' = x + 1 /\ UNCHANGED q
TypeOK == q \in Seq(Seq({F})) /\ x \in 0..N
====
