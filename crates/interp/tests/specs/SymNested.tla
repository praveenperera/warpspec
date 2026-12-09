---- MODULE SymNested ----
\* model values nested in records, functions, sequences and sets beside model-free parts,
\* under a SYMMETRY: a model-free part is its own image, a part with one is permuted
EXTENDS Naturals, Sequences, TLC
CONSTANTS A, B, C
Procs == {A, B, C}
VARIABLES r, f, q, s, n
Init == /\ r = [owner |-> A, k |-> 0, tag |-> "x", log |-> <<1, 2>>]
        /\ f = [p \in Procs |-> 0]
        /\ q = <<>>
        /\ s = {}
        /\ n = [i \in 1..2 |-> {i}]
Next == \E p \in Procs :
          /\ f[p] < 2
          /\ f' = [f EXCEPT ![p] = @ + 1]
          /\ r' = [r EXCEPT !.owner = p, !.k = (@ + 1) % 3]
          /\ q' = IF Len(q) < 2 THEN Append(q, [who |-> p, at |-> {p, A}]) ELSE Tail(q)
          /\ s' = s \cup {<<p, f[p]>>}
          /\ n' = [n EXCEPT ![1] = (@ \cup {f[p]})]
Sym == Permutations(Procs)
====
