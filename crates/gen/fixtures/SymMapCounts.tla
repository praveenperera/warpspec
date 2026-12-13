---------------------------- MODULE SymMapCounts ----------------------------
\* a bag keyed by symmetric model values: SYMMETRY moves each key's domain bit and count to
\* its image's
EXTENDS Integers, Bags, TLC
CONSTANT P
VARIABLE net
Init == net \in {SetToBag({p}) : p \in P}
Next == \E p \in P : net' = (p :> ((CopiesIn(p, net) % 2) + 1)) @@ net
Inv == /\ BagToSet(net) /= {}
       /\ \A p \in DOMAIN net : net[p] \in 1..2
Perms == Permutations(P)
=============================================================================
