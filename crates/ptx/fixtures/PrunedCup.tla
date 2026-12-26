---- MODULE PrunedCup ----
\* A union with a lazy intersection that TLC would fail to list, in either operand order: TLC
\* keeps SetCupValue and its SetCapValue operand lazy, and CONSTRAINT prunes both successors
\* before their fingerprints force them, so only the third action's successor is kept.
\* In the compiled GPU version, Left and Right trap with Trap(MixedKinds) and NO_SITE so the
\* host hands off to the interpreter rather than emulating TLC's lazy-set heap history, while
\* Kept still emits x = 2.
EXTENDS Integers
VARIABLES x, y

Lazy == (SUBSET {0}) \cap ({0} \X {0})
Init == x = 0 /\ y = {}
Left == x = 0 /\ x' = 1 /\ y' = Lazy \cup {}
Right == x = 0 /\ x' = 1 /\ y' = {} \cup Lazy
Kept == x = 0 /\ x' = 2 /\ y' = {}
Next == Left \/ Right \/ Kept

Keep == x # 1
====
