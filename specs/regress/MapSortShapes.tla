--------------------------- MODULE MapSortShapes ----------------------------
\* TLC sorts a function's domain before it keeps the state: a record taking a tuple as a
\* record stops it whatever their sizes, while the tuple taking the record first finds
\* them of two sizes, so which way the sort compares them decides, which the JIT does not
\* know; tuples of two lengths sort apart either way
EXTENDS Integers
VARIABLE f
Init == \/ f = [k \in {[a |-> 0]} |-> 0]
        \/ f = [k \in {<<1>>} |-> 0]
InitTuple == \/ f = [k \in {<<1>>} |-> 0]
             \/ f = [k \in {<<2>>} |-> 0]
Next == f' = [k \in DOMAIN f \cup {<<1, 2>>} |-> 0]
=============================================================================
