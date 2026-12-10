---- MODULE OverflowText ----
\* AssertError compares the text of TLC's error, which names the operation that left
\* TLC's 32-bit integers
EXTENDS Integers, Bags, TLCExt
VARIABLE x
ASSUME AssertError("Overflow when computing 2147483647+1", 2147483647 + 1)
ASSUME AssertError("Overflow when computing 65536*65536", 65536 * 65536)
ASSUME AssertError("Overflow when computing 2147483647+2147483647",
                   BagCardinality([u \in {1, 2} |-> 2147483647]) > 2147483647)
Init == x = 0
Next == x' = x
====
