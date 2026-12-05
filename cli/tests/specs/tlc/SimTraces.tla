---- MODULE SimTraces ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet("config").traces
Next == UNCHANGED x
Post == PrintT(<<"traces", TLCGet("config").traces>>)
\* TLC reports -simulate num times the workers as a Java int, the long product cut to 32 bits
====
