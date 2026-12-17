---- MODULE R ----
EXTENDS Naturals, TLC, SVG, SequencesExt
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 1
Frame == [x |-> x, ok |-> SVGSerialize(Group(<<SVGElem("g", [a |-> ToString(x)], <<>>, "")>>, <<>>), "frame", 98 + TLCGet("level")).exitValue]
====
