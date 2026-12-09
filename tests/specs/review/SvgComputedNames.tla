---- MODULE SvgComputedNames ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME SVGElemToString(SVGElem("g", [k \in {"zz" \o "1", "aa" \o "2", "id"} |-> k], <<>>, "")) = "<g id='id' zz1='zz1' aa2='aa2'></g>"
Init == x = 0
Next == UNCHANGED x
====
