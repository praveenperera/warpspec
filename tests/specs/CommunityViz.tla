---- MODULE CommunityViz ----
\* SVG and Statistics, each value checked against TLC v1.8.0 with CommunityModules; run in a
\* directory of its own, since SVGSerialize writes frame_007.svg there
EXTENDS Integers, Sequences, TLC, SVG, Statistics
VARIABLE x
E1 == Circle(10, 20, 3, [fill |-> "red", stroke_width |-> "2"])
E2 == Text(5, 6, "<<a>>", <<>>)
E3 == Group(<<E1, E2>>, [id |-> "g"])
Doc == SVGDoc(E3, 0, 0, 100, 50, [style |-> "x"])
ASSUME SVGElemToString(E1) = "<circle fill='red' stroke-width='2' cx='10' cy='20' r='3'></circle>"
ASSUME SVGElemToString(E3) = "<g id='g'><circle fill='red' stroke-width='2' cx='10' cy='20' r='3'></circle><text x='5' y='6'>&lt;&lt;a&gt;&gt;</text></g>"
ASSUME SVGElemToString(SVGElem("a", [z |-> "1", b |-> "2"], [k \in {"q", "p"} |-> SVGElem("c", <<>>, <<>>, k)], ""))
         = "<a z='1' b='2'><c>p</c><c>q</c></a>"
ASSUME PrintT(SVGElemToString(Doc))
ASSUME <<NodeOfRingNetwork(100, 100, 50, 0, 6), NodeOfRingNetwork(100, 100, 50, 1, 6), NodeOfRingNetwork(100, 100, 50, 3, 6),
         NodeOfRingNetwork(100, 100, 50, 5, 7), NodeOfRingNetwork(0, 0, 10, 2, 4)>>
         = <<[x |-> 150, y |-> 100], [x |-> 125, y |-> 143], [x |-> 50, y |-> 100], [x |-> 88, y |-> 51], [x |-> -10, y |-> 0]>>
ASSUME <<PointOnLine([x |-> 0, y |-> 0], [x |-> 10, y |-> -7], 3), PointOnLine([x |-> 5, y |-> 5], [x |-> 1, y |-> 9], 2)>>
         = <<[x |-> 3, y |-> -2], [x |-> 3, y |-> 7]>>
ASSUME <<ChiSquare(<<10, 10, 10>>, <<9, 11, 10>>, "0.05"), ChiSquare(<<10, 10, 10>>, <<1, 2, 27>>, "0.05"),
         ChiSquare(<<20, 30, 50>>, <<22, 28, 60>>, "0.1"), ChiSquare(<<5, 5>>, <<9, 1>>, "0.01"),
         ChiSquare(<<5, 5>>, <<9, 1>>, "0.05"), ChiSquare(<<100, 100, 100, 100>>, <<80, 120, 95, 105>>, "0.05"),
         ChiSquare(<<100, 100, 100, 100>>, <<80, 120, 95, 105>>, "0.03")>>
         = <<TRUE, FALSE, TRUE, TRUE, FALSE, FALSE, TRUE>>
ASSUME SVGSerialize(Doc, "frame_", 7).exitValue = 0
Init == x = 0
Next == UNCHANGED x
====
