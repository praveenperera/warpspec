---- MODULE CommunityCBOR ----
\* CBOR's encoding, decoding and files, each value checked against TLC v1.8.0 with
\* CommunityModules; run in a directory of its own, since CBORSerialize writes out.cbor there
EXTENDS Integers, Sequences, TLC, CBOR
CONSTANTS m, n
VARIABLE x
V == [a |-> <<1, "é", {m, n}>>, b |-> (2 :> TRUE @@ 5 :> {}), c |-> -300]
ASSUME ToCBOR(V) = <<163, 97, 97, 131, 1, 98, 195, 169, 217, 1, 2, 130, 216, 39, 97, 109, 216, 39, 97, 110,
                     97, 98, 217, 128, 232, 130, 130, 2, 245, 130, 5, 217, 1, 2, 128, 97, 99, 57, 1, 43>>
ASSUME FromCBOR(ToCBOR(V)) = V
ASSUME FromCBOR([i \in 1 .. 3 |-> CASE i = 1 -> 130 [] OTHER -> i]) = <<2, 3>>
ASSUME ToCBOR(<<100, 200, 300>>) = <<131, 24, 100, 24, 200, 25, 1, 44>>
ASSUME ToCBOR(SUBSET {1, 2}) = <<217, 1, 2, 132, 217, 1, 2, 128, 217, 1, 2, 129, 1, 217, 1, 2, 129, 2, 217, 1, 2, 130, 1, 2>>
ASSUME CBORSerialize("out.cbor", V)
ASSUME CBORDeserialize("out.cbor") = V
Init == x = 0
Next == UNCHANGED x
====
