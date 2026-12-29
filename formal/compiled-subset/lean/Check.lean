import Layout

open WarpSpec.Compiled

#print axioms IntPolicy.checked_exact
#print axioms IntPolicy.checked_out_of_range
#print axioms IntPolicy.add_exact
#print axioms IntPolicy.sub_exact
#print axioms IntPolicy.neg_exact
#print axioms IntPolicy.mul_exact
#print axioms IntPolicy.div_exact
#print axioms IntPolicy.mod_exact
#print axioms IntPolicy.div_mod_laws
#print axioms tlcCmp_irrefl
#print axioms tlcCmp_trans
#print axioms tlcCmp_asymm
#print axioms join_lt
#print axioms split_join
#print axioms pack_decode_in_range
#print axioms pack_decode_fork_overflow
#print axioms pack_decode_disabled
#print axioms multiply_copies_exact_or_sentinel
#print axioms pruned_codes_disjoint
#print axioms sentinels_disjoint
#print axioms pos_read_write_same
#print axioms pos_non_overlapping_frame
#print axioms layout_checked_implies_disjoint
#print axioms layout_encode_decode_roundtrip
#print axioms layout_fits_fail_closed
#print axioms layout_width_overflow
#print axioms layout_canonical_unique
#print axioms sparse_keypart_inverse
#print axioms sparse_keypart_order_iso
#print axioms sparse_scalar_order_iso
#print axioms placement_geometry
#print axioms repetitions_disjoint
#print axioms run_compression_equiv
#print axioms seek_product_enumeration
#print axioms seek_product_domain
#print axioms seek_product_bijection
#print axioms full_width_digit
#print axioms KeyPart.codec
#print axioms Ty.atom

private def check [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label} expected {repr expected}, got {repr actual}")

private def rustConstants (file : String) : IO (List String) := do
  let contents ← IO.FS.readFile ("../../../crates/abi/src/" ++ file)
  return (contents.splitOn "\n").filterMap fun line =>
    let l := (line.dropPrefix "pub ").copy
    if l.startsWith "const " then some (l.dropPrefix "const ").copy else none

private def checkAbi : IO Unit := do
  let packed ← rustConstants "packed.rs"
  let vectors : List (String × Nat × Nat) := [
    ("OUTCOME_MASK: u32 = 3", OUTCOME_MASK, 3),
    ("COUNT_SHIFT: u32 = 2", COUNT_SHIFT, 2),
    ("BUILT: u32 = 0", BUILT, 0),
    ("CONSTRAINED: u32 = 1", CONSTRAINED, 1),
    ("DISABLED: u32 = 2", DISABLED, 2),
    ("OVERFLOW: u32 = 3", OVERFLOW, 3),
    ("MULT_MAX: u32 = 0x3fff_ffff", MULT_MAX, 0x3fffffff),
    ("MULT_MAX_I64: i64 = MULT_MAX as i64", MULT_MAX_I64.toNat, 1073741823),
    ("MULT_CAP_I64: i64 = MULT_MAX_I64 + 1", MULT_CAP_I64.toNat, 1073741824),
    ("NO_SITE: u64 = u64::MAX", NO_SITE.toNat, 0xffffffffffffffff),
    ("TRUNCATED_SITE: u64 = u64::MAX - 1", TRUNCATED_SITE.toNat, 0xfffffffffffffffe),
    ("FORK_SITE: u64 = u64::MAX - 2", FORK_SITE.toNat, 0xfffffffffffffffd),
    ("INCOMPLETE_SITE: u64 = u64::MAX - 3", INCOMPLETE_SITE.toNat, 0xfffffffffffffffc),
    ("COMPOSED_SITE: u64 = u64::MAX - 4", COMPOSED_SITE.toNat, 0xfffffffffffffffb),
    ("GENERATED_SITE: u64 = u64::MAX - 5", GENERATED_SITE.toNat, 0xfffffffffffffffa),
    ("NO_SLOT: u32 = u32::MAX", NO_SLOT.toNat, 0xffffffff),
    ("SATURATED: u32 = u32::MAX", SATURATED.toNat, 0xffffffff),
    ("SUCC_KEPT: u32 = 0", SUCC_KEPT, 0),
    ("SUCC_CONSTRAINED: u32 = 1", SUCC_CONSTRAINED, 1),
    ("SUCC_OVERFLOW: u32 = 2", SUCC_OVERFLOW, 2),
    ("SUCC_PRUNED: u32 = 3", SUCC_PRUNED, 3),
    ("INV_EVAL_ERROR: u32 = 1 << 30", INV_EVAL_ERROR, 0x40000000),
    ("INV_OVERFLOW: u32 = 1 << 29", INV_OVERFLOW, 0x20000000),
    ("PRUNED_PROPERTY: u32 = 1 << 28", PRUNED_PROPERTY, 0x10000000),
    ("PRUNED_TRUNCATED: u32 = 1 << 27", PRUNED_TRUNCATED, 0x08000000),
    ("INV_TRAP_SHIFT: u32 = 23", INV_TRAP_SHIFT, 23),
    ("INV_TRAP_MASK: u32 = 0xF << INV_TRAP_SHIFT", INV_TRAP_MASK, 0x07800000),
    ("MODULE: u32 = 9 << INV_TRAP_SHIFT", MODULE, 0x04800000),
    ("UNDEFINED: u32 = 10 << INV_TRAP_SHIFT", UNDEFINED, 0x05000000),
    ("UNKNOWN: u32 = 11 << INV_TRAP_SHIFT", UNKNOWN, 0x05800000),
    ("INV_CODE_MASK: u32 = !(INV_EVAL_ERROR | INV_OVERFLOW | INV_TRAP_MASK)", INV_CODE_MASK, 0x987fffff),
    ("PRUNED_PROPERTY_INDEX_MASK: u32 = (1 << INV_TRAP_SHIFT) - 1", PRUNED_PROPERTY_INDEX_MASK, 0x007fffff),
    ("KIND_SET: u32 = 0", KIND_SET, 0),
    ("KIND_SEQ: u32 = 1", KIND_SEQ, 1),
    ("KIND_REC: u32 = 2", KIND_REC, 2),
    ("KIND_FUN: u32 = 3", KIND_FUN, 3),
    ("ERR_INVARIANT: u64 = 1", ERR_INVARIANT, 1),
    ("ERR_FRONTIER_FULL: u64 = 2", ERR_FRONTIER_FULL, 2),
    ("ERR_ENCODING: u64 = 4", ERR_ENCODING, 4),
    ("ERR_TABLE_FULL: u64 = 8", ERR_TABLE_FULL, 8),
    ("ERR_DEADLOCK: u64 = 16", ERR_DEADLOCK, 16),
    ("ERR_SET_FULL: u64 = 32", ERR_SET_FULL, 32),
    ("ERR_STATES_FULL: u64 = 64", ERR_STATES_FULL, 64),
    ("ERR_EDGES_FULL: u64 = 128", ERR_EDGES_FULL, 128),
    ("ERR_INIT: u64 = 256", ERR_INIT, 256),
    ("SPEC_ERRORS: u64 = ERR_DEADLOCK | ERR_INVARIANT | ERR_ENCODING", SPEC_ERRORS, 21),
    ("NEED_DISABLED: u64 = 1", NEED_DISABLED, 1)]
  for (declaration, value, expected) in vectors do
    check declaration value expected
    check declaration (packed.contains (declaration ++ ";")) true
  let lib ← rustConstants "lib.rs"
  for declaration in [s!"ABI_VERSION: u32 = {ABI_VERSION};",
      s!"MIN_ABI_VERSION: u32 = {MIN_ABI_VERSION};",
      s!"ENTRY_SYMBOL: &str = \"{ENTRY_SYMBOL}\";",
      s!"MAX_WORDS: usize = {MAX_WORDS};"] do
    check declaration (lib.contains declaration) true
  let source ← IO.FS.readFile "../../../crates/abi/src/lib.rs"
  let compact := String.ofList (source.toList.filter fun c => !c.isWhitespace)
  let widths := String.intercalate "," (WIDTHS.map toString)
  check "WIDTHS" (compact.contains s!"pubconstWIDTHS:&[usize]=&[{widths},];") true
  check "invariant and lowering limits" [MAX_INVARIANTS, MANY, LOOPED] [134217727, 32768, 256]
  check "built" (packBuild .built 7) 28
  check "constrained" (packBuild .constrained 7) 29
  check "disabled" (packBuild .disabled 0xffffffff) 2
  check "overflow" (packBuild .overflow 0x3fffffff) 0xffffffff
  check "disabled with high bits" (decodeBuild 0xfffffffe) ⟨.disabled, 0, false⟩
  for out in [BuildOutcome.built, .constrained, .overflow] do
    for count in [1, 2, 7, 1024, 0x3fffffff] do
      check "packed count" (decodeBuild (packBuild out count)) ⟨out, count, false⟩
    for count in [0, 0x40000000, 0xffffffff] do
      let d := decodeBuild (packBuild out count)
      check "fork" d ⟨out, 1, true⟩
      check "fault precedence" (d.stopSite 42) (some (if out == .overflow then 42 else FORK_SITE))
  check "max product" (multiplyCopies 0xffffffff 0xffffffff) 0x40000000
  check "exact product" (multiplyCopies 3 357913941) 0x3fffffff
  check "late zero" (multiplyCopies (multiplyCopies 65536 65536) 0) 0

private def checkValues : IO Unit := do
  let s : Site := ⟨.constraint, 7⟩
  let math := IntPolicy.math64
  let tlc := IntPolicy.tlc32
  check "signed bounds" [math.lo, math.hi, tlc.lo, tlc.hi]
    [-2^63, 2^63 - 1, -2^31, 2^31 - 1]
  check "add" (tlc.add s tlc.hi 1) (.answer (.tlcFault s .overflow))
  check "sub" (math.sub s math.lo 1) (.stopped .arithmeticOverflow)
  check "neg" (tlc.neg s tlc.lo) (.answer (.tlcFault s .overflow))
  check "mul" (math.mul s (-2147483648) 2) (.answer (.value (-4294967296)))
  check "mul overflow" (math.mul s math.hi 2) (.stopped .arithmeticOverflow)
  for p in [tlc, math] do
    check "floor" (p.div s (-7) 3) (.answer (.value (-3)))
    check "negative divisor" (p.div s 7 (-3)) (.answer (.value (-3)))
    check "exact division" (p.div s 6 (-3)) (.answer (.value (-2)))
    check "remainder" (p.mod s (-7) 3) (.answer (.value 2))
    check "zero divisor" (p.div s 1 0) (.answer (.tlcFault s .divisionByZero))
    check "negative modulus" (p.mod s 1 (-2)) (.answer (.tlcFault s .invalidModulo))
  check "wide division" (math.div s math.lo (-1)) (.stopped .arithmeticOverflow)
  check "TLC division" (tlc.div s tlc.lo (-1)) (.answer (.tlcFault s .overflow))
  check "mixed kinds" (tlcCmp (.int 0) (.bool false)) none
  check "boolean order" (tlcCmp (.bool false) (.bool true)) (some .lt)
  check "size first" (tlcCmp (.set [.int 9]) (.set [.int 1, .int 2])) (some .lt)
  check "tuple keys" (tlcCmp (.seq [.bool true]) (.fn [(.int 1, .bool true)])) (some .eq)
  check "all keys before values" (tlcCmp (.record [(0, .int 4), (1, .int 9)])
    (.record [(0, .int 2), (2, .int 1)])) (some .lt)

private def image [BEq α] [Repr α] (label : String) (l : Lay α) (v : α)
    (expected : List Nat) : IO Unit := do
  let some s := encodeLay l (blank (n := expected.length)) v
    | throw (IO.userError s!"{label} rejected a valid input")
  check label (List.ofFn fun i => (s i).toNat) expected
  check label (decodeLay l s) (some v)

private def checkLayout : IO Unit := do
  let s : StateWords 2 := fun _ => 0xffffffffffffffff
  let t := writePos s ⟨0, 60, 4⟩ 5
  check "masked write" (t 0).toNat 0x5fffffffffffffff
  check "next word" (t 1).toNat 0xffffffffffffffff
  check "adjacent field" (readPos t ⟨0, 59, 1⟩) 1
  check "empty field" (readPos t ⟨0, 64, 0⟩) 0
  check "no words" (layoutChecked 0 (.leaf ⟨0, 0, 1⟩ Ty.bool)) false
  check "wrong word" (layoutChecked 1 (.leaf ⟨1, 0, 1⟩ Ty.bool)) false
  check "crossing" (layoutChecked 2 (.leaf ⟨0, 63, 2⟩ Ty.raw)) false
  let byte := Lay.leaf ⟨0, 0, 8⟩ Ty.raw
  check "overlap" (layoutChecked 1 (.map byte (.leaf ⟨0, 7, 1⟩ Ty.bool))) false
  check "truncation" (encodeLay byte s 256).isNone true
  let signed := Lay.leaf ⟨0, 0, 64⟩ (Ty.range (-2^63) (2^63 - 1))
  image "signed offset" signed (2^63 - 1) [0xffffffffffffffff]
  let bounded := Lay.leaf ⟨0, 3, 3⟩ (Ty.range (-3) 2)
  image "adjacent" (.map bounded (.leaf ⟨0, 6, 1⟩ Ty.bool)) (-1, true) [80]
  check "below range" (encodeLay bounded s (-4)).isNone true
  check "unused code" (decodeLay bounded s) none
  let elem := Ty.rank (2^32)
  let seqTy := Ty.counted 4 2 fun
    | 0 => Ty.empty
    | 1 => Ty.cons (2^32) elem Ty.empty
    | _ => Ty.cons (2^32) elem (Ty.cons (2^32) elem Ty.empty)
  image "wide sequence" (.wide [⟨0, 0, 64⟩, ⟨1, 0, 2⟩] seqTy) [1, 0x80000000] [6, 2]
  image "set chunks" (.set [⟨0, 0, 64⟩, ⟨1, 0, 3⟩] 67) (2^66 + 3) [3, 4]
  let fields := Fields.cons (.leaf ⟨0, 2, 4⟩ Ty.raw) (.cons (.leaf ⟨0, 6, 4⟩ Ty.raw) .nil)
  let seq := Lay.sequence ⟨0, 0, 2⟩ fields
  image "sequence tail" seq [9] [37]
  image "full sequence" seq [9, 4] [294]
  check "sequence capacity" (encodeLay seq s [1, 2, 3]).isNone true
  check "sequence slot" (encodeLay seq s [16]).isNone true
  check "dirty tail" (decodeLay seq (fun _ : Fin 1 => 101)) none
  let tag := Lay.tagged ⟨0, 0, 2⟩ [[true, false], [false, true], [false, false]] fields
  image "selected field" tag (1, [12]) [769]
  image "atom tag" tag (2, []) [2]
  check "unknown tag" (encodeLay tag s (3, [])).isNone true
  check "absent field" (decodeLay tag (fun _ : Fin 1 => 773)) none
  image "varying domain" (.dom [⟨0, 0, 2⟩] fields) (2, [12]) [770]
  let members := Lay.members ⟨0, 0, 2⟩
    (.cons (.leaf ⟨0, 2, 2⟩ (Ty.atom 3)) (.cons (.leaf ⟨0, 4, 2⟩ (Ty.atom 3)) .nil))
  let some packed := encodeLay members (blank (n := 1)) [.atom 0, .atom 2]
    | throw (IO.userError "ordered members rejected")
  check "placed members" (packed 0).toNat 34
  check "placed member order" (decodeLay members (fun _ : Fin 1 => 10)).isNone true
  check "unknown rank" (encodeLay members s [.atom 3]).isNone true
  let sparse := Lay.sparse ⟨0, 0, 2⟩ [⟨1, 62, 2⟩, ⟨2, 0, 2⟩] (Ty.range 1 3)
  image "sparse range" sparse [1, 3] [2, 0, 2]
  check "duplicate" (encodeLay sparse (blank (n := 3)) [1, 1]).isNone true
  check "unordered" (encodeLay sparse (blank (n := 3)) [3, 1]).isNone true
  let part : KeyPart := ⟨2, 1, 4, .bitset 2⟩
  check "reverse and complement" (part.codec.put 10) (some 20)
  check "key padding" (part.codec.get 21) none
  image "sparse set keys" (.sparse ⟨0, 0, 2⟩ [⟨0, 2, 6⟩, ⟨0, 8, 6⟩] part.codec) [10, 12] [0x2452]
  check "cardinality mismatch" (part.codec.put 16) none
  check "size precedes key" (tlcCmp (.set (bitMembers 0 (lowBits 4 8)))
    (.set (bitMembers 0 (lowBits 4 3)))) (some .lt)
  check "different sizes reverse key order" [valToKey (lowBits 4 8), valToKey (lowBits 4 3)] [14, 3]

private def checkIndexing : IO Unit := do
  let body : Body := [20]
  check "false cycle" (runSample body 7 3 2 100) none
  check "zero period" (runSample body 7 3 0 100) none
  check "alignment" (runSample body 7 3 3 2) (some ⟨[⟨1, 0, 20⟩], 84⟩)
  check "cycle and tail" (runSample body 7 3 3 100) (some ⟨[⟨33, 40, 20⟩], 2172⟩)
  check "constant" (runSample [0] 3 0 1 1000000) (some ⟨[⟨0, 3, 0⟩], 3⟩)
  check "last of u32::MAX elements" (runSample [3] 32 11 21 4294967294)
    (some ⟨[⟨204522252, 39, 3⟩], 13089424170⟩)
  let axes : List Axis := [⟨-1, 1⟩, ⟨4, 5⟩]
  let expected := [[-1, 4], [0, 4], [1, 4], [-1, 5], [0, 5], [1, 5]]
  check "nested loops" (enumerateProduct axes) expected
  check "seek" ((List.range 6).map (seekProduct axes)) (expected.map some)
  check "past end" (seekProduct axes 6) none
  check "empty axis" (seekProduct [⟨1, 0⟩] 0) none
  check "empty product" (seekProduct [] 0) (some [])
  let full : Axis := ⟨-2^63, 2^63 - 1⟩
  check "full axis" (seekProduct [full, ⟨7, 8⟩] (2^64 - 1)) (some [2^63 - 1, 7])

def main : IO Unit := do
  checkAbi
  checkValues
  checkLayout
  checkIndexing
  IO.println "PASS compiled values, ABI declarations, packed states, runs and product indexing"
