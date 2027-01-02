# Packed values whose kind or domain varies, on every target

Base: `d22ac054`. Goal: what a state holds does not depend on the target, so a model that compiles for the CPU without the
run's store also compiles for direct PTX, NVRTC and Metal.

## What is wrong today
| Cause | Where | Configs of the brief |
| --- | --- | --- |
| The target decides how a function with a varying domain is stored | `schema.rs` `maps()`, `lower.rs` `CompoundKeys`, two refusals in `specialize/value/build.rs` | 39 are eligible once the three gates go |
| `Sort::Dynamic` stands for any two kinds of value in one place, and its register is a handle, even where the state stores a small enumeration | `specialize/sorts.rs` `joined`, `schema/repr.rs` `repr_of`, `schema/sort.rs` `Sort::Dynamic` | 94 |
| The finalizers ask for registers a kernel never writes | `prove_unused::<Registers>()` in `src/dispatch/gpu_report.rs`, `src/device/eligibility.rs` | 4 |
| Rules every compiler shares (order of incomparable members, `Seq` of a map, lazy sets, node budget) | other branches | the rest |

The values behind the 94 are, from the layout hints: a model value or an integer (`[e1, e2, 1, 2, 3]` in the elevator, `meetingPlace`,
`toSplit`, `temp`), a model value or records (`lease`, `buf`, `memInt`), records of several forms, tuples of several lengths
(`args` of `btree` and `kvstore`), and sets of records with such a field (`ActiveElevatorCalls`).

## 1. Functions with a varying domain
`VarRepr::Map` on every target: one presence bit per key in TLC's key order, then one slot per key, zero where the key is absent. It exists, is
written and read without the store, and nothing in it needs a CPU. `maps()` stops asking the target, `CompoundKeys` goes, and so
do both refusals in `build.rs`.

## 2. A sort for values of several kinds
`Sort::Union(alternatives)`: at least two sorts, no value of one equal to a value of another.

- **Alternatives.** Untyped model value, Boolean, integer, string, set, tuple of one length, sequence, record forms, function. `sorts::joined` is the one owner. It
  joins two sorts of one kind as today. It puts two kinds side by side only when no value can belong to both. A sequence and a
  function on integers may both be empty, so they stay `Dynamic`. `Dynamic` then means exactly "only the run's store holds this".
- **Register.** The form of `Rep::Variants`, which already is a tag and one payload for each alternative with zeros in the inactive
  ones. Its alternatives become any form, not only records. Equal values have equal registers, so equality,
  hashing of a register, arrays of them and function slots need nothing new.
- **State.** Listed values stay `VarRepr::Enum`, so a state is as wide as today and as in v0.4.0. The code maps an index to the tagged register and back,
  by arithmetic where one alternative's values are consecutive and by a table otherwise, with no handle on any target.
- **Operations.** Two new pure expressions, `Is(v, i)` and `As(v, i)`. One combinator, `Spec::by_kind`, splits an operand on its tag and runs the
  ordinary operation on each alternative, so TLC's error for a wrong kind is the one the operation already raises for that sort, at the same place
  and in the same order. Every operation that looks at the sort of an operand goes through it. No backend learns anything new.
- **Comparison.** Two alternatives of one kind compare as that kind. An untyped model value differs from any other kind without an error. Any other pair is TLC's error, raised
  where the pair is compared. Where the pair sits inside a larger value and the order in which TLC looks at the parts decides, the CPU asks its store
  as today and a GPU build is refused. This is `cloud/jit-comparisons`' rule, and it is not copied here.
- **Order** (sets, `CHOOSE`, function keys). A set holds union members only where any two members compare: an untyped model value, which comes first in TLC's order, and
  one other kind. The tags are numbered in that order, so a tag comparison followed by the payload's is TLC's order.
  `{1, "a"}` has no order in TLC either.

## 3. What each target lacks
| | direct PTX | NVRTC | Metal | LIR interpreter |
| --- | --- | --- | --- | --- |
| Presence bits, slots, tags, payloads | has | has | has | has |
| Constant tables for the codes | has (`slot_table`) | has | has | has |
| The run's store | no, and never | no, and never | no, and never | on a CPU build |

So no backend changes. The trace kernels use the walks of `crates/lir/src/traced.rs`, and fixtures for a map, a union and a union inside a map go to
`crates/ptx/fixtures/`.

## 4. Fingerprints, VIEW, SYMMETRY, traces, liveness
- **Fingerprints** of states hash packed words. Equal values pack to equal words: absent slots and inactive payloads are zero.
- **VIEW** hashes the structure of a value. A union hashes as its live alternative. A VIEW that is itself a function of varying domain stays refused on every target, as now.
- **SYMMETRY.** A union permutes its live payload and keeps its tag, since a permutation maps model values to model values. `maps()` still
  says `Interned` under `SYMMETRY` at first. Then `Shapes::closed` and the canonical walk are checked for a map with permuted keys, and if they hold, that case goes too.
- **Traces** decode from packed words with the layout, which already reads `Enum` and `Map`.
- **Liveness** reads states through the same registers.

## 5. State width against v0.4.0
Nothing gets wider: listed values keep their code and a map keeps its form. What was a handle (32 bits) becomes a code of a few bits. In the elevator
the analysis lists calls from a floor or from an elevator, where v0.4.0 took the smaller set from `TypeOK`, so its set of calls takes 2 bits a floor more for each elevator.
Widths of all 168 configs are compared in the report.

## 6. What stops, and why
A value that is still `Dynamic` needs the run's store. A GPU build stops before any device work with `DeclineReason::InternedHandle`, naming the variable, or
with the operation that needs it. The automatic backend then uses the CPU. After this change these are left: sequences and functions of one variable that
can both be empty and have more than the listed keys, sets whose members TLC cannot order, and values the analysis cannot bound.

## 7. Registers after the search
A kernel performs no register effect. A package says so itself, and a model with one is refused earlier. The finalizer
therefore gets the registers startup left. No new path: the GPU passes what the CPU passes.

## 8. Order of work
1. The gates of section 1, with the tests and the documentation that expect the refusal.
2. `Sort::Union` and its registers, behind no flag. Listed values first.
3. `by_kind` in every operation of the specializer. Anything it does not split goes to the store on a CPU, as today, so no CPU answer is lost.
4. Sets and function keys of unions.
5. Registers.
6. Widths, the elevator timing, the sweep of the three GPU targets, CPU answers against TLC and v0.4.0.

## Rejected
- **Staging an operation once for each listed value**, as v0.4.0 did: the code grows with the list, and open integers beside a model value cannot be listed.
- **An index into one table of all values as the register**: every arithmetic result would need a search of the table.
- **More cases for a GPU**: the CPU pays for the store too (the elevator model).

## Review: accepted, with these points
The text below is the review as received. The points are part of the design, and where they differ from a section above, they win.

1. The pairs in section 2 "Comparison" are wrong as written. "Any other pair is TLC's error" does not hold: tuples of different lengths and records with different fields are FALSE, and some pairs depend on which side is the receiver (`[a |-> x] = <<1, k>>` fails, `<<1, k>> = [a |-> x]` is FALSE). Do not write a second rule. `compare` in `crates/value/src/canon/order.rs` on `cloud/jit-comparisons` owns it. Before step 2, merge that branch into yours once, and take what a pair of alternatives gives from a function beside `compare`. `Unfixed` is the only answer that lets you refuse.
2. Typed model values (a name such as `a_1`) are not in your list. `ModelValue.equals` and `compareTo`: a typed one fails against any value that is no model value and against one of another type, and compares with an untyped one. So they are not "a model value that differs from everything". State whether they are an alternative of their own or stay whole, and test both.
3. Before you put two sorts side by side, prove that no value belongs to both. TLC calls these equal: a record and a function on strings with the same fields, a tuple and a function on 1..n, and every empty function, record, tuple and sequence. One test for each, on the packed words as well as on the verdict, since two encodings of one value are two states.
4. `Sort::Symbol` is already a union of a string and a model value, and `symbols()` switches it off for a GPU. Do not leave two owners: either it becomes a case of the new sort, or say why it stays and remove the GPU test if it has no reason.
5. `As(v, i)` may only be written inside the branch where `Is(v, i)` holds. Make the split the only way to get one, so wrong use cannot be written. A GPU may run both sides of a split: an error raised on the dead side must not count. Fixture for it.
6. Section 6 is not a list of accepted stops. No config of your brief may be in it, and no other config v0.4.0 accepted. If one is, name it with TLC's and v0.4.0's answer, and solve it or report it as a loss.
7. VIEW. "Stays refused, as now" needs the same check: if v0.4.0 answered a VIEW that is a function with a varying domain as TLC does, it is a loss to restore, not a state to keep. The hash of a union must include the kind, so that 1, "1" and a model value never give one view.
8. SYMMETRY. "If they hold" is not an end: if `canon` does not permute such a map correctly, repair it. A listed domain must be closed under the group, and a set of union members is sorted again after the permutation. Test each against TLC's counts.
9. Width of the register. A tag with one payload for EACH alternative grows with their sum. Set a typed limit where the CPU goes on holding the value whole, so that no CPU model that compiles today stops, slows down or needs more memory, and measure a model with two large alternatives. On a GPU past the limit: a stop that names the limit.
10. Registers after the search. Decide from a typed fact of the package that it performs no register effect, never from the target. Another branch is about to compile register writes into kernels for the CPU; such a package must not pass here by accident.
11. Eligible is not correct. Run every config that becomes eligible in the LIR interpreter and compare exit, counts and trace with TLC, for both PTX and Metal forms of the program where they differ. Do this for the 39 of step 1 already, and push step 1 on its own before you start step 2. v0.4.0's GPU answers are not proven correct either, so TLC decides.
12. Who owns what. You own the new sort and its one split. `cloud/jit-runtime-kinds` owns operations on a value that is held whole (`Dynamic`): after your split, leave those to it, and do not add another way to read an operand. The 18 rows that depend on comparison or TLC's order belong to `cloud/jit-comparisons`; `Seq`, `Len` and product membership of a whole value to `cloud/jit-runtime-kinds`; the two LeastCircularSubstring rows to `cloud/corpus-budget`. Rerun them after the merge in point 1 and name what is left.
13. Add mixed-kind values to the fuzz templates (`xtask/src/fuzz/templates.rs`) and to `soundness_audit`, on every CPU storage mode and the LIR interpreter.
