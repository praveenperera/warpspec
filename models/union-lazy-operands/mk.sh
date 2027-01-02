#!/bin/bash
# mk.sh OUT: writes one spec per operand form, operator, test and position
out=$1; rm -rf "$out"; mkdir -p "$out"
W[0]='CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}'; W[1]='None'; W[2]='w'
V=('W \cup C' 'C \cup W' 'W \cap C' 'C \cap W' 'W \ C' 'C \ W' '{} \cup W' 'W \cup {}' '{} \cap W' 'W \cup None' 'W \cup (1..2)')
T=('2 \in V' '1 \in V' '1 \notin V' 'V = {1, 2}' '{2} \subseteq V' 'V \subseteq {1, 2}' '\E e \in V : e = 2' '2 \in (V \cup {7})' '2 \in ({2} \cup V)' '(V \cap {2}) = {2}' '({2} \ V) = {}' '<<V, 2>>[2] = 2')
emit() { # w v t pos
  local d="$out/w$1-v$2-t$3-$4" init='x \in 0..2 /\ k = 0' next="k < 2 /\\ k' = k + 1 /\\ x' \\in 0..2" inv=TRUE con=TRUE
  local a='w = CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}' b="w' = CASE x' = 0 -> None [] x' = 1 -> {1, 2} [] OTHER -> {3}"
  case $4 in init) init="$init /\\ $a /\\ T";; *) init="$init /\\ $a";; esac
  case $4 in next) next="k < 2 /\\ T /\\ k' = k + 1 /\\ x' \\in 0..2";; inv) inv='T => k # 1';; con) con=T;; esac
  mkdir -p "$d"
  printf -- '---- MODULE Fuzz ----\nEXTENDS Integers\nCONSTANT None\nVARIABLES x, k, w\nC == {2}\nW == %s\nV == %s\nT == %s\nInit == %s\nNext == %s /\\ %s\nInv == %s\nCon == %s\n====\n' \
    "${W[$1]}" "${V[$2]}" "${T[$3]}" "$init" "$next" "$b" "$inv" "$con" > "$d/Fuzz.tla"
  printf 'INIT Init\nNEXT Next\nCONSTANT None = None\nINVARIANT Inv\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n' > "$d/Fuzz.cfg"
}
for w in 0 1 2; do for v in "${!V[@]}"; do for t in "${!T[@]}"; do [ $w = 1 ] && [ $((t%3)) != 0 ] && continue; emit $w $v $t inv; done; done; done
for w in 0 2; do for v in 0 1 2 3 4 5; do for t in 0 1; do for p in init next con; do emit $w $v $t $p; done; done; done; done
