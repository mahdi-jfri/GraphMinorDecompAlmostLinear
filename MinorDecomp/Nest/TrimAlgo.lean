module

public import MinorDecomp.Nest.CropMath
public import MinorDecomp.Wram.Incidence
public import WordRAM.Std.Bfs
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Word-RAM subroutines for `par:crooked-fixed-banks` and `par:surface-crop`

This file implements and verifies the linear-time Word-RAM subroutines supporting the path-pairing
test (`par:crooked-fixed-banks`, Section 11) and the cycle restriction test
(`par:surface-crop`, Section 10):

1. **`encodeOneMatchingRow` & `encodeMatchingRows`**: read arity `a = |X|` and an encoded list of
   partial matchings at run time, pad unused society vertices with singleton blocks, and emit
   `encodeConcreteRows (matchings.map (matchingConcreteRow a))` in `O(|matchings| · (a + 1) + 1)`
   steps.
2. **`skipEncLists`**: skip `cnt` length-prefixed word lists in `O(cnt + 1)` steps.
3. **`buildTreeGraph`**: extract the graph `treeGraph G T` on `0 .. G.n - 1` formed by a branch
   tree's edge ID list `T` in `O(|T| + 1)` steps.
4. **`bfsParentScan` & `bfsParent`**: BFS on `incAssn` of `treeGraph G T` from source `s`,
   computing `(vis, dist, parV, parE)` in `O(G.n + |T| + 1)` steps.
5. **`backtrackTreePath` & `extractOneTreePath`**: backtrack from `t` to `s` via `(parV, parE)` to
   emit `Path.encode P` for a simple path `P` in `G` with `P.verts ⊆ B` and `P.edges ⊆ T`, in
   `O(G.n + |T| + 1)` steps (reusing `MinorDecomp.Wram.incBuild`).
6. **`trimWitnessToPaths`**: walk `R.encode ++ W.encode` returned by `RootedMinor` on a hit for
   `R = matchingConcreteRow X.length pairs` and emit `Transaction.encode ⟨Ps⟩` with
   `RealizesMatching G X pairs Ps`, in `O(|R.encode| + |W.encode| + (|pairs| + 1) · (G.size + 1))`
   steps.
7. **`remapTxEdges`**: lift `Transaction.encode ⟨Ps_J⟩` from `cropGraph` back to `S.graph` via
   `cropOrigE`, producing `Transaction.encode ⟨Ps_J.map (liftPath origE)⟩` in `O(|tx.encode| + 1)`
   steps.

All procedures are deterministic (`NoRand`), parameter-uniform (all parameters read at run time),
and use direct `2 ^ w` word-size preconditions.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## 1. Runtime matching-row encoder (`encodeOneMatchingRow`, `encodeMatchingRows`) -/

/-- Word encoding of a list of partial matchings read at run time: count followed by each matching
encoded via `encPairs`. -/
def encodeMatchings (matchings : List (List (ℕ × ℕ))) : List ℕ :=
  matchings.length :: matchings.flatMap encPairs

/-- Pure mark-array state after marking the first `j` pairs of `pairs` with `1` in an `a`-word
array. -/
def markPairEnds (a : ℕ) (pairs : List (ℕ × ℕ)) (j : ℕ) : List ℕ :=
  ((pairs.take j).flatMap fun p => [p.1, p.2]).foldl (fun M x => M.set x 1) (List.replicate a 0)

theorem length_markPairEnds (a : ℕ) (pairs : List (ℕ × ℕ)) (j : ℕ) :
    (markPairEnds a pairs j).length = a := by
  unfold markPairEnds
  have h : ∀ (l M : List ℕ), (l.foldl (fun M x => M.set x 1) M).length = M.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro M; rw [List.foldl_cons, ih, List.length_set]
  rw [h, List.length_replicate]

theorem markPairEnds_zero (a : ℕ) (pairs : List (ℕ × ℕ)) :
    markPairEnds a pairs 0 = List.replicate a 0 := rfl

theorem markPairEnds_succ (a : ℕ) (pairs : List (ℕ × ℕ)) {j : ℕ} (hj : j < pairs.length) :
    markPairEnds a pairs (j + 1) =
      ((markPairEnds a pairs j).set (pairs[j]'hj).1 1).set (pairs[j]'hj).2 1 := by
  unfold markPairEnds
  have htake : pairs.take (j + 1) = pairs.take j ++ [pairs[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  rw [htake, List.flatMap_append, List.foldl_append]; rfl

theorem markPairEnds_full_getD {a : ℕ} {pairs : List (ℕ × ℕ)} (x : ℕ) (hx : x < a) :
    (markPairEnds a pairs pairs.length).getD x 0 =
      if x ∈ (pairs.flatMap fun p => [p.1, p.2]) then 1 else 0 := by
  unfold markPairEnds
  rw [List.take_length]
  have h : ∀ (l M : List ℕ), M.length = a →
      (l.foldl (fun M y => M.set y 1) M).getD x 0 = if x ∈ l then 1 else M.getD x 0 := by
    intro l; induction l with
    | nil => intro M _; simp
    | cons y ys ih =>
      intro M hM
      rw [List.foldl_cons, ih (M.set y 1) (by rw [List.length_set, hM])]
      by_cases hxy : x = y
      · subst hxy
        simp only [List.mem_cons, true_or, ↓reduceIte]
        by_cases hm : x ∈ ys
        · simp only [hm, ↓reduceIte]
        · simp only [hm, ↓reduceIte]; exact getD_set_self (hM ▸ hx)
      · simp only [List.mem_cons, hxy, false_or]
        by_cases hm : x ∈ ys
        · simp only [hm, ↓reduceIte]
        · simp only [hm, ↓reduceIte]; exact getD_set_ne hxy
  rw [h _ _ List.length_replicate, List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]

/-- Pure prefix of singleton label encodings emitted for `0 .. x - 1`, and remaining zeroed mark
array after processing `0 .. x - 1`. -/
def unusedPrefix (_a : ℕ) (pairs : List (ℕ × ℕ)) (x : ℕ) : List ℕ :=
  ((List.range x).filter fun y => !(pairs.any fun p => p.1 == y || p.2 == y)).flatMap fun y => [1, y]

def clearPrefix (M : List ℕ) (x : ℕ) : List ℕ :=
  List.replicate x 0 ++ M.drop x

theorem length_clearPrefix {M : List ℕ} {x : ℕ} (hx : x ≤ M.length) :
    (clearPrefix M x).length = M.length := by
  simp [clearPrefix]; wr_omega

theorem clearPrefix_zero (M : List ℕ) : clearPrefix M 0 = M := by
  simp [clearPrefix]

theorem clearPrefix_full {M : List ℕ} : clearPrefix M M.length = List.replicate M.length 0 := by
  simp [clearPrefix]

theorem clearPrefix_getElem {M : List ℕ} {x : ℕ} (hx : x < M.length) :
    (clearPrefix M x)[x]'(by rw [length_clearPrefix (by wr_omega)]; exact hx) = M[x]'hx := by
  simp [clearPrefix]

theorem clearPrefix_set_zero {M : List ℕ} {x : ℕ} (hx : x < M.length) :
    (clearPrefix M x).set x 0 = clearPrefix M (x + 1) := by
  apply List.ext_getElem
  · rw [List.length_set, length_clearPrefix (by wr_omega), length_clearPrefix (by wr_omega)]
  · intro i hi _
    have hiM : i < M.length := by rw [List.length_set, length_clearPrefix (by wr_omega)] at hi; exact hi
    rw [List.getElem_set]
    by_cases hxi : x = i
    · subst hxi
      simp only [↓reduceIte, clearPrefix]
      rw [List.getElem_append_left (by simp), List.getElem_replicate]
    · simp only [hxi, ↓reduceIte, clearPrefix]
      by_cases hlt : i < x
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate,
          List.getElem_append_left (by simp; wr_omega), List.getElem_replicate]
      · have hgt : x + 1 ≤ i := by wr_omega
        rw [List.getElem_append_right (by simp; wr_omega), List.getElem_drop,
          List.getElem_append_right (by simp; wr_omega), List.getElem_drop]
        congr 1; simp; wr_omega

theorem clearPrefix_eq_of_zero {M : List ℕ} {x : ℕ} (hx : x < M.length) (hz : M[x]'hx = 0) :
    clearPrefix M x = clearPrefix M (x + 1) := by
  rw [← clearPrefix_set_zero hx]
  have h1 : (clearPrefix M x)[x]'(by rw [length_clearPrefix (by wr_omega)]; exact hx) = 0 := by
    rw [clearPrefix_getElem hx, hz]
  rw [← h1, List.set_getElem_self]

theorem unusedPrefix_full (a : ℕ) (pairs : List (ℕ × ℕ)) :
    unusedPrefix a pairs a = ((matchingUnused a pairs).map fun x => [x]).flatMap encList := by
  unfold unusedPrefix matchingUnused
  rw [List.flatMap_map]
  rfl

theorem unusedPrefix_length_le (a : ℕ) (pairs : List (ℕ × ℕ)) {x : ℕ} (hx : x ≤ a) :
    (unusedPrefix a pairs x).length ≤ (unusedPrefix a pairs a).length := by
  unfold unusedPrefix
  have hsub : (List.range x).Sublist (List.range a) := by
    have : List.range a = List.range x ++ (List.range a).drop x := (List.take_append_drop x _).symm.trans
      (by rw [List.take_range, Nat.min_eq_left hx])
    rw [this]; exact List.sublist_append_left _ _
  exact ((hsub.filter _).flatMap _).length_le

theorem unusedPrefix_succ (a : ℕ) (pairs : List (ℕ × ℕ)) (x : ℕ) :
    unusedPrefix a pairs (x + 1) =
      if !(pairs.any fun p => p.1 == x || p.2 == x) then
        unusedPrefix a pairs x ++ [1, x]
      else unusedPrefix a pairs x := by
  unfold unusedPrefix
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp

/-- Encode one partial matching (`encPairs pairs` at `mPtr`) on `a` society vertices into
`(matchingConcreteRow a pairs).encode` at `outPtr`, using and restoring the zero-initialized
`a`-word mark array `usedPtr`, and returning the end pointer. -/
wram_def encodeOneMatchingRow (a, mPtr, usedPtr, outPtr) {
  k := mem[mPtr]
  nV := a - k
  mem[outPtr] := nV
  mem[outPtr + 1] := 0
  mem[outPtr + 2] := nV
  pos := outPtr + 3
  for j in 0 .. k {
    u := mem[mPtr + 1 + j + j]
    v := mem[mPtr + 1 + j + j + 1]
    mem[usedPtr + u] := 1
    mem[usedPtr + v] := 1
    mem[pos] := 2
    mem[pos + 1] := u
    mem[pos + 2] := v
    pos := pos + 3
  }
  for x in 0 .. a {
    if mem[usedPtr + x] == 0 {
      mem[pos] := 1
      mem[pos + 1] := x
      pos := pos + 2
    } else {
      mem[usedPtr + x] := 0
    }
  }
  return pos
}

def encodeOneMatchingRowSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × ℕ) where
  pre := fun (a, pairs, r) args =>
    ⨆ (mPtr : ℕ) (usedPtr : ℕ) (outPtr : ℕ),
      ⌜args = [a, mPtr, usedPtr, outPtr] ∧
        IsPartialMatching a pairs ∧
        mPtr + (encPairs pairs).length < 2 ^ w ∧
        outPtr + (matchingConcreteRow a pairs).encode.length + r < 2 ^ w⌝ *
      Assn.list mPtr (encPairs pairs) *
      Assn.list usedPtr (List.replicate a 0) *
      Assn.tank outPtr ((matchingConcreteRow a pairs).encode.length + r)
  post := fun (a, pairs, r) args ret =>
    ⨆ (mPtr : ℕ) (usedPtr : ℕ) (outPtr : ℕ),
      ⌜args = [a, mPtr, usedPtr, outPtr] ∧
        ret = outPtr + (matchingConcreteRow a pairs).encode.length⌝ *
      Assn.list mPtr (encPairs pairs) *
      Assn.list usedPtr (List.replicate a 0) *
      Assn.list outPtr (matchingConcreteRow a pairs).encode *
      Assn.tank (outPtr + (matchingConcreteRow a pairs).encode.length) r

def encodeOneMatchingRowCost (a : ℕ) : ℕ := 130 * a + 130

private theorem list_encPairs_eq (p : ℕ) (pairs : List (ℕ × ℕ)) :
    Assn.list p (encPairs pairs) = (p ↦ pairs.length) * Assn.list (p + 1) (edgeCells pairs) := by
  have he : pairs.flatMap (fun e => [e.1, e.2]) = edgeCells pairs := rfl
  simp only [encPairs, Assn.list_cons, he]

private theorem pairLbls_flatMap_length (l : List (ℕ × ℕ)) :
    ((l.map fun p => [p.1, p.2]).flatMap encList).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons p tl ih => simp [encList, ih]; wr_omega

private theorem pairLbls_take_succ (pairs : List (ℕ × ℕ)) {j : ℕ} (hj : j < pairs.length) :
    (((pairs.take (j + 1)).map fun p => [p.1, p.2]).flatMap encList) =
      (((pairs.take j).map fun p => [p.1, p.2]).flatMap encList) ++
        [2, (pairs[j]'hj).1, (pairs[j]'hj).2] := by
  have htake : pairs.take (j + 1) = pairs.take j ++ [pairs[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  rw [htake, List.map_append, List.flatMap_append]
  simp [encList]

private theorem row_encode_split {a : ℕ} {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching a pairs) :
    (matchingConcreteRow a pairs).encode =
      [a - pairs.length, 0, a - pairs.length] ++
      ((pairs.map fun p => [p.1, p.2]).flatMap encList) ++
      unusedPrefix a pairs a := by
  have hn := matchingConcreteRow_n hm
  simp only [ConcreteRow.encode, Graph.encode, encPairs, encLists, List.flatMap_nil,
    matchingConcreteRow, List.flatMap_append, unusedPrefix_full]
  simp only [matchingConcreteRow] at hn
  rw [hn]
  simp [List.cons_append]

private theorem list_replicate_two (p : ℕ) :
    Assn.list p (List.replicate 2 0) = (p ↦ 0) * (p + 1 ↦ 0) := by
  simp [Assn.list_cons]

private theorem list_replicate_three (p : ℕ) :
    Assn.list p (List.replicate 3 0) = (p ↦ 0) * (p + 1 ↦ 0) * (p + 2 ↦ 0) := by
  simp [Assn.list_cons, Nat.add_assoc, mul_assoc]

theorem encodeOneMatchingRow_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some encodeOneMatchingRow) :
    Meets w p f ((encodeOneMatchingRowSpec w).withCost fun x _ => encodeOneMatchingRowCost x.1) := by
  sep_enter ⟨a, pairs, r⟩ with hm hmfit houtfit
  have hu_len := matchingUnused_length hm
  have hrow_len := matchingConcreteRow_encode_length hm
  have hrow_split := row_encode_split hm
  have h2k : 2 * pairs.length ≤ a := by wr_omega
  have hpl_len := pairLbls_flatMap_length pairs
  have hun_len : (unusedPrefix a pairs a).length = 2 * (matchingUnused a pairs).length := by
    rw [unusedPrefix_full]
    generalize matchingUnused a pairs = l
    induction l with
    | nil => simp
    | cons x tl ih => simp [encList, ih]; wr_omega
  have htot : (matchingConcreteRow a pairs).encode.length = 3 + 3 * pairs.length + (unusedPrefix a pairs a).length := by
    wr_omega
  sep_apply list_encPairs_eq mPtr pairs
  sep_apply (congrArg (fun k => Assn.tank outPtr (k + r)) htot)
  sep_apply (congrArg (Assn.tank outPtr)
    (show 3 + 3 * pairs.length + (unusedPrefix a pairs a).length + r =
      3 + (3 * pairs.length + (unusedPrefix a pairs a).length + r) by wr_omega))
  sep_apply Assn.tank_take outPtr 3 (3 * pairs.length + (unusedPrefix a pairs a).length + r)
  sep_apply list_replicate_three outPtr
  sep_step -- k := mem[mPtr]
  sep_step -- nV := a - k
  sep_step -- mem[outPtr] := nV
  sep_step -- mem[outPtr + 1] := 0
  sep_step -- mem[outPtr + 2] := nV
  sep_step -- pos := outPtr + 3
  -- Loop 1: emit pair labels `[2, u, v]` and mark `used[u] := 1, used[v] := 1`.
  sep_apply (congrArg (Assn.list usedPtr) (markPairEnds_zero a pairs)).symm
  have htank0 : Assn.tank (outPtr + 3) (3 * pairs.length + (unusedPrefix a pairs a).length + r) =
      Assn.list (outPtr + 3) (((pairs.take 0).map fun p => [p.1, p.2]).flatMap encList) *
      Assn.tank (outPtr + 3 + 3 * 0) (3 * (pairs.length - 0) + (unusedPrefix a pairs a).length + r) := by
    simp
  sep_apply htank0
  sep_for (fun j (uv : ℕ × ℕ) =>
    ⟨[a, mPtr, usedPtr, outPtr, pairs.length, a - pairs.length,
      outPtr + 3 + 3 * j, j, uv.1, uv.2, 0],
      j ≤ pairs.length,
      55 * (pairs.length - j) + (55 * a + 45),
      [mPtr ↦ pairs.length, Assn.list (mPtr + 1) (edgeCells pairs),
       Assn.list usedPtr (markPairEnds a pairs j),
       outPtr ↦ (a - pairs.length), outPtr + 1 ↦ 0, outPtr + 2 ↦ (a - pairs.length),
       Assn.list (outPtr + 3) (((pairs.take j).map fun p => [p.1, p.2]).flatMap encList),
       Assn.tank (outPtr + 3 + 3 * j) (3 * (pairs.length - j) + (unusedPrefix a pairs a).length + r)]⟩)
    with ⟨u_old, v_old⟩
  · have hm_len := length_markPairEnds a pairs j
    have he_len : (edgeCells pairs).length = pairs.length + pairs.length := length_edgeCells pairs
    have hpj := hm.1 _ (List.getElem_mem hhi)
    have hU : (edgeCells pairs)[j + j]'(by wr_omega) = (pairs[j]'hhi).1 := by
      have := edgeCells_getElem_fst hhi (by wr_omega)
      rwa [List.getD_eq_getElem _ _ hhi] at this
    have hV : (edgeCells pairs)[j + j + 1]'(by wr_omega) = (pairs[j]'hhi).2 := by
      have := edgeCells_getElem_snd hhi (by wr_omega)
      rwa [List.getD_eq_getElem _ _ hhi] at this
    have htake_len : (((pairs.take j).map fun p => [p.1, p.2]).flatMap encList).length = 3 * j := by
      rw [pairLbls_flatMap_length, List.length_take, Nat.min_eq_left (by wr_omega)]
    sep_apply (congrArg (Assn.tank (outPtr + 3 + 3 * j))
      (show 3 * (pairs.length - j) + (unusedPrefix a pairs a).length + r =
        3 + (3 * (pairs.length - (j + 1)) + (unusedPrefix a pairs a).length + r) by wr_omega))
    sep_apply Assn.tank_take (outPtr + 3 + 3 * j) 3
      (3 * (pairs.length - (j + 1)) + (unusedPrefix a pairs a).length + r)
    sep_apply list_replicate_three (outPtr + 3 + 3 * j)
    sep_apply (congrArg (fun p => Assn.tank p (3 * (pairs.length - (j + 1)) + (unusedPrefix a pairs a).length + r))
      (show outPtr + 3 + 3 * j + 3 = outPtr + 3 + 3 * (j + 1) by wr_omega))
    sep_step -- u := mem[mPtr + 1 + j + j]
    rw [hU] at hu; subst hu
    sep_step -- v := mem[mPtr + 1 + j + j + 1]
    rw [hV] at hv; subst hv
    sep_step -- mem[usedPtr + u] := 1
    sep_step -- mem[usedPtr + v] := 1
    sep_step -- mem[pos] := 2
    sep_step -- mem[pos + 1] := u
    sep_step -- mem[pos + 2] := v
    rw [← markPairEnds_succ a pairs hhi]
    have happ : Assn.list (outPtr + 3) (((pairs.take j).map fun p => [p.1, p.2]).flatMap encList) *
        ((outPtr + 3 + 3 * j ↦ 2) * (outPtr + 3 + 3 * j + 1 ↦ (pairs[j]'hhi).1) *
          (outPtr + 3 + 3 * j + 2 ↦ (pairs[j]'hhi).2)) =
        Assn.list (outPtr + 3) (((pairs.take (j + 1)).map fun p => [p.1, p.2]).flatMap encList) := by
      rw [pairLbls_take_succ pairs hhi, Assn.list_append, htake_len]
      simp [Assn.list_cons, Nat.add_assoc, mul_assoc]
    sep_apply happ
    sep_run -- pos := pos + 3
  · rw [List.take_length, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    wr_set M := markPairEnds a pairs pairs.length
    have hMlen : M.length = a := length_markPairEnds a pairs pairs.length
    sep_apply (congrArg (Assn.list usedPtr) (clearPrefix_zero M)).symm
    have htank2 : Assn.tank (outPtr + 3 + 3 * pairs.length) ((unusedPrefix a pairs a).length + r) =
        Assn.list (outPtr + 3 + 3 * pairs.length) (unusedPrefix a pairs 0) *
        Assn.tank (outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs 0).length)
          ((unusedPrefix a pairs a).length - (unusedPrefix a pairs 0).length + r) := by
      simp [unusedPrefix]
    sep_apply htank2
    -- Loop 2: scan `x in 0 .. a`, emit `[1, x]` if `M[x] == 0`, else reset `used[x] := 0`.
    sep_for (fun x =>
      ⟨[a, mPtr, usedPtr, outPtr, pairs.length, a - pairs.length,
        outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length,
        pairs.length, u_old, v_old, x],
        x ≤ a,
        38 * (a - x) + 15,
        [mPtr ↦ pairs.length, Assn.list (mPtr + 1) (edgeCells pairs),
         Assn.list usedPtr (clearPrefix M x),
         outPtr ↦ (a - pairs.length), outPtr + 1 ↦ 0, outPtr + 2 ↦ (a - pairs.length),
         Assn.list (outPtr + 3) ((pairs.map fun p => [p.1, p.2]).flatMap encList),
         Assn.list (outPtr + 3 + 3 * pairs.length) (unusedPrefix a pairs x),
         Assn.tank (outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length)
           ((unusedPrefix a pairs a).length - (unusedPrefix a pairs x).length + r)]⟩)
    · have hclen : (clearPrefix M x).length = a := by rw [length_clearPrefix (by wr_omega), hMlen]
      have hcget : (clearPrefix M x)[x]'(by wr_omega) = M[x]'(by wr_omega) := clearPrefix_getElem (by wr_omega)
      have hMget : M[x]'(by wr_omega) = if x ∈ (pairs.flatMap fun p => [p.1, p.2]) then 1 else 0 := by
        rw [← List.getD_eq_getElem M 0 (by wr_omega)]
        exact markPairEnds_full_getD x hhi
      have hmem_iff : (x ∈ (pairs.flatMap fun p => [p.1, p.2])) ↔
          (pairs.any fun p => p.1 == x || p.2 == x) = true := by
        rw [mem_flatMap_pairs_iff]
        simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      have hle_cur := unusedPrefix_length_le a pairs (show x ≤ a by wr_omega)
      have hle_next := unusedPrefix_length_le a pairs (show x + 1 ≤ a by wr_omega)
      sep_step -- if mem[usedPtr + x] == 0
      · have hnot : (!(pairs.any fun p => p.1 == x || p.2 == x)) = true := by
          rw [hcget, hMget] at hcond
          by_cases h : x ∈ (pairs.flatMap fun p => [p.1, p.2])
          · simp only [h, ↓reduceIte] at hcond; wr_omega
          · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h'; exact h (hmem_iff.mpr h')
        have hsucc : unusedPrefix a pairs (x + 1) = unusedPrefix a pairs x ++ [1, x] := by
          rw [unusedPrefix_succ]; simp only [hnot, ↓reduceIte]
        have hlen_succ : (unusedPrefix a pairs (x + 1)).length = (unusedPrefix a pairs x).length + 2 := by
          rw [hsucc]; simp
        have hrem : (unusedPrefix a pairs a).length - (unusedPrefix a pairs x).length + r =
            2 + ((unusedPrefix a pairs a).length - (unusedPrefix a pairs (x + 1)).length + r) := by
          wr_omega
        sep_apply (congrArg (Assn.tank (outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length)) hrem)
        sep_apply Assn.tank_take (outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length) 2
          ((unusedPrefix a pairs a).length - (unusedPrefix a pairs (x + 1)).length + r)
        sep_apply list_replicate_two (outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length)
        sep_apply (congrArg (fun p => Assn.tank p
            ((unusedPrefix a pairs a).length - (unusedPrefix a pairs (x + 1)).length + r))
          (show outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length + 2 =
            outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs (x + 1)).length by wr_omega))
        sep_step -- mem[pos] := 1
        sep_step -- mem[pos + 1] := x
        have happ : Assn.list (outPtr + 3 + 3 * pairs.length) (unusedPrefix a pairs x) *
            ((outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length ↦ 1) *
              (outPtr + 3 + 3 * pairs.length + (unusedPrefix a pairs x).length + 1 ↦ x)) =
            Assn.list (outPtr + 3 + 3 * pairs.length) (unusedPrefix a pairs (x + 1)) := by
          rw [hsucc, Assn.list_append]; simp [Assn.list_cons, Nat.add_assoc]
        sep_apply happ
        have hcl_eq : clearPrefix M x = clearPrefix M (x + 1) :=
          clearPrefix_eq_of_zero (by wr_omega) (hcget ▸ hcond)
        rw [hcl_eq]
        sep_run -- pos := pos + 2
      · have hnot : (!(pairs.any fun p => p.1 == x || p.2 == x)) = false := by
          rw [hcget, hMget] at hcond
          by_cases h : x ∈ (pairs.flatMap fun p => [p.1, p.2])
          · simp only [Bool.not_eq_false']; exact hmem_iff.mp h
          · simp only [h, ↓reduceIte] at hcond; wr_omega
        have hsucc : unusedPrefix a pairs (x + 1) = unusedPrefix a pairs x := by
          rw [unusedPrefix_succ]; simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        sep_run -- mem[usedPtr + x] := 0
        · rw [clearPrefix_set_zero (by wr_omega)]
        · rw [hsucc]; sep_entail
    · rw [← hMlen, clearPrefix_full, hMlen, Nat.sub_self, Nat.zero_add]
      sep_run
      sep_apply (list_encPairs_eq mPtr pairs).symm
      have hcomb : (outPtr ↦ (a - pairs.length)) * (outPtr + 1 ↦ 0) * (outPtr + 2 ↦ (a - pairs.length)) *
          Assn.list (outPtr + 3) ((pairs.map fun p => [p.1, p.2]).flatMap encList) *
          Assn.list (outPtr + 3 + 3 * pairs.length) (unusedPrefix a pairs a) =
          Assn.list outPtr (matchingConcreteRow a pairs).encode := by
        rw [hrow_split, Assn.list_append, Assn.list_append]
        simp only [Assn.list_cons, Assn.list_nil, mul_one, List.length_append, List.length_cons,
          List.length_nil, hpl_len]
        rw [show outPtr + (1 + 1) = outPtr + 2 by wr_omega,
          show outPtr + (0 + 1 + 1 + 1) = outPtr + 3 by wr_omega,
          show outPtr + (0 + 1 + 1 + 1 + 3 * pairs.length) = outPtr + 3 + 3 * pairs.length by wr_omega]
        ac_rfl
      sep_apply hcomb
      sep_entail
  · unfold encodeOneMatchingRowCost; push_cast; wr_omega

/-- Encode an entire list of partial matchings (`encodeMatchings matchings` at `msPtr`) into
`encodeConcreteRows (matchings.map (matchingConcreteRow a))` at `hp + a`, using `[hp, hp + a)` as
a zeroed scratch array and returning the end pointer. -/
wram_def encodeMatchingRows (oneP : ℕ) (a, msPtr, hp) {
  for x in 0 .. a {
    mem[hp + x] := 0
  }
  K := mem[msPtr]
  mem[hp + a] := K
  rp := msPtr + 1
  pos := hp + a + 1
  for i in 0 .. K {
    k := mem[rp]
    pos := oneP(a, rp, hp, pos)
    rp := rp + 1 + k + k
  }
  return pos
}

def encodeMatchingRowsSpec (w : ℕ) : Spec (ℕ × List (List (ℕ × ℕ)) × ℕ) where
  pre := fun (a, matchings, r) args =>
    ⨆ (msPtr : ℕ) (hp : ℕ),
      let rows := matchings.map (matchingConcreteRow a)
      ⌜args = [a, msPtr, hp] ∧
        (∀ m ∈ matchings, IsPartialMatching a m) ∧
        msPtr + (encodeMatchings matchings).length < 2 ^ w ∧
        hp + a + (encodeConcreteRows rows).length + r < 2 ^ w⌝ *
      Assn.list msPtr (encodeMatchings matchings) *
      Assn.tank hp (a + (encodeConcreteRows rows).length + r)
  post := fun (a, matchings, r) args ret =>
    ⨆ (msPtr : ℕ) (hp : ℕ),
      let rows := matchings.map (matchingConcreteRow a)
      ⌜args = [a, msPtr, hp] ∧
        ret = hp + a + (encodeConcreteRows rows).length⌝ *
      Assn.list msPtr (encodeMatchings matchings) *
      Assn.block hp a *
      Assn.list (hp + a) (encodeConcreteRows rows) *
      Assn.tank (hp + a + (encodeConcreteRows rows).length) r

def encodeMatchingRowsCost (a K : ℕ) : ℕ := 35 * a + (130 * a + 220) * K + 150

theorem encodeMatchingRows_meets {w : ℕ} {p : Program} {f oneP : ℕ} (hw : 2 < 2 ^ w)
    (hproc : p.procs[f]? = some (encodeMatchingRows oneP))
    (hone : Meets w p oneP ((encodeOneMatchingRowSpec w).withCost fun x _ => encodeOneMatchingRowCost x.1)) :
    Meets w p f ((encodeMatchingRowsSpec w).withCost fun x _ =>
      encodeMatchingRowsCost x.1 x.2.1.length) := by
  sep_enter ⟨a, matchings, r⟩ with hms hmsfit hhpfit
  wr_set rows := matchings.map (matchingConcreteRow a)
  have hrows_len : rows.length = matchings.length := List.length_map _
  have henc_len : (encodeConcreteRows rows).length = 1 + (rows.flatMap ConcreteRow.encode).length := by
    simp [encodeConcreteRows]; wr_omega
  have hms_len : (encodeMatchings matchings).length = 1 + (matchings.flatMap encPairs).length := by
    simp [encodeMatchings]; wr_omega
  have hms_eq : Assn.list msPtr (encodeMatchings matchings) =
      (msPtr ↦ matchings.length) * Assn.list (msPtr + 1) (matchings.flatMap encPairs) := by
    simp [encodeMatchings, Assn.list_cons]
  sep_apply hms_eq
  sep_apply Assn.tank_take hp a ((encodeConcreteRows rows).length + r)
  sep_apply (congrArg (Assn.tank (hp + a))
    (show (encodeConcreteRows rows).length + r = 1 + ((rows.flatMap ConcreteRow.encode).length + r) by wr_omega))
  sep_apply Assn.tank_take (hp + a) 1 ((rows.flatMap ConcreteRow.encode).length + r)
  sep_apply (show Assn.list (hp + a) (List.replicate 1 0) = (hp + a ↦ 0) by simp)
  -- Loop 1: zero `[hp .. hp + a)`
  sep_for fun x =>
    ⟨[a, msPtr, hp, x, 0, 0, 0, 0, 0], x ≤ a,
      18 * (a - x) + ((130 * a + 195) * matchings.length + 50),
      [msPtr ↦ matchings.length, Assn.list (msPtr + 1) (matchings.flatMap encPairs),
       Assn.list hp (List.replicate a 0), hp + a ↦ 0,
       Assn.tank (hp + a + 1) ((rows.flatMap ConcreteRow.encode).length + r)]⟩
  · sep_run
  · sep_step -- K := mem[msPtr]
    sep_step -- mem[hp + a] := K
    sep_step -- rp := msPtr + 1
    sep_step -- pos := hp + a + 1
    subst hpos
    have hsplit0_m : Assn.list (msPtr + 1) (matchings.flatMap encPairs) =
        Assn.list (msPtr + 1) ((matchings.take 0).flatMap encPairs) *
        Assn.list (msPtr + 1 + ((matchings.take 0).flatMap encPairs).length)
          ((matchings.drop 0).flatMap encPairs) := by simp
    have hsplit0_r : Assn.tank (hp + a + 1) ((rows.flatMap ConcreteRow.encode).length + r) =
        Assn.list (hp + a + 1) ((rows.take 0).flatMap ConcreteRow.encode) *
        Assn.tank (hp + a + 1 + ((rows.take 0).flatMap ConcreteRow.encode).length)
          (((rows.drop 0).flatMap ConcreteRow.encode).length + r) := by simp
    sep_apply hsplit0_m
    sep_apply hsplit0_r
    sep_for (fun i (k_old : ℕ) =>
      ⟨[a, msPtr, hp, a, matchings.length,
        msPtr + 1 + ((matchings.take i).flatMap encPairs).length,
        hp + a + 1 + ((rows.take i).flatMap ConcreteRow.encode).length,
        i, k_old],
        i ≤ matchings.length,
        (130 * a + 175) * (matchings.length - i) + 20,
        [msPtr ↦ matchings.length,
         Assn.list (msPtr + 1) ((matchings.take i).flatMap encPairs),
         Assn.list (msPtr + 1 + ((matchings.take i).flatMap encPairs).length)
           ((matchings.drop i).flatMap encPairs),
         Assn.list hp (List.replicate a 0),
         hp + a ↦ matchings.length,
         Assn.list (hp + a + 1) ((rows.take i).flatMap ConcreteRow.encode),
         Assn.tank (hp + a + 1 + ((rows.take i).flatMap ConcreteRow.encode).length)
           (((rows.drop i).flatMap ConcreteRow.encode).length + r)]⟩)
      with k_old
    · have hdrop_m : matchings.drop i = (matchings[i]'hhi) :: matchings.drop (i + 1) :=
        List.drop_eq_getElem_cons hhi
      have hdrop_r : rows.drop i = (matchingConcreteRow a (matchings[i]'hhi)) :: rows.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by wr_omega)]; simp [rows]
      have htake_m : matchings.take (i + 1) = matchings.take i ++ [matchings[i]'hhi] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
      have htake_r : rows.take (i + 1) = rows.take i ++ [matchingConcreteRow a (matchings[i]'hhi)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega)]; simp [rows]
      have hmi : IsPartialMatching a (matchings[i]'hhi) := hms _ (List.getElem_mem hhi)
      have hms_split : Assn.list (msPtr + 1 + ((matchings.take i).flatMap encPairs).length)
            ((matchings.drop i).flatMap encPairs) =
          Assn.list (msPtr + 1 + ((matchings.take i).flatMap encPairs).length)
            (encPairs (matchings[i]'hhi)) *
          Assn.list (msPtr + 1 + ((matchings.take (i + 1)).flatMap encPairs).length)
            ((matchings.drop (i + 1)).flatMap encPairs) := by
        rw [hdrop_m, List.flatMap_cons, Assn.list_append, htake_m, List.flatMap_append,
          List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [show msPtr + 1 + ((matchings.take i).flatMap encPairs).length + (encPairs (matchings[i]'hhi)).length =
          msPtr + 1 + (((matchings.take i).flatMap encPairs).length + (encPairs (matchings[i]'hhi)).length) by wr_omega]
      sep_apply hms_split
      have hencP_len : (encPairs (matchings[i]'hhi)).length = 1 + (matchings[i]'hhi).length + (matchings[i]'hhi).length := by
        have := encPairs_length (matchings[i]'hhi); wr_omega
      have hread_k : Assn.list (msPtr + 1 + ((matchings.take i).flatMap encPairs).length)
            (encPairs (matchings[i]'hhi)) =
          (msPtr + 1 + ((matchings.take i).flatMap encPairs).length ↦ (matchings[i]'hhi).length) *
          Assn.list (msPtr + 1 + ((matchings.take i).flatMap encPairs).length + 1)
            (edgeCells (matchings[i]'hhi)) := list_encPairs_eq _ _
      sep_apply hread_k
      sep_step -- k := mem[rp]
      sep_apply hread_k.symm
      have htot_ms : ((matchings.take i).flatMap encPairs).length + (encPairs (matchings[i]'hhi)).length ≤
          (matchings.flatMap encPairs).length := by
        have h1 : matchings = matchings.take i ++ (matchings[i]'hhi :: matchings.drop (i + 1)) := by
          rw [← hdrop_m, List.take_append_drop]
        conv_rhs => rw [h1, List.flatMap_append, List.flatMap_cons]
        simp [List.length_append]
      have htot_r : ((rows.take i).flatMap ConcreteRow.encode).length +
          ((rows.drop i).flatMap ConcreteRow.encode).length =
          (rows.flatMap ConcreteRow.encode).length := by
        rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
      have hdrop_r_len : ((rows.drop i).flatMap ConcreteRow.encode).length =
          (matchingConcreteRow a (matchings[i]'hhi)).encode.length +
          ((rows.drop (i + 1)).flatMap ConcreteRow.encode).length := by
        rw [hdrop_r, List.flatMap_cons, List.length_append]
      sep_apply (congrArg (Assn.tank (hp + a + 1 + ((rows.take i).flatMap ConcreteRow.encode).length))
        (show ((rows.drop i).flatMap ConcreteRow.encode).length + r =
          (matchingConcreteRow a (matchings[i]'hhi)).encode.length +
            (((rows.drop (i + 1)).flatMap ConcreteRow.encode).length + r) by wr_omega))
      sep_step -- pos := oneP(a, rp, hp, pos)
      have hcomb_m : Assn.list (msPtr + 1) ((matchings.take i).flatMap encPairs) *
          Assn.list (msPtr + 1 + ((matchings.take i).flatMap encPairs).length)
            (encPairs (matchings[i]'hhi)) =
          Assn.list (msPtr + 1) ((matchings.take (i + 1)).flatMap encPairs) := by
        rw [htake_m, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Assn.list_append]
      have hcomb_r : Assn.list (hp + a + 1) ((rows.take i).flatMap ConcreteRow.encode) *
          Assn.list (hp + a + 1 + ((rows.take i).flatMap ConcreteRow.encode).length)
            (matchingConcreteRow a (matchings[i]'hhi)).encode =
          Assn.list (hp + a + 1) ((rows.take (i + 1)).flatMap ConcreteRow.encode) := by
        rw [htake_r, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Assn.list_append]
      sep_apply hcomb_m
      sep_apply hcomb_r
      have htake_m_len : ((matchings.take (i + 1)).flatMap encPairs).length =
          ((matchings.take i).flatMap encPairs).length + (encPairs (matchings[i]'hhi)).length := by
        rw [htake_m, List.flatMap_append, List.length_append]; simp
      have htake_r_len : ((rows.take (i + 1)).flatMap ConcreteRow.encode).length =
          ((rows.take i).flatMap ConcreteRow.encode).length +
            (matchingConcreteRow a (matchings[i]'hhi)).encode.length := by
        rw [htake_r, List.flatMap_append, List.length_append]; simp
      sep_run
      · have hlin : (130 * (a : ℤ) + 175) * ((matchings.length : ℤ) - (i : ℤ)) -
            (130 * (a : ℤ) + 175) * ((matchings.length : ℤ) - ((i + 1 : ℕ) : ℤ)) =
            130 * (a : ℤ) + 175 := by push_cast; ring
        unfold encodeOneMatchingRowCost; push_cast; wr_linarith
    · rw [List.take_length, List.drop_length, List.take_of_length_le (by wr_omega),
        List.drop_of_length_le (by wr_omega)]
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_add, Assn.list_nil]
      sep_run
      · sep_apply hms_eq.symm
        sep_apply Assn.list_le_block (a := hp) (List.length_replicate (n := a) (a := 0))
        have hcomb : (hp + a ↦ matchings.length) * Assn.list (hp + a + 1) (rows.flatMap ConcreteRow.encode) =
            Assn.list (hp + a) (encodeConcreteRows rows) := by
          simp [encodeConcreteRows, hrows_len, Assn.list_cons]
        sep_apply hcomb
        rw [show hp + a + 1 + (rows.flatMap ConcreteRow.encode).length =
          hp + a + (encodeConcreteRows rows).length by wr_omega]
        sep_entail
      · change hp + a + 1 + (rows.flatMap ConcreteRow.encode).length =
          hp + a + (encodeConcreteRows rows).length
        wr_omega
  · have hbound : 18 * a + (130 * a + 195) * matchings.length + 50 + (a * 9 + 8) + 30 ≤
        encodeMatchingRowsCost a matchings.length := by
      unfold encodeMatchingRowsCost
      have : (130 * a + 195) * matchings.length ≤ (130 * a + 220) * matchings.length :=
        Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    have hcast : ((18 * a + (130 * a + 195) * matchings.length + 50 + (a * 9 + 8) + 30 : ℕ) : ℤ) ≤
        (encodeMatchingRowsCost a matchings.length : ℤ) := by exact_mod_cast hbound
    simp only [Nat.sub_zero]
    push_cast at hcast ⊢
    wr_linarith

/-! ## 2. Skipping `encLists` blocks (`skipEncLists`) -/

/-- Advance `ptr` past `cnt` length-prefixed word lists. -/
wram_def skipEncLists (ptr, cnt) {
  for i in 0 .. cnt {
    len := mem[ptr]
    ptr := ptr + 1 + len
  }
  return ptr
}

def skipEncListsSpec (w : ℕ) : Spec (List (List ℕ)) where
  pre := fun xss args =>
    ⨆ ptr : ℕ,
      ⌜args = [ptr, xss.length] ∧ ptr + (xss.flatMap encList).length < 2 ^ w⌝ *
      Assn.list ptr (xss.flatMap encList)
  post := fun xss args ret =>
    ⨆ ptr : ℕ,
      ⌜args = [ptr, xss.length] ∧ ret = ptr + (xss.flatMap encList).length⌝ *
      Assn.list ptr (xss.flatMap encList)

def skipEncListsCost (cnt : ℕ) : ℕ := 35 * cnt + 30

theorem skipEncLists_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some skipEncLists) :
    Meets w p f ((skipEncListsSpec w).withCost fun xss _ => skipEncListsCost xss.length) := by
  sep_enter xss with hfit
  have hsp0 : Assn.list ptr (xss.flatMap encList) =
      Assn.list ptr ((xss.take 0).flatMap encList) *
      Assn.list (ptr + ((xss.take 0).flatMap encList).length) ((xss.drop 0).flatMap encList) := by
    simp
  sep_apply hsp0
  sep_for (fun i (len_old : ℕ) =>
    ⟨[ptr + ((xss.take i).flatMap encList).length, xss.length, i, len_old],
      i ≤ xss.length,
      20 * (xss.length - i) + 5,
      [Assn.list ptr ((xss.take i).flatMap encList),
       Assn.list (ptr + ((xss.take i).flatMap encList).length) ((xss.drop i).flatMap encList)]⟩)
    with len_old
  · have hdrop : xss.drop i = (xss[i]'hhi) :: xss.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : xss.take (i + 1) = xss.take i ++ [xss[i]'hhi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    have hsp : Assn.list (ptr + ((xss.take i).flatMap encList).length) ((xss.drop i).flatMap encList) =
        (ptr + ((xss.take i).flatMap encList).length ↦ (xss[i]'hhi).length) *
        Assn.list (ptr + ((xss.take i).flatMap encList).length + 1) (xss[i]'hhi) *
        Assn.list (ptr + ((xss.take (i + 1)).flatMap encList).length) ((xss.drop (i + 1)).flatMap encList) := by
      rw [hdrop, List.flatMap_cons, Assn.list_append, htake, List.flatMap_append,
        List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_assoc]
      simp [encList, Assn.list_cons, mul_assoc]
    sep_apply hsp
    have htot : ((xss.take (i + 1)).flatMap encList).length ≤ (xss.flatMap encList).length := by
      have h1 : (xss.take (i + 1)).flatMap encList ++ (xss.drop (i + 1)).flatMap encList =
          xss.flatMap encList := by rw [← List.flatMap_append, List.take_append_drop]
      have h2 := congrArg List.length h1
      rw [List.length_append] at h2; wr_omega
    have hlen_next : ((xss.take (i + 1)).flatMap encList).length =
        ((xss.take i).flatMap encList).length + (1 + (xss[i]'hhi).length) := by
      rw [htake, List.flatMap_append, List.length_append]; simp [encList]; wr_omega
    sep_step -- len := mem[ptr]
    have hcomb : Assn.list ptr ((xss.take i).flatMap encList) *
        ((ptr + ((xss.take i).flatMap encList).length ↦ (xss[i]'hhi).length) *
          Assn.list (ptr + ((xss.take i).flatMap encList).length + 1) (xss[i]'hhi)) =
        Assn.list ptr ((xss.take (i + 1)).flatMap encList) := by
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Assn.list_append]
      simp [encList, Assn.list_cons]
    sep_apply hcomb
    sep_run -- ptr := ptr + 1 + len
  · rw [List.take_length, List.drop_length]
    simp only [List.flatMap_nil, Assn.list_nil]
    sep_run
  · unfold skipEncListsCost; push_cast; wr_omega

/-! ## 3. Branch-tree subgraph builder (`buildTreeGraph`) -/

/-- The graph on `0 .. G.n - 1` whose edges are `T.map fun e => G.edges.getD e (0, 0)`. -/
def treeGraph (G : Graph) (T : List ℕ) : Graph where
  n := G.n
  edges := T.map fun e => G.edges.getD e (0, 0)

theorem treeGraph_m (G : Graph) (T : List ℕ) : (treeGraph G T).m = T.length := by
  simp [treeGraph, Graph.m]

theorem treeGraph_isValid {G : Graph} (hG : G.IsValid) {T : List ℕ} (hT : ∀ e ∈ T, e < G.m) :
    (treeGraph G T).IsValid := by
  intro e he
  simp only [treeGraph, List.mem_map] at he
  obtain ⟨eid, heid, rfl⟩ := he
  have hlt := hT eid heid
  exact hG _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)

/-- Build `(treeGraph G T).encode` at `h`, reading `G.encode` at `gPtr` and `T` (`tLen` words) at
`tPtr`, returning `h + 2 + 2 * tLen`. -/
wram_def buildTreeGraph (gPtr, tPtr, tLen, h) {
  n := mem[gPtr]
  ePtr := gPtr + 1 + 1
  mem[h] := n
  mem[h + 1] := tLen
  for j in 0 .. tLen {
    eid := mem[tPtr + j]
    u := mem[ePtr + eid + eid]
    v := mem[ePtr + eid + eid + 1]
    mem[h + 1 + 1 + j + j] := u
    mem[h + 1 + 1 + j + j + 1] := v
  }
  return h + 1 + 1 + tLen + tLen
}

def buildTreeGraphSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, T, r) args =>
    ⨆ (gPtr : ℕ) (tPtr : ℕ) (h : ℕ),
      ⌜args = [gPtr, tPtr, T.length, h] ∧
        G.IsValid ∧ (∀ e ∈ T, e < G.m) ∧
        gPtr + 1 + 1 + (G.m + G.m) < 2 ^ w ∧
        h + 1 + 1 + (T.length + T.length) + r < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list tPtr T *
      Assn.tank h (1 + 1 + (T.length + T.length) + r)
  post := fun (G, T, r) args ret =>
    ⨆ (gPtr : ℕ) (tPtr : ℕ) (h : ℕ),
      ⌜args = [gPtr, tPtr, T.length, h] ∧
        ret = h + 1 + 1 + (T.length + T.length)⌝ *
      Assn.list gPtr G.encode * Assn.list tPtr T *
      Assn.list h (treeGraph G T).encode *
      Assn.tank (h + (1 + 1 + (T.length + T.length))) r

def buildTreeGraphCost (tLen : ℕ) : ℕ := 70 * tLen + 70

theorem buildTreeGraph_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildTreeGraph) :
    Meets w p f ((buildTreeGraphSpec w).withCost fun x _ => buildTreeGraphCost x.2.1.length) := by
  sep_enter ⟨G, T, r⟩ with hG hT hgfit hfit
  sep_apply list_encode_eq gPtr G
  sep_apply Assn.tank_take h (1 + 1 + (T.length + T.length)) r
  sep_apply list_replicate_split h (1 + 1) (T.length + T.length)
  sep_apply list_replicate_split h 1 1
  have hrep1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp
  sep_apply hrep1 h
  sep_apply hrep1 (h + 1)
  sep_apply (congrArg (Assn.list (h + 1 + 1)) (padList_nil (T.length + T.length))).symm
  sep_step -- n := mem[gPtr]
  sep_step -- ePtr := gPtr + 1 + 1
  sep_step -- mem[h] := n
  sep_step -- mem[h + 1] := tLen
  sep_for (fun j (st : ℕ × ℕ × ℕ) =>
    ⟨[gPtr, tPtr, T.length, h, G.n, gPtr + 1 + 1, j, st.1, st.2.1, st.2.2],
      j ≤ T.length,
      55 * (T.length - j) + 15,
      [gPtr ↦ G.n, gPtr + 1 ↦ G.m, Assn.list (gPtr + 1 + 1) (edgeCells G.edges),
       Assn.list tPtr T, h ↦ G.n, h + 1 ↦ T.length,
       Assn.list (h + 1 + 1) (padList (T.length + T.length)
         (edgeCells ((T.take j).map fun e => G.edges.getD e (0, 0)))),
       Assn.tank (h + (1 + 1 + (T.length + T.length))) r]⟩)
    with ⟨e_old, u_old, v_old⟩
  · have hlG : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have heid : T[j]'hhi < G.m := hT _ (List.getElem_mem hhi)
    have hU : (edgeCells G.edges)[T[j]'hhi + T[j]'hhi]'(by wr_omega) = (G.edges.getD (T[j]'hhi) (0, 0)).1 :=
      edgeCells_getElem_fst heid _
    have hV : (edgeCells G.edges)[T[j]'hhi + T[j]'hhi + 1]'(by wr_omega) = (G.edges.getD (T[j]'hhi) (0, 0)).2 :=
      edgeCells_getElem_snd heid _
    have htake_l : ((T.take j).map fun e => G.edges.getD e (0, 0)).length = j := by
      rw [List.length_map, List.length_take, Nat.min_eq_left (by wr_omega)]
    have hpad_l : (padList (T.length + T.length)
        (edgeCells ((T.take j).map fun e => G.edges.getD e (0, 0)))).length = T.length + T.length :=
      length_padList (by rw [length_edgeCells, htake_l]; wr_omega)
    have htakeS : (T.take (j + 1)).map (fun e => G.edges.getD e (0, 0)) =
        (T.take j).map (fun e => G.edges.getD e (0, 0)) ++ [G.edges.getD (T[j]'hhi) (0, 0)] := by
      have : T.take (j + 1) = T.take j ++ [T[j]'hhi] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
      rw [this, List.map_append]; rfl
    sep_step -- eid := mem[tPtr + j]
    sep_step -- u := mem[ePtr + eid + eid]
    rw [hU] at hu; subst hu
    sep_step -- v := mem[ePtr + eid + eid + 1]
    rw [hV] at hv; subst hv
    sep_run
    rw [htakeS, ← padList_set_two (by wr_omega), htake_l]
  · rw [List.take_length]
    have hpad_full : padList (T.length + T.length) (edgeCells (T.map fun e => G.edges.getD e (0, 0))) =
        edgeCells (treeGraph G T).edges := by
      unfold padList treeGraph
      have hl : (edgeCells (T.map fun e => G.edges.getD e (0, 0))).length = T.length + T.length := by
        rw [length_edgeCells, List.length_map]
      rw [hl, Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [hpad_full]
    sep_run
    sep_apply (list_encode_eq gPtr G).symm
    have htg : (h ↦ G.n) * (h + 1 ↦ T.length) * Assn.list (h + 1 + 1) (edgeCells (treeGraph G T).edges) =
        Assn.list h (treeGraph G T).encode := by
      rw [list_encode_eq h (treeGraph G T), treeGraph_m]; rfl
    sep_apply htg
    sep_entail
  · unfold buildTreeGraphCost; push_cast; wr_omega

/-! ## 4. BFS with parent & distance pointers (`bfsParentScan`, `bfsParent`) -/

/-- State of parent-tracking BFS on graph `GT`: `(vis, dist, parV, parE, Qs)`. -/
structure ParentBfsState where
  vis : List ℕ
  dist : List ℕ
  parV : List ℕ
  parE : List ℕ
  Qs : List ℕ

/-- One relaxation step in `bfsParentScan` for edge `(v, e)` out of `u`. -/
def relaxParent (u : ℕ) (st : ParentBfsState) (ve : ℕ × ℕ) : ParentBfsState :=
  if st.vis.getD ve.1 0 = 0 then
    { vis := st.vis.set ve.1 1
      dist := st.dist.set ve.1 (st.dist.getD u 0 + 1)
      parV := st.parV.set ve.1 u
      parE := st.parE.set ve.1 ve.2
      Qs := st.Qs ++ [ve.1] }
  else st

/-- Scan a slice of incidences `(v, e)` out of `u`. -/
def scanParent (u : ℕ) (st : ParentBfsState) (incs : List (ℕ × ℕ)) : ParentBfsState :=
  incs.foldl (relaxParent u) st

/-- Well-formedness of a parent-BFS state on `GT` starting at source `s < GT.n`:
every visited vertex `w` is either `s` (with `dist = 0`) or has a visited parent `parV[w]`
at distance `dist[w] - 1` joined by edge `parE[w] < GT.m` in `GT`. -/
structure ParentBfsGood (GT : Graph) (s : ℕ) (st : ParentBfsState) : Prop where
  vis_len : st.vis.length = GT.n
  dist_len : st.dist.length = GT.n
  parV_len : st.parV.length = GT.n
  parE_len : st.parE.length = GT.n
  nodup : st.Qs.Nodup
  q_lt : ∀ v ∈ st.Qs, v < GT.n
  vis_iff : ∀ v < GT.n, st.vis.getD v 0 ≠ 0 ↔ v ∈ st.Qs
  vis_01 : ∀ v < GT.n, st.vis.getD v 0 = 0 ∨ st.vis.getD v 0 = 1
  src_vis : st.vis.getD s 0 = 1
  src_dist : st.dist.getD s 0 = 0
  dist_lt : ∀ v ∈ st.Qs, st.dist.getD v 0 < st.Qs.length
  parent_ok : ∀ v < GT.n, st.vis.getD v 0 ≠ 0 → v ≠ s →
    let pv := st.parV.getD v 0
    let pe := st.parE.getD v 0
    pv < GT.n ∧ st.vis.getD pv 0 ≠ 0 ∧
    st.dist.getD v 0 = st.dist.getD pv 0 + 1 ∧
    pe < GT.m ∧ Joins (GT.edges.getD pe (0, 0)) pv v

theorem ParentBfsGood.q_len_le {GT : Graph} {s : ℕ} {st : ParentBfsState}
    (hg : ParentBfsGood GT s st) : st.Qs.length ≤ GT.n := by
  have h1 : st.Qs.toFinset ⊆ Finset.range GT.n := fun v hv =>
    Finset.mem_range.mpr (hg.q_lt v (List.mem_toFinset.mp hv))
  have h2 := Finset.card_le_card h1
  rwa [List.toFinset_card_of_nodup hg.nodup, Finset.card_range] at h2

theorem ParentBfsGood.q_len_lt {GT : Graph} {s : ℕ} {st : ParentBfsState}
    (hg : ParentBfsGood GT s st) {v : ℕ} (hv : v < GT.n) (h0 : st.vis.getD v 0 = 0) :
    st.Qs.length < GT.n := by
  have hnot : v ∉ st.Qs := fun hm => ((hg.vis_iff v hv).mpr hm) h0
  have hsub : insert v st.Qs.toFinset ⊆ Finset.range GT.n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr hv
    · exact Finset.mem_range.mpr (hg.q_lt x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hnot]), List.toFinset_card_of_nodup hg.nodup,
    Finset.card_range] at hc
  wr_omega

theorem ParentBfsGood.relax {GT : Graph} {s u : ℕ} {st : ParentBfsState}
    (hg : ParentBfsGood GT s st) (hu : u < GT.n) (huV : st.vis.getD u 0 ≠ 0)
    {ve : ℕ × ℕ} (hv : ve.1 < GT.n) (he : ve.2 < GT.m)
    (hjoin : Joins (GT.edges.getD ve.2 (0, 0)) u ve.1) :
    ParentBfsGood GT s (relaxParent u st ve) ∧
    (∀ w, w ∈ st.Qs → w ∈ (relaxParent u st ve).Qs) ∧
    ve.1 ∈ (relaxParent u st ve).Qs := by
  unfold relaxParent
  by_cases h0 : st.vis.getD ve.1 0 = 0
  · simp only [h0, ↓reduceIte]
    have hnot : ve.1 ∉ st.Qs := fun hm => ((hg.vis_iff ve.1 hv).mpr hm) h0
    have hne_s : ve.1 ≠ s := fun h => by subst h; have := hg.src_vis; wr_omega
    have huQ : u ∈ st.Qs := (hg.vis_iff u hu).mp huV
    have hdu : st.dist.getD u 0 < st.Qs.length := hg.dist_lt u huQ
    refine ⟨{
      vis_len := by simp [hg.vis_len]
      dist_len := by simp [hg.dist_len]
      parV_len := by simp [hg.parV_len]
      parE_len := by simp [hg.parE_len]
      nodup := List.nodup_append.mpr ⟨hg.nodup, List.nodup_singleton _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; intro h; subst h; exact hnot hx⟩
      q_lt := fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hg.q_lt w hw
        · exact hv
      vis_iff := fun w hw => by
        simp only [List.mem_append, List.mem_singleton]
        by_cases hwe : w = ve.1
        · subst hwe; rw [getD_set_self (hg.vis_len ▸ hv)]; simp
        · rw [getD_set_ne hwe]; simp only [hg.vis_iff w hw, hwe, or_false]
      vis_01 := fun w hw => by
        by_cases hwe : w = ve.1
        · subst hwe; rw [getD_set_self (hg.vis_len ▸ hv)]; exact Or.inr rfl
        · rw [getD_set_ne hwe]; exact hg.vis_01 w hw
      src_vis := by rw [getD_set_ne hne_s.symm]; exact hg.src_vis
      src_dist := by rw [getD_set_ne hne_s.symm]; exact hg.src_dist
      dist_lt := fun w hw => by
        simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hw ⊢
        rcases hw with hw | rfl
        · have hne : w ≠ ve.1 := fun h => hnot (h ▸ hw)
          rw [getD_set_ne hne]; have := hg.dist_lt w hw; wr_omega
        · rw [getD_set_self (hg.dist_len ▸ hv)]; wr_omega
      parent_ok := fun w hw hwV hwne => by
        by_cases hwe : w = ve.1
        · subst hwe
          dsimp only
          rw [getD_set_self (hg.parV_len ▸ hv), getD_set_self (hg.dist_len ▸ hv),
            getD_set_self (hg.parE_len ▸ hv)]
          have hune : u ≠ ve.1 := fun h => by subst h; exact huV h0
          rw [getD_set_ne hune, getD_set_ne hune]
          exact ⟨hu, huV, rfl, he, hjoin⟩
        · dsimp only at hwV ⊢
          rw [getD_set_ne hwe] at hwV
          rw [getD_set_ne hwe, getD_set_ne hwe, getD_set_ne hwe]
          obtain ⟨hpv, hpvV, hdist, hpe, hj⟩ := hg.parent_ok w hw hwV hwne
          have hpv_ne : st.parV.getD w 0 ≠ ve.1 := fun h => by rw [h] at hpvV; exact hpvV h0
          rw [getD_set_ne hpv_ne, getD_set_ne hpv_ne]
          exact ⟨hpv, hpvV, hdist, hpe, hj⟩
    }, fun w hw => List.mem_append_left _ hw, by simp⟩
  · simp only [h0, ↓reduceIte]
    exact ⟨hg, fun _ h => h, (hg.vis_iff ve.1 hv).mp h0⟩

theorem ParentBfsGood.scan {GT : Graph} {s u : ℕ} {st : ParentBfsState}
    (hGT : GT.IsValid) (hg : ParentBfsGood GT s st) (hu : u < GT.n) (huV : st.vis.getD u 0 ≠ 0)
    {incs : List (ℕ × ℕ)} (hincs : ∀ ve ∈ incs, ve ∈ incidences GT u) :
    ParentBfsGood GT s (scanParent u st incs) ∧
    (∀ w, w ∈ st.Qs → w ∈ (scanParent u st incs).Qs) ∧
    (∀ ve ∈ incs, ve.1 ∈ (scanParent u st incs).Qs) := by
  induction incs generalizing st with
  | nil => exact ⟨hg, fun _ h => h, fun _ h => by simp at h⟩
  | cons ve tl ih =>
    have hve := mem_incidences_iff.mp (hincs ve (List.mem_cons_self ..))
    have hvlt : ve.1 < GT.n := by
      have hmem : GT.edges.getD ve.2 (0, 0) ∈ GT.edges := by
        rw [List.getD_eq_getElem _ _ hve.1]; exact List.getElem_mem hve.1
      rcases hve.2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ (hGT _ hmem).2
      · exact h1 ▸ (hGT _ hmem).1
    obtain ⟨hg1, hmono1, hmem1⟩ := hg.relax hu huV hvlt hve.1 hve.2
    have huV1 : (relaxParent u st ve).vis.getD u 0 ≠ 0 :=
      ((hg1.vis_iff u hu).mpr (hmono1 u ((hg.vis_iff u hu).mp huV)))
    obtain ⟨hg2, hmono2, hmem2⟩ := ih hg1 huV1 (fun x hx => hincs x (List.mem_cons_of_mem _ hx))
    refine ⟨hg2, fun w hw => hmono2 w (hmono1 w hw), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hmono2 _ hmem1
    · exact hmem2 x hx

/-- Full BFS loop invariant for `bfsParent`: `ParentBfsGood`, `hd ≤ Qs.length`, and every vertex in
`Qs.take hd` has all its `GT`-neighbors already in `Qs`. -/
structure ParentBfsInv (GT : Graph) (s hd : ℕ) (st : ParentBfsState) : Prop where
  good : ParentBfsGood GT s st
  hd_le : hd ≤ st.Qs.length
  closed : ∀ i < hd, ∀ v ∈ incNbrList GT (st.Qs.getD i 0), v ∈ st.Qs

theorem parentBfsInv_init {GT : Graph} {s : ℕ} (hs : s < GT.n) :
    ParentBfsInv GT s 0
      { vis := (List.replicate GT.n 0).set s 1
        dist := List.replicate GT.n 0
        parV := List.replicate GT.n 0
        parE := List.replicate GT.n 0
        Qs := [s] } where
  good :=
    { vis_len := by simp
      dist_len := by simp
      parV_len := by simp
      parE_len := by simp
      nodup := List.nodup_singleton s
      q_lt := fun v hv => by simp at hv; exact hv ▸ hs
      vis_iff := fun v hv => by
        by_cases hvs : v = s
        · subst hvs; rw [getD_set_self (by simp [hs])]; simp
        · rw [getD_set_ne hvs, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
          simp [hvs]
      vis_01 := fun v hv => by
        by_cases hvs : v = s
        · subst hvs; rw [getD_set_self (by simp [hs])]; exact Or.inr rfl
        · rw [getD_set_ne hvs, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
          exact Or.inl rfl
      src_vis := by rw [getD_set_self (by simp [hs])]
      src_dist := by rw [List.getD_eq_getElem _ _ (by simp [hs]), List.getElem_replicate]
      dist_lt := fun v hv => by
        simp only [List.mem_singleton] at hv; subst hv
        rw [List.getD_eq_getElem _ _ (by simp [hs]), List.getElem_replicate]; simp
      parent_ok := fun v hv hvV hne => by
        rw [getD_set_ne hne, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate] at hvV
        exact (hvV rfl).elim }
  hd_le := Nat.zero_le _
  closed := fun _ hi => by wr_omega

theorem ParentBfsInv.step {GT : Graph} {s hd : ℕ} {st : ParentBfsState}
    (hGT : GT.IsValid) (hinv : ParentBfsInv GT s hd st) (hlt : hd < st.Qs.length) :
    let u := st.Qs.getD hd 0
    ParentBfsInv GT s (hd + 1) (scanParent u st (incidences GT u)) := by
  dsimp only
  wr_set u := st.Qs.getD hd 0
  have huQ : u ∈ st.Qs := by
    have : u = st.Qs[hd]'hlt := List.getD_eq_getElem _ _ hlt
    rw [this]; exact List.getElem_mem hlt
  have hu : u < GT.n := hinv.good.q_lt u huQ
  have huV : st.vis.getD u 0 ≠ 0 := (hinv.good.vis_iff u hu).mpr huQ
  obtain ⟨hg', hmono, hmem⟩ := hinv.good.scan hGT hu huV (fun _ h => h)
  have hlen_le : st.Qs.length ≤ (scanParent u st (incidences GT u)).Qs.length := by
    have hsub : st.Qs.toFinset ⊆ (scanParent u st (incidences GT u)).Qs.toFinset := fun w hw =>
      List.mem_toFinset.mpr (hmono w (List.mem_toFinset.mp hw))
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hinv.good.nodup, List.toFinset_card_of_nodup hg'.nodup] at hc
  have hprefix : ∀ j < st.Qs.length, (scanParent u st (incidences GT u)).Qs.getD j 0 = st.Qs.getD j 0 := by
    have haux : ∀ (l : List (ℕ × ℕ)) (s0 : ParentBfsState),
        ∃ suf, (scanParent u s0 l).Qs = s0.Qs ++ suf := by
      intro l; induction l with
      | nil => intro s0; exact ⟨[], by simp [scanParent]⟩
      | cons ve tl ih =>
        intro s0
        obtain ⟨suf, hsuf⟩ := ih (relaxParent u s0 ve)
        have hstep : scanParent u s0 (ve :: tl) = scanParent u (relaxParent u s0 ve) tl := rfl
        rw [hstep, hsuf]
        unfold relaxParent
        split_ifs
        · exact ⟨ve.1 :: suf, by simp⟩
        · exact ⟨suf, rfl⟩
    obtain ⟨suf, hsuf⟩ := haux (incidences GT u) st
    intro j hj
    rw [hsuf, List.getD_append _ _ _ _ hj]
  refine ⟨hg', by wr_omega, fun i hi v hv => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
  · rw [hprefix i (by wr_omega)] at hv
    exact hmono v (hinv.closed i hilt v hv)
  · rw [hprefix i hlt] at hv
    simp only [incNbrList, List.mem_map] at hv
    obtain ⟨ve, hve, rfl⟩ := hv
    exact hmem ve hve

/-- When `bfsParent` finishes (`hd = Qs.length`), every vertex reachable from `s` in `GT.adj` is
visited (`vis[w] = 1`), and every visited vertex is reachable from `s` in `GT.adj`. -/
theorem ParentBfsInv.finish_reachable {GT : Graph} {s : ℕ} {st : ParentBfsState}
    (hinv : ParentBfsInv GT s st.Qs.length st) :
    ∀ w < GT.n, st.vis.getD w 0 = 1 ↔ GT.adj.Reachable s w := by
  intro w hw
  constructor
  · intro h1
    have hne : st.vis.getD w 0 ≠ 0 := by wr_omega
    suffices ∀ d v, v < GT.n → st.vis.getD v 0 ≠ 0 → st.dist.getD v 0 = d → GT.adj.Reachable s v by
      exact this _ w hw hne rfl
    intro d
    induction d with
    | zero =>
      intro v hv hvV hd0
      by_cases hvs : v = s
      · subst hvs; exact SimpleGraph.Reachable.refl v
      · obtain ⟨_, _, hdist, _, _⟩ := hinv.good.parent_ok v hv hvV hvs
        wr_omega
    | succ d ih =>
      intro v hv hvV hdS
      have hvs : v ≠ s := fun h => by subst h; have := hinv.good.src_dist; wr_omega
      obtain ⟨hpv, hpvV, hdist, hpe, hj⟩ := hinv.good.parent_ok v hv hvV hvs
      have hreach_p := ih _ hpv hpvV (by wr_omega)
      have hne_pv : st.parV.getD v 0 ≠ v := fun h => by rw [h] at hdist; wr_omega
      have hadj : GT.adj.Adj (st.parV.getD v 0) v :=
        ⟨hne_pv, GT.edges.getD (st.parE.getD v 0) (0, 0),
          by rw [List.getD_eq_getElem _ _ hpe]; exact List.getElem_mem hpe, hj⟩
      exact hreach_p.trans hadj.reachable
  · intro hreach
    obtain ⟨wk⟩ := hreach
    have hstep : ∀ {a b : ℕ}, GT.adj.Walk a b → a ∈ st.Qs → b ∈ st.Qs := by
      intro a b w'
      induction w' with
      | nil => exact id
      | @cons u v _ huv _ ih =>
        intro huQ
        have hvQ : v ∈ st.Qs := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huQ
          have hv_nbr : v ∈ incNbrList GT (st.Qs.getD i 0) := by
            rw [List.getD_eq_getElem _ _ hi]
            exact (adj_iff_mem_incNbrList.mp huv).2
          exact hinv.closed i hi v hv_nbr
        exact ih hvQ
    have hs_lt : s < GT.n := by
      have h := hinv.good.src_vis
      by_contra hge
      have : st.vis.length ≤ s := by rw [hinv.good.vis_len]; wr_omega
      rw [List.getD_eq_default _ _ this] at h; wr_omega
    have hsQ : s ∈ st.Qs := (hinv.good.vis_iff s hs_lt).mp (by rw [hinv.good.src_vis]; wr_omega)
    have hmem : w ∈ st.Qs := hstep wk hsQ
    rcases hinv.good.vis_01 w hw with h0 | h1
    · exact ((hinv.good.vis_iff w hw).mpr hmem h0).elim
    · exact h1

/-- Helper procedure scanning `incidences GT u` in `bfsParent`. -/
wram_def bfsParentScan (o, nb, eb, vis, dist, parV, parE, q, u, tl) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  du := mem[dist + u]
  for j in lo .. hi {
    v := mem[nb + j]
    if mem[vis + v] == 0 {
      mem[vis + v] := 1
      mem[dist + v] := du + 1
      mem[parV + v] := u
      mem[parE + v] := mem[eb + j]
      mem[q + tl] := v
      tl := tl + 1
    }
  }
  return tl
}

def bfsParentScanSpec (w : ℕ) : Spec (Graph × ℕ × ℕ × ParentBfsState) where
  pre := fun (GT, s, u, st) args =>
    ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (visP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ) (qP : ℕ),
      ⌜args = [o, nb, eb, visP, distP, parVP, parEP, qP, u, st.Qs.length] ∧
        GT.IsValid ∧ u < GT.n ∧ st.vis.getD u 0 ≠ 0 ∧ ParentBfsGood GT s st ∧
        GT.n < 2 ^ w⌝ *
      incAssn o nb eb GT *
      Assn.list visP st.vis * Assn.list distP st.dist *
      Assn.list parVP st.parV * Assn.list parEP st.parE *
      Assn.list qP (qcells GT.n st.Qs)
  post := fun (GT, _s, u, st) args ret =>
    ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (visP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ) (qP : ℕ),
      let st' := scanParent u st (incidences GT u)
      ⌜args = [o, nb, eb, visP, distP, parVP, parEP, qP, u, st.Qs.length] ∧
        ret = st'.Qs.length⌝ *
      incAssn o nb eb GT *
      Assn.list visP st'.vis * Assn.list distP st'.dist *
      Assn.list parVP st'.parV * Assn.list parEP st'.parE *
      Assn.list qP (qcells GT.n st'.Qs)

def bfsParentScanCost (deg : ℕ) : ℕ := 65 * deg + 55

theorem bfsParentScan_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some bfsParentScan) :
    Meets w p f ((bfsParentScanSpec w).withCost fun x _ =>
      bfsParentScanCost (incidences x.1 x.2.2.1).length) := by
  sep_enter ⟨GT, s, u, st⟩ with hGT hu huV hgood hnW
  sep_apply (incAssn_eq_lists o nb eb GT)
  have hlo := length_offsets GT.n (incNbrList GT)
  have hltn := length_targets GT.n (incNbrList GT)
  have hlte := length_targets GT.n (incEidList GT)
  have hstart_eq : start (incEidList GT) = start (incNbrList GT) := funext (start_incEidList_eq GT)
  have hO0 : (offsets GT.n (incNbrList GT))[u]'(by wr_omega) = start (incNbrList GT) u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD (incNbrList GT) (by wr_omega)]
  have hO1 : (offsets GT.n (incNbrList GT))[u + 1]'(by wr_omega) =
      start (incNbrList GT) u + (incidences GT u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD (incNbrList GT) (by wr_omega), start_succ,
      length_incNbrList]
  have hdl := hgood.dist_len
  have hdu_get : st.dist[u]'(by wr_omega) = st.dist.getD u 0 := (List.getD_eq_getElem _ _ _).symm
  sep_step -- lo := mem[o + u]
  sep_step -- hi := mem[o + u + 1]
  rw [hO0] at hlo_1; rw [hO1] at hhi; subst hlo_1 hhi
  sep_step -- du := mem[dist + u]
  rw [hdu_get] at hdu; subst hdu
  wr_set base := start (incNbrList GT) u
  wr_set deg := (incidences GT u).length
  have hS0 : scanParent u st ((incidences GT u).take (base - base)) = st := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_for (fun j (v_old : ℕ) =>
    let cur := scanParent u st ((incidences GT u).take (j - base))
    ⟨[o, nb, eb, visP, distP, parVP, parEP, qP, u, cur.Qs.length,
      base, base + deg, st.dist.getD u 0, j, v_old],
      base ≤ j,
      55 * (base + deg - j) + 10,
      [Assn.list o (offsets GT.n (incNbrList GT)),
       Assn.list nb (targets GT.n (incNbrList GT)),
       Assn.list eb (targets GT.n (incEidList GT)),
       Assn.list visP cur.vis, Assn.list distP cur.dist,
       Assn.list parVP cur.parV, Assn.list parEP cur.parE,
       Assn.list qP (qcells GT.n cur.Qs)]⟩)
    with v_old
  · obtain ⟨r, rfl⟩ : ∃ r, j = base + r := ⟨j - base, by wr_omega⟩
    have hr : r < deg := by wr_omega
    have htakeS : (incidences GT u).take (base + r + 1 - base) =
        (incidences GT u).take r ++ [(incidences GT u)[r]'hr] := by
      rw [show base + r + 1 - base = r + 1 by wr_omega, List.take_add_one,
        List.getElem?_eq_getElem hr]; rfl
    have hsub : ∀ ve ∈ (incidences GT u).take r, ve ∈ incidences GT u :=
      fun _ h => List.mem_of_mem_take h
    obtain ⟨hgC, hmonoC, _⟩ := hgood.scan hGT hu huV hsub
    wr_set cur := scanParent u st ((incidences GT u).take r)
    have hcur_dist_u : cur.dist.getD u 0 = st.dist.getD u 0 := by
      have haux : ∀ (l : List (ℕ × ℕ)) (s0 : ParentBfsState),
          s0.vis.length = GT.n → s0.vis.getD u 0 ≠ 0 →
          (scanParent u s0 l).dist.getD u 0 = s0.dist.getD u 0 ∧
          (scanParent u s0 l).vis.length = GT.n ∧
          (scanParent u s0 l).vis.getD u 0 ≠ 0 := by
        intro l; induction l with
        | nil => intro s0 h1 h2; exact ⟨rfl, h1, h2⟩
        | cons ve tl ih =>
          intro s0 h1 h2
          have hstep0 : scanParent u s0 (ve :: tl) = scanParent u (relaxParent u s0 ve) tl := rfl
          rw [hstep0]
          have hstep : (relaxParent u s0 ve).dist.getD u 0 = s0.dist.getD u 0 ∧
              (relaxParent u s0 ve).vis.length = GT.n ∧
              (relaxParent u s0 ve).vis.getD u 0 ≠ 0 := by
            unfold relaxParent
            split_ifs with h0
            · have hne : u ≠ ve.1 := fun h => by subst h; exact h2 h0
              exact ⟨getD_set_ne hne, by simp [h1], by rwa [getD_set_ne hne]⟩
            · exact ⟨rfl, h1, h2⟩
          obtain ⟨a1, a2, a3⟩ := ih _ hstep.2.1 hstep.2.2
          exact ⟨a1.trans hstep.1, a2, a3⟩
      exact (haux _ st hgood.vis_len huV).1
    have hcur_visl := hgC.vis_len
    have hcur_distl := hgC.dist_len
    have hcur_parVl := hgC.parV_len
    have hcur_parEl := hgC.parE_len
    have hcur_ql := length_qcells GT.n cur.Qs
    have hsu := start_succ (incNbrList GT) u
    have hsn := start_mono (incNbrList GT) (show u + 1 ≤ GT.n by wr_omega)
    have hr_nbr : r < (incNbrList GT u).length := by rwa [length_incNbrList]
    have hr_eid : r < (incEidList GT u).length := by rwa [length_incEidList]
    have hTN : (targets GT.n (incNbrList GT))[base + r]'(by wr_omega) = ((incidences GT u)[r]'hr).1 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr_nbr,
        List.getD_eq_getElem _ _ hr_nbr]; simp [incNbrList]
    have hTE : (targets GT.n (incEidList GT))[base + r]'(by rw [hlte, hstart_eq]; wr_omega) =
        ((incidences GT u)[r]'hr).2 := by
      rw [← List.getD_eq_getElem _ 0, show base = start (incEidList GT) u by rw [hstart_eq],
        targets_getD hu hr_eid, List.getD_eq_getElem _ _ hr_eid]; simp [incEidList]
    have hve_mem : ((incidences GT u)[r]'hr).2 < GT.m ∧
        Joins (GT.edges.getD ((incidences GT u)[r]'hr).2 (0, 0)) u ((incidences GT u)[r]'hr).1 := by
      have hm := List.getElem_mem hr
      exact mem_incidences_iff.mp hm
    have hv_lt : ((incidences GT u)[r]'hr).1 < GT.n := by
      have hmem : GT.edges.getD ((incidences GT u)[r]'hr).2 (0, 0) ∈ GT.edges := by
        rw [List.getD_eq_getElem _ _ hve_mem.1]; exact List.getElem_mem hve_mem.1
      rcases hve_mem.2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ (hGT _ hmem).2
      · exact h1 ▸ (hGT _ hmem).1
    have hscanS : scanParent u st ((incidences GT u).take (base + r + 1 - base)) =
        relaxParent u cur ((incidences GT u)[r]'hr) := by
      rw [htakeS]; unfold scanParent; rw [List.foldl_append]; rfl
    rw [Nat.add_sub_cancel_left]
    sep_step -- v := mem[nb + j]
    rw [hTN] at hv; subst hv
    have hvis_get : cur.vis[((incidences GT u)[r]'hr).1]'(by wr_omega) =
        cur.vis.getD ((incidences GT u)[r]'hr).1 0 := (List.getD_eq_getElem _ _ _).symm
    have hv_vis : ((incidences GT u)[r]'hr).1 < cur.vis.length := by wr_omega
    have hv_dist : ((incidences GT u)[r]'hr).1 < cur.dist.length := by wr_omega
    have hv_parV : ((incidences GT u)[r]'hr).1 < cur.parV.length := by wr_omega
    have hv_parE : ((incidences GT u)[r]'hr).1 < cur.parE.length := by wr_omega
    have hbr_eid : base + r < (targets GT.n (incEidList GT)).length := by
      rw [hlte, hstart_eq]; wr_omega
    sep_step -- if mem[vis + v] == 0
    · have h0 : cur.vis.getD ((incidences GT u)[r]'hr).1 0 = 0 := hvis_get ▸ hcond
      have hQlt := hgC.q_len_lt hv_lt h0
      have hQlt_cells : cur.Qs.length < (qcells GT.n cur.Qs).length := by rw [hcur_ql]; exact hQlt
      have hdu_lt : st.dist.getD u 0 < GT.n := by
        have := hgC.dist_lt u (hmonoC u ((hgood.vis_iff u hu).mp huV))
        have := hgC.q_len_le
        wr_omega
      rw [hscanS]
      simp only [relaxParent, h0, ↓reduceIte, hcur_dist_u]
      sep_run
      · change cur.Qs.length + 1 < 2 ^ w; wr_omega
      · rw [hTE]
      · rw [qcells_append GT.n cur.Qs _]
      · simp [cur]
    · have h0 : cur.vis.getD ((incidences GT u)[r]'hr).1 0 ≠ 0 := hvis_get ▸ hcond
      rw [hscanS]
      simp only [relaxParent, h0, ↓reduceIte]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    have hinc : Assn.list o (offsets GT.n (incNbrList GT)) *
        (Assn.list nb (targets GT.n (incNbrList GT)) * Assn.list eb (targets GT.n (incEidList GT))) =
        incAssn o nb eb GT := by
      rw [incAssn_eq_lists, mul_assoc]
    sep_apply hinc
    sep_entail
  all_goals
    first
    | (rw [hS0])
    | (unfold bfsParentScanCost; simp only [Nat.add_sub_cancel_left]; push_cast; wr_omega)

/-- Full parent-tracking BFS from `s` on `incAssn o nb eb GT`, writing `vis, dist, parV, parE, q`
into `5 * GT.n` words at `work` (offsets `0, n, 2n, 3n, 4n`). -/
wram_def bfsParent (scanP : ℕ) (o, nb, eb, n, s, work) {
  vis := work
  dist := work + n
  parV := dist + n
  parE := parV + n
  q := parE + n
  mem[vis + s] := 1
  mem[q] := s
  hd := 0
  tl := 1
  while hd < tl {
    u := mem[q + hd]
    hd := hd + 1
    tl := scanP(o, nb, eb, vis, dist, parV, parE, q, u, tl)
  }
  return tl
}

def bfsParentSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (GT, s, r) args =>
    ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (work : ℕ),
      ⌜args = [o, nb, eb, GT.n, s, work] ∧
        GT.IsValid ∧ s < GT.n ∧
        work + 5 * GT.n + r < 2 ^ w⌝ *
      incAssn o nb eb GT *
      Assn.tank work (5 * GT.n + r)
  post := fun (GT, s, r) args _ =>
    ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (work : ℕ) (st : ParentBfsState),
      ⌜args = [o, nb, eb, GT.n, s, work] ∧
        ParentBfsInv GT s st.Qs.length st⌝ *
      incAssn o nb eb GT *
      Assn.list work st.vis *
      Assn.list (work + GT.n) st.dist *
      Assn.list (work + GT.n + GT.n) st.parV *
      Assn.list (work + GT.n + GT.n + GT.n) st.parE *
      Assn.block (work + GT.n + GT.n + GT.n + GT.n) GT.n *
      Assn.tank (work + 5 * GT.n) r

def bfsParentCost (n m : ℕ) : ℕ := 100 * n + 140 * m + 90

theorem bfsParent_meets {w : ℕ} {p : Program} {f scanP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (bfsParent scanP))
    (hscan : Meets w p scanP ((bfsParentScanSpec w).withCost fun x _ =>
      bfsParentScanCost (incidences x.1 x.2.2.1).length)) :
    Meets w p f ((bfsParentSpec w).withCost fun x _ => bfsParentCost x.1.n x.1.m) := by
  sep_enter ⟨GT, s, r⟩ with hGT hs hfit
  have h5 : 5 * GT.n = GT.n + GT.n + GT.n + GT.n + GT.n := by wr_omega
  sep_apply Assn.tank_take work (5 * GT.n) r
  have hsplit5 : Assn.list work (List.replicate (5 * GT.n) 0) =
      Assn.list work (List.replicate GT.n 0) *
      Assn.list (work + GT.n) (List.replicate GT.n 0) *
      Assn.list (work + GT.n + GT.n) (List.replicate GT.n 0) *
      Assn.list (work + GT.n + GT.n + GT.n) (List.replicate GT.n 0) *
      Assn.list (work + GT.n + GT.n + GT.n + GT.n) (qcells GT.n []) := by
    rw [h5, list_replicate_split, list_replicate_split, list_replicate_split, list_replicate_split,
      qcells_nil]
    ac_rfl
  sep_apply hsplit5
  have hq0 := length_qcells GT.n []
  sep_step -- vis := work
  sep_step -- dist := work + n
  sep_step -- parV := dist + n
  sep_step -- parE := parV + n
  sep_step -- q := parE + n
  sep_step -- mem[vis + s] := 1
  sep_step -- mem[q] := s
  have hq1 : (qcells GT.n []).set 0 s = qcells GT.n [s] := by simpa using qcells_append GT.n [] s
  rw [hq1]
  sep_step -- hd := 0
  sep_step -- tl := 1
  -- Remaining degree sum over unpopped vertices `u ∈ {0..n-1} \ Qs.take hd`:
  let remDeg (hd : ℕ) (Qs : List ℕ) : ℕ :=
    2 * GT.m - ((Qs.take hd).map fun u => (incidences GT u).length).sum
  have hsum_le : ∀ (l : List ℕ), l.Nodup → (∀ u ∈ l, u < GT.n) →
      (l.map fun u => (incidences GT u).length).sum ≤ 2 * GT.m := by
    intro l hnd hlt
    have hsub : l.toFinset ⊆ Finset.range GT.n := fun u hu =>
      Finset.mem_range.mpr (hlt u (List.mem_toFinset.mp hu))
    have h1 : (l.map fun u => (incidences GT u).length).sum =
        ∑ u ∈ l.toFinset, (incidences GT u).length := by
      rw [← List.sum_toFinset _ hnd]
    rw [h1]
    calc ∑ u ∈ l.toFinset, (incidences GT u).length
        ≤ ∑ u ∈ Finset.range GT.n, (incidences GT u).length :=
          Finset.sum_le_sum_of_subset hsub
      _ = start (incNbrList GT) GT.n := by
          clear h1 hsub hlt hnd l
          induction GT.n with
          | zero => simp [start]
          | succ k ih => rw [Finset.sum_range_succ, start_succ, ih, length_incNbrList]
      _ = 2 * GT.m := by
          have := start_incNbrList_eq hGT
          wr_omega
  have hinit := parentBfsInv_init (GT := GT) hs
  let st0 : ParentBfsState :=
    { vis := (List.replicate GT.n 0).set s 1, dist := List.replicate GT.n 0,
      parV := List.replicate GT.n 0, parE := List.replicate GT.n 0, Qs := [s] }
  sep_while (fun (x : ℕ × ParentBfsState × ℕ) =>
    (⟨[o, nb, eb, GT.n, s, work, work, work + GT.n, work + GT.n + GT.n,
       work + GT.n + GT.n + GT.n, work + GT.n + GT.n + GT.n + GT.n,
       x.1, x.2.1.Qs.length, x.2.2],
      ParentBfsInv GT s x.1 x.2.1,
      90 * (GT.n - x.1) + 65 * remDeg x.1 x.2.1.Qs + 25,
      [incAssn o nb eb GT,
       Assn.list work x.2.1.vis,
       Assn.list (work + GT.n) x.2.1.dist,
       Assn.list (work + GT.n + GT.n) x.2.1.parV,
       Assn.list (work + GT.n + GT.n + GT.n) x.2.1.parE,
       Assn.list (work + GT.n + GT.n + GT.n + GT.n) (qcells GT.n x.2.1.Qs),
       Assn.tank (work + 5 * GT.n) r]⟩ : SInv))
    (fun x => GT.n - x.1)
    from (0, st0, 0)
    with ⟨hd, st, u_old⟩
  · have hgood := hinv.good
    have hQle := hgood.q_len_le
    have hql := length_qcells GT.n st.Qs
    have huQ : st.Qs.getD hd 0 ∈ st.Qs := by
      rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
    have hu : st.Qs.getD hd 0 < GT.n := hgood.q_lt _ huQ
    have huV : st.vis.getD (st.Qs.getD hd 0) 0 ≠ 0 := (hgood.vis_iff _ hu).mpr huQ
    have hstep := hinv.step hGT hcond
    dsimp only at hstep
    wr_set u := st.Qs.getD hd 0
    have htakeS : (scanParent u st (incidences GT u)).Qs.take (hd + 1) = st.Qs.take hd ++ [u] := by
      have haux : ∀ (l : List (ℕ × ℕ)) (s0 : ParentBfsState),
          ∃ suf, (scanParent u s0 l).Qs = s0.Qs ++ suf := by
        intro l; induction l with
        | nil => intro s0; exact ⟨[], by simp [scanParent]⟩
        | cons ve tl ih =>
          intro s0
          obtain ⟨suf, hsuf⟩ := ih (relaxParent u s0 ve)
          have hstep0 : scanParent u s0 (ve :: tl) = scanParent u (relaxParent u s0 ve) tl := rfl
          rw [hstep0, hsuf]; unfold relaxParent; split_ifs
          · exact ⟨ve.1 :: suf, by simp⟩
          · exact ⟨suf, rfl⟩
      obtain ⟨suf, hsuf⟩ := haux (incidences GT u) st
      rw [hsuf, List.take_append_of_le_length (by wr_omega), List.take_add_one,
        List.getElem?_eq_getElem hcond, Option.toList_some, ← List.getD_eq_getElem _ 0 hcond]
    have hnd_take : (st.Qs.take (hd + 1)).Nodup := hgood.nodup.sublist (List.take_sublist _ _)
    have hlt_take : ∀ v ∈ st.Qs.take (hd + 1), v < GT.n := fun v hv =>
      hgood.q_lt v (List.mem_of_mem_take hv)
    have hsum_next := hsum_le (st.Qs.take (hd + 1)) hnd_take hlt_take
    have hsum_eq : ((st.Qs.take (hd + 1)).map fun v => (incidences GT v).length).sum =
        ((st.Qs.take hd).map fun v => (incidences GT v).length).sum + (incidences GT u).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond, Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ← List.getD_eq_getElem _ 0 hcond]
    have hrem_eq : remDeg (hd + 1) (scanParent (st.Qs.getD hd 0) st (incidences GT (st.Qs.getD hd 0))).Qs =
        remDeg hd st.Qs - (incidences GT (st.Qs.getD hd 0)).length := by
      simp only [remDeg, show u = st.Qs.getD hd 0 from rfl] at htakeS ⊢
      rw [htakeS, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      wr_omega
    have hdu_le_rem : (incidences GT (st.Qs.getD hd 0)).length ≤ remDeg hd st.Qs := by
      dsimp only [remDeg, u] at hsum_next hsum_eq ⊢; wr_omega
    sep_step -- u := mem[q + hd]
    rw [qcells_getElem] at hu_1; subst hu_1
    sep_step -- hd := hd + 1
    sep_step -- tl := scanP(...)
    · simp only [bfsParentScanCost, hrem_eq]; push_cast; wr_omega
  · obtain rfl : hd = st.Qs.length := by have := hinv.hd_le; wr_omega
    have hQle := hinv.good.q_len_le
    sep_apply Assn.qcells_le_block (work + GT.n + GT.n + GT.n + GT.n) GT.n st.Qs
    sep_run
  · simp only [remDeg, List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero, bfsParentCost]
    push_cast; wr_omega

/-! ## 5. Backtracking a simple path from `(parV, parE)` (`backtrackTreePath`, `extractOneTreePath`) -/

/-- Pure backtracking of `k` steps from `cur` along `parV` / `parE` (mapped through `T`),
building the suffix of `verts` (length `k + 1`) and `edges` (length `k`). -/
def backVerts (parV : List ℕ) (cur : ℕ) : ℕ → List ℕ
  | 0 => [cur]
  | k + 1 => backVerts parV (parV.getD cur 0) k ++ [cur]

def backEdges (T parV parE : List ℕ) (cur : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => backEdges T parV parE (parV.getD cur 0) k ++ [T.getD (parE.getD cur 0) 0]

def backPath (T parV parE : List ℕ) (t d : ℕ) : Path :=
  ⟨backVerts parV t d, backEdges T parV parE t d⟩

theorem length_backVerts (parV : List ℕ) (cur d : ℕ) : (backVerts parV cur d).length = d + 1 := by
  induction d generalizing cur with
  | zero => rfl
  | succ k ih => simp [backVerts, ih]

theorem length_backEdges (T parV parE : List ℕ) (cur d : ℕ) :
    (backEdges T parV parE cur d).length = d := by
  induction d generalizing cur with
  | zero => rfl
  | succ k ih => simp [backEdges, ih]

/-- Backtracking from any visited vertex `t` of distance `d` in `ParentBfsGood (treeGraph G T) s st`
yields a valid simple `Path` in `G` from `s` to `t` using only edges in `T` and vertices visited
in `st` (hence in `B` whenever every edge of `T` lies inside `B`). -/
theorem backPath_spec {G : Graph} {T : List ℕ} (hT : ∀ e ∈ T, e < G.m)
    {s : ℕ} {st : ParentBfsState} (hg : ParentBfsGood (treeGraph G T) s st)
    {t : ℕ} (ht : t < G.n) (htV : st.vis.getD t 0 ≠ 0) :
    let P := backPath T st.parV st.parE t (st.dist.getD t 0)
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    P.first = s ∧ P.last = t ∧
    (∀ v ∈ P.verts, v < G.n ∧ st.vis.getD v 0 ≠ 0) ∧
    (∀ e ∈ P.edges, e ∈ T) := by
  -- Prove by induction on `d = st.dist.getD t 0` the stronger property that `st.dist` along
  -- `backVerts st.parV t d` is literally `0, 1, ..., d` (giving `Nodup` for free!).
  have hmain : ∀ d t, t < G.n → st.vis.getD t 0 ≠ 0 → st.dist.getD t 0 = d →
      let P := backPath T st.parV st.parE t d
      P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
      P.first = s ∧ P.last = t ∧
      (∀ v ∈ P.verts, v < G.n ∧ st.vis.getD v 0 ≠ 0 ∧ st.dist.getD v 0 ≤ d) ∧
      (∀ e ∈ P.edges, e ∈ T) := by
    intro d
    induction d with
    | zero =>
      intro t ht htV hd0
      have hts : t = s := by
        by_contra hne
        obtain ⟨_, _, hdist, _, _⟩ := hg.parent_ok t ht htV hne
        wr_omega
      subst hts
      refine ⟨⟨by simp [backPath, backVerts], List.nodup_singleton _, rfl,
        fun v hv => by simp [backPath, backVerts] at hv; exact hv ▸ ht, fun i => Fin.elim0 i⟩,
        rfl, rfl, fun v hv => by
          simp [backPath, backVerts] at hv; subst hv; exact ⟨ht, htV, by wr_omega⟩,
        fun _ h => by simp [backPath, backEdges] at h⟩
    | succ k ih =>
      intro t ht htV hdS
      have hne_s : t ≠ s := fun h => by subst h; have := hg.src_dist; wr_omega
      obtain ⟨hpv, hpvV, hdist, hpe, hjoin⟩ := hg.parent_ok t ht htV hne_s
      have hpeT : st.parE.getD t 0 < T.length := by rwa [treeGraph_m] at hpe
      have he_mem : T.getD (st.parE.getD t 0) 0 ∈ T := by
        rw [List.getD_eq_getElem _ _ hpeT]; exact List.getElem_mem hpeT
      have he_lt : T.getD (st.parE.getD t 0) 0 < G.m := hT _ he_mem
      have hedge_eq : (treeGraph G T).edges.getD (st.parE.getD t 0) (0, 0) =
          G.edges.getD (T.getD (st.parE.getD t 0) 0) (0, 0) := by
        simp only [treeGraph]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hpeT), List.getElem_map,
          ← List.getD_eq_getElem _ 0 hpeT]
      rw [hedge_eq] at hjoin
      obtain ⟨hP, hPf, hPl, hPv, hPe⟩ := ih (st.parV.getD t 0) hpv hpvV (by wr_omega)
      wr_set P0 := backPath T st.parV st.parE (st.parV.getD t 0) k
      have ht_not_mem : t ∉ P0.verts := fun hm => by
        have := (hPv t hm).2.2; wr_omega
      have hlen0 : P0.verts.length = k + 1 := length_backVerts _ _ _
      have hlenE0 : P0.edges.length = k := length_backEdges _ _ _ _ _
      have hP0_last : P0.verts.getD k 0 = st.parV.getD t 0 := by
        have h1 : P0.verts.getLastD 0 = st.parV.getD t 0 := hPl
        have h2 : P0.verts.getLastD 0 = P0.verts.getD (P0.verts.length - 1) 0 := by
          have hne := hP.1
          generalize P0.verts = l at hne ⊢
          induction l using List.reverseRecOn with
          | nil => exact (hne rfl).elim
          | append_singleton init b _ => simp
        rw [h2, hlen0, Nat.add_sub_cancel] at h1
        exact h1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [backPath, backVerts],
          List.nodup_append.mpr ⟨hP.2.1, List.nodup_singleton _, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; intro h; subst h; exact ht_not_mem hx⟩,
          by simp [backPath, length_backVerts, length_backEdges], ?_, ?_⟩
        · intro v hv
          simp only [backPath, backVerts, List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact hP.2.2.2.1 v hv
          · exact ht
        · intro ⟨idx, hidx⟩
          have hidx' : idx < k + 1 := by simpa [backPath, length_backEdges] using hidx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx' with hilt | hkeq
          · obtain ⟨hgm, _, hj0⟩ := hP.2.2.2.2 ⟨idx, by wr_omega⟩
            have he_eq : (backEdges T st.parV st.parE t (k + 1))[idx]'hidx = P0.edges[idx]'(by wr_omega) := by
              simp only [backEdges, P0, backPath]
              rw [List.getElem_append_left (by rw [length_backEdges]; wr_omega)]
            have hgm' : (backEdges T st.parV st.parE t (k + 1))[idx]'hidx < G.m := by
              rw [he_eq]; exact hgm
            refine ⟨hgm', hgm', ?_⟩
            have hv1 : (backVerts st.parV t (k + 1)).getD idx 0 = P0.verts.getD idx 0 := by
              simp only [backVerts, P0, backPath]
              rw [List.getD_append _ _ _ _ (by rw [length_backVerts]; wr_omega)]
            have hv2 : (backVerts st.parV t (k + 1)).getD (idx + 1) 0 = P0.verts.getD (idx + 1) 0 := by
              simp only [backVerts, P0, backPath]
              rw [List.getD_append _ _ _ _ (by rw [length_backVerts]; wr_omega)]
            simp only [backPath, hv1, hv2]
            have hge : G.edge ⟨(backEdges T st.parV st.parE t (k + 1))[idx]'hidx, hgm'⟩ =
                G.edge ⟨P0.edges[idx]'(by wr_omega), hgm⟩ := by
              congr 1; exact Fin.ext he_eq
            change Joins (G.edge ⟨(backEdges T st.parV st.parE t (k + 1))[idx]'hidx, hgm'⟩) _ _
            rw [hge]; exact hj0
          · subst hkeq
            have he_eq : (backEdges T st.parV st.parE t (idx + 1))[idx]'hidx = T.getD (st.parE.getD t 0) 0 := by
              simp [backEdges, length_backEdges]
            have he_lt' : (backEdges T st.parV st.parE t (idx + 1))[idx]'hidx < G.m := by
              rw [he_eq]; exact he_lt
            refine ⟨he_lt', he_lt', ?_⟩
            have hv1 : (backVerts st.parV t (idx + 1)).getD idx 0 = st.parV.getD t 0 := by
              simp only [backVerts]
              rw [List.getD_append _ _ _ _ (by rw [length_backVerts]; wr_omega)]
              exact hP0_last
            have hv2 : (backVerts st.parV t (idx + 1)).getD (idx + 1) 0 = t := by
              simp only [backVerts]
              rw [List.getD_append_right _ _ _ _ (by rw [length_backVerts]), length_backVerts, Nat.sub_self]
              rfl
            simp only [backPath, hv1, hv2]
            change Joins (G.edge ⟨(backEdges T st.parV st.parE t (idx + 1))[idx]'hidx, he_lt'⟩) _ _
            unfold Graph.edge
            rw [← List.getD_eq_getElem G.edges (0, 0) he_lt', he_eq]
            exact hjoin
      · unfold Path.first backPath backVerts
        have hne0 : (backVerts st.parV (st.parV.getD t 0) k) ≠ [] := hP.1
        cases h0 : backVerts st.parV (st.parV.getD t 0) k with
        | nil => exact (hne0 h0).elim
        | cons a tl =>
          simp only [List.cons_append]
          dsimp only [Path.first, P0, backPath] at hPf
          rw [h0] at hPf
          exact hPf
      · simp [Path.last, backPath, backVerts]
      · intro v hv
        simp only [backPath, backVerts, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · obtain ⟨a1, a2, a3⟩ := hPv v hv; exact ⟨a1, a2, by wr_omega⟩
        · exact ⟨ht, htV, by wr_omega⟩
      · intro e he
        simp only [backPath, backEdges, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hPe e he
        · exact he_mem
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain (st.dist.getD t 0) t ht htV rfl
  exact ⟨h1, h2, h3, fun v hv => ⟨(h4 v hv).1, (h4 v hv).2.1⟩, h5⟩

/-- Write `Path.encode (backPath T parV parE t d)` directly at `outPos` in `O(d + 1)` steps,
returning `outPos + d + d + 3`. -/
wram_def backtrackTreePath (tPtr, parV, parE, t, d, outPos) {
  mem[outPos] := d + 1
  mem[outPos + 1 + d] := t
  mem[outPos + d + 2] := d
  cur := t
  for step in 0 .. d {
    idx := d - 1 - step
    eIdx := mem[parE + cur]
    mem[outPos + d + 3 + idx] := mem[tPtr + eIdx]
    cur := mem[parV + cur]
    mem[outPos + 1 + idx] := cur
  }
  return outPos + d + d + 3
}

def backtrackTreePathSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ParentBfsState × ℕ × ℕ) where
  pre := fun (G, T, s, st, t, r) args =>
    ⨆ (tPtr : ℕ) (parVP : ℕ) (parEP : ℕ) (outPos : ℕ),
      let d := st.dist.getD t 0
      ⌜args = [tPtr, parVP, parEP, t, d, outPos] ∧
        (∀ e ∈ T, e < G.m) ∧ ParentBfsGood (treeGraph G T) s st ∧
        t < G.n ∧ st.vis.getD t 0 ≠ 0 ∧
        outPos + (d + d + 3) + r < 2 ^ w⌝ *
      Assn.list tPtr T * Assn.list parVP st.parV * Assn.list parEP st.parE *
      Assn.tank outPos (d + d + 3 + r)
  post := fun (_G, T, _s, st, t, r) args ret =>
    ⨆ (tPtr : ℕ) (parVP : ℕ) (parEP : ℕ) (outPos : ℕ),
      let d := st.dist.getD t 0
      let P := backPath T st.parV st.parE t d
      ⌜args = [tPtr, parVP, parEP, t, d, outPos] ∧
        ret = outPos + P.encode.length⌝ *
      Assn.list tPtr T * Assn.list parVP st.parV * Assn.list parEP st.parE *
      Assn.list outPos P.encode *
      Assn.tank (outPos + P.encode.length) r

def backtrackTreePathCost (d : ℕ) : ℕ := 65 * d + 65

/-- Pure `k`-step ancestor of `t` along `parV`. -/
def parStep (parV : List ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | k + 1 => parV.getD (parStep parV t k) 0

private theorem parStep_succ_left (parV : List ℕ) (t k : ℕ) :
    parStep parV t (k + 1) = parStep parV (parV.getD t 0) k := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    change parV.getD (parStep parV t (m + 1)) 0 = parV.getD (parStep parV (parV.getD t 0) m) 0
    rw [ihm]

private theorem backVerts_split (parV : List ℕ) (t d k : ℕ) (hk : k ≤ d) :
    backVerts parV t d =
      backVerts parV (parStep parV t k) (d - k) ++
      ((backVerts parV t d).drop (d - k + 1)) := by
  induction k generalizing d t with
  | zero =>
    simp [parStep, List.drop_of_length_le (show (backVerts parV t d).length ≤ d + 1 by
      rw [length_backVerts])]
  | succ k ih =>
    cases d with
    | zero => wr_omega
    | succ d' =>
      have h1 := ih (parV.getD t 0) d' (by wr_omega)
      rw [parStep_succ_left]
      simp only [Nat.succ_sub_succ_eq_sub, backVerts]
      rw [List.drop_append_of_le_length (by rw [length_backVerts]; wr_omega), ← List.append_assoc, ← h1]

private theorem backEdges_getElem (T parV parE : List ℕ) (t d step : ℕ) (hstep : step < d) :
    (backEdges T parV parE t d)[d - 1 - step]'(by rw [length_backEdges]; wr_omega) =
      T.getD (parE.getD (parStep parV t step) 0) 0 := by
  induction step generalizing d t with
  | zero =>
    cases d with
    | zero => wr_omega
    | succ d' => simp [backEdges, parStep, length_backEdges]
  | succ k ih =>
    cases d with
    | zero => wr_omega
    | succ d' =>
      rw [parStep_succ_left]
      simp only [backEdges]
      rw [List.getElem_append_left (by rw [length_backEdges]; wr_omega)]
      convert ih (parV.getD t 0) d' (by wr_omega) using 2
      wr_omega

theorem backtrackTreePath_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some backtrackTreePath) :
    Meets w p f ((backtrackTreePathSpec w).withCost fun x _ =>
      backtrackTreePathCost (x.2.2.2.1.dist.getD x.2.2.2.2.1 0)) := by
  sep_enter ⟨G, T, s, st, t, r⟩ with hT hgood ht htV hfit
  wr_set d := st.dist.getD t 0
  wr_set P := backPath T st.parV st.parE t d
  have hPv_len : P.verts.length = d + 1 := length_backVerts _ _ _
  have hPe_len : P.edges.length = d := length_backEdges _ _ _ _ _
  have hPenc_len : P.encode.length = d + d + 3 := by
    simp [Path.encode, encList, hPv_len, hPe_len]; wr_omega
  have hpar_inv : ∀ step ≤ d,
      parStep st.parV t step < G.n ∧
      st.vis.getD (parStep st.parV t step) 0 ≠ 0 ∧
      st.dist.getD (parStep st.parV t step) 0 = d - step := by
    intro step hstep
    induction step with
    | zero => exact ⟨ht, htV, by simp [parStep, d]⟩
    | succ k ih =>
      obtain ⟨hk_lt, hk_v, hk_d⟩ := ih (by wr_omega)
      have hne_s : parStep st.parV t k ≠ s := fun h => by
        rw [h, hgood.src_dist] at hk_d; wr_omega
      obtain ⟨hpv, hpvV, hdist, _, _⟩ := hgood.parent_ok _ hk_lt hk_v hne_s
      exact ⟨hpv, hpvV, by simp only [parStep]; wr_omega⟩
  let vBuf (step : ℕ) : List ℕ :=
    List.replicate (d - step) 0 ++ (backVerts st.parV t d).drop (d - step)
  let eBuf (step : ℕ) : List ℕ :=
    List.replicate (d - step) 0 ++ (backEdges T st.parV st.parE t d).drop (d - step)
  have hvBuf_len : ∀ step ≤ d, (vBuf step).length = d + 1 := fun step hstep => by
    simp only [vBuf, List.length_append, List.length_replicate, List.length_drop, length_backVerts]; wr_omega
  have heBuf_len : ∀ step ≤ d, (eBuf step).length = d := fun step hstep => by
    simp only [eBuf, List.length_append, List.length_replicate, List.length_drop, length_backEdges]; wr_omega
  have hvBuf0 : (List.replicate (d + 1) 0).set d t = vBuf 0 := by
    apply List.ext_getElem (by rw [List.length_set, List.length_replicate, hvBuf_len 0 (Nat.zero_le _)])
    intro i hi _
    have hid : i < d + 1 := by simpa using hi
    rw [List.getElem_set]
    by_cases hdi : d = i
    · subst hdi
      have hlast : ∀ m, (backVerts st.parV t m)[m]'(by rw [length_backVerts]; wr_omega) = t := fun m => by
        cases m with
        | zero => rfl
        | succ m' => simp [backVerts, length_backVerts]
      simp [vBuf, hlast d]
    · simp only [hdi, ↓reduceIte, vBuf, Nat.sub_zero]
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_replicate, List.getElem_replicate]
  have heBuf0 : List.replicate d 0 = eBuf 0 := by
    simp only [eBuf, Nat.sub_zero, List.drop_of_length_le (show (backEdges T st.parV st.parE t d).length ≤ d by
      rw [length_backEdges]), List.append_nil]
  have hbv_get : ∀ step (hstep : step ≤ d),
      (backVerts st.parV t d)[d - step]'(by rw [length_backVerts]; wr_omega) = parStep st.parV t step := by
    intro step hstep
    have hsp := backVerts_split st.parV t d step hstep
    have hlast : ∀ u m, (backVerts st.parV u m)[m]'(by rw [length_backVerts]; wr_omega) = u := by
      intro u m; cases m with
      | zero => rfl
      | succ m' => simp [backVerts, length_backVerts]
    have h1 : (backVerts st.parV t d)[d - step]'(by rw [length_backVerts]; wr_omega) =
        (backVerts st.parV (parStep st.parV t step) (d - step) ++
          (backVerts st.parV t d).drop (d - step + 1))[d - step]'(by rw [← hsp, length_backVerts]; wr_omega) := by
      congr 1
    rw [h1, List.getElem_append_left (by rw [length_backVerts]; wr_omega), hlast]
  have hbe_get : ∀ step (hstep : step < d),
      (backEdges T st.parV st.parE t d)[d - 1 - step]'(by rw [length_backEdges]; wr_omega) =
        T.getD (st.parE.getD (parStep st.parV t step) 0) 0 :=
    fun step hstep => backEdges_getElem T st.parV st.parE t d step hstep
  sep_apply Assn.tank_take outPos (d + d + 3) r
  have hsplit_out : Assn.list outPos (List.replicate (d + d + 3) 0) =
      (outPos ↦ 0) * Assn.list (outPos + 1) (List.replicate (d + 1) 0) *
      (outPos + d + 2 ↦ 0) * Assn.list (outPos + d + 3) (List.replicate d 0) := by
    rw [show d + d + 3 = (1 + (d + 1) + 1) + d by wr_omega, list_replicate_split,
      list_replicate_split, list_replicate_split]
    simp only [List.replicate_one, Assn.list_cons, Assn.list_nil, mul_one,
      show outPos + (1 + (d + 1) + 1) = outPos + d + 3 by wr_omega,
      show outPos + (1 + (d + 1)) = outPos + d + 2 by wr_omega]
  sep_apply hsplit_out
  sep_step -- mem[outPos] := d + 1
  sep_step -- mem[outPos + 1 + d] := t
  rw [hvBuf0]
  sep_step -- mem[outPos + d + 2] := d
  rw [heBuf0]
  sep_step -- cur := t
  sep_for (fun step (st_l : ℕ × ℕ) =>
    ⟨[tPtr, parVP, parEP, t, d, outPos, parStep st.parV t step, step, st_l.1, st_l.2],
      step ≤ d,
      45 * (d - step) + 10,
      [Assn.list tPtr T, Assn.list parVP st.parV, Assn.list parEP st.parE,
       outPos ↦ (d + 1), Assn.list (outPos + 1) (vBuf step),
       outPos + d + 2 ↦ d, Assn.list (outPos + d + 3) (eBuf step),
       Assn.tank (outPos + (d + d + 3)) r]⟩)
    with ⟨idx_old, eIdx_old⟩
  · obtain ⟨hcur_lt, hcur_v, hcur_d⟩ := hpar_inv step (by wr_omega)
    have hcur_ne_s : parStep st.parV t step ≠ s := fun h => by
      rw [h, hgood.src_dist] at hcur_d; wr_omega
    obtain ⟨_, _, _, hpe_lt, _⟩ := hgood.parent_ok _ hcur_lt hcur_v hcur_ne_s
    have hpeT : st.parE.getD (parStep st.parV t step) 0 < T.length := by rwa [treeGraph_m] at hpe_lt
    have hparVl : st.parV.length = G.n := hgood.parV_len
    have hparEl : st.parE.length = G.n := hgood.parE_len
    have hvbl := hvBuf_len step (by wr_omega)
    have hebl := heBuf_len step (by wr_omega)
    have hpE_get : st.parE[parStep st.parV t step]'(by wr_omega) = st.parE.getD (parStep st.parV t step) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hpV_get : st.parV[parStep st.parV t step]'(by wr_omega) = st.parV.getD (parStep st.parV t step) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hT_get : T[st.parE.getD (parStep st.parV t step) 0]'hpeT =
        T.getD (st.parE.getD (parStep st.parV t step) 0) 0 := (List.getD_eq_getElem _ _ _).symm
    have heBuf_set : (eBuf step).set (d - 1 - step)
        (T.getD (st.parE.getD (parStep st.parV t step) 0) 0) = eBuf (step + 1) := by
      apply List.ext_getElem
      · rw [List.length_set, hebl, heBuf_len (step + 1) (by wr_omega)]
      · intro i hi _
        have hid : i < d := by rw [List.length_set, hebl] at hi; exact hi
        rw [List.getElem_set]
        by_cases heq : d - 1 - step = i
        · subst heq
          simp only [↓reduceIte, eBuf]
          rw [List.getElem_append_right (by rw [List.length_replicate]; wr_omega)]
          simp only [List.getElem_drop, List.length_replicate]
          convert (hbe_get step hhi).symm using 2; wr_omega
        · simp only [heq, ↓reduceIte, eBuf]
          by_cases hlt : i < d - (step + 1)
          · rw [List.getElem_append_left (by rw [List.length_replicate]; wr_omega), List.getElem_replicate,
              List.getElem_append_left (by rw [List.length_replicate]; wr_omega), List.getElem_replicate]
          · rw [List.getElem_append_right (by rw [List.length_replicate]; wr_omega),
              List.getElem_append_right (by rw [List.length_replicate]; wr_omega)]
            simp only [List.getElem_drop, List.length_replicate]
            congr 1; wr_omega
    have hvBuf_set : (vBuf step).set (d - 1 - step) (parStep st.parV t (step + 1)) = vBuf (step + 1) := by
      apply List.ext_getElem
      · rw [List.length_set, hvbl, hvBuf_len (step + 1) (by wr_omega)]
      · intro i hi _
        have hid : i < d + 1 := by rw [List.length_set, hvbl] at hi; exact hi
        rw [List.getElem_set]
        by_cases heq : d - 1 - step = i
        · subst heq
          simp only [↓reduceIte, vBuf]
          rw [List.getElem_append_right (by rw [List.length_replicate]; wr_omega)]
          simp only [List.getElem_drop, List.length_replicate]
          convert (hbv_get (step + 1) (by wr_omega)).symm using 2; wr_omega
        · simp only [heq, ↓reduceIte, vBuf]
          by_cases hlt : i < d - (step + 1)
          · rw [List.getElem_append_left (by rw [List.length_replicate]; wr_omega), List.getElem_replicate,
              List.getElem_append_left (by rw [List.length_replicate]; wr_omega), List.getElem_replicate]
          · rw [List.getElem_append_right (by rw [List.length_replicate]; wr_omega),
              List.getElem_append_right (by rw [List.length_replicate]; wr_omega)]
            simp only [List.getElem_drop, List.length_replicate]
            congr 1; wr_omega
    sep_step -- idx := d - 1 - step
    subst hidx
    sep_step -- eIdx := mem[parE + cur]
    rw [hpE_get] at heIdx; subst heIdx
    sep_step -- mem[outPos + d + 3 + idx] := mem[tPtr + eIdx]
    rw [hT_get, heBuf_set]
    sep_step -- cur := mem[parV + cur]
    rw [hpV_get] at hcur; subst hcur
    sep_step -- mem[outPos + 1 + idx] := cur
  · have hvF : vBuf d = P.verts := by simp [vBuf, P, backPath]
    have heF : eBuf d = P.edges := by simp [eBuf, P, backPath]
    rw [hvF, heF]
    sep_run
    · have hcomb : (outPos ↦ (d + 1)) * Assn.list (outPos + 1) P.verts *
          (outPos + d + 2 ↦ d) * Assn.list (outPos + d + 3) P.edges =
          Assn.list outPos P.encode := by
        simp only [Path.encode, encList, hPv_len, hPe_len, Assn.list_append, Assn.list_cons,
          List.length_cons]
        rw [show outPos + (d + 1 + 1) = outPos + d + 2 by wr_omega,
          show outPos + d + 2 + 1 = outPos + d + 3 by wr_omega]
        ac_rfl
      sep_apply hcomb
      rw [← hPenc_len]
      sep_entail
    · change outPos + d + d + 3 = outPos + P.encode.length; wr_omega
  · unfold backtrackTreePathCost; push_cast; wr_omega

/-! ## 6. Remapping path edge IDs from `cropGraph` to `S.graph` (`remapTxEdges`) -/

/-- Copy `Transaction.encode ⟨Ps⟩` at `txPtr` to `outPtr`, replacing each edge ID `e` with
`origE[e]`, returning the end pointer `outPtr + (Transaction.encode ⟨Ps.map (liftPath origE)⟩).length`. -/
wram_def remapTxEdges (txPtr, origEPtr, outPtr) {
  k := mem[txPtr]
  mem[outPtr] := k
  rp := txPtr + 1
  wp := outPtr + 1
  for i in 0 .. k {
    vLen := mem[rp]
    mem[wp] := vLen
    rp := rp + 1
    wp := wp + 1
    for j in 0 .. vLen {
      mem[wp + j] := mem[rp + j]
    }
    rp := rp + vLen
    wp := wp + vLen
    eLen := mem[rp]
    mem[wp] := eLen
    rp := rp + 1
    wp := wp + 1
    for j in 0 .. eLen {
      mem[wp + j] := mem[origEPtr + mem[rp + j]]
    }
    rp := rp + eLen
    wp := wp + eLen
  }
  return wp
}

theorem liftPath_encode_length (origE : List ℕ) (P : Path) :
    (liftPath origE P).encode.length = P.encode.length := by
  simp [liftPath, Path.encode, encList]

theorem remapTx_encode_length (origE : List ℕ) (Ps : List Path) :
    (Transaction.encode ⟨Ps.map (liftPath origE)⟩).length = (Transaction.encode ⟨Ps⟩).length := by
  simp only [Transaction.encode, List.length_cons, List.length_flatMap, List.map_map]
  congr 1
  congr 1
  apply List.map_congr_left
  intro P _
  exact liftPath_encode_length origE P

def remapTxEdgesSpec (w : ℕ) : Spec (List Path × List ℕ × ℕ) where
  pre := fun (Ps, origE, r) args =>
    ⨆ (txPtr : ℕ) (origEPtr : ℕ) (outPtr : ℕ),
      ⌜args = [txPtr, origEPtr, outPtr] ∧
        (∀ P ∈ Ps, ∀ e ∈ P.edges, e < origE.length) ∧
        txPtr + (Transaction.encode ⟨Ps⟩).length < 2 ^ w ∧
        outPtr + (Transaction.encode ⟨Ps⟩).length + r < 2 ^ w⌝ *
      Assn.list txPtr (Transaction.encode ⟨Ps⟩) *
      Assn.list origEPtr origE *
      Assn.tank outPtr ((Transaction.encode ⟨Ps⟩).length + r)
  post := fun (Ps, origE, r) args ret =>
    ⨆ (txPtr : ℕ) (origEPtr : ℕ) (outPtr : ℕ),
      let outTx : Transaction := ⟨Ps.map (liftPath origE)⟩
      ⌜args = [txPtr, origEPtr, outPtr] ∧
        ret = outPtr + outTx.encode.length⌝ *
      Assn.list txPtr (Transaction.encode ⟨Ps⟩) *
      Assn.list origEPtr origE *
      Assn.list outPtr outTx.encode *
      Assn.tank (outPtr + outTx.encode.length) r

def remapTxEdgesCost (txLen : ℕ) : ℕ := 90 * txLen + 90

theorem remapTxEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some remapTxEdges) :
    Meets w p f ((remapTxEdgesSpec w).withCost fun x _ =>
      remapTxEdgesCost (Transaction.encode ⟨x.1⟩).length) := by
  sep_enter ⟨Ps, origE, r⟩ with he_lt htxfit houtfit
  have htx_eq : Assn.list txPtr (Transaction.encode ⟨Ps⟩) =
      (txPtr ↦ Ps.length) * Assn.list (txPtr + 1) (Ps.flatMap Path.encode) := by
    simp [Transaction.encode, Assn.list_cons]
  have htx_len : (Transaction.encode ⟨Ps⟩).length = 1 + (Ps.flatMap Path.encode).length := by
    simp [Transaction.encode]; wr_omega
  sep_apply htx_eq
  sep_apply (congrArg (Assn.tank outPtr)
    (show (Transaction.encode ⟨Ps⟩).length + r = 1 + ((Ps.flatMap Path.encode).length + r) by wr_omega))
  sep_apply Assn.tank_take outPtr 1 ((Ps.flatMap Path.encode).length + r)
  sep_apply (show Assn.list outPtr (List.replicate 1 0) = (outPtr ↦ 0) by simp)
  sep_step -- k := mem[txPtr]
  sep_step -- mem[outPtr] := k
  sep_step -- rp := txPtr + 1
  sep_step -- wp := outPtr + 1
  have hsp0_tx : Assn.list (txPtr + 1) (Ps.flatMap Path.encode) =
      Assn.list (txPtr + 1) ((Ps.take 0).flatMap Path.encode) *
      Assn.list (txPtr + 1 + ((Ps.take 0).flatMap Path.encode).length) ((Ps.drop 0).flatMap Path.encode) := by
    simp
  have hsp0_out : Assn.tank (outPtr + 1) ((Ps.flatMap Path.encode).length + r) =
      Assn.list (outPtr + 1) (((Ps.take 0).map (liftPath origE)).flatMap Path.encode) *
      Assn.tank (outPtr + 1 + ((Ps.take 0).flatMap Path.encode).length)
        (((Ps.drop 0).flatMap Path.encode).length + r) := by
    simp
  sep_apply hsp0_tx
  sep_apply hsp0_out
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    let preLen := ((Ps.take i).flatMap Path.encode).length
    let sufLen := ((Ps.drop i).flatMap Path.encode).length
    ⟨[txPtr, origEPtr, outPtr, Ps.length, txPtr + 1 + preLen, outPtr + 1 + preLen,
      i, st.1, st.2.1, st.2.2],
      i ≤ Ps.length,
      65 * sufLen + 15,
      [txPtr ↦ Ps.length,
       Assn.list (txPtr + 1) ((Ps.take i).flatMap Path.encode),
       Assn.list (txPtr + 1 + preLen) ((Ps.drop i).flatMap Path.encode),
       Assn.list origEPtr origE,
       outPtr ↦ Ps.length,
       Assn.list (outPtr + 1) (((Ps.take i).map (liftPath origE)).flatMap Path.encode),
       Assn.tank (outPtr + 1 + preLen) (sufLen + r)]⟩)
    with ⟨vLen_old, j_old, eLen_old⟩
  · wr_set P := Ps[i]'hhi
    have hdrop : Ps.drop i = P :: Ps.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : Ps.take (i + 1) = Ps.take i ++ [P] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    wr_set preLen := ((Ps.take i).flatMap Path.encode).length
    have hPlen : P.encode.length = 1 + P.verts.length + 1 + P.edges.length := by
      simp [Path.encode, encList]; wr_omega
    have hpre_lift : (((Ps.take i).map (liftPath origE)).flatMap Path.encode).length = preLen := by
      have h := remapTx_encode_length origE (Ps.take i)
      simp only [Transaction.encode, List.length_cons, Nat.add_right_cancel_iff] at h
      exact h
    have hdrop_len : ((Ps.drop i).flatMap Path.encode).length =
        P.encode.length + ((Ps.drop (i + 1)).flatMap Path.encode).length := by
      rw [hdrop, List.flatMap_cons, List.length_append]
    have htot_i : preLen + ((Ps.drop i).flatMap Path.encode).length = (Ps.flatMap Path.encode).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have hr_sp : Assn.list (txPtr + 1 + preLen) ((Ps.drop i).flatMap Path.encode) =
        (txPtr + 1 + preLen ↦ P.verts.length) *
        Assn.list (txPtr + 1 + preLen + 1) P.verts *
        (txPtr + 1 + preLen + 1 + P.verts.length ↦ P.edges.length) *
        Assn.list (txPtr + 1 + preLen + 1 + P.verts.length + 1) P.edges *
        Assn.list (txPtr + 1 + preLen + P.encode.length) ((Ps.drop (i + 1)).flatMap Path.encode) := by
      rw [hdrop, List.flatMap_cons, Assn.list_append]
      simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, Nat.add_assoc,
        List.length_cons]
      rw [show txPtr + (1 + (preLen + (P.verts.length + 1))) =
          txPtr + (1 + (preLen + (1 + P.verts.length))) by wr_omega,
        show txPtr + (1 + (preLen + (P.verts.length + (1 + 1)))) =
          txPtr + (1 + (preLen + (1 + (P.verts.length + 1)))) by wr_omega]
      ac_rfl
    sep_apply hr_sp
    sep_apply (congrArg (Assn.tank (outPtr + 1 + preLen))
      (show ((Ps.drop i).flatMap Path.encode).length + r =
        P.encode.length + (((Ps.drop (i + 1)).flatMap Path.encode).length + r) by wr_omega))
    sep_apply Assn.tank_take (outPtr + 1 + preLen) P.encode.length
      (((Ps.drop (i + 1)).flatMap Path.encode).length + r)
    have hrep_p : Assn.list (outPtr + 1 + preLen) (List.replicate P.encode.length 0) =
        (outPtr + 1 + preLen ↦ 0) *
        Assn.list (outPtr + 1 + preLen + 1) (List.replicate P.verts.length 0) *
        (outPtr + 1 + preLen + 1 + P.verts.length ↦ 0) *
        Assn.list (outPtr + 1 + preLen + 1 + P.verts.length + 1) (List.replicate P.edges.length 0) := by
      rw [hPlen, list_replicate_split, list_replicate_split, list_replicate_split]
      simp only [List.replicate_one, Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    sep_apply hrep_p
    sep_step -- vLen := mem[rp]
    sep_step -- mem[wp] := vLen
    sep_step -- rp := rp + 1
    sep_step -- wp := wp + 1
    -- Copy `P.verts`
    sep_for fun j =>
      ⟨[txPtr, origEPtr, outPtr, Ps.length, txPtr + 1 + preLen + 1, outPtr + 1 + preLen + 1,
        i, P.verts.length, j, eLen_old],
        j ≤ P.verts.length,
        20 * (P.verts.length - j) + (45 * P.edges.length + 65 * ((Ps.drop (i + 1)).flatMap Path.encode).length + 75),
        [txPtr ↦ Ps.length, Assn.list (txPtr + 1) ((Ps.take i).flatMap Path.encode),
         txPtr + 1 + preLen ↦ P.verts.length, Assn.list (txPtr + 1 + preLen + 1) P.verts,
         txPtr + 1 + preLen + 1 + P.verts.length ↦ P.edges.length,
         Assn.list (txPtr + 1 + preLen + 1 + P.verts.length + 1) P.edges,
         Assn.list (txPtr + 1 + preLen + P.encode.length) ((Ps.drop (i + 1)).flatMap Path.encode),
         Assn.list origEPtr origE, outPtr ↦ Ps.length,
         Assn.list (outPtr + 1) (((Ps.take i).map (liftPath origE)).flatMap Path.encode),
         outPtr + 1 + preLen ↦ P.verts.length,
         Assn.list (outPtr + 1 + preLen + 1) (P.verts.take j ++ List.replicate (P.verts.length - j) 0),
         outPtr + 1 + preLen + 1 + P.verts.length ↦ 0,
         Assn.list (outPtr + 1 + preLen + 1 + P.verts.length + 1) (List.replicate P.edges.length 0),
         Assn.tank (outPtr + 1 + preLen + P.encode.length)
           (((Ps.drop (i + 1)).flatMap Path.encode).length + r)]⟩
    · have hlen_v : (P.verts.take j ++ List.replicate (P.verts.length - j) 0).length = P.verts.length := by
        simp; wr_omega
      sep_run
      apply List.ext_getElem (by rw [List.length_set, hlen_v]; simp; wr_omega)
      intro a ha _
      have haP : a < P.verts.length := by rw [List.length_set, hlen_v] at ha; exact ha
      rw [List.getElem_set]
      by_cases hja : j = a
      · subst hja; simp only [↓reduceIte]; rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take]
      · simp only [hja, ↓reduceIte]
        by_cases hlt : a < j
        · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take,
            List.getElem_append_left (by simp; wr_omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_replicate,
            List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]
    · subst hvLen
      rw [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
      sep_step -- rp := rp + vLen
      sep_step -- wp := wp + vLen
      sep_step -- eLen := mem[rp]
      sep_step -- mem[wp] := eLen
      sep_step -- rp := rp + 1
      sep_step -- wp := wp + 1
      -- Map `P.edges` through `origE`
      sep_for fun j =>
        ⟨[txPtr, origEPtr, outPtr, Ps.length,
          txPtr + 1 + preLen + 1 + P.verts.length + 1,
          outPtr + 1 + preLen + 1 + P.verts.length + 1,
          i, P.verts.length, j, P.edges.length],
          j ≤ P.edges.length,
          25 * (P.edges.length - j) + (65 * ((Ps.drop (i + 1)).flatMap Path.encode).length + 30),
          [txPtr ↦ Ps.length, Assn.list (txPtr + 1) ((Ps.take i).flatMap Path.encode),
           txPtr + 1 + preLen ↦ P.verts.length, Assn.list (txPtr + 1 + preLen + 1) P.verts,
           txPtr + 1 + preLen + 1 + P.verts.length ↦ P.edges.length,
           Assn.list (txPtr + 1 + preLen + 1 + P.verts.length + 1) P.edges,
           Assn.list (txPtr + 1 + preLen + P.encode.length) ((Ps.drop (i + 1)).flatMap Path.encode),
           Assn.list origEPtr origE, outPtr ↦ Ps.length,
           Assn.list (outPtr + 1) (((Ps.take i).map (liftPath origE)).flatMap Path.encode),
           outPtr + 1 + preLen ↦ P.verts.length, Assn.list (outPtr + 1 + preLen + 1) P.verts,
           outPtr + 1 + preLen + 1 + P.verts.length ↦ P.edges.length,
           Assn.list (outPtr + 1 + preLen + 1 + P.verts.length + 1)
             ((P.edges.take j).map (fun e => origE.getD e 0) ++ List.replicate (P.edges.length - j) 0),
           Assn.tank (outPtr + 1 + preLen + P.encode.length)
             (((Ps.drop (i + 1)).flatMap Path.encode).length + r)]⟩
      · have hj_lt : j < P.edges.length := by wr_omega
        have he_j : P.edges[j]'hj_lt < origE.length := he_lt P (List.getElem_mem hhi) _ (List.getElem_mem hj_lt)
        have hlen_e : ((P.edges.take j).map (fun e => origE.getD e 0) ++
            List.replicate (P.edges.length - j) 0).length = P.edges.length := by simp; wr_omega
        have ho_get : origE[P.edges[j]'hj_lt]'he_j = origE.getD (P.edges[j]'hj_lt) 0 :=
          (List.getD_eq_getElem _ _ _).symm
        sep_run
        rw [ho_get]
        apply List.ext_getElem (by rw [List.length_set, hlen_e]; simp; wr_omega)
        intro a ha _
        have haE : a < P.edges.length := by rw [List.length_set, hlen_e] at ha; exact ha
        rw [List.getElem_set]
        by_cases hja : j = a
        · subst hja; simp only [↓reduceIte]
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_map, List.getElem_take]
        · simp only [hja, ↓reduceIte]
          by_cases hlt : a < j
          · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_map, List.getElem_take,
              List.getElem_append_left (by simp; wr_omega), List.getElem_map, List.getElem_take]
          · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_replicate,
              List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]
      · subst heLen
        rw [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
        have hcomb_r : Assn.list (txPtr + 1) ((Ps.take i).flatMap Path.encode) *
            ((txPtr + 1 + preLen ↦ P.verts.length) * Assn.list (txPtr + 1 + preLen + 1) P.verts *
             (txPtr + 1 + preLen + 1 + P.verts.length ↦ P.edges.length) *
             Assn.list (txPtr + 1 + preLen + 1 + P.verts.length + 1) P.edges) =
            Assn.list (txPtr + 1) ((Ps.take (i + 1)).flatMap Path.encode) := by
          rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Assn.list_append]
          change _ = Assn.list (txPtr + 1) ((Ps.take i).flatMap Path.encode) *
            Assn.list (txPtr + 1 + preLen) P.encode
          simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, List.length_cons,
            Nat.add_assoc, mul_assoc]
          rw [show txPtr + (1 + (preLen + (P.verts.length + 1))) =
              txPtr + (1 + (preLen + (1 + P.verts.length))) by wr_omega,
            show txPtr + (1 + (preLen + (P.verts.length + (1 + 1)))) =
              txPtr + (1 + (preLen + (1 + (P.verts.length + 1)))) by wr_omega]
        have hcomb_w : Assn.list (outPtr + 1) (((Ps.take i).map (liftPath origE)).flatMap Path.encode) *
            ((outPtr + 1 + preLen ↦ P.verts.length) * Assn.list (outPtr + 1 + preLen + 1) P.verts *
             (outPtr + 1 + preLen + 1 + P.verts.length ↦ P.edges.length) *
             Assn.list (outPtr + 1 + preLen + 1 + P.verts.length + 1)
               (P.edges.map fun e => origE.getD e 0)) =
            Assn.list (outPtr + 1) (((Ps.take (i + 1)).map (liftPath origE)).flatMap Path.encode) := by
          rw [htake, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Assn.list_append, hpre_lift]
          simp only [liftPath, Path.encode, encList, List.length_map, Assn.list_append, Assn.list_cons,
            List.length_cons, Nat.add_assoc, mul_assoc]
          rw [show outPtr + (1 + (preLen + (P.verts.length + 1))) =
              outPtr + (1 + (preLen + (1 + P.verts.length))) by wr_omega,
            show outPtr + (1 + (preLen + (P.verts.length + (1 + 1)))) =
              outPtr + (1 + (preLen + (1 + (P.verts.length + 1)))) by wr_omega]
        sep_apply hcomb_r
        sep_apply hcomb_w
        have hpreS : ((Ps.take (i + 1)).flatMap Path.encode).length = preLen + P.encode.length := by
          rw [htake, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
        sep_step -- rp := rp + eLen
        sep_run -- wp := wp + eLen
  · rw [List.take_length, List.drop_length]
    simp only [List.flatMap_nil, List.length_nil, Nat.zero_add, Assn.list_nil]
    sep_run
    · sep_apply htx_eq.symm
      have hcomb_out : (outPtr ↦ Ps.length) *
          Assn.list (outPtr + 1) ((Ps.map (liftPath origE)).flatMap Path.encode) =
          Assn.list outPtr (Transaction.encode ⟨Ps.map (liftPath origE)⟩) := by
        simp [Transaction.encode, Assn.list_cons]
      sep_apply hcomb_out
      rw [show outPtr + 1 + (Ps.flatMap Path.encode).length =
          outPtr + (Transaction.encode ⟨Ps.map (liftPath origE)⟩).length by
        rw [remapTx_encode_length, htx_len]; wr_omega]
      sep_entail
    · rw [remapTx_encode_length, htx_len]; wr_omega
  · have hlen_ge : Ps.length ≤ (Ps.flatMap Path.encode).length := by
      clear htx_eq htx_len htxfit houtfit he_lt
      induction Ps with
      | nil => simp
      | cons P tl ih => simp [Path.encode, encList]; wr_omega
    simp only [List.drop_zero, remapTxEdgesCost]; push_cast; wr_omega

/-! ## 7. Single-branch path extractor (`extractOneTreePath`) -/

/-- Scratch space used by `extractOneTreePath` on an `n`-vertex graph and `tLen`-edge tree. -/
def extractWorkSpace (n tLen : ℕ) : ℕ := 6 * n + 6 * tLen + 3

theorem nodup_lt_length_le {T : List ℕ} {m : ℕ} (hnd : T.Nodup) (hlt : ∀ e ∈ T, e < m) :
    T.length ≤ m := by
  have hsub : T.toFinset ⊆ Finset.range m := fun e he =>
    Finset.mem_range.mpr (hlt e (List.mem_toFinset.mp he))
  have hc := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc

/-- Adjacency in `branchTreeGraph G T` coincides with adjacency in `(treeGraph G T).adj` whenever
every `eid ∈ T` satisfies `eid < G.m`. -/
theorem branchTreeGraph_adj_iff_treeGraph {G : Graph} {T : List ℕ} (hT : ∀ e ∈ T, e < G.m)
    {u v : ℕ} :
    (branchTreeGraph G T).Adj u v ↔ (treeGraph G T).adj.Adj u v := by
  simp only [branchTreeGraph, Graph.adj, treeGraph, List.mem_map]
  constructor
  · rintro ⟨hne, eid, heid, _, hjoin⟩
    exact ⟨hne, G.edges.getD eid (0, 0), ⟨eid, heid, rfl⟩, hjoin⟩
  · rintro ⟨hne, _, ⟨eid, heid, rfl⟩, hjoin⟩
    exact ⟨hne, eid, heid, hT eid heid, hjoin⟩

/-- If every edge of `T` has both endpoints in `B`, then any vertex reachable from `s ∈ B` in
`(treeGraph G T).adj` lies in `B`. -/
theorem mem_of_treeGraph_reachable {G : Graph} {T : List ℕ} {B : Finset ℕ}
    (hT : ∀ e ∈ T, e < G.m ∧ (G.edges.getD e (0, 0)).1 ∈ B ∧ (G.edges.getD e (0, 0)).2 ∈ B)
    {s v : ℕ} (hs : s ∈ B) (hr : (treeGraph G T).adj.Reachable s v) : v ∈ B := by
  obtain ⟨wk⟩ := hr
  induction wk with
  | nil => exact hs
  | @cons a b _ hab _ ih =>
    apply ih
    obtain ⟨_, e, he, hjoin⟩ := hab
    simp only [treeGraph, List.mem_map] at he
    obtain ⟨eid, heid, rfl⟩ := he
    rcases hjoin with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact (hT eid heid).2.2
    · exact (hT eid heid).2.1

/-- Connectivity of `(branchTreeGraph G T).induce B` implies reachability in `(treeGraph G T).adj`. -/
theorem treeGraph_reachable_of_induce_connected {G : Graph} {T : List ℕ} {B : Finset ℕ}
    (hT : ∀ e ∈ T, e < G.m)
    (hconn : ((branchTreeGraph G T).induce (B : Set ℕ)).Connected)
    {s t : ℕ} (hs : s ∈ B) (ht : t ∈ B) :
    (treeGraph G T).adj.Reachable s t := by
  have hwalk : ∀ {a b : (B : Set ℕ)},
      ((branchTreeGraph G T).induce (B : Set ℕ)).Walk a b → (treeGraph G T).adj.Reachable a.1 b.1 := by
    intro a b wk
    induction wk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy _ ih =>
      exact ((branchTreeGraph_adj_iff_treeGraph hT).mp hxy).reachable.trans ih
  obtain ⟨wk⟩ := hconn ⟨s, hs⟩ ⟨t, ht⟩
  exact hwalk wk

/-- Extract a simple path from `s` to `t` inside branch tree `T` of graph `G` and write
`Path.encode P` at `outPos`, returning the end pointer `outPos + P.encode.length`. -/
wram_def extractOneTreePath (btgP incBP bfsP btP : ℕ) (gPtr, tPtr, tLen, s, t, work, outPos) {
  n := mem[gPtr]
  tgEnd := btgP(gPtr, tPtr, tLen, work)
  incEnd := incBP(work, tgEnd)
  x := bfsP(tgEnd, tgEnd + n + 1, tgEnd + n + 1 + tLen + tLen, n, s, incEnd)
  d := mem[incEnd + n + t]
  outEnd := btP(tPtr, incEnd + n + n, incEnd + n + n + n, t, d, outPos)
  return outEnd
}

def extractOneTreePathSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, B, T, s, t, rw, ro) args =>
    ⨆ (gPtr : ℕ) (tPtr : ℕ) (work : ℕ) (outPos : ℕ),
      ⌜args = [gPtr, tPtr, T.length, s, t, work, outPos] ∧
        G.IsValid ∧ (∀ v ∈ B, v < G.n) ∧
        (∀ e ∈ T, e < G.m ∧ (G.edges.getD e (0, 0)).1 ∈ B ∧ (G.edges.getD e (0, 0)).2 ∈ B) ∧
        ((branchTreeGraph G T).induce (B : Set ℕ)).Connected ∧
        s ∈ B ∧ t ∈ B ∧
        gPtr + 1 + 1 + (G.m + G.m) < 2 ^ w ∧
        work + extractWorkSpace G.n T.length + rw < 2 ^ w ∧
        outPos + (2 * G.n + 3) + ro < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list tPtr T *
      Assn.tank work (extractWorkSpace G.n T.length + rw) *
      Assn.tank outPos (2 * G.n + 3 + ro)
  post := fun (G, B, T, s, t, rw, ro) args ret =>
    ⨆ (gPtr : ℕ) (tPtr : ℕ) (work : ℕ) (outPos : ℕ) (P : Path),
      ⌜args = [gPtr, tPtr, T.length, s, t, work, outPos] ∧
        ret = outPos + P.encode.length ∧
        P.encode.length ≤ 2 * G.n + 3 ∧
        P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
        P.first = s ∧ P.last = t ∧
        (∀ v ∈ P.verts, v ∈ B) ∧ (∀ e ∈ P.edges, e ∈ T)⌝ *
      Assn.list gPtr G.encode * Assn.list tPtr T *
      Assn.block work (extractWorkSpace G.n T.length) *
      Assn.tank (work + extractWorkSpace G.n T.length) rw *
      Assn.list outPos P.encode *
      Assn.tank (outPos + P.encode.length) (2 * G.n + 3 - P.encode.length + ro)

def extractOneTreePathCost (n tLen : ℕ) : ℕ := 210 * n + 400 * tLen + 430

theorem extractOneTreePath_meets {w : ℕ} {p : Program} {f btgP incBP bfsP btP : ℕ}
    (hw : 1 < 2 ^ w)
    (hproc : p.procs[f]? = some (extractOneTreePath btgP incBP bfsP btP))
    (hbtg : Meets w p btgP ((buildTreeGraphSpec w).withCost fun x _ => buildTreeGraphCost x.2.1.length))
    (hinc : Meets w p incBP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hbfs : Meets w p bfsP ((bfsParentSpec w).withCost fun x _ => bfsParentCost x.1.n x.1.m))
    (hbt : Meets w p btP ((backtrackTreePathSpec w).withCost fun x _ =>
      backtrackTreePathCost (x.2.2.2.1.dist.getD x.2.2.2.2.1 0))) :
    Meets w p f ((extractOneTreePathSpec w).withCost fun x _ =>
      extractOneTreePathCost x.1.n x.2.2.1.length) := by
  sep_enter ⟨G, B, T, s, t, rw, ro⟩ with hG hB hT hconn hs ht hgfit hwfit hofit
  have hT_lt : ∀ e ∈ T, e < G.m := fun e he => (hT e he).1
  have hGT : (treeGraph G T).IsValid := treeGraph_isValid hG hT_lt
  have hGTn : (treeGraph G T).n = G.n := rfl
  have hGTm : (treeGraph G T).m = T.length := treeGraph_m G T
  have hs_lt : s < G.n := hB s hs
  have ht_lt : t < G.n := hB t ht
  have hwk_eq : extractWorkSpace G.n T.length + rw =
      1 + 1 + (T.length + T.length) +
        ((G.n + 1 + (T.length + T.length) + (T.length + T.length)) + (5 * G.n + rw)) := by
    unfold extractWorkSpace; wr_omega
  sep_apply (congrArg (Assn.tank work) hwk_eq)
  sep_apply list_encode_eq gPtr G
  sep_step -- n := mem[gPtr]
  sep_apply (list_encode_eq gPtr G).symm
  sep_step -- tgEnd := btgP(gPtr, tPtr, tLen, work)
  subst htgEnd
  have htg_fit : work + 1 + 1 < 2 ^ w := by unfold extractWorkSpace at hwfit; wr_omega
  have hinc_fit : (work + 1 + 1 + T.length + T.length) + (treeGraph G T).n + 1 +
      ((treeGraph G T).m + (treeGraph G T).m) + ((treeGraph G T).m + (treeGraph G T).m) < 2 ^ w := by
    rw [hGTn, hGTm]; unfold extractWorkSpace at hwfit; wr_omega
  have htg_tank : Assn.tank (work + (1 + 1 + (T.length + T.length)))
        (G.n + 1 + (T.length + T.length) + (T.length + T.length) + (5 * G.n + rw)) =
      Assn.tank (work + 1 + 1 + T.length + T.length)
        ((treeGraph G T).n + 1 + ((treeGraph G T).m + (treeGraph G T).m) +
          ((treeGraph G T).m + (treeGraph G T).m) + (5 * G.n + rw)) := by
    rw [hGTn, hGTm]; congr 1; wr_omega
  sep_apply htg_tank
  sep_step -- incEnd := incBP(work, tgEnd)
  subst hincEnd
  have hinc_tank : Assn.tank (work + 1 + 1 + T.length + T.length +
        ((treeGraph G T).n + 1 + ((treeGraph G T).m + (treeGraph G T).m) +
          ((treeGraph G T).m + (treeGraph G T).m))) (5 * G.n + rw) =
      Assn.tank (work + 1 + 1 + T.length + T.length + G.n + 1 + (T.length + T.length) + (T.length + T.length))
        (5 * (treeGraph G T).n + rw) := by
    rw [hGTn, hGTm]; congr 1; wr_omega
  sep_apply hinc_tank
  sep_step -- x := bfsP(...)
  -- `bfsP` produced `st` with `h : ParentBfsInv (treeGraph G T) s st.Qs.length st`.
  have hinv : ParentBfsInv (treeGraph G T) s st.Qs.length st := h
  have hreach : (treeGraph G T).adj.Reachable s t :=
    treeGraph_reachable_of_induce_connected hT_lt hconn hs ht
  have ht_vis1 : st.vis.getD t 0 = 1 :=
    (hinv.finish_reachable t ht_lt).mpr hreach
  have ht_vis : st.vis.getD t 0 ≠ 0 := by wr_omega
  have hdl : st.dist.length = G.n := hinv.good.dist_len
  have hd_get : st.dist[t]'(by wr_omega) = st.dist.getD t 0 := (List.getD_eq_getElem _ _ _).symm
  have hd_lt : st.dist.getD t 0 < G.n := by
    have h1 := hinv.good.dist_lt t ((hinv.good.vis_iff t ht_lt).mp ht_vis)
    have h2 := hinv.good.q_len_le
    rw [hGTn] at h2; wr_omega
  sep_step -- d := mem[incEnd + n + t]
  have hd_val : d = st.dist.getD t 0 := by
    have hd_idx : work + 1 + 1 + (T.length + T.length) + (treeGraph G T).n + 1 +
        ((treeGraph G T).m + (treeGraph G T).m) + ((treeGraph G T).m + (treeGraph G T).m) + G.n + t -
        (work + 1 + 1 + (T.length + T.length) + (treeGraph G T).n + 1 +
          ((treeGraph G T).m + (treeGraph G T).m) + ((treeGraph G T).m + (treeGraph G T).m) +
          (treeGraph G T).n) = t := by rw [hGTn]; wr_omega
    rw [hd, ← List.getD_eq_getElem st.dist 0, hd_idx]
  subst hd_val
  wr_set d := st.dist.getD t 0
  wr_set P := backPath T st.parV st.parE t d
  have hPenc_len : P.encode.length = d + d + 3 := by
    simp [P, backPath, Path.encode, encList, length_backVerts, length_backEdges]; wr_omega
  have hPenc_le : P.encode.length ≤ 2 * G.n + 3 := by wr_omega
  sep_apply (congrArg (Assn.tank outPos)
    (show 2 * G.n + 3 + ro = d + d + 3 + (2 * G.n + 3 - P.encode.length + ro) by wr_omega))
  sep_step from (G, T, s, st, t, 2 * G.n + 3 - P.encode.length + ro) -- outEnd := btP(...)
  subst houtEnd
  -- Combine all workspace atoms into `Assn.block work (extractWorkSpace G.n T.length)`.
  have hblk_tg : Assn.list work (treeGraph G T).encode ≤
      Assn.block work (2 + 2 * T.length) :=
    Assn.list_le_block (by rw [graph_encode_length, hGTm])
  have hblk_inc : incAssn (work + 1 + 1 + T.length + T.length)
      (work + 1 + 1 + T.length + T.length + (treeGraph G T).n + 1)
      (work + 1 + 1 + T.length + T.length + (treeGraph G T).n + 1 +
        ((treeGraph G T).m + (treeGraph G T).m)) (treeGraph G T) ≤
      Assn.block (work + (2 + 2 * T.length)) (G.n + 1 + 4 * T.length) := by
    rw [incAssn_eq_lists]
    have h1 := Assn.list_le_block (a := work + 1 + 1 + T.length + T.length)
      (length_offsets (treeGraph G T).n (incNbrList (treeGraph G T)))
    have h2 := Assn.list_le_block (a := work + 1 + 1 + T.length + T.length + (treeGraph G T).n + 1)
      (length_targets_incNbrList hGT)
    have h3 := Assn.list_le_block (a := work + 1 + 1 + T.length + T.length + (treeGraph G T).n + 1 +
      ((treeGraph G T).m + (treeGraph G T).m)) (length_targets_incEidList hGT)
    have hcomb := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3
    refine le_trans hcomb (le_of_eq ?_)
    rw [hGTn, hGTm]
    have ha1 : work + 1 + 1 + T.length + T.length = work + (2 + 2 * T.length) := by wr_omega
    rw [ha1, Nat.add_assoc (work + (2 + 2 * T.length)) G.n 1, ← Assn.block_add,
      Nat.add_assoc (work + (2 + 2 * T.length)) (G.n + 1), ← Assn.block_add]
    congr 1; wr_omega
  wr_set incEndVal := work + 1 + 1 + T.length + T.length + G.n + 1 + (T.length + T.length) + (T.length + T.length)
  have hblk_bfs : Assn.list incEndVal st.vis * Assn.list (incEndVal + G.n) st.dist *
      Assn.list (incEndVal + G.n + G.n) st.parV * Assn.list (incEndVal + G.n + G.n + G.n) st.parE *
      Assn.block (incEndVal + G.n + G.n + G.n + G.n) G.n ≤
      Assn.block (work + (2 + 2 * T.length) + (G.n + 1 + 4 * T.length)) (5 * G.n) := by
    have h1 := Assn.list_le_block (a := incEndVal) (show st.vis.length = G.n from hinv.good.vis_len)
    have h2 := Assn.list_le_block (a := incEndVal + G.n) (show st.dist.length = G.n from hinv.good.dist_len)
    have h3 := Assn.list_le_block (a := incEndVal + G.n + G.n) (show st.parV.length = G.n from hinv.good.parV_len)
    have h4 := Assn.list_le_block (a := incEndVal + G.n + G.n + G.n) (show st.parE.length = G.n from hinv.good.parE_len)
    have hcomb := Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) h4)
      (le_rfl : Assn.block (incEndVal + G.n + G.n + G.n + G.n) G.n ≤ _)
    refine le_trans hcomb (le_of_eq ?_)
    rw [← Assn.block_add, Nat.add_assoc incEndVal, ← Assn.block_add, Nat.add_assoc incEndVal,
      ← Assn.block_add, Nat.add_assoc incEndVal, ← Assn.block_add]
    rw [show incEndVal = work + (2 + 2 * T.length) + (G.n + 1 + 4 * T.length) by wr_omega,
      show G.n + G.n + G.n + G.n + G.n = 5 * G.n by wr_omega]
  have hPspec := backPath_spec hT_lt hinv.good ht_lt ht_vis
  have hPvB : ∀ v ∈ P.verts, v ∈ B := fun v hv => by
    obtain ⟨hv_lt, hv_vis⟩ := hPspec.2.2.2.1 v hv
    have hv1 : st.vis.getD v 0 = 1 := by
      rcases hinv.good.vis_01 v hv_lt with h0 | h1
      · exact (hv_vis h0).elim
      · exact h1
    exact mem_of_treeGraph_reachable hT hs ((hinv.finish_reachable v hv_lt).mp hv1)
  sep_run
  · sep_apply hblk_tg
    sep_apply hblk_inc
    sep_apply hblk_bfs
    have hmerge : Assn.block work (2 + 2 * T.length) *
        Assn.block (work + (2 + 2 * T.length)) (G.n + 1 + 4 * T.length) *
        Assn.block (work + (2 + 2 * T.length) + (G.n + 1 + 4 * T.length)) (5 * G.n) =
        Assn.block work (extractWorkSpace G.n T.length) := by
      rw [← Assn.block_add, Nat.add_assoc work, ← Assn.block_add]
      congr 1; unfold extractWorkSpace; wr_omega
    sep_apply hmerge
    sep_entail
    unfold extractOneTreePathCost buildTreeGraphCost incBuildCost bfsParentCost backtrackTreePathCost
    rw [hGTn, hGTm]; push_cast; wr_omega
  · exact hPspec.1
  · exact hinv.good

/-! ## 8. Full witness trimmer (`trimWitnessToPaths`) and module `trimMod` -/

/-- Pure soundness helper: any list `Ps` of `pairs.length` paths where `Ps[k]` joins `X[pairs[k].1]`
to `X[pairs[k].2]` inside branch `W.branches[k]` realizes `pairs` on `X`. -/
theorem realizesMatching_of_branchPaths {G : Graph} {X : List ℕ}
    {pairs : List (ℕ × ℕ)} {W : RowWitness}
    (hW : W.IsValid G X (matchingConcreteRow X.length pairs))
    {Ps : List Path} (hlen : Ps.length = pairs.length)
    (hP : ∀ k (hk : k < pairs.length),
      let P := Ps.getD k ⟨[], []⟩
      P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
      P.first = X.getD (pairs[k]'hk).1 0 ∧
      P.last = X.getD (pairs[k]'hk).2 0 ∧
      (∀ v ∈ P.verts, v ∈ W.branches.getD k [])) :
    RealizesMatching G X pairs Ps := by
  have hRn : (matchingConcreteRow X.length pairs).graph.n =
      pairs.length + (matchingUnused X.length pairs).length := by
    simp [matchingConcreteRow]
  refine ⟨hlen, fun k hk => ?_, fun k₁ hk₁ k₂ hk₂ hne => ?_⟩
  · obtain ⟨hPk, hPf, hPl, hPv⟩ := hP k hk
    refine ⟨hPk, hPf, hPl, fun w hw hwX => ?_⟩
    have hk_n : k < (matchingConcreteRow X.length pairs).graph.n := by wr_omega
    have hWk := hW.2.2.2.1 k hk_n
    have hlbl : (matchingConcreteRow X.length pairs).labels.getD k [] =
        [(pairs[k]'hk).1, (pairs[k]'hk).2] := by
      simp only [matchingConcreteRow]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_left (by simp [hk]), List.getElem_map]
    have hinter := hWk.2.2.1
    rw [hlbl] at hinter
    have hw_in_B : w ∈ (W.branches.getD k []).toFinset :=
      List.mem_toFinset.mpr (hPv w (List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)))
    have hw_inter : w ∈ (W.branches.getD k []).toFinset ∩ X.toFinset :=
      Finset.mem_inter.mpr ⟨hw_in_B, List.mem_toFinset.mpr hwX⟩
    rw [hinter] at hw_inter
    simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hw_inter
    have hndP := hPk.2.1
    cases hvs : (Ps.getD k ⟨[], []⟩).verts with
    | nil => exact (hPk.1 hvs).elim
    | cons a tl =>
      unfold Path.inner at hw
      rw [hvs] at hndP hw
      simp only [List.tail_cons] at hw
      rcases hw_inter with rfl | rfl
      · rw [← hPf] at hw
        simp only [Path.first, hvs, List.headD_cons] at hw
        exact (List.nodup_cons.mp hndP).1 (List.mem_of_mem_dropLast hw)
      · rw [← hPl] at hw
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hndP).2
        induction tl using List.reverseRecOn with
        | nil => simp at hw
        | append_singleton init b _ =>
          have hgl : (a :: (init ++ [b])).getLastD 0 = b := by
            have haux : ∀ (xs : List ℕ) (x : ℕ), (xs ++ [x]).getLastD 0 = x := by
              intro xs x
              induction xs with
              | nil => rfl
              | cons y ys ih =>
                cases ys with
                | nil => rfl
                | cons z zs => simpa [List.getLastD_cons] using ih
            exact haux (a :: init) b
          have hdl : (init ++ [b]).dropLast = init := by simp
          rw [Path.last, hvs, hgl, hdl] at hw
          have hnd_app := List.nodup_append.mp htl_nd
          exact hnd_app.2.2 b hw b (List.mem_singleton_self _) rfl
  · rw [Set.disjoint_left]
    intro v hv1 hv2
    have hdisj := hW.2.2.2.2.1 k₁ (by wr_omega) k₂ (by wr_omega) hne
    exact Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr ((hP k₁ hk₁).2.2.2 v hv1))
      (List.mem_toFinset.mpr ((hP k₂ hk₂).2.2.2 v hv2))

/-- Scratch and output space budgets for `trimWitnessToPaths` on arity `a = X.length` and graph
`G`. -/
def trimWorkSpace (a n m : ℕ) : ℕ := a * (6 * (n + m) + 3)
def trimOutSpace (a n : ℕ) : ℕ := 1 + a * (2 * n + 3)

/-- Helper for one iteration of `trimWitnessToPaths`: if `mem[pL] == 2`, extract the branch-tree
path for `(X[mem[pL+1]], X[mem[pL+2]])` into `outPos` using `wCur`, else leave `outPos` unchanged. -/
wram_def trimOneBranch (extP : ℕ) (gPtr, xPtr, pL, pT, wCur, outPos) {
  lLen := mem[pL]
  if lLen == 2 {
    tLen := mem[pT]
    sIdx := mem[pL + 1]
    tIdx := mem[pL + 2]
    s := mem[xPtr + sIdx]
    t := mem[xPtr + tIdx]
    outPos := extP(gPtr, pT + 1, tLen, s, t, wCur, outPos)
    return outPos
  } else {
    return outPos
  }
}

/-- Opaque branch-label shape predicate for `trimOneBranchSpec` (avoids unfolding
`matchingConcreteRow` during `sep_frame`). -/
def IsMatchingBranchLabel (pairs : List (ℕ × ℕ)) (i : ℕ) (lList : List ℕ) : Prop :=
  if hlt : i < pairs.length then lList = [(pairs[i]'hlt).1, (pairs[i]'hlt).2]
  else lList.length ≠ 2

def trimOneBranchSpec (w : ℕ) :
    Spec (Graph × List ℕ × List (ℕ × ℕ) × ConcreteRow × RowWitness × ℕ × ℕ × ℕ) where
  pre := fun (G, X, pairs, R, W, i, rw, ro) args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (pL : ℕ) (pT : ℕ) (wCur : ℕ) (outPos : ℕ),
      let lList := R.labels.getD i []
      let T := W.branchTrees.getD i []
      ⌜args = [gPtr, xPtr, pL, pT, wCur, outPos] ∧
        IsMatchingBranchLabel pairs i lList ∧
        G.IsValid ∧ IsPartialMatching X.length pairs ∧ W.IsValid G X R ∧
        i < R.graph.n ∧
        pT + 1 < 2 ^ w ∧
        gPtr + 1 + 1 + (G.m + G.m) < 2 ^ w ∧
        wCur + (6 * (G.n + G.m) + 3) + rw < 2 ^ w ∧
        outPos + (2 * G.n + 3) + ro < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list pL (encList lList) * Assn.list pT (encList T) *
      Assn.tank wCur (6 * (G.n + G.m) + 3 + rw) *
      Assn.tank outPos (2 * G.n + 3 + ro)
  post := fun (G, X, pairs, R, W, i, rw, ro) args ret =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (pL : ℕ) (pT : ℕ) (wCur : ℕ) (outPos : ℕ) (outPs : List Path),
      let lList := R.labels.getD i []
      let T := W.branchTrees.getD i []
      ⌜args = [gPtr, xPtr, pL, pT, wCur, outPos] ∧
        ret = outPos + (outPs.flatMap Path.encode).length ∧
        (outPs.flatMap Path.encode).length ≤ 2 * G.n + 3 ∧
        (if hlt : i < pairs.length then
          ∃ P : Path, outPs = [P] ∧
            P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
            P.first = X.getD (pairs[i]'hlt).1 0 ∧
            P.last = X.getD (pairs[i]'hlt).2 0 ∧
            (∀ v ∈ P.verts, v ∈ W.branches.getD i []) ∧
            (∀ e ∈ P.edges, e ∈ T)
         else outPs = [])⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list pL (encList lList) * Assn.list pT (encList T) *
      Assn.block wCur (6 * (G.n + G.m) + 3) *
      Assn.tank (wCur + (6 * (G.n + G.m) + 3)) rw *
      Assn.list outPos (outPs.flatMap Path.encode) *
      Assn.tank (outPos + (outPs.flatMap Path.encode).length)
        (2 * G.n + 3 - (outPs.flatMap Path.encode).length + ro)

def trimOneBranchCost (n m : ℕ) : ℕ := 210 * n + 400 * m + 490

theorem trimOneBranch_meets {w : ℕ} {p : Program} {f extP : ℕ} (hw : 2 < 2 ^ w)
    (hproc : p.procs[f]? = some (trimOneBranch extP))
    (hext : Meets w p extP ((extractOneTreePathSpec w).withCost fun x _ =>
      extractOneTreePathCost x.1.n x.2.2.1.length)) :
    Meets w p f ((trimOneBranchSpec w).withCost fun x _ =>
      trimOneBranchCost x.1.n x.1.m) := by
  sep_enter ⟨G, X, pairs, R, W, i, rw, ro⟩ with hLblShape hG hm hW hi hpTfit hgfit hwfit hofit
  wr_set lList := R.labels.getD i []
  wr_set T := W.branchTrees.getD i []
  have hWi := hW.2.2.2.1 i hi
  have hT_le : T.length ≤ G.m := nodup_lt_length_le hWi.2.2.2.1 (fun e he => (hWi.2.2.2.2.1 e he).1)
  have hLbl_eq : Assn.list pL (encList lList) = (pL ↦ lList.length) * Assn.list (pL + 1) lList := by
    simp [encList, Assn.list_cons]
  have hT_eq : Assn.list pT (encList T) = (pT ↦ T.length) * Assn.list (pT + 1) T := by
    simp [encList, Assn.list_cons]
  sep_apply hLbl_eq
  sep_step -- lLen := mem[pL]
  sep_step -- if lLen == 2
  · have hlt : i < pairs.length := by
      by_contra hge
      have hne : lList.length ≠ 2 := by simpa [IsMatchingBranchLabel, hge] using hLblShape
      exact hne hcond
    have hl : lList = [(pairs[i]'hlt).1, (pairs[i]'hlt).2] := by
      simpa [IsMatchingBranchLabel, hlt] using hLblShape
    have hp_i := hm.1 _ (List.getElem_mem hlt)
    have hX1 : X[(pairs[i]'hlt).1]'hp_i.1 = X.getD (pairs[i]'hlt).1 0 := (List.getD_eq_getElem _ _ _).symm
    have hX2 : X[(pairs[i]'hlt).2]'hp_i.2.1 = X.getD (pairs[i]'hlt).2 0 := (List.getD_eq_getElem _ _ _).symm
    have hL2 : Assn.list (pL + 1) lList = (pL + 1 ↦ (pairs[i]'hlt).1) * (pL + 2 ↦ (pairs[i]'hlt).2) := by
      rw [hl]; simp [Assn.list_cons, Nat.add_assoc]
    sep_apply hL2
    sep_apply hT_eq
    have hinter := hWi.2.2.1
    change (W.branches.getD i []).toFinset ∩ X.toFinset = (lList.map fun j => X.getD j 0).toFinset at hinter
    rw [hl] at hinter
    have hsB : X.getD (pairs[i]'hlt).1 0 ∈ (W.branches.getD i []).toFinset := by
      have : X.getD (pairs[i]'hlt).1 0 ∈ (W.branches.getD i []).toFinset ∩ X.toFinset := by
        rw [hinter]; simp
      exact (Finset.mem_inter.mp this).1
    have htB : X.getD (pairs[i]'hlt).2 0 ∈ (W.branches.getD i []).toFinset := by
      have : X.getD (pairs[i]'hlt).2 0 ∈ (W.branches.getD i []).toFinset ∩ X.toFinset := by
        rw [hinter]; simp
      exact (Finset.mem_inter.mp this).1
    have hwk_split : 6 * (G.n + G.m) + 3 + rw =
        extractWorkSpace G.n T.length + ((6 * (G.n + G.m) + 3 - extractWorkSpace G.n T.length) + rw) := by
      unfold extractWorkSpace; wr_omega
    sep_apply (congrArg (Assn.tank wCur) hwk_split)
    sep_step -- tLen := mem[pT]
    sep_step -- sIdx := mem[pL + 1]
    sep_step -- tIdx := mem[pL + 2]
    subst hsIdx htIdx
    sep_step -- s := mem[xPtr + sIdx]
    sep_step -- t := mem[xPtr + tIdx]
    rw [hX1] at hs; rw [hX2] at ht; subst hs ht
    sep_step from (G, (W.branches.getD i []).toFinset, T,
      X.getD (pairs[i]'hlt).1 0, X.getD (pairs[i]'hlt).2 0,
      6 * (G.n + G.m) + 3 - extractWorkSpace G.n T.length + rw, ro) -- outPos := extP(...)
    sep_apply Assn.tank_take (wCur + extractWorkSpace G.n T.length)
      (6 * (G.n + G.m) + 3 - extractWorkSpace G.n T.length) rw
    sep_apply Assn.list_le_block (a := wCur + extractWorkSpace G.n T.length)
      (List.length_replicate (n := 6 * (G.n + G.m) + 3 - extractWorkSpace G.n T.length) (a := 0))
    sep_run
    · sep_apply hL2.symm
      sep_apply hLbl_eq.symm
      sep_apply hT_eq.symm
      have hbm : Assn.block wCur (extractWorkSpace G.n T.length) *
          Assn.block (wCur + extractWorkSpace G.n T.length)
            (6 * (G.n + G.m) + 3 - extractWorkSpace G.n T.length) =
          Assn.block wCur (6 * (G.n + G.m) + 3) := by
        rw [← Assn.block_add]; congr 1; unfold extractWorkSpace; wr_omega
      sep_apply hbm
      rw [show wCur + extractWorkSpace G.n T.length + (6 * (G.n + G.m) + 3 - extractWorkSpace G.n T.length) =
          wCur + (6 * (G.n + G.m) + 3) by unfold extractWorkSpace; wr_omega]
      have hfm : ([P].flatMap Path.encode) = P.encode := by simp
      rw [← hfm]
      sep_entail
      · unfold trimOneBranchCost extractOneTreePathCost; push_cast; wr_omega
      · have hPenc_le : P.encode.length ≤ 2 * G.n + 3 := by assumption
        simpa using hPenc_le
      · simp only [hlt, ↓reduceDIte]
        have hPpath : P.IsPathIn G {v | v < G.n} {e | e < G.m} := by assumption
        have hPf : P.first = X.getD (pairs[i]'hlt).1 0 := by assumption
        have hPl : P.last = X.getD (pairs[i]'hlt).2 0 := by assumption
        have hPv : ∀ v ∈ P.verts, v ∈ (W.branches.getD i []).toFinset := by assumption
        have hPe : ∀ e ∈ P.edges, e ∈ T := by assumption
        exact ⟨P, rfl, hPpath, hPf, hPl, fun v hv => List.mem_toFinset.mp (hPv v hv), hPe⟩
    · exact hWi.2.2.2.2.1
    · exact hWi.2.2.2.2.2.1
  · have hge : ¬ i < pairs.length := by
      intro hlt
      have hl : lList = [(pairs[i]'hlt).1, (pairs[i]'hlt).2] := by
        simpa [IsMatchingBranchLabel, hlt] using hLblShape
      rw [hl] at hcond; simp at hcond
    sep_apply Assn.tank_take wCur (6 * (G.n + G.m) + 3) rw
    sep_apply Assn.list_le_block (a := wCur) (List.length_replicate (n := 6 * (G.n + G.m) + 3) (a := 0))
    sep_apply hLbl_eq.symm
    sep_step -- return outPos
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le gPtr (le_iSup_of_le xPtr (le_iSup_of_le pL (le_iSup_of_le pT
        (le_iSup_of_le wCur (le_iSup_of_le outPos (le_iSup_of_le ([] : List Path) le_rfl))))))) le_rfl)
    simp only [List.flatMap_nil, List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil,
      hge, ↓reduceDIte, true_and, mul_one]
    sep_entail
    unfold trimOneBranchCost; push_cast; wr_omega

/-- Loop helper for `trimWitnessToPaths`: walks the `nV` branches starting at `(pL, pT)`, extracts
each pair-labeled branch path into `outPtr + 1 ..`, writes the path count at `outPtr`, and returns
the end pointer `outPtr + (Transaction.encode ⟨Ps⟩).length`. -/
wram_def trimWitnessLoop (branchP : ℕ) (gPtr, xPtr, nV, stepW, pL, pT, wCur, outPtr) {
  outPos := outPtr + 1
  k := 0
  for i in 0 .. nV {
    lLen := mem[pL]
    tLen := mem[pT]
    outPos := branchP(gPtr, xPtr, pL, pT, wCur, outPos)
    k := k + (lLen - 1)
    wCur := wCur + stepW
    pL := pL + 1 + lLen
    pT := pT + 1 + tLen
  }
  mem[outPtr] := k
  return outPos
}

def trimWitnessLoopSpec (w : ℕ) :
    Spec (Graph × List ℕ × List (ℕ × ℕ) × ConcreteRow × RowWitness × ℕ × ℕ) where
  pre := fun (G, X, pairs, R, W, rw, ro) args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (lblStart : ℕ) (btStart : ℕ) (work : ℕ) (outPtr : ℕ),
      ⌜args = [gPtr, xPtr, R.graph.n, 6 * (G.n + G.m) + 3, lblStart, btStart, work, outPtr] ∧
        G.IsValid ∧ IsPartialMatching X.length pairs ∧ W.IsValid G X R ∧
        R.labels.length = R.graph.n ∧ pairs.length ≤ R.graph.n ∧ R.graph.n ≤ X.length ∧
        (∀ j < R.graph.n, IsMatchingBranchLabel pairs j (R.labels.getD j [])) ∧
        (∀ j < R.graph.n, (R.labels.getD j []).length = if j < pairs.length then 2 else 1) ∧
        gPtr + 1 + 1 + (G.m + G.m) < 2 ^ w ∧
        6 * (G.n + G.m) + 3 < 2 ^ w ∧
        lblStart + (R.labels.flatMap encList).length < 2 ^ w ∧
        btStart + (W.branchTrees.flatMap encList).length < 2 ^ w ∧
        work + trimWorkSpace X.length G.n G.m + rw < 2 ^ w ∧
        outPtr + trimOutSpace X.length G.n + ro < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list lblStart (R.labels.flatMap encList) *
      Assn.list btStart (W.branchTrees.flatMap encList) *
      Assn.tank work (trimWorkSpace X.length G.n G.m + rw) *
      Assn.tank outPtr (trimOutSpace X.length G.n + ro)
  post := fun (G, X, pairs, R, W, rw, ro) args ret =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (lblStart : ℕ) (btStart : ℕ) (work : ℕ) (outPtr : ℕ) (Ps : List Path),
      ⌜args = [gPtr, xPtr, R.graph.n, 6 * (G.n + G.m) + 3, lblStart, btStart, work, outPtr] ∧
        ret = outPtr + (Transaction.encode ⟨Ps⟩).length ∧
        (Transaction.encode ⟨Ps⟩).length ≤ trimOutSpace X.length G.n ∧
        Ps.length = pairs.length ∧
        (∀ k (hk : k < pairs.length),
          let P := Ps.getD k ⟨[], []⟩
          P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
          P.first = X.getD (pairs[k]'hk).1 0 ∧
          P.last = X.getD (pairs[k]'hk).2 0 ∧
          (∀ v ∈ P.verts, v ∈ W.branches.getD k []))⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list lblStart (R.labels.flatMap encList) *
      Assn.list btStart (W.branchTrees.flatMap encList) *
      Assn.block work (trimWorkSpace X.length G.n G.m) *
      Assn.tank (work + trimWorkSpace X.length G.n G.m) rw *
      Assn.list outPtr (Transaction.encode ⟨Ps⟩) *
      Assn.tank (outPtr + (Transaction.encode ⟨Ps⟩).length)
        (trimOutSpace X.length G.n - (Transaction.encode ⟨Ps⟩).length + ro)

def trimWitnessLoopCost (a n m : ℕ) : ℕ := a * (210 * n + 400 * m + 600) + 90

/-- Loop invariant for `trimWitnessLoop`, bundled as a single structure so `sep_for` preserves
it as one hypothesis. -/
structure TrimLoopInv (G : Graph) (X : List ℕ) (pairs : List (ℕ × ℕ)) (R : ConcreteRow)
    (W : RowWitness) (i : ℕ) (Ps : List Path) : Prop where
  i_le : i ≤ R.graph.n
  len : Ps.length = min i pairs.length
  enc_le : (Ps.flatMap Path.encode).length ≤ i * (2 * G.n + 3)
  paths_ok : ∀ j (hj : j < min i pairs.length),
    let P := Ps.getD j ⟨[], []⟩
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    P.first = X.getD (pairs[j]'(by wr_omega)).1 0 ∧
    P.last = X.getD (pairs[j]'(by wr_omega)).2 0 ∧
    (∀ v ∈ P.verts, v ∈ W.branches.getD j [])

/-- Opaque assertion bundling the existential output path list `Ps`, its `TrimLoopInv`, its
encoded bytes at `outPtr + 1`, and the remaining output tank starting at `outPos`. Using this
atom keeps the `sep_for` state purely scalar (`ℕ × ℕ × ℕ` registers), avoiding metavariable
unification on `List Path` inside `sep_entail`. -/
private def trimOutAssn (G : Graph) (X : List ℕ) (pairs : List (ℕ × ℕ)) (R : ConcreteRow)
    (W : RowWitness) (outPtr ro i outPos : ℕ) : Assn :=
  ⨆ (Ps : List Path),
    ⌜TrimLoopInv G X pairs R W i Ps ∧ outPos = outPtr + 1 + (Ps.flatMap Path.encode).length⌝ *
    Assn.list (outPtr + 1) (Ps.flatMap Path.encode) *
    Assn.tank outPos (X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length + ro)

private theorem trimOutAssn_intro {G : Graph} {X : List ℕ} {pairs : List (ℕ × ℕ)} {R : ConcreteRow}
    {W : RowWitness} {outPtr ro i : ℕ} (Ps : List Path)
    (hinv : TrimLoopInv G X pairs R W i Ps) :
    Assn.list (outPtr + 1) (Ps.flatMap Path.encode) *
      Assn.tank (outPtr + 1 + (Ps.flatMap Path.encode).length)
        (X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length + ro) ≤
      trimOutAssn G X pairs R W outPtr ro i (outPtr + 1 + (Ps.flatMap Path.encode).length) := by
  refine le_iSup_of_le Ps ?_
  rw [show (TrimLoopInv G X pairs R W i Ps ∧
        outPtr + 1 + (Ps.flatMap Path.encode).length =
          outPtr + 1 + (Ps.flatMap Path.encode).length) ↔ True from iff_true_intro ⟨hinv, rfl⟩,
    Assn.pure_true, one_mul]

theorem trimWitnessLoop_meets {w : ℕ} {p : Program} {f branchP : ℕ} (hw : 6 < 2 ^ w)
    (hproc : p.procs[f]? = some (trimWitnessLoop branchP))
    (hbr : Meets w p branchP ((trimOneBranchSpec w).withCost fun x _ => trimOneBranchCost x.1.n x.1.m)) :
    Meets w p f ((trimWitnessLoopSpec w).withCost fun x _ =>
      trimWitnessLoopCost x.2.1.length x.1.n x.1.m) := by
  sep_enter ⟨G, X, pairs, R, W, rw, ro⟩ with
    hG hm hW hR_lbls_len hplen_le hRn_le hLbl_ok hlen_of_lbl hgfit hstepfit hlblfit hbtfit hwfit hofit
  have hW_bt_len : W.branchTrees.length = R.graph.n := hW.2.1
  wr_set stepW0 := 6 * (G.n + G.m) + 3
  have hout1 : outPtr + 1 < 2 ^ w := by unfold trimOutSpace at hofit; wr_omega
  sep_step -- outPos := outPtr + 1
  sep_step -- k := 0
  sep_apply (congrArg (Assn.tank outPtr)
    (show trimOutSpace X.length G.n + ro = 1 + (X.length * (2 * G.n + 3) + ro) by
      unfold trimOutSpace; wr_omega))
  sep_apply Assn.tank_take outPtr 1 (X.length * (2 * G.n + 3) + ro)
  sep_apply (show Assn.list outPtr (List.replicate 1 0) = (outPtr ↦ 0) by simp)
  have hsp0_L : Assn.list lblStart (R.labels.flatMap encList) =
      Assn.list lblStart ((R.labels.take 0).flatMap encList) *
      Assn.list (lblStart + ((R.labels.take 0).flatMap encList).length) ((R.labels.drop 0).flatMap encList) := by simp
  have hsp0_T : Assn.list btStart (W.branchTrees.flatMap encList) =
      Assn.list btStart ((W.branchTrees.take 0).flatMap encList) *
      Assn.list (btStart + ((W.branchTrees.take 0).flatMap encList).length)
        ((W.branchTrees.drop 0).flatMap encList) := by simp
  have hsp0_W : Assn.tank work (trimWorkSpace X.length G.n G.m + rw) =
      Assn.block work (0 * stepW0) *
      Assn.tank (work + 0 * stepW0) ((X.length - 0) * stepW0 + rw) := by
    simp [trimWorkSpace, stepW0]
  have hsp0_O : Assn.tank (outPtr + 1) (X.length * (2 * G.n + 3) + ro) ≤
      trimOutAssn G X pairs R W outPtr ro 0 (outPtr + 1) := by
    have h := trimOutAssn_intro (G := G) (X := X) (pairs := pairs) (R := R) (W := W)
      (outPtr := outPtr) (ro := ro) (i := 0) []
      ⟨Nat.zero_le _, rfl, by simp, fun j hj => by simp at hj⟩
    simpa using h
  sep_apply hsp0_L
  sep_apply hsp0_T
  sep_apply hsp0_W
  sep_apply hsp0_O
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    let pL_i := lblStart + ((R.labels.take i).flatMap encList).length
    let pT_i := btStart + ((W.branchTrees.take i).flatMap encList).length
    ⟨[gPtr, xPtr, R.graph.n, stepW0, pL_i, pT_i, work + i * stepW0, outPtr,
      st.1, min i pairs.length, i, st.2.1, st.2.2],
      True,
      (trimOneBranchCost G.n G.m + 90) * (R.graph.n - i) + 30,
      [Assn.list gPtr G.encode, Assn.list xPtr X,
       Assn.list lblStart ((R.labels.take i).flatMap encList),
       Assn.list pL_i ((R.labels.drop i).flatMap encList),
       Assn.list btStart ((W.branchTrees.take i).flatMap encList),
       Assn.list pT_i ((W.branchTrees.drop i).flatMap encList),
       Assn.block work (i * stepW0),
       Assn.tank (work + i * stepW0) ((X.length - i) * stepW0 + rw),
       outPtr ↦ 0,
       trimOutAssn G X pairs R W outPtr ro i st.1]⟩)
    with ⟨outPos_cur, lLen_old, tLen_old⟩
  · have hdrop_L : R.labels.drop i = (R.labels[i]'(by wr_omega)) :: R.labels.drop (i + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    have htake_L : R.labels.take (i + 1) = R.labels.take i ++ [R.labels[i]'(by wr_omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega)]; rfl
    have hdrop_T : W.branchTrees.drop i = (W.branchTrees[i]'(by wr_omega)) :: W.branchTrees.drop (i + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    have htake_T : W.branchTrees.take (i + 1) = W.branchTrees.take i ++ [W.branchTrees[i]'(by wr_omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega)]; rfl
    have hLi_eq : R.labels[i]'(by wr_omega) = R.labels.getD i [] := (List.getD_eq_getElem _ _ _).symm
    have hTi_eq : W.branchTrees[i]'(by wr_omega) = W.branchTrees.getD i [] := (List.getD_eq_getElem _ _ _).symm
    wr_set lList := R.labels.getD i []
    wr_set T := W.branchTrees.getD i []
    have hspL : Assn.list (lblStart + ((R.labels.take i).flatMap encList).length)
          ((R.labels.drop i).flatMap encList) =
        Assn.list (lblStart + ((R.labels.take i).flatMap encList).length) (encList lList) *
        Assn.list (lblStart + ((R.labels.take (i + 1)).flatMap encList).length)
          ((R.labels.drop (i + 1)).flatMap encList) := by
      rw [hdrop_L, List.flatMap_cons, Assn.list_append, htake_L, List.flatMap_append,
        List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hLi_eq]
      rw [show lblStart + ((R.labels.take i).flatMap encList).length + (encList lList).length =
        lblStart + (((R.labels.take i).flatMap encList).length + (encList lList).length) by wr_omega]
    have hspT : Assn.list (btStart + ((W.branchTrees.take i).flatMap encList).length)
          ((W.branchTrees.drop i).flatMap encList) =
        Assn.list (btStart + ((W.branchTrees.take i).flatMap encList).length) (encList T) *
        Assn.list (btStart + ((W.branchTrees.take (i + 1)).flatMap encList).length)
          ((W.branchTrees.drop (i + 1)).flatMap encList) := by
      rw [hdrop_T, List.flatMap_cons, Assn.list_append, htake_T, List.flatMap_append,
        List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hTi_eq]
      rw [show btStart + ((W.branchTrees.take i).flatMap encList).length + (encList T).length =
        btStart + (((W.branchTrees.take i).flatMap encList).length + (encList T).length) by wr_omega]
    sep_apply hspL
    sep_apply hspT
    have hL_hd : Assn.list (lblStart + ((R.labels.take i).flatMap encList).length) (encList lList) =
        (lblStart + ((R.labels.take i).flatMap encList).length ↦ lList.length) *
        Assn.list (lblStart + ((R.labels.take i).flatMap encList).length + 1) lList := by
      simp [encList, Assn.list_cons]
    have hT_hd : Assn.list (btStart + ((W.branchTrees.take i).flatMap encList).length) (encList T) =
        (btStart + ((W.branchTrees.take i).flatMap encList).length ↦ T.length) *
        Assn.list (btStart + ((W.branchTrees.take i).flatMap encList).length + 1) T := by
      simp [encList, Assn.list_cons]
    simp only [trimOutAssn]
    sep_apply hL_hd
    sep_step -- lLen := mem[pL] (also opens `⨆ Ps` from `trimOutAssn`)
    have hloop_inv : TrimLoopInv G X pairs R W i Ps := by assumption
    have hout_eq : outPos_cur = outPtr + 1 + (Ps.flatMap Path.encode).length := by assumption
    subst hout_eq
    have hi_le := hloop_inv.i_le
    have hPs_len := hloop_inv.len
    have henc_le := hloop_inv.enc_le
    have hPs_ok := hloop_inv.paths_ok
    sep_apply hL_hd.symm
    sep_apply hT_hd
    sep_step -- tLen := mem[pT]
    sep_apply hT_hd.symm
    have hwk_sp : (X.length - i) * stepW0 + rw = stepW0 + ((X.length - (i + 1)) * stepW0 + rw) := by
      have : X.length - i = 1 + (X.length - (i + 1)) := by wr_omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hout_sp : X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length + ro =
        (2 * G.n + 3) + (X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length - (2 * G.n + 3) + ro) := by
      have h1 : (i + 1) * (2 * G.n + 3) ≤ X.length * (2 * G.n + 3) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.succ_mul] at h1; wr_omega
    sep_apply (congrArg (Assn.tank (work + i * stepW0)) hwk_sp)
    sep_apply (congrArg (Assn.tank (outPtr + 1 + (Ps.flatMap Path.encode).length)) hout_sp)
    have hLbl_i : IsMatchingBranchLabel pairs i lList := hLbl_ok i hhi
    have hpT_fit : btStart + ((W.branchTrees.take i).flatMap encList).length + 1 < 2 ^ w := by
      have h1 : ((W.branchTrees.take i).flatMap encList).length + (encList T).length ≤
          (W.branchTrees.flatMap encList).length := by
        calc ((W.branchTrees.take i).flatMap encList).length + (encList T).length
            ≤ ((W.branchTrees.take i).flatMap encList).length +
                ((W.branchTrees.drop i).flatMap encList).length := by
              rw [hdrop_T, List.flatMap_cons, List.length_append, hTi_eq]; wr_omega
          _ = ((W.branchTrees.take i ++ W.branchTrees.drop i).flatMap encList).length := by
              rw [List.flatMap_append, List.length_append]
          _ = (W.branchTrees.flatMap encList).length := by rw [List.take_append_drop]
      have h2 : 1 ≤ (encList T).length := by simp [encList]
      wr_omega
    have hwCur_fit : work + i * stepW0 + (6 * (G.n + G.m) + 3) +
        ((X.length - (i + 1)) * stepW0 + rw) < 2 ^ w := by
      have hmul : i * stepW0 + stepW0 + (X.length - (i + 1)) * stepW0 = X.length * stepW0 := by
        calc i * stepW0 + stepW0 + (X.length - (i + 1)) * stepW0
            = (i + 1) * stepW0 + (X.length - (i + 1)) * stepW0 := by rw [Nat.succ_mul]
          _ = (i + 1 + (X.length - (i + 1))) * stepW0 := (Nat.add_mul _ _ _).symm
          _ = X.length * stepW0 := by rw [show i + 1 + (X.length - (i + 1)) = X.length by wr_omega]
      unfold trimWorkSpace at hwfit; dsimp only [stepW0] at hmul ⊢; wr_omega
    have houtPos_fit : outPtr + 1 + (Ps.flatMap Path.encode).length + (2 * G.n + 3) +
        (X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length - (2 * G.n + 3) + ro) < 2 ^ w := by
      unfold trimOutSpace at hofit
      have h1 : (i + 1) * (2 * G.n + 3) ≤ X.length * (2 * G.n + 3) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.succ_mul] at h1; wr_omega
    sep_step from (G, X, pairs, R, W, i,
      (X.length - (i + 1)) * stepW0 + rw,
      X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length - (2 * G.n + 3) + ro) -- outPos := branchP(...)
    subst houtPos
    have hbr_out : (if hlt : i < pairs.length then
        ∃ P : Path, outPs = [P] ∧
          P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
          P.first = X.getD (pairs[i]'hlt).1 0 ∧
          P.last = X.getD (pairs[i]'hlt).2 0 ∧
          (∀ v ∈ P.verts, v ∈ W.branches.getD i []) ∧
          (∀ e ∈ P.edges, e ∈ T)
       else outPs = []) := by assumption
    have hlen_l : lList.length = if i < pairs.length then 2 else 1 := hlen_of_lbl i hhi
    have hPs_next : TrimLoopInv G X pairs R W (i + 1) (Ps ++ outPs) := by
      by_cases hlt : i < pairs.length
      · simp only [hlt, ↓reduceDIte] at hbr_out
        obtain ⟨P, rfl, hPp, hPf, hPl, hPv, _⟩ := hbr_out
        refine ⟨by wr_omega, by simp [hPs_len]; wr_omega, by
            rw [List.flatMap_append, List.length_append, Nat.succ_mul]; wr_omega,
          fun j hj => ?_⟩
        by_cases hjlt : j < i
        · have hget : (Ps ++ [P]).getD j ⟨[], []⟩ = Ps.getD j ⟨[], []⟩ :=
            List.getD_append _ _ _ _ (by wr_omega)
          dsimp only; rw [hget]; exact hPs_ok j (by wr_omega)
        · have hji : j = i := by wr_omega
          subst hji
          have hget : (Ps ++ [P]).getD j ⟨[], []⟩ = P := by
            rw [List.getD_append_right _ _ _ _ (by wr_omega)]
            have : j - Ps.length = 0 := by wr_omega
            rw [this]; rfl
          dsimp only; rw [hget]; exact ⟨hPp, hPf, hPl, hPv⟩
      · simp only [hlt, ↓reduceDIte] at hbr_out
        subst hbr_out
        refine ⟨by wr_omega, by simp [hPs_len]; wr_omega, by
            rw [List.append_nil, Nat.succ_mul]; wr_omega,
          fun j hj => by simpa using hPs_ok j (by wr_omega)⟩
    have hcomb_L : Assn.list lblStart ((R.labels.take i).flatMap encList) *
        Assn.list (lblStart + ((R.labels.take i).flatMap encList).length) (encList lList) =
        Assn.list lblStart ((R.labels.take (i + 1)).flatMap encList) := by
      rw [htake_L, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Assn.list_append, hLi_eq]
    have hcomb_T : Assn.list btStart ((W.branchTrees.take i).flatMap encList) *
        Assn.list (btStart + ((W.branchTrees.take i).flatMap encList).length) (encList T) =
        Assn.list btStart ((W.branchTrees.take (i + 1)).flatMap encList) := by
      rw [htake_T, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Assn.list_append, hTi_eq]
    have hcomb_W : Assn.block work (i * stepW0) * Assn.block (work + i * stepW0) stepW0 =
        Assn.block work ((i + 1) * stepW0) := by
      rw [← Assn.block_add, Nat.succ_mul]
    have hcomb_O : Assn.list (outPtr + 1) (Ps.flatMap Path.encode) *
        Assn.list (outPtr + 1 + (Ps.flatMap Path.encode).length) (outPs.flatMap Path.encode) =
        Assn.list (outPtr + 1) ((Ps ++ outPs).flatMap Path.encode) := by
      rw [List.flatMap_append, Assn.list_append]
    sep_apply hcomb_L
    sep_apply hcomb_T
    sep_apply hcomb_W
    sep_apply hcomb_O
    have hL_len_S : ((R.labels.take (i + 1)).flatMap encList).length =
        ((R.labels.take i).flatMap encList).length + (1 + lList.length) := by
      rw [htake_L, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hLi_eq]; simp [encList]; wr_omega
    have hT_len_S : ((W.branchTrees.take (i + 1)).flatMap encList).length =
        ((W.branchTrees.take i).flatMap encList).length + (1 + T.length) := by
      rw [htake_T, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hTi_eq]; simp [encList]; wr_omega
    have hO_len_S : ((Ps ++ outPs).flatMap Path.encode).length =
        (Ps.flatMap Path.encode).length + (outPs.flatMap Path.encode).length := by
      rw [List.flatMap_append, List.length_append]
    have houtPs_le : (outPs.flatMap Path.encode).length ≤ 2 * G.n + 3 := by assumption
    have htankW_next : Assn.tank (work + i * stepW0 + (6 * (G.n + G.m) + 3))
          ((X.length - (i + 1)) * stepW0 + rw) =
        Assn.tank (work + (i + 1) * stepW0) ((X.length - (i + 1)) * stepW0 + rw) := by
      congr 1; dsimp only [stepW0]; rw [Nat.add_assoc, ← Nat.succ_mul]
    have htankO_next : Assn.tank (outPtr + 1 + (Ps.flatMap Path.encode).length + (outPs.flatMap Path.encode).length)
          (2 * G.n + 3 - (outPs.flatMap Path.encode).length +
            (X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length - (2 * G.n + 3) + ro)) =
        Assn.tank (outPtr + 1 + ((Ps ++ outPs).flatMap Path.encode).length)
          (X.length * (2 * G.n + 3) - ((Ps ++ outPs).flatMap Path.encode).length + ro) := by
      have h1 : (i + 1) * (2 * G.n + 3) ≤ X.length * (2 * G.n + 3) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.succ_mul] at h1
      congr 1 <;> wr_omega
    sep_apply htankW_next
    sep_apply htankO_next
    sep_apply (trimOutAssn_intro (G := G) (X := X) (pairs := pairs) (R := R) (W := W)
      (outPtr := outPtr) (ro := ro) (i := i + 1) (Ps ++ outPs) hPs_next)
    have hout_rw : trimOutAssn G X pairs R W outPtr ro (i + 1)
          (outPtr + 1 + ((Ps ++ outPs).flatMap Path.encode).length) =
        trimOutAssn G X pairs R W outPtr ro (i + 1)
          (outPtr + 1 + (Ps.flatMap Path.encode).length + (outPs.flatMap Path.encode).length) := by
      congr 1; wr_omega
    sep_apply hout_rw
    have hl_ge1 : 1 ≤ lList.length := by rw [hlen_l]; split_ifs <;> wr_omega
    have hk_next : min i pairs.length + (lList.length - 1) = min (i + 1) pairs.length := by
      rw [hlen_l]; split_ifs <;> wr_omega
    have hwCur_next : work + i * stepW0 + stepW0 = work + (i + 1) * stepW0 := by
      rw [Nat.add_assoc, ← Nat.succ_mul]
    have hpL_next : lblStart + ((R.labels.take i).flatMap encList).length + 1 + lList.length =
        lblStart + ((R.labels.take (i + 1)).flatMap encList).length := by wr_omega
    have hpL_fit : lblStart + ((R.labels.take i).flatMap encList).length + 1 + lList.length < 2 ^ w := by
      have h1 : ((R.labels.take (i + 1)).flatMap encList).length ≤ (R.labels.flatMap encList).length := by
        calc ((R.labels.take (i + 1)).flatMap encList).length
            ≤ ((R.labels.take (i + 1)).flatMap encList).length +
                ((R.labels.drop (i + 1)).flatMap encList).length := Nat.le_add_right _ _
          _ = ((R.labels.take (i + 1) ++ R.labels.drop (i + 1)).flatMap encList).length := by
              rw [List.flatMap_append, List.length_append]
          _ = (R.labels.flatMap encList).length := by rw [List.take_append_drop]
      wr_omega
    have hpT_next : btStart + ((W.branchTrees.take i).flatMap encList).length + 1 + T.length =
        btStart + ((W.branchTrees.take (i + 1)).flatMap encList).length := by wr_omega
    have hpT_next_fit : btStart + ((W.branchTrees.take i).flatMap encList).length + 1 + T.length < 2 ^ w := by
      have h1 : ((W.branchTrees.take (i + 1)).flatMap encList).length ≤ (W.branchTrees.flatMap encList).length := by
        calc ((W.branchTrees.take (i + 1)).flatMap encList).length
            ≤ ((W.branchTrees.take (i + 1)).flatMap encList).length +
                ((W.branchTrees.drop (i + 1)).flatMap encList).length := Nat.le_add_right _ _
          _ = ((W.branchTrees.take (i + 1) ++ W.branchTrees.drop (i + 1)).flatMap encList).length := by
              rw [List.flatMap_append, List.length_append]
          _ = (W.branchTrees.flatMap encList).length := by rw [List.take_append_drop]
      wr_omega
    sep_step -- k := k + (lLen - 1)
    subst hk
    sep_step -- wCur := wCur + stepW
    subst hwCur
    sep_step -- pL := pL + 1 + lLen
    subst hpL
    sep_step -- pT := pT + 1 + tLen
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le (outPtr + 1 + (Ps.flatMap Path.encode).length + (outPs.flatMap Path.encode).length,
        lList.length, T.length) le_rfl) le_rfl)
    have hset10 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x : ℕ),
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12].set 10 x =
          [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, x, a11, a12] :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    rw [hset10, hpL_next, hpT_next, hwCur_next, hk_next]
    wr_set cL : ℤ := (↑(trimOneBranchCost G.n G.m) + 90) * (↑R.graph.n - ↑i) + 30 - 8 -
      ↑(trimOneBranchCost G.n G.m) - 33
    wr_set cR : ℤ := (↑(trimOneBranchCost G.n G.m) + 90) * (↑R.graph.n - ↑(i + 1)) + 30
    have hdiff : 0 ≤ cL - cR := by
      dsimp only [cL, cR]; push_cast
      have hlin : ((trimOneBranchCost G.n G.m : ℤ) + 90) * ((R.graph.n : ℤ) - (i : ℤ)) -
          ((trimOneBranchCost G.n G.m : ℤ) + 90) * ((R.graph.n : ℤ) - ((i : ℤ) + 1)) =
          (trimOneBranchCost G.n G.m : ℤ) + 90 := by ring
      wr_linarith
    rw [show (argRegs _ = argRegs _ ∧ True) ↔ True from iff_true_intro ⟨rfl, trivial⟩,
      Assn.pure_true, one_mul, Assn.credits_sub cL cR]
    refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hdiff))
    simp only [List.prod_cons, List.prod_nil, mul_one, trimOutAssn]; ac_rfl
  · rw [List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega),
      List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega)]
    simp only [List.flatMap_nil, Assn.list_nil, trimOutAssn]
    sep_step -- mem[outPtr] := k (also opens `⨆ Ps` from `trimOutAssn`)
    have hloop_inv : TrimLoopInv G X pairs R W R.graph.n Ps := by assumption
    have hout_eq : outPos_cur = outPtr + 1 + (Ps.flatMap Path.encode).length := by assumption
    subst hout_eq
    have hPs_len := hloop_inv.len
    have henc_le := hloop_inv.enc_le
    have hPs_ok := hloop_inv.paths_ok
    have hmin_eq : min R.graph.n pairs.length = pairs.length := Nat.min_eq_right (by wr_omega)
    rw [hmin_eq] at hPs_len
    sep_apply Assn.tank_take (work + R.graph.n * stepW0) ((X.length - R.graph.n) * stepW0) rw
    sep_apply Assn.list_le_block (a := work + R.graph.n * stepW0)
      (List.length_replicate (n := (X.length - R.graph.n) * stepW0) (a := 0))
    sep_run
    have hbw : Assn.block work (R.graph.n * stepW0) *
        Assn.block (work + R.graph.n * stepW0) ((X.length - R.graph.n) * stepW0) =
        Assn.block work (trimWorkSpace X.length G.n G.m) := by
      rw [← Assn.block_add, ← Nat.add_mul, show R.graph.n + (X.length - R.graph.n) = X.length by wr_omega]
      rfl
    sep_apply hbw
    have htx_comb : (outPtr ↦ pairs.length) * Assn.list (outPtr + 1) (Ps.flatMap Path.encode) =
        Assn.list outPtr (Transaction.encode ⟨Ps⟩) := by
      simp [Transaction.encode, hPs_len, Assn.list_cons]
    sep_apply htx_comb
    rw [show work + R.graph.n * stepW0 + (X.length - R.graph.n) * stepW0 =
          work + trimWorkSpace X.length G.n G.m by
        rw [Nat.add_assoc, ← Nat.add_mul, show R.graph.n + (X.length - R.graph.n) = X.length by wr_omega]; rfl,
      show outPtr + 1 + (Ps.flatMap Path.encode).length = outPtr + (Transaction.encode ⟨Ps⟩).length by
        simp [Transaction.encode]; wr_omega,
      show X.length * (2 * G.n + 3) - (Ps.flatMap Path.encode).length =
          trimOutSpace X.length G.n - (Transaction.encode ⟨Ps⟩).length by
        simp [trimOutSpace, Transaction.encode]; wr_omega]
    sep_entail
    · have h1 : R.graph.n * (2 * G.n + 3) ≤ X.length * (2 * G.n + 3) :=
        Nat.mul_le_mul_right _ hRn_le
      simp only [trimOutSpace, Transaction.encode, List.length_cons]; wr_omega
    · exact fun k hk => hPs_ok k (by wr_omega)
  · have hmul : (trimOneBranchCost G.n G.m + 90) * R.graph.n + 9 * R.graph.n + 60 ≤
        trimWitnessLoopCost X.length G.n G.m := by
      unfold trimWitnessLoopCost trimOneBranchCost
      have h1 : (210 * G.n + 400 * G.m + 589) * R.graph.n ≤
          (210 * G.n + 400 * G.m + 600) * X.length :=
        Nat.mul_le_mul (by wr_omega) hRn_le
      have h2 : (210 * G.n + 400 * G.m + 490 + 90) * R.graph.n + 9 * R.graph.n =
          (210 * G.n + 400 * G.m + 589) * R.graph.n := by ring
      have h3 : (210 * G.n + 400 * G.m + 600) * X.length =
          X.length * (210 * G.n + 400 * G.m + 600) := Nat.mul_comm _ _
      wr_omega
    have hcast : (((trimOneBranchCost G.n G.m + 90) * R.graph.n + 9 * R.graph.n + 60 : ℕ) : ℤ) ≤
        (trimWitnessLoopCost X.length G.n G.m : ℤ) := Nat.cast_le (α := ℤ).mpr hmul
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast ⊢
    wr_linarith

/-- Given `G.encode` at `gPtr`, `X` at `xPtr`, and `R.encode ++ W.encode` at `resPtr` (where
`R = matchingConcreteRow X.length pairs` and `W.IsValid G X R`), extract a simple path in `G`
from each pair-labeled branch tree and emit `Transaction.encode ⟨Ps⟩` at `outPtr` with
`RealizesMatching G X pairs Ps`, returning the end pointer `outPtr + (Transaction.encode ⟨Ps⟩).length`. -/
wram_def trimWitnessToPaths (skipP loopP : ℕ) (gPtr, xPtr, resPtr, work, outPtr) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  stepW := 6 * (n + m) + 3
  nV := mem[resPtr]
  lblStart := resPtr + 3
  brCntPtr := skipP(lblStart, nV)
  btCntPtr := skipP(brCntPtr + 1, nV)
  outEnd := loopP(gPtr, xPtr, nV, stepW, lblStart, btCntPtr + 1, work, outPtr)
  return outEnd
}

def trimWitnessToPathsSpec (w : ℕ) :
    Spec (Graph × List ℕ × List (ℕ × ℕ) × RowWitness × ℕ × ℕ) where
  pre := fun (G, X, pairs, W, rw, ro) args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (resPtr : ℕ) (work : ℕ) (outPtr : ℕ),
      let R := matchingConcreteRow X.length pairs
      ⌜args = [gPtr, xPtr, resPtr, work, outPtr] ∧
        G.IsValid ∧ IsPartialMatching X.length pairs ∧ W.IsValid G X R ∧
        gPtr + 1 + 1 + (G.m + G.m) < 2 ^ w ∧
        6 * (G.n + G.m) + 3 < 2 ^ w ∧
        resPtr + (R.encode ++ W.encode).length < 2 ^ w ∧
        work + trimWorkSpace X.length G.n G.m + rw < 2 ^ w ∧
        outPtr + trimOutSpace X.length G.n + ro < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list resPtr (R.encode ++ W.encode) *
      Assn.tank work (trimWorkSpace X.length G.n G.m + rw) *
      Assn.tank outPtr (trimOutSpace X.length G.n + ro)
  post := fun (G, X, pairs, W, rw, ro) args ret =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (resPtr : ℕ) (work : ℕ) (outPtr : ℕ) (Ps : List Path),
      let R := matchingConcreteRow X.length pairs
      ⌜args = [gPtr, xPtr, resPtr, work, outPtr] ∧
        ret = outPtr + (Transaction.encode ⟨Ps⟩).length ∧
        (Transaction.encode ⟨Ps⟩).length ≤ trimOutSpace X.length G.n ∧
        RealizesMatching G X pairs Ps⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list resPtr (R.encode ++ W.encode) *
      Assn.block work (trimWorkSpace X.length G.n G.m) *
      Assn.tank (work + trimWorkSpace X.length G.n G.m) rw *
      Assn.list outPtr (Transaction.encode ⟨Ps⟩) *
      Assn.tank (outPtr + (Transaction.encode ⟨Ps⟩).length)
        (trimOutSpace X.length G.n - (Transaction.encode ⟨Ps⟩).length + ro)

def trimWitnessToPathsCost (a n m : ℕ) : ℕ := a * (210 * n + 400 * m + 700) + 300

theorem trimWitnessToPaths_meets {w : ℕ} {p : Program} {f skipP loopP : ℕ} (hw : 6 < 2 ^ w)
    (hproc : p.procs[f]? = some (trimWitnessToPaths skipP loopP))
    (hskip : Meets w p skipP ((skipEncListsSpec w).withCost fun xss _ => skipEncListsCost xss.length))
    (hloop : Meets w p loopP ((trimWitnessLoopSpec w).withCost fun x _ =>
      trimWitnessLoopCost x.2.1.length x.1.n x.1.m)) :
    Meets w p f ((trimWitnessToPathsSpec w).withCost fun x _ =>
      trimWitnessToPathsCost x.2.1.length x.1.n x.1.m) := by
  sep_enter ⟨G, X, pairs, W, rw, ro⟩ with hG hm hW hgfit hstepfit hresfit hwfit hofit
  generalize hR_def : matchingConcreteRow X.length pairs = R at hW hresfit ⊢
  have hu_len := matchingUnused_length hm
  have hRn : R.graph.n = pairs.length + (matchingUnused X.length pairs).length := by
    rw [← hR_def]; simp [matchingConcreteRow]
  have hplen_le : pairs.length ≤ R.graph.n := by wr_omega
  have hRn_le : R.graph.n ≤ X.length := by wr_omega
  have hR_lbls_len : R.labels.length = R.graph.n := by
    rw [← hR_def]; exact (matchingConcreteRow_isValid hm).2.1
  have hW_br_len : W.branches.length = R.graph.n := hW.1
  have hW_bt_len : W.branchTrees.length = R.graph.n := hW.2.1
  have hLbl_ok : ∀ j < R.graph.n, IsMatchingBranchLabel pairs j (R.labels.getD j []) := by
    intro j hj
    unfold IsMatchingBranchLabel
    split_ifs with hlt
    · rw [← hR_def]; simp only [matchingConcreteRow]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_left (by simp [hlt]), List.getElem_map]
    · rw [← hR_def]; simp only [matchingConcreteRow]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega), List.getElem_map]; simp
  have hW_orig : W.IsValid G X (matchingConcreteRow X.length pairs) := hR_def ▸ hW
  have hlen_of_lbl : ∀ j < R.graph.n, (R.labels.getD j []).length = if j < pairs.length then 2 else 1 := by
    intro j hj
    have h := hLbl_ok j hj
    by_cases hlt : j < pairs.length
    · have hl : R.labels.getD j [] = [(pairs[j]'hlt).1, (pairs[j]'hlt).2] := by
        simpa [IsMatchingBranchLabel, hlt] using h
      rw [hl]; simp [hlt]
    · rw [← hR_def]; simp only [matchingConcreteRow, hlt, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega), List.getElem_map]; rfl
  have hRW_split : Assn.list resPtr (R.encode ++ W.encode) =
      (resPtr ↦ R.graph.n) * (resPtr + 1 ↦ 0) * (resPtr + 2 ↦ R.graph.n) *
      Assn.list (resPtr + 3) (R.labels.flatMap encList) *
      (resPtr + 3 + (R.labels.flatMap encList).length ↦ R.graph.n) *
      Assn.list (resPtr + 3 + (R.labels.flatMap encList).length + 1) (W.branches.flatMap encList) *
      (resPtr + 3 + (R.labels.flatMap encList).length + 1 + (W.branches.flatMap encList).length ↦ R.graph.n) *
      Assn.list (resPtr + 3 + (R.labels.flatMap encList).length + 1 + (W.branches.flatMap encList).length + 1)
        (W.branchTrees.flatMap encList) *
      Assn.list (resPtr + 3 + (R.labels.flatMap encList).length + 1 + (W.branches.flatMap encList).length + 1 +
          (W.branchTrees.flatMap encList).length) (encList W.joinEdges) := by
    have h1 : R.encode = [R.graph.n, 0, R.graph.n] ++ R.labels.flatMap encList := by
      rw [← hR_def]; simp [ConcreteRow.encode, Graph.encode, encPairs, encLists, matchingConcreteRow]
    have h2 : W.encode = [R.graph.n] ++ W.branches.flatMap encList ++
        [R.graph.n] ++ W.branchTrees.flatMap encList ++ encList W.joinEdges := by
      simp [RowWitness.encode, encLists, hW_br_len, hW_bt_len, List.cons_append]
    rw [h1, h2]
    wr_set sL := (R.labels.flatMap encList).length
    wr_set sB := (W.branches.flatMap encList).length
    wr_set sT := (W.branchTrees.flatMap encList).length
    simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
      List.length_append, List.length_cons, List.length_nil]
    rw [show resPtr + 1 + 1 = resPtr + 2 by wr_omega,
      show resPtr + (0 + 1 + 1 + 1) = resPtr + 3 by wr_omega,
      show resPtr + (0 + 1 + 1 + 1 + sL) = resPtr + 3 + sL by wr_omega,
      show resPtr + 3 + sL + (0 + 1) = resPtr + 3 + sL + 1 by wr_omega,
      show resPtr + 3 + sL + (0 + 1 + sB) = resPtr + 3 + sL + 1 + sB by wr_omega,
      show resPtr + 3 + sL + (0 + 1 + sB + (0 + 1)) = resPtr + 3 + sL + 1 + sB + 1 by wr_omega,
      show resPtr + 3 + sL + (0 + 1 + sB + (0 + 1) + sT) = resPtr + 3 + sL + 1 + sB + 1 + sT by wr_omega]
    ac_rfl
  have hRW_len : (R.encode ++ W.encode).length =
      3 + (R.labels.flatMap encList).length + 1 + (W.branches.flatMap encList).length + 1 +
      (W.branchTrees.flatMap encList).length + (encList W.joinEdges).length := by
    have h1 : R.encode = [R.graph.n, 0, R.graph.n] ++ R.labels.flatMap encList := by
      rw [← hR_def]; simp [ConcreteRow.encode, Graph.encode, encPairs, encLists, matchingConcreteRow]
    have h2 : W.encode = [R.graph.n] ++ W.branches.flatMap encList ++
        [R.graph.n] ++ W.branchTrees.flatMap encList ++ encList W.joinEdges := by
      simp [RowWitness.encode, encLists, hW_br_len, hW_bt_len, List.cons_append]
    rw [h1, h2]; simp; wr_omega
  have hR_enc : R.encode ++ W.encode = (matchingConcreteRow X.length pairs).encode ++ W.encode := by
    rw [hR_def]
  clear hR_def
  sep_apply hRW_split
  sep_apply list_encode_eq gPtr G
  sep_step -- n := mem[gPtr]
  sep_step -- m := mem[gPtr + 1]
  sep_apply (list_encode_eq gPtr G).symm
  sep_step -- stepW := 6 * (n + m) + 3
  subst hstepW
  sep_step -- nV := mem[resPtr]
  subst hnV
  sep_step -- lblStart := resPtr + 3
  sep_step -- brCntPtr := skipP(lblStart, nV)
  subst hbrCntPtr
  sep_step -- btCntPtr := skipP(brCntPtr + 1, nV)
  subst hbtCntPtr
  have hlbl_fit : resPtr + 3 + (R.labels.flatMap encList).length < 2 ^ w := by wr_omega
  have hbt_fit : resPtr + 3 + (R.labels.flatMap encList).length + 1 +
      (W.branches.flatMap encList).length + 1 + (W.branchTrees.flatMap encList).length < 2 ^ w := by wr_omega
  sep_step from (G, X, pairs, R, W, rw, ro) -- outEnd := loopP(...)
  subst houtEnd
  sep_run
  · sep_apply hRW_split.symm
    sep_entail
    have hle : trimWitnessLoopCost X.length G.n G.m + 2 * skipEncListsCost R.graph.n + 120 ≤
        trimWitnessToPathsCost X.length G.n G.m := by
      unfold trimWitnessToPathsCost trimWitnessLoopCost skipEncListsCost
      have h1 : X.length * (210 * G.n + 400 * G.m + 600) + 100 * X.length =
          X.length * (210 * G.n + 400 * G.m + 700) := by ring
      wr_omega
    have hcast : (trimWitnessLoopCost X.length G.n G.m : ℤ) +
        2 * (skipEncListsCost R.graph.n : ℤ) + 120 ≤
        (trimWitnessToPathsCost X.length G.n G.m : ℤ) := by exact_mod_cast hle
    rw [hR_lbls_len, hW_br_len]
    wr_linarith
  · exact realizesMatching_of_branchPaths hW_orig (by assumption) (by assumption)

/-! ## 9. The linkable module `trimMod` -/

/-- The linkable Word-RAM module containing all matching-row encoding, witness trimming, and
restriction-transaction edge remapping procedures. Calls `incBuild` from `MinorDecomp.Wram.incMod`.
-/
def trimMod : Module String :=
  ⟨[("encodeOneMatchingRow", fun _ => encodeOneMatchingRow),
    ("encodeMatchingRows", fun idx => encodeMatchingRows (idx "encodeOneMatchingRow")),
    ("skipEncLists", fun _ => skipEncLists),
    ("buildTreeGraph", fun _ => buildTreeGraph),
    ("bfsParentScan", fun _ => bfsParentScan),
    ("bfsParent", fun idx => bfsParent (idx "bfsParentScan")),
    ("backtrackTreePath", fun _ => backtrackTreePath),
    ("extractOneTreePath", fun idx => extractOneTreePath
      (idx "buildTreeGraph") (idx "incBuild") (idx "bfsParent") (idx "backtrackTreePath")),
    ("trimOneBranch", fun idx => trimOneBranch (idx "extractOneTreePath")),
    ("trimWitnessLoop", fun idx => trimWitnessLoop (idx "trimOneBranch")),
    ("trimWitnessToPaths", fun idx => trimWitnessToPaths
      (idx "skipEncLists") (idx "trimWitnessLoop")),
    ("remapTxEdges", fun _ => remapTxEdges)]⟩

theorem trimMod_noRand : trimMod.NoRand := by
  unfold trimMod; wram_no_rand

/-- Every procedure in `trimMod` meets its exact cost specification whenever `trimMod`, `incMod`,
and `arrayMod` are placed in `p` and `6 < 2 ^ w`. -/
theorem trimMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 6 < 2 ^ w)
    (ht : trimMod.Placed p idx) (hi : incMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "encodeMatchingRows")
      ((encodeMatchingRowsSpec w).withCost fun x _ => encodeMatchingRowsCost x.1 x.2.1.length) ∧
    Meets w p (idx "trimWitnessToPaths")
      ((trimWitnessToPathsSpec w).withCost fun x _ => trimWitnessToPathsCost x.2.1.length x.1.n x.1.m) ∧
    Meets w p (idx "remapTxEdges")
      ((remapTxEdgesSpec w).withCost fun x _ => remapTxEdgesCost (Transaction.encode ⟨x.1⟩).length) := by
  have h1 : 1 < 2 ^ w := by wr_omega
  have h2 : 2 < 2 ^ w := by wr_omega
  have hOne := encodeOneMatchingRow_meets h2
    (ht.get (n := "encodeOneMatchingRow") (b := fun _ => encodeOneMatchingRow) (by first | mem_step | simp [trimMod]))
  have hRows := encodeMatchingRows_meets h2
    (ht.get (n := "encodeMatchingRows") (b := fun idx => encodeMatchingRows (idx "encodeOneMatchingRow"))
      (by first | mem_step | simp [trimMod])) hOne
  have hSkip := skipEncLists_meets h1
    (ht.get (n := "skipEncLists") (b := fun _ => skipEncLists) (by first | mem_step | simp [trimMod]))
  have hBtg := buildTreeGraph_meets (w := w)
    (ht.get (n := "buildTreeGraph") (b := fun _ => buildTreeGraph) (by first | mem_step | simp [trimMod]))
  have hInc := incBuild_meets h1
    (hi.get (n := "incBuild") (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
      (by first | mem_step | simp [incMod]))
    (incCount_meets h1 (hi.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [incMod])))
    (prefixSums_meets (w := w) (arrayMod_get ha (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod])))
    (incFill_meets h1 (hi.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [incMod])))
  have hScan := bfsParentScan_meets h1
    (ht.get (n := "bfsParentScan") (b := fun _ => bfsParentScan) (by first | mem_step | simp [trimMod]))
  have hBfs := bfsParent_meets h1
    (ht.get (n := "bfsParent") (b := fun idx => bfsParent (idx "bfsParentScan")) (by first | mem_step | simp [trimMod]))
    hScan
  have hBt := backtrackTreePath_meets (w := w)
    (ht.get (n := "backtrackTreePath") (b := fun _ => backtrackTreePath) (by first | mem_step | simp [trimMod]))
  have hExt := extractOneTreePath_meets h1
    (ht.get (n := "extractOneTreePath") (b := fun idx => extractOneTreePath
      (idx "buildTreeGraph") (idx "incBuild") (idx "bfsParent") (idx "backtrackTreePath"))
      (by first | mem_step | simp [trimMod])) hBtg hInc hBfs hBt
  have hBr := trimOneBranch_meets h2
    (ht.get (n := "trimOneBranch") (b := fun idx => trimOneBranch (idx "extractOneTreePath"))
      (by first | mem_step | simp [trimMod])) hExt
  have hLoop := trimWitnessLoop_meets hw
    (ht.get (n := "trimWitnessLoop") (b := fun idx => trimWitnessLoop (idx "trimOneBranch"))
      (by first | mem_step | simp [trimMod])) hBr
  have hTrim := trimWitnessToPaths_meets hw
    (ht.get (n := "trimWitnessToPaths") (b := fun idx => trimWitnessToPaths
      (idx "skipEncLists") (idx "trimWitnessLoop")) (by first | mem_step | simp [trimMod])) hSkip hLoop
  have hRemap := remapTxEdges_meets (w := w)
    (ht.get (n := "remapTxEdges") (b := fun _ => remapTxEdges) (by first | mem_step | simp [trimMod]))
  exact ⟨hRows, hTrim, hRemap⟩

end MinorDecomp
