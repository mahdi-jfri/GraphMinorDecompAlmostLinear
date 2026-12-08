module

public import MinorDecomp.Folio.RowIsoAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Operation 2: Table Lookup, Witness Pullback, and Fewer-Names Query (Section 14)

This file implements and verifies deterministic Word-RAM procedures for:
1. `skipEncListsProg`: skips an encoded `encLists ls` block in `O(ls.length)` steps.
2. `indexEncListsProg`: records the start pointer of every sublist in `encLists ls`.
3. `pullbackWitnessProg`: implements `RowWitness.pullback R₁ R₂ perm W₂` in `O(|W₂.encode| + rN + rM * rM₂)`.
4. `tableLookupProg`: looks up a concrete row `R` in an encoded folio table `encodeFolioTable entries`
   via `rowIsoCheckProg`, emitting a pulled-back witness on hit (`endPtr > outPtr`) or returning
   `outPtr` on miss. (Used by both `queryEntry` and Lemma 14.2 lifting.)
5. `queryFewerNamesProg`: Operation 2 (Section 14) answering queries on fewer
   names `Y ⊆ X` from a folio table on `X` by enumerating placements `pl` of the extra name
   positions into `R.graph.n + 1` slots.
6. `fewerNamesMod`: deterministic `Module String` bundling these procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `skipEncListsProg` and `indexEncListsProg` -/

/-- Skips `encLists ls` at `ptr`, returning `ptr + (encLists ls).length`. -/
wram_def skipEncListsProg (ptr) {
  k := mem[ptr]
  pos := ptr + 1
  u := 0
  while u < k {
    len := mem[pos]
    pos := pos + 1 + len
    u := u + 1
  }
  return pos
}

def rmSkipEncListsSpec (w : ℕ) : Spec (List (List ℕ)) where
  pre := fun ls args => ⨆ ptr : ℕ,
    ⌜args = [ptr] ∧ ptr + (encLists ls).length < 2 ^ w ∧ ls.length + 2 < 2 ^ w⌝ *
    Assn.list ptr (encLists ls)
  post := fun ls args endPtr => ⨆ ptr : ℕ,
    ⌜args = [ptr] ∧ endPtr = ptr + (encLists ls).length⌝ *
    Assn.list ptr (encLists ls)

def rmSkipEncListsCost (k : ℕ) : ℕ :=
  35 * k + 60

theorem rmSkipEncLists_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some skipEncListsProg) :
    Meets w prog f ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length) := by
  sep_enter ls with hptrW hkW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpos1 : 1 ≤ (encLists ls).length := by simp [encLists]
  sep_step -- k := mem[ptr]
  have hk_eq : k = ls.length := by rw [hk]; rfl
  sep_step -- pos := ptr + 1
  sep_step -- u := 0
  sep_while
    (fun (st : ℕ × ℕ) =>
      let u := st.1; let len_ := st.2
      ⟨[ptr, ls.length, ptr + encListsPrefixLen ls u, u, len_],
       u ≤ ls.length,
       30 * (ls.length - u) + 25,
       [Assn.list ptr (encLists ls)]⟩)
    (fun st => ls.length - st.1)
    from (0, 0)
    with ⟨u, len_⟩
  · have hu_lt : u < ls.length := by wr_omega
    have hget := encLists_getElem_len ls hu_lt
    have hsucc := encListsPrefixLen_succ ls hu_lt
    have hle : encListsPrefixLen ls (u + 1) ≤ (encLists ls).length := by
      rw [← encListsPrefixLen_full ls]; unfold encListsPrefixLen
      have ht : ls = ls.take (u + 1) ++ ls.drop (u + 1) := (List.take_append_drop (u + 1) ls).symm
      conv_rhs => rw [List.take_length, ht, List.flatMap_append, List.length_append]
      wr_omega
    sep_step -- len := mem[pos]
    sep_step -- pos := pos + 1 + len
    sep_step -- u := u + 1
  · have hueq : u = ls.length := by wr_omega
    subst hueq
    rw [encListsPrefixLen_full]
    sep_step -- return pos
  · unfold rmSkipEncListsCost; push_cast; wr_omega

/-- Pure list of start pointers of each sublist in `encLists ls` starting at `ptr`. -/
def encListsOffs (ptr : ℕ) (ls : List (List ℕ)) : List ℕ :=
  (List.range ls.length).map fun u => ptr + encListsPrefixLen ls u

theorem encListsOffs_length (ptr : ℕ) (ls : List (List ℕ)) :
    (encListsOffs ptr ls).length = ls.length := by simp [encListsOffs]

theorem encListsOffs_getElem (ptr : ℕ) (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    (encListsOffs ptr ls)[u]'(by simp [encListsOffs, hu]) = ptr + encListsPrefixLen ls u := by
  simp [encListsOffs]

/-- Records `encListsOffs ptr ls` into `offOut[0 .. ls.length - 1]` and returns `ptr + (encLists ls).length`. -/
wram_def indexEncListsProg (ptr, offOut) {
  k := mem[ptr]
  pos := ptr + 1
  u := 0
  while u < k {
    mem[offOut + u] := pos
    len := mem[pos]
    pos := pos + 1 + len
    u := u + 1
  }
  return pos
}

def indexEncListsSpec (w : ℕ) : Spec (List (List ℕ)) where
  pre := fun ls args => ⨆ (ptr : ℕ) (offOut : ℕ),
    ⌜args = [ptr, offOut] ∧
      ptr + (encLists ls).length < 2 ^ w ∧
      offOut + ls.length < 2 ^ w ∧ ls.length + 2 < 2 ^ w⌝ *
    Assn.list ptr (encLists ls) *
    Assn.block offOut ls.length
  post := fun ls args endPtr => ⨆ (ptr : ℕ) (offOut : ℕ),
    ⌜args = [ptr, offOut] ∧ endPtr = ptr + (encLists ls).length⌝ *
    Assn.list ptr (encLists ls) *
    Assn.list offOut (encListsOffs ptr ls)

def indexEncListsCost (k : ℕ) : ℕ :=
  40 * k + 60

theorem indexEncLists_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some indexEncListsProg) :
    Meets w prog f ((indexEncListsSpec w).withCost fun ls _ => indexEncListsCost ls.length) := by
  sep_enter ls with hptrW hoffW hkW
  refine se_unpack_block (pre := [Assn.list ptr (encLists ls)]) (post := []) fun off0 hoff0 => ?_
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpos1 : 1 ≤ (encLists ls).length := by simp [encLists]
  sep_step -- k
  have hk_eq : k = ls.length := by rw [hk]; rfl
  sep_step -- pos
  sep_step -- u := 0
  sep_while
    (fun (st : ℕ × ℕ × List ℕ) =>
      let u := st.1; let len_ := st.2.1; let cur := st.2.2
      ⟨[ptr, offOut, ls.length, ptr + encListsPrefixLen ls u, u, len_],
       u ≤ ls.length ∧ cur.length = ls.length ∧
         (∀ j, j < u → cur.getD j 0 = ptr + encListsPrefixLen ls j),
       35 * (ls.length - u) + 25,
       [Assn.list ptr (encLists ls), Assn.list offOut cur]⟩)
    (fun st => ls.length - st.1)
    from (0, 0, off0)
    with ⟨u, len_, cur⟩
  · have hu_lt : u < ls.length := by wr_omega
    have hget := encLists_getElem_len ls hu_lt
    have hsucc := encListsPrefixLen_succ ls hu_lt
    have hle : encListsPrefixLen ls (u + 1) ≤ (encLists ls).length := by
      rw [← encListsPrefixLen_full ls]; unfold encListsPrefixLen
      have ht : ls = ls.take (u + 1) ++ ls.drop (u + 1) := (List.take_append_drop (u + 1) ls).symm
      conv_rhs => rw [List.take_length, ht, List.flatMap_append, List.length_append]
      wr_omega
    sep_step -- mem[offOut + u] := pos
    sep_step -- len := mem[pos]
    sep_step -- pos := pos + 1 + len
    sep_step -- u := u + 1
    · intro j hj
      by_cases hju : j = u
      · subst hju
        rw [List.getD_eq_getElem _ _ (by simp [‹cur.length = ls.length›]; exact hu_lt),
          List.getElem_set_self (by simp [‹cur.length = ls.length›]; exact hu_lt)]
      · rw [List.getD_eq_getElem _ _ (by simp [‹cur.length = ls.length›]; wr_omega),
          List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by rw [‹cur.length = ls.length›]; wr_omega)]
        exact ‹∀ j, j < u → cur.getD j 0 = ptr + encListsPrefixLen ls j› j (by wr_omega)
  · have hueq : u = ls.length := by wr_omega
    subst u
    have hcur_eq : cur = encListsOffs ptr ls := by
      apply List.ext_getElem (by rw [‹cur.length = ls.length›, encListsOffs_length])
      intro j hj _
      rw [encListsOffs_getElem ptr ls (by wr_omega), ← List.getD_eq_getElem _ 0 hj]
      exact ‹∀ j, j < ls.length → cur.getD j 0 = ptr + encListsPrefixLen ls j› j (by wr_omega)
    subst hcur_eq
    rw [encListsPrefixLen_full]
    sep_step -- return pos
  · unfold indexEncListsCost; push_cast; wr_omega

/-! ## Section 2: `pullbackWitnessProg` — Word-RAM implementation of `RowWitness.pullback` -/

/-- Helper: copies `encLists ((List.range rN).map fun u => ls.getD (perm.getD u 0) [])` at `outPtr`,
returning `outPtr + (encLists ...).length`. -/
wram_def emitPermEncListsProg (copyP : ℕ) (rN, offArr, permPtr, outPtr) {
  mem[outPtr] := rN
  pos := outPtr + 1
  u := 0
  while u < rN {
    pu := mem[permPtr + u]
    src := mem[offArr + pu]
    len := mem[src]
    mem[pos] := len
    x := copyP(src + 1, pos + 1, len)
    pos := pos + 1 + len
    u := u + 1
  }
  return pos
}

/-- Helper: finds the first edge index `k < rM2` of `R₂.graph` with endpoints `{pu, pv}`,
or returns `0` if none exists. -/
wram_def findMatchingEdgeProg (r2Ptr, rM2, pu, pv) {
  k := 0
  while k < rM2 {
    f1 := mem[r2Ptr + 2 + k + k]
    f2 := mem[r2Ptr + 2 + k + k + 1]
    if f1 == pu {
      if f2 == pv {
        return k
      } else {
        skip
      }
    } else {
      skip
    }
    if f1 == pv {
      if f2 == pu {
        return k
      } else {
        skip
      }
    } else {
      skip
    }
    k := k + 1
  }
  return 0
}

/-- Word-RAM implementation of `RowWitness.pullback R₁ R₂ perm W₂`, returning
`outPtr + (W₂.pullback R₁ R₂ perm).encode.length`. -/
wram_def pullbackWitnessProg (idxP emitPermP findEdgeP : ℕ) (r1Ptr, r2Ptr, w2Ptr, permPtr, outPtr, scratch) {
  rN := mem[r1Ptr]
  rM1 := mem[r1Ptr + 1]
  rM2 := mem[r2Ptr + 1]
  brOff := scratch
  trOff := brOff + rN
  tPtr := idxP(w2Ptr, brOff)
  jPtr := idxP(tPtr, trOff)
  pos := emitPermP(rN, brOff, permPtr, outPtr)
  pos := emitPermP(rN, trOff, permPtr, pos)
  mem[pos] := rM1
  pos := pos + 1
  j := 0
  while j < rM1 {
    e1 := mem[r1Ptr + 2 + j + j]
    e2 := mem[r1Ptr + 2 + j + j + 1]
    pu := mem[permPtr + e1]
    pv := mem[permPtr + e2]
    idx := findEdgeP(r2Ptr, rM2, pu, pv)
    je := mem[jPtr + 1 + idx]
    mem[pos] := je
    pos := pos + 1
    j := j + 1
  }
  return pos
}

/-- Length of `W.encode` is bounded by `W.encode.length` and invariant under permutation of
`branches` and `branchTrees` whenever `perm` is a bijection on `0 .. rN - 1` and `rM1 = rM2`! -/
theorem pullback_encode_length_eq {a : ℕ} {R₁ R₂ : ConcreteRow}
    (_hR₁ : R₁.IsValid a) (_hR₂ : R₂.IsValid a) {perm : List ℕ}
    (hiso : isRowIsoPerm a R₁ R₂ perm = true) {W₂ : RowWitness}
    (hbr : W₂.branches.length = R₂.graph.n) (htr : W₂.branchTrees.length = R₂.graph.n)
    (hje : W₂.joinEdges.length = R₂.graph.m) (hm : R₁.graph.m = R₂.graph.m) :
    (W₂.pullback R₁ R₂ perm).encode.length = W₂.encode.length := by
  have hn : R₁.graph.n = R₂.graph.n := by
    unfold isRowIsoPerm at hiso; simp only [Bool.and_eq_true, beq_iff_eq] at hiso; exact hiso.1.1
  have hp : isPermOf R₁.graph.n perm = true := by
    unfold isRowIsoPerm at hiso; simp only [Bool.and_eq_true] at hiso; exact hiso.1.2
  have hperm_len : perm.length = R₁.graph.n := (isPermOf_eq_true_iff.mp hp).1
  have hperm_lt : ∀ u < R₁.graph.n, perm.getD u 0 < R₁.graph.n := fun u hu => by
    have h1 := (isPermOf_eq_true_iff.mp hp).2.1 u hu
    rwa [List.getD_eq_getElem _ _ (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)] at h1
  have hsum_perm : ∀ (ls : List (List ℕ)), ls.length = R₁.graph.n →
      (encLists ((List.range R₁.graph.n).map fun u => ls.getD (perm.getD u 0) [])).length =
      (encLists ls).length := by
    intro ls hlen
    unfold encLists
    simp only [List.length_cons, List.length_flatMap, List.map_map, Function.comp_def]
    congr 1
    have hfin : ∀ (f : ℕ → ℕ), ((List.range R₁.graph.n).map f).sum = ∑ u : Fin R₁.graph.n, f u.1 := by
      intro f
      have hgo : ∀ k, ((List.range k).map f).sum = ∑ u : Fin k, f u.1 := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Fin.sum_univ_castSucc, ih]; simp
      exact hgo R₁.graph.n
    have hls_sum : (ls.map fun l => (encList l).length).sum = ∑ u : Fin R₁.graph.n, (encList (ls.getD u.1 [])).length := by
      have hl : ls = (List.range R₁.graph.n).map fun u => ls.getD u [] := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi _
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by wr_omega)]
      conv_lhs => rw [hl]
      rw [List.map_map]
      exact hfin (fun u => (encList (ls.getD u [])).length)
    rw [hfin, hls_sum, ← Equiv.sum_comp (permToEquiv hp) (fun u : Fin R₁.graph.n => (encList (ls.getD u.1 [])).length)]
    congr 1; funext u
    have hget : perm.getD u.1 0 = (permToEquiv hp u).1 := by
      change perm.getD u.1 0 = perm.getD u.1 R₁.graph.n
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    rw [hget]
  unfold RowWitness.encode RowWitness.pullback
  simp only [List.length_append]
  rw [hsum_perm W₂.branches (by wr_omega), hsum_perm W₂.branchTrees (by wr_omega)]
  simp only [encList, List.length_cons, List.length_map, List.length_range, hje, hm]

/-- Pure helper: `RowWitness.encode` prefix for `emitPermEncListsProg`. -/
def permEncListsPrefix (ls : List (List ℕ)) (perm : List ℕ) (u : ℕ) : List ℕ :=
  perm.length :: ((List.range u).map fun k => ls.getD (perm.getD k 0) []).flatMap encList

theorem permEncListsPrefix_zero (ls : List (List ℕ)) (perm : List ℕ) :
    permEncListsPrefix ls perm 0 = [perm.length] := by simp [permEncListsPrefix]

theorem permEncListsPrefix_full (ls : List (List ℕ)) (perm : List ℕ) :
    permEncListsPrefix ls perm perm.length =
      encLists ((List.range perm.length).map fun k => ls.getD (perm.getD k 0) []) := by
  simp [permEncListsPrefix, encLists]

theorem permEncListsPrefix_succ (ls : List (List ℕ)) (perm : List ℕ) (u : ℕ) :
    permEncListsPrefix ls perm (u + 1) =
      permEncListsPrefix ls perm u ++ encList (ls.getD (perm.getD u 0) []) := by
  unfold permEncListsPrefix
  rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton]
  simp [List.cons_append]

/-- Spec for `emitPermEncListsProg`. -/
def emitPermEncListsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (ls, perm, cap, srcPtr) args => ⨆ (offArr : ℕ) (permPtr : ℕ) (outPtr : ℕ),
    let outL := encLists ((List.range perm.length).map fun u => ls.getD (perm.getD u 0) [])
    ⌜args = [perm.length, offArr, permPtr, outPtr] ∧
      (∀ u < perm.length, perm.getD u 0 < ls.length) ∧
      outL.length ≤ cap ∧
      srcPtr + (encLists ls).length < 2 ^ w ∧
      offArr + ls.length < 2 ^ w ∧
      permPtr + perm.length < 2 ^ w ∧
      outPtr + cap < 2 ^ w ∧ perm.length + 2 < 2 ^ w⌝ *
    Assn.list srcPtr (encLists ls) *
    Assn.list offArr (encListsOffs srcPtr ls) *
    Assn.list permPtr perm *
    Assn.block outPtr cap
  post := fun (ls, perm, cap, srcPtr) args endPtr => ⨆ (offArr : ℕ) (permPtr : ℕ) (outPtr : ℕ),
    let outL := encLists ((List.range perm.length).map fun u => ls.getD (perm.getD u 0) [])
    ⌜args = [perm.length, offArr, permPtr, outPtr] ∧ endPtr = outPtr + outL.length⌝ *
    Assn.list srcPtr (encLists ls) *
    Assn.list offArr (encListsOffs srcPtr ls) *
    Assn.list permPtr perm *
    Assn.list outPtr outL *
    Assn.block (outPtr + outL.length) (cap - outL.length)

def emitPermEncListsCost (ls : List (List ℕ)) (perm : List ℕ) : ℕ :=
  let outL := encLists ((List.range perm.length).map fun u => ls.getD (perm.getD u 0) [])
  25 * outL.length + 60 * perm.length + 100

private lemma list_split_sublist (ls : List (List ℕ)) {k : ℕ} (hk : k < ls.length) :
    encLists ls =
      (ls.length :: ((ls.take k).flatMap encList)) ++
      (ls.getD k []).length :: (ls.getD k []) ++
      ((ls.drop (k + 1)).flatMap encList) := by
  have hsplit : ls = ls.take k ++ (ls[k]'hk) :: ls.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k ls]
    congr 1; exact List.drop_eq_getElem_cons hk
  have hfm : ls.flatMap encList =
      (ls.take k).flatMap encList ++ (encList (ls[k]'hk) ++ (ls.drop (k + 1)).flatMap encList) := by
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  unfold encLists
  rw [hfm, List.cons_append, List.cons_append, List.append_assoc, List.getD_eq_getElem _ _ hk]
  simp [encList]

set_option maxHeartbeats 1200000 in
theorem emitPermEncLists_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hp : prog.procs[f]? = some (emitPermEncListsProg copyP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 18 * x.1.length + 12)) :
    Meets w prog f ((emitPermEncListsSpec w).withCost fun x _ => emitPermEncListsCost x.1 x.2.1) := by
  sep_enter ⟨ls, perm, cap, srcPtr⟩ with hplt hcap hsrcW hoffW hpermW houtW hrNW
  wr_set outL := encLists ((List.range perm.length).map fun u => ls.getD (perm.getD u 0) [])
  have hw1 : 1 < 2 ^ w := by wr_omega
  have houtL_pos : 1 ≤ outL.length := by simp [outL, encLists]
  refine se_unpack_block (pre := [Assn.list srcPtr (encLists ls), Assn.list offArr (encListsOffs srcPtr ls),
    Assn.list permPtr perm]) (post := []) fun out0 hout0 => ?_
  sep_step -- mem[outPtr] := rN
  sep_step -- pos := outPtr + 1
  sep_step -- u := 0
  have hset0 : out0.set 0 perm.length = permEncListsPrefix ls perm 0 ++ out0.drop 1 := by
    rw [permEncListsPrefix_zero]
    cases h : out0 with
    | nil => rw [h] at hout0; simp at hout0; wr_omega
    | cons x xs => simp
  sep_apply (congrArg (Assn.list outPtr) hset0)
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let u := st.1; let pu_ := st.2.1; let src_ := st.2.2.1; let len_ := st.2.2.2.1
      let x_ := st.2.2.2.2.1; let remL := st.2.2.2.2.2
      let pfx := permEncListsPrefix ls perm u
      ⟨[perm.length, offArr, permPtr, outPtr, outPtr + pfx.length, u, pu_, src_, len_, x_],
       u ≤ perm.length ∧ pfx.length + remL.length = cap,
       22 * (outL.length - pfx.length) + 55 * (perm.length - u) + 30,
       [Assn.list srcPtr (encLists ls), Assn.list offArr (encListsOffs srcPtr ls),
        Assn.list permPtr perm, Assn.list outPtr (pfx ++ remL)]⟩)
    (fun st => perm.length - st.1)
    from (0, 0, 0, 0, 0, out0.drop 1)
    with ⟨u, pu_, src_, len_, x_, remL⟩
  · have hu_lt : u < perm.length := by wr_omega
    wr_set pu := perm[u]'hu_lt
    have hpu_eq : perm.getD u 0 = pu := List.getD_eq_getElem _ _ hu_lt
    have hpu_lt : pu < ls.length := by rw [← hpu_eq]; exact hplt u hu_lt
    wr_set pfx := permEncListsPrefix ls perm u
    wr_set subL := ls.getD pu []
    have hoff_get := encListsOffs_getElem srcPtr ls hpu_lt
    have hsrc_sp := list_split_sublist ls hpu_lt
    wr_set sPre := ls.length :: (ls.take pu).flatMap encList
    wr_set sSuf := (ls.drop (pu + 1)).flatMap encList
    have hsPre_len : sPre.length = encListsPrefixLen ls pu := by
      simp [sPre, encListsPrefixLen]; wr_omega
    have hnext_le : (permEncListsPrefix ls perm (u + 1)).length ≤ outL.length := by
      dsimp only [outL]
      rw [← permEncListsPrefix_full ls perm]
      unfold permEncListsPrefix
      have htake : List.range perm.length = List.range (u + 1) ++
          (List.range (perm.length - (u + 1))).map (u + 1 + ·) := by
        apply List.ext_getElem (by simp; wr_omega)
        intro t ht _; rw [List.getElem_range]
        by_cases h1 : t < u + 1
        · rw [List.getElem_append_left (by simp [h1]), List.getElem_range]
        · rw [List.getElem_append_right (by simp; wr_omega)]
          simp only [List.length_range, List.getElem_map, List.getElem_range]; wr_omega
      conv_rhs => rw [htake]
      simp only [List.map_append, List.flatMap_append, List.length_cons, List.length_append]; wr_omega
    have hrem_ge : 1 + subL.length ≤ remL.length := by
      rw [permEncListsPrefix_succ, hpu_eq] at hnext_le
      simp only [List.length_append, encList, List.length_cons] at hnext_le
      have hpr : (permEncListsPrefix ls perm u).length + remL.length = cap :=
        ‹(permEncListsPrefix ls perm u).length + remL.length = cap›
      have hcap' : outL.length ≤ cap := by simpa [outL] using hcap
      dsimp only [subL]
      wr_omega
    have hsrc_rejoin : Assn.list srcPtr sPre *
        ((srcPtr + encListsPrefixLen ls pu) ↦ subL.length) *
        Assn.list (srcPtr + encListsPrefixLen ls pu + 1) subL *
        Assn.list (srcPtr + encListsPrefixLen ls pu + 1 + subL.length) sSuf =
        Assn.list srcPtr (encLists ls) := by
      rw [hsrc_sp, Assn.list_append, Assn.list_append]
      have h1 : Assn.list (srcPtr + sPre.length) (subL.length :: subL) =
          ((srcPtr + encListsPrefixLen ls pu) ↦ subL.length) *
          Assn.list (srcPtr + encListsPrefixLen ls pu + 1) subL := by
        rw [hsPre_len]; simp [Assn.list]
      rw [h1, List.length_append, hsPre_len, List.length_cons]; ac_rfl
    sep_apply hsrc_rejoin.symm
    cases hrm : remL with
    | nil => rw [hrm] at hrem_ge; simp at hrem_ge
    | cons slot remTail =>
      have hrt_ge : subL.length ≤ remTail.length := by rw [hrm, List.length_cons] at hrem_ge; wr_omega
      have hout_sp : Assn.list outPtr (pfx ++ slot :: remTail) =
          Assn.list outPtr pfx * ((outPtr + pfx.length) ↦ slot) *
          Assn.list (outPtr + pfx.length + 1) (remTail.take subL.length) *
          Assn.list (outPtr + pfx.length + 1 + subL.length) (remTail.drop subL.length) := by
        rw [Assn.list_append]
        have h1 : Assn.list (outPtr + pfx.length) (slot :: remTail) =
            ((outPtr + pfx.length) ↦ slot) *
            Assn.list (outPtr + pfx.length + 1) (remTail.take subL.length ++ remTail.drop subL.length) := by
          rw [List.take_append_drop]; simp [Assn.list]
        rw [h1, Assn.list_append, List.length_take, Nat.min_eq_left hrt_ge]; ac_rfl
      sep_apply hout_sp
      have hoff_len : (encListsOffs srcPtr ls).length = ls.length := encListsOffs_length srcPtr ls
      have hpu_lt' : perm[u]'hu_lt < ls.length := hpu_lt
      sep_step -- pu := mem[permPtr + u]
      sep_step -- src := mem[offArr + pu]
      have hsrc_eq : src = srcPtr + encListsPrefixLen ls pu := by rw [hsrc, hoff_get]
      have hsrc_w : src + 1 < 2 ^ w := by
        rw [hsrc_eq]
        have hlen_sp := congrArg List.length hsrc_sp
        simp only [List.length_append, List.length_cons] at hlen_sp
        wr_omega
      subst src
      sep_step -- len := mem[src]
      sep_step -- mem[pos] := len
      sep_step from (subL, remTail.take subL.length) -- copyP
      sep_apply hsrc_rejoin
      have hout_rejoin : Assn.list outPtr pfx * ((outPtr + pfx.length) ↦ subL.length) *
          Assn.list (outPtr + pfx.length + 1) subL *
          Assn.list (outPtr + pfx.length + 1 + subL.length) (remTail.drop subL.length) =
          Assn.list outPtr (permEncListsPrefix ls perm (u + 1) ++ remTail.drop subL.length) := by
        rw [permEncListsPrefix_succ, hpu_eq, Assn.list_append, Assn.list_append]
        have h1 : Assn.list (outPtr + pfx.length) (encList subL) =
            ((outPtr + pfx.length) ↦ subL.length) * Assn.list (outPtr + pfx.length + 1) subL := by
          simp [encList]
        rw [h1, List.length_append, encList, List.length_cons]; ac_rfl
      sep_apply hout_rejoin
      sep_step -- pos := pos + 1 + len
      sep_step -- u := u + 1
      · rw [permEncListsPrefix_succ, hpu_eq, List.length_append, encList, List.length_cons]
        dsimp only [pfx, subL]; push_cast; wr_omega
      · rw [permEncListsPrefix_succ, hpu_eq, List.length_append, encList, List.length_cons]
        dsimp only [pfx, subL] at *; wr_omega
      · rw [permEncListsPrefix_succ, hpu_eq, List.length_append, encList, List.length_cons, List.length_drop]
        have hpr : pfx.length + remL.length = cap := ‹(permEncListsPrefix ls perm u).length + remL.length = cap›
        rw [hrm, List.length_cons] at hpr; dsimp only [pfx, subL] at hpr hrt_ge ⊢; wr_omega
  · have hueq : u = perm.length := by wr_omega
    subst u
    have hpr : (permEncListsPrefix ls perm perm.length).length + remL.length = cap :=
      ‹(permEncListsPrefix ls perm perm.length).length + remL.length = cap›
    rw [permEncListsPrefix_full] at hpr ⊢
    sep_apply (show Assn.list outPtr (outL ++ remL) ≤
        Assn.list outPtr outL * Assn.block (outPtr + outL.length) (cap - outL.length) by
      rw [Assn.list_append]; exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by dsimp only [outL] at hpr ⊢; wr_omega)))
    sep_step -- return pos
    · dsimp only [outL]; wr_omega
  · unfold emitPermEncListsCost; dsimp only [outL]; push_cast; wr_omega
  · simp [permEncListsPrefix_zero, hout0]; wr_omega

/-- Word-RAM specification for `pullbackWitnessProg`. -/
def pullbackWitnessSpec (w : ℕ) : Spec (ConcreteRow × ConcreteRow × List ℕ × RowWitness × ℕ) where
  pre := fun (R₁, R₂, perm, W₂, outCap) args => ⨆ (r1Ptr : ℕ) (r2Ptr : ℕ) (w2Ptr : ℕ) (permPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    let W₁ := W₂.pullback R₁ R₂ perm
    ⌜args = [r1Ptr, r2Ptr, w2Ptr, permPtr, outPtr, scratch] ∧
      R₁.graph.IsValid ∧ R₂.graph.IsValid ∧ R₁.graph.n = R₂.graph.n ∧
      W₂.branches.length = R₂.graph.n ∧ W₂.branchTrees.length = R₂.graph.n ∧
      W₂.joinEdges.length = R₂.graph.m ∧
      perm.length = R₁.graph.n ∧ (∀ u < R₁.graph.n, perm.getD u 0 < R₁.graph.n) ∧
      (∀ j (hj : j < R₁.graph.m),
        let e := R₁.graph.edges[j]'hj
        let pu := perm.getD e.1 0
        let pv := perm.getD e.2 0
        ∃ k < R₂.graph.m,
          let e2 := R₂.graph.edges.getD k (0, 0)
          (e2.1 = pu ∧ e2.2 = pv) ∨ (e2.1 = pv ∧ e2.2 = pu)) ∧
      W₁.encode.length ≤ outCap ∧
      r1Ptr + R₁.graph.encode.length < 2 ^ w ∧
      r2Ptr + R₂.graph.encode.length < 2 ^ w ∧
      w2Ptr + W₂.encode.length < 2 ^ w ∧
      permPtr + R₁.graph.n < 2 ^ w ∧
      outPtr + outCap < 2 ^ w ∧
      scratch + (R₁.graph.n + R₁.graph.n) < 2 ^ w ∧
      R₁.graph.n + 2 < 2 ^ w ∧ R₁.graph.m + 2 < 2 ^ w ∧ R₂.graph.m + 2 < 2 ^ w⌝ *
    Assn.list r1Ptr R₁.graph.encode *
    Assn.list r2Ptr R₂.graph.encode *
    Assn.list w2Ptr W₂.encode *
    Assn.list permPtr perm *
    Assn.block outPtr outCap *
    Assn.block scratch (R₁.graph.n + R₁.graph.n)
  post := fun (R₁, R₂, perm, W₂, outCap) args endPtr => ⨆ (r1Ptr : ℕ) (r2Ptr : ℕ) (w2Ptr : ℕ) (permPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    let W₁ := W₂.pullback R₁ R₂ perm
    ⌜args = [r1Ptr, r2Ptr, w2Ptr, permPtr, outPtr, scratch] ∧
      endPtr = outPtr + W₁.encode.length⌝ *
    Assn.list r1Ptr R₁.graph.encode *
    Assn.list r2Ptr R₂.graph.encode *
    Assn.list w2Ptr W₂.encode *
    Assn.list permPtr perm *
    Assn.list outPtr W₁.encode *
    Assn.block (outPtr + W₁.encode.length) (outCap - W₁.encode.length) *
    Assn.block scratch (R₁.graph.n + R₁.graph.n)

def pullbackWitnessCost (R₁ R₂ : ConcreteRow) (perm : List ℕ) (W₂ : RowWitness) : ℕ :=
  2 * indexEncListsCost R₁.graph.n +
  emitPermEncListsCost W₂.branches perm +
  emitPermEncListsCost W₂.branchTrees perm +
  R₁.graph.m * (80 * R₂.graph.m + 90) + 250

private lemma graph_encode_len_eq (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have hfl : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := fun es => by
    induction es with | nil => rfl | cons e t ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]; wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2]).length = 2 + 2 * G.edges.length
  simp only [List.length_cons, hfl]; wr_omega

private lemma graph_enc_getElem_1 (G : Graph) {j : ℕ} (hj : j < G.m) :
    G.encode[2 + j + j]'(by rw [graph_encode_len_eq]; wr_omega) = (G.edges[j]'hj).1 := by
  have hidx : 2 + j + j = ((2 * j) + 1) + 1 := by wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2])[2 + j + j]'_ = _
  simp only [hidx, List.getElem_cons_succ]
  have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (es.flatMap fun e => [e.1, e.2])[2 * k]'(by simp; wr_omega) = (es[k]'hk).1 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons _ t ih =>
      intro k hk; cases k with
      | zero => simp
      | succ k => simp only [List.flatMap_cons, List.cons_append, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega,
          List.getElem_cons_succ]; exact ih k (by simpa using hk)
  exact hflat G.edges j hj

private lemma graph_enc_getElem_2 (G : Graph) {j : ℕ} (hj : j < G.m) :
    G.encode[2 + j + j + 1]'(by rw [graph_encode_len_eq]; wr_omega) = (G.edges[j]'hj).2 := by
  have hidx : 2 + j + j + 1 = ((2 * j + 1) + 1) + 1 := by wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2])[2 + j + j + 1]'_ = _
  simp only [hidx, List.getElem_cons_succ]
  have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (es.flatMap fun e => [e.1, e.2])[2 * k + 1]'(by simp; wr_omega) = (es[k]'hk).2 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons _ t ih =>
      intro k hk; cases k with
      | zero => simp
      | succ k => simp only [List.flatMap_cons, List.cons_append, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega,
          List.getElem_cons_succ]; exact ih k (by simpa using hk)
  exact hflat G.edges j hj

private lemma list_set_append_head {α : Type*} (a : List α) (x y : α) (b : List α) :
    (a ++ x :: b).set a.length y = a ++ y :: b := by
  induction a with
  | nil => rfl
  | cons _ t ih => simp [ih]

private lemma find?_range_eq_some_of_none_before {m k : ℕ} {p : ℕ → Bool}
    (hk : k < m) (hnone : (List.range k).find? p = none) (hpk : p k = true) :
    (List.range m).find? p = some k := by
  have hsplit : List.range m = List.range k ++ k :: (List.range (m - k - 1)).map (· + (k + 1)) := by
    rw [show m = k + (1 + (m - k - 1)) by wr_omega, List.range_add, List.range_add]
    simp [List.range_one, Nat.add_comm, Nat.add_left_comm]
  rw [hsplit, List.find?_append, hnone, Option.none_or, List.find?_cons, hpk]

def findMatchingEdgeSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, pu, pv) args => ⨆ r2Ptr : ℕ,
    ⌜args = [r2Ptr, G.m, pu, pv] ∧
      r2Ptr + G.encode.length < 2 ^ w ∧ G.m + 2 < 2 ^ w ∧ pu < 2 ^ w ∧ pv < 2 ^ w⌝ *
    Assn.list r2Ptr G.encode
  post := fun (G, pu, pv) args res => ⨆ r2Ptr : ℕ,
    let matchPred : ℕ → Bool := fun k =>
      let e2 := G.edges.getD k (0, 0)
      (e2.1 == pu && e2.2 == pv) || (e2.1 == pv && e2.2 == pu)
    ⌜args = [r2Ptr, G.m, pu, pv] ∧
      res = ((List.range G.m).find? matchPred).getD 0⌝ *
    Assn.list r2Ptr G.encode

def findMatchingEdgeCost (m : ℕ) : ℕ :=
  60 * m + 30

set_option maxHeartbeats 800000 in
theorem findMatchingEdge_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some findMatchingEdgeProg) :
    Meets w prog f ((findMatchingEdgeSpec w).withCost fun x _ => findMatchingEdgeCost x.1.m) := by
  sep_enter ⟨G, pu, pv⟩ with hr2W hmW hpuW hpvW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hg_len : G.encode.length = 2 + 2 * G.m := graph_encode_len_eq G
  let matchPred : ℕ → Bool := fun k =>
    let e2 := G.edges.getD k (0, 0)
    (e2.1 == pu && e2.2 == pv) || (e2.1 == pv && e2.2 == pu)
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let k := st.1; let f1_ := st.2.1; let f2_ := st.2.2
      ⟨[r2Ptr, G.m, pu, pv, k, f1_, f2_],
       k ≤ G.m ∧ (List.range k).find? matchPred = none,
       60 * (G.m - k) + 20,
       [Assn.list r2Ptr G.encode]⟩)
    (fun st => G.m - st.1)
    from (0, 0, 0)
    with ⟨k, f1_, f2_⟩
  · have hk_lt : k < G.m := by wr_omega
    have hf1 := graph_enc_getElem_1 G hk_lt
    have hf2 := graph_enc_getElem_2 G hk_lt
    have hmp_iff : matchPred k = true ↔
        (((G.edges[k]'hk_lt).1 = pu ∧ (G.edges[k]'hk_lt).2 = pv) ∨
         ((G.edges[k]'hk_lt).1 = pv ∧ (G.edges[k]'hk_lt).2 = pu)) := by
      simp only [matchPred, List.getD_eq_getElem _ _ hk_lt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    have hrange_succ : (List.range (k + 1)).find? matchPred =
        ((List.range k).find? matchPred).or (if matchPred k then some k else none) := by
      rw [List.range_succ, List.find?_append, List.find?_cons, List.find?_nil]
      cases matchPred k <;> rfl
    sep_step -- f1
    have hf1_eq : f1 = (G.edges[k]'hk_lt).1 := by rw [‹f1 = _›]; convert hf1 using 2; wr_omega
    sep_step -- f2
    have hf2_eq : f2 = (G.edges[k]'hk_lt).2 := by rw [‹f2 = _›]; convert hf2 using 2; wr_omega
    sep_step -- if f1 == pu
    · sep_step -- if f2 == pv
      · sep_step -- return k
        · rw [find?_range_eq_some_of_none_before hk_lt hinv_1 (hmp_iff.mpr (Or.inl ⟨by wr_omega, by wr_omega⟩))]; rfl
      · sep_step -- skip
        sep_step -- if f1 == pv
        · sep_step -- if f2 == pu (true branch discharged by omega since pu = f1 = pv and f2 ≠ pv)
          sep_step -- skip
          sep_step -- k := k + 1
          · have hf : matchPred k = false := by
              rw [Bool.eq_false_iff]; intro ht; rcases hmp_iff.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> wr_omega
            rw [hrange_succ, hinv_1, hf]; rfl
        · sep_step -- skip
          sep_step -- k := k + 1
          · have hf : matchPred k = false := by
              rw [Bool.eq_false_iff]; intro ht; rcases hmp_iff.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> wr_omega
            rw [hrange_succ, hinv_1, hf]; rfl
    · sep_step -- skip
      sep_step -- if f1 == pv
      · sep_step -- if f2 == pu
        · sep_step -- return k
          · rw [find?_range_eq_some_of_none_before hk_lt hinv_1 (hmp_iff.mpr (Or.inr ⟨by wr_omega, by wr_omega⟩))]; rfl
        · sep_step -- skip
          sep_step -- k := k + 1
          · have hf : matchPred k = false := by
              rw [Bool.eq_false_iff]; intro ht; rcases hmp_iff.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> wr_omega
            rw [hrange_succ, hinv_1, hf]; rfl
      · sep_step -- skip
        sep_step -- k := k + 1
        · have hf : matchPred k = false := by
            rw [Bool.eq_false_iff]; intro ht; rcases hmp_iff.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> wr_omega
          rw [hrange_succ, hinv_1, hf]; rfl
  · have hkeq : k = G.m := by wr_omega
    subst hkeq
    sep_step -- return 0
    · rw [hinv_1]; rfl
  · unfold findMatchingEdgeCost; push_cast; wr_omega

set_option maxHeartbeats 1200000 in
theorem pullbackWitness_meets {w : ℕ} {prog : Program} {f idxP emitPermP findEdgeP : ℕ}
    (hp : prog.procs[f]? = some (pullbackWitnessProg idxP emitPermP findEdgeP))
    (hidx : Meets w prog idxP ((indexEncListsSpec w).withCost fun ls _ => indexEncListsCost ls.length))
    (hemit : Meets w prog emitPermP ((emitPermEncListsSpec w).withCost fun x _ => emitPermEncListsCost x.1 x.2.1))
    (hfind : Meets w prog findEdgeP ((findMatchingEdgeSpec w).withCost fun x _ => findMatchingEdgeCost x.1.m)) :
    Meets w prog f ((pullbackWitnessSpec w).withCost fun x _ =>
      pullbackWitnessCost x.1 x.2.1 x.2.2.1 x.2.2.2.1) := by
  sep_enter ⟨R₁, R₂, perm, W₂, outCap⟩ with hG1 hG2 hn hbrLen htrLen hjeLen hplen hplt hadjM houtCap hr1W hr2W hw2W hpermW houtW hscrW hrNW hm1W hm2W
  wr_set rN := R₁.graph.n
  wr_set W₁ := W₂.pullback R₁ R₂ perm
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hr1_len : R₁.graph.encode.length = 2 + 2 * R₁.graph.m := graph_encode_len_eq R₁.graph
  have hr2_len : R₂.graph.encode.length = 2 + 2 * R₂.graph.m := graph_encode_len_eq R₂.graph
  have hw2_enc : W₂.encode = encLists W₂.branches ++ encLists W₂.branchTrees ++ encList W₂.joinEdges := rfl
  have hw1_enc : W₁.encode = encLists W₁.branches ++ encLists W₁.branchTrees ++ encList W₁.joinEdges := rfl
  wr_set br1 := encLists W₁.branches
  wr_set tr1 := encLists W₁.branchTrees
  have hbr1_eq : br1 = encLists ((List.range perm.length).map fun u => W₂.branches.getD (perm.getD u 0) []) := by
    simp [br1, W₁, RowWitness.pullback, hplen, rN]
  have htr1_eq : tr1 = encLists ((List.range perm.length).map fun u => W₂.branchTrees.getD (perm.getD u 0) []) := by
    simp [tr1, W₁, RowWitness.pullback, hplen, rN]
  have hw2_rejoin : Assn.list w2Ptr (encLists W₂.branches) *
      Assn.list (w2Ptr + (encLists W₂.branches).length) (encLists W₂.branchTrees) *
      Assn.list (w2Ptr + (encLists W₂.branches).length + (encLists W₂.branchTrees).length) (encList W₂.joinEdges) =
      Assn.list w2Ptr W₂.encode := by
    rw [hw2_enc, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
  have hw2_len : W₂.encode.length = (encLists W₂.branches).length + (encLists W₂.branchTrees).length +
      (encList W₂.joinEdges).length := by
    rw [hw2_enc, List.length_append, List.length_append]
  have hbr_lt : ∀ u < perm.length, perm.getD u 0 < W₂.branches.length := fun u hu => by
    rw [hbrLen, ← hn]; exact hplt u (by wr_omega)
  have htr_lt : ∀ u < perm.length, perm.getD u 0 < W₂.branchTrees.length := fun u hu => by
    rw [htrLen, ← hn]; exact hplt u (by wr_omega)
  have hw1_len : W₁.encode.length = br1.length + tr1.length + (1 + R₁.graph.m) := by
    rw [hw1_enc, List.length_append, List.length_append]
    simp [encList, W₁, RowWitness.pullback]; wr_omega
  have hbr1_le : (encLists ((List.range perm.length).map fun u => W₂.branches.getD (perm.getD u 0) [])).length ≤ outCap := by
    rw [← hbr1_eq]; wr_omega
  have htr1_le : (encLists ((List.range perm.length).map fun u => W₂.branchTrees.getD (perm.getD u 0) [])).length ≤ outCap - br1.length := by
    rw [← htr1_eq]; wr_omega
  sep_apply hw2_rejoin.symm
  sep_apply (Assn.block_add scratch rN rN)
  sep_step -- rN := mem[r1Ptr]
  have hrN_eq : rN_1 = rN := by rw [hrN_1]; rfl
  subst hrN_eq
  sep_step -- rM1 := mem[r1Ptr + 1]
  have hrM1_eq : rM1 = R₁.graph.m := by rw [hrM1]; rfl
  sep_step -- rM2 := mem[r2Ptr + 1]
  have hrM2_eq : rM2 = R₂.graph.m := by rw [hrM2]; rfl
  sep_step -- brOff := scratch
  sep_step -- trOff := brOff + rN
  sep_apply (show Assn.block scratch rN = Assn.block scratch W₂.branches.length by rw [hbrLen, ← hn])
  sep_step from W₂.branches -- tPtr := idxP(w2Ptr, brOff)
  subst tPtr
  sep_apply (show Assn.block (scratch + rN) rN = Assn.block (scratch + rN) W₂.branchTrees.length by rw [htrLen, ← hn])
  sep_step from W₂.branchTrees -- jPtr := idxP(tPtr, trOff)
  subst jPtr
  sep_step from (W₂.branches, perm, outCap, w2Ptr) -- pos := emitPermP(rN, brOff, permPtr, outPtr)
  sep_apply (show Assn.list outPtr (encLists ((List.range perm.length).map fun u => W₂.branches.getD (perm.getD u 0) [])) =
      Assn.list outPtr br1 by rw [hbr1_eq])
  sep_apply (show Assn.block (outPtr + (encLists ((List.range perm.length).map fun u => W₂.branches.getD (perm.getD u 0) [])).length)
        (outCap - (encLists ((List.range perm.length).map fun u => W₂.branches.getD (perm.getD u 0) [])).length) =
      Assn.block (outPtr + br1.length) (outCap - br1.length) by rw [hbr1_eq])
  rw [← hbr1_eq] at hpos
  subst pos
  sep_step from (W₂.branchTrees, perm, outCap - br1.length, w2Ptr + (encLists W₂.branches).length) -- pos := emitPermP(rN, trOff, permPtr, pos)
  sep_apply (show Assn.list (outPtr + br1.length) (encLists ((List.range perm.length).map fun u => W₂.branchTrees.getD (perm.getD u 0) [])) =
      Assn.list (outPtr + br1.length) tr1 by rw [htr1_eq])
  sep_apply (show Assn.block (outPtr + br1.length + (encLists ((List.range perm.length).map fun u => W₂.branchTrees.getD (perm.getD u 0) [])).length)
        (outCap - br1.length - (encLists ((List.range perm.length).map fun u => W₂.branchTrees.getD (perm.getD u 0) [])).length) =
      Assn.block (outPtr + br1.length + tr1.length) (outCap - br1.length - tr1.length) by rw [htr1_eq])
  rw [← htr1_eq] at hpos
  subst pos
  wr_set jOutPtr := outPtr + br1.length + tr1.length
  wr_set jOutCap := outCap - br1.length - tr1.length
  have hjOut_ge : 1 + R₁.graph.m ≤ jOutCap := by wr_omega
  have hjOut_w : jOutPtr + 1 < 2 ^ w := by dsimp only [jOutPtr]; wr_omega
  refine se_unpack_block (pre := [Assn.list r1Ptr R₁.graph.encode, Assn.list r2Ptr R₂.graph.encode,
    Assn.list (w2Ptr + (encLists W₂.branches).length + (encLists W₂.branchTrees).length) (encList W₂.joinEdges),
    Assn.list w2Ptr (encLists W₂.branches),
    Assn.list scratch (encListsOffs w2Ptr W₂.branches),
    Assn.list outPtr br1,
    Assn.list (w2Ptr + (encLists W₂.branches).length) (encLists W₂.branchTrees),
    Assn.list (scratch + rN) (encListsOffs (w2Ptr + (encLists W₂.branches).length) W₂.branchTrees),
    Assn.list permPtr perm,
    Assn.list (outPtr + br1.length) tr1])
    (post := [])
    fun jBuf hjBuf => ?_
  sep_step -- mem[pos] := rM1
  sep_step -- pos := pos + 1
  sep_step -- j := 0
  have hset_j0 : jBuf.set 0 R₁.graph.m = [R₁.graph.m] ++ jBuf.drop 1 := by
    cases h : jBuf with | nil => rw [h] at hjBuf; simp at hjBuf; wr_omega | cons _ _ => simp
  sep_apply (congrArg (Assn.list jOutPtr) hset_j0)
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let j := st.1; let e1_ := st.2.1; let e2_ := st.2.2.1; let pu_ := st.2.2.2.1
      let pv_ := st.2.2.2.2.1; let idx_ := st.2.2.2.2.2.1; let je_ := st.2.2.2.2.2.2.1
      let remJ := st.2.2.2.2.2.2.2
      let jPref := R₁.graph.m :: W₁.joinEdges.take j
      ⟨[r1Ptr, r2Ptr, w2Ptr, permPtr, outPtr, scratch, rN, R₁.graph.m, R₂.graph.m,
        scratch, scratch + rN, w2Ptr + (encLists W₂.branches).length,
        w2Ptr + (encLists W₂.branches).length + (encLists W₂.branchTrees).length,
        jOutPtr + 1 + j, j, e1_, e2_, pu_, pv_, idx_, je_],
       j ≤ R₁.graph.m ∧ 1 + j + remJ.length = jOutCap,
       (R₁.graph.m - j) * (80 * R₂.graph.m + 80) + 35,
       [Assn.list r1Ptr R₁.graph.encode, Assn.list r2Ptr R₂.graph.encode,
        Assn.list w2Ptr (encLists W₂.branches),
        Assn.list (w2Ptr + (encLists W₂.branches).length) (encLists W₂.branchTrees),
        Assn.list (w2Ptr + (encLists W₂.branches).length + (encLists W₂.branchTrees).length) (encList W₂.joinEdges),
        Assn.list permPtr perm, Assn.list outPtr br1, Assn.list (outPtr + br1.length) tr1,
        Assn.list jOutPtr (jPref ++ remJ),
        Assn.list scratch (encListsOffs w2Ptr W₂.branches),
        Assn.list (scratch + rN) (encListsOffs (w2Ptr + (encLists W₂.branches).length) W₂.branchTrees)]⟩)
    (fun st => R₁.graph.m - st.1)
    from (0, 0, 0, 0, 0, 0, 0, jBuf.drop 1)
    with ⟨j, e1_, e2_, pu_, pv_, idx_, je_, remJ⟩
  · have hj_lt : j < R₁.graph.m := by wr_omega
    have he1 := graph_enc_getElem_1 R₁.graph hj_lt
    have he2 := graph_enc_getElem_2 R₁.graph hj_lt
    have he_lt := hG1 (R₁.graph.edges[j]'hj_lt) (List.getElem_mem hj_lt)
    wr_set e := R₁.graph.edges[j]'hj_lt
    wr_set pu := perm[e.1]'(by wr_omega)
    wr_set pv := perm[e.2]'(by wr_omega)
    sep_step -- e1
    have he1_eq : e1 = e.1 := by rw [‹e1 = _›]; convert he1 using 2; wr_omega
    subst he1_eq
    sep_step -- e2
    have he2_eq : e2 = e.2 := by rw [‹e2 = _›]; convert he2 using 2; wr_omega
    subst he2_eq
    sep_step -- pu
    have hpu_eq1 : pu_1 = pu := hpu_1
    subst hpu_eq1
    sep_step -- pv
    have hpv_eq1 : pv_1 = pv := hpv_1
    subst hpv_eq1
    have hpu_w : pu < 2 ^ w := by
      have : perm.getD e.1 0 < rN := hplt e.1 he_lt.1
      rw [List.getD_eq_getElem perm 0 (by wr_omega)] at this; wr_omega
    have hpv_w : pv < 2 ^ w := by
      have : perm.getD e.2 0 < rN := hplt e.2 he_lt.2
      rw [List.getD_eq_getElem perm 0 (by wr_omega)] at this; wr_omega
    let matchPred : ℕ → Bool := fun k =>
      let e2 := R₂.graph.edges.getD k (0, 0)
      (e2.1 == pu && e2.2 == pv) || (e2.1 == pv && e2.2 == pu)
    sep_step from (R₂.graph, pu, pv) -- idx := findEdgeP(r2Ptr, rM2, pu, pv)
    have he_lt' : (R₁.graph.edges[j]'hj_lt).1 < R₁.graph.n ∧ (R₁.graph.edges[j]'hj_lt).2 < R₁.graph.n := he_lt
    have hidx_lt : idx < R₂.graph.m := by
      rw [hidx_1]
      cases hf : (List.range R₂.graph.m).find? matchPred with
      | some k => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
      | none =>
        obtain ⟨k0, hk0, hok0⟩ := hadjM j hj_lt
        have hm0 : matchPred k0 = true := by
          simp only [matchPred, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rw [List.getD_eq_getElem _ _ (by wr_omega : (R₁.graph.edges[j]'hj_lt).1 < perm.length),
            List.getD_eq_getElem _ _ (by wr_omega : (R₁.graph.edges[j]'hj_lt).2 < perm.length)] at hok0
          exact hok0
        exact absurd hm0 (List.find?_eq_none.mp hf k0 (List.mem_range.mpr hk0))
    have hje_len_enc : (encList W₂.joinEdges).length = 1 + R₂.graph.m := by
      simp [encList, hjeLen]; wr_omega
    have hje_eq : W₁.joinEdges[j]'(by simp [W₁, RowWitness.pullback, hj_lt]) =
        (encList W₂.joinEdges)[1 + idx]'(by rw [hje_len_enc]; wr_omega) := by
      have hidx1 : 1 + idx = idx + 1 := by wr_omega
      simp only [encList, hidx1, List.getElem_cons_succ, W₁, RowWitness.pullback, List.getElem_map,
        List.getElem_range]
      rw [List.getD_eq_getElem R₁.graph.edges (0, 0) hj_lt,
        List.getD_eq_getElem perm 0 (by wr_omega : (R₁.graph.edges[j]'hj_lt).1 < perm.length),
        List.getD_eq_getElem perm 0 (by wr_omega : (R₁.graph.edges[j]'hj_lt).2 < perm.length)]
      change W₂.joinEdges.getD (((List.range R₂.graph.m).find? matchPred).getD 0) 0 = _
      rw [← hidx_1, List.getD_eq_getElem _ _ (by wr_omega)]
    have hremJ_len : 1 + j + remJ.length = jOutCap := ‹1 + j + remJ.length = jOutCap›
    cases hrm : remJ with
    | nil => rw [hrm, List.length_nil] at hremJ_len; wr_omega
    | cons slot remNext =>
      have hlen_p : (R₁.graph.m :: W₁.joinEdges.take j).length = 1 + j := by
        simp [W₁, RowWitness.pullback]; wr_omega
      have htake_s : (R₁.graph.m :: W₁.joinEdges.take (j + 1)) =
          (R₁.graph.m :: W₁.joinEdges.take j) ++ [W₁.joinEdges[j]'(by simp [W₁, RowWitness.pullback, hj_lt])] := by
        rw [List.take_succ_eq_append_getElem (by simp [W₁, RowWitness.pullback, hj_lt])]; rfl
      have hbuf_len : ((R₁.graph.m :: W₁.joinEdges.take j) ++ slot :: remNext).length = jOutCap := by
        rw [List.length_append, hlen_p, ← hrm]; wr_omega
      have hset_je : ((R₁.graph.m :: W₁.joinEdges.take j) ++ slot :: remNext).set (jOutPtr + 1 + j - jOutPtr)
          ((encList W₂.joinEdges)[1 + idx]'(by rw [hje_len_enc]; wr_omega)) =
          (R₁.graph.m :: W₁.joinEdges.take (j + 1)) ++ remNext := by
        rw [show jOutPtr + 1 + j - jOutPtr = 1 + j by wr_omega, ← hlen_p, list_set_append_head, ← hje_eq, htake_s, List.append_assoc]; rfl
      sep_step -- je := mem[jPtr + 1 + idx]
      have hje_subst : je = (encList W₂.joinEdges)[1 + idx]'(by rw [hje_len_enc]; wr_omega) := by
        rw [hje]; congr 1; wr_omega
      have hset_je' : ((R₁.graph.m :: W₁.joinEdges.take j) ++ slot :: remNext).set (jOutPtr + 1 + j - jOutPtr) je =
          (R₁.graph.m :: W₁.joinEdges.take (j + 1)) ++ remNext := by
        rw [hje_subst]; exact hset_je
      sep_step -- mem[pos] := je
      sep_apply (congrArg (Assn.list jOutPtr) hset_je')
      sep_step -- pos := pos + 1
      sep_step -- j := j + 1
      · unfold findMatchingEdgeCost
        have hsub : ((R₁.graph.m : ℤ) - ↑j) * (80 * R₂.graph.m + 80) =
            ((R₁.graph.m : ℤ) - (↑j + 1)) * (80 * R₂.graph.m + 80) + (80 * R₂.graph.m + 80) := by ring
        push_cast; rw [hsub]; wr_omega
  · have hjeq : j = R₁.graph.m := by wr_omega
    subst hjeq
    have htake_full : W₁.joinEdges.take R₁.graph.m = W₁.joinEdges :=
      List.take_of_length_le (by simp [W₁, RowWitness.pullback])
    sep_apply hw2_rejoin
    sep_apply (show Assn.list scratch (encListsOffs w2Ptr W₂.branches) *
        Assn.list (scratch + rN) (encListsOffs (w2Ptr + (encLists W₂.branches).length) W₂.branchTrees) ≤
        Assn.block scratch (rN + rN) by
      rw [Assn.block_add]
      exact Assn.mul_le_mul_of_le
        (Assn.list_le_block (by rw [encListsOffs_length, hbrLen, ← hn]))
        (Assn.list_le_block (by rw [encListsOffs_length, htrLen, ← hn])))
    sep_apply (show Assn.list outPtr br1 * Assn.list (outPtr + br1.length) tr1 *
        Assn.list jOutPtr ((R₁.graph.m :: W₁.joinEdges.take R₁.graph.m) ++ remJ) ≤
        Assn.list outPtr W₁.encode * Assn.block (outPtr + W₁.encode.length) (outCap - W₁.encode.length) by
      rw [htake_full]
      have hje_eq : (R₁.graph.m :: W₁.joinEdges) = encList W₁.joinEdges := by
        simp [encList, W₁, RowWitness.pullback]
      rw [hje_eq, Assn.list_append]
      have hre : Assn.list outPtr br1 * Assn.list (outPtr + br1.length) tr1 *
          Assn.list jOutPtr (encList W₁.joinEdges) = Assn.list outPtr W₁.encode := by
        dsimp only [jOutPtr]
        rw [hw1_enc, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
      have hlen_w1 : W₁.encode.length = br1.length + tr1.length + (encList W₁.joinEdges).length := by
        rw [hw1_enc, List.length_append, List.length_append]
      rw [← mul_assoc, hre]
      refine Assn.mul_le_mul_of_le le_rfl ?_
      have hptr : jOutPtr + (encList W₁.joinEdges).length = outPtr + W₁.encode.length := by
        dsimp only [jOutPtr]; wr_omega
      rw [hptr]
      refine Assn.list_le_block ?_
      have : (encList W₁.joinEdges).length = 1 + R₁.graph.m := by simp [encList, W₁, RowWitness.pullback]; wr_omega
      wr_omega)
    sep_step -- return pos
    · dsimp only [jOutPtr, W₁] at hw1_len ⊢; wr_omega
  · unfold pullbackWitnessCost; rw [hbrLen, htrLen, ← hn]
    have h1 : ((R₁.graph.m : ℤ) - 0) * (80 * R₂.graph.m + 80) ≤ ↑R₁.graph.m * (80 * R₂.graph.m + 90) := by
      simpa [sub_zero] using mul_le_mul_of_nonneg_left (by wr_omega : (80 : ℤ) * R₂.graph.m + 80 ≤ 80 * R₂.graph.m + 90)
        (Nat.cast_nonneg R₁.graph.m)
    dsimp only [rN]; push_cast; wr_omega

/-- Deterministic linkable module for witness pullback and list indexing (`fewerNamesBaseMod`). -/
def fewerNamesBaseMod : Module String := ⟨[
  ("rm_skipEncLists", fun _ => skipEncListsProg),
  ("rm_indexEncLists", fun _ => indexEncListsProg),
  ("rm_emitPermEncLists", fun idx => emitPermEncListsProg (idx "copy")),
  ("rm_findMatchingEdge", fun _ => findMatchingEdgeProg),
  ("rm_pullbackWitness", fun idx => pullbackWitnessProg (idx "rm_indexEncLists")
    (idx "rm_emitPermEncLists") (idx "rm_findMatchingEdge"))
]⟩

theorem fewerNamesBaseMod_noRand : fewerNamesBaseMod.NoRand := by
  unfold fewerNamesBaseMod; wram_no_rand

end MinorDecomp
