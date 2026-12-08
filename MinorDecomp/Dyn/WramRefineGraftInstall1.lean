module

public import MinorDecomp.Dyn.WramRefineGraftTree2b
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 4a (ID Allocation, Pointer Remap, Retirement)

Word-RAM subroutines for the first half of Phase 4 of `refGraftComponents` (mapping local
nodes of the grafted tree `T★` into global active TD node slots and retiring the old
expanded prefix `T_exp`):

1. `refGraftPopFreeIds`: pops `kNew` free global node IDs from `free[nFree - kNew .. nFree)`
   into `allocIds[0..kNew)` in `O(kNew + 1)` time, returning `nFree - kNew`.
2. `refGraftRemapPtrArr`: remaps a local pointer array `src[0..kNew)` (`locPar`, `locLeft`,
   or `locRight`) into global node IDs (`localCap ↦ cap`, `x < kNew ↦ allocIds[x]`,
   `sBase + bIdx ↦ blk[bIdx]`) in `O(kNew + 1)` time.
3. `refGraftFillAppNewPar`: computes `appNewPar[bIdx] := allocIds[locPar[sBase + bIdx]]`
   for every blockage `bIdx < nBlk` in `O(nBlk + 1)` time.
4. `refGraftRetireExp`: clears `bagLen[t] := 0`, `par[t] := cap`, `left[t] := cap`,
   `right[t] := cap`, and pushes `t` back onto `free` for every `t ∈ exp[0..nExp)` in
   `O(nExp + 1)` time, returning `nFree + nExp`.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ### 1. `refGraftPopFreeIds` -/

/-- Pure model of `refGraftPopFreeIds` after `i` steps (`i ≤ kNew`). -/
def refGraftPopFreeModel (base : ℕ) (freeList : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, dst => dst
  | i + 1, dst => (refGraftPopFreeModel base freeList i dst).set i (freeList.getD (base + i) 0)

lemma refGraftPopFreeModel_length (base : ℕ) (freeList dst0 : List ℕ) (i : ℕ) :
    (refGraftPopFreeModel base freeList i dst0).length = dst0.length := by
  induction i with
  | zero => rfl
  | succ i ih => dsimp only [refGraftPopFreeModel]; rw [List.length_set, ih]

lemma refGraftPopFreeModel_eq {base kNew : ℕ} {freeList dst0 : List ℕ}
    (hfree : base + kNew ≤ freeList.length) (hdst : kNew ≤ dst0.length) :
    refGraftPopFreeModel base freeList kNew dst0 =
      (freeList.drop base).take kNew ++ dst0.drop kNew := by
  induction kNew with
  | zero => simp [refGraftPopFreeModel]
  | succ k ih =>
    have hprev := ih (by wr_omega) (by wr_omega)
    dsimp only [refGraftPopFreeModel]; rw [hprev]
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_take, List.length_drop]; wr_omega
    · intro j hj1 hj2
      rw [List.getElem_set]
      by_cases hjk : j = k
      · subst j; simp only [↓reduceIte]
        rw [List.getElem_append_left (by rw [List.length_take, List.length_drop]; wr_omega),
          List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem _ _ (by wr_omega)]
      · simp only [Ne.symm hjk, ↓reduceIte]
        by_cases hlt : j < k
        · rw [List.getElem_append_left (by rw [List.length_take, List.length_drop]; wr_omega),
            List.getElem_append_left (by rw [List.length_take, List.length_drop]; wr_omega),
            List.getElem_take, List.getElem_take]
        · have hgt : k + 1 ≤ j := by wr_omega
          rw [List.getElem_append_right (by rw [List.length_take, List.length_drop]; wr_omega),
            List.getElem_append_right (by rw [List.length_take, List.length_drop]; wr_omega),
            List.getElem_drop, List.getElem_drop]
          have h1 : ((freeList.drop base).take k).length = k := by
            rw [List.length_take, List.length_drop]; wr_omega
          have h2 : ((freeList.drop base).take (k + 1)).length = k + 1 := by
            rw [List.length_take, List.length_drop]; wr_omega
          congr 1; wr_omega

/-- Pops `kNew` IDs from `free[nFree - kNew .. nFree)` into `allocIds[0..kNew)` in `O(kNew + 1)`
time, returning `nFree - kNew`. -/
wram_def refGraftPopFreeIds (kNew, nFree, pFree, pAllocIds) {
  base := nFree - kNew
  i := 0
  while i < kNew {
    id := mem[pFree + (base + i)]
    mem[pAllocIds + i] := id
    i := i + 1
  }
  return base
}

def refGraftPopFreeIdsSpec (ws : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (kNew, nFree, freeList, alloc0) args =>
    ⨆ (pFree : ℕ) (pAllocIds : ℕ),
      ⌜args = [kNew, nFree, pFree, pAllocIds] ∧
        kNew ≤ nFree ∧ nFree ≤ freeList.length ∧ kNew ≤ alloc0.length ∧
        freeList.length + kNew + 32 < 2 ^ ws⌝ *
      Assn.list pFree freeList * Assn.list pAllocIds alloc0
  post := fun (kNew, nFree, freeList, alloc0) args o =>
    ⨆ (pFree : ℕ) (pAllocIds : ℕ),
      ⌜args = [kNew, nFree, pFree, pAllocIds] ∧ o = nFree - kNew⌝ *
      Assn.list pFree freeList *
      Assn.list pAllocIds ((freeList.drop (nFree - kNew)).take kNew ++ alloc0.drop kNew)

private irreducible_def RefGraftPopFreeInv (kNew base : ℕ) (freeList alloc0 : List ℕ)
    (i : ℕ) (allocCur : List ℕ) : Prop :=
  i ≤ kNew ∧ allocCur = refGraftPopFreeModel base freeList i alloc0

set_option maxHeartbeats 400000 in
theorem refGraftPopFreeIds_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftPopFreeIds) :
    Meets ws prog f ((refGraftPopFreeIdsSpec ws).withCost fun (kNew, _, _, _) _ => 45 * kNew + 30) := by
  sep_enter ⟨kNew, nFree, freeList, alloc0⟩ with hkn hnf hallocL hws
  sep_words
  have hpF_end : 0 < freeList.length → pFree + freeList.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpA_end : 0 < alloc0.length → pAllocIds + alloc0.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  wr_set base := nFree - kNew
  sep_step -- base := nFree - kNew
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[kNew, nFree, pFree, pAllocIds, base, st.1, st.2.2],
      RefGraftPopFreeInv kNew base freeList alloc0 st.1 st.2.1,
      45 * (kNew - st.1) + 12,
      [Assn.list pFree freeList, Assn.list pAllocIds st.2.1]⟩ : SInv))
    (fun st => kNew - st.1)
    from (0, alloc0, 0)
    with ⟨i, allocCur, id0⟩
  · rw [RefGraftPopFreeInv_def] at hinv
    rcases hinv with ⟨hi_le, halloc_eq⟩
    have hi_lt : i < kNew := by wr_omega
    have halloc_len : allocCur.length = alloc0.length := by
      rw [halloc_eq, refGraftPopFreeModel_length]
    have hpF_i : pFree + (base + i) < 2 ^ ws := by have := hpF_end (by wr_omega); wr_omega
    have hpA_i : pAllocIds + i < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
    sep_step -- id := mem[pFree + (base + i)]
    sep_step -- mem[pAllocIds + i] := id
    have hinv' : RefGraftPopFreeInv kNew base freeList alloc0 (i + 1)
        (allocCur.set i (freeList[base + i]'(by wr_omega))) := by
      rw [RefGraftPopFreeInv_def]; dsimp only [refGraftPopFreeModel]
      rw [← halloc_eq, List.getD_eq_getElem _ _ (by wr_omega)]
      exact ⟨by wr_omega, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftPopFreeInv_def] at hinv
    rcases hinv with ⟨hi_le, halloc_eq⟩
    have hi_eq : i = kNew := by wr_omega
    subst i
    rw [refGraftPopFreeModel_eq (by wr_omega) hallocL] at halloc_eq
    subst halloc_eq
    sep_step -- return base
  · rw [RefGraftPopFreeInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 2. `refGraftRemapPtrArr` -/

/-- Pure single-entry pointer remap from local ID to global ID. -/
def refGraftRemapOne (kNew localCap sBase cap : ℕ)
    (allocIds blk : List ℕ) (x : ℕ) : ℕ :=
  if x = localCap then cap
  else if x < kNew then allocIds.getD x 0
  else blk.getD (x - sBase) 0

/-- Pure model of `refGraftRemapPtrArr` after `m` steps (`m ≤ kNew`). -/
def refGraftRemapArrModel (kNew localCap sBase cap : ℕ)
    (allocIds blk src : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, dst => dst
  | m + 1, dst =>
    (refGraftRemapArrModel kNew localCap sBase cap allocIds blk src m dst).set m
      (refGraftRemapOne kNew localCap sBase cap allocIds blk (src.getD m 0))

lemma refGraftRemapArrModel_length (kNew localCap sBase cap : ℕ)
    (allocIds blk src dst0 : List ℕ) (m : ℕ) :
    (refGraftRemapArrModel kNew localCap sBase cap allocIds blk src m dst0).length = dst0.length := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [refGraftRemapArrModel]; rw [List.length_set, ih]

lemma refGraftRemapArrModel_eq (kNew localCap sBase cap : ℕ)
    (allocIds blk src dst0 : List ℕ) :
    ∀ m ≤ dst0.length,
      refGraftRemapArrModel kNew localCap sBase cap allocIds blk src m dst0 =
        ((List.range m).map fun i =>
          refGraftRemapOne kNew localCap sBase cap allocIds blk (src.getD i 0)) ++ dst0.drop m := by
  intro m hm
  induction m with
  | zero => simp [refGraftRemapArrModel]
  | succ m ih =>
    have hprev := ih (by wr_omega)
    dsimp only [refGraftRemapArrModel]; rw [hprev]
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_map, List.length_range,
        List.length_drop]; wr_omega
    · intro j hj1 hj2
      rw [List.getElem_set]
      by_cases hjm : j = m
      · subst j; simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
      · simp only [Ne.symm hjm, ↓reduceIte]
        by_cases hlt : j < m
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left (by simp; wr_omega),
            List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
        · have hgt : m + 1 ≤ j := by wr_omega
          rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
            List.getElem_drop, List.getElem_drop]
          simp only [List.length_map, List.length_range]
          congr 1; wr_omega

/-- Remaps local pointer array `src[0..kNew)` into global node IDs in `dst[0..kNew)` in
`O(kNew + 1)` time. -/
wram_def refGraftRemapPtrArr (kNew, localCap, sBase, cap, pAllocIds, pBlk, pSrc, pDst) {
  i := 0
  while i < kNew {
    x := mem[pSrc + i]
    if x == localCap {
      mem[pDst + i] := cap
    } else {
      if x < kNew {
        y := mem[pAllocIds + x]
        mem[pDst + i] := y
      } else {
        y := mem[pBlk + (x - sBase)]
        mem[pDst + i] := y
      }
    }
    i := i + 1
  }
  return 0
}

structure RefGraftRemapPtrIn where
  kNew : ℕ
  localCap : ℕ
  sBase : ℕ
  cap : ℕ
  allocIds : List ℕ
  blk : List ℕ
  src : List ℕ
  dst0 : List ℕ

def refGraftRemapPtrArrSpec (ws : ℕ) : Spec RefGraftRemapPtrIn where
  pre := fun d args =>
    ⨆ (pAllocIds : ℕ) (pBlk : ℕ) (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [d.kNew, d.localCap, d.sBase, d.cap, pAllocIds, pBlk, pSrc, pDst] ∧
        d.kNew ≤ d.allocIds.length ∧
        d.kNew ≤ d.src.length ∧
        d.kNew ≤ d.dst0.length ∧
        (∀ i < d.kNew,
          let x := d.src.getD i 0
          x = d.localCap ∨ x < d.kNew ∨ (d.sBase ≤ x ∧ x - d.sBase < d.blk.length)) ∧
        d.localCap + d.cap + d.kNew + d.blk.length + 32 < 2 ^ ws⌝ *
      Assn.list pAllocIds d.allocIds * Assn.list pBlk d.blk *
      Assn.list pSrc d.src * Assn.list pDst d.dst0
  post := fun d args o =>
    ⨆ (pAllocIds : ℕ) (pBlk : ℕ) (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [d.kNew, d.localCap, d.sBase, d.cap, pAllocIds, pBlk, pSrc, pDst] ∧ o = 0⌝ *
      Assn.list pAllocIds d.allocIds * Assn.list pBlk d.blk *
      Assn.list pSrc d.src *
      Assn.list pDst (((List.range d.kNew).map fun i =>
        refGraftRemapOne d.kNew d.localCap d.sBase d.cap d.allocIds d.blk (d.src.getD i 0)) ++
        d.dst0.drop d.kNew)

private irreducible_def RefGraftRemapPtrInv (d : RefGraftRemapPtrIn)
    (i : ℕ) (dstCur : List ℕ) : Prop :=
  i ≤ d.kNew ∧
  dstCur = refGraftRemapArrModel d.kNew d.localCap d.sBase d.cap d.allocIds d.blk d.src i d.dst0

set_option maxHeartbeats 600000 in
theorem refGraftRemapPtrArr_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftRemapPtrArr) :
    Meets ws prog f ((refGraftRemapPtrArrSpec ws).withCost fun d _ => 70 * d.kNew + 30) := by
  sep_enter d with hallocL hsrcL hdstL hcases hws
  sep_words
  have hpA_end : 0 < d.allocIds.length → pAllocIds + d.allocIds.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpB_end : 0 < d.blk.length → pBlk + d.blk.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpS_end : 0 < d.src.length → pSrc + d.src.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpD_end : 0 < d.dst0.length → pDst + d.dst0.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[d.kNew, d.localCap, d.sBase, d.cap, pAllocIds, pBlk, pSrc, pDst,
       st.1, st.2.2.1, st.2.2.2],
      RefGraftRemapPtrInv d st.1 st.2.1,
      70 * (d.kNew - st.1) + 12,
      [Assn.list pAllocIds d.allocIds, Assn.list pBlk d.blk,
       Assn.list pSrc d.src, Assn.list pDst st.2.1]⟩ : SInv))
    (fun st => d.kNew - st.1)
    from (0, d.dst0, 0, 0)
    with ⟨i, dstCur, x0, y0⟩
  · rw [RefGraftRemapPtrInv_def] at hinv
    rcases hinv with ⟨hi_le, hdst_eq⟩
    have hi_lt : i < d.kNew := by wr_omega
    have hdst_len : dstCur.length = d.dst0.length := by
      rw [hdst_eq, refGraftRemapArrModel_length]
    wr_set xVal := d.src[i]'(by wr_omega)
    have hx_get : d.src.getD i 0 = xVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hx_case := hcases i hi_lt
    rw [hx_get] at hx_case
    have hpS_i : pSrc + i < 2 ^ ws := by have := hpS_end (by wr_omega); wr_omega
    have hpD_i : pDst + i < 2 ^ ws := by have := hpD_end (by wr_omega); wr_omega
    sep_step -- x := mem[pSrc + i]
    have hx1 : x = xVal := hx; subst hx1
    sep_step -- if x == localCap
    · have hxeq : xVal = d.localCap := by wr_omega
      sep_step -- mem[pDst + i] := cap
      have hinv' : RefGraftRemapPtrInv d (i + 1) (dstCur.set i d.cap) := by
        rw [RefGraftRemapPtrInv_def]; dsimp only [refGraftRemapArrModel, refGraftRemapOne]
        rw [← hdst_eq, hx_get, ite_eq_left_iff.mpr fun h => absurd hxeq h]
        exact ⟨by wr_omega, rfl⟩
      sep_step -- i := i + 1
    · have hxne : xVal ≠ d.localCap := by wr_omega
      sep_step -- if x < kNew
      · have hxlt : xVal < d.kNew := by wr_omega
        have hpA_x : pAllocIds + xVal < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
        sep_step -- seq_assoc
        sep_step -- y := mem[pAllocIds + x]
        sep_step -- mem[pDst + i] := y
        have hinv' : RefGraftRemapPtrInv d (i + 1) (dstCur.set i (d.allocIds[xVal]'(by wr_omega))) := by
          rw [RefGraftRemapPtrInv_def]; dsimp only [refGraftRemapArrModel, refGraftRemapOne]
          rw [← hdst_eq, hx_get, ite_eq_right_iff.mpr fun h => absurd h hxne,
            ite_eq_left_iff.mpr fun h => absurd hxlt h, List.getD_eq_getElem _ _ (by wr_omega)]
          exact ⟨by wr_omega, rfl⟩
        sep_step -- i := i + 1
      · have hxge : ¬ xVal < d.kNew := by wr_omega
        have hxb : d.sBase ≤ xVal ∧ xVal - d.sBase < d.blk.length := by
          rcases hx_case with h1 | h2 | h3
          · exact absurd h1 hxne
          · exact absurd h2 hxge
          · exact h3
        have hpB_x : pBlk + (xVal - d.sBase) < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
        sep_step -- seq_assoc
        sep_step -- y := mem[pBlk + (x - sBase)]
        sep_step -- mem[pDst + i] := y
        have hinv' : RefGraftRemapPtrInv d (i + 1) (dstCur.set i (d.blk[xVal - d.sBase]'(by wr_omega))) := by
          rw [RefGraftRemapPtrInv_def]; dsimp only [refGraftRemapArrModel, refGraftRemapOne]
          rw [← hdst_eq, hx_get, ite_eq_right_iff.mpr fun h => absurd h hxne,
            ite_eq_right_iff.mpr fun h => absurd h hxge, List.getD_eq_getElem _ _ (by wr_omega)]
          exact ⟨by wr_omega, rfl⟩
        sep_step -- i := i + 1
  · rw [RefGraftRemapPtrInv_def] at hinv
    rcases hinv with ⟨hi_le, hdst_eq⟩
    have hi_eq : i = d.kNew := by wr_omega
    subst i
    rw [refGraftRemapArrModel_eq d.kNew d.localCap d.sBase d.cap d.allocIds d.blk d.src d.dst0
      d.kNew hdstL] at hdst_eq
    subst hdst_eq
    sep_step -- return 0
  · rw [RefGraftRemapPtrInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 3. `refGraftFillAppNewPar` -/

/-- Pure model of `refGraftFillAppNewPar` after `m` steps (`m ≤ nBlk`). -/
def refGraftFillAppNewParModel (sBase : ℕ) (allocIds locPar : List ℕ) :
    ℕ → List ℕ → List ℕ
  | 0, dst => dst
  | m + 1, dst =>
    (refGraftFillAppNewParModel sBase allocIds locPar m dst).set m
      (allocIds.getD (locPar.getD (sBase + m) 0) 0)

lemma refGraftFillAppNewParModel_length (sBase : ℕ) (allocIds locPar dst0 : List ℕ) (m : ℕ) :
    (refGraftFillAppNewParModel sBase allocIds locPar m dst0).length = dst0.length := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [refGraftFillAppNewParModel]; rw [List.length_set, ih]

lemma refGraftFillAppNewParModel_eq (sBase : ℕ) (allocIds locPar dst0 : List ℕ) :
    ∀ m ≤ dst0.length,
      refGraftFillAppNewParModel sBase allocIds locPar m dst0 =
        ((List.range m).map fun i => allocIds.getD (locPar.getD (sBase + i) 0) 0) ++ dst0.drop m := by
  intro m hm
  induction m with
  | zero => simp [refGraftFillAppNewParModel]
  | succ m ih =>
    have hprev := ih (by wr_omega)
    dsimp only [refGraftFillAppNewParModel]; rw [hprev]
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_map, List.length_range,
        List.length_drop]; wr_omega
    · intro j hj1 hj2
      rw [List.getElem_set]
      by_cases hjm : j = m
      · subst j; simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
      · simp only [Ne.symm hjm, ↓reduceIte]
        by_cases hlt : j < m
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left (by simp; wr_omega),
            List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
        · have hgt : m + 1 ≤ j := by wr_omega
          rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
            List.getElem_drop, List.getElem_drop]
          simp only [List.length_map, List.length_range]
          congr 1; wr_omega

/-- Fills `appNewPar[bIdx] := allocIds[locPar[sBase + bIdx]]` for every `bIdx < nBlk` in
`O(nBlk + 1)` time. -/
wram_def refGraftFillAppNewPar (nBlk, sBase, pAllocIds, pLocPar, pAppNewPar) {
  bIdx := 0
  while bIdx < nBlk {
    lp := mem[pLocPar + (sBase + bIdx)]
    gp := mem[pAllocIds + lp]
    mem[pAppNewPar + bIdx] := gp
    bIdx := bIdx + 1
  }
  return 0
}

structure RefGraftFillAppParIn where
  nBlk : ℕ
  sBase : ℕ
  allocIds : List ℕ
  locPar : List ℕ
  appNewPar0 : List ℕ

def refGraftFillAppNewParSpec (ws : ℕ) : Spec RefGraftFillAppParIn where
  pre := fun d args =>
    ⨆ (pAllocIds : ℕ) (pLocPar : ℕ) (pAppNewPar : ℕ),
      ⌜args = [d.nBlk, d.sBase, pAllocIds, pLocPar, pAppNewPar] ∧
        d.sBase + d.nBlk ≤ d.locPar.length ∧
        d.nBlk ≤ d.appNewPar0.length ∧
        (∀ i < d.nBlk, d.locPar.getD (d.sBase + i) 0 < d.allocIds.length) ∧
        d.locPar.length + d.allocIds.length + d.nBlk + 32 < 2 ^ ws⌝ *
      Assn.list pAllocIds d.allocIds * Assn.list pLocPar d.locPar * Assn.list pAppNewPar d.appNewPar0
  post := fun d args o =>
    ⨆ (pAllocIds : ℕ) (pLocPar : ℕ) (pAppNewPar : ℕ),
      ⌜args = [d.nBlk, d.sBase, pAllocIds, pLocPar, pAppNewPar] ∧ o = 0⌝ *
      Assn.list pAllocIds d.allocIds * Assn.list pLocPar d.locPar *
      Assn.list pAppNewPar (((List.range d.nBlk).map fun i =>
        d.allocIds.getD (d.locPar.getD (d.sBase + i) 0) 0) ++ d.appNewPar0.drop d.nBlk)

private irreducible_def RefGraftFillAppParInv (d : RefGraftFillAppParIn)
    (bIdx : ℕ) (dstCur : List ℕ) : Prop :=
  bIdx ≤ d.nBlk ∧ dstCur = refGraftFillAppNewParModel d.sBase d.allocIds d.locPar bIdx d.appNewPar0

set_option maxHeartbeats 500000 in
theorem refGraftFillAppNewPar_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftFillAppNewPar) :
    Meets ws prog f ((refGraftFillAppNewParSpec ws).withCost fun d _ => 55 * d.nBlk + 30) := by
  sep_enter d with hlpL happL hlpLt hws
  sep_words
  have hpA_end : 0 < d.allocIds.length → pAllocIds + d.allocIds.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpLP_end : 0 < d.locPar.length → pLocPar + d.locPar.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpAP_end : 0 < d.appNewPar0.length → pAppNewPar + d.appNewPar0.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  sep_step -- bIdx := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[d.nBlk, d.sBase, pAllocIds, pLocPar, pAppNewPar, st.1, st.2.2.1, st.2.2.2],
      RefGraftFillAppParInv d st.1 st.2.1,
      55 * (d.nBlk - st.1) + 12,
      [Assn.list pAllocIds d.allocIds, Assn.list pLocPar d.locPar, Assn.list pAppNewPar st.2.1]⟩ : SInv))
    (fun st => d.nBlk - st.1)
    from (0, d.appNewPar0, 0, 0)
    with ⟨bIdx, dstCur, lp0, gp0⟩
  · rw [RefGraftFillAppParInv_def] at hinv
    rcases hinv with ⟨hb_le, hdst_eq⟩
    have hb_lt : bIdx < d.nBlk := by wr_omega
    have hdst_len : dstCur.length = d.appNewPar0.length := by
      rw [hdst_eq, refGraftFillAppNewParModel_length]
    wr_set lpVal := d.locPar[d.sBase + bIdx]'(by wr_omega)
    have hlp_get : d.locPar.getD (d.sBase + bIdx) 0 = lpVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hlp_lt : lpVal < d.allocIds.length := by rw [← hlp_get]; exact hlpLt bIdx hb_lt
    have hpLP_i : pLocPar + (d.sBase + bIdx) < 2 ^ ws := by have := hpLP_end (by wr_omega); wr_omega
    have hpA_lp : pAllocIds + lpVal < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
    have hpAP_i : pAppNewPar + bIdx < 2 ^ ws := by have := hpAP_end (by wr_omega); wr_omega
    sep_step -- lp := mem[pLocPar + (sBase + bIdx)]
    have hlp1 : lp = lpVal := hlp; subst hlp1
    sep_step -- gp := mem[pAllocIds + lp]
    sep_step -- mem[pAppNewPar + bIdx] := gp
    have hinv' : RefGraftFillAppParInv d (bIdx + 1) (dstCur.set bIdx (d.allocIds[lpVal]'hlp_lt)) := by
      rw [RefGraftFillAppParInv_def]; dsimp only [refGraftFillAppNewParModel]
      rw [← hdst_eq, hlp_get, List.getD_eq_getElem _ _ hlp_lt]
      exact ⟨by wr_omega, rfl⟩
    sep_step -- bIdx := bIdx + 1
  · rw [RefGraftFillAppParInv_def] at hinv
    rcases hinv with ⟨hb_le, hdst_eq⟩
    have hb_eq : bIdx = d.nBlk := by wr_omega
    subst bIdx
    rw [refGraftFillAppNewParModel_eq d.sBase d.allocIds d.locPar d.appNewPar0 d.nBlk happL] at hdst_eq
    subst hdst_eq
    sep_step -- return 0
  · rw [RefGraftFillAppParInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 4. `refGraftRetireExp` -/

/-- Pure model of `refGraftRetireExp` after `i` steps (`i ≤ nExp`). -/
def refGraftRetireExpModel (nFree0 cap : ℕ) (expNodes : List ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ →
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
  | 0, st => st
  | i + 1, st =>
    let (blL, parL, leftL, rightL, freeL) := refGraftRetireExpModel nFree0 cap expNodes i st
    let t := expNodes.getD i 0
    (blL.set t 0, parL.set t cap, leftL.set t cap, rightL.set t cap, freeL.set (nFree0 + i) t)

lemma refGraftRetireExpModel_lengths (nFree0 cap : ℕ) (expNodes : List ℕ)
    (bl0 par0 left0 right0 free0 : List ℕ) (i : ℕ) :
    let st := refGraftRetireExpModel nFree0 cap expNodes i (bl0, par0, left0, right0, free0)
    st.1.length = bl0.length ∧ st.2.1.length = par0.length ∧
    st.2.2.1.length = left0.length ∧ st.2.2.2.1.length = right0.length ∧
    st.2.2.2.2.length = free0.length := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ i ih =>
    dsimp only [refGraftRetireExpModel] at ih ⊢
    simp [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2]

/-- Retires all `nExp` old expanded nodes `exp[0..nExp)` (`bagLen := 0`, `par/left/right := cap`)
and pushes them onto `free[nFree .. nFree + nExp)`, returning `nFree + nExp`, in `O(nExp + 1)`
time. -/
wram_def refGraftRetireExp (nExp, nFree, cap, pExp, pBagLen, pPar, pLeft, pRight, pFree) {
  i := 0
  while i < nExp {
    t := mem[pExp + i]
    mem[pBagLen + t] := 0
    mem[pPar + t] := cap
    mem[pLeft + t] := cap
    mem[pRight + t] := cap
    mem[pFree + nFree] := t
    nFree := nFree + 1
    i := i + 1
  }
  return nFree
}

structure RefGraftRetireExpIn where
  nExp : ℕ
  nFree0 : ℕ
  cap : ℕ
  expNodes : List ℕ
  bl0 : List ℕ
  par0 : List ℕ
  left0 : List ℕ
  right0 : List ℕ
  free0 : List ℕ

def refGraftRetireExpSpec (ws : ℕ) : Spec RefGraftRetireExpIn where
  pre := fun d args =>
    ⨆ (pExp : ℕ) (pBagLen : ℕ) (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pFree : ℕ),
      ⌜args = [d.nExp, d.nFree0, d.cap, pExp, pBagLen, pPar, pLeft, pRight, pFree] ∧
        d.nExp ≤ d.expNodes.length ∧
        d.bl0.length = d.cap ∧ d.par0.length = d.cap ∧
        d.left0.length = d.cap ∧ d.right0.length = d.cap ∧
        d.free0.length = d.cap ∧
        d.nFree0 + d.nExp ≤ d.cap ∧
        (∀ i < d.nExp, d.expNodes.getD i 0 < d.cap) ∧
        d.cap + d.nExp + 32 < 2 ^ ws⌝ *
      Assn.list pExp d.expNodes *
      Assn.list pBagLen d.bl0 * Assn.list pPar d.par0 *
      Assn.list pLeft d.left0 * Assn.list pRight d.right0 *
      Assn.list pFree d.free0
  post := fun d args o =>
    ⨆ (pExp : ℕ) (pBagLen : ℕ) (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pFree : ℕ),
      let res := refGraftRetireExpModel d.nFree0 d.cap d.expNodes d.nExp
        (d.bl0, d.par0, d.left0, d.right0, d.free0)
      ⌜args = [d.nExp, d.nFree0, d.cap, pExp, pBagLen, pPar, pLeft, pRight, pFree] ∧
        o = d.nFree0 + d.nExp⌝ *
      Assn.list pExp d.expNodes *
      Assn.list pBagLen res.1 * Assn.list pPar res.2.1 *
      Assn.list pLeft res.2.2.1 * Assn.list pRight res.2.2.2.1 *
      Assn.list pFree res.2.2.2.2

private irreducible_def RefGraftRetireExpInv (d : RefGraftRetireExpIn)
    (i nFree : ℕ) (blL parL leftL rightL freeL : List ℕ) : Prop :=
  i ≤ d.nExp ∧ nFree = d.nFree0 + i ∧
  (blL, parL, leftL, rightL, freeL) =
    refGraftRetireExpModel d.nFree0 d.cap d.expNodes i (d.bl0, d.par0, d.left0, d.right0, d.free0)

set_option maxHeartbeats 600000 in
theorem refGraftRetireExp_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftRetireExp) :
    Meets ws prog f ((refGraftRetireExpSpec ws).withCost fun d _ => 80 * d.nExp + 30) := by
  sep_enter d with hexpL hblL hparL hleftL hrightL hfreeL hnfCap hexpLt hws
  sep_words
  have hpE_end : 0 < d.expNodes.length → pExp + d.expNodes.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpBL_end : 0 < d.bl0.length → pBagLen + d.bl0.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpP_end : 0 < d.par0.length → pPar + d.par0.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpL_end : 0 < d.left0.length → pLeft + d.left0.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  have hpR_end : 0 < d.right0.length → pRight + d.right0.length ≤ 2 ^ ws :=
    fun h => hwords_5 (List.ne_nil_of_length_pos h)
  have hpF_end : 0 < d.free0.length → pFree + d.free0.length ≤ 2 ^ ws :=
    fun h => hwords_6 (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[d.nExp, st.2.1, d.cap, pExp, pBagLen, pPar, pLeft, pRight, pFree, st.1, st.2.2.2.2.2.2.2],
      RefGraftRetireExpInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1
        st.2.2.2.2.2.2.1,
      80 * (d.nExp - st.1) + 12,
      [Assn.list pExp d.expNodes, Assn.list pBagLen st.2.2.1, Assn.list pPar st.2.2.2.1,
       Assn.list pLeft st.2.2.2.2.1, Assn.list pRight st.2.2.2.2.2.1,
       Assn.list pFree st.2.2.2.2.2.2.1]⟩ : SInv))
    (fun st => d.nExp - st.1)
    from (0, d.nFree0, d.bl0, d.par0, d.left0, d.right0, d.free0, 0)
    with ⟨i, nFree, blL, parL, leftL, rightL, freeL, t0⟩
  · rw [RefGraftRetireExpInv_def] at hinv
    rcases hinv with ⟨hi_le, hnf_eq, hst_eq⟩
    have hi_lt : i < d.nExp := by wr_omega
    have ⟨hbl_len, hpar_len, hleft_len, hright_len, hfree_len⟩ :
        blL.length = d.cap ∧ parL.length = d.cap ∧ leftL.length = d.cap ∧
        rightL.length = d.cap ∧ freeL.length = d.cap := by
      have hL := refGraftRetireExpModel_lengths d.nFree0 d.cap d.expNodes
        d.bl0 d.par0 d.left0 d.right0 d.free0 i
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h1 : blL = _ := congrArg Prod.fst hst_eq; rw [h1]; exact hL.1.trans hblL
      · have h1 : parL = _ := congrArg (fun p => p.2.1) hst_eq; rw [h1]; exact hL.2.1.trans hparL
      · have h1 : leftL = _ := congrArg (fun p => p.2.2.1) hst_eq; rw [h1]; exact hL.2.2.1.trans hleftL
      · have h1 : rightL = _ := congrArg (fun p => p.2.2.2.1) hst_eq; rw [h1]; exact hL.2.2.2.1.trans hrightL
      · have h1 : freeL = _ := congrArg (fun p => p.2.2.2.2) hst_eq; rw [h1]; exact hL.2.2.2.2.trans hfreeL
    wr_set tVal := d.expNodes[i]'(by wr_omega)
    have ht_get : d.expNodes.getD i 0 = tVal := List.getD_eq_getElem _ _ (by wr_omega)
    have ht_lt : tVal < d.cap := by rw [← ht_get]; exact hexpLt i hi_lt
    have hcap_pos : 0 < d.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) ht_lt
    have hnf_lt : nFree < d.cap := by wr_omega
    have hpE_i : pExp + i < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pExp) (hpE_end (by wr_omega))
    have hpBL_t : pBagLen + tVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hblL.symm ▸ ht_lt) pBagLen) (hpBL_end (hblL.symm ▸ hcap_pos))
    have hpP_t : pPar + tVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hparL.symm ▸ ht_lt) pPar) (hpP_end (hparL.symm ▸ hcap_pos))
    have hpL_t : pLeft + tVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hleftL.symm ▸ ht_lt) pLeft) (hpL_end (hleftL.symm ▸ hcap_pos))
    have hpR_t : pRight + tVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hrightL.symm ▸ ht_lt) pRight) (hpR_end (hrightL.symm ▸ hcap_pos))
    have hpF_nf : pFree + nFree < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hfreeL.symm ▸ hnf_lt) pFree) (hpF_end (hfreeL.symm ▸ hcap_pos))
    sep_step -- t := mem[pExp + i]
    have ht1 : t = tVal := ht; subst ht1
    sep_step -- mem[pBagLen + t] := 0
    sep_step -- mem[pPar + t] := cap
    sep_step -- mem[pLeft + t] := cap
    sep_step -- mem[pRight + t] := cap
    sep_step -- mem[pFree + nFree] := t
    sep_step -- nFree := nFree + 1
    have hinv' : RefGraftRetireExpInv d (i + 1) (nFree + 1)
        (blL.set tVal 0) (parL.set tVal d.cap) (leftL.set tVal d.cap)
        (rightL.set tVal d.cap) (freeL.set nFree tVal) := by
      rw [RefGraftRetireExpInv_def]
      refine ⟨by wr_omega, by wr_omega, ?_⟩
      dsimp only [refGraftRetireExpModel]
      rw [← hst_eq, ht_get, hnf_eq]
    sep_step -- i := i + 1
  · rw [RefGraftRetireExpInv_def] at hinv
    rcases hinv with ⟨hi_le, hnf_eq, hst_eq⟩
    have hi_eq : i = d.nExp := by wr_omega
    subst i; subst hnf_eq
    have h1 : blL = (refGraftRetireExpModel d.nFree0 d.cap d.expNodes d.nExp
        (d.bl0, d.par0, d.left0, d.right0, d.free0)).1 := congrArg Prod.fst hst_eq
    have h2 : parL = (refGraftRetireExpModel d.nFree0 d.cap d.expNodes d.nExp
        (d.bl0, d.par0, d.left0, d.right0, d.free0)).2.1 := congrArg (fun p => p.2.1) hst_eq
    have h3 : leftL = (refGraftRetireExpModel d.nFree0 d.cap d.expNodes d.nExp
        (d.bl0, d.par0, d.left0, d.right0, d.free0)).2.2.1 := congrArg (fun p => p.2.2.1) hst_eq
    have h4 : rightL = (refGraftRetireExpModel d.nFree0 d.cap d.expNodes d.nExp
        (d.bl0, d.par0, d.left0, d.right0, d.free0)).2.2.2.1 := congrArg (fun p => p.2.2.2.1) hst_eq
    have h5 : freeL = (refGraftRetireExpModel d.nFree0 d.cap d.expNodes d.nExp
        (d.bl0, d.par0, d.left0, d.right0, d.free0)).2.2.2.2 := congrArg (fun p => p.2.2.2.2) hst_eq
    subst h1; subst h2; subst h3; subst h4; subst h5
    sep_step -- return nFree
  · rw [RefGraftRetireExpInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

end

end MinorDecomp.Dyn
