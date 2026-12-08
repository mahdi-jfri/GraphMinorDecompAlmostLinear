module

public import MinorDecomp.Nest.L107ChildPrepHelpers
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Nest.ScanAlgo
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# W2 Radial Path Path-End, Zeroing, and Slice-Copy Helpers (`L107ChildPrepRay`)

Verified deterministic Word-RAM helpers for `l107ChildRayEndsAndInner`:

1. `l107ZeroBlock`: zeroes an arbitrary `Assn.block p len` back into `Assn.free p len`
   (`O(len + 1)`).
2. `l107CopySlice`: copies `src[start .. start + len - 1]` into `Assn.free dst len` (`O(len + 1)`).
3. `l107FindOneRayEnd` & `l107FindRayEnds`: scans gap radial paths in `encodeCylinder` against
   `rimS` to produce `List.ofFn (fun k => d.rayEnd hP hm o k)` (`O(∑ (cut o k + 1) + 1)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## 0. Pure slice and sum helpers -/

public section

lemma l107p_words_slice_t0 {G : Graph} {n : ℕ} (B : BandSphere G n) :
    ((B.words.drop (partStart B.parts 0 + 1)).take B.M.F) = mapT0Table B.M.toMap := by
  have hplen := B.l107p_parts_length
  have h0lt : 0 < B.parts.length := by wr_omega
  have hlen0 : (B.parts.getD 0 []).length = 1 + 4 * B.M.F := by
    rw [B.l107p_parts_getD_map, l107p_nodeMap_encode_length]
  have hadd : partStart B.parts 0 + (1 + 4 * B.M.F) ≤ B.words.length := by
    have h := partStart_add_le B.parts h0lt
    rwa [hlen0] at h
  apply List.ext_getElem (by simp [mapT0Table]; wr_omega)
  intro i h1 _
  have hi : i < B.M.F := by simp at h1; wr_omega
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ _ (by wr_omega)]
  have h := encParts_getD_part B.parts h0lt (j := 1 + i) (by wr_omega)
  rw [← Nat.add_assoc] at h
  change (encParts B.parts).getD (partStart B.parts 0 + 1 + i) 0 = _
  rw [h, B.l107p_parts_getD_map, l107p_nodeMap_encode_getD_t0 B.M ⟨i, hi⟩]
  simp [mapT0Table]

lemma l107p_words_slice_t1 {G : Graph} {n : ℕ} (B : BandSphere G n) :
    ((B.words.drop (partStart B.parts 0 + 1 + B.M.F)).take B.M.F) = mapT1Table B.M.toMap := by
  have hplen := B.l107p_parts_length
  have h0lt : 0 < B.parts.length := by wr_omega
  have hlen0 : (B.parts.getD 0 []).length = 1 + 4 * B.M.F := by
    rw [B.l107p_parts_getD_map, l107p_nodeMap_encode_length]
  have hadd : partStart B.parts 0 + (1 + 4 * B.M.F) ≤ B.words.length := by
    have h := partStart_add_le B.parts h0lt
    rwa [hlen0] at h
  apply List.ext_getElem (by simp [mapT1Table]; wr_omega)
  intro i h1 _
  have hi : i < B.M.F := by simp at h1; wr_omega
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ _ (by wr_omega)]
  have h := encParts_getD_part B.parts h0lt (j := 1 + B.M.F + i) (by wr_omega)
  rw [show partStart B.parts 0 + (1 + B.M.F + i) = partStart B.parts 0 + 1 + B.M.F + i by wr_omega] at h
  change (encParts B.parts).getD (partStart B.parts 0 + 1 + B.M.F + i) 0 = _
  rw [h, B.l107p_parts_getD_map, l107p_nodeMap_encode_getD_t1 B.M ⟨i, hi⟩]
  simp [mapT1Table]

lemma l107p_words_slice_t2 {G : Graph} {n : ℕ} (B : BandSphere G n) :
    ((B.words.drop (partStart B.parts 0 + 1 + 2 * B.M.F)).take B.M.F) = mapT2Table B.M.toMap := by
  have hplen := B.l107p_parts_length
  have h0lt : 0 < B.parts.length := by wr_omega
  have hlen0 : (B.parts.getD 0 []).length = 1 + 4 * B.M.F := by
    rw [B.l107p_parts_getD_map, l107p_nodeMap_encode_length]
  have hadd : partStart B.parts 0 + (1 + 4 * B.M.F) ≤ B.words.length := by
    have h := partStart_add_le B.parts h0lt
    rwa [hlen0] at h
  apply List.ext_getElem (by simp [mapT2Table]; wr_omega)
  intro i h1 _
  have hi : i < B.M.F := by simp at h1; wr_omega
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ _ (by wr_omega)]
  have h := encParts_getD_part B.parts h0lt (j := 1 + 2 * B.M.F + i) (by wr_omega)
  rw [show partStart B.parts 0 + (1 + 2 * B.M.F + i) = partStart B.parts 0 + 1 + 2 * B.M.F + i by wr_omega] at h
  change (encParts B.parts).getD (partStart B.parts 0 + 1 + 2 * B.M.F + i) 0 = _
  rw [h, B.l107p_parts_getD_map, l107p_nodeMap_encode_getD_t2 B.M ⟨i, hi⟩]
  simp [mapT2Table]

lemma l107p_cell_edges_slice {G : Graph} {n : ℕ} (B : BandSphere G n) (k : Fin B.cells.length) :
    ((B.words.drop (partStart B.parts (3 + k.1) + 3 + B.cells[k].ports.length +
      B.cells[k].verts.length)).take B.cells[k].edges.length) = B.cells[k].edges := by
  have hplen := B.l107p_parts_length
  have h3k : 3 + k.1 < B.parts.length := by wr_omega
  have hclen := cell_encode_length B.cells[k]
  have hadd : partStart B.parts (3 + k.1) + B.cells[k].encode.length ≤ B.words.length := by
    have h := partStart_add_le B.parts h3k
    rwa [B.l107p_parts_getD_cell k] at h
  simp only [Fin.getElem_fin] at hclen hadd ⊢
  apply List.ext_getElem (by simp; wr_omega)
  intro i h1 _
  have hi : i < B.cells[k.1].edges.length := by simp at h1; wr_omega
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ _ (by wr_omega)]
  have h := encParts_getD_part B.parts h3k
    (j := 3 + B.cells[k.1].ports.length + B.cells[k.1].verts.length + i)
    (by rw [B.l107p_parts_getD_cell k]; simp only [Fin.getElem_fin]; wr_omega)
  rw [show partStart B.parts (3 + k.1) + (3 + B.cells[k.1].ports.length + B.cells[k.1].verts.length + i) =
      partStart B.parts (3 + k.1) + 3 + B.cells[k.1].ports.length + B.cells[k.1].verts.length + i by wr_omega] at h
  change (encParts B.parts).getD _ 0 = _
  rw [h, B.l107p_parts_getD_cell k]
  exact l107p_cell_encode_getD_edge B.cells[k.1] hi

lemma l107p_survKs_encode_sum_le {G : Graph} {n : ℕ} (B : BandSphere G n) (m : ℕ) :
    ((B.l107PeelSurvKs m).map fun k => B.cells[k].encode.length).sum ≤
      (B.cells.flatMap Cell.encode).length := by
  have hsub : (B.l107PeelSurvKs m).Sublist (List.finRange B.cells.length) :=
    List.filter_sublist
  have hmap : ((B.l107PeelSurvKs m).map fun k => B.cells[k].encode.length).Sublist
      ((List.finRange B.cells.length).map fun k => B.cells[k].encode.length) :=
    hsub.map _
  have hle : ((B.l107PeelSurvKs m).map fun k => B.cells[k].encode.length).sum ≤
      ((List.finRange B.cells.length).map fun k => B.cells[k].encode.length).sum :=
    hmap.sum_le_sum (fun _ _ => Nat.zero_le _)
  have heq : ((List.finRange B.cells.length).map fun k => B.cells[k].encode.length).sum =
      (B.cells.flatMap Cell.encode).length := by
    rw [List.length_flatMap]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp
  wr_omega

lemma l107p_mapT0Table_getD (M : Map) (z : Fin M.F) :
    (mapT0Table M).getD z.1 0 = (M.t0 z).1 := by
  rw [mapT0Table, List.getD_eq_getElem _ _ (by simp [z.2]), List.getElem_map, List.getElem_finRange]
  rfl

lemma l107p_mapT1Table_getD (M : Map) (z : Fin M.F) :
    (mapT1Table M).getD z.1 0 = (M.t1 z).1 := by
  rw [mapT1Table, List.getD_eq_getElem _ _ (by simp [z.2]), List.getElem_map, List.getElem_finRange]
  rfl

lemma l107p_mapT2Table_getD (M : Map) (z : Fin M.F) :
    (mapT2Table M).getD z.1 0 = (M.t2 z).1 := by
  rw [mapT2Table, List.getD_eq_getElem _ _ (by simp [z.2]), List.getElem_map, List.getElem_finRange]
  rfl

end

/-! ## 1. `l107ZeroBlock` -/

@[expose] public section

/-- Zero `len` words starting at `p`, converting `Assn.block p len` into `Assn.free p len`. -/
wram_def l107ZeroBlock (p, len) {
  for t in 0 .. len {
    mem[p + t] := 0
  }
  return 0
}

def l107ZeroBlockCost (len : ℕ) : ℕ := 25 * len + 15

def l107ZeroBlockSpec (w : ℕ) : Spec ℕ where
  pre := fun len args => ⨆ (p : ℕ) (xs : List ℕ),
    ⌜args = [p, len] ∧ xs.length = len ∧ 1 < 2 ^ w ∧ p + len < 2 ^ w⌝ * Assn.list p xs
  post := fun len args ret => ⨆ (p : ℕ),
    ⌜args = [p, len] ∧ ret = 0⌝ * Assn.free p len

end

public theorem l107ZeroBlock_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107ZeroBlock) :
    Meets w p f ((l107ZeroBlockSpec w).withCost fun len _ => l107ZeroBlockCost len) := by
  sep_enter len with hxs hw1 hpLen
  dsimp only [l107ZeroBlockCost] at *
  sep_for (fun t =>
    ⟨[p_1, len, t], t ≤ len, 14 * (len - t) + 6,
     [Assn.list p_1 (List.replicate t 0 ++ xs.drop t)]⟩)
  · have ht : t < len := by wr_omega
    sep_step
    rw [List.set_append, ite_eq_right (by simp), List.length_replicate, Nat.sub_self,
      ← List.cons_getElem_drop_succ (h := by wr_omega), List.set_cons_zero,
      List.replicate_succ', List.append_assoc]; rfl
  · rw [show xs.drop len = [] from List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
    have hfree : Assn.list p_1 (List.replicate len 0) = Assn.free p_1 len := rfl
    sep_apply hfree
    sep_step

/-! ## 2. `l107CopySlice` -/

@[expose] public section

/-- Copy `src[start .. start + len - 1]` into `Assn.free dst len`. -/
wram_def l107CopySlice (srcP, start, dstP, len) {
  for t in 0 .. len {
    mem[dstP + t] := mem[srcP + (start + t)]
  }
  return 0
}

def l107CopySliceCost (len : ℕ) : ℕ := 30 * len + 15

structure L107CopySliceInput where
  src : List ℕ
  start : ℕ
  len : ℕ

def l107CopySliceSpec (w : ℕ) : Spec L107CopySliceInput where
  pre := fun s args => ⨆ (pSrc : ℕ) (pDst : ℕ),
    ⌜args = [pSrc, s.start, pDst, s.len] ∧ 1 < 2 ^ w ∧
      s.start + s.len ≤ s.src.length ∧
      pSrc + s.src.length < 2 ^ w ∧ pDst + s.len < 2 ^ w⌝ *
    Assn.list pSrc s.src * Assn.free pDst s.len
  post := fun s args ret => ⨆ (pSrc : ℕ) (pDst : ℕ),
    ⌜args = [pSrc, s.start, pDst, s.len] ∧ ret = 0⌝ *
    Assn.list pSrc s.src * Assn.list pDst ((s.src.drop s.start).take s.len)

end

private lemma l107p_ray_extend_zero (p : ℕ) (xs : List ℕ) (rem : ℕ) (hrem : 0 < rem) :
    Assn.list p xs * Assn.free (p + xs.length) rem =
      Assn.list p (xs ++ [0]) * Assn.free (p + xs.length + 1) (rem - 1) := by
  have h1 : rem = 1 + (rem - 1) := by wr_omega
  conv_lhs => rw [h1, Assn.free_add']
  rw [show Assn.free (p + xs.length) 1 = Assn.list (p + xs.length) [0] from rfl,
    ← mul_assoc, ← Assn.list_append]

public theorem l107CopySlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107CopySlice) :
    Meets w p f ((l107CopySliceSpec w).withCost fun s _ => l107CopySliceCost s.len) := by
  sep_enter s with hw1 hle hpSrc hpDst
  rcases s with ⟨src, start, len⟩
  dsimp only [l107CopySliceCost] at *
  have hinit : Assn.free pDst len =
      Assn.list pDst ((src.drop start).take 0) * Assn.free (pDst + 0) (len - 0) := by simp
  sep_apply hinit
  sep_for (fun t =>
    ⟨[pSrc, start, pDst, len, t], t ≤ len, 20 * (len - t) + 6,
     [Assn.list pSrc src, Assn.list pDst ((src.drop start).take t),
      Assn.free (pDst + t) (len - t)]⟩)
  · have ht : t < len := by wr_omega
    have hrem : 0 < len - t := by wr_omega
    have htl : ((src.drop start).take t).length = t := by simp; wr_omega
    have hext := l107p_ray_extend_zero pDst ((src.drop start).take t) (len - t) hrem
    rw [htl] at hext
    sep_apply hext
    sep_step
    rw [List.set_append, ite_eq_right (by wr_omega), htl, Nat.sub_self, List.set_cons_zero,
      List.take_succ_eq_append_getElem (by simp; wr_omega), List.getElem_drop]
  · simp only [Nat.sub_self, Assn.free_zero]
    sep_step

/-! ## 3. `l107FindOneRayEnd` & `l107FindRayEnds` -/

@[expose] public section

/-- Scan radial path `partIdx` inside `cylP` up to `cutVal` for the first vertex in `rimSP`. -/
wram_def l107FindOneRayEnd (cylP, partIdx, cutVal, rimSP) {
  rStart := mem[cylP + (partIdx + 1)]
  ans := cutVal
  found := 0
  lim := cutVal + 1
  for j in 0 .. lim {
    if found == 0 {
      v := mem[cylP + (rStart + j)]
      r := mem[rimSP + v]
      if 0 < r {
        ans := j
        found := 1
      }
    }
  }
  return ans
}

def l107FindOneRayEndCost (cutVal : ℕ) : ℕ := 50 * (cutVal + 1) + 40

structure L107FindOneRayInput where
  cyl : List ℕ
  partIdx : ℕ
  cutVal : ℕ
  rimS : List ℕ
  j0 : ℕ

def l107FindOneRayEndSpec (w : ℕ) : Spec L107FindOneRayInput where
  pre := fun s args => ⨆ (pCyl : ℕ) (pRim : ℕ),
    let rStart := s.cyl.getD (s.partIdx + 1) 0
    ⌜args = [pCyl, s.partIdx, s.cutVal, pRim] ∧ 1 < 2 ^ w ∧
      s.partIdx + 1 < s.cyl.length ∧
      rStart + s.cutVal + 1 ≤ s.cyl.length ∧
      s.j0 ≤ s.cutVal ∧
      (∀ j ≤ s.cutVal, s.cyl.getD (rStart + j) 0 < s.rimS.length) ∧
      s.rimS.getD (s.cyl.getD (rStart + s.j0) 0) 0 ≠ 0 ∧
      (∀ j < s.j0, s.rimS.getD (s.cyl.getD (rStart + j) 0) 0 = 0) ∧
      pCyl + s.cyl.length < 2 ^ w ∧ pRim + s.rimS.length < 2 ^ w⌝ *
    Assn.list pCyl s.cyl * Assn.list pRim s.rimS
  post := fun s args ret => ⨆ (pCyl : ℕ) (pRim : ℕ),
    ⌜args = [pCyl, s.partIdx, s.cutVal, pRim] ∧ ret = s.j0⌝ *
    Assn.list pCyl s.cyl * Assn.list pRim s.rimS

end

public theorem l107FindOneRayEnd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107FindOneRayEnd) :
    Meets w p f ((l107FindOneRayEndSpec w).withCost fun s _ => l107FindOneRayEndCost s.cutVal) := by
  sep_enter s with hw1 hpi hradd hj0 hlt hhit hmin hpCyl hpRim
  rcases s with ⟨cyl, partIdx, cutVal, rimS, j0⟩
  dsimp only [l107FindOneRayEndCost] at *
  sep_step; sep_step; sep_step; sep_step
  sep_for (fun j (st : ℕ × ℕ) =>
    ⟨[pCyl, partIdx, cutVal, pRim, cyl.getD (partIdx + 1) 0,
      if j ≤ j0 then cutVal else j0, if j ≤ j0 then 0 else 1, cutVal + 1, j, st.1, st.2],
     j ≤ cutVal + 1,
     38 * (cutVal + 1 - j) + 12,
     [Assn.list pCyl cyl, Assn.list pRim rimS]⟩) with st
  · have hj : j ≤ cutVal := by wr_omega
    sep_step
    · have hle : j ≤ j0 := by by_contra h; simp [h] at hcond
      have hv_lt := hlt j hj
      rw [List.getD_eq_getElem cyl 0 (by wr_omega)] at hv_lt
      sep_step; (try subst v)
      sep_step
      sep_step
      · have hjeq : j = j0 := by
          by_contra hne
          have hltj : j < j0 := by wr_omega
          have h0 := hmin j hltj
          rw [List.getD_eq_getElem cyl 0 (by wr_omega), List.getD_eq_getElem rimS 0 (by wr_omega)] at h0
          wr_omega
        subst hjeq
        sep_step
        rw [ite_eq_right (by wr_omega : ¬ (j + 1 ≤ j)), ite_eq_right (by wr_omega : ¬ (j + 1 ≤ j))]
        sep_step
      · have hjlt : j < j0 := by
          by_contra hge
          have hjeq : j = j0 := by wr_omega
          subst hjeq
          rw [List.getD_eq_getElem cyl 0 (by wr_omega), List.getD_eq_getElem rimS 0 (by wr_omega)] at hhit
          wr_omega
        rw [ite_eq_left (by wr_omega : j + 1 ≤ j0), ite_eq_left (by wr_omega : j + 1 ≤ j0)]
        sep_step
    · have hgt : ¬ (j ≤ j0) := by intro h; simp [h] at hcond
      rw [ite_eq_right (by wr_omega : ¬ (j + 1 ≤ j0)), ite_eq_right (by wr_omega : ¬ (j + 1 ≤ j0))]
      sep_step
  · rw [ite_eq_right (by wr_omega : ¬ (cutVal + 1 ≤ j0))]
    sep_step

@[expose] public section

/-- Compute `List.ofFn (fun k : Fin (nG o) => d.rayEnd hP hm o k)` at `outP`. -/
wram_def l107FindRayEnds (findOneP : ℕ) (nG, cylP, gapP, cutP, rimSP, outP) {
  c0 := mem[cylP + 1]
  sVal := mem[cylP + c0]
  rayBase := 9 + sVal + sVal
  for k in 0 .. nG {
    g := mem[gapP + k]
    cv := mem[cutP + k]
    re := findOneP(cylP, rayBase + g, cv, rimSP)
    mem[outP + k] := re
    live := 0
  }
  return 0
}

def l107FindRayEndsCost (sumCuts : ℕ) : ℕ := 130 * sumCuts + 60

structure L107FindRayEndsInput where
  D : ℕ → ℕ
  p : ℕ
  n : ℕ
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  s : ℕ
  C : Fin s → Cycle
  hN : T.IsNest hR C
  hs : 0 < s
  K : ℕ
  P : Fin K → Path
  hP : T.IsRays hR arcChoice hN hs P
  c : ℕ
  κ : BandKind
  r : ℕ
  blk : Fin (κ.blocks * r) → Fin K
  L : List Path
  Gd : List Path
  gpairs : List (ℕ × ℕ)
  nG : Fin κ.openings → ℕ
  gap : (o : Fin κ.openings) → Fin (nG o) → Fin K
  d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap
  m : ℕ
  hm : m ≤ 3 * n
  o : Fin κ.openings
  rimS : List ℕ

def l107FindRayEndsSpec (w : ℕ) : Spec L107FindRayEndsInput where
  pre := fun x args =>
    let cyl := encodeCylinder x.T x.hR x.arcChoice x.hN x.P
    let gapL := List.ofFn fun k : Fin (x.nG x.o) => (x.gap x.o k).1
    let cutL := List.ofFn fun k : Fin (x.nG x.o) => x.d.cut x.o k
    ⨆ (pCyl : ℕ) (pGap : ℕ) (pCut : ℕ) (pRim : ℕ) (pOut : ℕ),
      ⌜args = [x.nG x.o, pCyl, pGap, pCut, pRim, pOut] ∧ 4 < 2 ^ w ∧
        L107RimMaskValid x.S.graph.n (x.d.rimS x.m x.o) x.rimS ∧
        pCyl + cyl.length < 2 ^ w ∧ pGap + x.nG x.o < 2 ^ w ∧
        pCut + x.nG x.o < 2 ^ w ∧ pRim + x.S.graph.n < 2 ^ w ∧ pOut + x.nG x.o < 2 ^ w⌝ *
      Assn.list pCyl cyl * Assn.list pGap gapL * Assn.list pCut cutL *
      Assn.list pRim x.rimS * Assn.free pOut (x.nG x.o)
  post := fun x args ret =>
    let cyl := encodeCylinder x.T x.hR x.arcChoice x.hN x.P
    let gapL := List.ofFn fun k : Fin (x.nG x.o) => (x.gap x.o k).1
    let cutL := List.ofFn fun k : Fin (x.nG x.o) => x.d.cut x.o k
    let rayEnds := List.ofFn fun k : Fin (x.nG x.o) => x.d.rayEnd x.hP x.hm x.o k
    ⨆ (pCyl : ℕ) (pGap : ℕ) (pCut : ℕ) (pRim : ℕ) (pOut : ℕ),
      ⌜args = [x.nG x.o, pCyl, pGap, pCut, pRim, pOut] ∧ ret = 0⌝ *
      Assn.list pCyl cyl * Assn.list pGap gapL * Assn.list pCut cutL *
      Assn.list pRim x.rimS * Assn.list pOut rayEnds

end

set_option maxHeartbeats 400000 in
public theorem l107FindRayEnds_meets {w : ℕ} {p : Program} {f findOneP : ℕ}
    (hp : p.procs[f]? = some (l107FindRayEnds findOneP))
    (hOne : Meets w p findOneP ((l107FindOneRayEndSpec w).withCost fun s _ =>
      l107FindOneRayEndCost s.cutVal)) :
    Meets w p f ((l107FindRayEndsSpec w).withCost fun x _ =>
      l107FindRayEndsCost (∑ k : Fin (x.nG x.o), (x.d.cut x.o k + 1))) := by
  sep_enter x with hw4 hrim hpCyl hpGap hpCut hpRim hpOut
  rcases x with ⟨D, p_, n, S, R, T, hR, arcChoice, s_, C, hN, hs, K, P, hP, c, κ, r, blk, L, Gd,
    gpairs, nG, gap, d, m, hm, o, rimS⟩
  dsimp only [l107FindRayEndsCost] at *
  let parts := cylParts T hR arcChoice hN P
  let cyl := encParts parts
  have hcyl_eq : encodeCylinder T hR arcChoice hN P = cyl := rfl
  rw [hcyl_eq] at hpCyl ⊢
  have hplen : parts.length = 9 + 3 * s_ + 2 * K + R.cells.length :=
    cylParts_length T hR arcChoice hN P
  have hcyl_ge : parts.length + 2 ≤ cyl.length := by
    dsimp only [cyl]; rw [encParts_length]; wr_omega
  have h0lt : 0 < parts.length := by wr_omega
  have hc0_g : cyl[1]'(by wr_omega) = partStart parts 0 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact encParts_getD_start parts (i := 0) (by wr_omega)
  have hpart0 : parts.getD 0 [] = [s_, K, R.cells.length] := cylParts_getD_counts T hR arcChoice hN P
  have hadd0 : partStart parts 0 + 3 ≤ cyl.length := by
    have h := partStart_add_le parts h0lt; rwa [hpart0] at h
  have hs0_g : cyl[partStart parts 0]'(by wr_omega) = s_ := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
    have h := encParts_getD_part parts h0lt (j := 0) (by rw [hpart0]; simp)
    rw [Nat.add_zero, hpart0] at h; exact h
  have hrb_lt : 9 + s_ + s_ < 2 ^ w := by wr_omega
  sep_step; (try subst c0); rw [hc0_g]
  sep_step; (try subst sVal); rw [hs0_g]
  sep_step; (try subst rayBase)
  let gapL := List.ofFn fun k : Fin (nG o) => (gap o k).1
  let cutL := List.ofFn fun k : Fin (nG o) => d.cut o k
  let rayEnds := List.ofFn fun k : Fin (nG o) => d.rayEnd hP hm o k
  have hgapL : gapL.length = nG o := by simp [gapL]
  have hcutL : cutL.length = nG o := by simp [cutL]
  have hnG_le : nG o ≤ ∑ k : Fin (nG o), (d.cut o k + 1) := by
    calc nG o = ∑ _k : Fin (nG o), 1 := by simp
      _ ≤ ∑ k : Fin (nG o), (d.cut o k + 1) := Finset.sum_le_sum fun _ _ => by wr_omega
  let remSum : ℕ → ℕ := fun k => ((cutL.drop k).map (· + 1)).sum
  have hrem0 : remSum 0 = ∑ k : Fin (nG o), (d.cut o k + 1) := by
    dsimp only [remSum, cutL]; rw [List.drop_zero, List.map_ofFn, List.sum_ofFn]; rfl
  have hinit : Assn.free pOut (nG o) =
      Assn.list pOut (rayEnds.take 0) * Assn.free (pOut + 0) (nG o - 0) := by simp
  sep_apply hinit
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[nG o, pCyl, pGap, pCut, pRim, pOut, partStart parts 0, s_, 9 + s_ + s_, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2],
     k ≤ nG o,
     120 * remSum k + 25,
     [Assn.list pCyl cyl, Assn.list pGap gapL, Assn.list pCut cutL, Assn.list pRim rimS,
      Assn.list pOut (rayEnds.take k), Assn.free (pOut + k) (nG o - k)]⟩) with st
  · have hk : k < nG o := by wr_omega
    let fk : Fin (nG o) := ⟨k, hk⟩
    have hgap_g : gapL[k]'(by simp [gapL, hk]) = (gap o fk).1 := by
      simp [gapL, fk]
    have hcut_g : cutL[k]'(by simp [cutL, hk]) = d.cut o fk := by
      simp [cutL, fk]
    have hrem_step : remSum k = (d.cut o fk + 1) + remSum (k + 1) := by
      dsimp only [remSum]
      rw [List.drop_eq_getElem_cons (by simp [cutL, hk]), List.map_cons, List.sum_cons]
      simp [cutL, fk]
    have hpart_lt : 9 + 2 * s_ + (gap o fk).1 < parts.length := by
      have := (gap o fk).2; wr_omega
    have hpi_eq : 9 + s_ + s_ + (gap o fk).1 = 9 + 2 * s_ + (gap o fk).1 := by wr_omega
    have hrStart : cyl.getD (9 + 2 * s_ + (gap o fk).1 + 1) 0 =
        partStart parts (9 + 2 * s_ + (gap o fk).1) :=
      encParts_getD_start parts (by wr_omega)
    have hpartV : parts.getD (9 + 2 * s_ + (gap o fk).1) [] = (P (gap o fk)).verts :=
      cylParts_getD_rayVerts T hR arcChoice hN P (gap o fk)
    have hcut_lt : d.cut o fk < (P (gap o fk)).verts.length := (d.join_lt_cut o fk).2
    have hadd_r : partStart parts (9 + 2 * s_ + (gap o fk).1) + (P (gap o fk)).verts.length ≤ cyl.length := by
      have h := partStart_add_le parts hpart_lt; rwa [hpartV] at h
    have hget_ray : ∀ j ≤ d.cut o fk,
        cyl.getD (partStart parts (9 + 2 * s_ + (gap o fk).1) + j) 0 =
          (P (gap o fk)).verts.getD j 0 := by
      intro j hj
      have h := encParts_getD_part parts hpart_lt (j := j) (by rw [hpartV]; wr_omega)
      rwa [hpartV] at h
    have hverts_lt : ∀ j ≤ d.cut o fk,
        cyl.getD (partStart parts (9 + 2 * s_ + (gap o fk).1) + j) 0 < rimS.length := by
      intro j hj
      rw [hget_ray j hj, hrim.1, List.getD_eq_getElem _ _ (by wr_omega)]
      exact l107p_ray_vert_lt_of_isRays hP (gap o fk) (by wr_omega)
    obtain ⟨hj0_le, hj0_in, hj0_min⟩ := d.rayEnd_spec hP hm o fk
    have hhit : rimS.getD (cyl.getD (partStart parts (9 + 2 * s_ + (gap o fk).1) + d.rayEnd hP hm o fk) 0) 0 ≠ 0 := by
      have hv_lt := hverts_lt _ hj0_le
      rw [hrim.1] at hv_lt
      rw [hget_ray _ hj0_le] at hv_lt ⊢
      have h1 := (hrim.2.2 _ hv_lt).mpr hj0_in
      wr_omega
    have hmin : ∀ j < d.rayEnd hP hm o fk,
        rimS.getD (cyl.getD (partStart parts (9 + 2 * s_ + (gap o fk).1) + j) 0) 0 = 0 := by
      intro j hj
      have hv_lt := hverts_lt j (by wr_omega)
      rw [hrim.1] at hv_lt
      rw [hget_ray j (by wr_omega)] at hv_lt ⊢
      rcases hrim.2.1 _ hv_lt with h0 | h1
      · exact h0
      · exact absurd ((hrim.2.2 _ hv_lt).mp h1) (hj0_min j hj)
    have htakeL : (rayEnds.take k).length = k := by simp [rayEnds]; wr_omega
    sep_step; (try subst g); rw [hgap_g]
    sep_step; (try subst cv); rw [hcut_g]
    have hrimL : rimS.length = S.graph.n := hrim.1
    sep_step from (⟨cyl, 9 + s_ + s_ + (gap o fk).1, d.cut o fk, rimS, d.rayEnd hP hm o fk⟩ : L107FindOneRayInput)
    all_goals first
      | (rw [hpi_eq, hrStart]; wr_omega)
      | (intro j hj; rw [hpi_eq, hrStart]; exact hverts_lt j hj)
      | (rw [hpi_eq, hrStart]; exact hhit)
      | (intro j hj; rw [hpi_eq, hrStart]; exact hmin j hj)
      | wr_omega
      | skip
    have hext := l107p_ray_extend_zero pOut (rayEnds.take k) (nG o - k) (by wr_omega)
    rw [htakeL] at hext
    sep_apply hext
    sep_step
    have hset : (rayEnds.take k ++ [0]).set k (d.rayEnd hP hm o fk) = rayEnds.take (k + 1) := by
      rw [List.set_append, ite_eq_right (by wr_omega), htakeL, Nat.sub_self, List.set_cons_zero,
        List.take_succ_eq_append_getElem (by simp [rayEnds, hk])]; simp [rayEnds, fk]
    rw [hset, show pOut + k + 1 = pOut + (k + 1) by wr_omega, show nG o - k - 1 = nG o - (k + 1) by wr_omega]
    dsimp only [l107FindOneRayEndCost]
    sep_step
  · rw [show rayEnds.take (nG o) = rayEnds from List.take_of_length_le (by simp [rayEnds])]
    simp only [Nat.sub_self, Assn.free_zero]
    sep_step


end MinorDecomp
