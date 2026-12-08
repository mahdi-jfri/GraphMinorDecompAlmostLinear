/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordTab
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: the restriction cycle, turned and aligned

The restriction of a band program traces cycle `g` of its cylinder as a cycle `Γ_raw` of flags of
the map (`"bandTraceCycle"`). It then needs four things (`letterCrossCropDet`): the side of each
flag (`lcSideMaskDet`), the vertices `Ω_raw` of the cycle with their mask, the cycle turned so that
the three radial paths of the orientation test meet it in order (`reverseCycle` when they do not),
and the turned cycle aligned to the inner side (`alignCycleBySideDet`) with its vertices `Ω_g`.

The side scan `"bc.peelMapScan"` gives the sides as a list with a property; `lcSideMaskDet_of_scan`
says this list is `lcSideMaskDet`. The mask of `Ω_raw` is `lcSetSlice` on a zero list
(`lcSetFold_markListMask`). This file adds the rest.

1. `lcFlagLabels` writes the vertex `M.labN z - 1` of each flag `z` of a cycle.
2. `lcDirCycle` writes the cycle, or its reverse.
3. `lcOrientAlign` runs the orientation test on `Ω_raw` (with `"bc.findIdx"` and
   `"bc.rotateCopy"`), turns the cycle when the test fails (`lcDirCycle`), aligns it
   (`"bc.alignCycleBySide"`) and writes its vertices (`lcFlagLabels`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## The side mask, the vertex mask and the aligned cycle -/

/-- The sides from the side scan are `lcSideMaskDet`: both are `0/1` lists of length `M.F` with
`1` exactly at the flags on the side of `f`. -/
theorem lcSideMaskDet_of_scan {M : Map} {C : List (Fin M.F)} {f : Fin M.F} {side : List ℕ}
    (hL : side.length = M.F)
    (hiff : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f z)
    (h01 : ∀ z < M.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1) :
    side = lcSideMaskDet M C f := by
  apply List.ext_getElem (by simp [lcSideMaskDet, hL])
  intro i h1 h2
  have hi : i < M.F := by wr_omega
  have hg := List.getD_eq_getElem side 0 h1
  simp only [lcSideMaskDet, List.getElem_ofFn]
  split_ifs with h
  · rw [← hg]; exact (hiff ⟨i, hi⟩).mpr h
  · rw [← hg]
    rcases h01 i hi with h0 | h0
    · exact h0
    · exact absurd ((hiff ⟨i, hi⟩).mp h0) h

theorem alignCycleBySide_eq_det (M : Map) (C : List (Fin M.F)) (side : List ℕ) :
    alignCycleBySide M C side = alignCycleBySideDet M C side := by
  simp [alignCycleBySide, alignCycleBySideDet]

private theorem markListMask_snoc {N : ℕ} (A : List ℕ) (v : ℕ) :
    (if v < (markListMask N A).length then (markListMask N A).set v 1 else markListMask N A) =
      markListMask N (A ++ [v]) := by
  apply List.ext_getElem (by split_ifs <;> simp [markListMask])
  intro i h1 h2
  have hi : i < N := by simpa [markListMask] using h2
  split_ifs with hv
  · rw [List.getElem_set]
    simp only [markListMask, List.getElem_map, List.getElem_range, List.mem_append,
      List.mem_singleton]
    split_ifs <;> simp_all
  · simp only [markListMask, List.getElem_map, List.getElem_range, List.mem_append,
      List.mem_singleton]
    have : i ≠ v := by simp [markListMask] at hv; wr_omega
    simp [this]

/-- Writing `1` at each entry of `ls` in a zero list gives the mask of `ls`. -/
theorem lcSetFold_markListMask (N : ℕ) (ls : List ℕ) :
    lcSetFold ls 1 (List.replicate N 0) = markListMask N ls := by
  have key : ∀ A : List ℕ, lcSetFold ls 1 (markListMask N A) = markListMask N (A ++ ls) := by
    induction ls with
    | nil => intro A; simp [lcSetFold]
    | cons v ls ih =>
      intro A
      simp only [lcSetFold, List.foldl_cons] at ih ⊢
      rw [markListMask_snoc, ih, List.append_assoc, List.singleton_append]
  have h0 : List.replicate N 0 = markListMask N [] := by
    apply List.ext_getElem (by simp [markListMask])
    intro i h1 h2
    simp [markListMask]
  rw [h0, key, List.nil_append]

/-- A list is the table of its entries. -/
theorem glue_tab_getD (l : List ℕ) : tab l.length (fun i => l.getD i 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [surf_getElem_tab, List.getD_eq_getElem _ _ h2]

end

/-! ## 1. `lcFlagLabels`: the vertices of a cycle -/

@[expose] public section

/-- Write `labN z - 1` for each of the `len` flags `z` at `pC`, from the label codes at `pLb`. -/
wram_def lcFlagLabels (pLb, pC, len, pOut) {
  for i in 0 .. len {
    z := mem[pC + i]
    c := mem[pLb + z]
    mem[pOut + i] := c - 1
  }
  return 0
}

/-- The input is the map `M`, the room `cap` of its label table, and the cycle `C`. -/
def lcFlagLabelsSpec (w : ℕ) : Spec (Σ M : NodeMap, ℕ × List (Fin M.F)) where
  pre := fun ⟨M, cap, C⟩ args =>
    ⨆ (pLb : ℕ) (pC : ℕ) (pOut : ℕ),
      ⌜args = [pLb, pC, C.length, pOut] ∧ M.F ≤ cap ∧ pLb + cap < 2 ^ w ∧
        pC + C.length < 2 ^ w ∧ pOut + C.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pLb (tab cap M.labN) * Assn.list pC (C.map Fin.val) * Assn.free pOut C.length
  post := fun ⟨M, cap, C⟩ args ret =>
    ⨆ (pLb : ℕ) (pC : ℕ) (pOut : ℕ),
      ⌜args = [pLb, pC, C.length, pOut] ∧ ret = 0⌝ *
      Assn.list pLb (tab cap M.labN) * Assn.list pC (C.map Fin.val) *
      Assn.list pOut (C.map fun z => M.labN z.1 - 1)

/-- Cost of `lcFlagLabels`: `O(|C| + 1)`. -/
def lcFlagLabelsCost (len : ℕ) : ℕ := 40 * len + 20

end

public theorem lcFlagLabels_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcFlagLabels) :
    Meets w p fn ((lcFlagLabelsSpec w).withCost fun x _ => lcFlagLabelsCost x.2.2.length) := by
  sep_enter ⟨M, cap, C⟩ with hcap hpL hpC hpO hw
  dsimp only [lcFlagLabelsCost]
  wr_set L := C.map fun z => M.labN z.1 - 1 with hL
  have hLl : L.length = C.length := by simp [L]
  let g : ℕ → ℕ := fun i => L.getD i 0
  sep_apply (show Assn.free pOut C.length = Assn.list pOut (glueTabPref C.length 0 g) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pLb, pC, C.length, pOut, i, st.1, st.2], i ≤ C.length, 30 * (C.length - i) + 2,
     [Assn.list pLb (tab cap M.labN), Assn.list pC (C.map Fin.val),
      Assn.list pOut (glueTabPref C.length i g)]⟩)
    with ⟨z0, c0⟩
  · have hi : i < C.length := by wr_omega
    have hzF : C[i].1 < M.F := C[i].2
    sep_step
    have hz' : z = C[i].1 := by rw [hz, List.getElem_map]
    subst hz'
    sep_step
    have hc' : c = M.labN C[i].1 := by rw [hc, surf_getElem_tab]
    subst hc'
    have hset := glueTabPref_set_of g hi (v := M.labN C[i].1 - 1)
      (by show _ = L.getD i 0; rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [L])
    sep_step
  · rw [glueTabPref_self, show C.length = L.length from hLl.symm, glue_tab_getD]
    sep_run


/-! ## 2. `lcDirCycle`: the cycle or its reverse -/

theorem mapT0Table_getElem' (M : Map) (z : Fin M.F) (h : z.1 < (mapT0Table M).length) :
    (mapT0Table M)[z.1] = (M.t0 z).1 := by
  simp [mapT0Table]

theorem mapT2Table_getElem' (M : Map) (z : Fin M.F) (h : z.1 < (mapT2Table M).length) :
    (mapT2Table M)[z.1] = (M.t2 z).1 := by
  simp [mapT2Table]

@[expose] public section

/-- Write the `len` flags at `pC` to `pOut` when `rev = 0`, and their reverse cycle
(`Map.reverseCycle`, from the tables at `pT0` and `pT2`) if not. -/
wram_def lcDirCycle (pT0, pT2, pC, len, rev, pOut) {
  for i in 0 .. len {
    if rev == 0 {
      z := mem[pC + i]
      mem[pOut + i] := z
    } else {
      j := len - 1 - i
      z := mem[pC + j]
      a := mem[pT0 + z]
      b := mem[pT2 + a]
      mem[pOut + i] := b
    }
  }
  return 0
}

/-- The input is the map `M`, the cycle `C` and the flag `rev`. -/
def lcDirCycleSpec (w : ℕ) : Spec (Σ M : Map, List (Fin M.F) × ℕ) where
  pre := fun ⟨M, C, rev⟩ args =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pC : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT2, pC, C.length, rev, pOut] ∧ pT0 + M.F < 2 ^ w ∧ pT2 + M.F < 2 ^ w ∧
        pC + C.length < 2 ^ w ∧ pOut + C.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M) * Assn.list pT2 (mapT2Table M) *
      Assn.list pC (C.map Fin.val) * Assn.free pOut C.length
  post := fun ⟨M, C, rev⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pC : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT2, pC, C.length, rev, pOut] ∧ ret = 0⌝ *
      Assn.list pT0 (mapT0Table M) * Assn.list pT2 (mapT2Table M) *
      Assn.list pC (C.map Fin.val) *
      Assn.list pOut ((if rev = 0 then C else M.reverseCycle C).map Fin.val)

/-- Cost of `lcDirCycle`: `O(|C| + 1)`. -/
def lcDirCycleCost (len : ℕ) : ℕ := 50 * len + 20

end

public theorem lcDirCycle_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcDirCycle) :
    Meets w p fn ((lcDirCycleSpec w).withCost fun x _ => lcDirCycleCost x.2.1.length) := by
  sep_enter ⟨M, C, rev⟩ with hp0 hp2 hpC hpO hw
  dsimp only [lcDirCycleCost]
  wr_set L := (if rev = 0 then C else M.reverseCycle C).map Fin.val with hL
  have hLl : L.length = C.length := by
    simp only [L, List.length_map]; split_ifs <;> simp [Map.reverseCycle]
  have hl0 : (mapT0Table M).length = M.F := mapT0Table_length M
  have hl2 : (mapT2Table M).length = M.F := mapT2Table_length M
  let g : ℕ → ℕ := fun i => L.getD i 0
  sep_apply (show Assn.free pOut C.length = Assn.list pOut (glueTabPref C.length 0 g) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT2, pC, C.length, rev, pOut, i, st.1, st.2.1, st.2.2.1, st.2.2.2],
     i ≤ C.length, 40 * (C.length - i) + 2,
     [Assn.list pT0 (mapT0Table M), Assn.list pT2 (mapT2Table M), Assn.list pC (C.map Fin.val),
      Assn.list pOut (glueTabPref C.length i g)]⟩)
    with ⟨z0, j0, a0, b0⟩
  · have hi : i < C.length := by wr_omega
    have hri : C.length - 1 - i < C.length := by wr_omega
    sep_step
    · sep_step
      have hz' : z = C[i].1 := by rw [hz, List.getElem_map]
      subst hz'
      have hset := glueTabPref_set_of g hi (v := C[i].1)
        (by show _ = L.getD i 0; rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [L, hcond])
      sep_step
    · sep_step
      sep_step
      subst hj
      have hz' : z = (C[C.length - 1 - i]'hri).1 := by rw [hz, List.getElem_map]
      subst hz'
      sep_step
      have ha' : a = (M.t0 (C[C.length - 1 - i]'hri)).1 := by rw [ha, mapT0Table_getElem']
      subst ha'
      sep_step
      have hb' : b = (M.t2 (M.t0 (C[C.length - 1 - i]'hri))).1 := by rw [hb, mapT2Table_getElem']
      subst hb'
      have hset := glueTabPref_set_of g hi (v := (M.t2 (M.t0 (C[C.length - 1 - i]'hri))).1)
        (by
          show _ = L.getD i 0
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          simp [L, hcond, Map.reverseCycle, List.getElem_reverse])
      sep_step
  · rw [glueTabPref_self, show C.length = L.length from hLl.symm, glue_tab_getD]
    sep_run


/-! ## 3. `lcOrientAlign`: the test, the turn, the alignment and the vertices -/

@[expose] public section

/-- The cycle `C`, turned when the orientation test fails: in the vertices `Ω` of `C` rotated to
start at `x0`, the vertex `xL` must come before `yF` (`letterCrossCropDet`). -/
def lcOrientDir (M : NodeMap) (C : List (Fin M.F)) (Ω : List ℕ) (x0 xL yF : ℕ) :
    List (Fin M.F) :=
  if (Ω.rotate (Ω.idxOf x0)).idxOf xL < (Ω.rotate (Ω.idxOf x0)).idxOf yF then C
  else M.toMap.reverseCycle C

/-- Run the orientation test on the `nOm` vertices at `pOm` (with the rotated copy at `pRot`),
write the cycle at `pC`, turned when the test fails, to `pD`, its alignment by the sides at
`pSide` to `pG`, and the vertices of the aligned cycle to `pOmG`. -/
wram_def lcOrientAlign (findIdx rotCopy dirCycle align labels : ℕ)
    (pT0, pT2, pLb, pC, len, pOm, nOm, x0, xL, yF, pSide, pRot, pD, pG, pOmG) {
  a := findIdx(pOm, nOm, x0)
  r := rotCopy(pOm, nOm, a, pRot)
  i1 := findIdx(pRot, nOm, xL)
  i2 := findIdx(pRot, nOm, yF)
  d := i2 - i1
  rev := 1 - d
  r := dirCycle(pT0, pT2, pC, len, rev, pD)
  r := align(pT2, pD, len, pSide, pG)
  r := labels(pLb, pG, len, pOmG)
  return 0
}

/-- Input of `lcOrientAlign`: the map with the room of its label table, the cycle, the vertices
of the test, the sides, and the three vertices of the test. -/
structure OrientAlignInput where
  M : NodeMap
  cap : ℕ
  C : List (Fin M.F)
  Ω : List ℕ
  side : List ℕ
  x0 : ℕ
  xL : ℕ
  yF : ℕ

/-- The post owns the turned cycle `lcOrientDir`, its alignment `alignCycleBySideDet` by the
sides, and the vertices of the aligned cycle. -/
def lcOrientAlignSpec (w : ℕ) : Spec OrientAlignInput where
  pre := fun x args =>
    let F := x.M.F
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pC : ℕ) (pOm : ℕ) (pSide : ℕ) (pRot : ℕ) (pD : ℕ)
      (pG : ℕ) (pOmG : ℕ),
      ⌜args = [pT0, pT2, pLb, pC, x.C.length, pOm, x.Ω.length, x.x0, x.xL, x.yF, pSide, pRot,
          pD, pG, pOmG] ∧
        x.side.length = F ∧ F ≤ x.cap ∧ pT0 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧
        pLb + x.cap < 2 ^ w ∧ pC + x.C.length < 2 ^ w ∧ pOm + x.Ω.length < 2 ^ w ∧
        pSide + F < 2 ^ w ∧ pRot + x.Ω.length < 2 ^ w ∧ pD + x.C.length < 2 ^ w ∧
        pG + x.C.length < 2 ^ w ∧ pOmG + x.C.length < 2 ^ w ∧ 2 * x.Ω.length < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT2 (mapT2Table x.M.toMap) *
      Assn.list pLb (tab x.cap x.M.labN) * Assn.list pC (x.C.map Fin.val) * Assn.list pOm x.Ω *
      Assn.list pSide x.side * Assn.free pRot x.Ω.length * Assn.free pD x.C.length *
      Assn.free pG x.C.length * Assn.free pOmG x.C.length
  post := fun x args ret =>
    let Cd := lcOrientDir x.M x.C x.Ω x.x0 x.xL x.yF
    let Γg : List (Fin x.M.F) := alignCycleBySideDet x.M.toMap Cd x.side
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pC : ℕ) (pOm : ℕ) (pSide : ℕ) (pRot : ℕ) (pD : ℕ)
      (pG : ℕ) (pOmG : ℕ),
      ⌜args = [pT0, pT2, pLb, pC, x.C.length, pOm, x.Ω.length, x.x0, x.xL, x.yF, pSide, pRot,
          pD, pG, pOmG] ∧ ret = 0⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT2 (mapT2Table x.M.toMap) *
      Assn.list pLb (tab x.cap x.M.labN) * Assn.list pC (x.C.map Fin.val) * Assn.list pOm x.Ω *
      Assn.list pSide x.side * Assn.list pRot (x.Ω.rotate (x.Ω.idxOf x.x0)) *
      Assn.list pD (Cd.map Fin.val) * Assn.list pG (Γg.map Fin.val) *
      Assn.list pOmG (Γg.map fun z => x.M.labN z.1 - 1)

/-- Cost of `lcOrientAlign`: `O(|Ω| + |C| + 1)`. -/
def lcOrientAlignCost (nOm len : ℕ) : ℕ := 500 * nOm + 160 * len + 300

end

public theorem lcOrientAlign_meets {w : ℕ} {p : Program}
    {fn findIdx rotCopy dirCycle align labels : ℕ}
    (hp : p.procs[fn]? = some (lcOrientAlign findIdx rotCopy dirCycle align labels))
    (hfi : Meets w p findIdx ((cropFindIdxSpec w).withCost fun x _ =>
      cropFindIdxCost x.1.length))
    (hrc : Meets w p rotCopy ((cropRotateCopySpec w).withCost fun x _ =>
      cropRotateCopyCost x.1.length))
    (hdc : Meets w p dirCycle ((lcDirCycleSpec w).withCost fun x _ =>
      lcDirCycleCost x.2.1.length))
    (hal : Meets w p align ((alignCycleBySideSpec w).withCost fun x _ =>
      alignCycleBySideCost x.2.1.length))
    (hlb : Meets w p labels ((lcFlagLabelsSpec w).withCost fun x _ =>
      lcFlagLabelsCost x.2.2.length)) :
    Meets w p fn ((lcOrientAlignSpec w).withCost fun x _ =>
      lcOrientAlignCost x.Ω.length x.C.length) := by
  sep_enter x with hsL hcap hp0 hp2 hpL hpC hpOm hpS hpR hpD hpG hpOG hw2 hw
  rcases x with ⟨M, cap, C, Ω, side, x0, xL, yF⟩
  dsimp only at *
  dsimp only [lcOrientAlignCost, cropFindIdxCost, cropRotateCopyCost, lcDirCycleCost,
    alignCycleBySideCost, lcFlagLabelsCost]
  have hl0 : (mapT0Table M.toMap).length = M.F := mapT0Table_length M.toMap
  have hl2 : (mapT2Table M.toMap).length = M.F := mapT2Table_length M.toMap
  have hidx : Ω.idxOf x0 ≤ Ω.length := List.idxOf_le_length
  have hrl : (Ω.rotate (Ω.idxOf x0)).length = Ω.length := List.length_rotate ..
  sep_step from (Ω, x0)
  sep_step from (Ω, Ω.idxOf x0)
  sep_step from (Ω.rotate (Ω.idxOf x0), xL)
  sep_step from (Ω.rotate (Ω.idxOf x0), yF)
  sep_step
  sep_step
  have hCd : (if rev = 0 then C else M.toMap.reverseCycle C) = lcOrientDir M C Ω x0 xL yF := by
    rw [hrev, hi1, hi2]
    unfold lcOrientDir
    split_ifs <;> first | rfl | (exfalso; wr_omega)
  have hCdL : (lcOrientDir M C Ω x0 xL yF).length = C.length := by
    unfold lcOrientDir; split_ifs <;> simp [Map.reverseCycle]
  sep_step from (⟨M.toMap, C, rev⟩ : Σ M : Map, List (Fin M.F) × ℕ)
  rw [hCd]
  sep_step from (⟨M.toMap, lcOrientDir M C Ω x0 xL yF, side⟩ :
    Σ M : Map, List (Fin M.F) × List ℕ)
  rw [alignCycleBySide_eq_det]
  have hGL : (alignCycleBySideDet M.toMap (lcOrientDir M C Ω x0 xL yF) side).length =
      C.length := by simp [alignCycleBySideDet, hCdL]
  sep_step from (⟨M, cap, alignCycleBySideDet M.toMap (lcOrientDir M C Ω x0 xL yF) side⟩ :
    Σ M : NodeMap, ℕ × List (Fin M.F))
  sep_run
  simp only [cropFindIdxCost, cropRotateCopyCost, lcDirCycleCost, alignCycleBySideCost,
    lcFlagLabelsCost, hrl, hCdL, hGL]
  wr_omega

end MinorDecomp
