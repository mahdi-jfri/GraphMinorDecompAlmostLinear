/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereTopFactsA
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresDefs
import MinorDecomp.Wall.Lemma131PeelMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Top-Level Levels, WriteDesc & Fits Bridges (`BandAlgoLetterCrossRunSphereTopFactsB`)

Completes the pure mathematical bridges for Stage (d) (`lcRunSphere`):
1. **Call 21 (`lcRunSphereLevels`)**:
   - `lcRunSph_levels_out_eq`: identifies `allD`, `allGam`, `allInV`, `allInE`, `allCoreE`,
     `coreVAt (L - 1)`, `coreEAt (L - 1)` of `lcRunSphLevelsIn` with `letterCrossSphereDet`,
     and proves `8 * L * S` / `L * nG` / `L * mG` total size bounds.
   - `lcRunSph_levels_pre`: proves `LcRunSphereLevelsPre w`.
2. **Descriptor write (`lcRunSphereWriteDesc`) and `LcRunSpherePtrs.Fits`**:
   - `lcRunSph_desc_pre`: proves all pure preconditions of `lcRunSphereWriteDescSpec w`.
   - `lcRunSph_desc_eq`: proves `u.pref40 ++ u.tail35 = lcRunSphereDesc idx st ptSp`.
   - `lcRunSph_ptrs_fits`: proves `(lcRunSphereBuildPtrs hp idx.n nG mG S).Fits idx st w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Helper Lemmas on Masks, Mid-Paths, Glued Cycles, and Pointer Arithmetic -/

section MasksExtract

attribute [local irreducible] lcBuildChordPiece letterPasteRingDet lcSideMaskDet
  bandInsideVertMaskDet bandInsideEdgeMaskDet bandCoreEdgeMaskDet bandCoreVertMaskDet
  lcOnCycleMaskDet lcRunRing4B4 lcCrossRing4Corners lcCrossRing4Edges lcCycleArcAvoiding
  lcMidPath gluePathsToCycle traceCycleDet lcNodeMaskDet lcEdgeCellTabDet lcRefineChordTabDet
  lcFlagsFin letterRing4SkelDet lcPasteNDet tracePathDet markListMask bandCutDet lastIdxInMask
  lcFindFaceRot lcSlice lcIsNodeFn lcEdgeCellFn spliceCycleDet

private theorem letterCrossSphereDet_masks (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    let sp := letterCrossSphereDet idx cr rc2 rf
    let G := idx.S.graph
    let mkSide (Γ_raw : List ℕ) :=
      if h : sp.fOpen < sp.A_sph.F then
        lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩
      else []
    let sides := sp.Γ.map mkSide
    sp.insideV = (List.range (3 * idx.n + 2)).map (fun i =>
      bandInsideVertMaskDet G.n sp.A_sph (sides.getD i []) sp.sphCells sp.sphFaceAs (sp.D.getD i ⟨[], []⟩)) ∧
    sp.insideE = (List.range (3 * idx.n + 2)).map (fun i =>
      bandInsideEdgeMaskDet G.m (sides.getD i []) sp.sphCells sp.sphFaceAs (sp.D.getD i ⟨[], []⟩)) ∧
    sp.coreE = (List.range (3 * idx.n + 2)).map (fun i =>
      bandCoreEdgeMaskDet G.m (sides.getD i []) sp.sphCells sp.sphFaceAs) ∧
    sp.coreVTop = bandCoreVertMaskDet G.n sp.A_sph (sides.getD (3 * idx.n + 1) [])
      (lcOnCycleMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])))
      sp.sphCells sp.sphFaceAs ∧
    sp.coreETop = sp.coreE.getD (3 * idx.n + 1) [] := by
  dsimp only [letterCrossSphereDet]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end MasksExtract

private lemma cycleMarkArray_eq_lcOnCycleMaskDet {M : Map} (hM : M.IsClosed)
    (C : List (Fin M.F)) :
    cycleMarkArray M C = lcOnCycleMaskDet M C := by
  obtain ⟨hLen, hSpec⟩ := cycleMarkArray_spec hM C
  apply List.ext_getElem
  · rw [hLen]; simp [lcOnCycleMaskDet]
  · intro i hi1 hi2
    have hiF : i < M.F := by wr_omega
    have hgi : (cycleMarkArray M C)[i]'hi1 = (cycleMarkArray M C).getD i 0 :=
      (List.getD_eq_getElem _ _ hi1).symm
    obtain ⟨hiff, h01⟩ := hSpec ⟨i, hiF⟩
    rw [hgi]
    simp only [lcOnCycleMaskDet, List.getElem_ofFn]
    by_cases hon : M.OnCycle C ⟨i, hiF⟩
    · simp only [hon, ↓reduceIte]
      have hne : (cycleMarkArray M C).getD i 0 ≠ 0 := hiff.mpr hon
      rcases h01 with h0 | h1
      · exact absurd h0 hne
      · exact h1
    · simp only [hon, ↓reduceIte]
      rcases h01 with h0 | h1
      · exact h0
      · exact absurd (hiff.mp (by rw [h1]; wr_omega)) hon

private lemma lcArcAvoiding_len_le (C : Cycle) (u v : ℕ) (avoid : List ℕ) :
    (lcCycleArcAvoiding C u v avoid).edges.length ≤ C.verts.length ∧
    (lcCycleArcAvoiding C u v avoid).verts.length ≤ C.verts.length + 1 := by
  unfold lcCycleArcAvoiding; dsimp only
  have hiu : C.verts.idxOf u ≤ C.verts.length := List.idxOf_le_length
  have hiv : C.verts.idxOf v ≤ C.verts.length := List.idxOf_le_length
  split_ifs <;> simp only [List.length_reverse, List.length_map, List.length_range] <;> wr_omega

private lemma lcMidPath_len_le (radX : Path) (ax bx : ℕ) (mid : Path)
    (radY : Path) (ay by_ : ℕ)
    (hbx : bx < radX.verts.length) (hby : by_ < radY.verts.length)
    (hmid : mid.edges.length + 1 = mid.verts.length) :
    (lcMidPath radX ax bx mid radY ay by_).verts.length ≤
      radX.verts.length + mid.verts.length + radY.verts.length ∧
    (lcMidPath radX ax bx mid radY ay by_).edges.length ≤
      radX.verts.length + mid.verts.length + radY.verts.length := by
  unfold lcMidPath
  simp only [Path.append, Path.reverse, Path.subpath, List.length_append, List.length_reverse,
    List.length_tail, List.length_map, List.length_range]
  wr_omega

private lemma gluePathsToCycle_verts_eq_edges_flat (segs : List Path)
    (h : ∀ P ∈ segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) :
    (gluePathsToCycle segs).verts.length = (segs.flatMap Path.edges).length := by
  induction segs with
  | nil => simp [gluePathsToCycle]
  | cons P Ps ih =>
    have hP := h P (by simp)
    have hPs := ih (fun Q hQ => h Q (by simp [hQ]))
    simp only [gluePathsToCycle, List.flatMap_cons, List.length_append, List.length_dropLast] at hPs ⊢
    wr_omega

private lemma traceCycleDet_len_le (D : Cycle) (isN : ℕ → Bool) (ec : ℕ → ℕ)
    (ch : ℕ → ℕ → ℕ → ℕ) :
    (traceCycleDet D isN ec ch).length ≤ D.verts.length := by
  unfold traceCycleDet traceCycleNodeIdxs
  simp only [List.length_map, List.length_range]
  exact (List.length_filter_le _ _).trans (by simp)

private lemma list_flatten_len_le_mul {α : Type*} (ls : List (List α)) (B : ℕ)
    (h : ∀ l ∈ ls, l.length ≤ B) : ls.flatten.length ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun l hl => h l (by simp [hl]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    wr_omega

private lemma list_flatten_len_eq_mul {α : Type*} (ls : List (List α)) (B : ℕ)
    (h : ∀ l ∈ ls, l.length = B) : ls.flatten.length = ls.length * B := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun l hl => h l (by simp [hl]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    wr_omega

private lemma lcRunSph_levels_ptr_bounds {w hp n nG mG S : ℕ}
    (hTot : hp + lcRunSphereTotalSpace n nG mG S < 2 ^ w) (hS11 : 11 ≤ S) :
    let pPrep := lcRunSphPrepPtr hp
    let pMap := lcRunSphMapPtr hp n nG mG S
    let pPaste := pMap + lcRunMapPasteOff S
    let pCells := pMap + lcRunMapCellsOff S
    let pLvl := lcRunSphLvlPtr hp n nG mG S
    let L := 3 * n + 2
    let pt := lcRunLevelsBuildPtrs pLvl L S nG mG
    pPrep + 3 * nG + 2 * mG + 8 * n < 2 ^ w ∧
    pPaste + lcRunSpherePasteSpace S < 2 ^ w ∧
    pCells + lcRunSphereCellsSpace S < 2 ^ w ∧
    pLvl + lcRunSphereLevelsSpace L S nG mG < 2 ^ w ∧
    pt.pCutOut + 8 < 2 ^ w ∧
    pt.pReuseScr + lcRunLvlSegsSpace S < 2 ^ w ∧
    8 * n < 2 ^ w ∧ 2 * S + 2 < 2 ^ w ∧ 3430 < 2 ^ w := by
  unfold lcRunSphereTotalSpace lcRunSphereChordsSpace
    lcRunSphereChordsCopySpace lcRunChordsWorkSpace lcRunSphereMapSpace
    lcRunSphereLevelsSpace at hTot
  unfold lcRunSphLvlPtr lcRunSphMapPtr lcRunSphChordsPtr lcRunSphPrepPtr
    lcRunMapPasteOff lcRunMapCellsOff lcRunSpherePasteSpace lcRunSphereCellsSpace
    lcRunSphereChordsSpace lcRunSphereChordsCopySpace lcRunChordsWorkSpace
    lcRunSphereMapSpace lcRunSphereLevelsSpace lcRunLevelsBuildPtrs lcRunLvlSegsSpace
  dsimp only at hTot ⊢
  rw [Nat.mul_assoc 24 (3 * n + 2) S, Nat.mul_assoc 2 (3 * n + 2) mG] at hTot ⊢
  generalize (3 * n + 2) * S = LS at hTot ⊢
  generalize (3 * n + 2) * nG = Ln at hTot ⊢
  generalize (3 * n + 2) * mG = Lm at hTot ⊢
  wr_omega

private lemma lcRunSph_fits_ptr_bounds {w hp n nG mG S : ℕ}
    (hTot : hp + lcRunSphereTotalSpace n nG mG S < 2 ^ w) (_hS11 : 11 ≤ S)
    (hnG : nG ≤ S) (hmG : mG ≤ S) :
    let pt := lcRunSphereBuildPtrs hp n nG mG S
    let L := 3 * n + 2
    pt.pDesc + 75 < 2 ^ w ∧
    pt.pXb + (S + 2) < 2 ^ w ∧ pt.pYb + (S + 2) < 2 ^ w ∧
    pt.pInG1 + S < 2 ^ w ∧ pt.pInG2 + S < 2 ^ w ∧
    pt.pOmC + (4 * S + 4) < 2 ^ w ∧ pt.pLam + (4 * S + 4) < 2 ^ w ∧
    pt.pW1Phi + 4 * S < 2 ^ w ∧ pt.pW1Nds + 4 * S < 2 ^ w ∧
    pt.pS1Phi + S < 2 ^ w ∧ pt.pS1Nds + S < 2 ^ w ∧
    pt.pW2Phi + 4 * S < 2 ^ w ∧ pt.pW2Nds + 4 * S < 2 ^ w ∧
    pt.pS2Phi + S < 2 ^ w ∧ pt.pS2Nds + S < 2 ^ w ∧
    pt.pSphT0 + (84 * S + 48) < 2 ^ w ∧ pt.pSphT1 + (84 * S + 48) < 2 ^ w ∧
    pt.pSphT2 + (84 * S + 48) < 2 ^ w ∧ pt.pSphLb + (84 * S + 48) < 2 ^ w ∧
    pt.pSphNodeMask + nG < 2 ^ w ∧ pt.pSphEdgeCell + mG < 2 ^ w ∧
    pt.pSphFace + 4 * S < 2 ^ w ∧ pt.pSphNp + 4 * S < 2 ^ w ∧
    pt.pSphPF + 4 * S < 2 ^ w ∧ pt.pSphPO + 4 * S + 1 < 2 ^ w ∧
    pt.pSphVF + 4 * S < 2 ^ w ∧ pt.pSphVO + 4 * S + 1 < 2 ^ w ∧
    pt.pSphEF + 4 * S < 2 ^ w ∧ pt.pSphEO + 4 * S + 1 < 2 ^ w ∧
    pt.pSphFA + 4 * S < 2 ^ w ∧ pt.pSphFB + 4 * S < 2 ^ w ∧
    pt.pSphChord + 10 * (4 * S) < 2 ^ w ∧
    pt.pDVFlat + 8 * L * S < 2 ^ w ∧ pt.pDVOffs + L + 1 < 2 ^ w ∧
    pt.pDEFlat + 8 * L * S < 2 ^ w ∧ pt.pDEOffs + L + 1 < 2 ^ w ∧
    pt.pGamFlat + 8 * L * S < 2 ^ w ∧ pt.pGamOffs + L + 1 < 2 ^ w ∧
    pt.pInVAll + L * nG < 2 ^ w ∧ pt.pInEAll + L * mG < 2 ^ w ∧
    pt.pCoreEAll + L * mG < 2 ^ w ∧
    pt.pCoreVTop + nG < 2 ^ w ∧ pt.pCoreETop + mG < 2 ^ w := by
  unfold lcRunSphereTotalSpace lcRunSphereChordsSpace
    lcRunSphereChordsCopySpace lcRunChordsWorkSpace lcRunSphereMapSpace
    lcRunSphereLevelsSpace at hTot
  unfold lcRunSphereBuildPtrs lcRunSphLvlPtr lcRunSphWorkPtr lcRunSphMapPtr lcRunSphChordsPtr
    lcRunChordPieceBlockSpace lcRunMapPasteOff lcRunMapCellsOff lcRunPasteSphTabOff
    lcRunSphereChordsSpace lcRunSphereChordsCopySpace lcRunChordsWorkSpace
    lcRunSphereMapSpace lcRunLevelsBuildPtrs
  dsimp only at hTot ⊢
  rw [Nat.mul_assoc 24 (3 * n + 2) S, Nat.mul_assoc 2 (3 * n + 2) mG] at hTot
  rw [Nat.mul_assoc 8 (3 * n + 2) S]
  generalize (3 * n + 2) * S = LS at hTot ⊢
  generalize (3 * n + 2) * nG = Ln at hTot ⊢
  generalize (3 * n + 2) * mG = Lm at hTot ⊢
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma lcRunSph_pred_le' {e v S : ℕ} (h1 : e + 1 = v) (h2 : v ≤ S) : e ≤ S := by wr_omega

private lemma lcRunSph_segs_edges_le {e1 e2 e3 e4 rA rB xA yA xB yB c S : ℕ}
    (h1e : e1 ≤ xA + rA + yA) (h2e : e2 ≤ c) (h3e : e3 ≤ xB + rB + yB) (h4e : e4 ≤ c)
    (hrA : rA ≤ S) (hrB : rB ≤ S) (hxA : xA ≤ S) (hyA : yA ≤ S)
    (hxB : xB ≤ S) (hyB : yB ≤ S) (hc : c ≤ S) :
    e1 + (e2 + (e3 + e4)) ≤ 8 * S := by wr_omega

private lemma lcRunSph_segs_flat_le {v1 e1 v2 e2 v3 e3 v4 e4 rA rB xA yA xB yB c S : ℕ}
    (h1v : v1 ≤ xA + rA + yA) (h1e : e1 ≤ xA + rA + yA)
    (h2e : e2 ≤ c) (h2v : v2 ≤ c + 1)
    (h3v : v3 ≤ xB + rB + yB) (h3e : e3 ≤ xB + rB + yB)
    (h4e : e4 ≤ c) (h4v : v4 ≤ c + 1)
    (hrA : rA ≤ S) (hrB : rB ≤ S) (hxA : xA ≤ S) (hyA : yA ≤ S)
    (hxB : xB ≤ S) (hyB : yB ≤ S) (hc : c ≤ S) :
    v1 + (v2 + (v3 + v4)) ≤ 8 * S + 4 ∧ e1 + (e2 + (e3 + e4)) ≤ 8 * S := by wr_omega

private lemma lcRunSph_lvl_2i8i {n i : ℕ} (hn : 10 ≤ n) (hi : i < 3 * n + 2) :
    2 + i < 8 * n ∧ 8 * n - 3 - i < 8 * n ∧ i ≤ 3 * n + 2 := by wr_omega

private lemma lcRunSph_lvl_rays {r K jA jB : ℕ}
    (h2r : 2 * r ≤ K) (hjA : jA < r) (hjB : jB < r) :
    jA < K ∧ r + jA < K ∧ jB < K ∧ r + jB < K := by wr_omega

/-! ## 2. Levels Output Identification & Precondition Bridge -/

section LevelsAndDesc

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet lcRunSphereSize lcRunStageSize
  lcRunSphereSpace lcRunSphereCost lcRunSphereTotalSpace lcRunRing4B4 letterPasteRingDet

@[expose] public section

/-- Identification of every level output (`allD`, `allGam`, `allInV`, `allInE`, `allCoreE`,
`coreVAt (L - 1)`, `coreEAt (L - 1)`) of `lcRunSphLevelsIn` with `letterCrossSphereDet`, plus
total flattened size bounds. -/
theorem lcRunSph_levels_out_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs)
    (hF : LcRunSphereFacts idx st) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let u := lcRunSphLevelsIn idx st ptCrop ptRect
    let L := 3 * idx.n + 2
    let S := lcRunSphereSize idx st
    u.allD = sp.D ∧ u.allGam = sp.Γ ∧
    u.allInV = sp.insideV ∧ u.allInE = sp.insideE ∧ u.allCoreE = sp.coreE ∧
    u.coreVAt (u.L - 1) = sp.coreVTop ∧ u.coreEAt (u.L - 1) = sp.coreETop ∧
    (sp.D.map Cycle.verts).flatten.length ≤ 8 * L * S ∧
    (sp.D.map Cycle.edges).flatten.length ≤ 8 * L * S ∧
    sp.Γ.flatten.length ≤ 8 * L * S ∧
    sp.insideV.flatten.length = L * idx.S.graph.n ∧
    sp.insideE.flatten.length = L * idx.S.graph.m ∧
    sp.coreE.flatten.length = L * idx.S.graph.m := by
  have hS := lcRunSph_S_basic idx st hF
  have hn10 := hF.hn10; have h2r := hF.h2r_K; have hsel := hF.hSelAll; have hrails := hF.hRailsS
  have hSph := hF.hSphMap
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set u := lcRunSphLevelsIn idx st ptCrop ptRect
  wr_set L := 3 * idx.n + 2
  wr_set S := lcRunSphereSize idx st
  have hCycAt : ∀ i (hi : i < L), u.cycleAt i = sp.D.getD i ⟨[], []⟩ ∧
      (u.cycleAt i).verts.length ≤ 8 * S ∧ (u.cycleAt i).edges.length ≤ 8 * S ∧
      u.gamAt i = sp.Γ.getD i [] ∧ (u.gamAt i).length ≤ 8 * S := by
    intro i hi
    have hLv := hF.hLevels i hi
    have hRingLt := hLv.hRing_lt
    obtain ⟨h2i, h8i, hiLe⟩ := lcRunSph_lvl_2i8i hn10 hi
    have hjA : rc2.selAll.getD (2 + i) 0 < idx.r := hsel.2 (2 + i) h2i
    have hjB : rc2.selAll.getD (8 * idx.n - 3 - i) 0 < idx.r := hsel.2 (8 * idx.n - 3 - i) h8i
    obtain ⟨hjAK, hjArK, hjBK, hjBrK⟩ := lcRunSph_lvl_rays h2r hjA hjB
    have hCiV : u.ls.getD (9 + cr.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).verts := by
      have := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨cr.g + 1 + i, hRingLt⟩
      simpa [u, lcRunSphLevelsIn, Nat.add_assoc] using this
    have hCiE : u.ls.getD (9 + idx.s + cr.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).edges := by
      have := cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨cr.g + 1 + i, hRingLt⟩
      simpa [u, lcRunSphLevelsIn, Nat.add_assoc] using this
    have hRayV : ∀ (k : ℕ) (hk : k < idx.K), u.ls.getD (9 + 2 * idx.s + k) [] = (idx.P ⟨k, hk⟩).verts :=
      fun k hk => cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
    have hRayE : ∀ (k : ℕ) (hk : k < idx.K), u.ls.getD (9 + 2 * idx.s + idx.K + k) [] = (idx.P ⟨k, hk⟩).edges :=
      fun k hk => cylParts_getD_rayEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
    have hrXaEq : (if h : rc2.selAll.getD (2 + i) 0 < idx.K then
        idx.P ⟨rc2.selAll.getD (2 + i) 0, h⟩ else ⟨[], []⟩) =
        idx.P ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩ :=
      dite_eq_left_of_eq_true (eq_true hjAK)
    have hrYaEq : (if h : idx.r + rc2.selAll.getD (2 + i) 0 < idx.K then
        idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, h⟩ else ⟨[], []⟩) =
        idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩ :=
      dite_eq_left_of_eq_true (eq_true hjArK)
    have hrXbEq : (if h : rc2.selAll.getD (8 * idx.n - 3 - i) 0 < idx.K then
        idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, h⟩ else ⟨[], []⟩) =
        idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩ :=
      dite_eq_left_of_eq_true (eq_true hjBK)
    have hrYbEq : (if h : idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0 < idx.K then
        idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, h⟩ else ⟨[], []⟩) =
        idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩ :=
      dite_eq_left_of_eq_true (eq_true hjBrK)
    have hCut := hLv.hContacts
    have hD_eq : u.cycleAt i = sp.D.getD i ⟨[], []⟩ := by
      have hSegEq : (u.segsIn i).segs =
          (let rA := 2 + i; let rB := 8 * idx.n - 3 - i
           let Ci := idx.C ⟨cr.g + 1 + i, hRingLt⟩
           let rMask := markListMask idx.S.graph.n Ci.verts
           let jA := rc2.selAll.getD rA 0; let jB := rc2.selAll.getD rB 0
           let radXA := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
           let radYA := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
           let radXB := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
           let radYB := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
           let axA := lastIdxInMask rMask radXA.verts; let ayA := lastIdxInMask rMask radYA.verts
           let axB := lastIdxInMask rMask radXB.verts; let ayB := lastIdxInMask rMask radYB.verts
           let bxA := cr.bX0.getD jA 0; let byA := cr.bY0.getD jA 0
           let bxB := cr.bX0.getD jB 0; let byB := cr.bY0.getD jB 0
           let railA := rc2.rails_S.getD rA ⟨[], []⟩; let railB := rc2.rails_S.getD rB ⟨[], []⟩
           let arcG := lcCycleArcAvoiding Ci (radXB.verts.getD axB 0) (radYA.verts.getD ayA 0)
             [radXA.verts.getD axA 0, radYB.verts.getD ayB 0]
           let arcW := lcCycleArcAvoiding Ci (radYB.verts.getD ayB 0) (radXA.verts.getD axA 0)
             [radXB.verts.getD axB 0, radYA.verts.getD ayA 0]
           let midA := lcMidPath radXA axA bxA railA radYA ayA byA
           let midB := lcMidPath radXB axB bxB railB radYB ayB byB
           [midA, arcG.reverse, midB, arcW]) := by
        unfold LcRunLvlSegsInput.segs LcRunLvlSegsInput.midA LcRunLvlSegsInput.arcG
          LcRunLvlSegsInput.midB LcRunLvlSegsInput.arcW LcRunSphereLevelsInput.segsIn
          LcRunLvlCutInput.cutOut LcRunSphereLevelsInput.cutIn
        dsimp only
        have h1 : u.ls.getD (9 + u.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).verts := hCiV
        have h2 : u.ls.getD (9 + u.s + u.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).edges := hCiE
        have h3 : u.ls.getD (9 + 2 * u.s + u.selAll.getD (2 + i) 0) [] =
            (idx.P ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩).verts := hRayV _ hjAK
        have h4 : u.ls.getD (9 + 2 * u.s + u.K + u.selAll.getD (2 + i) 0) [] =
            (idx.P ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩).edges := hRayE _ hjAK
        have h5 : u.ls.getD (9 + 2 * u.s + u.r + u.selAll.getD (2 + i) 0) [] =
            (idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩).verts := by
          have h := hRayV (idx.r + rc2.selAll.getD (2 + i) 0) hjArK
          rw [← Nat.add_assoc (9 + 2 * idx.s) idx.r] at h; exact h
        have h6 : u.ls.getD (9 + 2 * u.s + u.K + u.r + u.selAll.getD (2 + i) 0) [] =
            (idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩).edges := by
          have h := hRayE (idx.r + rc2.selAll.getD (2 + i) 0) hjArK
          rw [← Nat.add_assoc (9 + 2 * idx.s + idx.K) idx.r] at h; exact h
        have h7 : u.ls.getD (9 + 2 * u.s + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
            (idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩).verts := hRayV _ hjBK
        have h8 : u.ls.getD (9 + 2 * u.s + u.K + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
            (idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩).edges := hRayE _ hjBK
        have h9 : u.ls.getD (9 + 2 * u.s + u.r + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
            (idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩).verts := by
          have h := hRayV (idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0) hjBrK
          rw [← Nat.add_assoc (9 + 2 * idx.s) idx.r] at h; exact h
        have h10 : u.ls.getD (9 + 2 * u.s + u.K + u.r + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
            (idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩).edges := by
          have h := hRayE (idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0) hjBrK
          rw [← Nat.add_assoc (9 + 2 * idx.s + idx.K) idx.r] at h; exact h
        simp only [List.getD_cons_zero, List.getD_cons_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
        rw [hrXaEq, hrYaEq, hrXbEq, hrYbEq]
        rfl
      unfold LcRunSphereLevelsInput.cycleAt
      rw [hSegEq]
      exact hCut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
    have hGam_eq : u.gamAt i = sp.Γ.getD i [] := by
      unfold LcRunSphereLevelsInput.gamAt
      rw [hD_eq]
      exact hLv.hCycle.2.2.2.2.1
    -- 8 * S bound on D_i
    have hDV_le : (u.cycleAt i).verts.length ≤ 8 * S := by
      have hCutR := hCut
      dsimp only at hCutR
      rw [hrXaEq, hrYaEq, hrXbEq, hrYbEq] at hCutR
      have hSegs := hCut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hD_eq, hCut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        gluePathsToCycle_verts_eq_edges_flat _ hSegs]
      rw [hrXaEq, hrYaEq, hrXbEq, hrYbEq]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        Path.reverse, List.length_reverse]
      have hR := hF.hRings i hiLe
      obtain ⟨_, _, _, _, _, hCiLe⟩ := hR
      have hrXaL := (hF.hRays ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩).2.2.2.trans hS.2.2.1
      have hrYaL := (hF.hRays ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩).2.2.2.trans hS.2.2.1
      have hrXbL := (hF.hRays ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩).2.2.2.trans hS.2.2.1
      have hrYbL := (hF.hRays ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩).2.2.2.trans hS.2.2.1
      have hRa := hrails.2 (2 + i) h2i
      have hRb := hrails.2 (8 * idx.n - 3 - i) h8i
      have hRaL : (rc2.rails_S.getD (2 + i) ⟨[], []⟩).verts.length ≤ S :=
        hRa.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hRbL : (rc2.rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩).verts.length ≤ S :=
        hRb.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hCiS : (idx.C ⟨cr.g + 1 + i, hRingLt⟩).verts.length ≤ S := hCiLe.trans hS.2.2.1
      exact lcRunSph_segs_edges_le
        (lcMidPath_len_le _ _ _ _ _ _ _ hCutR.2.1 hCutR.2.2.2.2.1 hRa.1).2
        (lcArcAvoiding_len_le (idx.C ⟨cr.g + 1 + i, hRingLt⟩) _ _ _).1
        (lcMidPath_len_le _ _ _ _ _ _ _ hCutR.2.2.2.2.2.2.2.1 hCutR.2.2.2.2.2.2.2.2.2.2.1 hRb.1).2
        (lcArcAvoiding_len_le (idx.C ⟨cr.g + 1 + i, hRingLt⟩) _ _ _).1
        hRaL hRbL hrXaL hrYaL hrXbL hrYbL hCiS
    have hDE_le : (u.cycleAt i).edges.length ≤ 8 * S := by
      rw [hD_eq, hLv.hCycle.1, ← hD_eq]; exact hDV_le
    have hGam_le : (u.gamAt i).length ≤ 8 * S := by
      unfold LcRunSphereLevelsInput.gamAt
      exact (traceCycleDet_len_le _ _ _ _).trans hDV_le
    exact ⟨hD_eq, hDV_le, hDE_le, hGam_eq, hGam_le⟩
  have hAllD : u.allD = sp.D := by
    apply List.ext_getElem
    · simp [LcRunSphereLevelsInput.allD, LcRunSphereLevelsInput.L, u, lcRunSphLevelsIn, hSph.2.2.2.2.2.2.2.2.2.1]; rfl
    · intro i hi1 hi2
      have hiL : i < L := by simpa [LcRunSphereLevelsInput.allD, LcRunSphereLevelsInput.L, u, lcRunSphLevelsIn] using hi1
      simp only [LcRunSphereLevelsInput.allD, List.getElem_map, List.getElem_range]
      rw [(hCycAt i hiL).1, List.getD_eq_getElem _ _ hi2]
  have hAllGam : u.allGam = sp.Γ := by
    apply List.ext_getElem
    · simp [LcRunSphereLevelsInput.allGam, LcRunSphereLevelsInput.L, u, lcRunSphLevelsIn, hSph.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · intro i hi1 hi2
      have hiL : i < L := by simpa [LcRunSphereLevelsInput.allGam, LcRunSphereLevelsInput.L, u, lcRunSphLevelsIn] using hi1
      simp only [LcRunSphereLevelsInput.allGam, List.getElem_map, List.getElem_range]
      rw [(hCycAt i hiL).2.2.2.1, List.getD_eq_getElem _ _ hi2]
  have hMasks := letterCrossSphereDet_masks idx cr rc2 rf
  have hSideEq : ∀ i (hi : i < L),
      (sp.Γ.map fun Γ_raw =>
        if h : sp.fOpen < sp.A_sph.F then
          lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩
        else []).getD i [] = u.sideAt i := by
    intro i hi
    have hlen : i < sp.Γ.length := by rw [hSph.2.2.2.2.2.2.2.2.2.2.1]; exact hi
    rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map]
    unfold LcRunSphereLevelsInput.sideAt
    have hgi : sp.Γ[i]'hlen = u.gamAt i := by
      rw [← List.getD_eq_getElem _ _ hlen, (hCycAt i hi).2.2.2.1]
    rw [hgi]; rfl
  have hAllInV : u.allInV = sp.insideV := by
    rw [hMasks.1]
    unfold LcRunSphereLevelsInput.allInV LcRunSphereLevelsInput.inVAt
    apply List.map_congr_left
    intro i hi
    have hiL : i < L := List.mem_range.mp hi
    rw [hSideEq i hiL, (hCycAt i hiL).1]; rfl
  have hAllInE : u.allInE = sp.insideE := by
    rw [hMasks.2.1]
    unfold LcRunSphereLevelsInput.allInE LcRunSphereLevelsInput.inEAt
    apply List.map_congr_left
    intro i hi
    have hiL : i < L := List.mem_range.mp hi
    rw [hSideEq i hiL, (hCycAt i hiL).1]; rfl
  have hAllCoreE : u.allCoreE = sp.coreE := by
    rw [hMasks.2.2.1]
    unfold LcRunSphereLevelsInput.allCoreE LcRunSphereLevelsInput.coreEAt
    apply List.map_congr_left
    intro i hi
    have hiL : i < L := List.mem_range.mp hi
    rw [hSideEq i hiL]; rfl
  have hCoreVTop : u.coreVAt (u.L - 1) = sp.coreVTop := by
    have htop : u.L - 1 = 3 * idx.n + 1 := by
      unfold LcRunSphereLevelsInput.L; dsimp only [u, lcRunSphLevelsIn]; wr_omega
    have htopLt : 3 * idx.n + 1 < L := by wr_omega
    rw [htop, hMasks.2.2.2.1, hSideEq _ htopLt]
    unfold LcRunSphereLevelsInput.coreVAt
    have hA : u.A_sph.toMap.IsClosed := hSph.1.1
    rw [cycleMarkArray_eq_lcOnCycleMaskDet hA, (hCycAt _ htopLt).2.2.2.1]; rfl
  have hCoreETop : u.coreEAt (u.L - 1) = sp.coreETop := by
    have htop : u.L - 1 = 3 * idx.n + 1 := by
      unfold LcRunSphereLevelsInput.L; dsimp only [u, lcRunSphLevelsIn]; wr_omega
    have htopLt : 3 * idx.n + 1 < L := by wr_omega
    rw [htop, hMasks.2.2.2.2, ← hAllCoreE]
    unfold LcRunSphereLevelsInput.allCoreE
    rw [List.getD_eq_getElem _ _ (by simp [LcRunSphereLevelsInput.L, u, lcRunSphLevelsIn]),
      List.getElem_map, List.getElem_range]
  -- Flattened size bounds
  have hDVFlat : (sp.D.map Cycle.verts).flatten.length ≤ 8 * L * S := by
    have h1 := list_flatten_len_le_mul (sp.D.map Cycle.verts) (8 * S) fun l hl => by
      rcases List.mem_map.mp hl with ⟨D, hD, rfl⟩
      rcases List.mem_iff_getElem.mp hD with ⟨i, hi, rfl⟩
      have hiL : i < L := by rw [← hSph.2.2.2.2.2.2.2.2.2.1]; exact hi
      have hdi : sp.D[i]'hi = u.cycleAt i := by
        rw [← List.getD_eq_getElem _ _ hi, (hCycAt i hiL).1]
      rw [hdi]; exact (hCycAt i hiL).2.1
    rw [List.length_map, hSph.2.2.2.2.2.2.2.2.2.1] at h1
    have : L * (8 * S) = 8 * L * S := by ring
    wr_omega
  have hDEFlat : (sp.D.map Cycle.edges).flatten.length ≤ 8 * L * S := by
    have h1 := list_flatten_len_le_mul (sp.D.map Cycle.edges) (8 * S) fun l hl => by
      rcases List.mem_map.mp hl with ⟨D, hD, rfl⟩
      rcases List.mem_iff_getElem.mp hD with ⟨i, hi, rfl⟩
      have hiL : i < L := by rw [← hSph.2.2.2.2.2.2.2.2.2.1]; exact hi
      have hdi : sp.D[i]'hi = u.cycleAt i := by
        rw [← List.getD_eq_getElem _ _ hi, (hCycAt i hiL).1]
      rw [hdi]; exact (hCycAt i hiL).2.2.1
    rw [List.length_map, hSph.2.2.2.2.2.2.2.2.2.1] at h1
    have : L * (8 * S) = 8 * L * S := by ring
    wr_omega
  have hGamFlat : sp.Γ.flatten.length ≤ 8 * L * S := by
    have h1 := list_flatten_len_le_mul sp.Γ (8 * S) fun l hl => by
      rcases List.mem_iff_getElem.mp hl with ⟨i, hi, rfl⟩
      have hiL : i < L := by rw [← hSph.2.2.2.2.2.2.2.2.2.2.1]; exact hi
      have hgi : sp.Γ[i]'hi = u.gamAt i := by
        rw [← List.getD_eq_getElem _ _ hi, (hCycAt i hiL).2.2.2.1]
      rw [hgi]; exact (hCycAt i hiL).2.2.2.2
    rw [hSph.2.2.2.2.2.2.2.2.2.2.1] at h1
    have : L * (8 * S) = 8 * L * S := by ring
    wr_omega
  have hInVFlat : sp.insideV.flatten.length = L * idx.S.graph.n := by
    have h1 := list_flatten_len_eq_mul sp.insideV idx.S.graph.n fun l hl => by
      rw [hMasks.1] at hl; rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      exact bandInsideVertMaskDet_length ..
    rw [hSph.2.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
  have hInEFlat : sp.insideE.flatten.length = L * idx.S.graph.m := by
    have h1 := list_flatten_len_eq_mul sp.insideE idx.S.graph.m fun l hl => by
      rw [hMasks.2.1] at hl; rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      exact bandInsideEdgeMaskDet_length ..
    rw [hSph.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
  have hCoreEFlat : sp.coreE.flatten.length = L * idx.S.graph.m := by
    have h1 := list_flatten_len_eq_mul sp.coreE idx.S.graph.m fun l hl => by
      rw [hMasks.2.2.1] at hl; rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      exact bandCoreEdgeMaskDet_length ..
    rw [hSph.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
  exact ⟨hAllD, hAllGam, hAllInV, hAllInE, hAllCoreE, hCoreVTop, hCoreETop,
    hDVFlat, hDEFlat, hGamFlat, hInVFlat, hInEFlat, hCoreEFlat⟩

/-- Precondition bridge for Call 21 (`lcRunSphereLevelsSpec`). -/
theorem lcRunSph_levels_pre (w : ℕ) (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs)
    (ptRef : LcRunRefinePtrs) (hp rem : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hIn : ptIn.Fits idx w) (hCr : ptCrop.Fits idx w) (hRc : ptRect.Fits idx st w)
    (hHp : hp + lcRunSphereSpace idx st + rem < 2 ^ w) :
    let nG := idx.S.graph.n; let mG := idx.S.graph.m
    let S := lcRunSphereSize idx st
    let pMap := lcRunSphMapPtr hp idx.n nG mG S
    LcRunSphereLevelsPre w (lcRunSphLevelsIn idx st ptCrop ptRect)
      ptIn.cylPtr ptCrop.pDesc ptRect.pDesc (lcRunSphPrepPtr hp)
      (pMap + lcRunMapPasteOff S) (pMap + lcRunMapCellsOff S)
      (lcRunSphLvlPtr hp idx.n nG mG S) := by
  have hS := lcRunSph_S_basic idx st hF
  have hSp := lcRunSph_space_le idx st hF
  obtain ⟨_, _, _, _, _, _, _, _, _, hSphLen, _, hSphV, hSphE, hChLen, _, _, hAsphLe⟩ :=
    lcRunSph_map_out_eq idx st ptCrop ptRect ptRef hF
  have hn10 := hF.hn10; have hs := hF.hs; have h2r := hF.h2r_K
  have hsel := hF.hSelAll; have hrails := hF.hRailsS; have hSph := hF.hSphMap
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set u := lcRunSphLevelsIn idx st ptCrop ptRect
  wr_set nG := idx.S.graph.n; wr_set mG := idx.S.graph.m
  wr_set S := lcRunSphereSize idx st
  have hTotLt : hp + lcRunSphereTotalSpace idx.n nG mG S < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hSp hp) (Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) hHp)
  obtain ⟨hPrep8n, hPasteLt, hCellsLt, hLvlLt, hCutLt, hSegBufLt, h8n, h2S2, _⟩ :=
    lcRunSph_levels_ptr_bounds hTotLt hS.1
  have hPrepLt : lcRunSphPrepPtr hp + 3 * nG + 2 * mG + rc2.rails_S.length < 2 ^ w :=
    hrails.1.symm ▸ hPrep8n
  rcases hIn with ⟨hInCyl, _⟩
  rcases hCr with ⟨hCrDesc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCrBX0, hCrBY0, _, _, _, _⟩
  rcases hRc with ⟨hRcDesc, _, _, hRcSel, hRcRails, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hLsLen : 9 + 2 * idx.s + 2 * idx.K ≤ u.ls.length := by
    have := cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
    dsimp only [u, lcRunSphLevelsIn]; wr_omega
  have hDescCr : u.dCrop.length = 46 ∧ u.dCrop[20]! = u.pBX0 ∧
      u.dCrop[21]! = u.pBY0 ∧ u.dCrop[26]! = u.g := by
    simp [u, lcRunSphLevelsIn, lcRunCropDesc]
  have hDescRc : u.dRect.length = 38 ∧ u.dRect[2]! = u.pSelAll ∧ u.dRect[3]! = u.pRailsS := by
    simp [u, lcRunSphLevelsIn, lcRunRectDesc]
  have hSlt : S < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left S (by decide)) (Nat.le_add_right _ 2)) h2S2
  unfold LcRunSphereLevelsPre
  refine ⟨hn10, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hSph.1, hSph.2.2.1, hAsphLe,
    hSphLen, hSphV, hSphE, hSph.2.2.2.2.1, hSph.2.2.2.2.2.2.1, hChLen,
    hPasteLt, hCellsLt, hLvlLt, fun i hi => ?_⟩
  have hLv := hF.hLevels i hi
  have hRingLt := hLv.hRing_lt
  obtain ⟨h2i, h8i, hiLe⟩ := lcRunSph_lvl_2i8i hn10 hi
  have hjA : rc2.selAll.getD (2 + i) 0 < idx.r := hsel.2 (2 + i) h2i
  have hjB : rc2.selAll.getD (8 * idx.n - 3 - i) 0 < idx.r := hsel.2 (8 * idx.n - 3 - i) h8i
  obtain ⟨hjAK, hjArK, hjBK, hjBrK⟩ := lcRunSph_lvl_rays h2r hjA hjB
  have hCut := hLv.hContacts
  have hCiV : u.ls.getD (9 + cr.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).verts := by
    have := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨cr.g + 1 + i, hRingLt⟩
    simpa [u, lcRunSphLevelsIn, Nat.add_assoc] using this
  have hCiE : u.ls.getD (9 + idx.s + cr.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).edges := by
    have := cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨cr.g + 1 + i, hRingLt⟩
    simpa [u, lcRunSphLevelsIn, Nat.add_assoc] using this
  have hRayV : ∀ (k : ℕ) (hk : k < idx.K), u.ls.getD (9 + 2 * idx.s + k) [] = (idx.P ⟨k, hk⟩).verts :=
    fun k hk => cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  have hRayE : ∀ (k : ℕ) (hk : k < idx.K), u.ls.getD (9 + 2 * idx.s + idx.K + k) [] = (idx.P ⟨k, hk⟩).edges :=
    fun k hk => cylParts_getD_rayEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  have hrXaEq : (if h : rc2.selAll.getD (2 + i) 0 < idx.K then
      idx.P ⟨rc2.selAll.getD (2 + i) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩ :=
    dite_eq_left_of_eq_true (eq_true hjAK)
  have hrYaEq : (if h : idx.r + rc2.selAll.getD (2 + i) 0 < idx.K then
      idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩ :=
    dite_eq_left_of_eq_true (eq_true hjArK)
  have hrXbEq : (if h : rc2.selAll.getD (8 * idx.n - 3 - i) 0 < idx.K then
      idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩ :=
    dite_eq_left_of_eq_true (eq_true hjBK)
  have hrYbEq : (if h : idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0 < idx.K then
      idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩ :=
    dite_eq_left_of_eq_true (eq_true hjBrK)
  have h1 : u.ls.getD (9 + u.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).verts := hCiV
  have h2 : u.ls.getD (9 + u.s + u.g + 1 + i) [] = (idx.C ⟨cr.g + 1 + i, hRingLt⟩).edges := hCiE
  have h3 : u.ls.getD (9 + 2 * u.s + u.selAll.getD (2 + i) 0) [] =
      (idx.P ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩).verts := hRayV _ hjAK
  have h4 : u.ls.getD (9 + 2 * u.s + u.K + u.selAll.getD (2 + i) 0) [] =
      (idx.P ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩).edges := hRayE _ hjAK
  have h5 : u.ls.getD (9 + 2 * u.s + u.r + u.selAll.getD (2 + i) 0) [] =
      (idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩).verts := by
    have h := hRayV (idx.r + rc2.selAll.getD (2 + i) 0) hjArK
    rw [← Nat.add_assoc (9 + 2 * idx.s) idx.r] at h; exact h
  have h6 : u.ls.getD (9 + 2 * u.s + u.K + u.r + u.selAll.getD (2 + i) 0) [] =
      (idx.P ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩).edges := by
    have h := hRayE (idx.r + rc2.selAll.getD (2 + i) 0) hjArK
    rw [← Nat.add_assoc (9 + 2 * idx.s + idx.K) idx.r] at h; exact h
  have h7 : u.ls.getD (9 + 2 * u.s + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
      (idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩).verts := hRayV _ hjBK
  have h8 : u.ls.getD (9 + 2 * u.s + u.K + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
      (idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩).edges := hRayE _ hjBK
  have h9 : u.ls.getD (9 + 2 * u.s + u.r + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
      (idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩).verts := by
    have h := hRayV (idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0) hjBrK
    rw [← Nat.add_assoc (9 + 2 * idx.s) idx.r] at h; exact h
  have h10 : u.ls.getD (9 + 2 * u.s + u.K + u.r + u.selAll.getD (8 * u.n - 3 - i) 0) [] =
      (idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩).edges := by
    have h := hRayE (idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0) hjBrK
    rw [← Nat.add_assoc (9 + 2 * idx.s + idx.K) idx.r] at h; exact h
  have hrXa := hF.hRays ⟨rc2.selAll.getD (2 + i) 0, hjAK⟩
  have hrYa := hF.hRays ⟨idx.r + rc2.selAll.getD (2 + i) 0, hjArK⟩
  have hrXb := hF.hRays ⟨rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBK⟩
  have hrYb := hF.hRays ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - i) 0, hjBrK⟩
  have hRa := hrails.2 (2 + i) h2i
  have hRb := hrails.2 (8 * idx.n - 3 - i) h8i
  obtain ⟨_, hCiEL, hCiPos, hCiVlt, _, hCiLe⟩ := hF.hRings i hiLe
  have hSegEq : (u.segsIn i).segs =
      (let rA := 2 + i; let rB := 8 * idx.n - 3 - i
       let Ci := idx.C ⟨cr.g + 1 + i, hRingLt⟩
       let rMask := markListMask idx.S.graph.n Ci.verts
       let jA := rc2.selAll.getD rA 0; let jB := rc2.selAll.getD rB 0
       let radXA := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
       let radYA := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
       let radXB := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
       let radYB := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
       let axA := lastIdxInMask rMask radXA.verts; let ayA := lastIdxInMask rMask radYA.verts
       let axB := lastIdxInMask rMask radXB.verts; let ayB := lastIdxInMask rMask radYB.verts
       let bxA := cr.bX0.getD jA 0; let byA := cr.bY0.getD jA 0
       let bxB := cr.bX0.getD jB 0; let byB := cr.bY0.getD jB 0
       let railA := rc2.rails_S.getD rA ⟨[], []⟩; let railB := rc2.rails_S.getD rB ⟨[], []⟩
       let arcG := lcCycleArcAvoiding Ci (radXB.verts.getD axB 0) (radYA.verts.getD ayA 0)
         [radXA.verts.getD axA 0, radYB.verts.getD ayB 0]
       let arcW := lcCycleArcAvoiding Ci (radYB.verts.getD ayB 0) (radXA.verts.getD axA 0)
         [radXB.verts.getD axB 0, radYA.verts.getD ayA 0]
       let midA := lcMidPath radXA axA bxA railA radYA ayA byA
       let midB := lcMidPath radXB axB bxB railB radYB ayB byB
       [midA, arcG.reverse, midB, arcW]) := by
    unfold LcRunLvlSegsInput.segs LcRunLvlSegsInput.midA LcRunLvlSegsInput.arcG
      LcRunLvlSegsInput.midB LcRunLvlSegsInput.arcW LcRunSphereLevelsInput.segsIn
      LcRunLvlCutInput.cutOut LcRunSphereLevelsInput.cutIn
    dsimp only
    simp only [List.getD_cons_zero, List.getD_cons_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rw [hrXaEq, hrYaEq, hrXbEq, hrYbEq]; rfl
  have hD_eq : u.cycleAt i = sp.D.getD i ⟨[], []⟩ := by
    unfold LcRunSphereLevelsInput.cycleAt; rw [hSegEq]; exact hCut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
  have hGam_eq : u.gamAt i = sp.Γ.getD i [] := by
    unfold LcRunSphereLevelsInput.gamAt; rw [hD_eq]; exact hLv.hCycle.2.2.2.2.1
  have hCutR := hCut
  dsimp only at hCutR
  rw [hrXaEq, hrYaEq, hrXbEq, hrYbEq] at hCutR
  have hFlat : ((u.segsIn i).segs.flatMap Path.verts).length ≤ 8 * S + 4 ∧
      ((u.segsIn i).segs.flatMap Path.edges).length ≤ 8 * S := by
    rw [hSegEq]; dsimp only
    rw [hrXaEq, hrYaEq, hrXbEq, hrYbEq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      Path.reverse, List.length_reverse]
    have hRaS : (rc2.rails_S.getD (2 + i) ⟨[], []⟩).verts.length ≤ S :=
      hRa.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hRbS : (rc2.rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩).verts.length ≤ S :=
      hRb.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrXaS := hrXa.2.2.2.trans hS.2.2.1; have hrYaS := hrYa.2.2.2.trans hS.2.2.1
    have hrXbS := hrXb.2.2.2.trans hS.2.2.1; have hrYbS := hrYb.2.2.2.trans hS.2.2.1
    have hCiS := hCiLe.trans hS.2.2.1
    exact lcRunSph_segs_flat_le
      (lcMidPath_len_le _ _ _ _ _ _ _ hCutR.2.1 hCutR.2.2.2.2.1 hRa.1).1
      (lcMidPath_len_le _ _ _ _ _ _ _ hCutR.2.1 hCutR.2.2.2.2.1 hRa.1).2
      (lcArcAvoiding_len_le (idx.C ⟨cr.g + 1 + i, hRingLt⟩) _ _ _).1
      (lcArcAvoiding_len_le (idx.C ⟨cr.g + 1 + i, hRingLt⟩) _ _ _).2
      (lcMidPath_len_le _ _ _ _ _ _ _ hCutR.2.2.2.2.2.2.2.1 hCutR.2.2.2.2.2.2.2.2.2.2.1 hRb.1).1
      (lcMidPath_len_le _ _ _ _ _ _ _ hCutR.2.2.2.2.2.2.2.1 hCutR.2.2.2.2.2.2.2.2.2.2.1 hRb.1).2
      (lcArcAvoiding_len_le (idx.C ⟨cr.g + 1 + i, hRingLt⟩) _ _ _).1
      (lcArcAvoiding_len_le (idx.C ⟨cr.g + 1 + i, hRingLt⟩) _ _ _).2
      hRaS hRbS hrXaS hrYaS hrXbS hrYbS hCiS
  have hDV_le : (u.cycleAt i).verts.length ≤ 8 * S := by
    unfold LcRunSphereLevelsInput.cycleAt
    rw [gluePathsToCycle_verts_eq_edges_flat _ (hSegEq ▸ hCut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)]
    exact hFlat.2
  have hvlt : ∀ v, v < nG → v < 2 ^ w := fun v hv =>
    Nat.lt_trans (hv.trans_le hS.2.2.2.2.1) hSlt
  refine ⟨by rw [h3]; exact hrXa.2.1, by rw [h5]; exact hrYa.2.1,
    by rw [h7]; exact hrXb.2.1, by rw [h9]; exact hrYb.2.1,
    by rw [h1, h3]; exact Nat.lt_of_le_of_lt hCutR.1 hCutR.2.1,
    by rw [h1, h5]; exact Nat.lt_of_le_of_lt hCutR.2.2.2.1 hCutR.2.2.2.2.1,
    by rw [h1, h7]; exact Nat.lt_of_le_of_lt hCutR.2.2.2.2.2.2.1 hCutR.2.2.2.2.2.2.2.1,
    by rw [h1, h9]; exact Nat.lt_of_le_of_lt hCutR.2.2.2.2.2.2.2.2.2.1 hCutR.2.2.2.2.2.2.2.2.2.2.1,
    ?_, hSegEq ▸ hCut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFlat.1, hFlat.2, hDV_le,
    hD_eq ▸ hLv.hCycle.2.2.1, hD_eq ▸ hLv.hCycle.2.2.2.1, hGam_eq ▸ hLv.hCycle.2.2.2.2.2.1⟩
  -- LcRunLvlSegsPre
  unfold LcRunLvlSegsPre LcRunSphereLevelsInput.segsIn LcRunLvlCutInput.cutOut
    LcRunSphereLevelsInput.cutIn
  dsimp only
  simp only [List.getD_cons_zero, List.getD_cons_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hRaS : (rc2.rails_S.getD (2 + i) ⟨[], []⟩).verts.length ≤ S :=
    hRa.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRbS : (rc2.rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩).verts.length ≤ S :=
    hRb.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrXaS := hrXa.2.2.2.trans hS.2.2.1; have hrYaS := hrYa.2.2.2.trans hS.2.2.1
  have hrXbS := hrXb.2.2.2.trans hS.2.2.1; have hrYbS := hrYb.2.2.2.trans hS.2.2.1
  refine ⟨hn10, hi, hs, h2r, hRingLt, hjA, hjB, hLsLen,
    hF.hB0_len.1, hF.hB0_len.2, hsel.1, hrails.1,
    hCiPos, hCiEL, hCiLe.trans hS.2.2.1,
    hCutR.2.2.2.2.2.2.2.2.2.2.2.2.1, hCutR.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCutR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCutR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hvlt _ (hCiVlt _ hCutR.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hvlt _ (hCiVlt _ hCutR.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hvlt _ (hCiVlt _ hCutR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hvlt _ (hCiVlt _ hCutR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hCutR.1, hCutR.2.1, hCutR.2.2.1,
    hCutR.2.2.2.1, hCutR.2.2.2.2.1, hCutR.2.2.2.2.2.1,
    hRa.1, hrXaS, lcRunSph_pred_le' hrXa.1 hrXaS, hrYaS, lcRunSph_pred_le' hrYa.1 hrYaS,
    hRaS, lcRunSph_pred_le' hRa.1 hRaS,
    hCutR.2.2.2.2.2.2.1, hCutR.2.2.2.2.2.2.2.1, hCutR.2.2.2.2.2.2.2.2.1,
    hCutR.2.2.2.2.2.2.2.2.2.1, hCutR.2.2.2.2.2.2.2.2.2.2.1, hCutR.2.2.2.2.2.2.2.2.2.2.2.1,
    hRb.1, hrXbS, lcRunSph_pred_le' hrXb.1 hrXbS, hrYbS, lcRunSph_pred_le' hrYb.1 hrYbS,
    hRbS, lcRunSph_pred_le' hRb.1 hRbS,
    hDescCr.1, hDescCr.2.1, hDescCr.2.2.1, hDescCr.2.2.2,
    hDescRc.1, hDescRc.2.1, hDescRc.2.2,
    hInCyl, hCrDesc, hRcDesc, hPrepLt, hCrBX0, hCrBY0, hRcSel, hRcRails,
    hCutLt, hSegBufLt, h8n, h2S2⟩

/-- Pure preconditions of `lcRunSphereWriteDescSpec w` for `lcRunSphDescBIn`. -/
theorem lcRunSph_desc_pre (w : ℕ) (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptRect : LcRunRectPtrs) (hp rem : ℕ)
    (hF : LcRunSphereFacts idx st) (hRc : ptRect.Fits idx st w)
    (hHp : hp + lcRunSphereSpace idx st + rem < 2 ^ w) :
    let u := lcRunSphDescBIn idx st ptRect hp hF.hMA_val.2.2 hF.hMR_val.2.2
    u.pref40 = (LcRunSphereDescAInput.mk u.hp u.n u.nG u.mG u.S).words ∧
    u.dRect.length = 38 ∧
    u.dRect[34]! = u.lenInX ∧ u.dRect[35]! = u.lenInR ∧
    u.dRect[36]! = u.lenInY ∧ u.dRect[37]! = u.lenInL ∧
    u.meta0.length = 6 ∧ u.meta1.length = 6 ∧ u.meta2.length = 6 ∧ u.meta3.length = 6 ∧
    1 ≤ u.meta0[5]! ∧ 1 ≤ u.meta1[5]! ∧ 1 ≤ u.meta2[5]! ∧ 1 ≤ u.meta3[5]! ∧
    u.lenInX + 2 + u.lenInG1 + (u.lenInY + 2) + u.lenInG2 < 2 ^ w ∧
    u.lenInX + 2 + u.lenInR + (u.lenInY + 2) + u.lenInL < 2 ^ w ∧
    ptRect.pDesc + 38 < 2 ^ w ∧
    u.hp + lcRunSphereTotalSpace u.n u.nG u.mG u.S < 2 ^ w ∧
    3430 < 2 ^ w := by
  have hS := lcRunSph_S_basic idx st hF
  have hSp := lcRunSph_space_le idx st hF
  have hChOut := lcRunSph_chords_out_eq idx st hF
  have hbk := hF.hBanks
  have hChRest := hF.hChordsEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNds := hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTotLt : hp + lcRunSphereTotalSpace idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hSp hp) (Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) hHp)
  obtain ⟨_, _, _, _, _, _, _, h2S2, h3430⟩ := lcRunSph_levels_ptr_bounds hTotLt hS.1
  have hMeta0 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta1 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta2 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta3 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG1Le : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG1.length ≤
      (letterCrossCropDet idx).Ω_g.length := by
    rw [hbk.2.2.2.2.2.2.2.2.2.1]
    simp only [List.length_take, List.length_drop, List.length_rotate]
    exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
  have hG2Le : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG2.length ≤
      (letterCrossCropDet idx).Ω_g.length := by
    have hYbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Yb.length =
        (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.length + 2 := by
      rw [hbk.2.2.2.2.2.2.2.2.1]; simp [List.length_append]
    rw [hbk.2.2.2.2.2.2.2.2.2.2.1, List.length_append, List.length_drop, List.length_take,
      List.length_rotate, hYbL]
    have ha0 := hbk.1; have hb0 := hbk.2.1
    wr_omega
  have h4S4 : 4 * lcRunSphereSize idx st + 4 < 2 ^ w := by
    have : 4 * lcRunSphereSize idx st + 4 ≤
        lcRunSphereTotalSpace idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st) := by
      unfold lcRunSphereTotalSpace lcRunSphereMapSpace; wr_omega
    wr_omega
  dsimp only [lcRunSphDescBIn]
  refine ⟨rfl, by simp [lcRunRectDesc],
    by simp [lcRunRectDesc], by simp [lcRunRectDesc], by simp [lcRunRectDesc], by simp [lcRunRectDesc],
    by rw [hMeta0]; rfl, by rw [hMeta1]; rfl, by rw [hMeta2]; rfl, by rw [hMeta3]; rfl,
    by rw [hMeta0]; exact Nat.le_trans (by decide) hNds.1,
    by rw [hMeta1]; exact Nat.le_trans (by decide) hNds.2.1,
    by rw [hMeta2]; exact Nat.le_trans (by decide) hNds.2.2.1,
    by rw [hMeta3]; exact Nat.le_trans (by decide) hNds.2.2.2.1,
    ?_, ?_, hRc.1, hTotLt, h3430⟩
  · have := hS.2.2.2.2.2.2.1
    have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    wr_omega
  · have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    wr_omega

/-- The 75-word descriptor produced by `lcRunSphereWriteDesc` equals `lcRunSphereDesc idx st ptSp`. -/
theorem lcRunSph_desc_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptRect : LcRunRectPtrs) (hp : ℕ)
    (hF : LcRunSphereFacts idx st) :
    let u := lcRunSphDescBIn idx st ptRect hp hF.hMA_val.2.2 hF.hMR_val.2.2
    let ptSp := lcRunSphereBuildPtrs hp idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st)
    u.pref40 ++ u.tail35 = lcRunSphereDesc idx st ptSp := by
  have hChOut := lcRunSph_chords_out_eq idx st hF
  have hbk := hF.hBanks
  have hch := hF.hChordsEx
  have hMeta0 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta1 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta2 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta3 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Xb.length =
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inX.length + 2 := by
    rw [hbk.2.2.2.2.2.2.2.1]; simp [List.length_append]
  have hYbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Yb.length =
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.length + 2 := by
    rw [hbk.2.2.2.2.2.2.2.2.1]; simp [List.length_append]
  have hOmCL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Ωc.length =
      ((letterCrossRectDet idx (letterCrossCropDet idx) st).inX.length + 2) +
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG1.length +
      ((letterCrossRectDet idx (letterCrossCropDet idx) st).inY.length + 2) +
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG2.length := by
    rw [hbk.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [List.length_append, hXbL, hYbL]
  have hLamL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Λ.length =
      ((letterCrossRectDet idx (letterCrossCropDet idx) st).inX.length + 2) +
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inR.length +
      ((letterCrossRectDet idx (letterCrossCropDet idx) st).inY.length + 2) +
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inL.length := by
    rw [hbk.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [List.length_append, List.length_reverse, hXbL, hYbL]
  have hPhiNds : ∀ (P : Path) (isN : ℕ → Bool) (ec : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ),
      (tracePathDet P isN ec ch).1.length = (tracePathDet P isN ec ch).2.length - 1 := fun _ _ _ _ => by
    simp [tracePathDet]
  have hW1P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).W1.Φ.length =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).W1.nds.length - 1 := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.1, ← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hPhiNds ..
  have hS1P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).S1.Φ.length =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).S1.nds.length - 1 := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hPhiNds ..
  have hW2P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).W2.Φ.length =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).W2.nds.length - 1 := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hPhiNds ..
  have hS2P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).S2.Φ.length =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).S2.nds.length - 1 := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hPhiNds ..
  unfold lcRunSphDescBIn LcRunSphereDescAInput.words LcRunSphereDescBInput.tail35 lcRunSphereDesc
  dsimp only
  rw [hMeta0, hMeta1, hMeta2, hMeta3]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.cons_append, List.nil_append]
  rw [hXbL, hYbL, hOmCL, hLamL, hW1P, hS1P, hW2P, hS2P]

/-- Word-size fit proof for the deterministically laid-out `lcRunSphereBuildPtrs`. -/
theorem lcRunSph_ptrs_fits (w : ℕ) (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hp rem : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hHp : hp + lcRunSphereSpace idx st + rem < 2 ^ w) :
    (lcRunSphereBuildPtrs hp idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st)).Fits
      idx st w := by
  have hS := lcRunSph_S_basic idx st hF
  have hB := lcRunSph_ring4_and_paths_le_S idx st hF
  have hSp := lcRunSph_space_le idx st hF
  have hChOut := lcRunSph_chords_out_eq idx st hF
  obtain ⟨_, _, _, _, _, _, _, _, _, hSphLen, hSphP, hSphV, hSphE, _, _, _, hAsphLe⟩ :=
    lcRunSph_map_out_eq idx st ptCrop ptRect ptRef hF
  obtain ⟨_, _, _, _, _, _, _, hDVFlat, hDEFlat, hGamFlat, hInVFlat, hInEFlat, hCoreEFlat⟩ :=
    lcRunSph_levels_out_eq idx st ptCrop ptRect hF
  have hTotLt : hp + lcRunSphereTotalSpace idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hSp hp) (Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) hHp)
  have hPB := lcRunSph_fits_ptr_bounds hTotLt hS.1 hS.2.2.2.2.1 hS.2.2.2.2.2.1
  have hbk := hF.hBanks
  have hSph := hF.hSphMap
  wr_set S := lcRunSphereSize idx st
  have hXbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Xb.length ≤ S + 2 := by
    rw [hbk.2.2.2.2.2.2.2.1]; simp [List.length_append]
    exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Yb.length ≤ S + 2 := by
    rw [hbk.2.2.2.2.2.2.2.2.1]; simp [List.length_append]
    exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG1L : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG1.length ≤ S := by
    rw [hbk.2.2.2.2.2.2.2.2.2.1]
    simp only [List.length_take, List.length_drop, List.length_rotate]
    exact ((Nat.min_le_right _ _).trans (Nat.sub_le _ _)).trans hS.2.2.2.2.2.2.1
  have hG2L : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG2.length ≤ S := by
    have hYbE : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Yb.length =
        (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.length + 2 := by
      rw [hbk.2.2.2.2.2.2.2.2.1]; simp [List.length_append]
    rw [hbk.2.2.2.2.2.2.2.2.2.2.1, List.length_append, List.length_drop, List.length_take,
      List.length_rotate, hYbE]
    have ha0 := hbk.1; have hb0 := hbk.2.1; have hOm := hS.2.2.2.2.2.2.1
    wr_omega
  have hOmCL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Ωc.length ≤ 4 * S + 4 := by
    rw [hbk.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [List.length_append]; wr_omega
  have hLamL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Λ.length ≤ 4 * S + 4 := by
    rw [hbk.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [List.length_append, List.length_reverse]
    have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    wr_omega
  have hPhiLe : ∀ (P : Path) (isN : ℕ → Bool) (ec : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ),
      (tracePathDet P isN ec ch).1.length ≤ (tracePathDet P isN ec ch).2.length := fun _ _ _ _ => by
    simp [tracePathDet]
  have hW1P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).W1.Φ.length ≤ 4 * S := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (hPhiLe ..).trans (hChOut.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hB.hW1nds)
  have hS1P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).S1.Φ.length ≤ S := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (hPhiLe ..).trans (hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hB.hS1nds)
  have hW2P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).W2.Φ.length ≤ 4 * S := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (hPhiLe ..).trans (hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hB.hW2nds)
  have hS2P : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).S2.Φ.length ≤ S := by
    rw [← hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (hPhiLe ..).trans (hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hB.hS2nds)
  have lift : ∀ {p a b M : ℕ}, a ≤ b → p + b < M → p + a < M :=
    fun h1 h2 => Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 _) h2
  have lift1 : ∀ {p a b M : ℕ}, a ≤ b → p + b + 1 < M → p + a + 1 < M :=
    fun h1 h2 => Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.add_le_add_left h1 _)) h2
  rcases hPB with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
    p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36,
    p37, p38, p39, p40, p41, p42⟩
  unfold LcRunSpherePtrs.Fits
  exact ⟨p0, lift hXbL p1, lift hYbL p2, lift hG1L p3, lift hG2L p4, lift hOmCL p5, lift hLamL p6,
    lift hW1P p7, lift hB.hW1nds p8, lift hS1P p9, lift hB.hS1nds p10,
    lift hW2P p11, lift hB.hW2nds p12, lift hS2P p13, lift hB.hS2nds p14,
    lift hAsphLe p15, lift hAsphLe p16, lift hAsphLe p17, lift hAsphLe p18,
    p19, p20, lift hSphLen p21, lift hSphLen p22,
    lift hSphP p23, lift1 hSphLen p24, lift hSphV p25, lift1 hSphLen p26,
    lift hSphE p27, lift1 hSphLen p28,
    lift (hSph.2.2.2.2.1 ▸ hSphLen) p29, lift (hSph.2.2.2.2.2.1 ▸ hSphLen) p30,
    lift (Nat.mul_le_mul_left 10 hSphLen) p31,
    lift hDVFlat p32, p33, lift hDEFlat p34, p35, lift hGamFlat p36, p37,
    hInVFlat ▸ p38, hInEFlat ▸ p39, hCoreEFlat ▸ p40, p41, p42⟩

end

end LevelsAndDesc

end MinorDecomp
