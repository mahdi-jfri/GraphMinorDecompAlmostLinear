/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropB2
public import MinorDecomp.Nest.BandAlgoCropMain
public import MinorDecomp.Nest.BandAlgoGlueCrop
public import MinorDecomp.Nest.BandAlgoGlueOuter
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Congruence and Band-Restriction Helper Lemmas (`BandAlgoLetterCrossRunCropCMath`)

Pure lemmas supporting Stage 1 call 8 (`lcRunCropBandFinish` and `lcRunCropDoBand`):
1. Congruence of `keptFlagsBySide`, `keptFlagsPrefix`, `oldToNewPrefix`, `oldToNewTable`,
   `cropOuterMapDet`, and `cropOuterCellsDet` under any `side` array agreeing with `sideOut_g`
   on the predicate `side.getD z.1 0 = 1`.
2. Length and bundle lemmas for `innerSideVertMask`, `innerSideEdgeMask`, `closedInnerVertMask`,
   `keptFlagsBySide`, `oldToNewTable`, `concretePeelMap`, and `pCyl` graph splitting.
3. `lcRunCropDoBand_facts`: packages all pure facts extracted from `LcRunCropFacts idx` for
   `bandCropMain` and `lcRunCropBandFinish`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Congruence Lemmas for `side` -/

public section

/-- `lcSideMaskDet` agrees pointwise with `Map.SameFaceSide`. -/
theorem lcRun_sideMask_eq_one (M : Map) (C : List (Fin M.F)) (f_side z : Fin M.F) :
    (lcSideMaskDet M C f_side).getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z := by
  classical
  rw [List.getD_eq_getElem _ _ (by simp [lcSideMaskDet, z.2])]
  simp only [lcSideMaskDet, List.getElem_ofFn]
  split_ifs with h <;> simp [h]

/-- `keptFlagsBySide` depends on `side` only through `side.getD z.1 0 = 1`. -/
theorem lcRun_keptFlagsBySide_congr {M : Map} {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    keptFlagsBySide M s1 = keptFlagsBySide M s2 := by
  unfold keptFlagsBySide
  apply List.filter_congr
  intro z _
  exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, beq_iff_eq, h z, h (M.t2 z)])

/-- `keptFlagsPrefix` depends on `side` only through `side.getD z.1 0 = 1`. -/
theorem lcRun_keptFlagsPrefix_congr {M : Map} {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) (k : ℕ) :
    keptFlagsPrefix M s1 k = keptFlagsPrefix M s2 k := by
  unfold keptFlagsPrefix
  apply List.filter_congr
  intro z _
  exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, beq_iff_eq, h z, h (M.t2 z)])

/-- `oldToNewPrefix` depends on `side` only through `side.getD z.1 0 = 1`. -/
theorem lcRun_oldToNewPrefix_congr {M : Map} {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    ∀ k, oldToNewPrefix M s1 k = oldToNewPrefix M s2 k
  | 0 => rfl
  | k + 1 => by
    simp only [oldToNewPrefix, lcRun_oldToNewPrefix_congr h k, lcRun_keptFlagsPrefix_congr h k]
    by_cases hk : k < M.F
    · simp only [hk, ↓reduceDIte]
      have hcond : ((s1.getD k 0 == 1) || (s1.getD (M.t2 ⟨k, hk⟩).1 0 == 1)) =
          ((s2.getD k 0 == 1) || (s2.getD (M.t2 ⟨k, hk⟩).1 0 == 1)) :=
        Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, beq_iff_eq, h ⟨k, hk⟩, h (M.t2 ⟨k, hk⟩)])
      rw [hcond]
    · simp only [hk, ↓reduceDIte]

/-- `oldToNewTable` depends on `side` only through `side.getD z.1 0 = 1`. -/
theorem lcRun_oldToNewTable_congr {M : Map} {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    oldToNewTable M s1 = oldToNewTable M s2 :=
  lcRun_oldToNewPrefix_congr h M.F

/-- Peeled map built from any `side` matching `SameFaceSide` equals `cropOuterMapDet`. -/
theorem lcRun_cropOuterMap_eq {M : NodeMap} {Γ : List (Fin M.F)} {f_side : Fin M.F}
    {side : List ℕ} (h : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ f_side z) :
    concretePeelMap M (M.toMap.alignCycleToSide Γ f_side) (keptFlagsBySide M.toMap side) =
      cropOuterMapDet M Γ (lcSideMaskDet M.toMap Γ f_side) := by
  unfold cropOuterMapDet
  have hiff : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ (lcSideMaskDet M.toMap Γ f_side).getD z.1 0 = 1 :=
    fun z => (h z).trans (lcRun_sideMask_eq_one M.toMap Γ f_side z).symm
  rw [alignCycleBySide_eq Γ f_side (lcSideMaskDet M.toMap Γ f_side)
        (lcRun_sideMask_eq_one M.toMap Γ f_side),
      lcRun_keptFlagsBySide_congr hiff]

/-- `cropOuterCellsDet` depends on `side` only through `side.getD z.1 0 = 1`. -/
theorem lcRun_cropOuterCellsDet_congr {cells : List Cell} {shrunk : List ℕ} {M : Map}
    {s1 s2 : List ℕ} (hsh : ∀ u ∈ shrunk, u < M.F) (hshL : shrunk.length = cells.length)
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    cropOuterCellsDet cells shrunk M s1 = cropOuterCellsDet cells shrunk M s2 := by
  unfold cropOuterCellsDet
  rw [lcRun_keptFlagsBySide_congr h]
  apply List.filterMap_congr
  intro i hi
  have hi_lt : i < cells.length := List.mem_range.mp hi
  have hsf_lt : shrunk.getD i 0 < M.F := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact hsh _ (List.getElem_mem _)
  have hsd := h ⟨shrunk.getD i 0, hsf_lt⟩
  have hcond : (s1.getD (shrunk.getD i 0) 0 == 1) = (s2.getD (shrunk.getD i 0) 0 == 1) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact hsd)
  dsimp only; rw [hcond]

/-- `oldToNewTable M side` always has length `M.F`. -/
theorem lcRun_oldToNewTable_length (M : Map) (side : List ℕ) :
    (oldToNewTable M side).length = M.F := by
  suffices ∀ k, (oldToNewPrefix M side k).length = M.F from this M.F
  intro k; induction k with
  | zero => simp [oldToNewPrefix]
  | succ k ih =>
    simp only [oldToNewPrefix]
    split_ifs <;> simp [ih]

/-! ## 2. Length, Separation, and Stage 1 Band-Restriction Fact Helpers -/

theorem lcRunCropC_free_to_tank (p n : ℕ) :
    Assn.free p n = Assn.tank p (n + 0) * $ (-(n : ℤ)) := by
  rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

theorem lcRunCropC_tank_zero (p : ℕ) : Assn.tank p 0 = 1 := by
  simp [Assn.tank, Assn.free]

theorem lcRunCropDoBand_work_getElems (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[3]'(by wr_omega) = wp.pLb ∧ D[4]'(by wr_omega) = wp.pPT0 ∧ D[5]'(by wr_omega) = wp.pPT1 ∧
    D[6]'(by wr_omega) = wp.pPT2 ∧ D[7]'(by wr_omega) = wp.pPLab ∧ D[23]'(by wr_omega) = idx.S.graph.n ∧
    D[24]'(by wr_omega) = idx.S.graph.m ∧ D[25]'(by wr_omega) = idx.T.map.F ∧
    D[26]'(by wr_omega) = idx.T.outerFlag.1 ∧
    D[29]'(by wr_omega) = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 := by
  subst hD; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lcRun_meta_set4 (a b c d e f g h : ℕ) :
    ((((([a, b, c, d] ++ List.replicate 4 0).set 4 e).set 6 g).set 7 h).set 5 f) =
      [a, b, c, d, e, f, g, h] := rfl

theorem lcRun_innerSideVertMask_length (n : ℕ) (cells : List Cell) (sh : List ℕ)
    (lc : List ℕ) (Ω side : List ℕ) :
    (innerSideVertMask n cells sh lc Ω side).length = n := by
  unfold innerSideVertMask; exact markListMask_length _ _

theorem lcRun_innerSideEdgeMask_length (m : ℕ) (cells : List Cell) (sh side : List ℕ) :
    (innerSideEdgeMask m cells sh side).length = m := by
  unfold innerSideEdgeMask; exact markListMask_length _ _

theorem lcRun_closedInnerVertMask_length (n : ℕ) (mask Cv : List ℕ) :
    (closedInnerVertMask n mask Cv).length = n := by
  simp [closedInnerVertMask, orMasks]

theorem lcRun_keptFlags_len_le (M : Map) (side : List ℕ) :
    (keptFlagsBySide M side).length ≤ M.F := by
  unfold keptFlagsBySide
  exact (List.length_filter_le _ _).trans (by simp)

theorem lcRun_concretePeelMap_F (M : NodeMap) (C K : List (Fin M.F)) :
    (concretePeelMap M C K).F = K.length := rfl

theorem lcRunCropDoBand_splitG (idx : Lemma107Idx) (pCyl : ℕ) :
    partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 + idx.S.graph.encode.length ≤ idx.cylEnc.length ∧
    Assn.list pCyl idx.cylEnc =
      Assn.list pCyl (idx.cylEnc.take (partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1)) *
      Assn.list (pCyl + partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1) idx.S.graph.encode *
      Assn.list (pCyl + partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 + idx.S.graph.encode.length)
        (idx.cylEnc.drop (partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 + idx.S.graph.encode.length)) := by
  have hlen_ls := lcRun_cylParts_len idx
  exact ⟨partStart_add_le (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 1) (by wr_omega),
    lcRun_encParts_split1 pCyl (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 1) (by wr_omega)⟩

/-- Packages all pure facts from `LcRunCropFacts idx` required by `bandCropMain` and
`lcRunCropBandFinish`, producing an opaque aligned trace cycle `Γ_g_fin`. -/
theorem lcRunCropDoBand_facts (idx : Lemma107Idx) (hf : LcRunCropFacts idx)
    {cr : LetterCrossCropDet} (hcr : letterCrossCropDet idx = cr) :
    ∃ Γ_g_fin : List (Fin idx.T.map.F),
      cr.Ω_g.length ≤ idx.cylEnc.length ∧
      Γ_g_fin.length = cr.Ω_g.length ∧
      idx.T.map.toMap.IsCycle Γ_g_fin ∧ 0 < Γ_g_fin.length ∧
      cr.Γ_gFlags = Γ_g_fin.map Fin.val ∧
      cr.sideOut_g = lcSideMaskDet idx.T.map.toMap Γ_g_fin idx.T.outerFlag ∧
      cr.vMask_g.length = idx.S.graph.n ∧ cr.eMask_g.length = idx.S.graph.m ∧
      cr.mCI0Old.length = idx.S.graph.n ∧
      cr.M_out = cropOuterMapDet idx.T.map Γ_g_fin cr.sideOut_g ∧
      cr.S_g = compactSocietyDet idx.S.graph cr.vMask_g cr.eMask_g cr.Ω_g ∧
      cr.keptV = ascCompactList idx.S.graph.n cr.vMask_g ∧
      cr.keptE = ascCompactList idx.S.graph.m cr.eMask_g ∧
      cr.mCI0 = pullVertMask cr.keptV cr.mCI0Old ∧
      cr.X_sub = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).1.map cr.keptV.idxOf ∧
      cr.Y_sub = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).2.map cr.keptV.idxOf ∧
      cr.outer_out = (oldToNewTable idx.T.map.toMap cr.sideOut_g).getD idx.T.outerFlag.1 0 ∧
      cr.hole_out = (oldToNewTable idx.T.map.toMap cr.sideOut_g).getD
        (let z0 := cr.Γ_gFlags.getD 0 0; if cr.sideOut_g.getD z0 0 = 1 then idx.T.map.t2N z0 else z0) 0 ∧
      (∀ e ∈ cr.keptE, ∃ h : e < idx.S.graph.m,
        (idx.S.graph.edge ⟨e, h⟩).1 < idx.S.graph.n ∧ (idx.S.graph.edge ⟨e, h⟩).2 < idx.S.graph.n ∧
        cr.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
        cr.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).2 0 ≠ 0) ∧
      (∀ v ∈ cr.Ω_g, v < idx.S.graph.n ∧ cr.vMask_g.getD v 0 ≠ 0) ∧
      (let L := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
       L.idxOf cr.xLast < L.idxOf cr.yFirst ∧ L.idxOf cr.yFirst < L.idxOf cr.yLast ∧
       L.idxOf cr.yLast < L.length) ∧
      cr.S_g.graph.n = cr.keptV.length ∧ cr.S_g.graph.m = cr.keptE.length ∧
      cr.S_g.graph.encode.length = 2 + 2 * cr.keptE.length ∧
      cr.S_g.sites.length = cr.Ω_g.length ∧
      cr.keptV.length ≤ idx.S.graph.n ∧ cr.keptE.length ≤ idx.S.graph.m ∧
      cr.X_sub.length ≤ cr.Ω_g.length ∧ cr.Y_sub.length ≤ cr.Ω_g.length ∧
      cr.mCI0.length = cr.keptV.length ∧
      cr.x0 < idx.S.graph.n ∧ cr.xLast < idx.S.graph.n ∧
      cr.yFirst < idx.S.graph.n ∧ cr.yLast < idx.S.graph.n := by
  subst hcr
  have hg_lt := hf.hg_lt
  let gf : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded gf) (idx.hN.avoids_center gf)
  let sideIn := lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag
  let Γ_g_fin := alignCycleBySideDet idx.T.map.toMap
    (lcOrientDir idx.T.map F_g (F_g.map fun z => idx.T.map.labN z.1 - 1)
      (letterCrossCropDet idx).x0 (letterCrossCropDet idx).xLast (letterCrossCropDet idx).yFirst) sideIn
  have hraw := hf.hRawG_eq
  have h1 := lcRun_ring_len_le_enc idx hg_lt
  have hFg_len : F_g.length ≤ (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).verts.length := by
    show (idx.T.fullTrace idx.hR (idx.hN.grounded gf) (idx.hN.avoids_center gf)).length ≤ _
    rw [idx.T.fullTrace_length]; unfold Rendition.cycleNodes; exact List.length_filter_le _ _
  have hΩL : (letterCrossCropDet idx).Ω_g.length = F_g.length := by
    rw [hraw.2.2.2.2.1]; simp only [List.length_map, alignCycleBySideDet, lcOrientDir]
    split_ifs <;> simp [Map.reverseCycle, F_g]
  have hΓL : Γ_g_fin.length = (letterCrossCropDet idx).Ω_g.length := by
    rw [hraw.2.2.2.2.1, List.length_map]
  have hSg_eq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKV_eq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKE_eq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmci_eq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXsub_eq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYsub_eq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx0_eq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOm_ok := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBanks_ok := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSg_m : (letterCrossCropDet idx).S_g.graph.m = (letterCrossCropDet idx).keptE.length := by
    rw [hSg_eq, hKE_eq]; simp [compactSocietyDet, compactGraphDet, Graph.m]
  have hmem_rot : ∀ v, (List.idxOf v ((letterCrossCropDet idx).Ω_g.rotate
      ((letterCrossCropDet idx).Ω_g.idxOf (letterCrossCropDet idx).x0))) <
      ((letterCrossCropDet idx).Ω_g.rotate
        ((letterCrossCropDet idx).Ω_g.idxOf (letterCrossCropDet idx).x0)).length →
      v < idx.S.graph.n := by
    intro v hv
    have hm : v ∈ (letterCrossCropDet idx).Ω_g.rotate
        ((letterCrossCropDet idx).Ω_g.idxOf (letterCrossCropDet idx).x0) :=
      List.idxOf_lt_length_iff.mp hv
    exact (hOm_ok v (List.mem_rotate.mp hm)).1
  have hyL_lt : (letterCrossCropDet idx).yLast < idx.S.graph.n := hmem_rot _ (by wr_omega)
  have hx0_lt : (letterCrossCropDet idx).x0 < idx.S.graph.n := by
    rw [hx0_eq]
    by_cases hlt : (letterCrossCropDet idx).bX0.getD 0 0 < (idx.P ⟨0, by have := hf.hr_pos; have := hf.h2r_le_K; wr_omega⟩).verts.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hf.hRays_lt _ _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by wr_omega)]; wr_omega
  refine ⟨Γ_g_fin, by wr_omega, hΓL, hraw.2.1, hraw.2.2.1, hraw.2.2.2.1, hraw.2.2.2.2.2.2.1,
    ?_, ?_, ?_,
    hraw.2.2.2.2.2.2.2.2.2.2.1, hSg_eq, hKV_eq, hKE_eq, hmci_eq, hXsub_eq, hYsub_eq,
    hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hOm_ok, hBanks_ok,
    by rw [hSg_eq, hKV_eq]; rfl, hSg_m,
    by rw [lcRun_graph_encode_len, hSg_m],
    by rw [hSg_eq]; simp [compactSocietyDet],
    by rw [hKV_eq]; exact (List.length_filter_le _ _).trans (by simp),
    by rw [hKE_eq]; exact (List.length_filter_le _ _).trans (by simp),
    by rw [hXsub_eq]; simp [cropBanksDet],
    by rw [hYsub_eq]; simp [cropBanksDet],
    by rw [hmci_eq]; simp [pullVertMask],
    hx0_lt, hmem_rot _ (by wr_omega), hmem_rot _ (by wr_omega), hyL_lt⟩
  · rw [hraw.2.2.2.2.2.2.2.1]; exact lcRun_innerSideVertMask_length _ _ _ _ _ _
  · rw [hraw.2.2.2.2.2.2.2.2.1]; exact lcRun_innerSideEdgeMask_length _ _ _ _
  · rw [hraw.2.2.2.2.2.2.2.2.2.1]; exact lcRun_closedInnerVertMask_length _ _ _

end

end MinorDecomp
