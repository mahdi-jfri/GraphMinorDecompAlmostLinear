/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandFacts
public import MinorDecomp.Nest.BandAlgoGluePlanarFilt
public import MinorDecomp.Nest.BandAlgoPasteSkelMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Auxiliary Primitives for Planar Stage (c) (`BandAlgoPlanarRunRefBandAux`)

Three small, verified linear-time Word-RAM helpers used by Stage (c) (`lpRunRefBand`):
1. `lpRunRefBandAddOff`: copies `len` words from `pSrc[sOff .. sOff + len)` to
   `pDst[dOff .. dOff + len)` while adding a constant offset `addVal` (used for building
   `mapR = inR₂` and shifting the second halves of the CSR offset arrays `surfPO`, `surfVO`,
   `surfEO`).
2. `lpRunRefBandRemapChords`: loops `lpRemapChordRow` over `nc` rows of a 10-word chord table,
   producing `lpRunRefBandRemapTab otn chTab nc`.
3. `lpRunRefBandInitBase`: writes the 24-word constants `planarBaseT1` and `planarBaseVCls`
   needed by `bandBuildSkelMain`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 0. Pure Surface-Cell and Chord-Table Lemmas -/

private lemma chordLookup10_remap (tb tb' : List ℕ) (f : ℕ → ℕ) {k k' a b : ℕ}
    (h03 : ∀ j < 4, tb'.getD (10 * k' + j) 0 = tb.getD (10 * k + j) 0)
    (h49 : ∀ j, 4 ≤ j → j < 10 → tb'.getD (10 * k' + j) 0 = f (tb.getD (10 * k + j) 0)) :
    chordLookup10 tb' k' a b = f (chordLookup10 tb k a b) := by
  unfold chordLookup10
  have h1 := h03 1 (by wr_omega)
  have h2 := h03 2 (by wr_omega)
  have h3 := h03 3 (by wr_omega)
  have h4 := h49 4 (by wr_omega) (by wr_omega)
  have h5 := h49 5 (by wr_omega) (by wr_omega)
  have h6 := h49 6 (by wr_omega) (by wr_omega)
  have h7 := h49 7 (by wr_omega) (by wr_omega)
  have h8 := h49 8 (by wr_omega) (by wr_omega)
  have h9 := h49 9 (by wr_omega) (by wr_omega)
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  split_ifs <;> rfl

public section

/-- Concatenating CSR offset arrays shifts the second block by `A.flatten.length`. -/
theorem lpRunRefBand_csrListOffs_append (A B : List (List ℕ)) :
    csrListOffs (A ++ B) =
      (csrListOffs A).take A.length ++ (csrListOffs B).map (A.flatten.length + ·) := by
  have hlen : (csrListOffs (A ++ B)).length =
      ((csrListOffs A).take A.length ++ (csrListOffs B).map (A.flatten.length + ·)).length := by
    simp [csrListOffs]; wr_omega
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have htkL : ((csrListOffs A).take A.length).length = A.length := by
    simp [csrListOffs]
  by_cases hi : i < A.length
  · rw [List.getElem_append_left (by wr_omega), List.getElem_take]
    simp only [csrListOffs, List.getElem_ofFn]
    rw [List.take_append_of_le_length (by wr_omega)]
  · rw [List.getElem_append_right (by wr_omega), List.getElem_map]
    simp only [csrListOffs, List.getElem_ofFn]
    rw [List.take_append, List.take_of_length_le (by wr_omega), List.flatten_append, List.length_append]
    have hsub : (List.take A.length (List.ofFn fun k : Fin (A.length + 1) =>
        (A.take k.1).flatten.length)).length = A.length := by
      rw [List.length_take, List.length_ofFn]; wr_omega
    rw [hsub]

/-- Projections of `rb.surfCells` into faces, terminal counts, terminals, verts, and edges. -/
theorem lpRunRefBand_surfCells_proj (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    let rb := planarRefBandDet cr rc2
    rb.surfCells.length = cr.outerCells.length + rc2.rectCells.length ∧
    rb.surfCells.map Cell.face = rb.surfFaceAs ∧
    rb.surfCells.map (fun c => c.ports.length) =
      cr.outerCells.map (fun c => c.ports.length) ++ rc2.rectCells.map (fun c => c.ports.length) ∧
    rb.surfCells.map Cell.ports = cr.outerCells.map Cell.ports ++ rc2.rectCells.map Cell.ports ∧
    rb.surfCells.map Cell.verts = cr.outerCells.map Cell.verts ++ rc2.rectCells.map Cell.verts ∧
    rb.surfCells.map Cell.edges = cr.outerCells.map Cell.edges ++ rc2.rectCells.map Cell.edges := by
  intro rb
  obtain ⟨_, hFA_f, _, _, _, hFR_f, _, _, _, _, _, _, _, _, _, _, hsc_f, hsfa_f, _, _⟩ :=
    lpRunRefBand_det_fields cr rc2
  have hlenA : rb.faceAs_A.length = cr.outerCells.length := by rw [hFA_f]; simp [lcRefineFaceAs]
  have hlenR : rb.faceAs_R.length = rc2.rectCells.length := by rw [hFR_f]; simp [lcRefineFaceAs]
  have hrange_map : ∀ {α : Type} (cs : List Cell) (f : Cell → α),
      ((List.range cs.length).map fun k => f (cs.getD k emptyCell)) = cs.map f := fun cs f => by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsc_f]; simp
  · rw [hsc_f, hsfa_f, List.map_append, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · apply List.ext_getElem (by simp only [List.length_map, List.length_range]; exact hlenA.symm)
      intro i h1 h2; simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map] at h2; exact h2)]
    · apply List.ext_getElem (by simp only [List.length_map, List.length_range]; exact hlenR.symm)
      intro i h1 h2; simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map] at h2; exact h2)]
  · rw [hsc_f, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (hrange_map cr.outerCells (fun c => c.ports.length))
      (hrange_map rc2.rectCells (fun c => c.ports.length))
  · rw [hsc_f, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (hrange_map cr.outerCells Cell.ports) (hrange_map rc2.rectCells Cell.ports)
  · rw [hsc_f, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (hrange_map cr.outerCells Cell.verts) (hrange_map rc2.rectCells Cell.verts)
  · rw [hsc_f, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (hrange_map cr.outerCells Cell.edges) (hrange_map rc2.rectCells Cell.edges)

/-- Remapping all `n` rows of a 10-word chord table through `otn` (`lpRemapRow10`) yields a flat
table of length `10 * n`. -/
@[expose] def lpRunRefBandRemapTab (otn chTab : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap (lpRemapRow10 otn chTab)

theorem lpRunRefBandRemapTab_length {otn chTab : List ℕ} {n : ℕ} (h : 10 * n ≤ chTab.length) :
    (lpRunRefBandRemapTab otn chTab n).length = 10 * n := by
  unfold lpRunRefBandRemapTab
  rw [List.length_flatMap]
  have hm : ((List.range n).map fun k => (lpRemapRow10 otn chTab k).length) =
      List.replicate n 10 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact lpRemapRow10_length (by simp at hi; wr_omega)
  rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

theorem lpRunRefBandRemapTab_slot {otn chTab : List ℕ} {n k j : ℕ}
    (h : 10 * n ≤ chTab.length) (hk : k < n) (hj : j < 10) :
    (lpRunRefBandRemapTab otn chTab n).getD (10 * k + j) 0 =
      (lpRemapRow10 otn chTab k).getD j 0 := by
  unfold lpRunRefBandRemapTab
  induction n generalizing k with
  | zero => wr_omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hL : ((List.range m).flatMap (lpRemapRow10 otn chTab)).length = 10 * m :=
      lpRunRefBandRemapTab_length (by wr_omega)
    by_cases hkm : k < m
    · rw [List.getD_append _ _ _ _ (by wr_omega)]
      exact ih (by wr_omega) hkm
    · have hk_eq : k = m := by wr_omega
      subst hk_eq
      rw [List.getD_append_right _ _ _ _ (by wr_omega), hL, Nat.add_sub_cancel_left]

/-- Concatenating the remapped 10-word chord tables for `M_A` (via `mapA`) and `M_R` (via `mapR`)
satisfies `LpSurfChordOk rb surfCh`. The renumberings `fA` and `fR` must keep the order of the
flags, so that every chord word lands below the number of a chord or a face of the band. -/
theorem lpRunRefBand_surfChordOk {G : Graph} {cr : PlanarCropDet} {rc2 : PlanarRectDet}
    (hF : LpRunRefBandFactsAt G cr rc2) (fA fR : ℕ → ℕ) (mapA mapR : List ℕ)
    (hsch_eq : ∀ k a b, (planarRefBandDet cr rc2).surfChord k a b =
      if k < cr.outerCells.length then fA ((planarRefBandDet cr rc2).chordA k a b)
      else fR ((planarRefBandDet cr rc2).chordR (k - cr.outerCells.length) a b))
    (hsfa_eq : (planarRefBandDet cr rc2).surfFaceAs =
      (planarRefBandDet cr rc2).faceAs_A.map fA ++ (planarRefBandDet cr rc2).faceAs_R.map fR)
    (hfA_mono : Monotone fA) (hfR_mono : Monotone fR)
    (hmapA : ∀ z < (planarRefBandDet cr rc2).M_A.F, mapA.getD z 0 = fA z)
    (hmapR : ∀ z < (planarRefBandDet cr rc2).M_R.F, mapR.getD z 0 = fR z) :
    let rb := planarRefBandDet cr rc2
    let chA := lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length
    let chR := lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length
    LpSurfChordOk rb
      (lpRunRefBandRemapTab mapA chA cr.outerCells.length ++
       lpRunRefBandRemapTab mapR chR rc2.rectCells.length) := by
  intro rb chA chR
  obtain ⟨hSurfLen, _, _, hSurfPorts, _, _⟩ := lpRunRefBand_surfCells_proj cr rc2
  obtain ⟨_, hFA_f, _, _, _, hFR_f, _⟩ := lpRunRefBand_det_fields cr rc2
  have hlenA : (planarRefBandDet cr rc2).faceAs_A.length = cr.outerCells.length := by
    rw [hFA_f]; simp [lcRefineFaceAs]
  have hlenR : (planarRefBandDet cr rc2).faceAs_R.length = rc2.rectCells.length := by
    rw [hFR_f]; simp [lcRefineFaceAs]
  have hchAL : chA.length = 10 * cr.outerCells.length := lcRefineChordTabDet_length _ _ _ _
  have hchRL : chR.length = 10 * rc2.rectCells.length := lcRefineChordTabDet_length _ _ _ _
  have hAL : (lpRunRefBandRemapTab mapA chA cr.outerCells.length).length =
      10 * cr.outerCells.length := lpRunRefBandRemapTab_length (by wr_omega)
  have hRL : (lpRunRefBandRemapTab mapR chR rc2.rectCells.length).length =
      10 * rc2.rectCells.length := lpRunRefBandRemapTab_length (by wr_omega)
  wr_set surfCh := lpRunRefBandRemapTab mapA chA cr.outerCells.length ++
    lpRunRefBandRemapTab mapR chR rc2.rectCells.length
  have hports_k : ∀ k < rb.surfCells.length, (rb.surfCells.getD k emptyCell).ports =
      if k < cr.outerCells.length then (cr.outerCells.getD k emptyCell).ports
      else (rc2.rectCells.getD (k - cr.outerCells.length) emptyCell).ports := by
    intro k hk
    have h1 : (rb.surfCells.getD k emptyCell).ports =
        (rb.surfCells.map Cell.ports).getD k [] := by
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map]
    rw [h1, hSurfPorts]
    by_cases hkA : k < cr.outerCells.length
    · rw [ite_eq_left hkA, List.getD_append _ _ _ _ (by simp [hkA]),
        List.getD_eq_getElem _ _ (by simp [hkA]), List.getElem_map, List.getD_eq_getElem _ _ hkA]
    · rw [ite_eq_right hkA, List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_map]
      have hkR : k - cr.outerCells.length < rc2.rectCells.length := by rw [hSurfLen] at hk; wr_omega
      rw [List.getD_eq_getElem _ _ (by simp [hkR]), List.getElem_map, List.getD_eq_getElem _ _ hkR]
  -- The words of the table: the first four are copied, the last six are renumbered.
  have hA03 : ∀ k < cr.outerCells.length, ∀ j < 4,
      surfCh.getD (10 * k + j) 0 = chA.getD (10 * k + j) 0 := fun k hkA j hj => by
    dsimp only [surfCh]
    rw [List.getD_append _ _ _ _ (by wr_omega),
      lpRunRefBandRemapTab_slot (by wr_omega) hkA (by wr_omega),
      lpRemapRow10_getD_lo (by wr_omega) hj]
  have hA49 : ∀ k < cr.outerCells.length, ∀ j, 4 ≤ j → j < 10 →
      surfCh.getD (10 * k + j) 0 = fA (chA.getD (10 * k + j) 0) := fun k hkA j hj4 hj10 => by
    dsimp only [surfCh]
    rw [List.getD_append _ _ _ _ (by wr_omega),
      lpRunRefBandRemapTab_slot (by wr_omega) hkA (by wr_omega),
      lpRemapRow10_getD_hi (by wr_omega) hj4 hj10]
    exact hmapA _ (hF.hChA_lt k hkA j hj4 hj10)
  have hR03 : ∀ k < rb.surfCells.length, ¬ k < cr.outerCells.length → ∀ j < 4,
      surfCh.getD (10 * k + j) 0 = chR.getD (10 * (k - cr.outerCells.length) + j) 0 :=
    fun k hk hkA j hj => by
      have hkR : k - cr.outerCells.length < rc2.rectCells.length := by
        rw [hSurfLen] at hk; wr_omega
      dsimp only [surfCh]
      rw [List.getD_append_right _ _ _ _ (by wr_omega), hAL,
        show 10 * k + j - 10 * cr.outerCells.length =
          10 * (k - cr.outerCells.length) + j by wr_omega,
        lpRunRefBandRemapTab_slot (by wr_omega) hkR (by wr_omega),
        lpRemapRow10_getD_lo (by wr_omega) hj]
  have hR49 : ∀ k < rb.surfCells.length, ¬ k < cr.outerCells.length → ∀ j, 4 ≤ j → j < 10 →
      surfCh.getD (10 * k + j) 0 = fR (chR.getD (10 * (k - cr.outerCells.length) + j) 0) :=
    fun k hk hkA j hj4 hj10 => by
      have hkR : k - cr.outerCells.length < rc2.rectCells.length := by
        rw [hSurfLen] at hk; wr_omega
      dsimp only [surfCh]
      rw [List.getD_append_right _ _ _ _ (by wr_omega), hAL,
        show 10 * k + j - 10 * cr.outerCells.length =
          10 * (k - cr.outerCells.length) + j by wr_omega,
        lpRunRefBandRemapTab_slot (by wr_omega) hkR (by wr_omega),
        lpRemapRow10_getD_hi (by wr_omega) hj4 hj10]
      exact hmapR _ (hF.hChR_lt (k - cr.outerCells.length) hkR j hj4 hj10)
  -- The two lookups on the terminals of a cell.
  have hlk : ∀ k < rb.surfCells.length, ∀ a ∈ (rb.surfCells.getD k emptyCell).ports,
      ∀ b ∈ (rb.surfCells.getD k emptyCell).ports,
        (a ≠ b → chordLookup10 surfCh k a b = rb.surfChord k a b) ∧
        lpChordLookup10 surfCh k a b = rb.surfChord k a b := by
    intro k hk a ha b hb
    rw [hports_k k hk] at ha hb
    rw [hsch_eq k a b]
    by_cases hkA : k < cr.outerCells.length
    · rw [ite_eq_left hkA] at ha hb ⊢
      obtain ⟨h1, h2⟩ := hF.hChA_lk k hkA a ha b hb
      exact ⟨fun hab => (chordLookup10_remap chA surfCh fA (hA03 k hkA) (hA49 k hkA)).trans
          (congrArg fA (h1 hab)),
        (lpChordLookup10_remap chA surfCh fA (hA03 k hkA) (hA49 k hkA)).trans (congrArg fA h2)⟩
    · rw [ite_eq_right hkA] at ha hb ⊢
      have hkR : k - cr.outerCells.length < rc2.rectCells.length := by
        rw [hSurfLen] at hk; wr_omega
      obtain ⟨h1, h2⟩ := hF.hChR_lk (k - cr.outerCells.length) hkR a ha b hb
      exact ⟨fun hab => (chordLookup10_remap chR surfCh fR (hR03 k hk hkA)
          (hR49 k hk hkA)).trans (congrArg fR (h1 hab)),
        (lpChordLookup10_remap chR surfCh fR (hR03 k hk hkA) (hR49 k hk hkA)).trans
          (congrArg fR h2)⟩
  -- Each of the six chord words is at most the number of a chord or of a face of the band.
  have hword : ∀ k < rb.surfCells.length, ∀ j, 4 ≤ j → j < 10 →
      surfCh.getD (10 * k + j) 0 < rb.M_ref.F := by
    intro k hk j hj4 hj10
    by_cases hkA : k < cr.outerCells.length
    · rw [hA49 k hkA j hj4 hj10]
      rcases hF.hChA_le k hkA j hj4 hj10 with ⟨a, ha, b, hb, hab, hle⟩ | hle
      · have hlt := hF.hSurfChLt k hk a (by rw [hports_k k hk, ite_eq_left hkA]; exact ha)
          b (by rw [hports_k k hk, ite_eq_left hkA]; exact hb) hab
        rw [hsch_eq, ite_eq_left hkA] at hlt
        exact lt_of_le_of_lt (hfA_mono hle) hlt
      · have hlt := hF.hSurfFaLt k hk
        have hkA' : k < (planarRefBandDet cr rc2).faceAs_A.length := by rw [hlenA]; exact hkA
        rw [hsfa_eq, List.getD_append _ _ _ _ (by rw [List.length_map]; exact hkA'),
          List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hkA'), List.getElem_map,
          ← List.getD_eq_getElem _ 0 hkA'] at hlt
        exact lt_of_le_of_lt (hfA_mono hle) hlt
    · rw [hR49 k hk hkA j hj4 hj10]
      have hkR : k - cr.outerCells.length < rc2.rectCells.length := by
        rw [hSurfLen] at hk; wr_omega
      rcases hF.hChR_le (k - cr.outerCells.length) hkR j hj4 hj10 with
        ⟨a, ha, b, hb, hab, hle⟩ | hle
      · have hlt := hF.hSurfChLt k hk a (by rw [hports_k k hk, ite_eq_right hkA]; exact ha)
          b (by rw [hports_k k hk, ite_eq_right hkA]; exact hb) hab
        rw [hsch_eq, ite_eq_right hkA] at hlt
        exact lt_of_le_of_lt (hfR_mono hle) hlt
      · have hkR' : k - cr.outerCells.length < (planarRefBandDet cr rc2).faceAs_R.length := by
          rw [hlenR]; exact hkR
        have hlt := hF.hSurfFaLt k hk
        rw [hsfa_eq, List.getD_append_right _ _ _ _ (by rw [List.length_map, hlenA]; wr_omega),
          List.length_map, hlenA,
          List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hkR'), List.getElem_map,
          ← List.getD_eq_getElem _ 0 hkR'] at hlt
        exact lt_of_le_of_lt (hfR_mono hle) hlt
  refine ⟨by rw [List.length_append, hAL, hRL, hSurfLen]; wr_omega,
    fun k hk a ha b hb hab => ⟨(hlk k hk a ha b hb).1 hab, (hlk k hk a ha b hb).2⟩,
    fun k hk a ha b hb => (hlk k hk a ha b hb).2, ?_⟩
  intro k hk z hz
  have hlen : surfCh.length = 10 * rb.surfCells.length := by
    rw [List.length_append, hAL, hRL, hSurfLen]; wr_omega
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  have hj6 : j < 6 := by simp at hj; wr_omega
  have hidx : 10 * k + (4 + j) < surfCh.length := by wr_omega
  simp only [List.getElem_take, List.getElem_drop]
  have hgd := List.getD_eq_getElem surfCh 0 hidx
  have heq : surfCh[10 * k + 4 + j]'(by wr_omega) = surfCh[10 * k + (4 + j)]'hidx := by
    congr 1; wr_omega
  rw [heq, ← hgd]
  exact hword k hk (4 + j) (by wr_omega) (by wr_omega)

end

/-! ## 1. `lpRunRefBandAddOff` -/

@[expose] public section

/-- Copy `len` words from `pSrc[sOff .. sOff + len)` into `pDst[dOff .. dOff + len)`, adding
`addVal` to each word. -/
wram_def lpRunRefBandAddOff (pSrc, sOff, len, addVal, pDst, dOff) {
  for i in 0 .. len {
    v := mem[pSrc + (sOff + i)]
    mem[pDst + (dOff + i)] := addVal + v
  }
  return 0
}

/-- Input of `lpRunRefBandAddOff`. -/
structure LpRunRefBandAddOffInput where
  src : List ℕ
  sOff : ℕ
  len : ℕ
  addVal : ℕ
  dst : List ℕ
  dOff : ℕ

/-- Specification of `lpRunRefBandAddOff`. -/
def lpRunRefBandAddOffSpec (w : ℕ) : Spec LpRunRefBandAddOffInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.sOff, x.len, x.addVal, pDst, x.dOff] ∧
        x.sOff + x.len ≤ x.src.length ∧ x.dOff + x.len ≤ x.dst.length ∧
        (∀ i < x.len, x.addVal + x.src.getD (x.sOff + i) 0 < 2 ^ w) ∧
        pSrc + x.src.length < 2 ^ w ∧ pDst + x.dst.length < 2 ^ w ∧
        x.addVal < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSrc x.src * Assn.list pDst x.dst
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.sOff, x.len, x.addVal, pDst, x.dOff] ∧ ret = 0⌝ *
      Assn.list pSrc x.src *
      Assn.list pDst (x.dst.take x.dOff ++
        ((x.src.drop x.sOff).take x.len).map (x.addVal + ·) ++ x.dst.drop (x.dOff + x.len))

/-- Cost of `lpRunRefBandAddOff`: `O(len + 1)`. -/
def lpRunRefBandAddOffCost (len : ℕ) : ℕ := 55 * len + 30

end

private lemma addOff_slice_set (src dst : List ℕ) (sOff dOff addVal i : ℕ)
    (hs : sOff + i < src.length) (hd : dOff + i < dst.length) :
    (dst.take dOff ++ ((src.drop sOff).take i).map (addVal + ·) ++ dst.drop (dOff + i)).set
      (dOff + i) (addVal + src[sOff + i]'hs) =
    dst.take dOff ++ ((src.drop sOff).take (i + 1)).map (addVal + ·) ++ dst.drop (dOff + (i + 1)) := by
  have h1 : (dst.take dOff).length = dOff := by rw [List.length_take]; wr_omega
  have h2 : (((src.drop sOff).take i).map (addVal + ·)).length = i := by
    rw [List.length_map, List.length_take, List.length_drop]; wr_omega
  have hlen : (dst.take dOff ++ ((src.drop sOff).take i).map (addVal + ·)).length = dOff + i := by
    rw [List.length_append, h1, h2]
  have hdrop : dst.drop (dOff + i) = (dst[dOff + i]'hd) :: dst.drop (dOff + (i + 1)) := by
    rw [show dOff + (i + 1) = dOff + i + 1 by wr_omega]
    exact List.drop_eq_getElem_cons hd
  have htake : (src.drop sOff).take (i + 1) =
      (src.drop sOff).take i ++ [src[sOff + i]'hs] := by
    have hi : i < (src.drop sOff).length := by rw [List.length_drop]; wr_omega
    rw [List.take_succ_eq_append_getElem hi, List.getElem_drop]
  rw [hdrop, List.set_append, ite_eq_right (by wr_omega), hlen, Nat.sub_self,
    List.set_cons_zero, htake, List.map_append, List.map_singleton]
  simp only [List.append_assoc, List.singleton_append]

public theorem lpRunRefBandAddOff_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunRefBandAddOff) :
    Meets w p fn ((lpRunRefBandAddOffSpec w).withCost fun x _ => lpRunRefBandAddOffCost x.len) := by
  sep_enter x with hs hd hval hpSrc hpDst hadd hw
  rcases x with ⟨src, sOff, len, addVal, dst, dOff⟩
  dsimp only [lpRunRefBandAddOffCost] at *
  sep_apply (show Assn.list pDst dst =
      Assn.list pDst (dst.take dOff ++ ((src.drop sOff).take 0).map (addVal + ·) ++ dst.drop (dOff + 0)) by
    simp)
  sep_for (fun i (v0 : ℕ) =>
    ⟨[pSrc, sOff, len, addVal, pDst, dOff, i, v0],
     i ≤ len, 45 * (len - i) + 4,
     [Assn.list pSrc src,
      Assn.list pDst (dst.take dOff ++ ((src.drop sOff).take i).map (addVal + ·) ++ dst.drop (dOff + i))]⟩)
    with v0
  · have hi : i < len := by wr_omega
    have hsi : sOff + i < src.length := by wr_omega
    have hdi : dOff + i < dst.length := by wr_omega
    have hval_i : addVal + src[sOff + i]'hsi < 2 ^ w := by
      have h := hval i hi
      rwa [List.getD_eq_getElem _ _ hsi] at h
    have hcurL : (dst.take dOff ++ ((src.drop sOff).take i).map (addVal + ·) ++ dst.drop (dOff + i)).length =
        dst.length := by
      simp only [List.length_append, List.length_take, List.length_map, List.length_drop]; wr_omega
    sep_step
    subst v
    have hset := addOff_slice_set src dst sOff dOff addVal i hsi hdi
    sep_run
  · sep_run

/-! ## 2. `lpRunRefBandRemapChords` -/

@[expose] public section

/-- Remap `nc` consecutive rows of a 10-word chord table at `pCh` through `pMap` into `qCh`
starting at row `dstRow0`. -/
wram_def lpRunRefBandRemapChords (remapRow : ℕ) (pCh, nc, pMap, qCh, dstRow0) {
  for k in 0 .. nc {
    u := remapRow(pCh, k, pMap, qCh, dstRow0 + k)
  }
  return 0
}

/-- Input of `lpRunRefBandRemapChords`. -/
structure LpRunRefBandRemapChordsInput where
  chTab : List ℕ
  nc : ℕ
  otn : List ℕ
  pref : List ℕ
  dstRow0 : ℕ
  mRem : ℕ

/-- Specification of `lpRunRefBandRemapChords`. -/
def lpRunRefBandRemapChordsSpec (w : ℕ) : Spec LpRunRefBandRemapChordsInput where
  pre := fun x args =>
    ⨆ (pCh : ℕ) (pMap : ℕ) (qCh : ℕ),
      ⌜args = [pCh, x.nc, pMap, qCh, x.dstRow0] ∧
        10 * x.nc ≤ x.chTab.length ∧
        x.pref.length = 10 * x.dstRow0 ∧
        10 * x.nc ≤ x.mRem ∧
        (∀ k < x.nc, ∀ z ∈ (x.chTab.drop (10 * k + 4)).take 6, z < x.otn.length) ∧
        pCh + x.chTab.length < 2 ^ w ∧
        pMap + x.otn.length < 2 ^ w ∧
        qCh + 10 * x.dstRow0 + x.mRem < 2 ^ w ∧
        10 * (x.dstRow0 + x.nc) + 10 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCh x.chTab *
      Assn.list pMap x.otn *
      Assn.list qCh (x.pref ++ List.replicate x.mRem 0)
  post := fun x args ret =>
    ⨆ (pCh : ℕ) (pMap : ℕ) (qCh : ℕ),
      ⌜args = [pCh, x.nc, pMap, qCh, x.dstRow0] ∧ ret = 0⌝ *
      Assn.list pCh x.chTab *
      Assn.list pMap x.otn *
      Assn.list qCh ((x.pref ++ lpRunRefBandRemapTab x.otn x.chTab x.nc) ++
        List.replicate (x.mRem - 10 * x.nc) 0)

/-- Cost of `lpRunRefBandRemapChords`: `O(nc + 1)`. -/
def lpRunRefBandRemapChordsCost (nc : ℕ) : ℕ := 600 * nc + 40

end

public theorem lpRunRefBandRemapChords_meets {w : ℕ} {p : Program} {fn remapRow : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandRemapChords remapRow))
    (hrm : Meets w p remapRow ((lpRemapChordRowSpec w).withCost fun _ _ => lpRemapChordRowCost)) :
    Meets w p fn ((lpRunRefBandRemapChordsSpec w).withCost fun x _ =>
      lpRunRefBandRemapChordsCost x.nc) := by
  sep_enter x with hchL hprefL hmRem hbd hpCh hpMap hqCh h10w hw
  rcases x with ⟨chTab, nc, otn, pref, dstRow0, mRem⟩
  dsimp only [lpRunRefBandRemapChordsCost] at *
  sep_apply (show Assn.list qCh (pref ++ List.replicate mRem 0) =
      Assn.list qCh ((pref ++ lpRunRefBandRemapTab otn chTab 0) ++
        List.replicate (mRem - 10 * 0) 0) by simp [lpRunRefBandRemapTab])
  sep_for (fun k (u0 : ℕ) =>
    ⟨[pCh, nc, pMap, qCh, dstRow0, k, u0],
     k ≤ nc, 590 * (nc - k) + 4,
     [Assn.list pCh chTab, Assn.list pMap otn,
      Assn.list qCh ((pref ++ lpRunRefBandRemapTab otn chTab k) ++
        List.replicate (mRem - 10 * k) 0)]⟩) with u0
  · have hk : k < nc := by wr_omega
    have htabL : (lpRunRefBandRemapTab otn chTab k).length = 10 * k :=
      lpRunRefBandRemapTab_length (by wr_omega)
    have hprefK : (pref ++ lpRunRefBandRemapTab otn chTab k).length = 10 * (dstRow0 + k) := by
      rw [List.length_append, hprefL, htabL]; wr_omega
    have hsucc : lpRunRefBandRemapTab otn chTab (k + 1) =
        lpRunRefBandRemapTab otn chTab k ++ lpRemapRow10 otn chTab k := by
      unfold lpRunRefBandRemapTab
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    -- chord row `k` entries are valid indices in `otn`
    have hbd_k : ∀ z ∈ (chTab.drop (10 * k + 4)).take 6, z < otn.length := hbd k hk
    sep_step from (⟨chTab, k, otn, pref ++ lpRunRefBandRemapTab otn chTab k,
      dstRow0 + k, mRem - 10 * k⟩ : RemapChordRowInput)
    have hre : (pref ++ lpRunRefBandRemapTab otn chTab k ++ lpRemapRow10 otn chTab k) ++
        List.replicate (mRem - 10 * k - 10) 0 =
        (pref ++ lpRunRefBandRemapTab otn chTab (k + 1)) ++
          List.replicate (mRem - 10 * (k + 1)) 0 := by
      rw [show mRem - 10 * k - 10 = mRem - 10 * (k + 1) by wr_omega, hsucc]
      simp only [List.append_assoc]
    rw [hre]
    dsimp only [lpRemapChordRowCost]
    wr_omega
  · sep_run

/-! ## 3. `lpRunRefBandInitBase`: initialize `planarBaseT1` and `planarBaseVCls` -/

@[expose] public section

/-- Write the 24-word constant tables `planarBaseT1` at `pT1` and `planarBaseVCls` at `pVCls`. -/
wram_def lpRunRefBandInitBase (pT1, pVCls) {
  mem[pT1 + 0] := 13; mem[pT1 + 1] := 4; mem[pT1 + 2] := 23; mem[pT1 + 3] := 18
  mem[pT1 + 4] := 1; mem[pT1 + 5] := 8; mem[pT1 + 6] := 16; mem[pT1 + 7] := 17
  mem[pT1 + 8] := 5; mem[pT1 + 9] := 12; mem[pT1 + 10] := 19; mem[pT1 + 11] := 22
  mem[pT1 + 12] := 9; mem[pT1 + 13] := 0; mem[pT1 + 14] := 20; mem[pT1 + 15] := 21
  mem[pT1 + 16] := 6; mem[pT1 + 17] := 7; mem[pT1 + 18] := 3; mem[pT1 + 19] := 10
  mem[pT1 + 20] := 14; mem[pT1 + 21] := 15; mem[pT1 + 22] := 11; mem[pT1 + 23] := 2
  mem[pVCls + 0] := 0; mem[pVCls + 1] := 1; mem[pVCls + 2] := 0; mem[pVCls + 3] := 1
  mem[pVCls + 4] := 1; mem[pVCls + 5] := 2; mem[pVCls + 6] := 1; mem[pVCls + 7] := 2
  mem[pVCls + 8] := 2; mem[pVCls + 9] := 3; mem[pVCls + 10] := 2; mem[pVCls + 11] := 3
  mem[pVCls + 12] := 3; mem[pVCls + 13] := 0; mem[pVCls + 14] := 3; mem[pVCls + 15] := 0
  mem[pVCls + 16] := 1; mem[pVCls + 17] := 2; mem[pVCls + 18] := 1; mem[pVCls + 19] := 2
  mem[pVCls + 20] := 3; mem[pVCls + 21] := 0; mem[pVCls + 22] := 3; mem[pVCls + 23] := 0
  return 0
}

/-- Specification of `lpRunRefBandInitBase`. -/
def lpRunRefBandInitBaseSpec (w : ℕ) : Spec Unit where
  pre := fun _ args =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ pT1 + 24 < 2 ^ w ∧ pVCls + 24 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.free pT1 24 * Assn.free pVCls 24
  post := fun _ args ret =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ ret = 0⌝ *
      Assn.list pT1 planarBaseT1 * Assn.list pVCls planarBaseVCls

/-- Cost of `lpRunRefBandInitBase`: constant `300`. -/
def lpRunRefBandInitBaseCost : ℕ := 300

end

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandInitBase_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunRefBandInitBase) :
    Meets w p fn ((lpRunRefBandInitBaseSpec w).withCost fun _ _ => lpRunRefBandInitBaseCost) := by
  sep_enter _ with hpT1 hpVCls hw24
  dsimp only [lpRunRefBandInitBaseCost]
  sep_apply (show Assn.free pT1 24 = Assn.list pT1 (List.replicate 24 0) from rfl)
  sep_apply (show Assn.free pVCls 24 = Assn.list pVCls (List.replicate 24 0) from rfl)
  sep_run

end MinorDecomp
