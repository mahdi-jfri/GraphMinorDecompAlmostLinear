/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainSpecs
public import MinorDecomp.Nest.BandAlgoPlanarRunMainFootprintBase
public import Mathlib.Computability.Partrec
import MinorDecomp.Nest.BandAlgoPlanarCertMain
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Facts for the Stage (f) Wrapper (`BandAlgoPlanarRunPackMainFacts`)

Derives the pure facts and word-size bounds required by Stage (f) (`lpRunPack` / `lpRunPackMain`)
directly from the preconditions of `lpRunMainPackSpec`, and gives an explicit linear bound on
`lpRunPackMainSpace` and `lpRunPackMainCost` in terms of `I.n`, `I.enc.length`, and the Stage (c)
table footprint `lpRefBandTabsCard`:

1. `lpRunPackFacts_of_pre`: derives `LpRunPackFacts I st` from `I.Pre lemma107PlanarD` and
   `∃ cc srem, PlanarStripPost … st`.
2. `lpRunPackBounds_of_pre`: derives `LpRunPackBounds I st w` from `I.Pre lemma107PlanarD`,
   `∃ cc srem, PlanarStripPost … st`, `inPtr + I.enc.length < 2 ^ w`, and
   `hp + lpRunPackMainSpace I st + rem < 2 ^ w`.
3. `lpRunPackCapC`, `lpRunPackCapC_computable`, `lpRunPackMain_space_cost_le`, and
   `lpRunPackMain_budget_le_planarPictureCost`: explicit linear bounds on `lpRunPackMainSpace I st`
   and `lpRunPackMainCost I st` from `lpRefBandTabsCard I st surfCh`, for use by
   `bandPlanarPictureRun`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Unconditional Helper Lemmas -/

private lemma lpPeelSphereDet_faceLen (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    let sp := lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other
    sp.faceAs.length = sp.cells.length ∧ sp.faceBs.length = sp.cells.length := by
  dsimp only [lpPeelSphereDet]
  split_ifs <;> simp

private lemma lcPeelDet_F_le (M : NodeMap) (C : List (Fin M.F)) (f_side : Fin M.F) :
    (lcPeelDet M C f_side).1.F ≤ M.F := by
  unfold lcPeelDet concretePeelMap keptFlagsBySide
  dsimp only
  exact (List.length_filter_le _ _).trans (by simp)

private lemma lpPeelSphereDet_F_le (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    (lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other).M.F ≤ rb.M_ref.F := by
  dsimp only [lpPeelSphereDet]
  split_ifs <;> first | exact lcPeelDet_F_le _ _ _ | exact Nat.le_refl _

private lemma filterMap_cells_flat_le {cells : List Cell} {p : ℕ → Bool} {f : ℕ → ℕ} :
    let kept := ((List.range cells.length).filter p).map fun k =>
      let c := cells.getD k emptyCell
      Cell.mk c.ports c.verts c.edges (f k)
    kept.length ≤ cells.length ∧
    (kept.map Cell.ports).flatten.length ≤ (cells.map Cell.ports).flatten.length ∧
    (kept.map Cell.verts).flatten.length ≤ (cells.map Cell.verts).flatten.length ∧
    (kept.map Cell.edges).flatten.length ≤ (cells.map Cell.edges).flatten.length := by
  dsimp only
  have hlen : (((List.range cells.length).filter p).map fun k =>
      let c := cells.getD k emptyCell
      Cell.mk c.ports c.verts c.edges (f k)).length ≤ cells.length := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hflat : ∀ (g : Cell → List ℕ),
      (∀ ps vs es fc, g (Cell.mk ps vs es fc) = g (Cell.mk ps vs es 0)) →
      ((((List.range cells.length).filter p).map fun k =>
        let c := cells.getD k emptyCell
        Cell.mk c.ports c.verts c.edges (f k)).map g).flatten.length ≤
      (cells.map g).flatten.length := fun g hg => by
    have haux : ∀ l : List ℕ,
        (((l.filter p).map fun k =>
          let c := cells.getD k emptyCell
          Cell.mk c.ports c.verts c.edges (f k)).map g).flatten.length ≤
        ((l.map fun k => cells.getD k emptyCell).map g).flatten.length := by
      intro l
      induction l with
      | nil => simp
      | cons k rest ih =>
        simp only [List.filter_cons, List.map_cons, List.flatten_cons, List.length_append]
        cases p k with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only at ih; wr_omega
        | true =>
          simp only [↓reduceIte, List.map_cons, List.flatten_cons, List.length_append]
          have hgc : g (Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
              (cells.getD k emptyCell).edges (f k)) = g (cells.getD k emptyCell) := by
            cases cells.getD k emptyCell; simp [hg]
          rw [hgc]; dsimp only at ih; wr_omega
    have hmap : (List.range cells.length).map (fun k => cells.getD k emptyCell) = cells := by
      apply List.ext_getElem (by simp)
      intro i _ h2
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem cells emptyCell h2
    have h := haux (List.range cells.length)
    rwa [hmap] at h
  exact ⟨hlen, hflat Cell.ports (fun _ _ _ _ => rfl), hflat Cell.verts (fun _ _ _ _ => rfl),
    hflat Cell.edges (fun _ _ _ _ => rfl)⟩

private lemma lpPeelSphereDet_cells_le (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    let sp := lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other
    sp.cells.length ≤ rb.surfCells.length ∧
    (sp.cells.map Cell.ports).flatten.length ≤ (rb.surfCells.map Cell.ports).flatten.length ∧
    (sp.cells.map Cell.verts).flatten.length ≤ (rb.surfCells.map Cell.verts).flatten.length ∧
    (sp.cells.map Cell.edges).flatten.length ≤ (rb.surfCells.map Cell.edges).flatten.length := by
  dsimp only [lpPeelSphereDet]
  split_ifs with hout hfo
  · rw [List.map_map]; exact filterMap_cells_flat_le
  · rw [List.map_map]; exact filterMap_cells_flat_le
  · simp

private lemma lpPeelSphereDet_topList_len_le (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    let sp := lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other
    sp.topList.length ≤ (sp.Γ.getD (3 * n + 1) []).length := by
  dsimp only [lpPeelSphereDet]
  split_ifs <;> simp

private lemma cells_encode_flatten_len (cs : List Cell) :
    (cs.map Cell.encode).flatten.length =
      4 * cs.length + (cs.map Cell.ports).flatten.length +
        (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, Cell.encode, encList]
    wr_omega

private lemma cells_flatMap_encode_eq (cs : List Cell) :
    (cs.flatMap Cell.encode).length = (cs.map Cell.encode).flatten.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [ih]

private lemma nodeMap_encode_len (M : NodeMap) : M.encode.length = 4 * M.F + 1 := by
  simp [NodeMap.encode, Map.encode]; wr_omega

private lemma rendition_encode_len (R : Rendition) :
    R.encode.length = 4 * R.map.F + 4 + (R.cells.flatMap Cell.encode).length := by
  have h1 : R.encode.length = R.map.encode.length + 3 + (R.cells.flatMap Cell.encode).length := by
    simp [Rendition.encode, List.length_append]; wr_omega
  rw [nodeMap_encode_len] at h1; wr_omega

private lemma rendition_cells_le_encode (R : Rendition) : R.cells.length ≤ R.encode.length := by
  have h1 := rendition_encode_len R
  rw [cells_flatMap_encode_eq, cells_encode_flatten_len] at h1
  wr_omega

/-! ## 2. Pipeline Projection Lemmas -/

section StageProj

attribute [local irreducible] lcPeelDet lpPeelSphereDet

private lemma planarSpheresHostDet_sphs (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    let sh := planarSpheresHostDet I rc2 rb cyc
    sh.sph0 = lpPeelSphereDet I.S.graph I.n rb rb.f_open1
      (bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1) cyc.D1 cyc.Γ1
      (cyc.Γ2.getD (3 * I.n + 1) []) ∧
    sh.sph1 = lpPeelSphereDet I.S.graph I.n rb rb.f_open2
      (bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2) cyc.D2 cyc.Γ2
      (cyc.Γ1.getD (3 * I.n + 1) []) := by
  dsimp only [planarSpheresHostDet]
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [hout, ↓reduceDIte]
    by_cases hout1 : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
        ⟨rb.outer_ref, hout⟩).2.2.1.getD rb.outer_ref 0 <
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
        ⟨rb.outer_ref, hout⟩).1.F
    · simp only [hout1, ↓reduceDIte]; exact ⟨trivial, trivial⟩
    · simp only [hout1, ↓reduceDIte]; exact ⟨trivial, trivial⟩
  · simp only [hout, ↓reduceDIte]; exact ⟨trivial, trivial⟩

private lemma planarSpheresHostDet_host_enc_le (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) {R : ℕ}
    (hF : rb.M_ref.F ≤ R) (hnc : rb.surfCells.length ≤ R)
    (hpF : (rb.surfCells.map Cell.ports).flatten.length ≤ R)
    (hvF : (rb.surfCells.map Cell.verts).flatten.length ≤ R)
    (heF : (rb.surfCells.map Cell.edges).flatten.length ≤ R)
    (ht0 : (planarSpheresHostDet I rc2 rb cyc).sph0.topList.length ≤ R)
    (ht1 : (planarSpheresHostDet I rc2 rb cyc).sph1.topList.length ≤ R) :
    (planarSpheresHostDet I rc2 rb cyc).host.encode.length ≤ 15 * R + 12 := by
  obtain ⟨hs0, hs1⟩ := planarSpheresHostDet_sphs I rc2 rb cyc
  rw [hs0] at ht0; rw [hs1] at ht1
  rw [rendition_encode_len]
  dsimp only [planarSpheresHostDet]
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [hout, ↓reduceDIte]
    wr_set pl1 := lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
      ⟨rb.outer_ref, hout⟩
    by_cases hout1 : pl1.2.2.1.getD rb.outer_ref 0 < pl1.1.F
    · simp only [hout1, ↓reduceDIte]
      wr_set pl2 := lcPeelDet pl1.1
        (lcFlagsFin pl1.1 ((cyc.Γ2.getD (3 * I.n + 1) []).map fun z => pl1.2.2.1.getD z 0))
        ⟨pl1.2.2.1.getD rb.outer_ref 0, hout1⟩
      have hMF : pl2.1.F ≤ rb.M_ref.F := (lcPeelDet_F_le _ _ _).trans (lcPeelDet_F_le _ _ _)
      let pCell : ℕ → Bool := fun k =>
        decide (pl1.2.1.getD (rb.surfFaceAs.getD k 0) 0 = 1 ∧
          pl2.2.1.getD (pl1.2.2.1.getD (rb.surfFaceAs.getD k 0) 0) 0 = 1)
      let fCell : ℕ → ℕ := fun k =>
        pl2.2.2.1.getD (pl1.2.2.1.getD (rb.surfFaceAs.getD k 0) 0) 0
      obtain ⟨hocL, hocP, hocV, hocE⟩ := @filterMap_cells_flat_le rb.surfCells pCell fCell
      have hout_enc : ((((List.range rb.surfCells.length).filter pCell).map fun k =>
          let c := rb.surfCells.getD k emptyCell
          Cell.mk c.ports c.verts c.edges (fCell k)).flatMap Cell.encode).length ≤ 7 * R := by
        rw [cells_flatMap_encode_eq, cells_encode_flatten_len]
        wr_omega
      change 4 * pl2.1.F + 4 + (((((List.range rb.surfCells.length).filter pCell).map fun k =>
          let c := rb.surfCells.getD k emptyCell
          Cell.mk c.ports c.verts c.edges (fCell k)) ++
        [Cell.mk (lpPeelSphereDet I.S.graph I.n rb rb.f_open1
            (bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1) cyc.D1 cyc.Γ1
            (cyc.Γ2.getD (3 * I.n + 1) [])).topList
          (lpPeelSphereDet I.S.graph I.n rb rb.f_open1
            (bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1) cyc.D1 cyc.Γ1
            (cyc.Γ2.getD (3 * I.n + 1) [])).topList [] (pl2.2.2.1.getD pl1.2.2.2 0),
         Cell.mk (lpPeelSphereDet I.S.graph I.n rb rb.f_open2
            (bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2) cyc.D2 cyc.Γ2
            (cyc.Γ1.getD (3 * I.n + 1) [])).topList
          (lpPeelSphereDet I.S.graph I.n rb rb.f_open2
            (bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2) cyc.D2 cyc.Γ2
            (cyc.Γ1.getD (3 * I.n + 1) [])).topList [] pl2.2.2.2]).flatMap Cell.encode).length ≤
        15 * R + 12
      rw [List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        Cell.encode, encList, List.length_cons, List.length_nil]
      dsimp only at hout_enc
      wr_omega
    · simp only [hout1, ↓reduceDIte]; simp; wr_omega
  · simp only [hout, ↓reduceDIte]; simp; wr_omega

end StageProj

private lemma rect_selAll_len (I : Lemma107PlanarInput) (cr : PlanarCropDet) (st : PlanarStripOut) :
    (planarRectDet I cr st).selAll.length = 8 * I.n := by
  simp [planarRectDet]

section PicProj

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet
  planarSpheresHostDet lcPeelDet lpPeelSphereDet

private lemma pic_cr_eq (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).cr = planarCropDet I := rfl

private lemma pic_rc2_eq (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).rc2 = planarRectDet I (planarCropDet I) st := rfl

private lemma pic_sh_eq (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).sh =
      planarSpheresHostDet I (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
        (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
          (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))) := rfl

private lemma pic_basic_lens (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    let pic := planarPictureDet I st
    pic.voutMask.length = I.S.graph.n ∧
    pic.eoutMask.length = I.S.graph.m ∧
    pic.cut0.length = I.nG ⟨0, by decide⟩ ∧
    pic.cut1.length = I.nG ⟨1, by decide⟩ ∧
    pic.join0.length = pic.cut0.length ∧
    pic.enter0.length = pic.cut0.length ∧
    pic.join1.length = pic.cut1.length ∧
    pic.enter1.length = pic.cut1.length ∧
    pic.sel.length = I.n := by
  have hselAll := rect_selAll_len I (planarCropDet I) st
  simp only [planarPictureDet, bandVoutMaskDet, bandEoutMaskDet, bandSelDet,
    List.length_ofFn, List.length_replicate, List.length_take, List.length_drop, hselAll]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, by wr_omega⟩

private lemma pic_sph_faceLens (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    let pic := planarPictureDet I st
    pic.sh.sph0.faceAs.length = pic.sh.sph0.cells.length ∧
    pic.sh.sph0.faceBs.length = pic.sh.sph0.cells.length ∧
    pic.sh.sph1.faceAs.length = pic.sh.sph1.cells.length ∧
    pic.sh.sph1.faceBs.length = pic.sh.sph1.cells.length := by
  have hsh := pic_sh_eq I st
  obtain ⟨hs0, hs1⟩ := planarSpheresHostDet_sphs I (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)))
  dsimp only
  rw [hsh, hs0, hs1]
  exact ⟨(lpPeelSphereDet_faceLen ..).1, (lpPeelSphereDet_faceLen ..).2,
    (lpPeelSphereDet_faceLen ..).1, (lpPeelSphereDet_faceLen ..).2⟩

private lemma pic_sph_peel_bounds (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    let rb := planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)
    let sh := (planarPictureDet I st).sh
    sh.sph0.M.F ≤ rb.M_ref.F ∧
    sh.sph1.M.F ≤ rb.M_ref.F ∧
    sh.sph0.cells.length ≤ rb.surfCells.length ∧
    (sh.sph0.cells.map Cell.ports).flatten.length ≤ (rb.surfCells.map Cell.ports).flatten.length ∧
    (sh.sph0.cells.map Cell.verts).flatten.length ≤ (rb.surfCells.map Cell.verts).flatten.length ∧
    (sh.sph0.cells.map Cell.edges).flatten.length ≤ (rb.surfCells.map Cell.edges).flatten.length ∧
    sh.sph1.cells.length ≤ rb.surfCells.length ∧
    (sh.sph1.cells.map Cell.ports).flatten.length ≤ (rb.surfCells.map Cell.ports).flatten.length ∧
    (sh.sph1.cells.map Cell.verts).flatten.length ≤ (rb.surfCells.map Cell.verts).flatten.length ∧
    (sh.sph1.cells.map Cell.edges).flatten.length ≤ (rb.surfCells.map Cell.edges).flatten.length ∧
    sh.sph0.topList.length ≤ (sh.sph0.Γ.getD (3 * I.n + 1) []).length ∧
    sh.sph1.topList.length ≤ (sh.sph1.Γ.getD (3 * I.n + 1) []).length := by
  have hsh := pic_sh_eq I st
  obtain ⟨hs0, hs1⟩ := planarSpheresHostDet_sphs I (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)))
  dsimp only
  rw [hsh, hs0, hs1]
  exact ⟨lpPeelSphereDet_F_le .., lpPeelSphereDet_F_le ..,
    (lpPeelSphereDet_cells_le ..).1, (lpPeelSphereDet_cells_le ..).2.1,
    (lpPeelSphereDet_cells_le ..).2.2.1, (lpPeelSphereDet_cells_le ..).2.2.2,
    (lpPeelSphereDet_cells_le ..).1, (lpPeelSphereDet_cells_le ..).2.1,
    (lpPeelSphereDet_cells_le ..).2.2.1, (lpPeelSphereDet_cells_le ..).2.2.2,
    lpPeelSphereDet_topList_len_le .., lpPeelSphereDet_topList_len_le ..⟩

end PicProj

/-! ## 3. Combinatorial Length Bounds for Sphere Words -/

private lemma nodup_lt_length_le {N : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < N) :
    l.length ≤ N := by
  classical
  have hsub : l.toFinset ⊆ Finset.range N := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
  exact hc

private lemma map_isCycle_length_le {M : Map} {C : List (Fin M.F)} (hC : M.IsCycle C) :
    C.length ≤ M.F := by
  classical
  have hnd : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hij' : C[i] = C[j] := hij
    have hsv : M.SameVertex C[i] C[j] := by
      rw [hij']
      exact M.sameVertex_refl C[j]
    exact hC.2.1 i j hne hsv
  have hc : C.toFinset.card ≤ Fintype.card (Fin M.F) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hc
  exact hc

private lemma bandSphere_ports_len_le {G : Graph} {n : ℕ} (B : BandSphere G n) :
    B.ports.length ≤ G.n := by
  apply nodup_lt_length_le B.ports_nodup
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨x, _, pos, _, _, hlab⟩ := B.ports_app
  exact B.nodes_lt _ ⟨B.M.faceStep^[pos ⟨i, hi⟩] x, hlab ⟨i, hi⟩⟩

private lemma lpRefWords_flatten_le (sp : PlanarSphereDet)
    (hord : ∀ c ∈ sp.cells, c.ports.length ≤ 3) :
    ((List.range sp.cells.length).map (lpRefWords sp)).flatten.length ≤ 11 * sp.cells.length := by
  have hrow : ∀ k < sp.cells.length, (lpRefWords sp k).length ≤ 11 := fun k hk => by
    unfold lpRefWords
    rw [List.getD_eq_getElem _ _ hk]
    have hp : (sp.cells[k]'hk).ports.length ≤ 3 := hord _ (List.getElem_mem hk)
    have hfm : ∀ (l₁ l₂ : List ℕ) (f : ℕ → ℕ → ℕ),
        (l₁.flatMap fun a => l₂.map fun b => f a b).length = l₁.length * l₂.length := by
      intro l₁ l₂ f
      induction l₁ with
      | nil => simp
      | cons _ _ ih => simp [ih, Nat.succ_mul]; wr_omega
    simp only [List.length_append, List.length_cons, List.length_nil, hfm]
    wr_nlinarith
  have haux : ∀ l : List ℕ, (∀ k ∈ l, k < sp.cells.length) →
      (l.map (lpRefWords sp)).flatten.length ≤ 11 * l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons k rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have h1 := hrow k (hl k (by simp))
      have h2 := ih (fun j hj => hl j (by simp [hj]))
      wr_omega
  simpa using haux (List.range sp.cells.length) (fun k hk => List.mem_range.mp hk)

private lemma list_flatten_len_le {α : Type*} (l : List (List α)) (B : ℕ)
    (h : ∀ x ∈ l, x.length ≤ B) : l.flatten.length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    wr_omega

private lemma map_flatten_len_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.map f).flatten.length ≤ l.length * B := by
  have h1 := list_flatten_len_le (l.map f) B (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx)
  simpa using h1

private lemma sphereWords_len_le_of_cert {G : Graph} {n E R : ℕ} {sp : PlanarSphereDet}
    {B : BandSphere G n}
    (hGn : G.n ≤ E)
    (hM : B.M = sp.M) (hports : B.ports = sp.ports) (hcells : B.cells = sp.cells)
    (hDΓ : ∀ i : Fin (3 * n + 2),
      B.D i = sp.D.getD i.1 ⟨[], []⟩ ∧ (B.Γ i).map Fin.val = sp.Γ.getD i.1 [])
    (hDL : sp.D.length = 3 * n + 2) (hΓL : sp.Γ.length = 3 * n + 2)
    (hMF : sp.M.F ≤ R) (hnc : sp.cells.length ≤ R)
    (hpF : (sp.cells.map Cell.ports).flatten.length ≤ R)
    (hvF : (sp.cells.map Cell.verts).flatten.length ≤ R)
    (heF : (sp.cells.map Cell.edges).flatten.length ≤ R) :
    (lpSphereWords sp).length ≤ (3 * n + 27) * R + (6 * n + 5) * E + 9 * n + 15 := by
  have hdecomp := lpSphereWords_length_decomp sp
  have hparts_len : (lpSphereParts sp).length =
      3 + 2 * sp.cells.length + 2 * sp.D.length + sp.Γ.length := by
    simp [lpSphereParts]; wr_omega
  have hMenc : sp.M.encode.length = 4 * sp.M.F + 1 := nodeMap_encode_len sp.M
  have hports_le : sp.ports.length ≤ E := by
    rw [← hports]; exact (bandSphere_ports_len_le B).trans hGn
  have hcells_enc : (sp.cells.map Cell.encode).flatten.length ≤ 7 * R := by
    rw [cells_encode_flatten_len]; wr_omega
  have hrefs : ((List.range sp.cells.length).map (lpRefWords sp)).flatten.length ≤ 11 * R := by
    have hord : ∀ c ∈ sp.cells, c.ports.length ≤ 3 := fun c hc =>
      B.cell_ord c (hcells.symm ▸ hc)
    exact (lpRefWords_flatten_le sp hord).trans (Nat.mul_le_mul_left 11 hnc)
  have hDv : (sp.D.map Cycle.verts).flatten.length ≤ (3 * n + 2) * E := by
    rw [← hDL]
    apply map_flatten_len_le
    intro D hD
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
    have hi' : i < 3 * n + 2 := hDL ▸ hi
    have hDeq : sp.D[i]'hi = B.D ⟨i, hi'⟩ := by
      rw [(hDΓ ⟨i, hi'⟩).1, List.getD_eq_getElem _ _ hi]
    rw [hDeq]
    have hcyc := B.D_cyc ⟨i, hi'⟩
    exact (nodup_lt_length_le hcyc.2.2.1 hcyc.2.2.2.2.1).trans hGn
  have hDe : (sp.D.map Cycle.edges).flatten.length ≤ (3 * n + 2) * E := by
    rw [← hDL]
    apply map_flatten_len_le
    intro D hD
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
    have hi' : i < 3 * n + 2 := hDL ▸ hi
    have hDeq : sp.D[i]'hi = B.D ⟨i, hi'⟩ := by
      rw [(hDΓ ⟨i, hi'⟩).1, List.getD_eq_getElem _ _ hi]
    rw [hDeq]
    have hcyc := B.D_cyc ⟨i, hi'⟩
    rw [hcyc.2.1]
    exact (nodup_lt_length_le hcyc.2.2.1 hcyc.2.2.2.2.1).trans hGn
  have hΓf : sp.Γ.flatten.length ≤ (3 * n + 2) * R := by
    rw [← hΓL]
    apply list_flatten_len_le
    intro γ hγ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hγ
    have hi' : i < 3 * n + 2 := hΓL ▸ hi
    have hγeq : sp.Γ[i]'hi = (B.Γ ⟨i, hi'⟩).map Fin.val := by
      rw [(hDΓ ⟨i, hi'⟩).2, List.getD_eq_getElem _ _ hi]
    rw [hγeq, List.length_map]
    exact ((map_isCycle_length_le (B.Γ_cyc ⟨i, hi'⟩)).trans_eq
      (congrArg (fun M : NodeMap => M.F) hM)).trans hMF
  have hR_sum : (3 * n + 2) * R + 25 * R = (3 * n + 27) * R := by ring
  have hE_sum : (3 * n + 2) * E + (3 * n + 2) * E + E = (6 * n + 5) * E := by ring
  wr_omega

/-! ## 4. Stage (f) Facts, Word-Size Bounds, and Linear Budget Cap -/

section MainPackFacts

attribute [local irreducible] planarPictureDet planarCropDet planarRectDet planarRefBandDet
  planarCyclesDet planarSpheresHostDet lcPeelDet lpPeelSphereDet

public section

/-- Derives `LpRunPackFacts I st` directly from `I.Pre lemma107PlanarD` and `PlanarStripPost`. -/
theorem lpRunPackFacts_of_pre {I : Lemma107PlanarInput} {st : PlanarStripOut}
    (hpre : I.Pre lemma107PlanarD)
    (hst : ∃ (cc : PlanarCropCert I) (srem : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st) :
    LpRunPackFacts I st := by
  obtain ⟨cc, srem, hpost⟩ := hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre cc hpost
  let cycc := planarCyclesDet_cert I cc bc
  obtain ⟨shc⟩ := planarSpheresHostDet_cert I cc bc cycc
  have hsh := pic_sh_eq I st
  have hrc2 := pic_rc2_eq I st
  obtain ⟨hvoutL, heoutL, _, _, hj0, he0, hj1, he1, _⟩ := pic_basic_lens I st
  obtain ⟨hfa0, hfb0, hfa1, hfb1⟩ := pic_sph_faceLens I st
  have hS0V : (planarPictureDet I st).sh.sph0.insideV =
      List.ofFn fun i => setMask I.S.graph.n ((shc.G'.sph ⟨0, by decide⟩).insideV i) := by
    rw [hsh]; exact shc.hsph0_insideV
  have hS1V : (planarPictureDet I st).sh.sph1.insideV =
      List.ofFn fun i => setMask I.S.graph.n ((shc.G'.sph ⟨1, by decide⟩).insideV i) := by
    rw [hsh]; exact shc.hsph1_insideV
  have hS0E : (planarPictureDet I st).sh.sph0.insideE =
      List.ofFn fun i => setMask I.S.graph.m ((shc.G'.sph ⟨0, by decide⟩).insideE i) := by
    rw [hsh]; exact shc.hsph0_insideE
  have hS1E : (planarPictureDet I st).sh.sph1.insideE =
      List.ofFn fun i => setMask I.S.graph.m ((shc.G'.sph ⟨1, by decide⟩).insideE i) := by
    rw [hsh]; exact shc.hsph1_insideE
  have hC0V : (planarPictureDet I st).sh.sph0.coreV =
      setMask I.S.graph.n (shc.G'.sph ⟨0, by decide⟩).coreV := by
    rw [hsh]; exact shc.hsph0_coreV
  have hC1V : (planarPictureDet I st).sh.sph1.coreV =
      setMask I.S.graph.n (shc.G'.sph ⟨1, by decide⟩).coreV := by
    rw [hsh]; exact shc.hsph1_coreV
  have hC0E : (planarPictureDet I st).sh.sph0.coreE =
      setMask I.S.graph.m (shc.G'.sph ⟨0, by decide⟩).coreE := by
    rw [hsh]; exact shc.hsph0_coreE
  have hC1E : (planarPictureDet I st).sh.sph1.coreE =
      setMask I.S.graph.m (shc.G'.sph ⟨1, by decide⟩).coreE := by
    rw [hsh]; exact shc.hsph1_coreE
  have hinV0 : (planarPictureDet I st).sh.sph0.insideV.length = 3 * I.n + 2 := by
    rw [hS0V, List.length_ofFn]
  have hinV1 : (planarPictureDet I st).sh.sph1.insideV.length = 3 * I.n + 2 := by
    rw [hS1V, List.length_ofFn]
  have hinE0 : (planarPictureDet I st).sh.sph0.insideE.length = 3 * I.n + 2 := by
    rw [hS0E, List.length_ofFn]
  have hinE1 : (planarPictureDet I st).sh.sph1.insideE.length = 3 * I.n + 2 := by
    rw [hS1E, List.length_ofFn]
  have hmem_setMask : ∀ {N : ℕ} {f : Fin (3 * I.n + 2) → Set ℕ} {v : List ℕ},
      v ∈ List.ofFn (fun i => setMask N (f i)) → v.length = N := by
    intro N f v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    simp [setMask]
  have hlens : (PlanarBandPackInput.ofDet I st).ValidLens := by
    dsimp only [PlanarBandPackInput.ValidLens, PlanarBandPackInput.ofDet]
    refine ⟨?_, hvoutL, heoutL, hj0, he0, hj1, he1, by wr_omega, by wr_omega,
      fun v hv => hmem_setMask (hS0V ▸ hv), fun v hv => hmem_setMask (hS1V ▸ hv),
      fun e he => hmem_setMask (hS0E ▸ he), fun e he => hmem_setMask (hS1E ▸ he),
      by rw [hC0V]; simp [setMask], by rw [hC1V]; simp [setMask],
      by rw [hC0E]; simp [setMask], by rw [hC1E]; simp [setMask]⟩
    rw [hrc2]; exact lpRect_zMask_len I st
  exact ⟨hlens, hfa0, hfb0, hfa1, hfb1, hinV0, hinV1⟩

/-- Derives `LpRunPackBounds I st w` directly from `I.Pre lemma107PlanarD`, `PlanarStripPost`, and
the input/heap address bounds of `lpRunMainPackSpec`. -/
theorem lpRunPackBounds_of_pre {w : ℕ} {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {inPtr hp rem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : ∃ (cc : PlanarCropCert I) (srem : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hinFit : inPtr + I.enc.length < 2 ^ w)
    (hhpFit : hp + lpRunPackMainSpace I st + rem < 2 ^ w) :
    LpRunPackBounds I st w := by
  obtain ⟨cc, srem, hpost⟩ := hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre cc hpost
  let cycc := planarCyclesDet_cert I cc bc
  obtain ⟨shc⟩ := planarSpheresHostDet_cert I cc bc cycc
  have hsh := pic_sh_eq I st
  have hcr := pic_cr_eq I st
  have hB := planarInputBounds I
  have hsp_lt : lpRunPackSpace I st < 2 ^ w := by
    unfold lpRunPackMainSpace at hhpFit; wr_omega
  have hsph0_F : (planarPictureDet I st).sh.sph0.M.F < 2 ^ w := by
    have h1 := lpSphereWords_length_decomp (planarPictureDet I st).sh.sph0
    have h2 := nodeMap_encode_len (planarPictureDet I st).sh.sph0.M
    unfold lpRunPackSpace at hsp_lt; wr_omega
  have hsph1_F : (planarPictureDet I st).sh.sph1.M.F < 2 ^ w := by
    have h1 := lpSphereWords_length_decomp (planarPictureDet I st).sh.sph1
    have h2 := nodeMap_encode_len (planarPictureDet I st).sh.sph1.M
    unfold lpRunPackSpace at hsp_lt; wr_omega
  have hhost_cells : (planarPictureDet I st).sh.host.cells.length < 2 ^ w := by
    have h1 := rendition_cells_le_encode (planarPictureDet I st).sh.host
    have h2 : (planarPictureDet I st).sh.host.encode.length ≤ (planarPictureWordsDet I st).length := by
      rw [← encParts_lpBandParts_ofDet, lpBandParts_encParts_length]
      dsimp only [PlanarBandPackInput.ofDet]; wr_omega
    unfold lpRunPackSpace at hsp_lt; wr_omega
  have hfOpen0 : (planarPictureDet I st).sh.sph0.fOpen < 2 ^ w := by
    have hlt := (shc.G'.sph ⟨0, by decide⟩).fOpen.2
    rw [shc.hsph0_fOpen, shc.hsph0_M, ← hsh] at hlt
    exact lt_trans hlt hsph0_F
  have hfOut0 : (planarPictureDet I st).sh.sph0.fOut < 2 ^ w := by
    have hlt := (shc.G'.sph ⟨0, by decide⟩).fOut.2
    rw [shc.hsph0_fOut, shc.hsph0_M, ← hsh] at hlt
    exact lt_trans hlt hsph0_F
  have hfOpen1 : (planarPictureDet I st).sh.sph1.fOpen < 2 ^ w := by
    have hlt := (shc.G'.sph ⟨1, by decide⟩).fOpen.2
    rw [shc.hsph1_fOpen, shc.hsph1_M, ← hsh] at hlt
    exact lt_trans hlt hsph1_F
  have hfOut1 : (planarPictureDet I st).sh.sph1.fOut < 2 ^ w := by
    have hlt := (shc.G'.sph ⟨1, by decide⟩).fOut.2
    rw [shc.hsph1_fOut, shc.hsph1_M, ← hsh] at hlt
    exact lt_trans hlt hsph1_F
  have hg_lt : (planarPictureDet I st).cr.g < 2 ^ w := by
    rw [hcr]
    have hg_eq : (planarCropDet I).g = I.c + Wall.lemma106L I.p + 1 := cc.hg_eq
    have hg_s : I.c + Wall.lemma106L I.p + 1 < I.s := bandStep_g_lt cc.hn cc.hc_room
    have hs_E : I.s ≤ I.enc.length := hB.hs
    wr_omega
  have hhole0 : (planarPictureDet I st).sh.hole0 < 2 ^ w := by
    have hlt := (shc.G'.H.hole ⟨0, by decide⟩).2
    rw [shc.hhole0, shc.hhost, ← hsh] at hlt
    exact lt_trans hlt hhost_cells
  have hhole1 : (planarPictureDet I st).sh.hole1 < 2 ^ w := by
    have hlt := (shc.G'.H.hole ⟨1, by decide⟩).2
    rw [shc.hhole1, shc.hhost, ← hsh] at hlt
    exact lt_trans hlt hhost_cells
  have h20 : 20 < 2 ^ w := by
    unfold lpRunPackSpace at hsp_lt; wr_omega
  exact ⟨hfOpen0, hfOut0, hfOpen1, hfOut1, hg_lt, hhole0, hhole1, h20⟩

/-- Computable `(p, n)` factor bounding both `lpRunPackMainSpace I st` and `lpRunPackMainCost I st`
by `planarPictureCost (lpRunPackCapC C_ref) I` whenever Stage (c)'s table footprint
`lpRefBandTabsCard I st surfCh` is at most `planarPictureCost C_ref I`. -/
@[expose] def lpRunPackCapC (C_ref : ℕ × ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) => (3420 * n + 40000) * C_ref (p, n) + 15000 * n + 35000

/-- `lpRunPackCapC C_ref` is computable whenever `C_ref` is computable. -/
theorem lpRunPackCapC_computable {C_ref : ℕ × ℕ → ℕ} (hC : Computable C_ref) :
    Computable (lpRunPackCapC C_ref) := by
  unfold lpRunPackCapC
  have hn : Computable (fun pn : ℕ × ℕ => pn.2) := Computable.snd
  have ha : Computable (fun pn : ℕ × ℕ => 3420 * pn.2 + 40000) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3420) hn) (Computable.const 40000)
  have hmul : Computable (fun pn : ℕ × ℕ => (3420 * pn.2 + 40000) * C_ref pn) :=
    Primrec.nat_mul.to_comp.comp ha hC
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp hmul
      (Primrec.nat_mul.to_comp.comp (Computable.const 15000) hn))
    (Computable.const 35000)

private lemma lpPack_words_arith {n E R s0 s1 hEnc iv0 iv1 ie0 ie1
    zL voL eoL c0L c1L j0L j1L e0L e1L selL cv0L cv1L ce0L ce1L W : ℕ}
    (hW : W = 20 + (3 * n + 2) + (3 * n + 2) + (3 * n + 2) + (3 * n + 2) + 2 +
      (zL + 1 + voL + eoL + c0L + c1L + j0L + j1L + e0L + e1L + selL + s0 + s1) +
      (iv0 + iv1 + ie0 + ie1 + cv0L + cv1L + ce0L + ce1L + hEnc + 4))
    (hs0 : s0 ≤ (3 * n + 27) * R + (6 * n + 5) * E + 9 * n + 15)
    (hs1 : s1 ≤ (3 * n + 27) * R + (6 * n + 5) * E + 9 * n + 15)
    (hh : hEnc ≤ 15 * R + 12)
    (hiv0 : iv0 ≤ (3 * n + 2) * E) (hiv1 : iv1 ≤ (3 * n + 2) * E)
    (hie0 : ie0 ≤ (3 * n + 2) * E) (hie1 : ie1 ≤ (3 * n + 2) * E)
    (hz : zL ≤ E) (hvo : voL ≤ E) (heo : eoL ≤ E)
    (hc0 : c0L ≤ E) (hc1 : c1L ≤ E) (hj0 : j0L ≤ E) (hj1 : j1L ≤ E)
    (he0 : e0L ≤ E) (he1 : e1L ≤ E) (hsel : selL ≤ E)
    (hcv0 : cv0L ≤ E) (hcv1 : cv1L ≤ E) (hce0 : ce0L ≤ E) (hce1 : ce1L ≤ E) :
    2 + (86 + s0 + s1 + W) ≤ (3420 * n + 40000) * R + (15000 * n + 35000) * (E + 1) ∧
    (420 * s0 + 800) + (420 * s1 + 800) + (150 * W + 2400) + 1000 + 200 ≤
      (3420 * n + 40000) * R + (15000 * n + 35000) * (E + 1) := by
  have hR : (3 * n + 27) * R + (3 * n + 27) * R + 15 * R = (6 * n + 69) * R := by ring
  have hE : (6 * n + 5) * E + (6 * n + 5) * E + 4 * ((3 * n + 2) * E) + 14 * E =
      (24 * n + 32) * E := by ring
  have hW_le : W ≤ (6 * n + 69) * R + (24 * n + 32) * E + 30 * n + 77 := by wr_omega
  have hS01 : s0 + s1 ≤ W := by wr_omega
  constructor
  · wr_nlinarith
  · wr_nlinarith

private lemma lpRunPackMain_sph_host_le {I : Lemma107PlanarInput} {st : PlanarStripOut}
    (surfCh : List ℕ)
    (hpre : I.Pre lemma107PlanarD)
    (hst : ∃ (cc : PlanarCropCert I) (srem : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st) :
    let E := I.enc.length
    let R := lpRefBandTabsCard I st surfCh
    (lpSphereWords (planarPictureDet I st).sh.sph0).length ≤
      (3 * I.n + 27) * R + (6 * I.n + 5) * E + 9 * I.n + 15 ∧
    (lpSphereWords (planarPictureDet I st).sh.sph1).length ≤
      (3 * I.n + 27) * R + (6 * I.n + 5) * E + 9 * I.n + 15 ∧
    (planarPictureDet I st).sh.host.encode.length ≤ 15 * R + 12 ∧
    I.n ≤ E := by
  obtain ⟨cc, srem, hpost⟩ := hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre cc hpost
  let cycc := planarCyclesDet_cert I cc bc
  obtain ⟨shc⟩ := planarSpheresHostDet_cert I cc bc cycc
  have hB := planarInputBounds I
  have hsh := pic_sh_eq I st
  obtain ⟨hF0, hF1, hc0, hp0, hv0, he0, hc1, hp1, hv1, he1, htl0, htl1⟩ := pic_sph_peel_bounds I st
  dsimp only
  rw [hsh] at hF0 hF1 hc0 hp0 hv0 he0 hc1 hp1 hv1 he1 htl0 htl1 ⊢
  wr_set E := I.enc.length
  wr_set rb := planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)
  wr_set R := lpRefBandTabsCard I st surfCh
  have hR_parts : rb.M_ref.F ≤ R ∧ rb.surfCells.length ≤ R ∧
      (rb.surfCells.map Cell.ports).flatten.length ≤ R ∧
      (rb.surfCells.map Cell.verts).flatten.length ≤ R ∧
      (rb.surfCells.map Cell.edges).flatten.length ≤ R := by
    dsimp only [R, lpRefBandTabsCard, rb]; wr_omega
  have hS0 : (lpSphereWords (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st) rb
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)).sph0).length ≤
      (3 * I.n + 27) * R + (6 * I.n + 5) * E + 9 * I.n + 15 :=
    sphereWords_len_le_of_cert hB.hn shc.hsph0_M shc.hsph0_ports
      shc.hsph0_cells shc.hsph0_DΓ shc.hsph0_D_len shc.hsph0_Γ_len
      (hF0.trans hR_parts.1) (hc0.trans hR_parts.2.1) (hp0.trans hR_parts.2.2.1)
      (hv0.trans hR_parts.2.2.2.1) (he0.trans hR_parts.2.2.2.2)
  have hS1 : (lpSphereWords (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st) rb
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)).sph1).length ≤
      (3 * I.n + 27) * R + (6 * I.n + 5) * E + 9 * I.n + 15 :=
    sphereWords_len_le_of_cert hB.hn shc.hsph1_M shc.hsph1_ports
      shc.hsph1_cells shc.hsph1_DΓ shc.hsph1_D_len shc.hsph1_Γ_len
      (hF1.trans hR_parts.1) (hc1.trans hR_parts.2.1) (hp1.trans hR_parts.2.2.1)
      (hv1.trans hR_parts.2.2.2.1) (he1.trans hR_parts.2.2.2.2)
  have ht0 : (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st) rb
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)).sph0.topList.length ≤ R := by
    have h2 : ((planarSpheresHostDet I (planarRectDet I (planarCropDet I) st) rb
        (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)).sph0.Γ.getD
        (3 * I.n + 1) []).length ≤ R := by
      have hge := (shc.hsph0_DΓ ⟨3 * I.n + 1, by wr_omega⟩).2
      rw [← hge, List.length_map]
      exact ((map_isCycle_length_le ((shc.G'.sph ⟨0, by decide⟩).Γ_cyc ⟨3 * I.n + 1, by wr_omega⟩)).trans_eq
        (congrArg (fun M : NodeMap => M.F) shc.hsph0_M)).trans (hF0.trans hR_parts.1)
    exact htl0.trans h2
  have ht1 : (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st) rb
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)).sph1.topList.length ≤ R := by
    have h2 : ((planarSpheresHostDet I (planarRectDet I (planarCropDet I) st) rb
        (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)).sph1.Γ.getD
        (3 * I.n + 1) []).length ≤ R := by
      have hge := (shc.hsph1_DΓ ⟨3 * I.n + 1, by wr_omega⟩).2
      rw [← hge, List.length_map]
      exact ((map_isCycle_length_le ((shc.G'.sph ⟨1, by decide⟩).Γ_cyc ⟨3 * I.n + 1, by wr_omega⟩)).trans_eq
        (congrArg (fun M : NodeMap => M.F) shc.hsph1_M)).trans (hF1.trans hR_parts.1)
    exact htl1.trans h2
  have hHost : (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st) rb
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)).host.encode.length ≤
      15 * R + 12 :=
    planarSpheresHostDet_host_enc_le I (planarRectDet I (planarCropDet I) st) rb
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st) rb)
      hR_parts.1 hR_parts.2.1 hR_parts.2.2.1 hR_parts.2.2.2.1 hR_parts.2.2.2.2 ht0 ht1
  have hn_le_E : I.n ≤ E := by
    have hD : 1 ≤ wallBandStepD I.p := by
      unfold wallBandStepD bandStepD
      have := le_max_right I.p (Wall.lemma106L I.p + 8 * Wall.lemma106A I.p + 8); wr_omega
    have hr := cc.hr
    have hmul : 1 * I.n ≤ lemma107PlanarD I.p * I.n := Nat.mul_le_mul_right I.n hD
    have := hB.hr; wr_omega
  exact ⟨hS0, hS1, hHost, hn_le_E⟩

/-- Explicit linear bounds on `lpRunPackMainSpace I st` and `lpRunPackMainCost I st` in terms of
`I.n`, `I.enc.length`, and Stage (c)'s table footprint `lpRefBandTabsCard I st surfCh`. -/
theorem lpRunPackMain_space_cost_le {I : Lemma107PlanarInput} {st : PlanarStripOut}
    (surfCh : List ℕ)
    (hpre : I.Pre lemma107PlanarD)
    (hst : ∃ (cc : PlanarCropCert I) (srem : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st) :
    let E := I.enc.length
    let R := lpRefBandTabsCard I st surfCh
    lpRunPackMainSpace I st ≤ (3420 * I.n + 40000) * R + (15000 * I.n + 35000) * (E + 1) ∧
    lpRunPackMainCost I st ≤ (3420 * I.n + 40000) * R + (15000 * I.n + 35000) * (E + 1) := by
  have hfacts := lpRunPackFacts_of_pre hpre hst
  have hB := planarInputBounds I
  obtain ⟨_, _, hcut0_eq, hcut1_eq, _, _, _, _, hsel_eq⟩ := pic_basic_lens I st
  obtain ⟨hS0, hS1, hHost, hn_le_E⟩ := lpRunPackMain_sph_host_le surfCh hpre hst
  wr_set E := I.enc.length
  have hVL := hfacts.hlens
  have hinE0_len : (planarPictureDet I st).sh.sph0.insideE.length = 3 * I.n + 2 := by
    have h1 : (planarPictureDet I st).sh.sph0.insideE.length =
        (planarPictureDet I st).sh.sph0.insideV.length := hVL.2.2.2.2.2.2.2.1
    rw [h1, hfacts.hinV0]
  have hinE1_len : (planarPictureDet I st).sh.sph1.insideE.length = 3 * I.n + 2 := by
    have h1 : (planarPictureDet I st).sh.sph1.insideE.length =
        (planarPictureDet I st).sh.sph1.insideV.length := hVL.2.2.2.2.2.2.2.2.1
    rw [h1, hfacts.hinV1]
  have hinV0_fl : (planarPictureDet I st).sh.sph0.insideV.flatten.length ≤ (3 * I.n + 2) * E := by
    have h1 := list_flatten_len_le (planarPictureDet I st).sh.sph0.insideV I.S.graph.n
      (fun v hv => le_of_eq (hVL.2.2.2.2.2.2.2.2.2.1 v hv))
    rw [hfacts.hinV0] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hB.hn)
  have hinV1_fl : (planarPictureDet I st).sh.sph1.insideV.flatten.length ≤ (3 * I.n + 2) * E := by
    have h1 := list_flatten_len_le (planarPictureDet I st).sh.sph1.insideV I.S.graph.n
      (fun v hv => le_of_eq (hVL.2.2.2.2.2.2.2.2.2.2.1 v hv))
    rw [hfacts.hinV1] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hB.hn)
  have hinE0_fl : (planarPictureDet I st).sh.sph0.insideE.flatten.length ≤ (3 * I.n + 2) * E := by
    have h1 := list_flatten_len_le (planarPictureDet I st).sh.sph0.insideE I.S.graph.m
      (fun e he => le_of_eq (hVL.2.2.2.2.2.2.2.2.2.2.2.1 e he))
    rw [hinE0_len] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hB.hm)
  have hinE1_fl : (planarPictureDet I st).sh.sph1.insideE.flatten.length ≤ (3 * I.n + 2) * E := by
    have h1 := list_flatten_len_le (planarPictureDet I st).sh.sph1.insideE I.S.graph.m
      (fun e he => le_of_eq (hVL.2.2.2.2.2.2.2.2.2.2.2.2.1 e he))
    rw [hinE1_len] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hB.hm)
  have hcut0 : (planarPictureDet I st).cut0.length ≤ E := hcut0_eq ▸ hB.hnG ⟨0, by decide⟩
  have hcut1 : (planarPictureDet I st).cut1.length ≤ E := hcut1_eq ▸ hB.hnG ⟨1, by decide⟩
  have hsel : (planarPictureDet I st).sel.length ≤ E := hsel_eq ▸ hn_le_E
  have hW_eq : (planarPictureWordsDet I st).length =
      20 + (3 * I.n + 2) + (3 * I.n + 2) + (3 * I.n + 2) + (3 * I.n + 2) + 2 +
      ((planarPictureDet I st).rc2.zMask.length + 1 +
       (planarPictureDet I st).voutMask.length + (planarPictureDet I st).eoutMask.length +
       (planarPictureDet I st).cut0.length + (planarPictureDet I st).cut1.length +
       (planarPictureDet I st).join0.length + (planarPictureDet I st).join1.length +
       (planarPictureDet I st).enter0.length + (planarPictureDet I st).enter1.length +
       (planarPictureDet I st).sel.length +
       (lpSphereWords (planarPictureDet I st).sh.sph0).length +
       (lpSphereWords (planarPictureDet I st).sh.sph1).length) +
      ((planarPictureDet I st).sh.sph0.insideV.flatten.length +
       (planarPictureDet I st).sh.sph1.insideV.flatten.length +
       (planarPictureDet I st).sh.sph0.insideE.flatten.length +
       (planarPictureDet I st).sh.sph1.insideE.flatten.length +
       (planarPictureDet I st).sh.sph0.coreV.length +
       (planarPictureDet I st).sh.sph1.coreV.length +
       (planarPictureDet I st).sh.sph0.coreE.length +
       (planarPictureDet I st).sh.sph1.coreE.length +
       (planarPictureDet I st).sh.host.encode.length + 4) := by
    rw [← encParts_lpBandParts_ofDet, lpBandParts_encParts_length, lpBandParts_length]
    dsimp only [PlanarBandPackInput.ofDet]
    rw [hfacts.hinV0, hfacts.hinV1, hinE0_len, hinE1_len]
  dsimp only [PlanarBandPackInput.ValidLens, PlanarBandPackInput.ofDet] at hVL
  unfold lpRunPackMainSpace lpRunPackSpace lpRunPackMainCost lpRunPackCost
    lpPackSphereWordsCost lpPackBandWordsCost
  rw [encParts_lpBandParts_ofDet]
  exact lpPack_words_arith hW_eq hS0 hS1 hHost hinV0_fl hinV1_fl hinE0_fl hinE1_fl
    (hVL.1.trans_le hB.hn) (hVL.2.1.trans_le hB.hn) (hVL.2.2.1.trans_le hB.hm)
    hcut0 hcut1 (hVL.2.2.2.1.trans_le hcut0) (hVL.2.2.2.2.2.1.trans_le hcut1)
    (hVL.2.2.2.2.1.trans_le hcut0) (hVL.2.2.2.2.2.2.1.trans_le hcut1) hsel
    (hVL.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans_le hB.hn)
    (hVL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans_le hB.hn)
    (hVL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans_le hB.hm)
    (hVL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans_le hB.hm)

/-- Corollary in `planarPictureCost` form: whenever Stage (c)'s table footprint
`lpRefBandTabsCard I st surfCh ≤ planarPictureCost C_ref I`, both `lpRunPackMainSpace I st` and
`lpRunPackMainCost I st` are at most `planarPictureCost (lpRunPackCapC C_ref) I`. -/
theorem lpRunPackMain_budget_le_planarPictureCost {C_ref : ℕ × ℕ → ℕ}
    {I : Lemma107PlanarInput} {st : PlanarStripOut} (surfCh : List ℕ)
    (hpre : I.Pre lemma107PlanarD)
    (hst : ∃ (cc : PlanarCropCert I) (srem : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hR : lpRefBandTabsCard I st surfCh ≤ planarPictureCost C_ref I) :
    lpRunPackMainSpace I st ≤ planarPictureCost (lpRunPackCapC C_ref) I ∧
    lpRunPackMainCost I st ≤ planarPictureCost (lpRunPackCapC C_ref) I := by
  obtain ⟨hsp, hco⟩ := lpRunPackMain_space_cost_le surfCh hpre hst
  have hcap : (3420 * I.n + 40000) * lpRefBandTabsCard I st surfCh +
      (15000 * I.n + 35000) * (I.enc.length + 1) ≤
      planarPictureCost (lpRunPackCapC C_ref) I := by
    have hmul := Nat.mul_le_mul_left (3420 * I.n + 40000) hR
    unfold planarPictureCost at hmul ⊢
    unfold lpRunPackCapC
    wr_nlinarith
  exact ⟨hsp.trans hcap, hco.trans hcap⟩

end

end MainPackFacts

end MinorDecomp
