/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSpec
public import MinorDecomp.Nest.BandAlgoStripRectRunMath
public import MinorDecomp.Nest.BandAlgoStripRectRim
public import MinorDecomp.Nest.StripRect
import all MinorDecomp.Nest.BandAlgoRectRefineMath
import all MinorDecomp.Nest.BandAlgoRectCutMath
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The boundary cycle of the drawing of a strip (`bandRect…`)

The rectangle of a strip (`letterStripRectDet`) first adds a boundary cycle around the outer face of
the drawing `R_st` (`NodeMap.rimFold` at the corners `findRimCornersDet`), and puts a dummy
cell without terminals on the face inside the boundary cycle. The program refines the cells of this
map with `bandRefineMap`, which asks that the map be valid and that the cells, the dummy cell among
them, lie on distinct faces.

Here we show that the map with the boundary cycle and the cells with the dummy cell in front form a
rendition of the strip society, with the outer face at flag `F + 2` and the dummy cell as the
center (`bandRect_rimRend`). This is the rendition that `stripTracedRimDet_closed` builds inside
its proof; we state it so that its facts can be used. Nothing here depends on the band.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. The rendition with the boundary cycle -/

set_option maxHeartbeats 600000 in
/-- **The map with the boundary cycle is a rendition.** Let `R_sub` be a rendition of a valid
society with at least four society vertices whose cells have at most three terminals. Add the
boundary cycle at the corners `findRimCornersDet` of the outer face. Then the map `M₁` has `4` new
flags for each society vertex, and `M₁` with the outer flag `F + 2` and the cells of `R_sub` behind
a dummy cell on the face `M₁.t2 (F + 2)` is a cylindrical rendition with the dummy cell as center.
-/
theorem bandRect_rimRend {S_sub : Society} (hS_sub : S_sub.IsValid)
    {R_sub : Rendition} (hR_sub : R_sub.IsRendition S_sub)
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ S_sub.sites.length) :
    let cs₁ := findRimCornersDet R_sub.map ⟨R_sub.outer, hR_sub.outer_appears.1⟩ S_sub.sites
    let M₁ := R_sub.map.rimFold cs₁
    ∃ hf1_lt : R_sub.map.F + 2 < M₁.F,
      let R_rim : Rendition := ⟨M₁, R_sub.map.F + 2,
        { ports := [], verts := [], edges := [], face := (M₁.t2 ⟨R_sub.map.F + 2, hf1_lt⟩).1 } ::
          R_sub.cells, 0⟩
      R_rim.IsRendition S_sub ∧ R_rim.IsCylindrical ∧
        M₁.F = R_sub.map.F + 4 * S_sub.sites.length := by
  intro cs₁ M₁
  obtain ⟨ho_lt, ho_app⟩ := hR_sub.outer_appears
  have hcs₁ : R_sub.map.IsRimCorners ⟨R_sub.outer, ho_lt⟩ S_sub.sites cs₁ :=
    findRimCornersDet_isRimCorners hR_sub.map_valid.1 hS_sub.2.1 (by wr_omega) ho_app
  obtain ⟨hM1_F, emb1, f1, hemb1, hf1, hM1_val, hM1_chi, _, hM1_node, _, hM1_t0,
    _, _, _, hM1_unt, hM1_fl, hM1_lab_f1, hM1_simple, hM1_off, _⟩ :=
    rimFold_spec_ext hR_sub.map_valid hΩ_len4 hS_sub.2.1 hcs₁
  have hf1_lt : R_sub.map.F + 2 < M₁.F := hf1 ▸ f1.2
  let f_dummy : Fin M₁.F := M₁.t2 f1
  have hf_eq : (⟨R_sub.map.F + 2, hf1_lt⟩ : Fin M₁.F) = f1 := Fin.ext hf1.symm
  have hdummy_ne_f1 : ¬ M₁.SameFace f_dummy f1 := fun h =>
    hM1_simple.1 f1 (M₁.toMap.sameFace_refl f1) h.symm
  have hM1_app_f1 : M₁.AppearsAround f1 S_sub.sites :=
    ⟨f1, M₁.toMap.sameFace_refl f1, fun i => i.1, fun _ _ h => h,
      fun i => by rw [hM1_fl]; exact i.2, hM1_lab_f1⟩
  have hdummy_ge : R_sub.map.F ≤ f_dummy.1 := by
    have h1 : R_sub.map.F ≤ M₁.t2N f1.1 :=
      ((foldl_addEdgeN_t0N_t2N R_sub.map (rimChords R_sub.map.F cs₁)).2 f1.1 (by wr_omega) f1.2).2
    have h2 : M₁.t2N f1.1 = f_dummy.1 := Map.t2N_val M₁.toMap f1
    wr_omega
  have hdummy_ne_old : ∀ z : Fin R_sub.map.F, ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ z →
      ¬ M₁.SameFace f_dummy (emb1 z) := by
    intro z hz hsf
    have hiter : ∀ k, M₁.faceStep^[k] (emb1 z) = emb1 (R_sub.map.faceStep^[k] z) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        exact (hM1_unt _ (fun h => hz (h.trans (R_sub.map.toMap.sameFace_faceStep_iterate z k).symm))).1
    rcases hM1_val.1.sameFace_iff_orbits.mp hsf.symm with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hiter k] at hk
      have hlt : (emb1 (R_sub.map.faceStep^[k] z)).1 < R_sub.map.F := by rw [hemb1]; exact (R_sub.map.faceStep^[k] z).2
      rw [hk] at hlt; wr_omega
    · have ht0_z : ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ (R_sub.map.t0 z) := fun h =>
        hz (h.trans (R_sub.map.toMap.sameFace_t0 z).symm)
      have hiter0 : ∀ k, M₁.faceStep^[k] (emb1 (R_sub.map.t0 z)) = emb1 (R_sub.map.faceStep^[k] (R_sub.map.t0 z)) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
          exact (hM1_unt _ (fun h => ht0_z (h.trans (R_sub.map.toMap.sameFace_faceStep_iterate _ k).symm))).1
      rw [hM1_t0 z, hiter0 k] at hk
      have hlt : (emb1 (R_sub.map.faceStep^[k] (R_sub.map.t0 z))).1 < R_sub.map.F := by
        rw [hemb1]; exact (R_sub.map.faceStep^[k] (R_sub.map.t0 z)).2
      rw [hk] at hlt; wr_omega
  let c_dummy : Cell := { ports := [], verts := [], edges := [], face := f_dummy.1 }
  let R_rim : Rendition := ⟨M₁, f1.1, c_dummy :: R_sub.cells, 0⟩
  have hR_rim_rend : R_rim.IsRendition S_sub := by
    refine ⟨hM1_val, hM1_chi.trans hR_sub.map_sphere,
      fun u hu => hR_sub.node_lt ((hM1_node u).mp hu), ⟨f1.2, hM1_app_f1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, f_dummy.2,
          ⟨f_dummy, M₁.toMap.sameFace_refl _, fun i => (Nat.not_lt_zero i.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1 i.2).elim, fun i => (Nat.not_lt_zero i.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1 i.2).elim⟩⟩
      · obtain ⟨hnd, hpv, hvl, hcf, happ⟩ := hR_sub.cell_props hc'
        have hne_out := hR_sub.cell_ne_outer hc' hcf ho_lt
        have hf_e : (emb1 ⟨c.face, hcf⟩).1 = c.face := hemb1 ⟨c.face, hcf⟩
        refine ⟨hnd, hpv, hvl, hf_e ▸ (emb1 ⟨c.face, hcf⟩).2, ?_⟩
        rw [show (⟨c.face, hf_e ▸ (emb1 ⟨c.face, hcf⟩).2⟩ : Fin M₁.F) = emb1 ⟨c.face, hcf⟩ from Fin.ext hf_e.symm]
        exact (hM1_unt ⟨c.face, hcf⟩ (fun h => hne_out h.symm)).2.2.2 c.ports happ
    · intro c hc hcf _; rcases List.mem_cons.mp hc with rfl | hc'
      · exact hdummy_ne_f1
      · obtain ⟨_, _, _, hcf0, _⟩ := hR_sub.cell_props hc'
        have hne_out := hR_sub.cell_ne_outer hc' hcf0 ho_lt
        rw [show (⟨c.face, hcf⟩ : Fin M₁.F) = emb1 ⟨c.face, hcf0⟩ from Fin.ext (hemb1 ⟨c.face, hcf0⟩).symm]
        exact fun h => hM1_off ⟨c.face, hcf0⟩ (fun h' => hne_out h'.symm) h.symm
    · intro i j hij hi hj
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' =>
          obtain ⟨_, _, _, hcf0, _⟩ := hR_sub.cell_props (List.getElem_mem j'.2)
          have hne_out := hR_sub.cell_ne_outer (List.getElem_mem j'.2) hcf0 ho_lt
          rw [show (⟨(R_rim.cells[j'.succ]).face, hj⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[j'].face, hcf0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[j'].face, hcf0⟩).symm]
          exact hdummy_ne_old ⟨R_sub.cells[j'].face, hcf0⟩ (fun h => hne_out h.symm)
      | succ i' => cases j using Fin.cases with
        | zero =>
          obtain ⟨_, _, _, hcf0, _⟩ := hR_sub.cell_props (List.getElem_mem i'.2)
          have hne_out := hR_sub.cell_ne_outer (List.getElem_mem i'.2) hcf0 ho_lt
          rw [show (⟨(R_rim.cells[i'.succ]).face, hi⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[i'].face, hcf0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[i'].face, hcf0⟩).symm]
          exact fun h => hdummy_ne_old ⟨R_sub.cells[i'].face, hcf0⟩ (fun h' => hne_out h'.symm) h.symm
        | succ j' =>
          obtain ⟨_, _, _, hfi0, _⟩ := hR_sub.cell_props (List.getElem_mem i'.2)
          obtain ⟨_, _, _, hfj0, _⟩ := hR_sub.cell_props (List.getElem_mem j'.2)
          have hne_out := hR_sub.cell_ne_outer (List.getElem_mem i'.2) hfi0 ho_lt
          rw [show (⟨(R_rim.cells[i'.succ]).face, hi⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[i'].face, hfi0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[i'].face, hfi0⟩).symm,
              show (⟨(R_rim.cells[j'.succ]).face, hj⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[j'].face, hfj0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[j'].face, hfj0⟩).symm]
          change ¬ (R_sub.map.rimFold cs₁).SameFace (emb1 ⟨R_sub.cells[i'].face, hfi0⟩) (emb1 ⟨R_sub.cells[j'].face, hfj0⟩)
          rw [(hM1_unt ⟨R_sub.cells[i'].face, hfi0⟩ (fun h => hne_out h.symm)).2.2.1 ⟨R_sub.cells[j'].face, hfj0⟩]
          exact hR_sub.cells_face_disjoint (fun h => hij (congrArg Fin.succ h)) hfi0 hfj0
    · intro c hc e he; rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.not_mem_nil he).elim
      · exact hR_sub.edge_ends_in_cell hc' he
    · intro e he; obtain ⟨i, hi_mem, hi_uniq⟩ := hR_sub.2.2.2.2.2.2.2.2.1 e he
      refine ⟨i.succ, hi_mem, fun j hj => ?_⟩
      cases j using Fin.cases with
      | zero => exact (List.not_mem_nil hj).elim
      | succ j' => exact congrArg Fin.succ (hi_uniq j' hj)
    · intro v hv; rcases hR_sub.2.2.2.2.2.2.2.2.2.1 v hv with hn | ⟨c, hc, hvc⟩
      · exact Or.inl ((hM1_node v).mpr hn)
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
    · intro c hc v hvc hvn; rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.not_mem_nil hvc).elim
      · exact hR_sub.node_in_cell_is_port hc' hvc ((hM1_node v).mp hvn)
    · intro i j hij v hvi hvj
      cases i using Fin.cases with
      | zero => exact (List.not_mem_nil hvi).elim
      | succ i' => cases j using Fin.cases with
        | zero => exact (List.not_mem_nil hvj).elim
        | succ j' => exact (hM1_node v).mpr (hR_sub.shared_vert_is_node (fun h => hij (congrArg Fin.succ h)) hvi hvj)
  have hR_rim_cyl : R_rim.IsCylindrical := ⟨Nat.zero_lt_succ _, fun i hi => by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i' => exact hR_sub_ord _ (List.getElem_mem i'.2)⟩
  refine ⟨hf1_lt, ?_⟩
  have hR_eq : (⟨M₁, R_sub.map.F + 2,
      { ports := [], verts := [], edges := [], face := (M₁.t2 ⟨R_sub.map.F + 2, hf1_lt⟩).1 } ::
        R_sub.cells, 0⟩ : Rendition) = R_rim := by
    simp only [R_rim, c_dummy, f_dummy, hf_eq, hf1]
  dsimp only
  rw [hR_eq]
  exact ⟨hR_rim_rend, hR_rim_cyl, hM1_F⟩

end

end MinorDecomp
