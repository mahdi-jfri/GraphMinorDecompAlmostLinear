/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertSpheres
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 5 Host & Complete Certification (`BandAlgoPlanarCertHost`)

Certifies `planarSpheresHostDet` (double-peeled two-hole host rendition + both opening spheres)
and assembles a `PlanarGiven` `G'` via `PlanarGiven.replaceSphHost` whose spheres, vortex masks,
and two-hole host match `planarSpheresHostDet` verbatim.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.LetterHostCert

/-! ## 1. Auxiliary Helpers for Double Peel and Top-Cycle Labels -/

private lemma sameFace_implies_sameFaceSide {M : Map} {C : List (Fin M.F)}
    {a b : Fin M.F} (h : M.SameFace a b) : M.SameFaceSide C a b := by
  have hg := Map.sameFace_iff_eqvGen.mp h
  clear h
  induction hg with
  | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (Or.inl hstep)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma list_getElem_append_two {α : Type*} {l a : List α} {x y : α}
    (h : l = a ++ [x, y]) {i : ℕ} (hi : i < l.length) :
    (i = a.length → l[i]'hi = x) ∧ (i = a.length + 1 → l[i]'hi = y) := by
  subst h
  constructor <;> intro heq <;> subst heq
  · rw [List.getElem_append_right (le_refl _)]; simp
  · rw [List.getElem_append_right (by wr_omega)]; simp

private lemma subpath_verts_subset_zero (P : Path) {lo hi : ℕ} (hle : lo ≤ hi) :
    ∀ v ∈ (P.subpath lo hi).verts, v ∈ (P.subpath 0 hi).verts := by
  intro v hv
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  have hd_lt : d < hi - lo + 1 := List.mem_range.mp hd
  exact List.mem_map.mpr ⟨lo + d, List.mem_range.mpr (by wr_omega), by simp⟩

private lemma sameEdge_lab_or_t0 {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (hse : M.toMap.SameEdge a b) :
    M.lab b = M.lab a ∨ M.lab b = M.lab (M.t0 a) := by
  have hgen := Map.sameEdge_iff_eqvGen.mp hse
  suffices ∀ x y : Fin M.F, Relation.EqvGen M.eStep x y →
      (M.lab y = M.lab x ∧ M.lab (M.t0 y) = M.lab (M.t0 x)) ∨
      (M.lab y = M.lab (M.t0 x) ∧ M.lab (M.t0 y) = M.lab x) by
    rcases this a b hgen with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  intro x y hxy
  induction hxy with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact Or.inr ⟨rfl, by rw [hM.1.t0_t0]⟩
    · exact Or.inl ⟨(hM.2.1 u).2, by rw [hM.1.t0_t2, (hM.2.1 (M.t0 u)).2]⟩
  | refl _ => exact Or.inl ⟨rfl, rfl⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  | trans _ _ _ _ _ i1 i2 =>
    rcases i1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases i2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl ⟨b1.trans a1, b2.trans a2⟩
    · exact Or.inr ⟨b1.trans a2, b2.trans a1⟩
    · exact Or.inr ⟨b1.trans a1, b2.trans a2⟩
    · exact Or.inl ⟨b1.trans a2, b2.trans a1⟩

private lemma splitSide_isNode_of_peel {G : Graph} {n : ℕ} {M_math : NodeMap}
    {fOpenRef fOutRef : Fin M_math.F} {surfCells : List Cell}
    {surfRefs : ∀ k : Fin surfCells.length, CellRefinement M_math surfCells[k]}
    {Γ_math : Fin (3 * n + 2) → List (Fin M_math.F)} {Γ_other : List (Fin M_math.F)}
    {B : BandSphere G n}
    (peel : PlanarSpherePeelExplicit G n M_math fOpenRef fOutRef surfCells surfRefs Γ_math Γ_other B)
    (hΓ_nodes : ∀ v, (∃ f ∈ Γ_math (BandSphere.top n), M_math.lab f = some v) ↔
      v ∈ (B.D (BandSphere.top n)).verts ∧ M_math.IsNode v) :
    ∀ v ∈ (B.D (BandSphere.top n)).verts, B.M.IsNode v ↔ M_math.IsNode v := by
  intro v hv
  constructor
  · intro hB
    have hsp : (M_math.splitSide peel.hM peel.hχ Γ_other peel.hΓother fOutRef).IsNode v :=
      ((NodeMapIso.ofEq peel.hM_eq).isNode_iff v).mpr hB
    obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff peel.hM peel.hχ peel.hΓother v).mp hsp
    exact ⟨z, hlz⟩
  · intro hM
    obtain ⟨f, hf, hlf⟩ := (hΓ_nodes v).mpr ⟨hv, hM⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    have hlen := congrArg List.length (peel.hΓ_eq (BandSphere.top n))
    simp only [List.length_map, List.length_pmap] at hlen
    have hjB : j < (B.Γ (BandSphere.top n)).length := hlen.symm ▸ hj
    have hval : ((B.Γ (BandSphere.top n))[j]'hjB).1 =
        (M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other peel.hΓother fOutRef
          ((Γ_math (BandSphere.top n))[j]'hj)
          (Or.inl (peel.hΓ_on (BandSphere.top n) _ (List.getElem_mem hj)).1)).1 := by
      have h := congrArg (fun l : List ℕ => l.getD j 0) (peel.hΓ_eq (BandSphere.top n))
      rw [List.getD_eq_getElem _ _ (by simp [hjB]), List.getElem_map,
        List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_pmap] at h
      exact h
    refine ⟨(B.Γ (BandSphere.top n))[j]'hjB, ?_⟩
    have h1' : (NodeMapIso.ofEq peel.hM_eq).e ((B.Γ (BandSphere.top n))[j]'hjB) =
        M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other peel.hΓother fOutRef
          ((Γ_math (BandSphere.top n))[j]'hj)
          (Or.inl (peel.hΓ_on (BandSphere.top n) _ (List.getElem_mem hj)).1) :=
      Fin.ext ((ofEq_e_val' peel.hM_eq _).trans hval)
    rw [← (NodeMapIso.ofEq peel.hM_eq).map_lab, h1']
    change M_math.lab (M_math.toMap.splitOut _ _ _ _ _ _) = some v
    rw [Map.splitOut_splitIn]
    exact hlf

private lemma topCycle_labs_eq_topList {M_math M_det : NodeMap}
    (φ : NodeMapIso M_math M_det) (hM : M_math.IsValid)
    {D : Cycle} {Γ_math : List (Fin M_math.F)} {Γ_det : List (Fin M_det.F)}
    {topList : List ℕ}
    (hΓ_onC : ∀ z : Fin M_math.F, M_det.OnCycle Γ_det (φ.e z) ↔ M_math.OnCycle Γ_math z)
    (hΓ_labs : ∀ p : ℕ → Bool, (∀ v ∈ D.verts, p v = true ↔ M_det.IsNode v) →
      (Γ_det.map fun z => M_det.labN z.1 - 1) = D.verts.filter p)
    (hΓ_lab_math : ∀ f ∈ Γ_math,
      (∃ v ∈ D.verts, M_math.lab f = some v) ∧ (∃ v ∈ D.verts, M_math.lab (M_math.t0 f) = some v))
    (htop_filt : ∀ p : ℕ → Bool, (∀ v ∈ D.verts, p v = true ↔ M_det.IsNode v) →
      topList = D.verts.filter p) :
    topList.length = Γ_det.length ∧
    ∀ i : Fin Γ_det.length, M_det.lab Γ_det[i] = some (topList[i.1]'(by
      classical
      have heq : topList = Γ_det.map fun z => M_det.labN z.1 - 1 := by
        rw [htop_filt (fun v => decide (M_det.IsNode v)) (fun _ _ => decide_eq_true_iff),
          ← hΓ_labs (fun v => decide (M_det.IsNode v)) (fun _ _ => decide_eq_true_iff)]
      rw [heq, List.length_map]; exact i.2)) := by
  classical
  have heq : topList = Γ_det.map fun z => M_det.labN z.1 - 1 := by
    rw [htop_filt (fun v => decide (M_det.IsNode v)) (fun _ _ => decide_eq_true_iff),
      ← hΓ_labs (fun v => decide (M_det.IsNode v)) (fun _ _ => decide_eq_true_iff)]
  have hlen : topList.length = Γ_det.length := by rw [heq, List.length_map]
  refine ⟨hlen, fun i => ?_⟩
  have hi_t : i.1 < topList.length := hlen.symm ▸ i.2
  have hti : topList[i.1]'hi_t = M_det.labN Γ_det[i].1 - 1 := by
    have h := congrArg (fun l : List ℕ => l.getD i.1 0) heq
    rw [List.getD_eq_getElem _ _ hi_t, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map] at h
    exact h
  rw [hti]
  have hne : M_det.lab Γ_det[i] ≠ none := by
    have hon : M_math.OnCycle Γ_math (φ.e.symm Γ_det[i]) :=
      (hΓ_onC _).mp (by
        rw [Equiv.apply_symm_apply]
        exact ⟨Γ_det[i], List.getElem_mem i.2, M_det.toMap.sameEdge_refl _⟩)
    obtain ⟨c0, hc0, hse0⟩ := hon
    obtain ⟨⟨v1, _, hl1⟩, ⟨v2, _, hl2⟩⟩ := hΓ_lab_math c0 hc0
    have hlab_eq : M_det.lab Γ_det[i] = M_math.lab (φ.e.symm Γ_det[i]) := by
      have h := φ.map_lab (φ.e.symm Γ_det[i])
      rwa [Equiv.apply_symm_apply] at h
    rw [hlab_eq]
    rcases sameEdge_lab_or_t0 hM hse0 with h1 | h2
    · rw [h1, hl1]; simp
    · rw [h2, hl2]; simp
  cases hl : M_det.lab Γ_det[i] with
  | none => exact absurd hl hne
  | some v =>
    have hN : M_det.labN (Γ_det[i]).1 = v + 1 := (labN_eq_succ_iff M_det (z := Γ_det[i])).mpr hl
    rw [hN]; rfl

private lemma splitIn_ofEq_side {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C)
    {f₁ f₂ : Fin M.F} (hf : f₁ = f₂) (z : Fin M.F)
    (hz : onChosenSide M.toMap C f₁ z ∨ M.toMap.OnCycle C z) :
    (NodeMapIso.ofEq (splitSide_eq_of_side_val hM hχ hC (congrArg Fin.val hf))).e
      (M.toMap.splitIn hM.1 hχ C hC f₁ z hz) =
    M.toMap.splitIn hM.1 hχ C hC f₂ z (hf ▸ hz) := by
  subst hf; rfl

private lemma splitBdryFlag_ofEq_side {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C)
    {f₁ f₂ : Fin M.F} (hf : f₁ = f₂) :
    (NodeMapIso.ofEq (splitSide_eq_of_side_val hM hχ hC (congrArg Fin.val hf))).e
      (M.toMap.splitBdryFlag hM.1 hχ C hC f₁) =
    M.toMap.splitBdryFlag hM.1 hχ C hC f₂ := by
  subst hf; rfl

private lemma transportMapIso_cells_len {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H : PlanarHost S Z Vout Eout sph) {M₂ : NodeMap} (φ : NodeMapIso H.host.map M₂) :
    (H.transportMapIso φ).host.cells.length = H.host.cells.length := by
  simp [PlanarHost.transportMapIso]

private lemma transportMapIso_cell_get {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H : PlanarHost S Z Vout Eout sph) {M₂ : NodeMap} (φ : NodeMapIso H.host.map M₂)
    (j : Fin H.host.cells.length) (hf : H.host.cells[j].face < H.host.map.F) :
    (H.transportMapIso φ).host.cells[j.1]'((transportMapIso_cells_len H φ).symm ▸ j.2) =
      { H.host.cells[j] with face := (φ.e ⟨H.host.cells[j].face, hf⟩).1 } := by
  simp only [PlanarHost.transportMapIso, List.getElem_map]
  rw [dite_eq_left (show H.host.cells[j.1].face < H.host.map.F from hf)]; rfl

private lemma withHoles_cells_len {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph sph' : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H : PlanarHost S Z Vout Eout sph)
    (hV : ∀ o, (sph' o).coreV = (sph o).coreV)
    (hE : ∀ o, (sph' o).coreE = (sph o).coreE)
    (hT_mem : ∀ o v, v ∈ (sph' o).topList ↔ v ∈ (sph o).topList)
    (rev' : Fin BandKind.planar.openings → Bool)
    (newFace : Fin BandKind.planar.openings → Fin H.host.map.F)
    (hface : ∀ o (hf : H.host.cells[H.hole o].face < H.host.map.F),
      H.host.map.SameFace ⟨H.host.cells[H.hole o].face, hf⟩ (newFace o))
    (hnd : ∀ o, (if rev' o then (sph' o).topList.reverse else (sph' o).topList).Nodup)
    (happ : ∀ o, H.host.map.AppearsAround (newFace o)
      (if rev' o then (sph' o).topList.reverse else (sph' o).topList)) :
    (H.withHoles hV hE hT_mem rev' newFace hface hnd happ).host.cells.length = H.host.cells.length := by
  simp [PlanarHost.withHoles]

private lemma withHoles_cell_get {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph sph' : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H : PlanarHost S Z Vout Eout sph)
    (hV : ∀ o, (sph' o).coreV = (sph o).coreV)
    (hE : ∀ o, (sph' o).coreE = (sph o).coreE)
    (hT_mem : ∀ o v, v ∈ (sph' o).topList ↔ v ∈ (sph o).topList)
    (rev' : Fin BandKind.planar.openings → Bool)
    (newFace : Fin BandKind.planar.openings → Fin H.host.map.F)
    (hface : ∀ o (hf : H.host.cells[H.hole o].face < H.host.map.F),
      H.host.map.SameFace ⟨H.host.cells[H.hole o].face, hf⟩ (newFace o))
    (hnd : ∀ o, (if rev' o then (sph' o).topList.reverse else (sph' o).topList).Nodup)
    (happ : ∀ o, H.host.map.AppearsAround (newFace o)
      (if rev' o then (sph' o).topList.reverse else (sph' o).topList))
    (j : Fin H.host.cells.length) :
    (H.withHoles hV hE hT_mem rev' newFace hface hnd happ).host.cells[j.1]'
      ((withHoles_cells_len H hV hE hT_mem rev' newFace hface hnd happ).symm ▸ j.2) =
      if j = H.hole ⟨0, by decide⟩ then
        let p0 := if rev' ⟨0, by decide⟩ then (sph' ⟨0, by decide⟩).topList.reverse else (sph' ⟨0, by decide⟩).topList
        ⟨p0, p0, [], (newFace ⟨0, by decide⟩).1⟩
      else if j = H.hole ⟨1, by decide⟩ then
        let p1 := if rev' ⟨1, by decide⟩ then (sph' ⟨1, by decide⟩).topList.reverse else (sph' ⟨1, by decide⟩).topList
        ⟨p1, p1, [], (newFace ⟨1, by decide⟩).1⟩
      else H.host.cells[j] := by
  simp only [PlanarHost.withHoles, List.getElem_ofFn, Fin.eta]

/-- Given an opaque target map `M_h2` and isomorphism `ψ_H : NodeMapIso H.host.map M_h2`,
transports `H` to `M_h2` and replaces the two hole cells by `(sph0'.topList, bdry1)` and
`(sph1'.topList, bdry2)` with `rev = [false, false]`. -/
private theorem host_withHoles_of_iso {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H : PlanarHost S Z Vout Eout sph)
    (sph0' sph1' : BandSphere S.graph n)
    (h0coreV : sph0'.coreV = (sph ⟨0, by decide⟩).coreV)
    (h0coreE : sph0'.coreE = (sph ⟨0, by decide⟩).coreE)
    (h0tL_mem : ∀ v, v ∈ sph0'.topList ↔ v ∈ (sph ⟨0, by decide⟩).topList)
    (h0nd : sph0'.topList.Nodup)
    (h1coreV : sph1'.coreV = (sph ⟨1, by decide⟩).coreV)
    (h1coreE : sph1'.coreE = (sph ⟨1, by decide⟩).coreE)
    (h1tL_mem : ∀ v, v ∈ sph1'.topList ↔ v ∈ (sph ⟨1, by decide⟩).topList)
    (h1nd : sph1'.topList.Nodup)
    {M_h2 : NodeMap} (ψ_H : NodeMapIso H.host.map M_h2)
    (bdry1 bdry2 : Fin M_h2.F)
    (hbdry1_app : M_h2.AppearsAround bdry1 sph0'.topList)
    (hbdry2_app : M_h2.AppearsAround bdry2 sph1'.topList)
    (hface0 : ∀ hf : H.host.cells[H.hole ⟨0, by decide⟩].face < H.host.map.F,
      M_h2.SameFace (ψ_H.e ⟨H.host.cells[H.hole ⟨0, by decide⟩].face, hf⟩) bdry1)
    (hface1 : ∀ hf : H.host.cells[H.hole ⟨1, by decide⟩].face < H.host.map.F,
      M_h2.SameFace (ψ_H.e ⟨H.host.cells[H.hole ⟨1, by decide⟩].face, hf⟩) bdry2)
    (outer_det : ℕ) (houter_det : ∀ ho : H.host.outer < H.host.map.F, (ψ_H.e ⟨H.host.outer, ho⟩).1 = outer_det)
    (hcenter0 : H.host.center = 0)
    (outCells_math outCells_det : List Cell)
    (hout_len : outCells_math.length = outCells_det.length)
    (hcells_math : ∃ c0 c1 : Cell, H.host.cells = outCells_math ++ [c0, c1])
    (hhole0_math : (H.hole ⟨0, by decide⟩).1 = outCells_math.length)
    (hhole1_math : (H.hole ⟨1, by decide⟩).1 = outCells_math.length + 1)
    (hout_match : ∀ (j : ℕ) (hjm : j < outCells_math.length) (hjd : j < outCells_det.length)
        (hf : (outCells_math[j]'hjm).face < H.host.map.F),
      { outCells_math[j]'hjm with face := (ψ_H.e ⟨(outCells_math[j]'hjm).face, hf⟩).1 } = outCells_det[j]'hjd) :
    let sph' : Fin BandKind.planar.openings → BandSphere S.graph n :=
      fun o => if o.1 = 0 then sph0' else sph1'
    ∃ H' : PlanarHost S Z Vout Eout sph',
      H'.host = ⟨M_h2, outer_det,
        outCells_det ++ [⟨sph0'.topList, sph0'.topList, [], bdry1.1⟩,
                         ⟨sph1'.topList, sph1'.topList, [], bdry2.1⟩], 0⟩ ∧
      (H'.hole ⟨0, by decide⟩).1 = outCells_det.length ∧
      (H'.hole ⟨1, by decide⟩).1 = outCells_det.length + 1 ∧
      H'.rev ⟨0, by decide⟩ = false ∧
      H'.rev ⟨1, by decide⟩ = false := by
  intro sph'
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  let H₁ := H.transportMapIso ψ_H
  let newFace : Fin BandKind.planar.openings → Fin H₁.host.map.F :=
    fun o => if o.1 = 0 then bdry1 else bdry2
  have hface_old : ∀ o (hf : H₁.host.cells[H₁.hole o].face < H₁.host.map.F),
      H₁.host.map.SameFace ⟨H₁.host.cells[H₁.hole o].face, hf⟩ (newFace o) := by
    intro o hf
    have hlt := (H.host_rend.2.2.2.1 _ (List.getElem_mem (H.hole o).2)).2.2.2.choose
    have hH1_face : (⟨H₁.host.cells[H₁.hole o].face, hf⟩ : Fin M_h2.F) =
        ψ_H.e ⟨H.host.cells[H.hole o].face, hlt⟩ :=
      Fin.ext (congrArg Cell.face (transportMapIso_cell_get H ψ_H (H.hole o) hlt))
    change M_h2.SameFace ⟨H₁.host.cells[H₁.hole o].face, hf⟩ (newFace o)
    rw [hH1_face]
    rcases o with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
    rcases this with rfl | rfl
    · exact hface0 hlt
    · exact hface1 hlt
  have hV_w : ∀ o, (sph' o).coreV = (sph o).coreV := fun o => by
    rcases o with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
    rcases this with rfl | rfl; exact h0coreV; exact h1coreV
  have hE_w : ∀ o, (sph' o).coreE = (sph o).coreE := fun o => by
    rcases o with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
    rcases this with rfl | rfl; exact h0coreE; exact h1coreE
  have hT_w : ∀ o v, v ∈ (sph' o).topList ↔ v ∈ (sph o).topList := fun o v => by
    rcases o with ⟨v', hv⟩; have : v' = 0 ∨ v' = 1 := by simp [BandKind.openings] at hv; wr_omega
    rcases this with rfl | rfl; exact h0tL_mem v; exact h1tL_mem v
  have hnd_w : ∀ o, (if (fun _ : Fin BandKind.planar.openings => false) o then (sph' o).topList.reverse
      else (sph' o).topList).Nodup := fun o => by
    rcases o with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
    rcases this with rfl | rfl; exact h0nd; exact h1nd
  have happ_w : ∀ o, H₁.host.map.AppearsAround (newFace o)
      (if (fun _ : Fin BandKind.planar.openings => false) o then (sph' o).topList.reverse
      else (sph' o).topList) := fun o => by
    rcases o with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
    rcases this with rfl | rfl; exact hbdry1_app; exact hbdry2_app
  let H' := H₁.withHoles (sph' := sph') hV_w hE_w hT_w (fun _ => false) newFace hface_old hnd_w happ_w
  obtain ⟨c0, c1, hc_app⟩ := hcells_math
  have hH_len : H.host.cells.length = outCells_math.length + 2 := by rw [hc_app]; simp
  have hH'_cells : H'.host.cells =
      outCells_det ++ [⟨sph0'.topList, sph0'.topList, [], bdry1.1⟩,
                       ⟨sph1'.topList, sph1'.topList, [], bdry2.1⟩] := by
    apply List.ext_getElem
    · rw [withHoles_cells_len, transportMapIso_cells_len, hH_len, hout_len, List.length_append]; rfl
    · intro j h1 h2
      have hj_H : j < H.host.cells.length := by
        rwa [withHoles_cells_len, transportMapIso_cells_len] at h1
      have hj_H1 : j < H₁.host.cells.length := (transportMapIso_cells_len H ψ_H).symm ▸ hj_H
      have hj_tot : j < outCells_det.length + 2 := by wr_omega
      by_cases hj_out : j < outCells_det.length
      · have hj_m : j < outCells_math.length := hout_len.symm ▸ hj_out
        have hne0 : (⟨j, hj_H1⟩ : Fin H₁.host.cells.length) ≠ H₁.hole o0 := fun heq => by
          have hv : j = (H.hole o0).1 := congrArg Fin.val heq
          rw [hhole0_math] at hv; wr_omega
        have hne1 : (⟨j, hj_H1⟩ : Fin H₁.host.cells.length) ≠ H₁.hole o1 := fun heq => by
          have hv : j = (H.hole o1).1 := congrArg Fin.val heq
          rw [hhole1_math] at hv; wr_omega
        have hget : H.host.cells[j]'hj_H = outCells_math[j]'hj_m := by
          have h := congrArg (fun l : List Cell => l.getD j emptyCell) hc_app
          rw [List.getD_eq_getElem _ _ hj_H, List.getD_eq_getElem _ _ (by simp; wr_omega),
            List.getElem_append_left hj_m] at h
          exact h
        have hlt := (H.host_rend.2.2.2.1 _ (List.getElem_mem hj_H)).2.2.2.choose
        have hlt_m : (outCells_math[j]'hj_m).face < H.host.map.F := hget ▸ hlt
        have hw := withHoles_cell_get H₁ hV_w hE_w hT_w (fun _ => false) newFace hface_old hnd_w happ_w ⟨j, hj_H1⟩
        rw [ite_eq_right hne0, ite_eq_right hne1] at hw
        have ht := transportMapIso_cell_get H ψ_H ⟨j, hj_H⟩ hlt
        rw [hw, List.getElem_append_left hj_out]
        change H₁.host.cells[j]'hj_H1 = _
        rw [ht, ← hout_match j hj_m hj_out hlt_m]
        have hfp : (H.host.cells[j]'hj_H).ports = (outCells_math[j]'hj_m).ports := congrArg Cell.ports hget
        have hfv : (H.host.cells[j]'hj_H).verts = (outCells_math[j]'hj_m).verts := congrArg Cell.verts hget
        have hfe : (H.host.cells[j]'hj_H).edges = (outCells_math[j]'hj_m).edges := congrArg Cell.edges hget
        have hff : (H.host.cells[j]'hj_H).face = (outCells_math[j]'hj_m).face := congrArg Cell.face hget
        simp only [Fin.getElem_fin]
        rw [hfp, hfv, hfe]
        congr 1; exact congrArg (fun x => (ψ_H.e x).1) (Fin.ext hff)
      · by_cases hj0 : j = outCells_det.length
        · subst hj0
          have heq0 : (⟨outCells_det.length, hj_H1⟩ : Fin H₁.host.cells.length) = H₁.hole o0 :=
            Fin.ext (by change outCells_det.length = (H.hole o0).1; rw [hhole0_math, hout_len])
          rw [List.getElem_append_right (le_refl _)]
          have hw := withHoles_cell_get H₁ hV_w hE_w hT_w (fun _ => false) newFace hface_old hnd_w happ_w ⟨outCells_det.length, hj_H1⟩
          rw [ite_eq_left heq0] at hw
          rw [hw]; simp [sph', newFace]
        · have hj1 : j = outCells_det.length + 1 := by wr_omega
          subst hj1
          have hne0 : (⟨outCells_det.length + 1, hj_H1⟩ : Fin H₁.host.cells.length) ≠ H₁.hole o0 := fun heq => by
            have hv : outCells_det.length + 1 = (H.hole o0).1 := congrArg Fin.val heq
            rw [hhole0_math, hout_len] at hv; wr_omega
          have heq1 : (⟨outCells_det.length + 1, hj_H1⟩ : Fin H₁.host.cells.length) = H₁.hole o1 :=
            Fin.ext (by change outCells_det.length + 1 = (H.hole o1).1; rw [hhole1_math, hout_len])
          rw [List.getElem_append_right (by wr_omega)]
          have hw := withHoles_cell_get H₁ hV_w hE_w hT_w (fun _ => false) newFace hface_old hnd_w happ_w ⟨outCells_det.length + 1, hj_H1⟩
          rw [ite_eq_right hne0, ite_eq_left heq1] at hw
          rw [hw]; simp [sph', newFace]
  refine ⟨H', ?_, ?_, ?_, rfl, rfl⟩
  · change Rendition.mk M_h2 (ψ_H.e ⟨H.host.outer, _⟩).1 H'.host.cells H.host.center = _
    rw [houter_det _, hH'_cells, hcenter0]
  · change (H.hole o0).1 = outCells_det.length; rw [hhole0_math, hout_len]
  · change (H.hole o1).1 = outCells_det.length + 1; rw [hhole1_math, hout_len]

private lemma lpPeelSphereDet_D_len (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    (lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other).D.length = Ds.length := by
  unfold lpPeelSphereDet
  split_ifs with hout
  · dsimp only; split_ifs <;> rfl
  · rfl

private lemma lpPeelSphereDet_Γ_len (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    (lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other).Γ.length = Γs.length := by
  unfold lpPeelSphereDet
  split_ifs with hout
  · dsimp only; split_ifs <;> exact List.length_map _
  · rfl

/-! ## 2. Stage 5 Complete Certificate Structure and Certification Theorem -/

public section

/-- Stage 5 certificate on opaque `(rc2, rb_det, cyc, sh)`: produces a `PlanarGiven` `G'`
preserving `Z, g, Vout, Eout, sel, cut, join, enter` while matching `sh.sph0`, `sh.sph1`,
`sh.host`, `sh.hole0`, `sh.hole1`, `sh.rev0`, `sh.rev1` verbatim. -/
structure PlanarSpheresHostCertAt (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (cc : PlanarCropCert I) (rc2 : PlanarRectDet) (rb_det : PlanarRefBandDet)
    (bc : PlanarBandCertAt I st cc rc2 rb_det)
    (sh : PlanarSpheresHostDet) where
  G' : PlanarGiven (p := I.p) (n := I.n) I.T I.hR I.arcChoice I.hN I.P I.c I.r I.blk I.L I.Gd
    I.gpairs I.nG I.gap
  hZ : G'.Z = bc.G.Z
  hg : G'.g = bc.G.g
  hVout : G'.Vout = bc.G.Vout
  hEout : G'.Eout = bc.G.Eout
  hcut : G'.rays.cut = bc.G.rays.cut
  hjoin : G'.rays.join = bc.G.rays.join
  henter : G'.rays.enter = bc.G.rays.enter
  hsel : G'.sel = bc.G.sel
  hsph0_M : (G'.sph ⟨0, by decide⟩).M = sh.sph0.M
  hsph0_fOpen : (G'.sph ⟨0, by decide⟩).fOpen.1 = sh.sph0.fOpen
  hsph0_fOut : (G'.sph ⟨0, by decide⟩).fOut.1 = sh.sph0.fOut
  hsph0_ports : (G'.sph ⟨0, by decide⟩).ports = sh.sph0.ports
  hsph0_cells : (G'.sph ⟨0, by decide⟩).cells = sh.sph0.cells
  hsph0_refs : ∀ k : Fin (G'.sph ⟨0, by decide⟩).cells.length,
    ((G'.sph ⟨0, by decide⟩).refs k).faceA.1 = sh.sph0.faceAs.getD k.1 0 ∧
    ((G'.sph ⟨0, by decide⟩).refs k).faceB.1 = sh.sph0.faceBs.getD k.1 0 ∧
    ∀ a ∈ (G'.sph ⟨0, by decide⟩).cells[k].ports, ∀ b ∈ (G'.sph ⟨0, by decide⟩).cells[k].ports,
      (((G'.sph ⟨0, by decide⟩).refs k).chord a b).1 = sh.sph0.chord k.1 a b
  hsph0_DΓ : ∀ i : Fin (3 * I.n + 2),
    (G'.sph ⟨0, by decide⟩).D i = sh.sph0.D.getD i.1 ⟨[], []⟩ ∧
    ((G'.sph ⟨0, by decide⟩).Γ i).map Fin.val = sh.sph0.Γ.getD i.1 []
  hsph0_D_len : sh.sph0.D.length = 3 * I.n + 2
  hsph0_Γ_len : sh.sph0.Γ.length = 3 * I.n + 2
  hsph0_insideV : sh.sph0.insideV = List.ofFn fun i => setMask I.S.graph.n ((G'.sph ⟨0, by decide⟩).insideV i)
  hsph0_insideE : sh.sph0.insideE = List.ofFn fun i => setMask I.S.graph.m ((G'.sph ⟨0, by decide⟩).insideE i)
  hsph0_coreV : sh.sph0.coreV = setMask I.S.graph.n (G'.sph ⟨0, by decide⟩).coreV
  hsph0_coreE : sh.sph0.coreE = setMask I.S.graph.m (G'.sph ⟨0, by decide⟩).coreE
  hsph1_M : (G'.sph ⟨1, by decide⟩).M = sh.sph1.M
  hsph1_fOpen : (G'.sph ⟨1, by decide⟩).fOpen.1 = sh.sph1.fOpen
  hsph1_fOut : (G'.sph ⟨1, by decide⟩).fOut.1 = sh.sph1.fOut
  hsph1_ports : (G'.sph ⟨1, by decide⟩).ports = sh.sph1.ports
  hsph1_cells : (G'.sph ⟨1, by decide⟩).cells = sh.sph1.cells
  hsph1_refs : ∀ k : Fin (G'.sph ⟨1, by decide⟩).cells.length,
    ((G'.sph ⟨1, by decide⟩).refs k).faceA.1 = sh.sph1.faceAs.getD k.1 0 ∧
    ((G'.sph ⟨1, by decide⟩).refs k).faceB.1 = sh.sph1.faceBs.getD k.1 0 ∧
    ∀ a ∈ (G'.sph ⟨1, by decide⟩).cells[k].ports, ∀ b ∈ (G'.sph ⟨1, by decide⟩).cells[k].ports,
      (((G'.sph ⟨1, by decide⟩).refs k).chord a b).1 = sh.sph1.chord k.1 a b
  hsph1_DΓ : ∀ i : Fin (3 * I.n + 2),
    (G'.sph ⟨1, by decide⟩).D i = sh.sph1.D.getD i.1 ⟨[], []⟩ ∧
    ((G'.sph ⟨1, by decide⟩).Γ i).map Fin.val = sh.sph1.Γ.getD i.1 []
  hsph1_D_len : sh.sph1.D.length = 3 * I.n + 2
  hsph1_Γ_len : sh.sph1.Γ.length = 3 * I.n + 2
  hsph1_insideV : sh.sph1.insideV = List.ofFn fun i => setMask I.S.graph.n ((G'.sph ⟨1, by decide⟩).insideV i)
  hsph1_insideE : sh.sph1.insideE = List.ofFn fun i => setMask I.S.graph.m ((G'.sph ⟨1, by decide⟩).insideE i)
  hsph1_coreV : sh.sph1.coreV = setMask I.S.graph.n (G'.sph ⟨1, by decide⟩).coreV
  hsph1_coreE : sh.sph1.coreE = setMask I.S.graph.m (G'.sph ⟨1, by decide⟩).coreE
  hhost : G'.H.host = sh.host
  hhole0 : (G'.H.hole ⟨0, by decide⟩).1 = sh.hole0
  hhole1 : (G'.H.hole ⟨1, by decide⟩).1 = sh.hole1
  hrev0 : G'.H.rev ⟨0, by decide⟩ = sh.rev0
  hrev1 : G'.H.rev ⟨1, by decide⟩ = sh.rev1

abbrev PlanarSpheresHostCert (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (cc : PlanarCropCert I) (bc : PlanarBandCert I st cc) :=
  PlanarSpheresHostCertAt I st cc (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    bc (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))))

end

set_option maxHeartbeats 400000 in
private theorem doublePeel_host_core {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H_math : PlanarHost S Z Vout Eout sph)
    {M_math : NodeMap} {outer_ref : Fin M_math.F}
    {surfCells : List Cell} {surfRefs : ∀ k : Fin surfCells.length, CellRefinement M_math surfCells[k]}
    {Γ1_math Γ2_math : List (Fin M_math.F)}
    (ph : PlanarHostPeelExplicit M_math outer_ref surfCells surfRefs Γ1_math Γ2_math
      (sph ⟨0, by decide⟩).topList (sph ⟨1, by decide⟩).topList
      H_math.host (H_math.hole ⟨0, by decide⟩).1 (H_math.hole ⟨1, by decide⟩).1)
    (rb_det : PlanarRefBandDet) (φ_ref : NodeMapIso M_math rb_det.M_ref)
    (houter_ref : (φ_ref.e outer_ref).1 = rb_det.outer_ref)
    (hsurfCells_len : rb_det.surfCells.length = surfCells.length)
    (hsurfCells_get : ∀ k : Fin surfCells.length,
      rb_det.surfCells[k.1]'(hsurfCells_len.symm ▸ k.2) =
        { surfCells[k] with face := (φ_ref.e (surfRefs k).faceA).1 })
    (hsurfFaceAs : ∀ k : Fin surfCells.length,
      rb_det.surfFaceAs.getD k.1 0 = (φ_ref.e (surfRefs k).faceA).1)
    (Γ1_raw Γ2_raw : List ℕ)
    (hΓ1_spec :
      let Γ := lcFlagsFin rb_det.M_ref Γ1_raw
      Γ.map Fin.val = Γ1_raw ∧ rb_det.M_ref.IsCycle Γ ∧
      (∀ z : Fin M_math.F, rb_det.M_ref.OnCycle Γ (φ_ref.e z) ↔ M_math.OnCycle Γ1_math z) ∧
      (∀ a b : Fin M_math.F, rb_det.M_ref.SameFaceSide Γ (φ_ref.e a) (φ_ref.e b) ↔ M_math.SameFaceSide Γ1_math a b))
    (hΓ2_spec :
      let Γ := lcFlagsFin rb_det.M_ref Γ2_raw
      Γ.map Fin.val = Γ2_raw ∧ rb_det.M_ref.IsCycle Γ ∧
      (∀ z : Fin M_math.F, rb_det.M_ref.OnCycle Γ (φ_ref.e z) ↔ M_math.OnCycle Γ2_math z) ∧
      (∀ a b : Fin M_math.F, rb_det.M_ref.SameFaceSide Γ (φ_ref.e a) (φ_ref.e b) ↔ M_math.SameFaceSide Γ2_math a b))
    (sph0' sph1' : BandSphere S.graph n)
    (htop0_len : sph0'.topList.length = (lcFlagsFin rb_det.M_ref Γ1_raw).length)
    (htop0_lab : ∀ i : Fin (lcFlagsFin rb_det.M_ref Γ1_raw).length,
      rb_det.M_ref.lab (lcFlagsFin rb_det.M_ref Γ1_raw)[i] = some (sph0'.topList[i.1]'(htop0_len.symm ▸ i.2)))
    (htop1_len : sph1'.topList.length = (lcFlagsFin rb_det.M_ref Γ2_raw).length)
    (htop1_lab : ∀ i : Fin (lcFlagsFin rb_det.M_ref Γ2_raw).length,
      rb_det.M_ref.lab (lcFlagsFin rb_det.M_ref Γ2_raw)[i] = some (sph1'.topList[i.1]'(htop1_len.symm ▸ i.2)))
    (h0coreV : sph0'.coreV = (sph ⟨0, by decide⟩).coreV)
    (h0coreE : sph0'.coreE = (sph ⟨0, by decide⟩).coreE)
    (h0tL_mem : ∀ v, v ∈ sph0'.topList ↔ v ∈ (sph ⟨0, by decide⟩).topList)
    (h0nd : sph0'.topList.Nodup)
    (h1coreV : sph1'.coreV = (sph ⟨1, by decide⟩).coreV)
    (h1coreE : sph1'.coreE = (sph ⟨1, by decide⟩).coreE)
    (h1tL_mem : ∀ v, v ∈ sph1'.topList ↔ v ∈ (sph ⟨1, by decide⟩).topList)
    (h1nd : sph1'.topList.Nodup) :
    ∃ (hout : rb_det.outer_ref < rb_det.M_ref.F),
      let pl1 := lcPeelDet rb_det.M_ref (lcFlagsFin rb_det.M_ref Γ1_raw) ⟨rb_det.outer_ref, hout⟩
      ∃ (hout1 : pl1.2.2.1.getD rb_det.outer_ref 0 < pl1.1.F),
        let Γ2_h1 := Γ2_raw.map fun z => pl1.2.2.1.getD z 0
        let pl2 := lcPeelDet pl1.1 (lcFlagsFin pl1.1 Γ2_h1) ⟨pl1.2.2.1.getD rb_det.outer_ref 0, hout1⟩
        let outCells_det :=
          ((List.range rb_det.surfCells.length).filter fun k =>
            let fA := rb_det.surfFaceAs.getD k 0
            decide (pl1.2.1.getD fA 0 = 1 ∧ pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1)).map fun k =>
            let c := rb_det.surfCells.getD k emptyCell
            let fA := rb_det.surfFaceAs.getD k 0
            Cell.mk c.ports c.verts c.edges (pl2.2.2.1.getD (pl1.2.2.1.getD fA 0) 0)
        ∃ H' : PlanarHost S Z Vout Eout (fun o => if o.1 = 0 then sph0' else sph1'),
          H'.host = ⟨pl2.1, pl2.2.2.1.getD (pl1.2.2.1.getD rb_det.outer_ref 0) 0,
            outCells_det ++ [⟨sph0'.topList, sph0'.topList, [], pl2.2.2.1.getD pl1.2.2.2 0⟩,
                             ⟨sph1'.topList, sph1'.topList, [], pl2.2.2.2⟩], 0⟩ ∧
          (H'.hole ⟨0, by decide⟩).1 = outCells_det.length ∧
          (H'.hole ⟨1, by decide⟩).1 = outCells_det.length + 1 ∧
          H'.rev ⟨0, by decide⟩ = false ∧
          H'.rev ⟨1, by decide⟩ = false := by
  classical
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  have hout : rb_det.outer_ref < rb_det.M_ref.F := houter_ref ▸ (φ_ref.e outer_ref).2
  have hM_det : rb_det.M_ref.IsValid := φ_ref.isValid_of ph.hM
  have hχ_det : rb_det.M_ref.eulerChar = 2 := φ_ref.eulerChar_eq.trans ph.hχ
  let fOutDet : Fin rb_det.M_ref.F := ⟨rb_det.outer_ref, hout⟩
  have hfOut_eq : φ_ref.e outer_ref = fOutDet := Fin.ext houter_ref
  let Γ1Top := lcFlagsFin rb_det.M_ref Γ1_raw
  let Γ2Top := lcFlagsFin rb_det.M_ref Γ2_raw
  obtain ⟨_, hΓ1_cyc, hΓ1_onC, hΓ1_sfs⟩ := hΓ1_spec
  obtain ⟨hΓ2_map, hΓ2_cyc, hΓ2_onC, _⟩ := hΓ2_spec
  -- Cut 1 along `Γ1Top`.
  obtain ⟨ψ1a, hψ1a_in, hψ1a_bdry⟩ :=
    splitSide_iso_of_onCycle φ_ref ph.hM ph.hχ ph.hΓ1 hΓ1_cyc hΓ1_onC outer_ref
  obtain ⟨hside1_det, ψ1b, hψ1b_in, hψ1b_bdry⟩ := lcPeelDet_spec hM_det hχ_det hΓ1_cyc fOutDet
  let pl1 := lcPeelDet rb_det.M_ref Γ1Top fOutDet
  have hsplit1_eq : rb_det.M_ref.splitSide hM_det hχ_det Γ1Top hΓ1_cyc (φ_ref.e outer_ref) =
      rb_det.M_ref.splitSide hM_det hχ_det Γ1Top hΓ1_cyc fOutDet :=
    splitSide_eq_of_side_val hM_det hχ_det hΓ1_cyc houter_ref
  let M₁ := M_math.splitSide ph.hM ph.hχ Γ1_math ph.hΓ1 outer_ref
  let outer₁ := M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref
    outer_ref (Or.inl (Relation.EqvGen.refl _))
  let hole₁₁ := M_math.toMap.splitBdryFlag ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref
  let ψ1 : NodeMapIso M₁ pl1.1 := ψ1a.trans ((NodeMapIso.ofEq hsplit1_eq).trans ψ1b)
  have hM1_det : pl1.1.IsValid := ψ1.isValid_of ph.hM1
  have hχ1_det : pl1.1.eulerChar = 2 := ψ1.eulerChar_eq.trans ph.hχ1
  have hψ1_in : ∀ z (hz : onChosenSide M_math.toMap Γ1_math outer_ref z),
      (ψ1.e (M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref z (Or.inl hz))).1 =
        pl1.2.2.1.getD (φ_ref.e z).1 0 := by
    intro z hz
    obtain ⟨hz', h1⟩ := hψ1a_in z (Or.inl hz)
    have h2 := splitIn_ofEq_side hM_det hχ_det hΓ1_cyc hfOut_eq (φ_ref.e z) hz'
    change (ψ1b.e ((NodeMapIso.ofEq hsplit1_eq).e (ψ1a.e _))).1 = _
    rw [h1, h2]
    exact hψ1b_in (φ_ref.e z) (hfOut_eq ▸ hz')
  have houter1_val : (ψ1.e outer₁).1 = pl1.2.2.1.getD rb_det.outer_ref 0 := by
    rw [← houter_ref]; exact hψ1_in outer_ref (Relation.EqvGen.refl _)
  have hout1 : pl1.2.2.1.getD rb_det.outer_ref 0 < pl1.1.F := houter1_val ▸ (ψ1.e outer₁).2
  let fOut1 : Fin pl1.1.F := ⟨pl1.2.2.1.getD rb_det.outer_ref 0, hout1⟩
  have hfOut1_eq : ψ1.e outer₁ = fOut1 := Fin.ext houter1_val
  let bdry1_det : Fin pl1.1.F := ψ1b.e (rb_det.M_ref.toMap.splitBdryFlag hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet)
  have hbdry1_val : bdry1_det.1 = pl1.2.2.2 := hψ1b_bdry
  have hbdry1_sf : pl1.1.SameFace (ψ1.e hole₁₁) bdry1_det := by
    have h1 : (rb_det.M_ref.splitSide hM_det hχ_det Γ1Top hΓ1_cyc fOutDet).SameFace
        ((NodeMapIso.ofEq hsplit1_eq).e (ψ1a.e hole₁₁))
        (rb_det.M_ref.toMap.splitBdryFlag hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet) := by
      rw [← splitBdryFlag_ofEq_side hM_det hχ_det hΓ1_cyc hfOut_eq]
      exact ((NodeMapIso.ofEq hsplit1_eq).sameFace_iff _ _).mpr hψ1a_bdry
    exact (ψ1b.sameFace_iff _ _).mpr h1
  have hbdry1_app : pl1.1.AppearsAround bdry1_det sph0'.topList :=
    (ψ1b.appearsAround_iff _ _).mpr
      (NodeMap.splitSide_appearsAround_bdry hM_det hχ_det hΓ1_cyc sph0'.topList htop0_len htop0_lab)
  -- Lift `Γ2Top` into `pl1.1` (`Γ2_h1`).
  let Γ2_h1_raw := Γ2_raw.map fun z => pl1.2.2.1.getD z 0
  let Γ2_h1 := lcFlagsFin pl1.1 Γ2_h1_raw
  let Γ2' : List (Fin M₁.F) := Γ2_math.pmap
    (fun c hc => M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref c (Or.inl (ph.hΓ2_on c hc).1))
    (fun _ h => h)
  let Γ2_math_det := Γ2_math.map φ_ref.e
  have hΓ2m_in : ∀ c ∈ Γ2_math_det,
      onChosenSide rb_det.M_ref.toMap Γ1Top fOutDet c ∧
      onChosenSide rb_det.M_ref.toMap Γ1Top fOutDet (rb_det.M_ref.t2 c) := by
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2⟩ := ph.hΓ2_on c0 hc0
    rw [← hfOut_eq, φ_ref.map_t2]
    exact ⟨(hΓ1_sfs c0 outer_ref).mpr h1, (hΓ1_sfs (M_math.t2 c0) outer_ref).mpr h2⟩
  have honC_2det : ∀ z : Fin rb_det.M_ref.F,
      rb_det.M_ref.OnCycle Γ2Top z ↔ rb_det.M_ref.OnCycle Γ2_math_det z := by
    intro z
    obtain ⟨z0, rfl⟩ := φ_ref.e.surjective z
    rw [hΓ2_onC z0]
    constructor
    · rintro ⟨c, hc, hse⟩
      exact ⟨φ_ref.e c, List.mem_map_of_mem hc, (φ_ref.sameEdge_iff c z0).mpr hse⟩
    · rintro ⟨w, hw, hse⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact ⟨c, hc, (φ_ref.sameEdge_iff c z0).mp hse⟩
  obtain ⟨hΓ2s_cyc, hΓ2s_onC, _⟩ :=
    splitSide_lift_cycle hM_det hχ_det hΓ1_cyc fOutDet hΓ2m_in hΓ2_cyc honC_2det
  have hΓ2d_in : ∀ c ∈ Γ2Top,
      onChosenSide rb_det.M_ref.toMap Γ1Top fOutDet c ∧
      onChosenSide rb_det.M_ref.toMap Γ1Top fOutDet (rb_det.M_ref.t2 c) :=
    fun c hc => onChosenSide_of_onCycle hM_det.1 hΓ2m_in
      ((honC_2det c).mp ⟨c, hc, rb_det.M_ref.toMap.sameEdge_refl c⟩)
  let S1_det := rb_det.M_ref.splitSide hM_det hχ_det Γ1Top hΓ1_cyc fOutDet
  let Γ2_s_in : List (Fin S1_det.F) := Γ2Top.pmap
    (fun c hc => rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet c (Or.inl (hΓ2d_in c hc).1))
    (fun _ h => h)
  let Γ2_m_in : List (Fin S1_det.F) := Γ2_math_det.pmap
    (fun c hc => rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet c (Or.inl (hΓ2m_in c hc).1))
    (fun _ h => h)
  let Γ2_cand : List (Fin pl1.1.F) := Γ2_s_in.map ψ1b.e
  have hlen_2s : Γ2_s_in.length = Γ2Top.length := List.length_pmap
  have hlen_2c : Γ2_cand.length = Γ2Top.length := by rw [List.length_map, hlen_2s]
  have hlen_2m : Γ2_m_in.length = Γ2_math.length :=
    List.length_pmap.trans (List.length_map (f := φ_ref.e))
  have hΓ2c_val : Γ2_cand.map Fin.val = Γ2_h1_raw := by
    dsimp only [Γ2_h1_raw]
    rw [← hΓ2_map]
    apply List.ext_getElem (by rw [List.length_map, hlen_2c, List.length_map, List.length_map])
    intro j h1 h2
    have hj : j < Γ2Top.length := by rw [List.length_map, hlen_2c] at h1; exact h1
    conv_lhs => rw [List.getElem_map]; dsimp only [Γ2_cand]; rw [List.getElem_map]
    conv_rhs => rw [List.getElem_map, List.getElem_map]
    have hgs : Γ2_s_in[j]'(hlen_2s.symm ▸ hj) =
        rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet (Γ2Top[j]'hj)
          (Or.inl (hΓ2d_in _ (List.getElem_mem hj)).1) := List.getElem_pmap _ _ (hlen_2s.symm ▸ hj)
    rw [hgs]
    exact hψ1b_in (Γ2Top[j]'hj) (Or.inl (hΓ2d_in _ (List.getElem_mem hj)).1)
  have hΓ2_h1_eq : Γ2_h1 = Γ2_cand := by
    dsimp only [Γ2_h1]; rw [← hΓ2c_val]; exact lcFlagsFin_map_val pl1.1 Γ2_cand
  have hlen_2' : Γ2'.length = Γ2_math.length := List.length_pmap
  have hΓ2_m_eq : Γ2'.map ψ1.e = Γ2_m_in.map ψ1b.e := by
    apply List.ext_getElem
    · rw [List.length_map, hlen_2', List.length_map, hlen_2m]
    · intro j h1 h2
      have hj : j < Γ2_math.length := by rwa [List.length_map, hlen_2'] at h1
      apply Fin.ext
      have hL : ((Γ2'.map ψ1.e)[j]'h1).1 =
          (ψ1.e (M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref
            (Γ2_math[j]'hj) (Or.inl (ph.hΓ2_on _ (List.getElem_mem hj)).1))).1 := by
        have h1' := List.getElem_map (f := ψ1.e) (l := Γ2') (i := j) (h := h1)
        have h2' : Γ2'[j]'(hlen_2'.symm ▸ hj) =
            M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref
              (Γ2_math[j]'hj) (Or.inl (ph.hΓ2_on _ (List.getElem_mem hj)).1) :=
          List.getElem_pmap _ _ (hlen_2'.symm ▸ hj)
        exact congrArg Fin.val (h1'.trans (congrArg ψ1.e h2'))
      have hR : ((Γ2_m_in.map ψ1b.e)[j]'h2).1 = (ψ1b.e (Γ2_m_in[j]'(hlen_2m.symm ▸ hj))).1 :=
        congrArg Fin.val (List.getElem_map (f := ψ1b.e))
      have hgm : Γ2_m_in[j]'(hlen_2m.symm ▸ hj) =
          rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet (φ_ref.e (Γ2_math[j]'hj))
            (Or.inl (hΓ2m_in _ (List.mem_map_of_mem (List.getElem_mem hj))).1) := by
        refine (List.getElem_pmap _ _ (hlen_2m.symm ▸ hj)).trans ?_
        exact splitIn_congr (List.getElem_map (f := φ_ref.e)) _ _
      exact hL.trans ((hψ1_in _ (ph.hΓ2_on _ (List.getElem_mem hj)).1).trans
        ((hψ1b_in _ _).symm.trans ((congrArg (fun z => (ψ1b.e z).1) hgm.symm).trans hR.symm)))
  have hΓ2_h1_cyc : pl1.1.IsCycle Γ2_h1 := by
    rw [hΓ2_h1_eq]; exact (ψ1b.isCycle_iff Γ2_s_in).mp hΓ2s_cyc
  have hΓ2_h1_onC : ∀ x : Fin M₁.F, pl1.1.OnCycle Γ2_h1 (ψ1.e x) ↔ M₁.OnCycle Γ2' x := by
    intro x
    obtain ⟨u, hu⟩ := ψ1b.e.surjective (ψ1.e x)
    have hstep0 : pl1.1.OnCycle Γ2_h1 (ψ1.e x) ↔ pl1.1.OnCycle (Γ2_s_in.map ψ1b.e) (ψ1b.e u) := by
      rw [hΓ2_h1_eq, ← hu]
    have hstep1 : pl1.1.OnCycle (Γ2_s_in.map ψ1b.e) (ψ1b.e u) ↔ S1_det.OnCycle Γ2_s_in u :=
      ψ1b.onCycle_iff Γ2_s_in u
    have hstep2 : S1_det.OnCycle Γ2_s_in u ↔ S1_det.OnCycle Γ2_m_in u := hΓ2s_onC u
    have hstep3 : S1_det.OnCycle Γ2_m_in u ↔ pl1.1.OnCycle (Γ2_m_in.map ψ1b.e) (ψ1b.e u) :=
      (ψ1b.onCycle_iff Γ2_m_in u).symm
    have hstep4 : pl1.1.OnCycle (Γ2_m_in.map ψ1b.e) (ψ1b.e u) ↔ pl1.1.OnCycle (Γ2'.map ψ1.e) (ψ1.e x) :=
      ((congrArg (fun z => pl1.1.OnCycle (Γ2_m_in.map ψ1b.e) z) hu).trans
        (congrArg (fun C => pl1.1.OnCycle C (ψ1.e x)) hΓ2_m_eq.symm)).to_iff
    exact hstep0.trans (hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans (ψ1.onCycle_iff Γ2' x)))))
  have hΓ2_h1_len : sph1'.topList.length = Γ2_h1.length :=
    htop1_len.trans (hlen_2c.symm.trans (congrArg List.length hΓ2_h1_eq.symm))
  have hΓ2_h1_lab : ∀ i : Fin Γ2_h1.length,
      pl1.1.lab Γ2_h1[i] = some (sph1'.topList[i.1]'(hΓ2_h1_len.symm ▸ i.2)) := by
    intro i
    have hlen_eq : Γ2_h1.length = Γ2Top.length := (congrArg List.length hΓ2_h1_eq).trans hlen_2c
    have hi : i.1 < Γ2Top.length := hlen_eq ▸ i.2
    have hg : Γ2_h1[i] = ψ1b.e (Γ2_s_in[i.1]'(hlen_2s.symm ▸ hi)) := by
      have h1 : Γ2_h1[i.1]'i.2 = Γ2_cand[i.1]'(hlen_2c.symm ▸ hi) := by
        have h := congrArg (fun l : List (Fin pl1.1.F) => l.getD i.1 (Γ2_h1[i])) hΓ2_h1_eq
        rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ (hlen_2c.symm ▸ hi)] at h
        exact h
      exact h1.trans (List.getElem_map (f := ψ1b.e))
    have hgs : Γ2_s_in[i.1]'(hlen_2s.symm ▸ hi) =
        rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet (Γ2Top[i.1]'hi)
          (Or.inl (hΓ2d_in _ (List.getElem_mem hi)).1) := List.getElem_pmap _ _ (hlen_2s.symm ▸ hi)
    have hlab_out : S1_det.lab (Γ2_s_in[i.1]'(hlen_2s.symm ▸ hi)) = rb_det.M_ref.lab (Γ2Top[i.1]'hi) :=
      congrArg rb_det.M_ref.lab
        ((congrArg (rb_det.M_ref.toMap.splitOut hM_det.1 hχ_det Γ1Top hΓ1_cyc fOutDet) hgs).trans
          (Map.splitOut_splitIn hM_det.1 hχ_det hΓ1_cyc (Γ2Top[i.1]'hi) _))
    exact (congrArg pl1.1.lab hg).trans
      ((ψ1b.map_lab (Γ2_s_in[i.1]'(hlen_2s.symm ▸ hi))).trans
        (hlab_out.trans (htop1_lab ⟨i.1, hi⟩)))
  -- Cut 2 along `Γ2_h1`.
  obtain ⟨ψ2a, hψ2a_in, hψ2a_bdry⟩ :=
    splitSide_iso_of_onCycle ψ1 ph.hM1 ph.hχ1 ph.hΓ2' hΓ2_h1_cyc hΓ2_h1_onC outer₁
  obtain ⟨hside2_det, ψ2b, hψ2b_in, hψ2b_bdry⟩ := lcPeelDet_spec hM1_det hχ1_det hΓ2_h1_cyc fOut1
  let pl2 := lcPeelDet pl1.1 Γ2_h1 fOut1
  have hsplit2_eq : pl1.1.splitSide hM1_det hχ1_det Γ2_h1 hΓ2_h1_cyc (ψ1.e outer₁) =
      pl1.1.splitSide hM1_det hχ1_det Γ2_h1 hΓ2_h1_cyc fOut1 :=
    splitSide_eq_of_side_val hM1_det hχ1_det hΓ2_h1_cyc houter1_val
  let M₂ := M₁.splitSide ph.hM1 ph.hχ1 Γ2' ph.hΓ2' outer₁
  let ψ2 : NodeMapIso M₂ pl2.1 := ψ2a.trans ((NodeMapIso.ofEq hsplit2_eq).trans ψ2b)
  let ψ_H : NodeMapIso H_math.host.map pl2.1 := (NodeMapIso.ofEq ph.hhost_map).trans ψ2
  have hψ2_in : ∀ y (hy : onChosenSide M₁.toMap Γ2' outer₁ y),
      (ψ2.e (M₁.toMap.splitIn ph.hM1.1 ph.hχ1 Γ2' ph.hΓ2' outer₁ y (Or.inl hy))).1 =
        pl2.2.2.1.getD (ψ1.e y).1 0 := by
    intro y hy
    obtain ⟨hy', h1⟩ := hψ2a_in y (Or.inl hy)
    have h2 := splitIn_ofEq_side hM1_det hχ1_det hΓ2_h1_cyc hfOut1_eq (ψ1.e y) hy'
    change (ψ2b.e ((NodeMapIso.ofEq hsplit2_eq).e (ψ2a.e _))).1 = _
    rw [h1, h2]
    exact hψ2b_in (ψ1.e y) (hfOut1_eq ▸ hy')
  have hψH_in : ∀ (x : Fin H_math.host.map.F) (y : Fin M₁.F) (hy : onChosenSide M₁.toMap Γ2' outer₁ y),
      x.1 = (M₁.toMap.splitIn ph.hM1.1 ph.hχ1 Γ2' ph.hΓ2' outer₁ y (Or.inl hy)).1 →
      (ψ_H.e x).1 = pl2.2.2.1.getD (ψ1.e y).1 0 := by
    intro x y hy hx
    have hxeq : (NodeMapIso.ofEq ph.hhost_map).e x =
        M₁.toMap.splitIn ph.hM1.1 ph.hχ1 Γ2' ph.hΓ2' outer₁ y (Or.inl hy) :=
      Fin.ext ((ofEq_e_val' ph.hhost_map x).trans hx)
    change (ψ2.e ((NodeMapIso.ofEq ph.hhost_map).e x)).1 = _
    rw [hxeq]
    exact hψ2_in y hy
  let outCells_det :=
    ((List.range rb_det.surfCells.length).filter fun k =>
      let fA := rb_det.surfFaceAs.getD k 0
      decide (pl1.2.1.getD fA 0 = 1 ∧ pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1)).map fun k =>
      let c := rb_det.surfCells.getD k emptyCell
      let fA := rb_det.surfFaceAs.getD k 0
      Cell.mk c.ports c.verts c.edges (pl2.2.2.1.getD (pl1.2.2.1.getD fA 0) 0)
  -- Verify `bdry1_in2` and `bdry2_det`.
  have h11_on : onChosenSide pl1.1.toMap Γ2_h1 fOut1 (ψ1.e hole₁₁) := by
    have h1 : M₁.toMap.SameFaceSide Γ2' hole₁₁ outer₁ := ph.hhole11_in2
    have h2 : pl1.1.toMap.SameFaceSide (Γ2'.map ψ1.e) (ψ1.e hole₁₁) (ψ1.e outer₁) :=
      (ψ1.sameFaceSide_iff Γ2' hole₁₁ outer₁).mpr h1
    have h3 : pl1.1.toMap.SameFaceSide Γ2_h1 (ψ1.e hole₁₁) (ψ1.e outer₁) :=
      (Map.sameFaceSide_iff_of_onCycle_iff (fun w => by
        obtain ⟨u, rfl⟩ := ψ1.e.surjective w
        rw [hΓ2_h1_onC u, ψ1.onCycle_iff]) _ _).mpr h2
    rwa [hfOut1_eq] at h3
  have hbdry1_in2 : onChosenSide pl1.1.toMap Γ2_h1 fOut1 bdry1_det :=
    Relation.EqvGen.trans _ _ _ (sameFace_implies_sameFaceSide hbdry1_sf.symm) h11_on
  let bdry1_in2 : Fin pl2.1.F :=
    ψ2b.e (pl1.1.toMap.splitIn hM1_det.1 hχ1_det Γ2_h1 hΓ2_h1_cyc fOut1 bdry1_det (Or.inl hbdry1_in2))
  let bdry2_det : Fin pl2.1.F :=
    ψ2b.e (pl1.1.toMap.splitBdryFlag hM1_det.1 hχ1_det Γ2_h1 hΓ2_h1_cyc fOut1)
  have hbdry1_in2_val : bdry1_in2.1 = pl2.2.2.1.getD pl1.2.2.2 0 := by
    rw [← hbdry1_val]; exact hψ2b_in bdry1_det (Or.inl hbdry1_in2)
  have hbdry2_val : bdry2_det.1 = pl2.2.2.2 := hψ2b_bdry
  have hbdry1_in2_app : pl2.1.AppearsAround bdry1_in2 sph0'.topList :=
    lcCut_in_app hM1_det hχ1_det hΓ2_h1_cyc ψ2b hbdry1_in2 hbdry1_app
  have hbdry2_app : pl2.1.AppearsAround bdry2_det sph1'.topList :=
    (ψ2b.appearsAround_iff _ _).mpr
      (NodeMap.splitSide_appearsAround_bdry hM1_det hχ1_det hΓ2_h1_cyc sph1'.topList hΓ2_h1_len hΓ2_h1_lab)
  let hole₁₂ := M₁.toMap.splitIn ph.hM1.1 ph.hχ1 Γ2' ph.hΓ2' outer₁ hole₁₁ (Or.inl ph.hhole11_in2)
  let hole₂₂ := M₁.toMap.splitBdryFlag ph.hM1.1 ph.hχ1 Γ2' ph.hΓ2' outer₁
  have hbdry1_in2_sf : pl2.1.SameFace (ψ2.e hole₁₂) bdry1_in2 := by
    obtain ⟨h11_in', h2a_eq⟩ := hψ2a_in hole₁₁ (Or.inl ph.hhole11_in2)
    have h2_eq := splitIn_ofEq_side hM1_det hχ1_det hΓ2_h1_cyc hfOut1_eq (ψ1.e hole₁₁) h11_in'
    have hpsi2_hole12 : ψ2.e hole₁₂ =
        ψ2b.e (pl1.1.toMap.splitIn hM1_det.1 hχ1_det Γ2_h1 hΓ2_h1_cyc fOut1 (ψ1.e hole₁₁) (hfOut1_eq ▸ h11_in')) := by
      change ψ2b.e ((NodeMapIso.ofEq hsplit2_eq).e (ψ2a.e hole₁₂)) = _
      rw [h2a_eq, h2_eq]
    rw [hpsi2_hole12]
    rw [splitIn_congr (rfl : ψ1.e hole₁₁ = ψ1.e hole₁₁) (hfOut1_eq ▸ h11_in') (Or.inl h11_on)]
    exact (lcCut_in_sameFace hM1_det hχ1_det hΓ2_h1_cyc ψ2b h11_on hbdry1_in2).mpr hbdry1_sf
  have hbdry2_sf : pl2.1.SameFace (ψ2.e hole₂₂) bdry2_det := by
    have h1 : (pl1.1.splitSide hM1_det hχ1_det Γ2_h1 hΓ2_h1_cyc fOut1).SameFace
        ((NodeMapIso.ofEq hsplit2_eq).e (ψ2a.e hole₂₂))
        (pl1.1.toMap.splitBdryFlag hM1_det.1 hχ1_det Γ2_h1 hΓ2_h1_cyc fOut1) := by
      rw [← splitBdryFlag_ofEq_side hM1_det hχ1_det hΓ2_h1_cyc hfOut1_eq]
      exact ((NodeMapIso.ofEq hsplit2_eq).sameFace_iff _ _).mpr hψ2a_bdry
    exact (ψ2b.sameFace_iff _ _).mpr h1
  -- Compare `outCells_det` with `ph.outCells`.
  let keepK := (List.finRange surfCells.length).filter fun k =>
    decide (onChosenSide M_math.toMap Γ1_math outer_ref (surfRefs k).faceA ∧
            onChosenSide M_math.toMap Γ2_math outer_ref (surfRefs k).faceA)
  have hkeepK_eq : keepK.map Fin.val =
      (List.range rb_det.surfCells.length).filter fun k =>
        let fA := rb_det.surfFaceAs.getD k 0
        decide (pl1.2.1.getD fA 0 = 1 ∧ pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1) := by
    rw [hsurfCells_len]
    simpa [keepK] using
      (finRange_filter_map
        (fun k : Fin surfCells.length =>
          decide (onChosenSide M_math.toMap Γ1_math outer_ref (surfRefs k).faceA ∧
                  onChosenSide M_math.toMap Γ2_math outer_ref (surfRefs k).faceA))
        (fun k =>
          let fA := rb_det.surfFaceAs.getD k 0
          decide (pl1.2.1.getD fA 0 = 1 ∧ pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1))
        Fin.val id
        (fun k => by
          dsimp only
          rw [hsurfFaceAs k]
          have h1_iff : pl1.2.1.getD (φ_ref.e (surfRefs k).faceA).1 0 = 1 ↔
              onChosenSide M_math.toMap Γ1_math outer_ref (surfRefs k).faceA :=
            (hside1_det (φ_ref.e (surfRefs k).faceA)).trans <|
              (by rw [← hfOut_eq] : rb_det.M_ref.SameFaceSide Γ1Top fOutDet (φ_ref.e (surfRefs k).faceA) ↔
                rb_det.M_ref.SameFaceSide Γ1Top (φ_ref.e outer_ref) (φ_ref.e (surfRefs k).faceA)).trans <|
              (hΓ1_sfs outer_ref (surfRefs k).faceA).trans
                ⟨Relation.EqvGen.symm _ _, Relation.EqvGen.symm _ _⟩
          have h2_iff : ∀ h1 : onChosenSide M_math.toMap Γ1_math outer_ref (surfRefs k).faceA,
              pl2.2.1.getD (pl1.2.2.1.getD (φ_ref.e (surfRefs k).faceA).1 0) 0 = 1 ↔
              M₁.toMap.SameFaceSide Γ2' outer₁
                (M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref
                  (surfRefs k).faceA (Or.inl h1)) := fun h1 => by
            let fA₁ := M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref
              (surfRefs k).faceA (Or.inl h1)
            have hpsi1_fA : (ψ1.e fA₁).1 = pl1.2.2.1.getD (φ_ref.e (surfRefs k).faceA).1 0 :=
              hψ1_in (surfRefs k).faceA h1
            have hstep1 : pl2.2.1.getD (pl1.2.2.1.getD (φ_ref.e (surfRefs k).faceA).1 0) 0 = 1 ↔
                pl1.1.SameFaceSide Γ2_h1 fOut1 (ψ1.e fA₁) :=
              (congrArg (fun x => pl2.2.1.getD x 0 = 1) hpsi1_fA.symm).to_iff.trans (hside2_det (ψ1.e fA₁))
            have hstep2 : pl1.1.SameFaceSide Γ2_h1 fOut1 (ψ1.e fA₁) ↔
                pl1.1.SameFaceSide Γ2_h1 (ψ1.e outer₁) (ψ1.e fA₁) := by rw [hfOut1_eq]
            have hstep3 : pl1.1.SameFaceSide Γ2_h1 (ψ1.e outer₁) (ψ1.e fA₁) ↔
                pl1.1.SameFaceSide (Γ2'.map ψ1.e) (ψ1.e outer₁) (ψ1.e fA₁) :=
              Map.sameFaceSide_iff_of_onCycle_iff (fun w => by
                obtain ⟨u, rfl⟩ := ψ1.e.surjective w
                rw [hΓ2_h1_onC u, ψ1.onCycle_iff]) _ _
            exact hstep1.trans (hstep2.trans (hstep3.trans (ψ1.sameFaceSide_iff Γ2' outer₁ fA₁)))
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1_iff.mpr h1, (h2_iff h1).mpr ?_⟩
            exact splitSide_sameFaceSide_inSide_of ph.hM.1 ph.hχ ph.hΓ1 outer_ref ph.hΓ2_on
              (Relation.EqvGen.refl _) h1 (Relation.EqvGen.symm _ _ h2)
          · rintro ⟨h1', h2'⟩
            have h1 := h1_iff.mp h1'
            exact ⟨h1, Relation.EqvGen.symm _ _
              (splitSide_sameFaceSide_inSide ph.hM.1 ph.hχ ph.hΓ1 outer_ref ph.hΓ2_on
                (Relation.EqvGen.refl _) h1 ((h2_iff h1).mp h2'))⟩)
        (fun _ _ => rfl))
  have hout_len_eq : ph.outCells.length = outCells_det.length := by
    rw [ph.hout_len]
    have h := congrArg List.length hkeepK_eq
    simpa [outCells_det, keepK] using h
  have hface0 : ∀ hf : H_math.host.cells[H_math.hole o0].face < H_math.host.map.F,
      pl2.1.SameFace (ψ_H.e ⟨H_math.host.cells[H_math.hole o0].face, hf⟩) bdry1_in2 := by
    intro hf
    have hget0 : H_math.host.cells[H_math.hole o0].face = hole₁₂.1 := by
      have hc := (list_getElem_append_two ph.hhost_cells (H_math.hole o0).2).1 ph.hhole0
      have h := congrArg Cell.face hc; exact h
    have harg : (NodeMapIso.ofEq ph.hhost_map).e ⟨H_math.host.cells[H_math.hole o0].face, hf⟩ = hole₁₂ :=
      Fin.ext ((ofEq_e_val' ph.hhost_map _).trans hget0)
    change pl2.1.SameFace (ψ2.e ((NodeMapIso.ofEq ph.hhost_map).e _)) bdry1_in2
    rw [harg]; exact hbdry1_in2_sf
  have hface1 : ∀ hf : H_math.host.cells[H_math.hole o1].face < H_math.host.map.F,
      pl2.1.SameFace (ψ_H.e ⟨H_math.host.cells[H_math.hole o1].face, hf⟩) bdry2_det := by
    intro hf
    have hget1 : H_math.host.cells[H_math.hole o1].face = hole₂₂.1 := by
      have hc := (list_getElem_append_two ph.hhost_cells (H_math.hole o1).2).2 ph.hhole1
      have h := congrArg Cell.face hc; exact h
    have harg : (NodeMapIso.ofEq ph.hhost_map).e ⟨H_math.host.cells[H_math.hole o1].face, hf⟩ = hole₂₂ :=
      Fin.ext ((ofEq_e_val' ph.hhost_map _).trans hget1)
    change pl2.1.SameFace (ψ2.e ((NodeMapIso.ofEq ph.hhost_map).e _)) bdry2_det
    rw [harg]; exact hbdry2_sf
  have hout_match : ∀ (j : ℕ) (hjm : j < ph.outCells.length) (hjd : j < outCells_det.length)
      (hf : (ph.outCells[j]'hjm).face < H_math.host.map.F),
      { ph.outCells[j]'hjm with face := (ψ_H.e ⟨(ph.outCells[j]'hjm).face, hf⟩).1 } = outCells_det[j]'hjd := by
    intro j hjm hjd hf
    have hjk : j < keepK.length := ph.hout_len ▸ hjm
    obtain ⟨h1_on, h2_on, hc_eq⟩ := ph.hout_get ⟨j, hjm⟩
    suffices ∀ (k : Fin surfCells.length) (hk_def : keepK[j]'hjk = k)
        (h1_on : onChosenSide M_math.toMap Γ1_math outer_ref (surfRefs k).faceA)
        (h2_on : onChosenSide M₁.toMap Γ2' outer₁
          (M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref (surfRefs k).faceA (Or.inl h1_on)))
        (hc_eq : ph.outCells[j]'hjm = ⟨(surfCells[k]).ports, (surfCells[k]).verts, (surfCells[k]).edges,
          (M₁.toMap.splitIn ph.hM1.1 ph.hχ1 Γ2' ph.hΓ2' outer₁
            (M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref (surfRefs k).faceA (Or.inl h1_on))
            (Or.inl h2_on)).1⟩),
        { ph.outCells[j]'hjm with face := (ψ_H.e ⟨(ph.outCells[j]'hjm).face, hf⟩).1 } = outCells_det[j]'hjd from
      this (keepK[j]'hjk) rfl h1_on h2_on hc_eq
    intro k hk_def h1_on h2_on hc_eq
    let c_k : Cell := surfCells[k.1]'k.2
    have hfilt_len : j < ((List.range rb_det.surfCells.length).filter fun idx =>
        let fA := rb_det.surfFaceAs.getD idx 0
        decide (pl1.2.1.getD fA 0 = 1 ∧ pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1)).length := by
      rw [← hkeepK_eq, List.length_map]; exact hjk
    have hfilt_get : ((List.range rb_det.surfCells.length).filter fun idx =>
        let fA := rb_det.surfFaceAs.getD idx 0
        decide (pl1.2.1.getD fA 0 = 1 ∧ pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1))[j]'hfilt_len = k.1 := by
      have h := congrArg (fun l : List ℕ => l.getD j 0) hkeepK_eq
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjk), List.getElem_map,
        List.getD_eq_getElem _ _ hfilt_len] at h
      exact h.symm.trans (congrArg Fin.val hk_def)
    have hcell_k : rb_det.surfCells.getD k.1 emptyCell =
        { c_k with face := (φ_ref.e (surfRefs k).faceA).1 } := by
      rw [List.getD_eq_getElem _ _ (hsurfCells_len.symm ▸ k.2), hsurfCells_get k]; rfl
    have hR_cell : outCells_det[j]'hjd =
        Cell.mk c_k.ports c_k.verts c_k.edges
          (pl2.2.2.1.getD (pl1.2.2.1.getD (φ_ref.e (surfRefs k).faceA).1 0) 0) := by
      dsimp only [outCells_det]
      rw [List.getElem_map, hfilt_get, hcell_k, hsurfFaceAs k]
    rw [hR_cell]
    have hp_c : (ph.outCells[j]'hjm).ports = c_k.ports := by have h := congrArg Cell.ports hc_eq; exact h
    have hv_c : (ph.outCells[j]'hjm).verts = c_k.verts := by have h := congrArg Cell.verts hc_eq; exact h
    have he_c : (ph.outCells[j]'hjm).edges = c_k.edges := by have h := congrArg Cell.edges hc_eq; exact h
    have hf_c : (ph.outCells[j]'hjm).face =
        (M₁.toMap.splitIn ph.hM1.1 ph.hχ1 Γ2' ph.hΓ2' outer₁
          (M_math.toMap.splitIn ph.hM.1 ph.hχ Γ1_math ph.hΓ1 outer_ref
            (surfRefs k).faceA (Or.inl h1_on)) (Or.inl h2_on)).1 := by
      have h := congrArg Cell.face hc_eq; exact h
    have hface_match : (ψ_H.e ⟨(ph.outCells[j]'hjm).face, hf⟩).1 =
        pl2.2.2.1.getD (pl1.2.2.1.getD (φ_ref.e (surfRefs k).faceA).1 0) 0 := by
      rw [hψH_in _ _ h2_on hf_c, hψ1_in (surfRefs k).faceA h1_on]
    dsimp only
    rw [hp_c, hv_c, he_c, hface_match]
  obtain ⟨H', hH'_host_raw, hH'_hole0, hH'_hole1, hH'_rev0, hH'_rev1⟩ :=
    host_withHoles_of_iso H_math sph0' sph1'
      h0coreV h0coreE h0tL_mem h0nd h1coreV h1coreE h1tL_mem h1nd
      ψ_H bdry1_in2 bdry2_det hbdry1_in2_app hbdry2_app hface0 hface1
      (pl2.2.2.1.getD (pl1.2.2.1.getD rb_det.outer_ref 0) 0)
      (fun ho => by rw [← houter1_val]; exact hψH_in ⟨H_math.host.outer, ho⟩ outer₁ (Relation.EqvGen.refl _) ph.hhost_outer)
      ph.hhost_center ph.outCells outCells_det hout_len_eq
      ⟨_, _, ph.hhost_cells⟩ ph.hhole0 ph.hhole1 hout_match
  refine ⟨hout, hout1, H', ?_, hH'_hole0, hH'_hole1, hH'_rev0, hH'_rev1⟩
  rw [hH'_host_raw, hbdry1_in2_val, hbdry2_val]

private theorem planarSpheresHostDet_cert_aux (I : Lemma107PlanarInput) (cc : PlanarCropCert I)
    (rc2 : PlanarRectDet) (rb_det : PlanarRefBandDet) (cyc : PlanarCyclesDet)
    {st : PlanarStripOut} (bc : PlanarBandCertAt I st cc rc2 rb_det)
    (cycc : PlanarCyclesCertAt I st cc rc2 rb_det bc cyc) :
    Nonempty (PlanarSpheresHostCertAt I st cc rc2 rb_det bc (planarSpheresHostDet I rc2 rb_det cyc)) := by
  classical
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  let top : Fin (3 * I.n + 2) := BandSphere.top I.n
  let ports0 := bandOpeningDet rc2.xR rc2.yR rc2.inR rb_det.inG1
  let ports1 := bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb_det.inG2
  have hports0_eq : ports0 = (bc.G.sph o0).ports := by
    rw [bc.hports0]; simp [ports0, bandOpeningDet, bc.rcert.hxR, bc.rcert.hyR, bc.rcert.hinR, bc.hinG1_eq]
  have hports1_eq : ports1 = (bc.G.sph o1).ports := by
    rw [bc.hports1]; simp [ports1, bandOpeningDet, bc.rcert.hy1, bc.rcert.hx1, bc.rcert.hinL, bc.hinG2_eq]
  obtain ⟨sph0', h0M, h0fo, h0fout, h0p, h0c, h0r, h0DG, h0iV, h0iE, h0cV, h0cE, h0tL, h0tLf,
    h0p_eq, h0D_eq, h0nd, h0cV_iff, h0cE_iff, h0iV_eq, h0iE_eq, h0coreV_eq, h0coreE_eq, h0tL_mem, h0out⟩ :=
    lpPeelSphereDet_cert rb_det bc.φ_ref (bc.G.sph o0) bc.peel0
      rb_det.f_open1 ports0 cyc.D1 cyc.Γ1 (cyc.Γ2.getD (3 * I.n + 1) [])
      bc.houter_ref bc.hfopen1 hports0_eq bc.hsurfCells_len bc.hsurfCells_get
      bc.hsurfFaceAs bc.hsurfFaceBs bc.hsurfChord
      cycc.hD1_get cycc.hΓ1_len cycc.hΓ1_spec
      (let h := cycc.hΓ2_spec top; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  obtain ⟨sph1', h1M, h1fo, h1fout, h1p, h1c, h1r, h1DG, h1iV, h1iE, h1cV, h1cE, h1tL, h1tLf,
    h1p_eq, h1D_eq, h1nd, h1cV_iff, h1cE_iff, h1iV_eq, h1iE_eq, h1coreV_eq, h1coreE_eq, h1tL_mem, h1out⟩ :=
    lpPeelSphereDet_cert rb_det bc.φ_ref (bc.G.sph o1) bc.peel1
      rb_det.f_open2 ports1 cyc.D2 cyc.Γ2 (cyc.Γ1.getD (3 * I.n + 1) [])
      bc.houter_ref bc.hfopen2 hports1_eq bc.hsurfCells_len bc.hsurfCells_get
      bc.hsurfFaceAs bc.hsurfFaceBs bc.hsurfChord
      cycc.hD2_get cycc.hΓ2_len cycc.hΓ2_spec
      (let h := cycc.hΓ1_spec top; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  have hga_top := bc.hΓ_all top
  have h0nd_ref : ∀ v ∈ ((bc.G.sph o0).D top).verts, sph0'.M.IsNode v ↔ rb_det.M_ref.IsNode v := fun v hv =>
    (h0nd v).trans ((splitSide_isNode_of_peel bc.peel0 hga_top.2.2.2.2.1 v hv).trans (bc.φ_ref.isNode_iff v).symm)
  have h1nd_ref : ∀ v ∈ ((bc.G.sph o1).D top).verts, sph1'.M.IsNode v ↔ rb_det.M_ref.IsNode v := fun v hv =>
    (h1nd v).trans ((splitSide_isNode_of_peel bc.peel1 hga_top.2.2.2.2.2.1 v hv).trans (bc.φ_ref.isNode_iff v).symm)
  obtain ⟨hΓ1_map, hΓ1_cyc, _, hΓ1_onC, hΓ1_sfs, hΓ1_labs⟩ := cycc.hΓ1_spec top
  obtain ⟨hΓ2_map, hΓ2_cyc, _, hΓ2_onC, hΓ2_sfs, hΓ2_labs⟩ := cycc.hΓ2_spec top
  obtain ⟨htop0_len, htop0_lab⟩ := topCycle_labs_eq_topList bc.φ_ref bc.peelHost.hM
    hΓ1_onC hΓ1_labs hga_top.2.2.2.2.2.2.1
    (fun p hp => h0tLf p fun v hv => (hp v hv).trans (h0nd_ref v hv).symm)
  obtain ⟨htop1_len, htop1_lab⟩ := topCycle_labs_eq_topList bc.φ_ref bc.peelHost.hM
    hΓ2_onC hΓ2_labs hga_top.2.2.2.2.2.2.2
    (fun p hp => h1tLf p fun v hv => (hp v hv).trans (h1nd_ref v hv).symm)
  have hnd0 : sph0'.topList.Nodup := by
    rw [h0tLf (fun u => decide (sph0'.M.IsNode u)) (fun _ _ => decide_eq_true_iff)]
    exact ((bc.G.sph o0).D_cyc top).2.2.1.filter _
  have hnd1 : sph1'.topList.Nodup := by
    rw [h1tLf (fun u => decide (sph1'.M.IsNode u)) (fun _ _ => decide_eq_true_iff)]
    exact ((bc.G.sph o1).D_cyc top).2.2.1.filter _
  obtain ⟨hout, hout1, H', hH'_host_raw, hH'_hole0_raw, hH'_hole1_raw, hH'_rev0_raw, hH'_rev1_raw⟩ :=
    doublePeel_host_core bc.G.H bc.peelHost rb_det bc.φ_ref
      bc.houter_ref bc.hsurfCells_len bc.hsurfCells_get bc.hsurfFaceAs
      (cyc.Γ1.getD (3 * I.n + 1) []) (cyc.Γ2.getD (3 * I.n + 1) [])
      ⟨hΓ1_map, hΓ1_cyc, hΓ1_onC, hΓ1_sfs⟩ ⟨hΓ2_map, hΓ2_cyc, hΓ2_onC, hΓ2_sfs⟩
      sph0' sph1' htop0_len htop0_lab htop1_len htop1_lab
      h0coreV_eq h0coreE_eq h0tL_mem hnd0 h1coreV_eq h1coreE_eq h1tL_mem hnd1
  let sh := planarSpheresHostDet I rc2 rb_det cyc
  have hsh_eq : sh =
      let sph0 := lpPeelSphereDet I.S.graph I.n rb_det rb_det.f_open1 ports0 cyc.D1 cyc.Γ1 (cyc.Γ2.getD (3 * I.n + 1) [])
      let sph1 := lpPeelSphereDet I.S.graph I.n rb_det rb_det.f_open2 ports1 cyc.D2 cyc.Γ2 (cyc.Γ1.getD (3 * I.n + 1) [])
      let pl1 := lcPeelDet rb_det.M_ref (lcFlagsFin rb_det.M_ref (cyc.Γ1.getD (3 * I.n + 1) [])) ⟨rb_det.outer_ref, hout⟩
      let Γ2_h1 := (cyc.Γ2.getD (3 * I.n + 1) []).map fun z => pl1.2.2.1.getD z 0
      let pl2 := lcPeelDet pl1.1 (lcFlagsFin pl1.1 Γ2_h1) ⟨pl1.2.2.1.getD rb_det.outer_ref 0, hout1⟩
      let outCells_det :=
        ((List.range rb_det.surfCells.length).filter fun k =>
          let fA := rb_det.surfFaceAs.getD k 0
          decide (pl1.2.1.getD fA 0 = 1 ∧ pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1)).map fun k =>
          let c := rb_det.surfCells.getD k emptyCell
          let fA := rb_det.surfFaceAs.getD k 0
          Cell.mk c.ports c.verts c.edges (pl2.2.2.1.getD (pl1.2.2.1.getD fA 0) 0)
      { sph0 := sph0, sph1 := sph1
        host := ⟨pl2.1, pl2.2.2.1.getD (pl1.2.2.1.getD rb_det.outer_ref 0) 0,
          outCells_det ++ [⟨sph0.topList, sph0.topList, [], pl2.2.2.1.getD pl1.2.2.2 0⟩,
                           ⟨sph1.topList, sph1.topList, [], pl2.2.2.2⟩], 0⟩
        hole0 := outCells_det.length, hole1 := outCells_det.length + 1
        rev0 := false, rev1 := false } := by
    unfold sh planarSpheresHostDet
    dsimp only
    rw [dite_eq_left hout, dite_eq_left hout1]
  have hH'_host : H'.host = sh.host := by rw [hH'_host_raw, hsh_eq, h0tL, h1tL]
  have hH'_hole0 : (H'.hole o0).1 = sh.hole0 := by rw [hH'_hole0_raw, hsh_eq]
  have hH'_hole1 : (H'.hole o1).1 = sh.hole1 := by rw [hH'_hole1_raw, hsh_eq]
  have hH'_rev0 : H'.rev o0 = sh.rev0 := by rw [hH'_rev0_raw, hsh_eq]
  have hH'_rev1 : H'.rev o1 = sh.rev1 := by rw [hH'_rev1_raw, hsh_eq]
  have hsh0_def : sh.sph0 = lpPeelSphereDet I.S.graph I.n rb_det rb_det.f_open1 ports0 cyc.D1 cyc.Γ1 (cyc.Γ2.getD (3 * I.n + 1) []) := by
    rw [hsh_eq]
  have hsh1_def : sh.sph1 = lpPeelSphereDet I.S.graph I.n rb_det rb_det.f_open2 ports1 cyc.D2 cyc.Γ2 (cyc.Γ1.getD (3 * I.n + 1) []) := by
    rw [hsh_eq]
  let sph' : Fin BandKind.planar.openings → BandSphere I.S.graph I.n :=
    fun o => if o.1 = 0 then sph0' else sph1'
  have hsph'_D : ∀ o i, (sph' o).D i = (bc.G.sph o).D i := fun o i => by
    rcases o with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
    rcases this with rfl | rfl
    · exact congrFun h0D_eq i
    · exact congrFun h1D_eq i
  have htop_order : ∀ o (w : Fin (I.nG o) → ℕ),
      (∀ k, w k ∈ ((I.P (I.gap o k)).subpath (bc.G.rays.enter o k) (bc.G.rays.cut o k)).verts ∧
        w k ∈ ((sph' o).D top).verts ∧ (sph' o).M.IsNode (w k)) →
      (List.ofFn w).Sublist H'.host.cells[H'.hole o].ports := by
    intro o w hw
    have hsub : (List.ofFn w).Sublist ((bc.G.sph o).D top).verts :=
      bc.hgap_sub o w fun k =>
        ⟨subpath_verts_subset_zero _ (le_trans (bc.G.rays.enter_le o k) (le_of_lt (bc.G.rays.join_lt_cut o k).1))
           _ (hw k).1,
         hsph'_D o top ▸ (hw k).2.1⟩
    have hfilt := hsub.filter (fun v => decide ((sph' o).M.IsNode v))
    have hwf : (List.ofFn w).filter (fun v => decide ((sph' o).M.IsNode v)) = List.ofFn w := by
      apply List.filter_eq_self.mpr
      intro v hv
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
      exact decide_eq_true (hw k).2.2
    rw [hwf] at hfilt
    have hports_eq : H'.host.cells[H'.hole o].ports = ((bc.G.sph o).D top).verts.filter (fun v => decide ((sph' o).M.IsNode v)) := by
      rw [H'.hole_ports o]
      rcases o with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
      rcases this with rfl | rfl
      · rw [hH'_rev0_raw]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact h0tLf (fun u => decide (sph0'.M.IsNode u)) (fun _ _ => decide_eq_true_iff)
      · rw [hH'_rev1_raw]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact h1tLf (fun u => decide (sph1'.M.IsNode u)) (fun _ _ => decide_eq_true_iff)
    rwa [hports_eq]
  let G' := bc.G.replaceSphHost sph' H'
    (fun o => by rcases o with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
                 rcases this with rfl | rfl; exact h0p_eq; exact h1p_eq)
    (fun o i v => by rw [hsph'_D o i])
    (fun o i e => by rw [hsph'_D o i])
    (fun o i => Or.inl ⟨0, by simp [hsph'_D o i]⟩)
    (fun o v => by rcases o with ⟨v', hv⟩; have : v' = 0 ∨ v' = 1 := by simp [BandKind.openings] at hv; wr_omega
                   rcases this with rfl | rfl; exact h0nd v; exact h1nd v)
    (fun o v => by rcases o with ⟨v', hv⟩; have : v' = 0 ∨ v' = 1 := by simp [BandKind.openings] at hv; wr_omega
                   rcases this with rfl | rfl; exact h0cV_iff v; exact h1cV_iff v)
    (fun o e => by rcases o with ⟨v', hv⟩; have : v' = 0 ∨ v' = 1 := by simp [BandKind.openings] at hv; wr_omega
                   rcases this with rfl | rfl; exact h0cE_iff e; exact h1cE_iff e)
    (fun o i => by rcases o with ⟨v', hv⟩; have : v' = 0 ∨ v' = 1 := by simp [BandKind.openings] at hv; wr_omega
                   rcases this with rfl | rfl; exact h0iV_eq i; exact h1iV_eq i)
    (fun o i => by rcases o with ⟨v', hv⟩; have : v' = 0 ∨ v' = 1 := by simp [BandKind.openings] at hv; wr_omega
                   rcases this with rfl | rfl; exact h0iE_eq i; exact h1iE_eq i)
    (fun o v hv => by rcases o with ⟨v', hv'⟩; have : v' = 0 ∨ v' = 1 := by simp [BandKind.openings] at hv'; wr_omega
                      rcases this with rfl | rfl; exact h0out v hv; exact h1out v hv)
    htop_order
  exact ⟨{
    G' := G'
    hZ := rfl, hg := rfl, hVout := rfl, hEout := rfl
    hcut := rfl, hjoin := rfl, henter := rfl, hsel := rfl
    hsph0_M := by rw [hsh0_def]; exact h0M
    hsph0_fOpen := by rw [hsh0_def]; exact h0fo
    hsph0_fOut := by rw [hsh0_def]; exact h0fout
    hsph0_ports := by rw [hsh0_def]; exact h0p
    hsph0_cells := by rw [hsh0_def]; exact h0c
    hsph0_refs := by rw [hsh0_def]; exact h0r
    hsph0_DΓ := by rw [hsh0_def]; exact h0DG
    hsph0_D_len := by rw [hsh0_def, lpPeelSphereDet_D_len]; exact cycc.hD1_len
    hsph0_Γ_len := by rw [hsh0_def, lpPeelSphereDet_Γ_len]; exact cycc.hΓ1_len
    hsph0_insideV := by rw [hsh0_def]; exact h0iV
    hsph0_insideE := by rw [hsh0_def]; exact h0iE
    hsph0_coreV := by rw [hsh0_def]; exact h0cV
    hsph0_coreE := by rw [hsh0_def]; exact h0cE
    hsph1_M := by rw [hsh1_def]; exact h1M
    hsph1_fOpen := by rw [hsh1_def]; exact h1fo
    hsph1_fOut := by rw [hsh1_def]; exact h1fout
    hsph1_ports := by rw [hsh1_def]; exact h1p
    hsph1_cells := by rw [hsh1_def]; exact h1c
    hsph1_refs := by rw [hsh1_def]; exact h1r
    hsph1_DΓ := by rw [hsh1_def]; exact h1DG
    hsph1_D_len := by rw [hsh1_def, lpPeelSphereDet_D_len]; exact cycc.hD2_len
    hsph1_Γ_len := by rw [hsh1_def, lpPeelSphereDet_Γ_len]; exact cycc.hΓ2_len
    hsph1_insideV := by rw [hsh1_def]; exact h1iV
    hsph1_insideE := by rw [hsh1_def]; exact h1iE
    hsph1_coreV := by rw [hsh1_def]; exact h1cV
    hsph1_coreE := by rw [hsh1_def]; exact h1cE
    hhost := hH'_host
    hhole0 := hH'_hole0
    hhole1 := hH'_hole1
    hrev0 := hH'_rev0
    hrev1 := hH'_rev1 }⟩

public section

/-- **Stage 5 certification theorem:** certifies both opening spheres and the double-peeled
two-hole host rendition produced by `planarSpheresHostDet`. -/
theorem planarSpheresHostDet_cert (I : Lemma107PlanarInput) {st : PlanarStripOut}
    (cc : PlanarCropCert I) (bc : PlanarBandCert I st cc) (cycc : PlanarCyclesCert I st cc bc) :
    Nonempty (PlanarSpheresHostCert I st cc bc) :=
  planarSpheresHostDet_cert_aux I cc _ _ _ bc cycc

end

end MinorDecomp
