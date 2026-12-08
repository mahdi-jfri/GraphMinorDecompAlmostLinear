/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Facts on a Peeled Opening Sphere (`BandAlgoPlanarRunSpheresSphFacts`)

Stage (e) computes the tables of a peeled sphere `sp = lpPeelSphereDet …` in pieces. This file
says why the pieces are the tables of `lpRunSphTabs`:

- the faces of the cells of `sp` are its faces `faceAs` (`lpRunSph_face_eq`);
- the traces of `sp` have the same lengths as the traces it was peeled with, so they have the
  same CSR offsets (`lpRunSph_gam_offs`);
- the level masks of `sp` are those of `LpRunSphLvIn` for the sphere (`lpRunSph_masks`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

theorem lpRunSph_face_eq (G : Graph) (n : ℕ) (rb : PlanarRefBandDet) (f : ℕ) (ports : List ℕ)
    (Ds : List Cycle) (Γs : List (List ℕ)) (Γo : List ℕ) :
    (lpPeelSphereDet G n rb f ports Ds Γs Γo).cells.map Cell.face =
      (lpPeelSphereDet G n rb f ports Ds Γs Γo).faceAs := by
  unfold lpPeelSphereDet
  dsimp only
  split_ifs <;> simp [List.map_map, Function.comp_def]

theorem lpRunSph_csr_map (Γs : List (List ℕ)) (f : ℕ → ℕ) :
    csrListOffs (Γs.map (List.map f)) = csrListOffs Γs := by
  have h : ∀ k, ((Γs.map (List.map f)).take k).flatten.length = (Γs.take k).flatten.length := by
    intro k
    rw [← List.map_take]
    simp [List.length_flatten, List.map_map, Function.comp_def]
  unfold csrListOffs
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [h]

theorem lpRunSph_gam_offs (G : Graph) (n : ℕ) (rb : PlanarRefBandDet) (f : ℕ) (ports : List ℕ)
    (Ds : List Cycle) (Γs : List (List ℕ)) (Γo : List ℕ) :
    csrListOffs (lpPeelSphereDet G n rb f ports Ds Γs Γo).Γ = csrListOffs Γs := by
  unfold lpPeelSphereDet
  dsimp only
  split_ifs <;> simp [lpRunSph_csr_map]

theorem lpRunSph_D_eq (G : Graph) (n : ℕ) (rb : PlanarRefBandDet) (f : ℕ) (ports : List ℕ)
    (Ds : List Cycle) (Γs : List (List ℕ)) (Γo : List ℕ) :
    (lpPeelSphereDet G n rb f ports Ds Γs Γo).D = Ds := by
  unfold lpPeelSphereDet
  dsimp only
  split_ifs <;> rfl

theorem lpRunSph_ports_eq (G : Graph) (n : ℕ) (rb : PlanarRefBandDet) (f : ℕ)
    (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γo : List ℕ) :
    (lpPeelSphereDet G n rb f ports Ds Γs Γo).ports = ports := by
  unfold lpPeelSphereDet
  dsimp only
  split_ifs <;> rfl

theorem lpRunSph_Γ_length (G : Graph) (n : ℕ) (rb : PlanarRefBandDet) (f : ℕ) (ports : List ℕ)
    (Ds : List Cycle) (Γs : List (List ℕ)) (Γo : List ℕ) :
    (lpPeelSphereDet G n rb f ports Ds Γs Γo).Γ.length = Γs.length := by
  unfold lpPeelSphereDet
  dsimp only
  split_ifs <;> simp

theorem lpRunSph_Γ_flatten_length (G : Graph) (n : ℕ) (rb : PlanarRefBandDet) (f : ℕ)
    (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γo : List ℕ) :
    (lpPeelSphereDet G n rb f ports Ds Γs Γo).Γ.flatten.length = Γs.flatten.length := by
  unfold lpPeelSphereDet
  dsimp only
  split_ifs <;> simp [List.length_flatten, List.map_map, Function.comp_def]

/-- The level data of a sphere for `lpRunSpheresMasks`. -/
def lpRunSphLv (sp : PlanarSphereDet) (G : Graph) (S : ℕ) : LpRunSphLvIn :=
  ⟨sp.M, sp.fOpen, sp.cells, sp.faceAs, sp.Γ, sp.D, G.n, G.m, S⟩

section Masks

variable {G : Graph} {n : ℕ} {rb : PlanarRefBandDet} {f : ℕ} {ports : List ℕ} {Ds : List Cycle}
  {Γs : List (List ℕ)} {Γo : List ℕ} {sp : PlanarSphereDet}

private theorem lpRunSph_side_eq (hfo : sp.fOpen < sp.M.F) (γ : List ℕ) :
    lpRunSphSide sp.M sp.fOpen γ = lcSideMaskDet sp.M.toMap (lcFlagsFin sp.M γ) ⟨sp.fOpen, hfo⟩ :=
  dite_eq_left hfo

private theorem lpRunSph_insideV_if (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) :
    sp.insideV = if h : sp.fOpen < sp.M.F then (List.range (3 * n + 2)).map fun i =>
      bandInsideVertMaskDet G.n sp.M
        (lcSideMaskDet sp.M.toMap (lcFlagsFin sp.M (sp.Γ.getD i [])) ⟨sp.fOpen, h⟩) sp.cells
        sp.faceAs (sp.D.getD i ⟨[], []⟩) else [] := by
  subst hsp
  unfold lpPeelSphereDet
  rw [dite_eq_left hout]
  dsimp only
  by_cases h1 : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).2.2.1.getD f 0 <
      (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).1.F
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]

private theorem lpRunSph_insideE_if (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) :
    sp.insideE = if h : sp.fOpen < sp.M.F then (List.range (3 * n + 2)).map fun i =>
      bandInsideEdgeMaskDet G.m
        (lcSideMaskDet sp.M.toMap (lcFlagsFin sp.M (sp.Γ.getD i [])) ⟨sp.fOpen, h⟩) sp.cells
        sp.faceAs (sp.D.getD i ⟨[], []⟩) else [] := by
  subst hsp
  unfold lpPeelSphereDet
  rw [dite_eq_left hout]
  dsimp only
  by_cases h1 : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).2.2.1.getD f 0 <
      (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).1.F
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]

private theorem lpRunSph_coreV_if (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) :
    sp.coreV = if h : sp.fOpen < sp.M.F then
      bandCoreVertMaskDet G.n sp.M
        (lcSideMaskDet sp.M.toMap (lcFlagsFin sp.M (sp.Γ.getD (3 * n + 1) [])) ⟨sp.fOpen, h⟩)
        (lcOnCycleMaskDet sp.M.toMap (lcFlagsFin sp.M (sp.Γ.getD (3 * n + 1) []))) sp.cells
        sp.faceAs else [] := by
  subst hsp
  unfold lpPeelSphereDet
  rw [dite_eq_left hout]
  dsimp only
  by_cases h1 : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).2.2.1.getD f 0 <
      (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).1.F
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]

private theorem lpRunSph_coreE_if (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) :
    sp.coreE = if h : sp.fOpen < sp.M.F then
      bandCoreEdgeMaskDet G.m
        (lcSideMaskDet sp.M.toMap (lcFlagsFin sp.M (sp.Γ.getD (3 * n + 1) [])) ⟨sp.fOpen, h⟩)
        sp.cells sp.faceAs else [] := by
  subst hsp
  unfold lpPeelSphereDet
  rw [dite_eq_left hout]
  dsimp only
  by_cases h1 : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).2.2.1.getD f 0 <
      (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γo) ⟨rb.outer_ref, hout⟩).1.F
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]

/-- The masks inside the levels of a peeled sphere are those of `lpRunSphLv`. -/
theorem lpRunSph_insideV (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) (hfo : sp.fOpen < sp.M.F) (S : ℕ) :
    sp.insideV.flatten = LpRunSphLvIn.flat (lpRunSphLv sp G S).inV (3 * n + 2) := by
  rw [lpRunSph_insideV_if hsp hout, dite_eq_left hfo, LpRunSphLvIn.flat]
  congr 2
  funext i
  simp only [LpRunSphLvIn.inV, LpRunSphLvIn.side, lpRunSphLv, lpRunSph_side_eq hfo]

theorem lpRunSph_insideE (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) (hfo : sp.fOpen < sp.M.F) (S : ℕ) :
    sp.insideE.flatten = LpRunSphLvIn.flat (lpRunSphLv sp G S).inE (3 * n + 2) := by
  rw [lpRunSph_insideE_if hsp hout, dite_eq_left hfo, LpRunSphLvIn.flat]
  congr 2
  funext i
  simp only [LpRunSphLvIn.inE, LpRunSphLvIn.side, lpRunSphLv, lpRunSph_side_eq hfo]

theorem lpRunSph_coreV (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) (hfo : sp.fOpen < sp.M.F) (hcl : sp.M.toMap.IsClosed)
    (S : ℕ) : sp.coreV = (lpRunSphLv sp G S).cV (3 * n + 1) := by
  rw [lpRunSph_coreV_if hsp hout, dite_eq_left hfo]
  simp only [LpRunSphLvIn.cV, LpRunSphLvIn.side, lpRunSphLv, lpRunSph_side_eq hfo,
    lpRunSph_cycleMark_eq hcl]

theorem lpRunSph_coreE (hsp : sp = lpPeelSphereDet G n rb f ports Ds Γs Γo)
    (hout : rb.outer_ref < rb.M_ref.F) (hfo : sp.fOpen < sp.M.F) (S : ℕ) :
    sp.coreE = (lpRunSphLv sp G S).cE (3 * n + 1) := by
  rw [lpRunSph_coreE_if hsp hout, dite_eq_left hfo]
  simp only [LpRunSphLvIn.cE, LpRunSphLvIn.side, lpRunSphLv, lpRunSph_side_eq hfo]

end Masks

end

end MinorDecomp
