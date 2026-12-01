/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPasteSkelMath
public import MinorDecomp.Surface.PasteWords
import all MinorDecomp.Nest.BandSurface
import all MinorDecomp.Nest.Lemma107LetterSkel
import Mathlib.Data.List.GetD

/-!
# Deterministic Prism Skeletons and Face Pasting (Lemma 10.7)

Completes the pure mathematical side of the skeleton and pasting step (`BandAlgoPaste*`) for **Lemma
10.7** (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026)):

1. **Deterministic 4-gon and 8-gon prism cycle skeletons** (`letterRing4SkelDet_spec`,
   `letterRing8SkelDet_spec`), matching `letterRing4Skeleton` and `letterRing8Skeleton`
   (`Nest/Lemma107LetterSkel.lean`) with explicit base face flags preserved verbatim.
2. **Concrete single-face pasting via `NodeMap.pasteN`** (`pasteN_by_faceLabs`), lifting
   `NodeMap.pasteSimpleFace_by_faceLabs` through `NodeMap.pasteRenum`, so that pasting matches
   `NodeMap.pasteWords` (`Surface/PasteWords.lean`) and the Word-RAM module `bandPasteMod`.
-/

namespace MinorDecomp

/-! ## 1. Deterministic 4-gon and 8-gon Prism Cycle Skeletons -/

section PrismSpecs

private lemma mkBaseNodeMapDet_eq' (M : Map) {K : ℕ} (vCls : Fin M.F → Fin K)
    (vClsL : List ℕ) (hv : ∀ z : Fin M.F, vClsL.getD z.1 0 = (vCls z).1)
    (cornersL : List ℕ) (hK : cornersL.length = K) :
    mkBaseNodeMapDet M vClsL cornersL =
      mkBaseNodeMap M vCls (fun i => cornersL[i.1]'(hK.symm ▸ i.2)) := by
  cases M with | mk F t0 t1 t2 =>
  simp only [mkBaseNodeMapDet, mkBaseNodeMap]
  congr 1; funext z
  rw [hv z, List.getD_eq_getElem _ _ (hK.symm ▸ (vCls z).2)]

public section

/-- **Deterministic 4-gon prism skeleton theorem:** `letterRing4SkelDet` satisfies every clause of
`letterRing4Skeleton` (`Nest/Lemma107LetterSkel.lean`), with face flags `[0, 16, 2, 6, 10, 14]`. -/
theorem letterRing4SkelDet_spec (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (inI0 inI1 inI2 inI3 inO0 inO1 inO2 inO3 inR0 inR1 inR2 inR3 : List ℕ)
    (hnd : ([a0, a1, a2, a3, b0, b1, b2, b3] ++
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++
      inR0 ++ inR1 ++ inR2 ++ inR3).Nodup) :
    let B := letterRing4SkelDet a0 a1 a2 a3 b0 b1 b2 b3
      inI0 inI1 inI2 inI3 inO0 inO1 inO2 inO3 inR0 inR1 inR2 inR3
    ∃ fs : Fin 6 → Fin B.F,
      (∀ i : Fin 6, (fs i).1 = #[0, 16, 2, 6, 10, 14].getD i.1 0) ∧
      B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ [a0, a1, a2, a3, b0, b1, b2, b3] ++
        inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++
        inR0 ++ inR1 ++ inR2 ++ inR3) ∧
      (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧
      (∀ z : Fin B.F, ∃ i, B.SameFace (fs i) z) ∧
      B.faceLabs (fs 0) = ([a0] ++ inI0 ++ [a1] ++ inI1 ++ [a2] ++ inI2 ++ [a3] ++ inI3).map some ∧
      B.faceLabs (fs 1) = ([b0] ++ inO0 ++ [b1] ++ inO1 ++ [b2] ++ inO2 ++ [b3] ++ inO3).map some ∧
      B.faceLabs (fs 2) = ([a0] ++ inI0 ++ [a1] ++ inR1 ++ [b1] ++ inO0.reverse ++ [b0] ++ inR0.reverse).map some ∧
      B.faceLabs (fs 3) = ([a1] ++ inI1 ++ [a2] ++ inR2 ++ [b2] ++ inO1.reverse ++ [b1] ++ inR1.reverse).map some ∧
      B.faceLabs (fs 4) = ([a2] ++ inI2 ++ [a3] ++ inR3 ++ [b3] ++ inO2.reverse ++ [b2] ++ inR2.reverse).map some ∧
      B.faceLabs (fs 5) = ([a3] ++ inI3 ++ [a0] ++ inR0 ++ [b0] ++ inO3.reverse ++ [b3] ++ inR3.reverse).map some := by
  let cornersL : List ℕ := [a0, a1, a2, a3, b0, b1, b2, b3]
  let restL : List ℕ := inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++ inR0 ++ inR1 ++ inR2 ++ inR3
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 8 → ℕ := fun i => cornersL[i.1]'i.2
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  have hvEq : ∀ z : Fin 48, letterRing4BaseVCls.getD z.1 0 = (letterRing4VCls z).1 := by decide
  have hM0_eq : mkBaseNodeMapDet letterRing4BaseMap letterRing4BaseVCls cornersL =
      mkBaseNodeMap letterRing4BaseMap letterRing4VCls corners :=
    mkBaseNodeMapDet_eq' letterRing4BaseMap letterRing4VCls letterRing4BaseVCls hvEq cornersL rfl
  let M0 := mkBaseNodeMapDet letterRing4BaseMap letterRing4BaseVCls cornersL
  have hM0 : M0.IsValid := by
    change (mkBaseNodeMapDet letterRing4BaseMap letterRing4BaseVCls cornersL).IsValid
    rw [hM0_eq]
    exact mkBaseNodeMap_isValid letterRing4BaseMap_isClosed letterRing4VCls letterRing4BaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    rw [show M0 = mkBaseNodeMap letterRing4BaseMap letterRing4VCls corners from hM0_eq]
    intro v; constructor
    · rintro ⟨z, hz⟩; simp only [Option.some.injEq] at hz; rw [← hz]; exact List.getElem_mem (letterRing4VCls z).2
    · intro hv; simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨16, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨17, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨21, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨25, by decide⟩ : Fin 48), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 48), inI0), ((⟨4, by decide⟩ : Fin 48), inI1),
     ((⟨8, by decide⟩ : Fin 48), inI2), ((⟨12, by decide⟩ : Fin 48), inI3),
     ((⟨16, by decide⟩ : Fin 48), inO0), ((⟨20, by decide⟩ : Fin 48), inO1),
     ((⟨24, by decide⟩ : Fin 48), inO2), ((⟨28, by decide⟩ : Fin 48), inO3),
     ((⟨32, by decide⟩ : Fin 48), inR0), ((⟨36, by decide⟩ : Fin 48), inR1),
     ((⟨40, by decide⟩ : Fin 48), inR2), ((⟨44, by decide⟩ : Fin 48), inR3)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := fun p hp v hv hn =>
    hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := fun i => by fin_cases i <;> rfl
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hi : edges[i].1 = (⟨4 * i.1, by have := i.2; change i.1 < 12 at this; omega⟩ : Fin 48) := Fin.ext (hidx_e i)
    have hj : edges[j].1 = (⟨4 * j.1, by have := j.2; change j.1 < 12 at this; omega⟩ : Fin 48) := Fin.ext (hidx_e j)
    rw [hi, hj]; exact letterRing4_edgeFlags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, _, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_16, hS0_2, hS0_6, hS0_10, hS0_14,
    hfl0_0, hfl0_16, hfl0_2, hfl0_6, hfl0_10, hfl0_14⟩ := letterRing4BaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 48) hS0_0
  obtain ⟨hS_16, hL_16⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨16, by decide⟩ : Fin 48) hS0_16
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 48) hS0_2
  obtain ⟨hS_6, hL_6⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨6, by decide⟩ : Fin 48) hS0_6
  obtain ⟨hS_10, hL_10⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨10, by decide⟩ : Fin 48) hS0_10
  obtain ⟨hS_14, hL_14⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨14, by decide⟩ : Fin 48) hS0_14
  obtain ⟨ht0_div, ht2_div, ht0_v, ht2_v, ht02_v⟩ := letterRing4_flagArith
  have hedges_eq : mkEdgeSubList M0 [inI0, inI1, inI2, inI3, inO0, inO1, inO2, inO3, inR0, inR1, inR2, inR3] (by simp [M0]) = edges := rfl
  intro B
  have hB_eq : B = (subEdgesUpTo M0 edges).1 := by
    change (subEdgesDet M0 (mkEdgeSubList M0 _ _)).1 = _
    rw [hedges_eq]; rfl
  have hM0lab : ∀ z : Fin 48, M0.lab z = some (cornersL.getD (letterRing4BaseVCls.getD z.1 0) 0) :=
    fun _ => rfl
  revert hB_eq
  clear_value B
  rintro rfl
  refine ⟨fun i => (subEdgesUpTo M0 edges).2 (letterRing4FRep i),
    fun i => (subEdgesDet_emb_val M0 edges (letterRing4FRep i)).trans (by fin_cases i <;> rfl),
    hV, hχ.trans letterRing4BaseMap_eulerChar,
    fun v => by rw [hN v, hM0_node, hflat]; simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    fun i => by fin_cases i <;> assumption,
    fun i j hij => letterRing4_repCls i j ((letterRing4BaseMap_fStep_quot.2 _ _).mp ((hSF _ _).mp hij)),
    fun z => by
      obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
      obtain ⟨i, hi⟩ := letterRing4_cover u
      exact ⟨i, ((hSF _ _).mpr ((letterRing4BaseMap_fStep_quot.2 _ _).mpr hi)).trans hu⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨0, by decide⟩ : Fin 48)) = _
    rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 48) 0 (by show 0 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 48) 1 (by show 1 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 48) 2 (by show 2 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 48) 3 (by show 3 < 12; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨16, by decide⟩ : Fin 48)) = _
    rw [hL_16, hfl0_16]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 48) 4 (by show 4 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 48) 5 (by show 5 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨24, by decide⟩ : Fin 48) 6 (by show 6 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨28, by decide⟩ : Fin 48) 7 (by show 7 < 12; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨2, by decide⟩ : Fin 48)) = _
    rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 48) 0 (by show 0 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨38, by decide⟩ : Fin 48) 9 (by show 9 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨19, by decide⟩ : Fin 48) 4 (by show 4 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨33, by decide⟩ : Fin 48) 8 (by show 8 < 12; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨6, by decide⟩ : Fin 48)) = _
    rw [hL_6, hfl0_6]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨6, by decide⟩ : Fin 48) 1 (by show 1 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨42, by decide⟩ : Fin 48) 10 (by show 10 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨23, by decide⟩ : Fin 48) 5 (by show 5 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨37, by decide⟩ : Fin 48) 9 (by show 9 < 12; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨10, by decide⟩ : Fin 48)) = _
    rw [hL_10, hfl0_10]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 48) 2 (by show 2 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨46, by decide⟩ : Fin 48) 11 (by show 11 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨27, by decide⟩ : Fin 48) 6 (by show 6 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨41, by decide⟩ : Fin 48) 10 (by show 10 < 12; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨14, by decide⟩ : Fin 48)) = _
    rw [hL_14, hfl0_14]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨14, by decide⟩ : Fin 48) 3 (by show 3 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨34, by decide⟩ : Fin 48) 8 (by show 8 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨31, by decide⟩ : Fin 48) 7 (by show 7 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨45, by decide⟩ : Fin 48) 11 (by show 11 < 12; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl

set_option maxRecDepth 20000 in
/-- **Deterministic 8-gon prism skeleton theorem:** `letterRing8SkelDet` satisfies every clause of
`letterRing8Skeleton` (`Nest/Lemma107LetterSkel.lean`), with face flags
`[0, 32, 2, 6, 10, 14, 18, 22, 26, 30]`. -/
theorem letterRing8SkelDet_spec (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (inI0 inI1 inI2 inI3 inI4 inI5 inI6 inI7
     inO0 inO1 inO2 inO3 inO4 inO5 inO6 inO7
     inR0 inR1 inR2 inR3 inR4 inR5 inR6 inR7 : List ℕ)
    (hnd : ([a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] ++
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++
      inO0 ++ inO1 ++ inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++
      inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6 ++ inR7).Nodup) :
    let B := letterRing8SkelDet a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
      inI0 inI1 inI2 inI3 inI4 inI5 inI6 inI7
      inO0 inO1 inO2 inO3 inO4 inO5 inO6 inO7
      inR0 inR1 inR2 inR3 inR4 inR5 inR6 inR7
    ∃ fs : Fin 10 → Fin B.F,
      (∀ i : Fin 10, (fs i).1 = #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30].getD i.1 0) ∧
      B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] ++
        inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++
        inO0 ++ inO1 ++ inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++
        inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6 ++ inR7) ∧
      (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧
      (∀ z : Fin B.F, ∃ i, B.SameFace (fs i) z) ∧
      B.faceLabs (fs 0) =
        ([a0] ++ inI0 ++ [a1] ++ inI1 ++ [a2] ++ inI2 ++ [a3] ++ inI3 ++
         [a4] ++ inI4 ++ [a5] ++ inI5 ++ [a6] ++ inI6 ++ [a7] ++ inI7).map some ∧
      B.faceLabs (fs 1) =
        ([b0] ++ inO0 ++ [b1] ++ inO1 ++ [b2] ++ inO2 ++ [b3] ++ inO3 ++
         [b4] ++ inO4 ++ [b5] ++ inO5 ++ [b6] ++ inO6 ++ [b7] ++ inO7).map some ∧
      B.faceLabs (fs 2) = ([a0] ++ inI0 ++ [a1] ++ inR1 ++ [b1] ++ inO0.reverse ++ [b0] ++ inR0.reverse).map some ∧
      B.faceLabs (fs 3) = ([a1] ++ inI1 ++ [a2] ++ inR2 ++ [b2] ++ inO1.reverse ++ [b1] ++ inR1.reverse).map some ∧
      B.faceLabs (fs 4) = ([a2] ++ inI2 ++ [a3] ++ inR3 ++ [b3] ++ inO2.reverse ++ [b2] ++ inR2.reverse).map some ∧
      B.faceLabs (fs 5) = ([a3] ++ inI3 ++ [a4] ++ inR4 ++ [b4] ++ inO3.reverse ++ [b3] ++ inR3.reverse).map some ∧
      B.faceLabs (fs 6) = ([a4] ++ inI4 ++ [a5] ++ inR5 ++ [b5] ++ inO4.reverse ++ [b4] ++ inR4.reverse).map some ∧
      B.faceLabs (fs 7) = ([a5] ++ inI5 ++ [a6] ++ inR6 ++ [b6] ++ inO5.reverse ++ [b5] ++ inR5.reverse).map some ∧
      B.faceLabs (fs 8) = ([a6] ++ inI6 ++ [a7] ++ inR7 ++ [b7] ++ inO6.reverse ++ [b6] ++ inR6.reverse).map some ∧
      B.faceLabs (fs 9) = ([a7] ++ inI7 ++ [a0] ++ inR0 ++ [b0] ++ inO7.reverse ++ [b7] ++ inR7.reverse).map some := by
  let cornersL : List ℕ := [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
  let restL : List ℕ :=
    inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++
    inO0 ++ inO1 ++ inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++
    inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6 ++ inR7
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 16 → ℕ := fun i => cornersL[i.1]'i.2
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  have hvEq : ∀ z : Fin 96, letterRing8BaseVCls.getD z.1 0 = (letterRing8VCls z).1 := by decide
  have hM0_eq : mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls cornersL =
      mkBaseNodeMap letterRing8BaseMap letterRing8VCls corners :=
    mkBaseNodeMapDet_eq' letterRing8BaseMap letterRing8VCls letterRing8BaseVCls hvEq cornersL rfl
  let M0 := mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls cornersL
  have hM0 : M0.IsValid := by
    change (mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls cornersL).IsValid
    rw [hM0_eq]
    exact mkBaseNodeMap_isValid letterRing8BaseMap_isClosed letterRing8VCls letterRing8BaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    rw [show M0 = mkBaseNodeMap letterRing8BaseMap letterRing8VCls corners from hM0_eq]
    intro v; constructor
    · rintro ⟨z, hz⟩; simp only [Option.some.injEq] at hz; rw [← hz]; exact List.getElem_mem (letterRing8VCls z).2
    · intro hv; simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨13, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨17, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨21, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨25, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨32, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨33, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨37, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨41, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨45, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨49, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨53, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨57, by decide⟩ : Fin 96), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 96), inI0), ((⟨4, by decide⟩ : Fin 96), inI1),
     ((⟨8, by decide⟩ : Fin 96), inI2), ((⟨12, by decide⟩ : Fin 96), inI3),
     ((⟨16, by decide⟩ : Fin 96), inI4), ((⟨20, by decide⟩ : Fin 96), inI5),
     ((⟨24, by decide⟩ : Fin 96), inI6), ((⟨28, by decide⟩ : Fin 96), inI7),
     ((⟨32, by decide⟩ : Fin 96), inO0), ((⟨36, by decide⟩ : Fin 96), inO1),
     ((⟨40, by decide⟩ : Fin 96), inO2), ((⟨44, by decide⟩ : Fin 96), inO3),
     ((⟨48, by decide⟩ : Fin 96), inO4), ((⟨52, by decide⟩ : Fin 96), inO5),
     ((⟨56, by decide⟩ : Fin 96), inO6), ((⟨60, by decide⟩ : Fin 96), inO7),
     ((⟨64, by decide⟩ : Fin 96), inR0), ((⟨68, by decide⟩ : Fin 96), inR1),
     ((⟨72, by decide⟩ : Fin 96), inR2), ((⟨76, by decide⟩ : Fin 96), inR3),
     ((⟨80, by decide⟩ : Fin 96), inR4), ((⟨84, by decide⟩ : Fin 96), inR5),
     ((⟨88, by decide⟩ : Fin 96), inR6), ((⟨92, by decide⟩ : Fin 96), inR7)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := fun p hp v hv hn =>
    hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := fun i => by fin_cases i <;> rfl
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hi : edges[i].1 = (⟨4 * i.1, by have := i.2; change i.1 < 24 at this; omega⟩ : Fin 96) := Fin.ext (hidx_e i)
    have hj : edges[j].1 = (⟨4 * j.1, by have := j.2; change j.1 < 24 at this; omega⟩ : Fin 96) := Fin.ext (hidx_e j)
    rw [hi, hj]; exact letterRing8_edgeFlags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, _, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_32, hS0_2, hS0_6, hS0_10, hS0_14, hS0_18, hS0_22, hS0_26, hS0_30,
    hfl0_0, hfl0_32, hfl0_2, hfl0_6, hfl0_10, hfl0_14, hfl0_18, hfl0_22, hfl0_26, hfl0_30⟩ := letterRing8BaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 96) hS0_0
  obtain ⟨hS_32, hL_32⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨32, by decide⟩ : Fin 96) hS0_32
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 96) hS0_2
  obtain ⟨hS_6, hL_6⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨6, by decide⟩ : Fin 96) hS0_6
  obtain ⟨hS_10, hL_10⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨10, by decide⟩ : Fin 96) hS0_10
  obtain ⟨hS_14, hL_14⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨14, by decide⟩ : Fin 96) hS0_14
  obtain ⟨hS_18, hL_18⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨18, by decide⟩ : Fin 96) hS0_18
  obtain ⟨hS_22, hL_22⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨22, by decide⟩ : Fin 96) hS0_22
  obtain ⟨hS_26, hL_26⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨26, by decide⟩ : Fin 96) hS0_26
  obtain ⟨hS_30, hL_30⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨30, by decide⟩ : Fin 96) hS0_30
  obtain ⟨ht0_div, ht2_div, ht0_v, ht2_v, ht02_v⟩ := letterRing8_flagArith
  have hedges_eq : mkEdgeSubList M0
      [inI0, inI1, inI2, inI3, inI4, inI5, inI6, inI7,
       inO0, inO1, inO2, inO3, inO4, inO5, inO6, inO7,
       inR0, inR1, inR2, inR3, inR4, inR5, inR6, inR7] (by simp [M0]) = edges := rfl
  intro B
  have hB_eq : B = (subEdgesUpTo M0 edges).1 := by
    change (subEdgesDet M0 (mkEdgeSubList M0 _ _)).1 = _
    rw [hedges_eq]; rfl
  have hM0lab : ∀ z : Fin 96, M0.lab z = some (cornersL.getD (letterRing8BaseVCls.getD z.1 0) 0) :=
    fun _ => rfl
  revert hB_eq
  clear_value B
  rintro rfl
  refine ⟨fun i => (subEdgesUpTo M0 edges).2 (letterRing8FRep i),
    fun i => (subEdgesDet_emb_val M0 edges (letterRing8FRep i)).trans (by fin_cases i <;> rfl),
    hV, hχ.trans letterRing8BaseMap_eulerChar,
    fun v => by rw [hN v, hM0_node, hflat]; simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    fun i => by fin_cases i <;> assumption,
    fun i j hij => letterRing8_repCls i j ((letterRing8BaseMap_fStep_quot.2 _ _).mp ((hSF _ _).mp hij)),
    fun z => by
      obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
      obtain ⟨i, hi⟩ := letterRing8_cover u
      exact ⟨i, ((hSF _ _).mpr ((letterRing8BaseMap_fStep_quot.2 _ _).mpr hi)).trans hu⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨0, by decide⟩ : Fin 96)) = _
    rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 96) 0 (by show 0 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 96) 1 (by show 1 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 96) 2 (by show 2 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 96) 3 (by show 3 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 96) 4 (by show 4 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 96) 5 (by show 5 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨24, by decide⟩ : Fin 96) 6 (by show 6 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨28, by decide⟩ : Fin 96) 7 (by show 7 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨32, by decide⟩ : Fin 96)) = _
    rw [hL_32, hfl0_32]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨32, by decide⟩ : Fin 96) 8 (by show 8 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨36, by decide⟩ : Fin 96) 9 (by show 9 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨40, by decide⟩ : Fin 96) 10 (by show 10 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨44, by decide⟩ : Fin 96) 11 (by show 11 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨48, by decide⟩ : Fin 96) 12 (by show 12 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨52, by decide⟩ : Fin 96) 13 (by show 13 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨56, by decide⟩ : Fin 96) 14 (by show 14 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨60, by decide⟩ : Fin 96) 15 (by show 15 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨2, by decide⟩ : Fin 96)) = _
    rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 96) 0 (by show 0 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨70, by decide⟩ : Fin 96) 17 (by show 17 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨35, by decide⟩ : Fin 96) 8 (by show 8 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨65, by decide⟩ : Fin 96) 16 (by show 16 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨6, by decide⟩ : Fin 96)) = _
    rw [hL_6, hfl0_6]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨6, by decide⟩ : Fin 96) 1 (by show 1 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨74, by decide⟩ : Fin 96) 18 (by show 18 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨39, by decide⟩ : Fin 96) 9 (by show 9 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨69, by decide⟩ : Fin 96) 17 (by show 17 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨10, by decide⟩ : Fin 96)) = _
    rw [hL_10, hfl0_10]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 96) 2 (by show 2 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨78, by decide⟩ : Fin 96) 19 (by show 19 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨43, by decide⟩ : Fin 96) 10 (by show 10 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨73, by decide⟩ : Fin 96) 18 (by show 18 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨14, by decide⟩ : Fin 96)) = _
    rw [hL_14, hfl0_14]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨14, by decide⟩ : Fin 96) 3 (by show 3 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨82, by decide⟩ : Fin 96) 20 (by show 20 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨47, by decide⟩ : Fin 96) 11 (by show 11 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨77, by decide⟩ : Fin 96) 19 (by show 19 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨18, by decide⟩ : Fin 96)) = _
    rw [hL_18, hfl0_18]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 96) 4 (by show 4 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨86, by decide⟩ : Fin 96) 21 (by show 21 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨51, by decide⟩ : Fin 96) 12 (by show 12 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨81, by decide⟩ : Fin 96) 20 (by show 20 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨22, by decide⟩ : Fin 96)) = _
    rw [hL_22, hfl0_22]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨22, by decide⟩ : Fin 96) 5 (by show 5 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨90, by decide⟩ : Fin 96) 22 (by show 22 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨55, by decide⟩ : Fin 96) 13 (by show 13 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨85, by decide⟩ : Fin 96) 21 (by show 21 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨26, by decide⟩ : Fin 96)) = _
    rw [hL_26, hfl0_26]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨26, by decide⟩ : Fin 96) 6 (by show 6 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨94, by decide⟩ : Fin 96) 23 (by show 23 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨59, by decide⟩ : Fin 96) 14 (by show 14 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨89, by decide⟩ : Fin 96) 22 (by show 22 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · change (subEdgesUpTo M0 edges).1.faceLabs ((subEdgesUpTo M0 edges).2 (⟨30, by decide⟩ : Fin 96)) = _
    rw [hL_30, hfl0_30]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨30, by decide⟩ : Fin 96) 7 (by show 7 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨66, by decide⟩ : Fin 96) 16 (by show 16 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨63, by decide⟩ : Fin 96) 15 (by show 15 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨93, by decide⟩ : Fin 96) 23 (by show 23 < 24; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl

end

end PrismSpecs

/-! ## 2. Concrete Single-Face and Multi-Face Pasting via `NodeMap.pasteN` -/

section PasteN

private lemma renumber_faceStep {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n) (z : Fin M.F) :
    (M.renumber e).faceStep (show Fin (M.renumber e).F from e z) = e (M.faceStep z) := by
  change e (M.t1 (e.symm (e (M.t0 (e.symm (e z)))))) = e (M.t1 (M.t0 z))
  simp

private lemma renumber_faceStep_iterate {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n)
    (z : Fin M.F) (k : ℕ) :
    (M.renumber e).faceStep^[k] (show Fin (M.renumber e).F from e z) = e (M.faceStep^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact renumber_faceStep e (M.faceStep^[k] z)

private lemma renumber_faceLength {M : NodeMap} (hM : M.IsClosed) {n : ℕ} (e : Fin M.F ≃ Fin n)
    (z : Fin M.F) : (M.renumber e).faceLength (show Fin (M.renumber e).F from e z) = M.faceLength z := by
  have h1 : (M.renumber e).faceLength (show Fin (M.renumber e).F from e z) ≤ M.faceLength z :=
    (show Function.IsPeriodicPt (M.renumber e).faceStep (M.faceLength z) (show Fin (M.renumber e).F from e z) by
      change (M.renumber e).faceStep^[M.faceLength z] (show Fin (M.renumber e).F from e z) = e z
      rw [renumber_faceStep_iterate, M.toMap.faceStep_iterate_faceLength]).minimalPeriod_le
      (hM.faceLength_pos z)
  have h2 : M.faceLength z ≤ (M.renumber e).faceLength (show Fin (M.renumber e).F from e z) :=
    (show Function.IsPeriodicPt M.faceStep ((M.renumber e).faceLength (show Fin (M.renumber e).F from e z)) z by
      have hp := (M.renumber e).toMap.faceStep_iterate_faceLength (show Fin (M.renumber e).F from e z)
      rw [renumber_faceStep_iterate] at hp
      exact e.injective hp).minimalPeriod_le
      (((Map.Iso.isClosed_iff (M.toMap.renumberIso e)).mp hM).faceLength_pos (show Fin (M.renumber e).F from e z))
  exact le_antisymm h1 h2

private lemma renumber_faceLabs {M : NodeMap} (hM : M.IsClosed) {n : ℕ} (e : Fin M.F ≃ Fin n)
    (z : Fin M.F) : (M.renumber e).faceLabs (show Fin (M.renumber e).F from e z) = M.faceLabs z := by
  apply List.ext_getElem
  · simp [NodeMap.faceLabs, Map.faceFlags, renumber_faceLength hM e z]
  · intro i h1 h2
    simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
    rw [renumber_faceStep_iterate e z i]
    exact NodeMap.renumber_lab e (M.faceStep^[i] z)

private lemma renumber_isSimpleFace {M : NodeMap} (hM : M.IsClosed) {n : ℕ} (e : Fin M.F ≃ Fin n)
    {z : Fin M.F} (hs : M.IsSimpleFace z) :
    (M.renumber e).IsSimpleFace (show Fin (M.renumber e).F from e z) := by
  let iso := M.toMap.renumberIso e
  refine ⟨fun w hw => ?_, fun a b hsv => ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective w
    have hsf : M.SameFace z u := (Map.Iso.sameFace_iff iso).mpr hw
    have ht2 : (M.renumber e).t2 (show Fin (M.renumber e).F from e u) = e (M.t2 u) := (iso.map_t2 u).symm
    rw [ht2]
    exact fun h => hs.1 u hsf ((Map.Iso.sameFace_iff iso).mpr h)
  · have hlen := renumber_faceLength hM e z
    let a' : Fin (M.faceLength z) := ⟨a.1, hlen ▸ a.2⟩
    let b' : Fin (M.faceLength z) := ⟨b.1, hlen ▸ b.2⟩
    rw [renumber_faceStep_iterate, renumber_faceStep_iterate] at hsv
    have hsv' : M.SameVertex (M.faceStep^[a'.1] z) (M.faceStep^[b'.1] z) :=
      (Map.Iso.sameVertex_iff iso).mpr hsv
    have hab : a' = b' := hs.2 a' b' hsv'
    exact Fin.ext (by simpa [a', b'] using congrArg Fin.val hab)

private lemma renumber_isNode_iff {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n) (v : ℕ) :
    (M.renumber e).IsNode v ↔ M.IsNode v := by
  constructor
  · rintro ⟨w, hw⟩; obtain ⟨u, rfl⟩ := e.surjective w
    exact ⟨u, (NodeMap.renumber_lab e u).symm.trans hw⟩
  · rintro ⟨u, hu⟩
    exact ⟨e u, (NodeMap.renumber_lab e u).trans hu⟩

private lemma renumber_all_props {Q : NodeMap} (hQ : Q.IsValid) {n : ℕ} (e : Fin Q.F ≃ Fin n) :
    (Q.renumber e).IsValid ∧
    (Q.renumber e).eulerChar = Q.eulerChar ∧
    ((Q.renumber e).IsOrientable ↔ Q.IsOrientable) ∧
    (∀ v, (Q.renumber e).IsNode v ↔ Q.IsNode v) ∧
    (∀ f : Fin Q.F, (Q.renumber e).faceLabs (show Fin (Q.renumber e).F from e f) = Q.faceLabs f ∧
      (Q.IsSimpleFace f → (Q.renumber e).IsSimpleFace (show Fin (Q.renumber e).F from e f))) ∧
    (∀ a b : Fin Q.F, (Q.renumber e).SameFace (show Fin (Q.renumber e).F from e a)
      (show Fin (Q.renumber e).F from e b) ↔ Q.SameFace a b) ∧
    (∀ a b : Fin Q.F, (Q.renumber e).SameVertex (show Fin (Q.renumber e).F from e a)
      (show Fin (Q.renumber e).F from e b) ↔ Q.SameVertex a b) := by
  let iso := Q.toMap.renumberIso e
  exact ⟨NodeMap.renumber_isValid e hQ,
    NodeMap.renumber_eulerChar e,
    NodeMap.renumber_isOrientable_iff e,
    renumber_isNode_iff e,
    fun f => ⟨renumber_faceLabs hQ.1 e f, renumber_isSimpleFace hQ.1 e⟩,
    fun a b => (Map.Iso.sameFace_iff iso).symm,
    fun a b => (Map.Iso.sameVertex_iff iso).symm⟩

public section

/-- **Concrete single-face paste theorem (`NodeMap.pasteN`):** lifts
`NodeMap.pasteSimpleFace_by_faceLabs` (`BandSurface.lean`) through `NodeMap.pasteRenum`,
preserving exact flag numbering `pasteInLN` / `pasteInRN` and matching `NodeMap.pasteWords`. -/
theorem pasteN_by_faceLabs {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hlabs : M₁.faceLabs x₁ = M₂.faceLabs x₂)
    (hdisj_nodes : ∀ v, M₁.IsNode v → M₂.IsNode v → some v ∈ M₁.faceLabs x₁) :
    let hL : M₁.faceLength x₁ = M₂.faceLength x₂ := by
      have := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using this
    let P := M₁.pasteN M₂ x₁ x₂ h1.1 h2.1 hL hS₂
    let e := NodeMap.pasteRenum M₁ M₂ x₁ x₂
    let embL : (z : Fin M₁.F) → ¬ M₁.SameFace x₁ z → Fin P.F :=
      fun z hz => e (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ z hz)
    let embR : (z : Fin M₂.F) → ¬ M₂.SameFace x₂ z → Fin P.F :=
      fun z hz => e (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ z hz)
    P.encode = M₁.pasteWords M₂ x₁ x₂ ∧
    (∀ z hz, (embL z hz).1 = M₁.pasteInLN x₁ z.1) ∧
    (∀ z hz, (embR z hz).1 = M₁.pasteInRN M₂ x₁ x₂ z.1) ∧
    P.IsValid ∧
    P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
    (P.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable) ∧
    (∀ v, P.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
    (∀ f (hf : ¬ M₁.SameFace x₁ f), P.faceLabs (embL f hf) = M₁.faceLabs f ∧
      (M₁.IsSimpleFace f → P.IsSimpleFace (embL f hf))) ∧
    (∀ f (hf : ¬ M₂.SameFace x₂ f), P.faceLabs (embR f hf) = M₂.faceLabs f ∧
      (M₂.IsSimpleFace f → P.IsSimpleFace (embR f hf))) ∧
    (∀ a ha b hb, P.SameFace (embL a ha) (embL b hb) ↔ M₁.SameFace a b) ∧
    (∀ a ha b hb, P.SameFace (embR a ha) (embR b hb) ↔ M₂.SameFace a b) ∧
    (∀ a ha b hb, ¬ P.SameFace (embL a ha) (embR b hb)) ∧
    (∀ a ha b hb, P.SameVertex (embL a ha) (embL b hb) ↔ M₁.SameVertex a b) ∧
    (∀ a ha b hb, P.SameVertex (embR a ha) (embR b hb) ↔ M₂.SameVertex a b) := by
  intro hL P e embL embR
  obtain ⟨hPval, hPχ, hPori, hPnode, hPflL, hPflR, hPSFL, hPSFR, hPSFLR, hPSVL, hPSVR⟩ :=
    NodeMap.pasteSimpleFace_by_faceLabs h1 h2 hS₁ hS₂ hlabs hdisj_nodes
  obtain ⟨hRval, hRχ, hRori, hRnode, hRfl, hRSF, hRSV⟩ := renumber_all_props hPval e
  refine ⟨NodeMap.pasteN_encode h1.1 h2.1 hL hS₂ hS₁,
    fun z hz => NodeMap.pasteRenum_inL h1.1 h2.1 hL hS₂ z hz,
    fun z hz => NodeMap.pasteRenum_inR h1.1 h2.1 hL hS₂ z hz,
    hRval, hRχ.trans hPχ, hRori.trans hPori, fun v => (hRnode v).trans (hPnode v),
    fun f hf => ⟨(hRfl _).1.trans (hPflL f hf).1, fun hs => (hRfl _).2 ((hPflL f hf).2 hs)⟩,
    fun f hf => ⟨(hRfl _).1.trans (hPflR f hf).1, fun hs => (hRfl _).2 ((hPflR f hf).2 hs)⟩,
    fun a ha b hb => (hRSF _ _).trans (hPSFL a ha b hb),
    fun a ha b hb => (hRSF _ _).trans (hPSFR a ha b hb),
    fun a ha b hb h => hPSFLR a ha b hb ((hRSF _ _).mp h),
    fun a ha b hb => (hRSV _ _).trans (hPSVL a ha b hb),
    fun a ha b hb => (hRSV _ _).trans (hPSVR a ha b hb)⟩

end

public section

end

end PasteN

end MinorDecomp
