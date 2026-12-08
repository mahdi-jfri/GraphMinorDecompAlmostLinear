/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexFormulaSnap
public import MinorDecomp.Folio.WallOfGrid
public import MinorDecomp.Grid.WallBuild
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Wall, Pattern-Remapping, and Environment Helpers for the apex-or-folio step's MSO₂ Formula

This file proves the wall-coordinate, perimeter/compass connectivity, pattern-remapping, and
inner-environment helper lemmas shared by the soundness (`FolioApexFormulaSound.lean`) and
completeness (`FolioApexFormulaProof.lean`) proofs for `folioApexFormula` (the apex-or-folio step of
Lemma 14.1).
-/

@[expose] public section

namespace MinorDecomp

open Dyn

namespace FolioApexMso

/-! ## Section 1: Elementary wall tables, perimeter, and interior connectivity -/

lemma folioApexWallCoords_eq_elemWallCoords (h : ℕ) :
    folioApexWallCoords h = elemWallCoords h h := by
  unfold folioApexWallCoords elemWallCoords
  congr 1; funext i
  induction (List.range (2 * h)) with
  | nil => rfl
  | cons j js ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases isElemWallCorner h h i j <;> simp [ih]

lemma mem_folioApexWallCoords_iff {h : ℕ} {p : ℕ × ℕ} :
    p ∈ folioApexWallCoords h ↔ p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
  rw [folioApexWallCoords_eq_elemWallCoords]
  unfold elemWallCoords
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hnc⟩, rfl⟩; exact ⟨hi, hj, hnc⟩
  · rintro ⟨hi, hj, hnc⟩; exact ⟨p.1, hi, p.2, ⟨hj, hnc⟩, Prod.eta p⟩

lemma folioApexWallCoords_nodup (h : ℕ) : (folioApexWallCoords h).Nodup := by
  rw [folioApexWallCoords_eq_elemWallCoords]
  unfold elemWallCoords
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range.filter _).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  exact List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp1 hp2 => by
    rw [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact hne (congrArg Prod.fst h2).symm

lemma folioApexWallCoordIdx_lt {h i j : ℕ} (hmem : (i, j) ∈ folioApexWallCoords h) :
    folioApexWallCoordIdx h i j < (folioApexWallCoords h).length := by
  unfold folioApexWallCoordIdx
  exact List.findIdx_lt_length.mpr ⟨(i, j), hmem, by simp⟩

lemma folioApexWallCoords_getD_idx {h i j : ℕ} (hmem : (i, j) ∈ folioApexWallCoords h) :
    (folioApexWallCoords h).getD (folioApexWallCoordIdx h i j) (0, 0) = (i, j) := by
  have hlt := folioApexWallCoordIdx_lt hmem
  rw [List.getD_eq_getElem _ _ hlt]
  have hp := List.findIdx_getElem (p := fun p : ℕ × ℕ => p.1 == i && p.2 == j) (xs := folioApexWallCoords h) (w := hlt)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact Prod.ext hp.1 hp.2

lemma mem_elemWallVerts_iff_folioApex {h v : ℕ} :
    v ∈ elemWallVerts h h ↔ ∃ k < (folioApexWallCoords h).length,
      v = gridVertex (2 * h) ((folioApexWallCoords h).getD k (0, 0)).1 ((folioApexWallCoords h).getD k (0, 0)).2 := by
  rw [elemWallVerts, ← folioApexWallCoords_eq_elemWallCoords, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
    exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk, hget]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(folioApexWallCoords h).getD k (0, 0), by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk, rfl⟩

lemma folioApexWallCoords_gridVertex_inj {h k₁ k₂ : ℕ}
    (h1 : k₁ < (folioApexWallCoords h).length) (h2 : k₂ < (folioApexWallCoords h).length)
    (heq : gridVertex (2 * h) ((folioApexWallCoords h).getD k₁ (0, 0)).1 ((folioApexWallCoords h).getD k₁ (0, 0)).2 =
           gridVertex (2 * h) ((folioApexWallCoords h).getD k₂ (0, 0)).1 ((folioApexWallCoords h).getD k₂ (0, 0)).2) :
    k₁ = k₂ := by
  have hm1' : (folioApexWallCoords h).getD k₁ (0, 0) ∈ folioApexWallCoords h := by
    rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
  have hm2' : (folioApexWallCoords h).getD k₂ (0, 0) ∈ folioApexWallCoords h := by
    rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2
  have hm1 := mem_folioApexWallCoords_iff.mp hm1'
  have hm2 := mem_folioApexWallCoords_iff.mp hm2'
  obtain ⟨hi, hj⟩ := gridVertex_inj hm1.2.1 hm2.2.1 heq
  have hp : (folioApexWallCoords h)[k₁]'h1 = (folioApexWallCoords h)[k₂]'h2 := by
    rw [← List.getD_eq_getElem _ _ h1, ← List.getD_eq_getElem _ _ h2]
    exact Prod.ext hi hj
  exact (List.Nodup.getElem_inj_iff (folioApexWallCoords_nodup h)).mp hp

lemma folioApexWallCornerIdx_spec {h : ℕ} (hh : 2 ≤ h) (k : Fin 4) :
    folioApexWallCornerIdx h k < (folioApexWallCoords h).length ∧
    let p := (folioApexWallCoords h).getD (folioApexWallCornerIdx h k) (0, 0)
    gridVertex (2 * h) p.1 p.2 = elemWallCorner h h k := by
  have haux : ∀ i j, i < h → j < 2 * h → isElemWallCorner h h i j = false →
      folioApexWallCoordIdx h i j < (folioApexWallCoords h).length ∧
      let p := (folioApexWallCoords h).getD (folioApexWallCoordIdx h i j) (0, 0)
      gridVertex (2 * h) p.1 p.2 = gridVertex (2 * h) i j := by
    intro i j hi hj hnc
    have hm : (i, j) ∈ folioApexWallCoords h := mem_folioApexWallCoords_iff.mpr ⟨hi, hj, hnc⟩
    exact ⟨folioApexWallCoordIdx_lt hm, by dsimp only; rw [folioApexWallCoords_getD_idx hm]⟩
  fin_cases k
  · exact haux 0 0 (by wr_omega) (by wr_omega)
      (isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩)
  · exact haux 0 (2 * h - 2) (by wr_omega) (by wr_omega)
      (isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩)
  · dsimp only [folioApexWallCornerIdx, elemWallCorner]
    split_ifs with hp
    · exact haux (h - 1) (2 * h - 2) (by wr_omega) (by wr_omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by simp [hp]; wr_omega⟩)
    · exact haux (h - 1) (2 * h - 1) (by wr_omega) (by wr_omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by simp [hp]; wr_omega⟩)
  · dsimp only [folioApexWallCornerIdx, elemWallCorner]
    split_ifs with hp
    · exact haux (h - 1) 0 (by wr_omega) (by wr_omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by simp [hp]; wr_omega⟩)
    · exact haux (h - 1) 1 (by wr_omega) (by wr_omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by simp [hp]⟩)

lemma folioApexWallInnerIdx_spec {h : ℕ} (hh : 4 ≤ h) :
    folioApexWallInnerIdx h < (folioApexWallCoords h).length ∧
    (folioApexWallCoords h).getD (folioApexWallInnerIdx h) (0, 0) = (1, 2) ∧
    gridVertex (2 * h) 1 2 ∈ elemWallVerts h h ∧
    gridVertex (2 * h) 1 2 ∉ elemWallOuterBoundary h h := by
  have hnc : isElemWallCorner h h 1 2 = false :=
    isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
  have hm : (1, 2) ∈ folioApexWallCoords h := mem_folioApexWallCoords_iff.mpr ⟨by wr_omega, by wr_omega, hnc⟩
  refine ⟨folioApexWallCoordIdx_lt hm, folioApexWallCoords_getD_idx hm,
    gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hnc, ?_⟩
  intro hmem
  obtain ⟨i, j, hgv, hi, hj, _, hside⟩ := (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hmem
  obtain ⟨hi1, hj2⟩ := gridVertex_inj (by wr_omega) hj hgv
  wr_omega

lemma mem_folioApexWallEdges_iff {h : ℕ} {e : ℕ × ℕ} :
    e ∈ folioApexWallEdges h ↔
      e.1 < e.2 ∧ e.2 < (folioApexWallCoords h).length ∧
      let p₁ := (folioApexWallCoords h).getD e.1 (0, 0)
      let p₂ := (folioApexWallCoords h).getD e.2 (0, 0)
      isElemWallEdge h h p₁.1 p₁.2 p₂.1 p₂.2 := by
  unfold folioApexWallEdges isElemWallEdgeBool isElemWallEdge
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
    Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨i₁, hi₁, d, hd, hedge, rfl⟩
    exact ⟨by wr_omega, by wr_omega, hedge⟩
  · rintro ⟨h12, h2lt, hedge⟩
    exact ⟨e.1, by wr_omega, e.2 - (e.1 + 1), by wr_omega, by simpa [show e.1 + 1 + (e.2 - (e.1 + 1)) = e.2 by wr_omega] using hedge,
      Prod.ext rfl (by wr_omega)⟩

lemma nodup_filterMap_of_inj {α β : Type} {f : α → Option β} {l : List α}
    (hinj : ∀ a b c, f a = some c → f b = some c → a = b) (hnd : l.Nodup) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih hnd.2
    | some c =>
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hm
      exact hnd.1 ((hinj a b c hfa hfb) ▸ hb)

lemma folioApexWallEdges_nodup (h : ℕ) : (folioApexWallEdges h).Nodup := by
  unfold folioApexWallEdges
  rw [List.nodup_flatMap]
  refine ⟨fun idx₁ _ => nodup_filterMap_of_inj (fun a b c ha hb => by
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
    have h1 := congrArg Prod.snd (ha.2.trans hb.2.symm)
    dsimp only at h1; wr_omega) List.nodup_range, ?_⟩
  exact List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp1 hp2 => by
    rw [List.mem_filterMap] at hp1 hp2
    obtain ⟨_, _, h1⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h1 h2
    exact hne (congrArg Prod.fst (h1.2.trans h2.2.symm))

lemma folioApexWallEdges_getD_spec {h k : ℕ} (hk : k < (folioApexWallEdges h).length) :
    let e := (folioApexWallEdges h).getD k (0, 0)
    let p₁ := (folioApexWallCoords h).getD e.1 (0, 0)
    let p₂ := (folioApexWallCoords h).getD e.2 (0, 0)
    e.1 < e.2 ∧ e.2 < (folioApexWallCoords h).length ∧
    isElemWallEdge h h p₁.1 p₁.2 p₂.1 p₂.2 ∧
    (elemWallAdj h h).Adj (gridVertex (2 * h) p₁.1 p₁.2) (gridVertex (2 * h) p₂.1 p₂.2) := by
  have hm : (folioApexWallEdges h).getD k (0, 0) ∈ folioApexWallEdges h := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨h12, h2lt, hedge⟩ := mem_folioApexWallEdges_iff.mp hm
  exact ⟨h12, h2lt, hedge, ⟨_, _, _, _, rfl, rfl, hedge⟩⟩

lemma exists_folioApexWallEdge_of_adj {h u v : ℕ} (hadj : (elemWallAdj h h).Adj u v) :
    ∃ k < (folioApexWallEdges h).length,
      let e := (folioApexWallEdges h).getD k (0, 0)
      let p₁ := (folioApexWallCoords h).getD e.1 (0, 0)
      let p₂ := (folioApexWallCoords h).getD e.2 (0, 0)
      s(gridVertex (2 * h) p₁.1 p₁.2, gridVertex (2 * h) p₂.1 p₂.2) = s(u, v) := by
  obtain ⟨i₁, j₁, i₂, j₂, rfl, rfl, h1, h2, h3, h4, hc1, hc2, hdir⟩ := hadj
  have hm1 : (i₁, j₁) ∈ folioApexWallCoords h := mem_folioApexWallCoords_iff.mpr ⟨h1, h2, hc1⟩
  have hm2 : (i₂, j₂) ∈ folioApexWallCoords h := mem_folioApexWallCoords_iff.mpr ⟨h3, h4, hc2⟩
  let k₁ := folioApexWallCoordIdx h i₁ j₁
  let k₂ := folioApexWallCoordIdx h i₂ j₂
  have hk1 : k₁ < (folioApexWallCoords h).length := folioApexWallCoordIdx_lt hm1
  have hk2 : k₂ < (folioApexWallCoords h).length := folioApexWallCoordIdx_lt hm2
  have hg1 : (folioApexWallCoords h).getD k₁ (0, 0) = (i₁, j₁) := folioApexWallCoords_getD_idx hm1
  have hg2 : (folioApexWallCoords h).getD k₂ (0, 0) = (i₂, j₂) := folioApexWallCoords_getD_idx hm2
  have hne : k₁ ≠ k₂ := fun heq => by
    have hp : (i₁, j₁) = (i₂, j₂) := hg1.symm.trans ((congrArg (fun x => (folioApexWallCoords h).getD x (0, 0)) heq).trans hg2)
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    rcases hdir with ⟨_, h⟩ | ⟨_, h⟩ <;> wr_omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (k₁, k₂) ∈ folioApexWallEdges h := mem_folioApexWallEdges_iff.mpr ⟨hlt, hk2, by
      dsimp only; rw [hg1, hg2]; exact ⟨h1, h2, h3, h4, hc1, hc2, hdir⟩⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨k, hk, ?_⟩
    dsimp only; rw [List.getD_eq_getElem _ _ hk, hget]; dsimp only; rw [hg1, hg2]
  · have hdir' : (i₂ = i₁ ∧ (j₂ + 1 = j₁ ∨ j₁ + 1 = j₂)) ∨
        (j₂ = j₁ ∧ ((i₂ + 1 = i₁ ∧ i₂ % 2 = j₂ % 2) ∨ (i₁ + 1 = i₂ ∧ i₁ % 2 = j₂ % 2))) := by
      rcases hdir with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr ⟨rfl, h.symm⟩
    have hmem : (k₂, k₁) ∈ folioApexWallEdges h := mem_folioApexWallEdges_iff.mpr ⟨hgt, hk1, by
      dsimp only; rw [hg1, hg2]; exact ⟨h3, h4, h1, h2, hc2, hc1, hdir'⟩⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨k, hk, ?_⟩
    dsimp only; rw [List.getD_eq_getElem _ _ hk, hget]; dsimp only; rw [hg1, hg2]; exact Sym2.eq_swap

lemma mem_folioApexWallPerimEdgeIdxs_iff {h k : ℕ} :
    k ∈ folioApexWallPerimEdgeIdxs h ↔
      k < (folioApexWallEdges h).length ∧
      let e := (folioApexWallEdges h).getD k (0, 0)
      let p₁ := (folioApexWallCoords h).getD e.1 (0, 0)
      let p₂ := (folioApexWallCoords h).getD e.2 (0, 0)
      gridVertex (2 * h) p₁.1 p₁.2 ∈ elemWallOuterBoundary h h ∧
      gridVertex (2 * h) p₂.1 p₂.2 ∈ elemWallOuterBoundary h h := by
  unfold folioApexWallPerimEdgeIdxs
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]

lemma elemWallOuterBoundary_has_perim_edge {h u : ℕ} (hh : 4 ≤ h)
    (hu : u ∈ elemWallOuterBoundary h h) :
    ∃ v ∈ elemWallOuterBoundary h h, (elemWallAdj h h).Adj u v := by
  obtain ⟨i, j, rfl, hi, hj, hc, hside⟩ := (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu
  have hnc_mk : ∀ i' j', i' < h → j' < 2 * h →
      ¬ (i' = 0 ∧ j' = 2 * h - 1) →
      ¬ (i' = h - 1 ∧ j' = if h % 2 = 0 then 2 * h - 1 else 0) →
      isElemWallCorner h h i' j' = false := fun i' j' _ _ h1 h2 =>
    isElemWallCorner_eq_false_iff.mpr ⟨h1, h2⟩
  rcases hside with rfl | rfl | hj1 | hj2
  · -- `i = 0`, `j < 2 * h - 1`
    have hjlt : j < 2 * h - 1 := by
      have := isElemWallCorner_eq_false_iff.mp hc; wr_omega
    by_cases hj0 : j = 0
    · subst hj0
      have hc' := hnc_mk 0 1 (by wr_omega) (by wr_omega) (by wr_omega) (by split_ifs <;> wr_omega)
      exact ⟨gridVertex (2 * h) 0 1, (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨0, 1, rfl, by wr_omega, by wr_omega, hc', Or.inl rfl⟩,
        ⟨0, 0, 0, 1, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hc, hc', Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
    · have hc' := hnc_mk 0 (j - 1) (by wr_omega) (by wr_omega) (by wr_omega) (by split_ifs <;> wr_omega)
      exact ⟨gridVertex (2 * h) 0 (j - 1), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨0, j - 1, rfl, by wr_omega, by wr_omega, hc', Or.inl rfl⟩,
        ⟨0, j, 0, j - 1, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hc, hc', Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩
  · -- `i = h - 1`
    have hneq := (isElemWallCorner_eq_false_iff.mp hc).2
    by_cases hj2 : j + 1 < 2 * h ∧ isElemWallCorner h h (h - 1) (j + 1) = false
    · exact ⟨gridVertex (2 * h) (h - 1) (j + 1), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨h - 1, j + 1, rfl, by wr_omega, hj2.1, hj2.2, Or.inr (Or.inl rfl)⟩,
        ⟨h - 1, j, h - 1, j + 1, rfl, rfl, by wr_omega, hj, by wr_omega, hj2.1, hc, hj2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
    · have hc' : isElemWallCorner h h (h - 1) (j - 1) = false := by
        apply hnc_mk (h - 1) (j - 1) (by wr_omega) (by wr_omega) (by wr_omega)
        intro ⟨_, hje⟩
        split_ifs at hje hneq with hp
        · wr_omega
        · by_cases htop : j + 1 < 2 * h
          · apply hj2
            refine ⟨htop, hnc_mk (h - 1) (j + 1) (by wr_omega) htop (by wr_omega) ?_⟩
            intro ⟨_, hje2⟩; simp only [hp, ↓reduceIte] at hje2; wr_omega
          · wr_omega
      have hjpos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by wr_omega
        subst hj0
        apply hj2
        refine ⟨by wr_omega, hnc_mk (h - 1) 1 (by wr_omega) (by wr_omega) (by wr_omega) ?_⟩
        intro ⟨_, hje2⟩
        by_cases hp : h % 2 = 0
        · simp [hp] at hje2; wr_omega
        · simp [hp] at hje2
      exact ⟨gridVertex (2 * h) (h - 1) (j - 1), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨h - 1, j - 1, rfl, by wr_omega, by wr_omega, hc', Or.inr (Or.inl rfl)⟩,
        ⟨h - 1, j, h - 1, j - 1, rfl, rfl, by wr_omega, hj, by wr_omega, by wr_omega, hc, hc', Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩
  · -- `j ≤ 1`
    by_cases hi0 : i = 0
    · subst hi0
      have hc' := hnc_mk 0 (1 - j) (by wr_omega) (by wr_omega) (by wr_omega) (by intro ⟨h1, _⟩; wr_omega)
      exact ⟨gridVertex (2 * h) 0 (1 - j), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨0, 1 - j, rfl, by wr_omega, by wr_omega, hc', Or.inl rfl⟩,
        ⟨0, j, 0, 1 - j, rfl, rfl, by wr_omega, hj, by wr_omega, by wr_omega, hc, hc', Or.inl ⟨rfl, by wr_omega⟩⟩⟩
    · by_cases hil : i = h - 1
      · subst hil
        have hc' := hnc_mk (h - 1) (j + 1) (by wr_omega) (by wr_omega) (by wr_omega) (by
          intro ⟨_, h2⟩; by_cases hp : h % 2 = 0
          · simp [hp] at h2; wr_omega
          · simp [hp] at h2)
        exact ⟨gridVertex (2 * h) (h - 1) (j + 1), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
          ⟨h - 1, j + 1, rfl, by wr_omega, by wr_omega, hc', Or.inr (Or.inl rfl)⟩,
          ⟨h - 1, j, h - 1, j + 1, rfl, rfl, by wr_omega, hj, by wr_omega, by wr_omega, hc, hc', Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
      · have hc' := hnc_mk i (1 - j) hi (by wr_omega) (by wr_omega) (by intro ⟨h1, _⟩; wr_omega)
        exact ⟨gridVertex (2 * h) i (1 - j), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
          ⟨i, 1 - j, rfl, hi, by wr_omega, hc', Or.inr (Or.inr (Or.inl (by wr_omega)))⟩,
          ⟨i, j, i, 1 - j, rfl, rfl, hi, hj, hi, by wr_omega, hc, hc', Or.inl ⟨rfl, by wr_omega⟩⟩⟩
  · -- `2 * h - 2 ≤ j`
    by_cases hi0 : i = 0
    · subst hi0
      have hj' : j = 2 * h - 2 := by have := (isElemWallCorner_eq_false_iff.mp hc).1; wr_omega
      subst hj'
      have hc' := hnc_mk 0 (2 * h - 3) (by wr_omega) (by wr_omega) (by wr_omega) (by intro ⟨h1, _⟩; wr_omega)
      exact ⟨gridVertex (2 * h) 0 (2 * h - 3), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨0, 2 * h - 3, rfl, by wr_omega, by wr_omega, hc', Or.inl rfl⟩,
        ⟨0, 2 * h - 2, 0, 2 * h - 3, rfl, rfl, by wr_omega, hj, by wr_omega, by wr_omega, hc, hc', Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩
    · by_cases hil : i = h - 1
      · subst hil
        have hc' := hnc_mk (h - 1) (j - 1) (by wr_omega) (by wr_omega) (by wr_omega) (by intro ⟨_, h2⟩; split_ifs at h2 <;> wr_omega)
        exact ⟨gridVertex (2 * h) (h - 1) (j - 1), (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
          ⟨h - 1, j - 1, rfl, by wr_omega, by wr_omega, hc', Or.inr (Or.inl rfl)⟩,
          ⟨h - 1, j, h - 1, j - 1, rfl, rfl, by wr_omega, hj, by wr_omega, by wr_omega, hc, hc', Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩
      · let j' := if j = 2 * h - 2 then 2 * h - 1 else 2 * h - 2
        have hj'_b : j' < 2 * h ∧ 2 * h - 2 ≤ j' := by dsimp only [j']; split_ifs <;> wr_omega
        have hc' := hnc_mk i j' hi hj'_b.1 (by intro ⟨h1, _⟩; wr_omega) (by intro ⟨h1, _⟩; wr_omega)
        exact ⟨gridVertex (2 * h) i j', (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
          ⟨i, j', rfl, hi, hj'_b.1, hc', Or.inr (Or.inr (Or.inr hj'_b.2))⟩,
          ⟨i, j, i, j', rfl, rfl, hi, hj, hi, hj'_b.1, hc, hc', Or.inl ⟨rfl, by dsimp [j']; split_ifs <;> wr_omega⟩⟩⟩

lemma path_verts_to_offPer_reach {G : Graph} (_hG : G.IsValid) {h : ℕ} (W : Wall G h h)
    {P : Path} (hP : P.IsPathIn G {x | x < G.n} {e | e < G.m})
    {a b : ℕ} (ha : a < P.verts.length) (hb : b < P.verts.length)
    (hAvoid : ∀ k (hk : k < P.verts.length), min a b ≤ k → k ≤ max a b → P.verts[k]'hk ∉ W.perimeterVerts) :
    Relation.ReflTransGen (Wall.OffPerAdj G W) (P.verts[a]'ha) (P.verts[b]'hb) := by
  have hstep : ∀ k (hk : k + 1 < P.verts.length),
      P.verts[k]'(by wr_omega) ∉ W.perimeterVerts → P.verts[k + 1]'hk ∉ W.perimeterVerts →
      Wall.OffPerAdj G W (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
    intro k hk h1 h2
    have hkE : k < P.edges.length := by have := hP.2.2.1; wr_omega
    obtain ⟨he_lt, _, hjoin⟩ := hP.2.2.2.2 ⟨k, hkE⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega : k < P.verts.length), List.getD_eq_getElem _ _ hk] at hjoin
    have hne : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun heq => by
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
    exact ⟨hP.2.2.2.1 _ (List.getElem_mem (by wr_omega)), hP.2.2.2.1 _ (List.getElem_mem hk),
      h1, h2, ⟨hne, G.edge ⟨P.edges[k]'hkE, he_lt⟩, List.getElem_mem he_lt, hjoin⟩⟩
  have hfwd : ∀ (d : ℕ) (k : ℕ) (hk : k + d < P.verts.length),
      (∀ t (ht : t < P.verts.length), k ≤ t → t ≤ k + d → P.verts[t]'ht ∉ W.perimeterVerts) →
      Relation.ReflTransGen (Wall.OffPerAdj G W) (P.verts[k]'(by wr_omega)) (P.verts[k + d]'hk) := by
    intro d
    induction d with
    | zero => intro k hk _; exact .refl
    | succ d ih =>
      intro k hk hav
      have h1 := ih k (by wr_omega) (fun t ht h1 h2 => hav t ht h1 (by wr_omega))
      have h2 := hstep (k + d) (by wr_omega) (hav (k + d) (by wr_omega) (by wr_omega) (by wr_omega))
        (hav (k + d + 1) (by wr_omega) (by wr_omega) (by wr_omega))
      exact h1.tail h2
  have hbwd : ∀ (d : ℕ) (k : ℕ) (hk : k + d < P.verts.length),
      (∀ t (ht : t < P.verts.length), k ≤ t → t ≤ k + d → P.verts[t]'ht ∉ W.perimeterVerts) →
      Relation.ReflTransGen (Wall.OffPerAdj G W) (P.verts[k + d]'hk) (P.verts[k]'(by wr_omega)) := by
    intro d
    induction d with
    | zero => intro k hk _; exact .refl
    | succ d ih =>
      intro k hk hav
      have h1 := hstep (k + d) (by wr_omega) (hav (k + d) (by wr_omega) (by wr_omega) (by wr_omega))
        (hav (k + d + 1) (by wr_omega) (by wr_omega) (by wr_omega))
      have h1s : Wall.OffPerAdj G W (P.verts[k + d + 1]'hk) (P.verts[k + d]'(by wr_omega)) :=
        ⟨h1.2.1, h1.1, h1.2.2.2.1, h1.2.2.1, h1.2.2.2.2.symm⟩
      exact Relation.ReflTransGen.head h1s (ih k (by wr_omega) (fun t ht h1 h2 => hav t ht h1 (by wr_omega)))
  rcases le_total a b with hab | hba
  · have h := hfwd (b - a) a (by wr_omega) (fun t ht h1 h2 => hAvoid t ht (by wr_omega) (by wr_omega))
    have hidx : a + (b - a) = b := by wr_omega
    simpa only [hidx] using h
  · have h := hbwd (a - b) b (by wr_omega) (fun t ht h1 h2 => hAvoid t ht (by wr_omega) (by wr_omega))
    have hidx : b + (a - b) = a := by wr_omega
    simpa only [hidx] using h

lemma wall_inner_not_perimeter {G : Graph} {h : ℕ} (hh : 2 ≤ h) (W : Wall G h h)
    {u v : ℕ} (hu : u ∈ elemWallVerts h h) (hv : v ∈ elemWallVerts h h) (hadj : (elemWallAdj h h).Adj u v)
    (hnot : ¬ (u ∈ elemWallOuterBoundary h h ∧ v ∈ elemWallOuterBoundary h h))
    {x : ℕ} (hx : x ∈ (W.subdiv.edgePath s(u, v)).inner) :
    x ∉ W.perimeterVerts := by
  rintro (⟨w, hw, rfl⟩ | ⟨a, ha, b, hb, hab, hmem⟩)
  · exact W.subdiv.inner_disjoint_verts u hu v hv hadj w (elemWallOuterBoundary_subset_verts hh hh hw) hx
  · have hne : s(u, v) ≠ s(a, b) := fun heq => by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot ⟨ha, hb⟩
      · exact hnot ⟨hb, ha⟩
    exact W.subdiv.edgePath_disjoint u hu v hv hadj a (elemWallOuterBoundary_subset_verts hh hh ha)
      b (elemWallOuterBoundary_subset_verts hh hh hb) hab hne x hx hmem

lemma wall_vertMap_not_perimeter {G : Graph} {h : ℕ} (hh : 2 ≤ h) (W : Wall G h h)
    {u : ℕ} (hu : u ∈ elemWallVerts h h) (hu_not : u ∉ elemWallOuterBoundary h h) :
    W.subdiv.vertMap u ∉ W.perimeterVerts := by
  rintro (⟨w, hw, heq⟩ | ⟨a, ha, b, hb, hab, hmem⟩)
  · exact hu_not ((W.subdiv.vertMap_inj u hu w (elemWallOuterBoundary_subset_verts hh hh hw) heq) ▸ hw)
  · have hvalid := W.subdiv.edgePath_valid a (elemWallOuterBoundary_subset_verts hh hh ha)
      b (elemWallOuterBoundary_subset_verts hh hh hb) hab
    have hP := hvalid.1
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    by_cases hk0 : k = 0
    · subst hk0
      have hf : (W.subdiv.edgePath s(a, b)).first = W.subdiv.vertMap u := by
        rw [Path.first, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]; exact hget
      rcases hvalid.2 with ⟨hfa, _⟩ | ⟨hfb, _⟩
      · exact hu_not ((W.subdiv.vertMap_inj u hu a (elemWallOuterBoundary_subset_verts hh hh ha) (hf.symm.trans hfa)) ▸ ha)
      · exact hu_not ((W.subdiv.vertMap_inj u hu b (elemWallOuterBoundary_subset_verts hh hh hb) (hf.symm.trans hfb)) ▸ hb)
    · by_cases hkl : k = (W.subdiv.edgePath s(a, b)).verts.length - 1
      · have hl : (W.subdiv.edgePath s(a, b)).last = W.subdiv.vertMap u := by
          have hgl : ∀ l : List ℕ, (hl' : l ≠ []) → l.getLastD 0 = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl') Nat.one_pos) := by
            intro l hl'; induction l with
            | nil => exact absurd rfl hl'
            | cons x xs ih => cases xs with | nil => rfl | cons y ys => exact ih (by simp)
          have hget' : (W.subdiv.edgePath s(a, b)).verts[(W.subdiv.edgePath s(a, b)).verts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hP.1) Nat.one_pos) =
              (W.subdiv.edgePath s(a, b)).verts[k]'hk := by congr 1; exact hkl.symm
          rw [Path.last, hgl _ hP.1, hget']; exact hget
        rcases hvalid.2 with ⟨_, hlb⟩ | ⟨_, hla⟩
        · exact hu_not ((W.subdiv.vertMap_inj u hu b (elemWallOuterBoundary_subset_verts hh hh hb) (hl.symm.trans hlb)) ▸ hb)
        · exact hu_not ((W.subdiv.vertMap_inj u hu a (elemWallOuterBoundary_subset_verts hh hh ha) (hl.symm.trans hla)) ▸ ha)
      · have hin : W.subdiv.vertMap u ∈ (W.subdiv.edgePath s(a, b)).inner := by
          unfold Path.inner
          rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by wr_omega
          simpa only [this] using hget
        exact W.subdiv.inner_disjoint_verts a (elemWallOuterBoundary_subset_verts hh hh ha)
          b (elemWallOuterBoundary_subset_verts hh hh hb) hab u hu hin

lemma wall_edgePath_offPer_reach {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 2 ≤ h)
    (W : Wall G h h) {u v : ℕ} (hu : u ∈ elemWallVerts h h) (hv : v ∈ elemWallVerts h h)
    (hadj : (elemWallAdj h h).Adj u v)
    (hu_not : u ∉ elemWallOuterBoundary h h) (hv_not : v ∉ elemWallOuterBoundary h h) :
    Relation.ReflTransGen (Wall.OffPerAdj G W) (W.subdiv.vertMap u) (W.subdiv.vertMap v) := by
  have hvalid := W.subdiv.edgePath_valid u hu v hv hadj
  wr_set P := W.subdiv.edgePath s(u, v)
  have hP := hvalid.1
  have hlen : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have h0 : P.verts[0]'hlen = P.first := by
    rw [Path.first, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]; rfl
  have hl : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
    have hgl : ∀ l : List ℕ, (hl' : l ≠ []) → l.getLastD 0 = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl') Nat.one_pos) := by
      intro l hl'; induction l with
      | nil => exact absurd rfl hl'
      | cons x xs ih => cases xs with | nil => rfl | cons y ys => exact ih (by simp)
    rw [Path.last, hgl _ hP.1]
  have hav : ∀ k (hk : k < P.verts.length), P.verts[k]'hk ∉ W.perimeterVerts := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [h0]
      rcases hvalid.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf]
      · exact wall_vertMap_not_perimeter hh W hu hu_not
      · exact wall_vertMap_not_perimeter hh W hv hv_not
    · by_cases hkl : k = P.verts.length - 1
      · have heq : P.verts[k]'hk = P.last := by simp only [hkl]; exact hl
        rw [heq]
        rcases hvalid.2 with ⟨_, hls⟩ | ⟨_, hls⟩ <;> rw [hls]
        · exact wall_vertMap_not_perimeter hh W hv hv_not
        · exact wall_vertMap_not_perimeter hh W hu hu_not
      · have hin : P.verts[k]'hk ∈ P.inner := by
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by wr_omega
          simp only [this]
        exact wall_inner_not_perimeter hh W hu hv hadj (fun h => hu_not h.1) hin
  rcases hvalid.2 with ⟨hf, hls⟩ | ⟨hf, hls⟩
  · have hr := path_verts_to_offPer_reach hG W hP hlen (by wr_omega : P.verts.length - 1 < P.verts.length)
      (fun k hk _ _ => hav k hk)
    rwa [h0, hl, hf, hls] at hr
  · have hr := path_verts_to_offPer_reach hG W hP (by wr_omega : P.verts.length - 1 < P.verts.length) hlen
      (fun k hk _ _ => hav k hk)
    rwa [h0, hl, hf, hls] at hr

lemma offPerAdj_symm {G : Graph} {h : ℕ} {W : Wall G h h} {u v : ℕ}
    (huv : Wall.OffPerAdj G W u v) : Wall.OffPerAdj G W v u :=
  ⟨huv.2.1, huv.1, huv.2.2.2.1, huv.2.2.1, huv.2.2.2.2.symm⟩

lemma reflTransGen_offPer_symm {G : Graph} {h : ℕ} {W : Wall G h h} {u v : ℕ}
    (hr : Relation.ReflTransGen (Wall.OffPerAdj G W) u v) :
    Relation.ReflTransGen (Wall.OffPerAdj G W) v u := by
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (offPerAdj_symm hstep) ih

lemma wall_insideVerts_connected {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 4 ≤ h)
    (W : Wall G h h) :
    let vInner := W.subdiv.vertMap (gridVertex (2 * h) 1 2)
    vInner ∈ W.insideVerts ∧
    ∀ u ∈ W.insideVerts, Relation.ReflTransGen (Wall.OffPerAdj G W) vInner u := by
  have ⟨_, _, h12_mem, h12_notPer⟩ := folioApexWallInnerIdx_spec hh
  have hint_mem : ∀ i j, 1 ≤ i → i ≤ h - 2 → 2 ≤ j → j ≤ 2 * h - 3 →
      gridVertex (2 * h) i j ∈ elemWallVerts h h ∧
      gridVertex (2 * h) i j ∉ elemWallOuterBoundary h h := by
    intro i j hi1 hi2 hj1 hj2
    have hnc : isElemWallCorner h h i j = false :=
      isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
    refine ⟨gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hnc, ?_⟩
    intro hmem
    obtain ⟨i', j', hgv, _, hj', _, hside⟩ := (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hmem
    obtain ⟨rfl, rfl⟩ := gridVertex_inj (by wr_omega) hj' hgv
    wr_omega
  -- Every interior branch vertex `(i, j)` (`1 ≤ i ≤ h - 2`, `2 ≤ j ≤ 2 * h - 3`) is reachable from `(1, 2)`.
  have hreach_row : ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ h - 2) (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 * h - 3),
      Relation.ReflTransGen (Wall.OffPerAdj G W)
        (W.subdiv.vertMap (gridVertex (2 * h) i 2))
        (W.subdiv.vertMap (gridVertex (2 * h) i j)) := by
    intro i hi1 hi2 j
    induction j with
    | zero => intro hj1 _; wr_omega
    | succ j ih =>
      intro hj1 hj2
      by_cases hj2' : j + 1 = 2
      · rw [hj2']
      · have h1 := ih (by wr_omega) (by wr_omega)
        have hm1 := hint_mem i j hi1 hi2 (by wr_omega) (by wr_omega)
        have hm2 := hint_mem i (j + 1) hi1 hi2 (by wr_omega) hj2
        have hnc1 : isElemWallCorner h h i j = false :=
          isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
        have hnc2 : isElemWallCorner h h i (j + 1) = false :=
          isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
        have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) i j) (gridVertex (2 * h) i (j + 1)) :=
          ⟨i, j, i, j + 1, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hnc1, hnc2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        exact h1.trans (wall_edgePath_offPer_reach hG (by wr_omega) W hm1.1 hm2.1 hadj hm1.2 hm2.2)
  have hreach_col2 : ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ h - 2),
      Relation.ReflTransGen (Wall.OffPerAdj G W)
        (W.subdiv.vertMap (gridVertex (2 * h) 1 2))
        (W.subdiv.vertMap (gridVertex (2 * h) i 2)) := by
    intro i
    induction i with
    | zero => intro hi1 _; wr_omega
    | succ i ih =>
      intro hi1 hi2
      by_cases hi : i = 0
      · subst hi; exact .refl
      · have hprev := ih (by wr_omega) (by wr_omega)
        let jv := if i % 2 = 0 then 2 else 3
        have hjv_lo : 2 ≤ jv := by dsimp [jv]; split_ifs <;> wr_omega
        have hjv_hi : jv ≤ 2 * h - 3 := by dsimp [jv]; split_ifs <;> wr_omega
        have hpar : i % 2 = jv % 2 := by dsimp [jv]; split_ifs <;> wr_omega
        have hnc1 : isElemWallCorner h h i jv = false :=
          isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
        have hnc2 : isElemWallCorner h h (i + 1) jv = false :=
          isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
        have hm1 := hint_mem i jv (by wr_omega) (by wr_omega) hjv_lo hjv_hi
        have hm2 := hint_mem (i + 1) jv (by wr_omega) hi2 hjv_lo hjv_hi
        have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) i jv) (gridVertex (2 * h) (i + 1) jv) :=
          ⟨i, jv, i + 1, jv, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hnc1, hnc2,
            Or.inr ⟨rfl, Or.inl ⟨rfl, hpar⟩⟩⟩
        have h1 := hprev.trans (hreach_row i (by wr_omega) (by wr_omega) jv hjv_lo hjv_hi)
        have h2 := wall_edgePath_offPer_reach hG (by wr_omega) W hm1.1 hm2.1 hadj hm1.2 hm2.2
        have h3 := reflTransGen_offPer_symm (hreach_row (i + 1) (by wr_omega) hi2 jv hjv_lo hjv_hi)
        exact (h1.trans h2).trans h3
  have hreach_branch : ∀ u ∈ elemWallVerts h h, u ∉ elemWallOuterBoundary h h →
      Relation.ReflTransGen (Wall.OffPerAdj G W)
        (W.subdiv.vertMap (gridVertex (2 * h) 1 2)) (W.subdiv.vertMap u) := by
    intro u hu hunot
    obtain ⟨k, hk, rfl⟩ := mem_elemWallVerts_iff_folioApex.mp hu
    wr_set p := (folioApexWallCoords h).getD k (0, 0)
    have hmp_mem : p ∈ folioApexWallCoords h := by
      dsimp only [p]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hmp := mem_folioApexWallCoords_iff.mp hmp_mem
    have hp_int : 1 ≤ p.1 ∧ p.1 ≤ h - 2 ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 * h - 3 := by
      by_contra hnot
      apply hunot
      exact (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr ⟨p.1, p.2, rfl, hmp.1, hmp.2.1, hmp.2.2, by wr_omega⟩
    exact (hreach_col2 p.1 hp_int.1 hp_int.2.1).trans
      (hreach_row p.1 hp_int.1 hp_int.2.1 p.2 hp_int.2.2.1 hp_int.2.2.2)
  refine ⟨⟨Or.inl ⟨gridVertex (2 * h) 1 2, h12_mem, rfl⟩, wall_vertMap_not_perimeter (by wr_omega) W h12_mem h12_notPer⟩, ?_⟩
  intro x ⟨hxW, hxNotPer⟩
  rcases hxW with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
  · have hunot : u ∉ elemWallOuterBoundary h h := fun hm => hxNotPer (Or.inl ⟨u, hm, rfl⟩)
    exact hreach_branch u hu hunot
  · have hnotBoth : ¬ (u ∈ elemWallOuterBoundary h h ∧ v ∈ elemWallOuterBoundary h h) := fun hboth =>
      hxNotPer (Or.inr ⟨u, hboth.1, v, hboth.2, hadj, hmem⟩)
    -- At least one of `u, v` is outside `elemWallOuterBoundary h h`.
    have hvalid := W.subdiv.edgePath_valid u hu v hv hadj
    wr_set P := W.subdiv.edgePath s(u, v)
    have hP := hvalid.1
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hlen : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
    have h0 : P.verts[0]'hlen = P.first := by
      rw [Path.first, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]; rfl
    have hl : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
      have hgl : ∀ l : List ℕ, (hl' : l ≠ []) → l.getLastD 0 = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl') Nat.one_pos) := by
        intro l hl'; induction l with
        | nil => exact absurd rfl hl'
        | cons a as ih => cases as with | nil => rfl | cons b bs => exact ih (by simp)
      rw [Path.last, hgl _ hP.1]
    have hinner_av : ∀ t (ht : t < P.verts.length), 0 < t → t < P.verts.length - 1 →
        P.verts[t]'ht ∉ W.perimeterVerts := by
      intro t ht ht0 htl
      have hin : P.verts[t]'ht ∈ P.inner := by
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨t - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        have : t - 1 + 1 = t := by wr_omega
        simp only [this]
      exact wall_inner_not_perimeter (by wr_omega) W hu hv hadj hnotBoth hin
    -- Either `P.first` is non-perimeter (connect `0` to `k`) or `P.last` is non-perimeter (connect `last` to `k`).
    have hreach_from_first : ∀ w, w ∈ elemWallVerts h h → w ∉ elemWallOuterBoundary h h →
        P.first = W.subdiv.vertMap w → Relation.ReflTransGen (Wall.OffPerAdj G W) (W.subdiv.vertMap (gridVertex (2 * h) 1 2)) x := by
      intro w hw hwnot hpf
      have hseg : Relation.ReflTransGen (Wall.OffPerAdj G W) (P.verts[0]'hlen) (P.verts[k]'hk) := by
        apply path_verts_to_offPer_reach hG W hP hlen hk
        intro t ht ht1 ht2
        by_cases ht0 : t = 0
        · subst ht0; rw [h0, hpf]; exact wall_vertMap_not_perimeter (by wr_omega) W hw hwnot
        · by_cases htk : t = k
          · subst htk; exact hget.symm ▸ hxNotPer
          · exact hinner_av t ht (by wr_omega) (by wr_omega)
      rw [h0, hpf, hget] at hseg
      exact (hreach_branch w hw hwnot).trans hseg
    have hreach_from_last : ∀ w, w ∈ elemWallVerts h h → w ∉ elemWallOuterBoundary h h →
        P.last = W.subdiv.vertMap w → Relation.ReflTransGen (Wall.OffPerAdj G W) (W.subdiv.vertMap (gridVertex (2 * h) 1 2)) x := by
      intro w hw hwnot hpl
      have hseg : Relation.ReflTransGen (Wall.OffPerAdj G W) (P.verts[P.verts.length - 1]'(by wr_omega)) (P.verts[k]'hk) := by
        apply path_verts_to_offPer_reach hG W hP (by wr_omega) hk
        intro t ht ht1 ht2
        by_cases htl : t = P.verts.length - 1
        · have heq : P.verts[t]'ht = P.last := by simp only [htl]; exact hl
          rw [heq, hpl]; exact wall_vertMap_not_perimeter (by wr_omega) W hw hwnot
        · by_cases htk : t = k
          · subst htk; exact hget.symm ▸ hxNotPer
          · exact hinner_av t ht (by wr_omega) (by wr_omega)
      rw [hl, hpl, hget] at hseg
      exact (hreach_branch w hw hwnot).trans hseg
    by_cases hunot : u ∉ elemWallOuterBoundary h h
    · rcases hvalid.2 with ⟨hf, _⟩ | ⟨_, hls⟩
      · exact hreach_from_first u hu hunot hf
      · exact hreach_from_last u hu hunot hls
    · push Not at hunot
      have hvnot : v ∉ elemWallOuterBoundary h h := fun hv' => hnotBoth ⟨hunot, hv'⟩
      rcases hvalid.2 with ⟨_, hls⟩ | ⟨hf, _⟩
      · exact hreach_from_last v hv hvnot hls
      · exact hreach_from_first v hv hvnot hf

lemma wall_compassVerts_eq_union_compOf {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 4 ≤ h)
    (W : Wall G h h) :
    let vInner := W.subdiv.vertMap (gridVertex (2 * h) 1 2)
    W.compassVerts = W.perimeterVerts ∪
      {v | v < G.n ∧ v ∉ W.perimeterVerts ∧ Relation.ReflTransGen (Wall.OffPerAdj G W) vInner v} := by
  obtain ⟨hvIn, hconn⟩ := wall_insideVerts_connected hG hh W
  ext v
  simp only [Wall.compassVerts, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (hp | ⟨hlt, hnp, u, hu, hru⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨hlt, hnp, (hconn u hu).trans hru⟩
  · rintro (hp | ⟨hlt, hnp, hr⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨hlt, hnp, _, hvIn, hr⟩

lemma path_first_mem_verts {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases h : P.verts with
  | nil => exact absurd h hne
  | cons a as => simp [Path.first, h]

lemma path_last_mem_verts {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  have haux : ∀ (l : List ℕ), l ≠ [] → l.getLastD 0 ∈ l := by
    intro l; induction l with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
      intro _
      cases as with
      | nil => simp
      | cons b bs => exact List.mem_cons_of_mem a (ih (by simp))
  exact haux P.verts hne

lemma wall_compassVerts_has_adj {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 4 ≤ h)
    (W : Wall G h h) {v : ℕ} (hv : v ∈ W.compassVerts) :
    ∃ w, G.adj.Adj v w := by
  have hpath_adj : ∀ (P : Path), P.IsPathIn G {x | x < G.n} {e | e < G.m} →
      2 ≤ P.verts.length → ∀ x ∈ P.verts, ∃ w, G.adj.Adj x w := by
    intro P hP hlen x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hE := hP.2.2.1
    by_cases hk1 : k + 1 < P.verts.length
    · obtain ⟨he_lt, _, hjoin⟩ := hP.2.2.2.2 ⟨k, by wr_omega⟩
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk1] at hjoin
      have hne : P.verts[k]'hk ≠ P.verts[k + 1]'hk1 := fun heq => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
      exact ⟨P.verts[k + 1]'hk1, hne, G.edge ⟨P.edges[k]'(by wr_omega), he_lt⟩, List.getElem_mem he_lt, hjoin⟩
    · have hkpos : 1 ≤ k := by wr_omega
      obtain ⟨he_lt, _, hjoin⟩ := hP.2.2.2.2 ⟨k - 1, by wr_omega⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega : k - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by wr_omega : k - 1 + 1 < P.verts.length)] at hjoin
      have hne : P.verts[k]'hk ≠ P.verts[k - 1]'(by wr_omega) := fun heq => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
      have hidx : k - 1 + 1 = k := by wr_omega
      simp only [hidx] at hjoin
      exact ⟨P.verts[k - 1]'(by wr_omega), hne, G.edge ⟨P.edges[k - 1]'(by wr_omega), he_lt⟩,
        List.getElem_mem he_lt, hjoin.symm⟩
  have hedge_len2 : ∀ {u w : ℕ} (hu : u ∈ elemWallVerts h h) (hw : w ∈ elemWallVerts h h)
      (hadj : (elemWallAdj h h).Adj u w), 2 ≤ (W.subdiv.edgePath s(u, w)).verts.length := by
    intro u w hu hw hadj
    have hval := W.subdiv.edgePath_valid u hu w hw hadj
    have hne : W.subdiv.vertMap u ≠ W.subdiv.vertMap w := fun heq =>
      hadj.ne (W.subdiv.vertMap_inj u hu w hw heq)
    cases hv' : (W.subdiv.edgePath s(u, w)).verts with
    | nil => exact absurd hv' hval.1.1
    | cons a as =>
      cases as with
      | nil =>
        have hfl : (W.subdiv.edgePath s(u, w)).first = (W.subdiv.edgePath s(u, w)).last := by
          simp [Path.first, Path.last, hv']
        rcases hval.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h1.symm.trans (hfl.trans h2)) hne
        · exact absurd (h1.symm.trans (hfl.trans h2)).symm hne
      | cons _ _ => simp
  rw [wall_compassVerts_eq_union_compOf hG hh W] at hv
  rcases hv with (⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hmem⟩) | ⟨_, _, hreach⟩
  · obtain ⟨w, hw, hadj⟩ := elemWallOuterBoundary_has_perim_edge hh hu
    have hu' := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu
    have hw' := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hw
    have hval := W.subdiv.edgePath_valid u hu' w hw' hadj
    have hmem : W.subdiv.vertMap u ∈ (W.subdiv.edgePath s(u, w)).verts := by
      rcases hval.2 with ⟨hf, _⟩ | ⟨_, hl⟩
      · exact hf ▸ path_first_mem_verts hval.1.1
      · exact hl ▸ path_last_mem_verts hval.1.1
    exact hpath_adj _ hval.1 (hedge_len2 hu' hw' hadj) _ hmem
  · exact hpath_adj _ (W.subdiv.edgePath_valid u (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu)
      w (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hw) hadj).1
      (hedge_len2 (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu)
        (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hw) hadj) _ hmem
  · cases hreach with
    | refl =>
      have hnc1 : isElemWallCorner h h 1 2 = false :=
        isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
      have hnc2 : isElemWallCorner h h 1 3 = false :=
        isElemWallCorner_eq_false_iff.mpr ⟨by wr_omega, by split_ifs <;> wr_omega⟩
      have hu' := gridVertex_mem_elemWallVerts (h := h) (r := h) (by wr_omega) (by wr_omega) hnc1
      have hw' := gridVertex_mem_elemWallVerts (h := h) (r := h) (by wr_omega) (by wr_omega) hnc2
      have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) 1 2) (gridVertex (2 * h) 1 3) :=
        ⟨1, 2, 1, 3, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hnc1, hnc2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      have hval := W.subdiv.edgePath_valid _ hu' _ hw' hadj
      have hmem : W.subdiv.vertMap (gridVertex (2 * h) 1 2) ∈ (W.subdiv.edgePath s(gridVertex (2 * h) 1 2, gridVertex (2 * h) 1 3)).verts := by
        rcases hval.2 with ⟨hf, _⟩ | ⟨_, hl⟩
        · exact hf ▸ path_first_mem_verts hval.1.1
        · exact hl ▸ path_last_mem_verts hval.1.1
      exact hpath_adj _ hval.1 (hedge_len2 hu' hw' hadj) _ hmem
    | tail _ hstep => exact ⟨_, hstep.2.2.2.2.symm⟩

lemma walk_to_pathIn_exact {G : Graph} (hG : G.IsValid) {a b : ℕ}
    (w : G.adj.Walk a b) (hw_path : w.IsPath) (ha_lt : a < G.n) :
    ∃ P : Path, P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      P.first = a ∧ P.last = b ∧ P.verts = w.support := by
  classical
  induction w with
  | @nil a =>
    refine ⟨⟨[a], []⟩, ⟨by simp, List.nodup_singleton a, by simp,
      fun v hv => by simp at hv; exact hv ▸ ha_lt, fun i => Fin.elim0 i⟩, rfl, rfl, rfl⟩
  | @cons u v c huv rest ih =>
    have hnd := hw_path.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hv_lt : v < G.n := (hG.adj_lt huv).2
    obtain ⟨P, hP, hP1, hP2, hPsup⟩ := ih hw_path.of_cons hv_lt
    obtain ⟨_, e, he, hj⟩ := huv
    obtain ⟨eIdx, heIdx, heEq⟩ := List.mem_iff_getElem.mp he
    have hu_not_P : u ∉ P.verts := by rw [hPsup]; exact hnd.1
    let P' : Path := ⟨u :: P.verts, eIdx :: P.edges⟩
    refine ⟨P', ⟨by simp [P'], List.nodup_cons.mpr ⟨hu_not_P, hP.2.1⟩,
      by simp [P', hP.2.2.1], ?_, ?_⟩, rfl, ?_, by change u :: P.verts = u :: rest.support; rw [hPsup]⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha_lt
      · exact hP.2.2.2.1 x hx'
    · intro ⟨i, hi⟩
      cases i with
      | zero =>
        refine ⟨heIdx, heIdx, ?_⟩
        have hhd : P.verts.getD 0 0 = v := by
          cases hvL : P.verts with
          | nil => exact absurd hvL hP.1
          | cons x xs => simpa [Path.first, hvL] using hP1
        change (G.edge ⟨eIdx, heIdx⟩).1 = u ∧ (G.edge ⟨eIdx, heIdx⟩).2 = P.verts.getD 0 0 ∨
          (G.edge ⟨eIdx, heIdx⟩).1 = P.verts.getD 0 0 ∧ (G.edge ⟨eIdx, heIdx⟩).2 = u
        rw [hhd, show G.edge ⟨eIdx, heIdx⟩ = e from heEq]; exact hj
      | succ j =>
        exact hP.2.2.2.2 ⟨j, by simp [P'] at hi; wr_omega⟩
    · cases hvL : P.verts with
      | nil => exact absurd hvL hP.1
      | cons x xs => simpa [P', Path.last, hvL] using hP2

lemma wall_compassGraph_adj_iff {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u v : ℕ} (hu : u ∈ W.compassVerts) (hv : v ∈ W.compassVerts) :
    W.compassGraph.adj.Adj u v ↔ G.adj.Adj u v := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [Wall.compassGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨j, hite⟩ := he
    split_ifs at hite with hcond
    simp only [Option.some.injEq] at hite
    exact ⟨hne, e, hite ▸ List.getElem_mem j.2, hj⟩
  · rintro ⟨hne, e, he, hj⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    refine ⟨hne, G.edges[idx]'hidx, ?_, hj⟩
    rw [W.compassGraph_edge_mem_iff]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨idx, hidx⟩, rfl, h1 ▸ hu, h2 ▸ hv⟩
    · exact ⟨⟨idx, hidx⟩, rfl, h1 ▸ hv, h2 ▸ hu⟩

lemma pathIn_to_walk_exact {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) :
    ∃ w : G.adj.Walk P.first P.last, w.IsPath ∧ w.support = P.verts := by
  have hwalk : ∀ (k : ℕ) (hk : k < P.verts.length),
      ∃ w : G.adj.Walk P.first (P.verts[k]'hk), w.support = P.verts.take (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : P.verts[0]'hk = P.first := by
        rw [Path.first, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]; rfl
      have hgen : ∀ (z : ℕ) (hz : z = P.first),
          ∃ w : G.adj.Walk P.first z, w.support = [P.first] := by
        rintro _ rfl; exact ⟨.nil, rfl⟩
      obtain ⟨w, hw⟩ := hgen _ h0
      refine ⟨w, hw.trans ?_⟩
      cases hv : P.verts with
      | nil => exact absurd hv hP.1
      | cons a as => simp [Path.first, hv]
    | succ k ih =>
      intro hk
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      have hkE : k < P.edges.length := by have := hP.2.2.1; wr_omega
      obtain ⟨he_lt, _, hjoin⟩ := hP.2.2.2.2 ⟨k, hkE⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega : k < P.verts.length), List.getD_eq_getElem _ _ hk] at hjoin
      have hne : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun heq => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
      have hadj : G.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) :=
        ⟨hne, G.edge ⟨P.edges[k]'hkE, he_lt⟩, List.getElem_mem he_lt, hjoin⟩
      refine ⟨w.append (.cons hadj .nil), ?_⟩
      rw [SimpleGraph.Walk.support_append, hw, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.take_succ_eq_append_getElem hk]
  have hlen : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have hlast : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
    have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
      induction l with | nil => exact absurd rfl hl | cons a tl ih =>
        cases tl with | nil => rfl | cons b bs => exact ih (by simp)
    rw [← List.getLast_eq_getElem hP.1, hgl _ hP.1]; rfl
  obtain ⟨w, hw⟩ := hwalk (P.verts.length - 1) (by wr_omega)
  have hw' : w.support = P.verts := by
    rw [hw, show P.verts.length - 1 + 1 = P.verts.length by wr_omega, List.take_length]
  have hcast : ∀ {z : ℕ} (hz : z = P.last) (q : G.adj.Walk P.first z),
      q.support = P.verts → ∃ w' : G.adj.Walk P.first P.last, w'.IsPath ∧ w'.support = P.verts := by
    rintro _ rfl q hq
    exact ⟨q, SimpleGraph.Walk.IsPath.mk' (hq.symm ▸ hP.2.1), hq⟩
  exact hcast hlast w hw'

lemma mem_inner_iff_of_path {P : Path} (hnd : P.verts.Nodup) (hne : P.verts ≠ []) (x : ℕ) :
    x ∈ P.inner ↔ x ∈ P.verts ∧ x ≠ P.first ∧ x ≠ P.last := by
  have hlen : 0 < P.verts.length := List.length_pos_of_ne_nil hne
  have h0 : P.verts[0]'hlen = P.first := by
    rw [Path.first, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]; rfl
  have hl : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
    have hgl : ∀ l : List ℕ, (hl' : l ≠ []) → l.getLastD 0 = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl') Nat.one_pos) := by
      intro l hl'; induction l with
      | nil => exact absurd rfl hl'
      | cons a as ih => cases as with | nil => rfl | cons b bs => exact ih (by simp)
    rw [Path.last, hgl _ hne]
  constructor
  · intro hx
    unfold Path.inner at hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_dropLast, List.length_tail] at hk
    rw [List.getElem_dropLast, List.getElem_tail] at hget
    refine ⟨hget ▸ List.getElem_mem (by wr_omega), ?_, ?_⟩
    · intro hEq
      have := (List.Nodup.getElem_inj_iff hnd).mp (hget.trans (hEq.trans h0.symm))
      wr_omega
    · intro hEq
      have := (List.Nodup.getElem_inj_iff hnd).mp (hget.trans (hEq.trans hl.symm))
      wr_omega
  · rintro ⟨hx, hx1, hx2⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk0 : 0 < k := by
      by_contra h; have : k = 0 := by wr_omega
      subst this; exact hx1 h0
    have hkl : k < P.verts.length - 1 := by
      by_contra h; have : k = P.verts.length - 1 := by wr_omega
      apply hx2; simp only [this]; exact hl
    unfold Path.inner
    rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    have : k - 1 + 1 = k := by wr_omega
    simp only [this]

/-! ## Section 2: Pattern remapping for dropping off-`U_cur` apexes -/

def remapPat (ι : ℕ → ℕ) (pat : FolioApexSnapPattern) : FolioApexSnapPattern where
  tCard := pat.tCard
  edges := pat.edges
  outMask := pat.outMask.map fun mask => mask.map ι
  s := pat.s
  f := pat.f

lemma sublist_range_map_strictMono {n₁ n₂ : ℕ} {ι : ℕ → ℕ}
    (hmono : ∀ i j, i < j → j < n₁ → ι i < ι j)
    (hlt : ∀ i < n₁, ι i < n₂)
    {l : List ℕ} (hsub : l.Sublist (List.range n₁)) :
    (l.map ι).Sublist (List.range n₂) := by
  have haux : ∀ (m : ℕ) (s : List ℕ), s.Pairwise (· < ·) → (∀ x ∈ s, x < m) → s.Sublist (List.range m) := by
    intro m
    induction m with
    | zero =>
      intro s _ hall
      cases s with
      | nil => exact List.Sublist.slnil
      | cons a _ => exact absurd (hall a (by simp)) (Nat.not_lt_zero _)
    | succ m ih =>
      intro s hpw hall
      rw [List.range_succ]
      cases s using List.reverseRecOn with
      | nil => exact List.nil_sublist _
      | append_singleton s' x =>
        have hx_le : x ≤ m := Nat.lt_succ_iff.mp (hall x (by simp))
        have hpw' : s'.Pairwise (· < ·) ∧ ∀ y ∈ s', y < x := by
          rw [List.pairwise_append] at hpw
          exact ⟨hpw.1, fun y hy => hpw.2.2 y hy x (by simp)⟩
        by_cases hxm : x = m
        · subst hxm
          exact (ih s' hpw'.1 hpw'.2).append (List.Sublist.refl [x])
        · have hsub' : (s' ++ [x]).Sublist (List.range m) :=
            ih (s' ++ [x]) hpw (fun y hy => by
              rw [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy' | rfl
              · have := hpw'.2 y hy'; wr_omega
              · wr_omega)
          exact hsub'.trans (List.sublist_append_left (List.range m) [m])
  apply haux n₂ (l.map ι)
  · have hpw_l : l.Pairwise (· < ·) := List.pairwise_lt_range.sublist hsub
    rw [List.pairwise_map]
    exact hpw_l.imp_of_mem fun {a b} ha hb hab =>
      hmono a b hab (List.mem_range.mp (hsub.subset hb))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hlt x (List.mem_range.mp (hsub.subset hx))

lemma remapPat_mem_allValidSnapPatterns {M aPlusM₁ aPlusM₂ η : ℕ} {ι : ℕ → ℕ}
    (hmono : ∀ i j, i < j → j < aPlusM₁ → ι i < ι j)
    (hlt : ∀ i < aPlusM₁, ι i < aPlusM₂)
    {pat : FolioApexSnapPattern} (hmem : pat ∈ allValidSnapPatterns M aPlusM₁ η) :
    remapPat ι pat ∈ allValidSnapPatterns M aPlusM₂ η := by
  have hsub_iff : ∀ {α : Type} (s l : List α),
      s ∈ allValidSnapPatterns.subsets l ↔ s.Sublist l := by
    intro α s l
    induction l generalizing s with
    | nil =>
      simp only [allValidSnapPatterns.subsets, List.mem_singleton, List.sublist_nil]
    | cons a tl ih =>
      simp only [allValidSnapPatterns.subsets, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (h | ⟨s', hs', rfl⟩)
        · exact h.cons a
        · exact hs'.cons_cons a
      · intro h; cases h with
        | cons _ h' => exact Or.inl h'
        | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩
  have hlists_iff : ∀ {α : Type} (pool : List α) (k : ℕ) (xs : List α),
      xs ∈ allValidSnapPatterns.listsOfLen pool k ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ pool := by
    intro α pool k
    induction k with
    | zero =>
      intro xs; simp only [allValidSnapPatterns.listsOfLen, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ k ih =>
      intro xs
      simp only [allValidSnapPatterns.listsOfLen, List.mem_flatMap, List.mem_map, ih]
      constructor
      · rintro ⟨tl, ⟨htl, hall⟩, a, ha, rfl⟩
        exact ⟨by simp [htl], fun x hx => by
          rw [List.mem_cons] at hx; rcases hx with rfl | hx'; exact ha; exact hall x hx'⟩
      · rintro ⟨hlen, hall⟩
        cases xs with
        | nil => simp at hlen
        | cons a tl =>
          exact ⟨tl, ⟨by simpa using hlen, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩,
            a, hall a List.mem_cons_self, rfl⟩
  unfold allValidSnapPatterns at hmem ⊢
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hmem ⊢
  obtain ⟨tCard, htCard, s, hs, edges, hedges, outMask, houtMask, f, hf, hamb, rfl⟩ := hmem
  refine ⟨tCard, htCard, s, hs, edges, hedges, outMask.map (·.map ι), ?_, f, hf, hamb, rfl⟩
  rw [hlists_iff] at houtMask ⊢
  refine ⟨by simp [houtMask.1], fun m hm => ?_⟩
  obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
  rw [hsub_iff]
  exact sublist_range_map_strictMono hmono hlt ((hsub_iff m₀ _).mp (houtMask.2 m₀ hm₀))

lemma sat_congr_env {k : ℕ} {C : ColoredGraph k} {ψ : MSO2Formula k}
    {e1 e2 : MSO2Formula.Env}
    (h1 : ∀ v ∈ ψ.freeVars.1, e1.vEnv v = e2.vEnv v)
    (h2 : ∀ e ∈ ψ.freeVars.2.1, e1.eEnv e = e2.eEnv e)
    (h3 : e1.vsEnv = e2.vsEnv) (h4 : e1.esEnv = e2.esEnv) :
    ψ.Sat C e1 ↔ ψ.Sat C e2 := by
  induction ψ generalizing e1 e2 with
  | bot => rfl
  | vEq a' b' =>
    simp only [MSO2Formula.Sat, h1 a' (by simp [MSO2Formula.freeVars]), h1 b' (by simp [MSO2Formula.freeVars])]
  | eEq a' b' =>
    simp only [MSO2Formula.Sat, h2 a' (by simp [MSO2Formula.freeVars]), h2 b' (by simp [MSO2Formula.freeVars])]
  | inc a' b' =>
    simp only [MSO2Formula.Sat, h1 a' (by simp [MSO2Formula.freeVars]), h2 b' (by simp [MSO2Formula.freeVars])]
  | vMem a' X' =>
    simp only [MSO2Formula.Sat, h1 a' (by simp [MSO2Formula.freeVars]), h3]
  | eMem a' Y' =>
    simp only [MSO2Formula.Sat, h2 a' (by simp [MSO2Formula.freeVars]), h4]
  | col c a' =>
    simp only [MSO2Formula.Sat, h1 a' (by simp [MSO2Formula.freeVars])]
  | neg ψ ih => exact not_congr (ih h1 h2 h3 h4)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    exact and_congr
      (ih₁ (fun v h => h1 v (Finset.mem_union_left _ h)) (fun e h => h2 e (Finset.mem_union_left _ h)) h3 h4)
      (ih₂ (fun v h => h1 v (Finset.mem_union_right _ h)) (fun e h => h2 e (Finset.mem_union_right _ h)) h3 h4)
  | existsV y ψ ih =>
    exact exists_congr fun u => and_congr_right fun _ => ih
      (fun v hv' => by
        dsimp only
        by_cases hvy : v = y
        · subst hvy; simp
        · rw [Function.update_of_ne hvy, Function.update_of_ne hvy]
          exact h1 v (Finset.mem_erase.mpr ⟨hvy, hv'⟩))
      h2 h3 h4
  | existsE y ψ ih =>
    exact exists_congr fun u => and_congr_right fun _ => ih h1
      (fun e he' => by
        dsimp only
        by_cases hey : e = y
        · subst hey; simp
        · rw [Function.update_of_ne hey, Function.update_of_ne hey]
          exact h2 e (Finset.mem_erase.mpr ⟨hey, he'⟩))
      h3 h4
  | existsVS Y ψ ih =>
    exact exists_congr fun S => and_congr_right fun _ => ih h1 h2 (by simp [h3]) h4
  | existsES Y ψ ih =>
    exact exists_congr fun S => and_congr_right fun _ => ih h1 h2 h3 (by simp [h4])

lemma sat_snapRealizableForm_remapPat {a q : ℕ} {bi bj : Fin 3}
    {vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ : ℕ}
    {C : ColoredGraph (a + 1)} {env env' : MSO2Formula.Env} {ι : ℕ → ℕ} {pat : FolioApexSnapPattern}
    (hι_lt_a : ∀ idx < a, ι idx = idx)
    (hι_ge_a : ∀ idx, a ≤ idx → a ≤ ι idx)
    (hι_env : ∀ idx, a ≤ idx →
      (∀ u < pat.tCard, idx ∈ pat.outMask.getD u [] →
        env.vEnv (vApBase + (ι idx - a)) = env'.vEnv (vApBase + (idx - a))))
    (hι_v_lt : ∀ idx, a ≤ idx →
      (∀ u < pat.tCard, idx ∈ pat.outMask.getD u [] →
        vApBase + (ι idx - a) < vSnapBase ∧ vApBase + (idx - a) < vSnapBase))
    (hv_ge : ∀ v, vSnapBase ≤ v → env.vEnv v = env'.vEnv v)
    (hvs_eq : env.vsEnv = env'.vsEnv) (hes_eq : env.esEnv = env'.esEnv)
    (hv_snap_le : vSnapBase + (pat.tCard + pat.s) ≤ vScr) :
    (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
      vsPartBase vsSnapPBase vsScr esSnapBase ℓ (remapPat ι pat)).Sat C env ↔
    (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
      vsPartBase vsSnapPBase vsScr esSnapBase ℓ pat).Sat C env' := by
  have htC : (remapPat ι pat).tCard = pat.tCard := rfl
  have hsC : (remapPat ι pat).s = pat.s := rfl
  have heC : (remapPat ι pat).allEdges = pat.allEdges := rfl
  have hmC : (remapPat ι pat).outMask = pat.outMask.map fun mask => mask.map ι := rfl
  unfold snapRealizableForm
  rw [htC, hsC, heC, hmC]
  rw [sat_exVRange, sat_exVRange]
  refine exists_congr fun fV => and_congr_right fun hfV => ?_
  rw [sat_exVSRange', sat_exVSRange']
  refine exists_congr fun fVS => and_congr_right fun hfVS => ?_
  rw [sat_exESRange, sat_exESRange]
  refine exists_congr fun fES => and_congr_right fun hfES => ?_
  wr_set e1 : MSO2Formula.Env :=
    { vEnv := fun v => if h : vSnapBase ≤ v ∧ v < vSnapBase + (pat.tCard + pat.s) then fV ⟨v - vSnapBase, by wr_omega⟩ else env.vEnv v
      eEnv := env.eEnv
      vsEnv := fun v => if h : vsSnapPBase ≤ v ∧ v < vsSnapPBase + pat.allEdges.length then fVS ⟨v - vsSnapPBase, by wr_omega⟩ else env.vsEnv v
      esEnv := fun v => if h : esSnapBase ≤ v ∧ v < esSnapBase + pat.allEdges.length then fES ⟨v - esSnapBase, by wr_omega⟩ else env.esEnv v }
  wr_set e2 : MSO2Formula.Env :=
    { vEnv := fun v => if h : vSnapBase ≤ v ∧ v < vSnapBase + (pat.tCard + pat.s) then fV ⟨v - vSnapBase, by wr_omega⟩ else env'.vEnv v
      eEnv := env'.eEnv
      vsEnv := fun v => if h : vsSnapPBase ≤ v ∧ v < vsSnapPBase + pat.allEdges.length then fVS ⟨v - vsSnapPBase, by wr_omega⟩ else env'.vsEnv v
      esEnv := fun v => if h : esSnapBase ≤ v ∧ v < esSnapBase + pat.allEdges.length then fES ⟨v - esSnapBase, by wr_omega⟩ else env'.esEnv v }
  have he_vs : e1.vsEnv = e2.vsEnv := by funext v; simp [e1, e2, hvs_eq]
  have he_es : e1.esEnv = e2.esEnv := by funext v; simp [e1, e2, hes_eq]
  have he_v_ge : ∀ v, vSnapBase ≤ v → e1.vEnv v = e2.vEnv v := fun v hv => by
    dsimp only [e1, e2]; split_ifs; rfl; exact hv_ge v hv
  -- Helper: any formula whose atomic `vEq`/`vMem`/`col`/`inc` only mention vertex variables `≥ vSnapBase`
  -- (and no free edge variables) evaluates identically in `e1` and `e2`.
  have hcongr_vge : ∀ {φ : MSO2Formula (a + 1)} {ea eb : MSO2Formula.Env},
      (∀ v, vSnapBase ≤ v → ea.vEnv v = eb.vEnv v) →
      ea.vsEnv = eb.vsEnv → ea.esEnv = eb.esEnv →
      (∀ v ∈ φ.freeVars.1, vSnapBase ≤ v) → φ.freeVars.2.1 = ∅ →
      (φ.Sat C ea ↔ φ.Sat C eb) := fun hv hvs hes hfv hfe =>
    sat_congr_env (fun v hv' => hv v (hfv v hv')) (fun e he' => by rw [hfe] at he'; simp at he') hvs hes
  -- Helpers for free variables `≥ vSnapBase` and no free edge variables!
  have hge_or : ∀ {φ ψ : MSO2Formula (a + 1)},
      (∀ v ∈ φ.freeVars.1, vSnapBase ≤ v) → φ.freeVars.2.1 = ∅ →
      (∀ v ∈ ψ.freeVars.1, vSnapBase ≤ v) → ψ.freeVars.2.1 = ∅ →
      (∀ v ∈ (orForm φ ψ).freeVars.1, vSnapBase ≤ v) ∧ (orForm φ ψ).freeVars.2.1 = ∅ := by
    intro φ ψ h1 h2 h3 h4
    refine ⟨fun v hv => ?_, by simp [orForm, MSO2Formula.freeVars, h2, h4]⟩
    simp only [orForm, MSO2Formula.freeVars, Finset.mem_union] at hv
    exact hv.elim (h1 v) (h3 v)
  have hge_imp : ∀ {φ ψ : MSO2Formula (a + 1)},
      (∀ v ∈ φ.freeVars.1, vSnapBase ≤ v) → φ.freeVars.2.1 = ∅ →
      (∀ v ∈ ψ.freeVars.1, vSnapBase ≤ v) → ψ.freeVars.2.1 = ∅ →
      (∀ v ∈ (impForm φ ψ).freeVars.1, vSnapBase ≤ v) ∧ (impForm φ ψ).freeVars.2.1 = ∅ := by
    intro φ ψ h1 h2 h3 h4
    refine ⟨fun v hv => ?_, by simp [impForm, MSO2Formula.freeVars, h2, h4]⟩
    simp only [impForm, MSO2Formula.freeVars, Finset.mem_union] at hv
    exact hv.elim (h1 v) (h3 v)
  have hge_and : ∀ {φ ψ : MSO2Formula (a + 1)},
      (∀ v ∈ φ.freeVars.1, vSnapBase ≤ v) → φ.freeVars.2.1 = ∅ →
      (∀ v ∈ ψ.freeVars.1, vSnapBase ≤ v) → ψ.freeVars.2.1 = ∅ →
      (∀ v ∈ (MSO2Formula.and φ ψ).freeVars.1, vSnapBase ≤ v) ∧ (MSO2Formula.and φ ψ).freeVars.2.1 = ∅ := by
    intro φ ψ h1 h2 h3 h4
    refine ⟨fun v hv => ?_, by simp [MSO2Formula.freeVars, h2, h4]⟩
    simp only [MSO2Formula.freeVars, Finset.mem_union] at hv
    exact hv.elim (h1 v) (h3 v)
  have hge_allV : ∀ {x : ℕ} {φ : MSO2Formula (a + 1)},
      (∀ v ∈ φ.freeVars.1, v = x ∨ vSnapBase ≤ v) → φ.freeVars.2.1 = ∅ →
      (∀ v ∈ (allV x φ).freeVars.1, vSnapBase ≤ v) ∧ (allV x φ).freeVars.2.1 = ∅ := by
    intro x φ h1 h2
    refine ⟨fun v hv => ?_, by simp [allV, MSO2Formula.freeVars, h2]⟩
    simp only [allV, MSO2Formula.freeVars, Finset.mem_erase] at hv
    exact (h1 v hv.2).resolve_left hv.1
  have hge_exV : ∀ {x : ℕ} {φ : MSO2Formula (a + 1)},
      (∀ v ∈ φ.freeVars.1, v = x ∨ vSnapBase ≤ v) → φ.freeVars.2.1 = ∅ →
      (∀ v ∈ (MSO2Formula.existsV x φ).freeVars.1, vSnapBase ≤ v) ∧ (MSO2Formula.existsV x φ).freeVars.2.1 = ∅ := by
    intro x φ h1 h2
    refine ⟨fun v hv => ?_, by simp [MSO2Formula.freeVars, h2]⟩
    simp only [MSO2Formula.freeVars, Finset.mem_erase] at hv
    exact (h1 v hv.2).resolve_left hv.1
  have hge_conj : ∀ {fs : List (MSO2Formula (a + 1))},
      (∀ φ ∈ fs, (∀ v ∈ φ.freeVars.1, vSnapBase ≤ v) ∧ φ.freeVars.2.1 = ∅) →
      (∀ v ∈ (conj fs).freeVars.1, vSnapBase ≤ v) ∧ (conj fs).freeVars.2.1 = ∅ := by
    intro fs hfs
    induction fs with
    | nil => simp [conj, MSO2Formula.freeVars]
    | cons φ tl ih =>
      have h1 := hfs φ List.mem_cons_self
      have h2 := ih (fun ψ hψ => hfs ψ (List.mem_cons_of_mem _ hψ))
      exact hge_and h1.1 h1.2 h2.1 h2.2
  have hge_disj : ∀ {fs : List (MSO2Formula (a + 1))},
      (∀ φ ∈ fs, (∀ v ∈ φ.freeVars.1, vSnapBase ≤ v) ∧ φ.freeVars.2.1 = ∅) →
      (∀ v ∈ (disj fs).freeVars.1, vSnapBase ≤ v) ∧ (disj fs).freeVars.2.1 = ∅ := by
    intro fs hfs
    induction fs with
    | nil => simp [disj, MSO2Formula.freeVars]
    | cons φ tl ih =>
      have h1 := hfs φ List.mem_cons_self
      have h2 := ih (fun ψ hψ => hfs ψ (List.mem_cons_of_mem _ hψ))
      exact hge_or h1.1 h1.2 h2.1 h2.2
  have hge_vInDisk : ∀ {ℓ' v : ℕ}, vSnapBase ≤ v →
      (∀ x ∈ (vInDiskForm (numColors := a + 1) vsPartBase q bi bj ℓ' v).freeVars.1, vSnapBase ≤ x) ∧
      (vInDiskForm (numColors := a + 1) vsPartBase q bi bj ℓ' v).freeVars.2.1 = ∅ := by
    intro ℓ' v hv
    apply hge_disj; intro φ hφ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact ⟨fun x hx => by simp only [MSO2Formula.freeVars, Finset.mem_singleton] at hx; wr_omega,
      by simp [MSO2Formula.freeVars]⟩
  have hge_adj : ∀ {x y : ℕ}, vSnapBase ≤ x → vSnapBase ≤ y →
      (∀ z ∈ (adj (numColors := a + 1) x y).freeVars.1, vSnapBase ≤ z) ∧
      (adj (numColors := a + 1) x y).freeVars.2.1 = ∅ := by
    intro x y hx hy
    refine ⟨fun z hz => ?_, by simp [adj, MSO2Formula.freeVars]⟩
    simp only [adj, MSO2Formula.freeVars, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | (rfl | rfl) <;> wr_omega
  have hge_vSubsetAt : ∀ {vt A B : ℕ},
      (vSubsetAt (numColors := a + 1) vt A B).freeVars.1 = ∅ ∧
      (vSubsetAt (numColors := a + 1) vt A B).freeVars.2.1 = ∅ := by
    intro vt A B; simp [vSubsetAt, allV, impForm, MSO2Formula.freeVars]
  have hge_vDisjointAt : ∀ {vt A B : ℕ},
      (vDisjointAt (numColors := a + 1) vt A B).freeVars.1 = ∅ ∧
      (vDisjointAt (numColors := a + 1) vt A B).freeVars.2.1 = ∅ := by
    intro vt A B; simp [vDisjointAt, MSO2Formula.freeVars]
  have hge_vNonemptyAt : ∀ {vt A : ℕ},
      (vNonemptyAt (numColors := a + 1) vt A).freeVars.1 = ∅ ∧
      (vNonemptyAt (numColors := a + 1) vt A).freeVars.2.1 = ∅ := by
    intro vt A; simp [vNonemptyAt, MSO2Formula.freeVars]
  have hge_vAdjSetAt : ∀ {vt u S : ℕ}, vSnapBase ≤ u →
      (∀ x ∈ (vAdjSetAt (numColors := a + 1) vt u S).freeVars.1, vSnapBase ≤ x) ∧
      (vAdjSetAt (numColors := a + 1) vt u S).freeVars.2.1 = ∅ := by
    intro vt u S hu
    refine ⟨fun x hx => ?_, by simp [vAdjSetAt, adj, MSO2Formula.freeVars]⟩
    simp only [vAdjSetAt, adj, MSO2Formula.freeVars, Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.2 with h1 | ((h1 | h1) | (h1 | h1)) <;>
      first | exact absurd h1 hx.1 | (rw [h1]; exact hu)
  have hge_vConnectedAt : ∀ {vt₁ vt₂ vst A : ℕ},
      (vConnectedAt (numColors := a + 1) vt₁ vt₂ vst A).freeVars.1 = ∅ ∧
      (vConnectedAt (numColors := a + 1) vt₁ vt₂ vst A).freeVars.2.1 = ∅ := by
    intro vt₁ vt₂ vst A
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_,
      by simp [vConnectedAt, vNonemptyAt, vSubsetAt, allV, impForm, adj, MSO2Formula.freeVars]⟩
    simp only [vConnectedAt, vNonemptyAt, vSubsetAt, allV, impForm, adj, MSO2Formula.freeVars,
      Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  have hge_eConnectedAt : ∀ {vt₁ vt₂ vst P E : ℕ},
      (eConnectedAt (numColors := a + 1) vt₁ vt₂ vst P E).freeVars.1 = ∅ ∧
      (eConnectedAt (numColors := a + 1) vt₁ vt₂ vst P E).freeVars.2.1 = ∅ := by
    intro vt₁ vt₂ vst P E
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_,
      by simp [eConnectedAt, vNonemptyAt, vSubsetAt, eJoinsIn, allV, impForm, MSO2Formula.freeVars]⟩
    simp only [eConnectedAt, vNonemptyAt, vSubsetAt, eJoinsIn, allV, impForm, MSO2Formula.freeVars,
      Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
    tauto
  have hge_vDeg1InE : ∀ {E x : ℕ}, vSnapBase ≤ x →
      (∀ z ∈ (vDeg1InE (numColors := a + 1) E x).freeVars.1, vSnapBase ≤ z) ∧
      (vDeg1InE (numColors := a + 1) E x).freeVars.2.1 = ∅ := by
    intro E x hx
    refine ⟨fun z hz => ?_, by simp [vDeg1InE, MSO2Formula.freeVars]; decide⟩
    simp [vDeg1InE, MSO2Formula.freeVars] at hz
    rw [hz]; exact hx
  have hge_vDeg2InE : ∀ {E x : ℕ}, vSnapBase ≤ x →
      (∀ z ∈ (vDeg2InE (numColors := a + 1) E x).freeVars.1, vSnapBase ≤ z) ∧
      (vDeg2InE (numColors := a + 1) E x).freeVars.2.1 = ∅ := by
    intro E x hx
    refine ⟨fun z hz => ?_, by simp [vDeg2InE, MSO2Formula.freeVars]; decide⟩
    simp [vDeg2InE, MSO2Formula.freeVars] at hz
    rw [hz]; exact hx
  have hge_vInDiskExt : ∀ {vt₁ vt₂ vst₀ vst₁ ℓ' v : ℕ},
      vSnapBase ≤ vt₁ → vSnapBase ≤ vt₂ → vSnapBase ≤ v →
      (∀ x ∈ (vInDiskExtForm (numColors := a + 1) vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase q bi bj ℓ' v).freeVars.1, vSnapBase ≤ x) ∧
      (vInDiskExtForm (numColors := a + 1) vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase q bi bj ℓ' v).freeVars.2.1 = ∅ := by
    intro vt₁ vt₂ vst₀ vst₁ ℓ' v h1 h2 hv
    unfold vInDiskExtForm
    have hadj12 := hge_adj h1 h2
    have hvas := hge_vAdjSetAt (vt := vt₂) (S := vst₀) h1
    have hdisk1 := hge_vInDisk (ℓ' := ℓ') h1
    apply hge_or (hge_vInDisk hv).1 (hge_vInDisk hv).2
    · intro x hx
      simp only [allV, impForm, MSO2Formula.freeVars, (hge_vSubsetAt (vt := vt₁)).1,
        (hge_vDisjointAt (vt := vt₁)).1, (hge_vConnectedAt (vt₁ := vt₁)).1,
        Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty,
        false_or] at hx
      rcases hx with rfl | rfl | rfl | ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact hv
      · exact hv
      · exact hv
      · rcases hx3 with rfl | rfl | rfl | rfl | ha
        · exact absurd rfl hx1
        · exact absurd rfl hx2
        · exact absurd rfl hx2
        · exact absurd rfl hx2
        · exact hadj12.1 x ha
      · rcases hx2 with rfl | ha
        · exact absurd rfl hx1
        · exact hvas.1 x ha
      · rcases hx2 with (rfl | ha) | hd
        · exact absurd rfl hx1
        · exact hvas.1 x ha
        · exact hdisk1.1 x hd
    · simp [allV, impForm, MSO2Formula.freeVars, (hge_vSubsetAt (vt := vt₁)).2,
        (hge_vDisjointAt (vt := vt₁)).2, (hge_vConnectedAt (vt₁ := vt₁)).2,
        hadj12.2, hvas.2, hdisk1.2]
  have hge_simplePath : ∀ {vt₁ vt₂ vst P E u v : ℕ},
      vSnapBase ≤ vt₁ → vSnapBase ≤ vt₂ → vSnapBase ≤ u → vSnapBase ≤ v →
      (∀ x ∈ (simplePathForm (numColors := a + 1) vt₁ vt₂ vst P E u v).freeVars.1, vSnapBase ≤ x) ∧
      (simplePathForm (numColors := a + 1) vt₁ vt₂ vst P E u v).freeVars.2.1 = ∅ := by
    intro vt₁ vt₂ vst P E u v h1 h2 hu hv
    unfold simplePathForm
    have hec := hge_eConnectedAt (vt₁ := vt₁) (vt₂ := vt₂) (vst := vst) (P := P) (E := E)
    have hd1u := hge_vDeg1InE (E := E) hu
    have hd1v := hge_vDeg1InE (E := E) hv
    have hd2 := hge_vDeg2InE (E := E) h1
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [allV, impForm, MSO2Formula.freeVars, hec.1, Finset.mem_union, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton, Finset.empty_union, Finset.union_empty] at hx
      rcases hx with (rfl | rfl) | rfl | rfl | hx1 | hx2 | hx3
      · exact hu
      · exact hv
      · exact hu
      · exact hv
      · exact hd1u.1 x hx1
      · exact hd1v.1 x hx2
      · rcases hx3.2 with (hx4 | (rfl | rfl) | (rfl | rfl)) | hx5
        · exact absurd hx4 hx3.1
        · exact absurd rfl hx3.1
        · exact hu
        · exact absurd rfl hx3.1
        · exact hv
        · exact hd2.1 x hx5
    · simp [allV, impForm, MSO2Formula.freeVars, hec.2, hd1u.2, hd1v.2, hd2.2]
  -- Now compare the 6 conjuncts!
  simp only [MSO2Formula.Sat]
  -- 1. distinctPhi
  have h1 : (conj ((List.range (pat.tCard + pat.s)).flatMap fun i =>
      (List.range (pat.tCard + pat.s - (i + 1))).map fun d =>
        .neg (.vEq (vSnapBase + i) (vSnapBase + (i + 1 + d))))).Sat C e1 ↔
    (conj ((List.range (pat.tCard + pat.s)).flatMap fun i =>
      (List.range (pat.tCard + pat.s - (i + 1))).map fun d =>
        .neg (.vEq (vSnapBase + i) (vSnapBase + (i + 1 + d))))).Sat C e2 := by
    have hge : (∀ x ∈ (conj ((List.range (pat.tCard + pat.s)).flatMap fun i =>
        (List.range (pat.tCard + pat.s - (i + 1))).map fun d =>
          .neg (.vEq (vSnapBase + i) (vSnapBase + (i + 1 + d)))) : MSO2Formula (a + 1)).freeVars.1, vSnapBase ≤ x) ∧
        (conj ((List.range (pat.tCard + pat.s)).flatMap fun i =>
        (List.range (pat.tCard + pat.s - (i + 1))).map fun d =>
          .neg (.vEq (vSnapBase + i) (vSnapBase + (i + 1 + d)))) : MSO2Formula (a + 1)).freeVars.2.1 = ∅ :=
      hge_conj fun φ hφ => by
        obtain ⟨i, _, hφ'⟩ := List.mem_flatMap.mp hφ
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hφ'
        exact ⟨fun x hx => by
          simp only [MSO2Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> wr_omega, by simp [MSO2Formula.freeVars]⟩
    exact hcongr_vge he_v_ge he_vs he_es hge.1 hge.2
  -- 2. oldClauses
  have h2 : (conj ((List.range pat.tCard).map fun u =>
      .and (vInDiskExtForm vScr (vScr + 1) vsScr (vsScr + 1) vsComp vsZ vsPartBase q bi bj (ℓ - 1) (vSnapBase + u))
        (conj (((pat.outMask.map fun mask => mask.map ι).getD u []).map fun idx =>
          vAdjApexForm a vScr vApBase idx (vSnapBase + u))))).Sat C e1 ↔
    (conj ((List.range pat.tCard).map fun u =>
      .and (vInDiskExtForm vScr (vScr + 1) vsScr (vsScr + 1) vsComp vsZ vsPartBase q bi bj (ℓ - 1) (vSnapBase + u))
        (conj ((pat.outMask.getD u []).map fun idx =>
          vAdjApexForm a vScr vApBase idx (vSnapBase + u))))).Sat C e2 := by
    simp only [sat_conj', List.mem_map, List.mem_range]
    have hdisk : ∀ u < pat.tCard,
        (vInDiskExtForm vScr (vScr + 1) vsScr (vsScr + 1) vsComp vsZ vsPartBase q bi bj (ℓ - 1) (vSnapBase + u)).Sat C e1 ↔
        (vInDiskExtForm vScr (vScr + 1) vsScr (vsScr + 1) vsComp vsZ vsPartBase q bi bj (ℓ - 1) (vSnapBase + u)).Sat C e2 := by
      intro u hu
      have hge := hge_vInDiskExt (vt₁ := vScr) (vt₂ := vScr + 1) (vst₀ := vsScr) (vst₁ := vsScr + 1)
        (ℓ' := ℓ - 1) (v := vSnapBase + u) (by wr_omega) (by wr_omega) (by wr_omega)
      exact hcongr_vge he_v_ge he_vs he_es hge.1 hge.2
    have hmap_getD : ∀ u, (pat.outMask.map fun mask => mask.map ι).getD u [] = (pat.outMask.getD u []).map ι := by
      intro u
      by_cases hu : u < pat.outMask.length
      · rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getD_eq_getElem _ _ hu]
      · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]; rfl
    have hadj_ap : ∀ u < pat.tCard, ∀ idx ∈ pat.outMask.getD u [],
        (vAdjApexForm a vScr vApBase (ι idx) (vSnapBase + u)).Sat C e1 ↔
        (vAdjApexForm a vScr vApBase idx (vSnapBase + u)).Sat C e2 := by
      intro u hu idx hidx
      unfold vAdjApexForm
      by_cases hlt : idx < a
      · have hι : ι idx = idx := hι_lt_a idx hlt
        simp only [hι, hlt, ↓reduceDIte, MSO2Formula.Sat, sat_adj', Function.update_self,
          Function.update_of_ne (show vSnapBase + u ≠ vScr by wr_omega)]
        simp only [he_v_ge (vSnapBase + u) (by wr_omega)]
      · have hge : a ≤ idx := by wr_omega
        have hι_ge : a ≤ ι idx := hι_ge_a idx hge
        have hnot1 : ¬ ι idx < a := by wr_omega
        have hnot2 : ¬ idx < a := hlt
        simp only [hnot1, hnot2, ↓reduceDIte, sat_adj']
        have hlt_v := hι_v_lt idx hge u hu hidx
        have he1_ap : e1.vEnv (vApBase + (ι idx - a)) = env.vEnv (vApBase + (ι idx - a)) := by
          dsimp only [e1]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]
        have he2_ap : e2.vEnv (vApBase + (idx - a)) = env'.vEnv (vApBase + (idx - a)) := by
          dsimp only [e2]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]
        rw [he1_ap, he2_ap, hι_env idx hge u hu hidx, he_v_ge (vSnapBase + u) (by wr_omega)]
    constructor
    · rintro h _ ⟨u, hu, rfl⟩
      obtain ⟨hd, ha_c⟩ := h _ ⟨u, hu, rfl⟩
      refine ⟨(hdisk u hu).mp hd, ?_⟩
      rw [sat_conj'] at ha_c ⊢
      intro φ hφ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hφ
      have h1' := ha_c _ (List.mem_map.mpr ⟨ι idx, by rw [hmap_getD]; exact List.mem_map_of_mem hidx, rfl⟩)
      exact (hadj_ap u hu idx hidx).mp h1'
    · rintro h _ ⟨u, hu, rfl⟩
      obtain ⟨hd, ha_c⟩ := h _ ⟨u, hu, rfl⟩
      refine ⟨(hdisk u hu).mpr hd, ?_⟩
      rw [sat_conj'] at ha_c ⊢
      intro φ hφ
      obtain ⟨idx', hidx', rfl⟩ := List.mem_map.mp hφ
      rw [hmap_getD] at hidx'
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hidx'
      exact (hadj_ap u hu idx hidx).mpr (ha_c _ (List.mem_map.mpr ⟨idx, hidx, rfl⟩))
  -- 3. newInLR
  have h3 : (conj ((List.range pat.s).map fun c =>
      disj ((wsFrameLRCells vsPartBase q bi bj ℓ).map fun entry => .vMem (vSnapBase + pat.tCard + c) entry.2.2))).Sat C e1 ↔
    (conj ((List.range pat.s).map fun c =>
      disj ((wsFrameLRCells vsPartBase q bi bj ℓ).map fun entry => .vMem (vSnapBase + pat.tCard + c) entry.2.2))).Sat C e2 := by
    have hge : (∀ x ∈ (conj ((List.range pat.s).map fun c =>
        disj ((wsFrameLRCells vsPartBase q bi bj ℓ).map fun entry => .vMem (vSnapBase + pat.tCard + c) entry.2.2)) : MSO2Formula (a + 1)).freeVars.1, vSnapBase ≤ x) ∧
        (conj ((List.range pat.s).map fun c =>
        disj ((wsFrameLRCells vsPartBase q bi bj ℓ).map fun entry => .vMem (vSnapBase + pat.tCard + c) entry.2.2)) : MSO2Formula (a + 1)).freeVars.2.1 = ∅ :=
      hge_conj fun φ hφ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
        exact hge_disj fun ψ hψ => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ
          exact ⟨fun x hx => by simp only [MSO2Formula.freeVars, Finset.mem_singleton] at hx; wr_omega,
            by simp [MSO2Formula.freeVars]⟩
    exact hcongr_vge he_v_ge he_vs he_es hge.1 hge.2
  -- 4. newOrdered
  have h4 : (conj ((List.range pat.s).flatMap fun c₁ =>
      (List.range (pat.s - (c₁ + 1))).map fun d =>
        conj ((List.range (wsFrameLRCells vsPartBase q bi bj ℓ).length).flatMap fun k₁ =>
          (List.range (k₁ + 1)).map fun k₂ =>
            .neg (.and (.vMem (vSnapBase + pat.tCard + c₁) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₁ (0, 0, 0)).2.2)
                       (.vMem (vSnapBase + pat.tCard + (c₁ + 1 + d)) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₂ (0, 0, 0)).2.2))))).Sat C e1 ↔
    (conj ((List.range pat.s).flatMap fun c₁ =>
      (List.range (pat.s - (c₁ + 1))).map fun d =>
        conj ((List.range (wsFrameLRCells vsPartBase q bi bj ℓ).length).flatMap fun k₁ =>
          (List.range (k₁ + 1)).map fun k₂ =>
            .neg (.and (.vMem (vSnapBase + pat.tCard + c₁) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₁ (0, 0, 0)).2.2)
                       (.vMem (vSnapBase + pat.tCard + (c₁ + 1 + d)) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₂ (0, 0, 0)).2.2))))).Sat C e2 := by
    have hge : (∀ x ∈ (conj ((List.range pat.s).flatMap fun c₁ =>
        (List.range (pat.s - (c₁ + 1))).map fun d =>
          conj ((List.range (wsFrameLRCells vsPartBase q bi bj ℓ).length).flatMap fun k₁ =>
            (List.range (k₁ + 1)).map fun k₂ =>
              .neg (.and (.vMem (vSnapBase + pat.tCard + c₁) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₁ (0, 0, 0)).2.2)
                         (.vMem (vSnapBase + pat.tCard + (c₁ + 1 + d)) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₂ (0, 0, 0)).2.2)))) : MSO2Formula (a + 1)).freeVars.1, vSnapBase ≤ x) ∧
        (conj ((List.range pat.s).flatMap fun c₁ =>
        (List.range (pat.s - (c₁ + 1))).map fun d =>
          conj ((List.range (wsFrameLRCells vsPartBase q bi bj ℓ).length).flatMap fun k₁ =>
            (List.range (k₁ + 1)).map fun k₂ =>
              .neg (.and (.vMem (vSnapBase + pat.tCard + c₁) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₁ (0, 0, 0)).2.2)
                         (.vMem (vSnapBase + pat.tCard + (c₁ + 1 + d)) ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₂ (0, 0, 0)).2.2)))) : MSO2Formula (a + 1)).freeVars.2.1 = ∅ :=
      hge_conj fun φ hφ => by
        obtain ⟨c₁, _, hφ'⟩ := List.mem_flatMap.mp hφ
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hφ'
        exact hge_conj fun ψ hψ => by
          obtain ⟨k₁, _, hψ'⟩ := List.mem_flatMap.mp hψ
          obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp hψ'
          exact ⟨fun x hx => by
            simp only [MSO2Formula.freeVars, Finset.mem_union, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> wr_omega,
            by simp [MSO2Formula.freeVars]⟩
    exact hcongr_vge he_v_ge he_vs he_es hge.1 hge.2
  -- 5. pathClauses
  let fPath : MSO2Formula (a + 1) := conj ((List.range pat.allEdges.length).map fun k =>
      let e := pat.allEdges.getD k (0, 0)
      .and (simplePathForm vScr (vScr + 1) vsScr (vsSnapPBase + k) (esSnapBase + k) (vSnapBase + e.1) (vSnapBase + e.2))
        (.and (allV vScr (impForm (.vMem vScr (vsSnapPBase + k))
            (vInDiskExtForm (vScr + 1) (vScr + 2) vsScr (vsScr + 1) vsComp vsZ vsPartBase q bi bj ℓ vScr)))
          (.and (conj ((List.range (pat.tCard + pat.s)).filterMap fun w =>
              if w ≠ e.1 && w ≠ e.2 then some (.neg (.vMem (vSnapBase + w) (vsSnapPBase + k))) else none))
            (allV vScr (impForm (.and (.vMem vScr (vsSnapPBase + k))
              (.and (.neg (.vEq vScr (vSnapBase + e.1))) (.and (.neg (.vEq vScr (vSnapBase + e.2))) (.vMem vScr vsD))))
              (vInDiskForm vsPartBase q bi bj (ℓ - 1) vScr))))))
  have h5_ge : (∀ x ∈ fPath.freeVars.1, vSnapBase ≤ x) ∧ fPath.freeVars.2.1 = ∅ := by
    apply hge_conj; intro φ hφ
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
    wr_set e := pat.allEdges.getD k (0, 0)
    have hp := hge_simplePath (vt₁ := vScr) (vt₂ := vScr + 1) (vst := vsScr)
      (P := vsSnapPBase + k) (E := esSnapBase + k) (u := vSnapBase + e.1) (v := vSnapBase + e.2)
      (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    have hvext := hge_vInDiskExt (vt₁ := vScr + 1) (vt₂ := vScr + 2) (vst₀ := vsScr) (vst₁ := vsScr + 1)
      (ℓ' := ℓ) (v := vScr) (by wr_omega) (by wr_omega) (by wr_omega)
    have hi1 := hge_imp (φ := .vMem vScr (vsSnapPBase + k))
      (fun x hx => by simp only [MSO2Formula.freeVars, Finset.mem_singleton] at hx; wr_omega)
      (by simp [MSO2Formula.freeVars]) hvext.1 hvext.2
    have hd1 := hge_allV (x := vScr) (fun v hv => Or.inr (hi1.1 v hv)) hi1.2
    have hbr := hge_conj (fs := (List.range (pat.tCard + pat.s)).filterMap fun w =>
        if w ≠ e.1 && w ≠ e.2 then some (.neg (.vMem (vSnapBase + w) (vsSnapPBase + k))) else none) fun ψ hψ => by
      obtain ⟨w, _, hEq⟩ := List.mem_filterMap.mp hψ
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hEq
      obtain ⟨_, rfl⟩ := hEq
      exact ⟨fun x hx => by simp only [MSO2Formula.freeVars, Finset.mem_singleton] at hx; wr_omega,
        by simp [MSO2Formula.freeVars]⟩
    have hi2 := hge_imp (φ := .and (.vMem vScr (vsSnapPBase + k))
        (.and (.neg (.vEq vScr (vSnapBase + e.1))) (.and (.neg (.vEq vScr (vSnapBase + e.2))) (.vMem vScr vsD))))
      (fun x hx => by
        simp only [MSO2Formula.freeVars, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | (rfl | rfl) | (rfl | rfl) | rfl <;> wr_omega)
      (by simp [MSO2Formula.freeVars])
      (hge_vInDisk (ℓ' := ℓ - 1) (v := vScr) (by wr_omega)).1
      (hge_vInDisk (ℓ' := ℓ - 1) (v := vScr) (by wr_omega)).2
    have hd2 := hge_allV (x := vScr) (fun v hv => Or.inr (hi2.1 v hv)) hi2.2
    refine ⟨fun x hx => ?_, by simp only [MSO2Formula.freeVars, hp.2, hd1.2, hbr.2, hd2.2, Finset.union_empty]⟩
    simp only [MSO2Formula.freeVars, Finset.mem_union] at hx
    rcases hx with hx1 | hx2 | hx3 | hx4
    · exact hp.1 x hx1
    · exact hd1.1 x hx2
    · exact hbr.1 x hx3
    · exact hd2.1 x hx4
  have h5 : fPath.Sat C e1 ↔ fPath.Sat C e2 := hcongr_vge he_v_ge he_vs he_es h5_ge.1 h5_ge.2
  -- 6. pathDisj
  let fPDisj : MSO2Formula (a + 1) := conj ((List.range pat.allEdges.length).flatMap fun k₁ =>
      let e₁ := pat.allEdges.getD k₁ (0, 0)
      (List.range (pat.allEdges.length - (k₁ + 1))).map fun d =>
        let k₂ := k₁ + 1 + d
        let e₂ := pat.allEdges.getD k₂ (0, 0)
        .neg (.existsV vScr (.and (.vMem vScr (vsSnapPBase + k₁))
          (.and (.vMem vScr (vsSnapPBase + k₂))
            (.and (.neg (.vEq vScr (vSnapBase + e₁.1)))
              (.and (.neg (.vEq vScr (vSnapBase + e₁.2)))
                (.and (.neg (.vEq vScr (vSnapBase + e₂.1)))
                  (.neg (.vEq vScr (vSnapBase + e₂.2))))))))))
  have h6_ge : (∀ x ∈ fPDisj.freeVars.1, vSnapBase ≤ x) ∧ fPDisj.freeVars.2.1 = ∅ := by
    apply hge_conj; intro φ hφ
    obtain ⟨k₁, _, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hφ'
    exact hge_exV (x := vScr) (fun x hx => Or.inr (by
      simp only [MSO2Formula.freeVars, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> wr_omega))
      (by simp [MSO2Formula.freeVars])
  have h6 : fPDisj.Sat C e1 ↔ fPDisj.Sat C e2 := hcongr_vge he_v_ge he_vs he_es h6_ge.1 h6_ge.2
  exact and_congr h1 (and_congr h2 (and_congr h3 (and_congr h4 (and_congr h5 h6))))

/-! ## Section 3: Soundness of `irrelevantSiteFormula` -/

lemma one_le_flpszQ_d4 (p a d : ℕ) : 1 ≤ folioApexQ p a d := by
  unfold folioApexQ
  have h1 : 1 ≤ FlpszInstance.flpszLambda GraphMinor.GM22.hBound (folioApexDeltaStar a d) (folioApexT p a) :=
    le_trans (by decide : 1 ≤ 3) (le_trans (Nat.le_add_left 3 _) (le_max_right _ _))
  have h2 : 1 ≤ FlpszInstance.flpszMu (folioApexDeltaStar a d) (folioApexT p a) := Nat.le_add_left 1 _
  exact le_trans (Nat.mul_pos h1 h2) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

lemma two_le_flpszLambda_d4 (p a d : ℕ) :
    2 ≤ FlpszInstance.flpszLambda GraphMinor.GM22.hBound (folioApexDeltaStar a d) (folioApexT p a) :=
  le_trans (by decide : 2 ≤ 3) (le_trans (Nat.le_add_left 3 _) (le_max_right _ _))

lemma one_le_flpszMu_d4 (p a d : ℕ) :
    1 ≤ FlpszInstance.flpszMu (folioApexDeltaStar a d) (folioApexT p a) :=
  Nat.le_add_left 1 _

lemma sat_eq_env {k : ℕ} {C : ColoredGraph k} {φ : MSO2Formula k} {e₁ e₂ : MSO2Formula.Env}
    (h : φ.Sat C e₁) (he : e₁ = e₂) : φ.Sat C e₂ := he ▸ h

lemma sat_eq_env_symm {k : ℕ} {C : ColoredGraph k} {φ : MSO2Formula k} {e₁ e₂ : MSO2Formula.Env}
    (h : φ.Sat C e₂) (he : e₁ = e₂) : φ.Sat C e₁ := he.symm ▸ h

lemma env_eq_of_fields {e₁ e₂ : MSO2Formula.Env}
    (h1 : e₁.vEnv = e₂.vEnv) (h2 : e₁.eEnv = e₂.eEnv)
    (h3 : e₁.vsEnv = e₂.vsEnv) (h4 : e₁.esEnv = e₂.esEnv) : e₁ = e₂ := by
  cases e₁; cases e₂; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

lemma vsEnv_eq_chain {A B C D E F G H : Finset ℕ} (v : ℕ) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
        (fun _ : ℕ => (∅ : Finset ℕ)) 0 A) 1 B) 2 C) 3 D) 4 E) 5 F) 6 G) 7 H v =
    (if v = 7 then H else if v = 6 then G else if v = 5 then F else if v = 4 then E
     else if v = 3 then D else if v = 2 then C else if v = 1 then B else if v = 0 then A else ∅) := by
  by_cases h7 : v = 7; · subst h7; simp
  by_cases h6 : v = 6; · subst h6; simp
  by_cases h5 : v = 5; · subst h5; simp
  by_cases h4 : v = 4; · subst h4; simp
  by_cases h3 : v = 3; · subst h3; simp
  by_cases h2 : v = 2; · subst h2; simp
  by_cases h1 : v = 1; · subst h1; simp
  by_cases h0 : v = 0; · subst h0; simp
  simp [Function.update_of_ne, h7, h6, h5, h4, h3, h2, h1, h0]

lemma isRedundantStamp_cast {I : FlpszInstance} {q₁ q₂ lam η μ s : ℕ}
    (hq : q₁ = q₂) (W : Workspace I.D.plane (2 * q₁))
    (h : I.IsRedundantStamp ((congrArg (2 * ·) hq) ▸ W) lam η μ s) :
    I.IsRedundantStamp W lam η μ s := by
  subst hq; exact h

lemma path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases h : P.verts with
  | nil => exact absurd h hne
  | cons a as => simp [Path.first, h]

lemma path_last_mem {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  cases h : P.verts with
  | nil => exact absurd h hne
  | cons a as =>
    have hmem : ∀ (x : ℕ) (xs : List ℕ), (x :: xs).getLastD 0 ∈ x :: xs := by
      intro x xs; induction xs generalizing x with
      | nil => simp
      | cons b bs ih => exact List.mem_cons_of_mem _ (ih b)
    simpa [Path.last, h] using hmem a as

def folioApexEnvInner (z mA kApex nv ne N : ℕ)
    (fAp : Fin mA → ℕ) (fWall : Fin nv → ℕ)
    (SA SPer SCompInt SComp SZ SMarks SD SB : Finset ℕ)
    (fWallP : Fin ne → Finset ℕ) (fWallE : Fin ne → Finset (Sym2 ℕ))
    (fPart : Fin (N * N) → Finset ℕ) : MSO2Formula.Env :=
  { vEnv := fun v =>
      if h1 : 1 + kApex ≤ v ∧ v < 1 + kApex + nv then fWall ⟨v - (1 + kApex), by wr_omega⟩
      else if h2 : 1 ≤ v ∧ v < 1 + mA then fAp ⟨v - 1, by wr_omega⟩
      else z
    eEnv := fun _ => s(0, 0)
    vsEnv := fun v =>
      if h1 : 8 + ne ≤ v ∧ v < 8 + ne + N * N then fPart ⟨v - (8 + ne), by wr_omega⟩
      else if h2 : 8 ≤ v ∧ v < 8 + ne then fWallP ⟨v - 8, by wr_omega⟩
      else if v = 7 then SB
      else if v = 6 then SD
      else if v = 5 then SMarks
      else if v = 4 then SZ
      else if v = 3 then SComp
      else if v = 2 then SCompInt
      else if v = 1 then SPer
      else if v = 0 then SA
      else ∅
    esEnv := fun v =>
      if h1 : 0 ≤ v ∧ v < 0 + ne then fWallE ⟨v - 0, by wr_omega⟩
      else ∅ }

lemma folioApexEnvInner_v0 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vEnv 0 = z := by
  simp [folioApexEnvInner]

lemma folioApexEnvInner_vAp {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart}
    (hmA : mA ≤ kApex) (i : Fin mA) :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vEnv (1 + i.1) = fAp i := by
  have := i.2; dsimp only [folioApexEnvInner]
  rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)), dite_eq_left_of_eq_true (eq_true (by wr_omega))]
  exact congrArg fAp (Fin.ext (Nat.add_sub_cancel_left 1 i.1))

lemma folioApexEnvInner_vWall {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart}
    (i : Fin nv) :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vEnv (1 + kApex + i.1) = fWall i := by
  have := i.2; dsimp only [folioApexEnvInner]
  rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
  exact congrArg fWall (Fin.ext (Nat.add_sub_cancel_left (1 + kApex) i.1))

lemma folioApexEnvInner_vs0 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 0 = SA := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vs1 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 1 = SPer := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vs2 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 2 = SCompInt := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vs3 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 3 = SComp := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vs4 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 4 = SZ := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vs5 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 5 = SMarks := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vs6 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 6 = SD := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vs7 {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart} :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv 7 = SB := by
  dsimp only [folioApexEnvInner]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)),
    dite_eq_right_of_eq_false (eq_false (by wr_omega))]; simp

lemma folioApexEnvInner_vsWallP {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart}
    (k : Fin ne) :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv (8 + k.1) = fWallP k := by
  have := k.2; dsimp only [folioApexEnvInner]
  rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)), dite_eq_left_of_eq_true (eq_true (by wr_omega))]
  exact congrArg fWallP (Fin.ext (Nat.add_sub_cancel_left 8 k.1))

lemma folioApexEnvInner_vsPart {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart}
    (idx : Fin (N * N)) :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).vsEnv (8 + ne + idx.1) = fPart idx := by
  have := idx.2; dsimp only [folioApexEnvInner]
  rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
  exact congrArg fPart (Fin.ext (Nat.add_sub_cancel_left (8 + ne) idx.1))

lemma folioApexEnvInner_esWall {z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart}
    (k : Fin ne) :
    (folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart).esEnv (0 + k.1) = fWallE k := by
  have := k.2; dsimp only [folioApexEnvInner]
  rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
  exact congrArg fWallE (Fin.ext (Nat.add_sub_cancel_left 0 k.1))

end FolioApexMso

end MinorDecomp

end
