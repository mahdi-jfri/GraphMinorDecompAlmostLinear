module

public import MinorDecomp.Torso.MapCompressPrimitives
public import WordRAM.Std.Array
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pass-level components for linear-time `BaseMap` compression (`MapCompressPass`)

This file builds the shared pass-level procedures and pure mathematical inductions used by both
Pass 1 (primal contraction of non-real spanning forest) and Pass 2 (dual deletion of non-real
spanning forest) in `MapCompressAlgo.lean`:

## Pure mathematical foundations
1. `conEdge_isOrientable_iff` and `delEdge_appearsAround_merged_any` (handling the monogon face
   edge case when deleting an edge incident to a 1-gon face).
2. `sameOrb_vertex_iff`, `sameOrb_face_iff` bridging `SameOrb` (`MapCompressPrimitives`) to
   `Map.SameVertex` and `Map.SameFace`.
3. `ForestData` and `applyForestState`: pure functional specification of the spanning-forest
   contraction / deletion loop.
4. `pass1_forest_ind` and `pass2_forest_ind`: inductive correctness proofs for Pass 1 and Pass 2
   on arbitrary closed surfaces, establishing `LiveGeom`, `BaseMap.IsValid`, `eulerChar`,
   `IsOrientable`, `IsNode`, `BaseAdj`, `AppearsAround` + distinctness of marked faces, and the
   vertex / face completeness hypotheses of `compressed_F_le`.

## Verified Word-RAM procedures
1. `mapLabelOrbits`: labels every flag with a canonical representative of its `(tA, tB)`-orbit.
2. `mapSeedPrimal`: seeds the Pass-1 BFS queue with all labeled vertices (or flag `0` if none).
3. `mapSeedDual`: seeds the Pass-2 BFS queue with all marked faces and real-incident faces (or
   flag `0` if none).
4. `mapBfsForest`: generic multi-source BFS spanning forest of non-real edges recording
   `(eList[k], orbLo[k], orbHi[k])`.
5. `mapApplyForest`: applies `mapSpliceEdge` + `mapFillSlice` along the forest while `4 < alive`.
6. `mapRemapFaces`: remaps the `b` marked face flags through `faceId` / `curFace` and `newIdx`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## 1. Pure map-operation helpers -/

lemma getD_ofFn {n : ℕ} (f : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]

private lemma nodeMap_lab_eq_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b := by
  rw [Map.sameVertex_iff_eqvGen] at h
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm

private lemma getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := List.getD_eq_getElem l 0 hi

private lemma getD_set_self' {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [getD_eq_getElem' (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne' {l : List ℕ} {i j v : ℕ} (hne : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [getD_eq_getElem' (by simp [hj]), getD_eq_getElem' hj, List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- Contracting a non-loop edge preserves orientability on any closed surface. -/
theorem conEdge_isOrientable_iff {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x)) :
    (M.contractEdge x).IsOrientable ↔ M.IsOrientable := by
  have hdual_M : M.dual.IsClosed := Map.dual_isClosed_iff.mpr hM
  have hdual_E2 : 2 ≤ Nat.card (Quot M.dual.eStep) := by
    have : Nat.card (Quot M.dual.eStep) = Nat.card (Quot M.eStep) :=
      card_quot_eq_of_cls (Quot.mk M.eStep) Quot.exists_rep
        (fun _ _ h => Map.dual_sameEdge_iff.mp (Quot.sound h))
        (fun _ _ h => Map.sameEdge_iff_eqvGen.mp (Map.dual_sameEdge_iff.mpr h))
    wr_omega
  have hdual_nf : ¬ M.dual.SameFace x (M.dual.t2 x) := fun h => hnl (Map.dual_sameFace_iff.mp h)
  obtain ⟨_, _, _, _, _, hor⟩ := Map.deleteEdge_of_not_sameFace hdual_M x hdual_E2 hdual_nf
  calc (M.contractEdge x).IsOrientable
      ↔ (M.dual.deleteEdge x).IsOrientable := Map.dual_isOrientable_iff
    _ ↔ M.dual.IsOrientable := hor
    _ ↔ M.IsOrientable := Map.dual_isOrientable_iff

/-- Deleting an edge between two distinct faces leaves at least one surviving flag in the merged
face (even if one of the two faces is a 1-gon). -/
theorem delEdge_merged_face_survives {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x)) :
    ∃ z : Fin (M.deleteEdge x).F,
      M.SameFace x (M.deleteEdgeEquiv x z).1 ∨ M.SameFace (M.t2 x) (M.deleteEdgeEquiv x z).1 := by
  by_contra hall
  push Not at hall
  have hcl : ∀ a b : Fin M.F, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
    rintro a _ (rfl | rfl | rfl)
    · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
    · constructor
      · intro ha
        by_contra hnb
        let z : Fin (M.deleteEdge x).F := (M.deleteEdgeEquiv x).symm ⟨M.t1 a, hnb⟩
        have hz : (M.deleteEdgeEquiv x z).1 = M.t1 a := by simp [z]
        have hsf : M.SameFace a (M.t1 a) := M.sameFace_t1 a
        rcases (M.sameEdge_iff hM).mp ha with rfl | rfl | rfl | rfl
        · exact (hall z).1 (hz ▸ hsf)
        · exact (hall z).1 ((M.sameFace_t0 x).trans (hz ▸ hsf))
        · exact (hall z).2 (hz ▸ hsf)
        · exact (hall z).2 ((M.sameFace_t0 (M.t2 x)).trans (hz ▸ hsf))
      · intro hb
        by_contra hna
        let z : Fin (M.deleteEdge x).F := (M.deleteEdgeEquiv x).symm ⟨a, hna⟩
        have hz : (M.deleteEdgeEquiv x z).1 = a := by simp [z]
        have hsf : M.SameFace (M.t1 a) a := (M.sameFace_t1 a).symm
        rcases (M.sameEdge_iff hM).mp hb with h | h | h | h
        · exact (hall z).1 (hz ▸ (h ▸ hsf))
        · exact (hall z).1 ((M.sameFace_t0 x).trans (hz ▸ (h ▸ hsf)))
        · exact (hall z).2 (hz ▸ (h ▸ hsf))
        · exact (hall z).2 ((M.sameFace_t0 (M.t2 x)).trans (hz ▸ (h ▸ hsf)))
    · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
  classical
  have hall_se : ∀ w : Fin M.F, M.SameEdge x w := fun w => by
    have h := eqvGen_cls_eq (fun u => decide (M.SameEdge x u))
      (fun a b hab => by simp [hcl a b hab]) (hM.connected x w)
    simpa [M.sameEdge_refl x] using h.symm
  have hE1 : Nat.card (Quot M.eStep) = 1 :=
    card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by wr_omega⟩ : Fin 1))
      (fun _ => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
      (fun a b _ => Map.sameEdge_iff_eqvGen.mp ((hall_se a).symm.trans (hall_se b)))
  wr_omega

/-- Deleting an edge between two distinct faces preserves `AppearsAround` of any `Nodup` list `ω`
around the `x`-face, for ANY surviving representative `f₀` of the merged face (including the
monogon case where all flags of `x`'s face lie on edge `x` and `f₀` comes from `M.t2 x`). -/
theorem delEdge_appearsAround_merged_any {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x))
    {f₀ : Fin (M.delEdge x).F}
    (hf₀ : M.SameFace x (M.toMap.deleteEdgeEquiv x f₀).1 ∨
      M.SameFace (M.t2 x) (M.toMap.deleteEdgeEquiv x f₀).1)
    {ω : List ℕ} (hnd : ω.Nodup) (ha : M.AppearsAround x ω) :
    (M.delEdge x).AppearsAround f₀ ω := by
  let e := M.toMap.deleteEdgeEquiv x
  obtain ⟨hM'_cl, _, hsf', _, _, _⟩ := Map.deleteEdge_of_not_sameFace hM.1 x hE2 hnf
  by_cases hex : ∃ f₁ : Fin (M.delEdge x).F, M.SameFace x (e f₁).1
  · obtain ⟨f₁, hf₁⟩ := hex
    have ha₁ := NodeMap.delEdge_appearsAround_merged hM x hE2 hnf hf₁ hnd ha
    have hsame : (M.delEdge x).SameFace f₀ f₁ := by
      rw [hsf']
      rcases hf₀ with h | h
      · exact Or.inl (h.symm.trans hf₁)
      · exact Or.inr (Or.inr ⟨h, hf₁⟩)
    obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := ha₁
    exact ⟨y, hsame.trans hfy, pos, hmono, hlt, hlab⟩
  · -- Every flag in `x`'s face lies in `SameEdge x`, so `x`'s face is a 1-gon (`faceLength = 1`).
    push Not at hex
    have hface_in_edge : ∀ w : Fin M.F, M.SameFace x w → M.SameEdge x w := by
      intro w hw
      by_contra hns
      exact hex (e.symm ⟨w, hns⟩) (by simpa [e] using hw)
    -- Show `M.t1 (M.t0 x) = x`, so `M.faceStep x = x` and `faceLength = 1`.
    have ht1t0 : M.t1 (M.t0 x) = x := by
      have hse := hface_in_edge (M.t1 (M.t0 x)) ((M.toMap.sameFace_t0 x).trans (M.toMap.sameFace_t1 _))
      rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
      · exact h
      · exact absurd h (hM.1.t1_ne _)
      · exact absurd ((M.toMap.sameFace_t0 x).trans ((M.toMap.sameFace_t1 _).trans (by rw [h]))) hnf
      · have hsf2 : M.SameFace (M.t1 (M.t0 x)) (M.t2 x) := by
          rw [h]; exact (M.toMap.sameFace_t0 (M.t2 x)).symm
        exact absurd ((M.toMap.sameFace_t0 x).trans ((M.toMap.sameFace_t1 _).trans hsf2)) hnf
    have hflen1 : ∀ y : Fin M.F, M.SameFace x y → M.faceLength y = 1 := by
      intro y hy
      have heq : M.faceLength y = M.faceLength x := hM.1.faceLength_eq_of_sameFace hy
      rw [heq]
      unfold Map.faceLength
      have hfp : M.faceStep x = x := ht1t0
      have hper : Function.IsPeriodicPt M.faceStep 1 x := by
        show M.faceStep x = x; exact hfp
      exact le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper)
        (hM.1.faceLength_pos x)
    obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := ha
    have hylen : M.faceLength y = 1 := hflen1 y hfy
    cases ω with
    | nil =>
      refine ⟨f₀, (M.delEdge x).toMap.sameFace_refl f₀,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | cons u us =>
      have hus : us = [] := by
        cases us with
        | nil => rfl
        | cons v vs =>
          have h0 : pos ⟨0, by simp⟩ < pos ⟨1, by simp⟩ :=
            hmono (show (⟨0, _⟩ : Fin (u :: v :: vs).length) < ⟨1, _⟩ by simp)
          have h1 : pos ⟨1, by simp⟩ < 1 := by simpa [hylen] using hlt ⟨1, by simp⟩
          wr_omega
      subst hus
      -- Since `x`'s face is a 1-gon (`M.t1 (M.t0 x) = x`), `M.SameVertex x y` and `M.lab x = some u`.
      have hp0 : pos ⟨0, by simp⟩ = 0 := by
        have := hlt ⟨0, by simp⟩; wr_omega
      have hlab_y : M.lab y = some u := by
        have h0 := hlab ⟨0, by simp⟩
        rw [hp0] at h0; simpa using h0
      have hxy_v : M.SameVertex x y := by
        rcases (M.toMap.sameEdge_iff hM.1).mp (hface_in_edge y hfy) with hy | hy | hy | hy
        · rw [hy]; exact M.toMap.sameVertex_refl x
        · have : M.t0 x = M.t1 x := by
            have := congrArg M.t1 ht1t0; rwa [hM.1.t1_t1] at this
          rw [hy, this]; exact M.toMap.sameVertex_t1 x
        · rw [hy] at hfy; exact absurd hfy hnf
        · rw [hy] at hfy; exact absurd (hfy.trans (M.toMap.sameFace_t0 _).symm) hnf
      have hlab_x : M.lab x = some u :=
        (nodeMap_lab_eq_of_sameVertex hM hxy_v).trans hlab_y
      -- `w := M.t1 (M.t2 x)` is a surviving flag at vertex `u` on face `M.t2 x`!
      wr_set w := M.t1 (M.t2 x)
      have hw_ns : ¬ M.SameEdge x w := by
        intro hse
        rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
        · have h1 := congrArg M.t1 h
          rw [hM.1.t1_t1] at h1
          have h2 := congrArg M.t1 ht1t0
          rw [hM.1.t1_t1] at h2
          exact hM.1.t0_ne_t2 x (h2.trans h1.symm)
        · have h1 := congrArg M.t1 h
          rw [hM.1.t1_t1, ht1t0] at h1
          exact hM.1.t2_ne x h1
        · exact hM.1.t1_ne (M.t2 x) h
        · -- `M.t1 (M.t2 x) = M.t0 (M.t2 x)` together with `M.t1 (M.t0 x) = x` closes the 4 flags!
          have hcl4 : ∀ a b : Fin M.F, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
            rintro a _ (rfl | rfl | rfl)
            · exact ⟨fun h' => h'.trans (M.toMap.sameEdge_t0 a), fun h' => h'.trans (M.toMap.sameEdge_t0 a).symm⟩
            · have ht1_cl : ∀ v : Fin M.F, M.SameEdge x v → M.SameEdge x (M.t1 v) := by
                intro v hv
                rcases (M.toMap.sameEdge_iff hM.1).mp hv with hv | hv | hv | hv
                · rw [hv]; have h1 := congrArg M.t1 ht1t0; rw [hM.1.t1_t1] at h1
                  rw [← h1]; exact M.toMap.sameEdge_t0 x
                · rw [hv, ht1t0]; exact M.toMap.sameEdge_refl x
                · rw [hv]; change M.SameEdge x w; rw [h]; exact (M.toMap.sameEdge_t2 x).trans (M.toMap.sameEdge_t0 _)
                · rw [hv]; have h1 := congrArg M.t1 h; rw [hM.1.t1_t1] at h1
                  rw [← h1]; exact M.toMap.sameEdge_t2 x
              exact ⟨ht1_cl a, fun hb => by have := ht1_cl (M.t1 a) hb; rwa [hM.1.t1_t1] at this⟩
            · exact ⟨fun h' => h'.trans (M.toMap.sameEdge_t2 a), fun h' => h'.trans (M.toMap.sameEdge_t2 a).symm⟩
          classical
          have hall_se : ∀ z : Fin M.F, M.SameEdge x z := fun z => by
            have hh := eqvGen_cls_eq (fun v => decide (M.SameEdge x v))
              (fun a b hab => by simp [hcl4 a b hab]) (hM.1.connected x z)
            simpa [M.toMap.sameEdge_refl x] using hh.symm
          have hE1 : Nat.card (Quot M.eStep) = 1 :=
            card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by wr_omega⟩ : Fin 1))
              (fun _ => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
              (fun a b _ => Map.sameEdge_iff_eqvGen.mp ((hall_se a).symm.trans (hall_se b)))
          wr_omega
      let z : Fin (M.delEdge x).F := e.symm ⟨w, hw_ns⟩
      have hz_coe : (e z).1 = w := by simp [z, e]
      have hz_sf : (M.delEdge x).SameFace f₀ z := by
        rw [hsf', hz_coe]
        have hw_f : M.SameFace (M.t2 x) w := M.toMap.sameFace_t1 (M.t2 x)
        rcases hf₀ with h | h
        · exact Or.inr (Or.inl ⟨h, hw_f⟩)
        · exact Or.inl (h.symm.trans hw_f)
      have hz_lab : (M.delEdge x).lab z = some u := by
        change M.lab (e z).1 = some u
        rw [hz_coe]
        exact (nodeMap_lab_eq_of_sameVertex hM ((M.toMap.sameVertex_t2 x).trans (M.toMap.sameVertex_t1 _))).symm.trans hlab_x
      refine ⟨z, hz_sf, fun _ => 0, fun i j hij => by
          have hi := i.isLt; have hj := j.isLt
          have hlt_ij : i.1 < j.1 := hij
          simp only [List.length_singleton] at hi hj; wr_omega,
        fun _ => hM'_cl.faceLength_pos z, fun i => ?_⟩
      cases i with | mk k hk =>
        have hk0 : k = 0 := by simp at hk; wr_omega
        subst hk0; simpa using hz_lab

/-- `SameOrb` along `(t1, t2)` coincides with `Map.SameVertex`. -/
theorem sameOrb_vertex_iff (M : Map) (a b : Fin M.F) :
    SameOrb M.F (List.ofFn fun i : Fin M.F => (M.t1 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t2 i : ℕ)) a b ↔ M.SameVertex a b := by
  rw [Map.sameVertex_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      rcases huv with h1 | h2
      · rw [getD_ofFn (fun i : Fin M.F => (M.t1 i : ℕ)) u.2] at h1
        have : v = M.t1 u := Fin.ext h1
        subst this; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rw [getD_ofFn (fun i : Fin M.F => (M.t2 i : ℕ)) u.2] at h2
        have : v = M.t2 u := Fin.ext h2
        subst this; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  · intro h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (getD_ofFn (fun i : Fin M.F => (M.t1 i : ℕ)) u.2).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (getD_ofFn (fun i : Fin M.F => (M.t2 i : ℕ)) u.2).symm)

/-- `SameOrb` along `(t0, t1)` coincides with `Map.SameFace`. -/
theorem sameOrb_face_iff (M : Map) (a b : Fin M.F) :
    SameOrb M.F (List.ofFn fun i : Fin M.F => (M.t0 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t1 i : ℕ)) a b ↔ M.SameFace a b := by
  rw [Map.sameFace_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      rcases huv with h1 | h2
      · rw [getD_ofFn (fun i : Fin M.F => (M.t0 i : ℕ)) u.2] at h1
        have : v = M.t0 u := Fin.ext h1
        subst this; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rw [getD_ofFn (fun i : Fin M.F => (M.t1 i : ℕ)) u.2] at h2
        have : v = M.t1 u := Fin.ext h2
        subst this; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  · intro h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (getD_ofFn (fun i : Fin M.F => (M.t0 i : ℕ)) u.2).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (getD_ofFn (fun i : Fin M.F => (M.t1 i : ℕ)) u.2).symm)

/-- Initial `LiveGeom` of a `BaseMap` loaded verbatim into arrays with all flags alive. -/
def initialLiveGeom (M : BaseMap) :
    LiveGeom M.F
      (List.ofFn fun i : Fin M.F => (M.t0 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t1 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t2 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.real i).toNat)
      (List.replicate M.F 0) M where
  len_t0 := by simp
  len_t1 := by simp
  len_t2 := by simp
  len_real := by simp
  len_dead := by simp
  equiv :=
    { toFun := fun i => ⟨i, by rw [List.getD_eq_getElem _ _ (by simp [i.2])]; simp⟩
      invFun := fun z => z.1
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  map_t0 := fun i => (getD_ofFn (fun j : Fin M.F => (M.t0 j : ℕ)) i.2).symm
  map_t1 := fun i => (getD_ofFn (fun j : Fin M.F => (M.t1 j : ℕ)) i.2).symm
  map_t2 := fun i => (getD_ofFn (fun j : Fin M.F => (M.t2 j : ℕ)) i.2).symm
  map_real := fun i => (getD_ofFn (fun j : Fin M.F => (M.real j).toNat) i.2).symm

/-! ## 2. Pure spanning-forest representation and inductions (`Pass 1` and `Pass 2`) -/

/-- Pure record of a completed multi-source BFS spanning forest produced by `mapBfsForest`. -/
structure ForestData (F : ℕ) (tA tB tCross real : List ℕ) (tl0 : ℕ)
    (q eList orbLo orbHi : List ℕ) (eCnt : ℕ) : Prop where
  q_len : q.length = F
  q_nodup : q.Nodup
  q_lt : ∀ i < F, q.getD i 0 < F
  tl0_pos : 0 < tl0
  tl0_le : tl0 ≤ F
  eCnt_le : eCnt ≤ F
  eList_len : eList.length = F
  orbLo_len : orbLo.length = F
  orbHi_len : orbHi.length = F
  slice_bounds : ∀ k < eCnt, orbLo.getD k 0 < orbHi.getD k 0 ∧ orbHi.getD k 0 ≤ F
  slice_first : 0 < eCnt → orbLo.getD 0 0 = tl0
  slice_chain : ∀ k, k + 1 < eCnt → orbLo.getD (k + 1) 0 = orbHi.getD k 0
  slice_last : 0 < eCnt → orbHi.getD (eCnt - 1) 0 = F
  slice_empty : eCnt = 0 → tl0 = F
  edge_in_prev : ∀ k < eCnt, eList.getD k 0 ∈ q.take (orbLo.getD k 0)
  edge_nonreal : ∀ k < eCnt, real.getD (eList.getD k 0) 0 = 0
  slice_is_orb : ∀ k < eCnt, ∀ (x : Fin F) (hy : tCross.getD (eList.getD k 0) 0 < F),
    x.1 ∈ (q.drop (orbLo.getD k 0)).take (orbHi.getD k 0 - orbLo.getD k 0) ↔
      SameOrb F tA tB ⟨tCross.getD (eList.getD k 0) 0, hy⟩ x

/-- Prefix endpoint of the first `k` forest slices (`tl0` for `k = 0`, `orbHi[k - 1]` for `k > 0`). -/
def forestPrefix (tl0 : ℕ) (orbHi : List ℕ) : ℕ → ℕ
  | 0 => tl0
  | k + 1 => orbHi.getD k 0

lemma forestPrefix_eq_lo {F : ℕ} {tA tB tCross real : List ℕ} {tl0 : ℕ}
    {q eList orbLo orbHi : List ℕ} {eCnt : ℕ}
    (hf : ForestData F tA tB tCross real tl0 q eList orbLo orbHi eCnt) {k : ℕ} (hk : k < eCnt) :
    forestPrefix tl0 orbHi k = orbLo.getD k 0 := by
  cases k with
  | zero => exact (hf.slice_first (by wr_omega)).symm
  | succ k => exact (hf.slice_chain k hk).symm

lemma forestPrefix_mono {F : ℕ} {tA tB tCross real : List ℕ} {tl0 : ℕ}
    {q eList orbLo orbHi : List ℕ} {eCnt : ℕ}
    (hf : ForestData F tA tB tCross real tl0 q eList orbLo orbHi eCnt) {k : ℕ} (hk : k < eCnt) :
    forestPrefix tl0 orbHi k < forestPrefix tl0 orbHi (k + 1) := by
  rw [forestPrefix_eq_lo hf hk]; exact (hf.slice_bounds k hk).1

lemma q_take_split_slice {q : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ q.length) :
    q.take b = q.take a ++ (q.drop a).take (b - a) := by
  apply List.ext_getElem (by simp; wr_omega)
  intro i hi1 hi2
  by_cases hi : i < a
  · rw [List.getElem_take, List.getElem_append_left (by simp; wr_omega), List.getElem_take]
  · rw [List.getElem_take, List.getElem_append_right (by simp; wr_omega),
      List.getElem_take, List.getElem_drop]
    simp only [List.length_take, Nat.min_eq_left (by wr_omega : a ≤ q.length)]
    congr 1; wr_omega

lemma q_disjoint_prefix_slice {q : List ℕ} {a b x : ℕ} (hnd : q.Nodup)
    (hab : a ≤ b) (hb : b ≤ q.length)
    (h1 : x ∈ q.take a) (h2 : x ∈ (q.drop a).take (b - a)) : False := by
  have hnd' : (q.take b).Nodup := hnd.sublist (List.take_sublist b q)
  rw [q_take_split_slice hab hb, List.nodup_append] at hnd'
  exact hnd'.2.2 x h1 x h2 rfl

lemma q_mem_all {F : ℕ} {q : List ℕ} (hlen : q.length = F) (hnd : q.Nodup)
    (hlt : ∀ i < F, q.getD i 0 < F) (z : Fin F) : z.1 ∈ q := by
  have hcard : q.toFinset.card = F := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hsub : q.toFinset ⊆ Finset.range F := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    rw [Finset.mem_range, ← getD_eq_getElem' hi]
    exact hlt i (hlen ▸ hi)
  have heq : q.toFinset = Finset.range F :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard])
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr z.2)

/-- Pure state after `k` steps of `mapApplyForest`: `(t1_k, dead_k, val_k, alive_k)`. -/
def applyForestState (t0 t1 t2 dead val q eList orbLo orbHi : List ℕ) (mode alive0 : ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ × ℕ
  | 0 => (t1, dead, val, alive0)
  | k + 1 =>
    let (t1k, dk, vk, ak) := applyForestState t0 t1 t2 dead val q eList orbLo orbHi mode alive0 k
    if 4 < ak then
      let x := eList.getD k 0
      let lo := orbLo.getD k 0
      let hi := orbHi.getD k 0
      let d' := markEdgeDead t0 t2 dk x
      let t1' := spliceT1 t0 t1k t2 dk mode x
      let v' := fillSlice vk q lo hi (vk.getD x 0)
      (t1', d', v', ak - 4)
    else (t1k, dk, vk, ak)

lemma applyForestState_succ_pos {t0 t1 t2 dead val q eList orbLo orbHi : List ℕ}
    {mode alive0 k : ℕ} {t1k dk vk : List ℕ} {ak : ℕ}
    (hst : applyForestState t0 t1 t2 dead val q eList orbLo orbHi mode alive0 k = (t1k, dk, vk, ak))
    (hal : 4 < ak) :
    applyForestState t0 t1 t2 dead val q eList orbLo orbHi mode alive0 (k + 1) =
      (spliceT1 t0 t1k t2 dk mode (eList.getD k 0),
       markEdgeDead t0 t2 dk (eList.getD k 0),
       fillSlice vk q (orbLo.getD k 0) (orbHi.getD k 0) (vk.getD (eList.getD k 0) 0),
       ak - 4) := by
  simp [applyForestState, hst, hal]

lemma applyForestState_succ_neg {t0 t1 t2 dead val q eList orbLo orbHi : List ℕ}
    {mode alive0 k : ℕ} {t1k dk vk : List ℕ} {ak : ℕ}
    (hst : applyForestState t0 t1 t2 dead val q eList orbLo orbHi mode alive0 k = (t1k, dk, vk, ak))
    (hal : ¬ 4 < ak) :
    applyForestState t0 t1 t2 dead val q eList orbLo orbHi mode alive0 (k + 1) =
      (t1k, dk, vk, ak) := by
  simp [applyForestState, hst, hal]

lemma skipDead_lt_of_lt {F : ℕ} {tA t1 dead : List ℕ} {u : ℕ}
    (hu : u < F) (hlt : ∀ i < F, tA.getD i 0 < F ∧ t1.getD i 0 < F) :
    skipDead tA t1 dead u < F := by
  unfold skipDead
  have h1 := (hlt u hu).2
  by_cases hc1 : (dead.getD (t1.getD u 0) 0 == 0) = true
  · simp only [hc1, ↓reduceIte]; exact h1
  · simp only [hc1]
    by_cases hc2 : (dead.getD (t1.getD (tA.getD (t1.getD u 0) 0) 0) 0 == 0) = true
    · simp only [hc2, ↓reduceIte]; exact (hlt _ (hlt _ h1).1).2
    · simp only [hc2]; exact (hlt _ (hlt _ (hlt _ (hlt _ h1).1).2).1).2

lemma spliceT1_lt {F : ℕ} {t0 t1 t2 dead : List ℕ} {mode zx : ℕ}
    (h1 : t1.length = F)
    (hlt : ∀ i < F, t0.getD i 0 < F ∧ t1.getD i 0 < F ∧ t2.getD i 0 < F)
    (hzx : zx < F) :
    (spliceT1 t0 t1 t2 dead mode zx).length = F ∧
    ∀ i < F, (spliceT1 t0 t1 t2 dead mode zx).getD i 0 < F := by
  dsimp only [spliceT1]
  have htA_lt : ∀ i < F, (if mode = 0 then t0 else t2).getD i 0 < F ∧ t1.getD i 0 < F := by
    intro i hi; split_ifs
    · exact ⟨(hlt i hi).1, (hlt i hi).2.1⟩
    · exact ⟨(hlt i hi).2.2, (hlt i hi).2.1⟩
  have hstep : ∀ (a : List ℕ) (u : ℕ), a.length = F → (∀ i < F, a.getD i 0 < F) → u < F →
      let dead' := markEdgeDead t0 t2 dead zx
      let tA := if mode = 0 then t0 else t2
      let a' := if dead'.getD u 0 = 0 then a.set u (skipDead tA t1 dead' u) else a
      a'.length = F ∧ ∀ i < F, a'.getD i 0 < F := by
    intro a u ha hlt_a hu
    dsimp only
    by_cases hd : (markEdgeDead t0 t2 dead zx).getD u 0 = 0
    · simp only [hd, ↓reduceIte]
      refine ⟨by simp [ha], fun i hi => ?_⟩
      by_cases hiu : i = u
      · subst hiu; rw [getD_set_self' (by wr_omega)]; exact skipDead_lt_of_lt hu htA_lt
      · rw [getD_set_ne' hiu]; exact hlt_a i hi
    · simp only [hd, ↓reduceIte]
      exact ⟨ha, hlt_a⟩
  have hn0 : t1.getD zx 0 < F := (hlt zx hzx).2.1
  have hn1 : t1.getD (t0.getD zx 0) 0 < F := (hlt _ (hlt zx hzx).1).2.1
  have hn2 : t1.getD (t2.getD zx 0) 0 < F := (hlt _ (hlt zx hzx).2.2).2.1
  have hn3 : t1.getD (t0.getD (t2.getD zx 0) 0) 0 < F := (hlt _ (hlt _ (hlt zx hzx).2.2).1).2.1
  obtain ⟨hl0, hlt0⟩ := hstep t1 _ h1 (fun i hi => (hlt i hi).2.1) hn0
  obtain ⟨hl1, hlt1⟩ := hstep _ _ hl0 hlt0 hn1
  obtain ⟨hl2, hlt2⟩ := hstep _ _ hl1 hlt1 hn2
  exact hstep _ _ hl2 hlt2 hn3

/-- Every prefix `q.take (forestPrefix tl0 orbHi j)` of a BFS forest is closed under `SameOrb F tA tB`. -/
lemma forest_prefix_closed {F : ℕ} {tA tB tCross real : List ℕ} {tl0 : ℕ}
    {q eList orbLo orbHi : List ℕ} {eCnt : ℕ}
    (hf : ForestData F tA tB tCross real tl0 q eList orbLo orbHi eCnt)
    (htCross_lt : ∀ i < F, tCross.getD i 0 < F)
    (hseed_closed : ∀ u v : Fin F, SameOrb F tA tB u v → (u.1 ∈ q.take tl0 ↔ v.1 ∈ q.take tl0))
    {j : ℕ} (hj : j ≤ eCnt) (u v : Fin F) (huv : SameOrb F tA tB u v) :
    u.1 ∈ q.take (forestPrefix tl0 orbHi j) ↔ v.1 ∈ q.take (forestPrefix tl0 orbHi j) := by
  induction j with
  | zero => exact hseed_closed u v huv
  | succ j ihj =>
    have hj_lt : j < eCnt := by wr_omega
    have hlo_j := forestPrefix_eq_lo hf hj_lt
    have hbd := hf.slice_bounds j hj_lt
    have hspj := q_take_split_slice (q := q) (a := orbLo.getD j 0) (b := orbHi.getD j 0)
      hbd.1.le (by rw [hf.q_len]; wr_omega)
    change u.1 ∈ q.take (orbHi.getD j 0) ↔ v.1 ∈ q.take (orbHi.getD j 0)
    have hpref_iff : u.1 ∈ q.take (orbLo.getD j 0) ↔ v.1 ∈ q.take (orbLo.getD j 0) :=
      hlo_j ▸ ihj (by wr_omega)
    rw [hspj, List.mem_append, List.mem_append, hpref_iff]
    have hyj_lt : tCross.getD (eList.getD j 0) 0 < F := by
      have hmemj := hf.edge_in_prev j hj_lt
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmemj
      simp only [List.length_take, hf.q_len] at hidx
      rw [List.getElem_take] at heq
      have hltj : eList.getD j 0 < F := by
        rw [← heq, ← getD_eq_getElem' (by rw [hf.q_len]; wr_omega)]
        exact hf.q_lt idx (by wr_omega)
      exact htCross_lt _ hltj
    rw [hf.slice_is_orb j hj_lt u hyj_lt, hf.slice_is_orb j hj_lt v hyj_lt]
    exact or_congr_right ⟨fun h => Relation.EqvGen.trans _ _ _ h huv,
      fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ huv)⟩

/-- **Pass-1 (primal contraction) inductive correctness (`pass1_forest_ind`):**
Applying `applyForestState` with `mode = 0` along a primal BFS forest `hf` starting from
`M.encode` produces at every step `k ≤ eCnt` a valid `BaseMap` `M_k` represented by `LiveGeom`,
preserving surface invariants (`eulerChar`, `IsOrientable`, `IsNode`, `BaseAdj`), face structure,
`AppearsAround`, and collapsing every visited non-real tree edge until either `M_k.F = 4` or every
vertex in `q.take (forestPrefix k)` is labeled (Case A) or merges into one vertex (Case B). -/
theorem pass1_forest_ind {M : BaseMap} (hM : M.IsValid) {tl0 : ℕ}
    {q eList orbLo orbHi : List ℕ} {eCnt : ℕ}
    (hf : ForestData M.F
      (List.ofFn fun i : Fin M.F => (M.t1 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t2 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t0 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.real i).toNat)
      tl0 q eList orbLo orbHi eCnt)
    (hseed_closed : ∀ a b : Fin M.F, M.SameVertex a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0))
    (hseed_unlab : ∀ z : Fin M.F, z.1 ∉ q.take tl0 → M.lab z = none)
    (hseed_kind : (∀ z : Fin M.F, z.1 ∈ q.take tl0 → M.lab z ≠ none) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameVertex a b))
    {k : ℕ} (hk : k ≤ eCnt) :
    let t0 := List.ofFn fun i : Fin M.F => (M.t0 i : ℕ)
    let t1 := List.ofFn fun i : Fin M.F => (M.t1 i : ℕ)
    let t2 := List.ofFn fun i : Fin M.F => (M.t2 i : ℕ)
    let lab0 := List.ofFn fun i : Fin M.F => labCode (M.lab i)
    let real := List.ofFn fun i : Fin M.F => (M.real i).toNat
    let dead0 := List.replicate M.F 0
    let st := applyForestState t0 t1 t2 dead0 lab0 q eList orbLo orbHi 0 M.F k
    ∃ (Mk : BaseMap) (lg : LiveGeom M.F t0 st.1 t2 real st.2.1 Mk),
      Mk.IsValid ∧ Mk.F = st.2.2.2 ∧
      Mk.eulerChar = M.eulerChar ∧ (Mk.IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, Mk.IsNode v ↔ M.IsNode v) ∧ (∀ u v, Mk.BaseAdj u v ↔ M.BaseAdj u v) ∧
      (∀ i < M.F, st.1.getD i 0 < M.F) ∧
      st.2.2.1.length = M.F ∧
      (∀ i : Fin Mk.F, labCode (Mk.lab i) = st.2.2.1.getD (lg.equiv i).1.1 0) ∧
      (∀ z : Fin M.F, z.1 ∉ q.take (forestPrefix tl0 orbHi k) → st.2.1.getD z.1 0 = 0) ∧
      (∀ a b : Fin Mk.F, Mk.SameFace a b ↔ M.SameFace (lg.equiv a).1 (lg.equiv b).1) ∧
      Nat.card (Quot Mk.fStep) = Nat.card (Quot M.fStep) ∧
      (∀ (f : Fin M.F) (ω : List ℕ), ω.Nodup → M.AppearsAround f ω →
        ∀ a : Fin Mk.F, M.SameFace f (lg.equiv a).1 → Mk.AppearsAround a ω) ∧
      (∀ a b : Fin Mk.F, (lg.equiv a).1.1 ∉ q.take (forestPrefix tl0 orbHi k) →
        (Mk.SameVertex a b ↔ M.SameVertex (lg.equiv a).1 (lg.equiv b).1)) ∧
      (∀ a : Fin Mk.F, (lg.equiv a).1.1 ∉ q.take (forestPrefix tl0 orbHi k) → Mk.lab a = none) ∧
      (4 < st.2.2.2 →
        (∀ a : Fin Mk.F, (lg.equiv a).1.1 ∈ q.take (forestPrefix tl0 orbHi k) → Mk.lab a ≠ none) ∨
        (∀ a b : Fin Mk.F, (lg.equiv a).1.1 ∈ q.take (forestPrefix tl0 orbHi k) →
          (lg.equiv b).1.1 ∈ q.take (forestPrefix tl0 orbHi k) → Mk.SameVertex a b)) := by
  intro t0 t1 t2 lab0 real dead0
  have hlt_base : ∀ i < M.F, t0.getD i 0 < M.F ∧ t2.getD i 0 < M.F := fun i hi => by
    simp only [t0, t2, getD_ofFn _ hi]; exact ⟨(M.t0 ⟨i, hi⟩).2, (M.t2 ⟨i, hi⟩).2⟩
  have hpref_closed : ∀ j ≤ eCnt, ∀ u v : Fin M.F, M.SameVertex u v →
      (u.1 ∈ q.take (forestPrefix tl0 orbHi j) ↔ v.1 ∈ q.take (forestPrefix tl0 orbHi j)) :=
    fun j hj u v huv => forest_prefix_closed hf (fun i hi => (hlt_base i hi).1)
      (fun a b hab => hseed_closed a b ((sameOrb_vertex_iff M.toMap a b).mp hab))
      hj u v ((sameOrb_vertex_iff M.toMap u v).mpr huv)
  induction k with
  | zero =>
    dsimp only [applyForestState, forestPrefix]
    refine ⟨M, initialLiveGeom M, hM, rfl, rfl, Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun i hi => by
        rw [getD_ofFn (fun j : Fin M.F => (M.t1 j : ℕ)) hi]; exact (M.t1 ⟨i, hi⟩).2,
      by simp [lab0],
      fun i => by
        change labCode (M.lab i) = lab0.getD i.1 0
        exact (getD_ofFn (fun j : Fin M.F => labCode (M.lab j)) i.2).symm,
      fun z _ => by
        change (List.replicate M.F 0).getD z.1 0 = 0
        rw [getD_eq_getElem' (by simp [z.2])]; simp,
      fun _ _ => Iff.rfl, rfl,
      fun f ω _ ha a hsf => by
        obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := ha
        exact ⟨y, hsf.symm.trans hfy, pos, hmono, hlt, hlab⟩,
      fun _ _ _ => Iff.rfl,
      fun a ha => hseed_unlab a ha,
      fun _ => hseed_kind⟩
  | succ k ih =>
    have hih := ih (by wr_omega)
    rcases hst : applyForestState t0 t1 t2 dead0 lab0 q eList orbLo orbHi 0 M.F k with ⟨t1k, dk, vk, ak⟩
    rw [hst] at hih
    obtain ⟨Mk, lg, hMk, hMkF, hχ, hor, hnode, hadj, ht1_lt, hval_len, hlab_eq, hdead_out,
      hsf_eq, hFcard, happ, hsv_out, hlab_out, hcol_in⟩ := hih
    dsimp only at lg hMkF ht1_lt hval_len hlab_eq hdead_out hcol_in
    by_cases hal : 4 < ak
    · rw [applyForestState_succ_pos hst hal]
      dsimp only
      have hE2 : 2 ≤ Nat.card (Quot Mk.eStep) := by
        have := Mk.toMap.F_eq_four_mul_edges hMk.1.1; wr_omega
      wr_set lo := orbLo.getD k 0
      wr_set hi := orbHi.getD k 0
      have hlo_eq : forestPrefix tl0 orbHi k = lo := forestPrefix_eq_lo hf (by wr_omega)
      have hhi_eq : forestPrefix tl0 orbHi (k + 1) = hi := rfl
      have hlo_lt_hi : lo < hi := (hf.slice_bounds k (by wr_omega)).1
      have hhi_le : hi ≤ M.F := (hf.slice_bounds k (by wr_omega)).2
      have hlo_closed : ∀ u v : Fin M.F, M.SameVertex u v → (u.1 ∈ q.take lo ↔ v.1 ∈ q.take lo) :=
        hlo_eq ▸ hpref_closed k (by wr_omega)
      have hzx_in_prev : eList.getD k 0 ∈ q.take lo := hf.edge_in_prev k (by wr_omega)
      have hzx_lt : eList.getD k 0 < M.F := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hzx_in_prev
        simp only [List.length_take, hf.q_len] at hidx
        rw [List.getElem_take] at heq
        rw [← heq, ← getD_eq_getElem' (by rw [hf.q_len]; wr_omega)]
        exact hf.q_lt idx (by wr_omega)
      wr_set zy := t0.getD (eList.getD k 0) 0
      have hzy_lt : zy < M.F := (hlt_base (eList.getD k 0) hzx_lt).1
      have hzy_in_slice : zy ∈ (q.drop lo).take (hi - lo) :=
        (hf.slice_is_orb k (by wr_omega) ⟨zy, hzy_lt⟩ hzy_lt).mpr (Relation.EqvGen.refl _)
      have hzy_not_prev : zy ∉ q.take lo := fun h =>
        q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; wr_omega) h hzy_in_slice
      have hzy_alive : dk.getD zy 0 = 0 := hdead_out ⟨zy, hzy_lt⟩ (hlo_eq.symm ▸ hzy_not_prev)
      let yk : Fin Mk.F := lg.equiv.symm ⟨⟨zy, hzy_lt⟩, hzy_alive⟩
      have hyk_eq : (lg.equiv yk).1.1 = zy := by simp [yk]
      have hyk_fin : (lg.equiv yk).1 = ⟨zy, hzy_lt⟩ := Fin.ext hyk_eq
      let xk : Fin Mk.F := Mk.t0 yk
      have hxk_eq : (lg.equiv xk).1.1 = eList.getD k 0 := by
        rw [lg.map_t0 yk, hyk_eq]
        simp only [zy, t0, getD_ofFn _ hzx_lt, getD_ofFn _ (M.t0 ⟨eList.getD k 0, hzx_lt⟩).2]
        exact congrArg Fin.val (hM.1.1.t0_t0 ⟨eList.getD k 0, hzx_lt⟩)
      have hxk_fin : (lg.equiv xk).1 = ⟨eList.getD k 0, hzx_lt⟩ := Fin.ext hxk_eq
      have hxk_t0 : Mk.t0 xk = yk := hMk.1.1.t0_t0 yk
      have hnl : ¬ Mk.SameVertex xk (Mk.t0 xk) := by
        rw [hxk_t0]; intro hsv
        have hmv : M.SameVertex ⟨zy, hzy_lt⟩ ⟨eList.getD k 0, hzx_lt⟩ := by
          have h1 := (hsv_out yk xk (by rw [hlo_eq, hyk_eq]; exact hzy_not_prev)).mp hsv.symm
          rwa [hyk_fin, hxk_fin] at h1
        have hzx_slice : eList.getD k 0 ∈ (q.drop lo).take (hi - lo) :=
          (hf.slice_is_orb k (by wr_omega) ⟨eList.getD k 0, hzx_lt⟩ hzy_lt).mpr
            ((sameOrb_vertex_iff M.toMap ⟨zy, hzy_lt⟩ ⟨eList.getD k 0, hzx_lt⟩).mpr hmv)
        exact q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; wr_omega) hzx_in_prev hzx_slice
      have hunlab : Mk.lab (Mk.t0 xk) = none := by
        rw [hxk_t0]; exact hlab_out yk (by rw [hlo_eq, hyk_eq]; exact hzy_not_prev)
      have hnonreal : Mk.real xk = false := by
        have hr := lg.map_real xk
        rw [hxk_eq, hf.edge_nonreal k (by wr_omega)] at hr
        cases h : Mk.real xk <;> simp [h] at hr ⊢
      have hlt_all : ∀ i < M.F, t0.getD i 0 < M.F ∧ t1k.getD i 0 < M.F ∧ t2.getD i 0 < M.F :=
        fun i hi => ⟨(hlt_base i hi).1, ht1_lt i hi, (hlt_base i hi).2⟩
      have hsp := spliceT1_spec hMk.1.1 lg xk (mode := 0)
      simp only [↓reduceIte] at hsp
      have hsp' : ∀ z : Fin M.F, (markEdgeDead t0 t2 dk (lg.equiv xk).1.1).getD z.1 0 = 0 →
          (spliceT1 t0 t1k t2 dk 0 (lg.equiv xk).1.1).getD z.1 0 =
            skipDead t0 t1k (markEdgeDead t0 t2 dk (lg.equiv xk).1.1) z.1 := hsp.2
      obtain ⟨lg', hlg'_eq⟩ := liveGeom_splice_conEdge hMk.1.1 lg xk hsp.1 hsp'
      rw [← hxk_eq]
      let eCon := Mk.toMap.dual.deleteEdgeEquiv xk
      have hMk'_val : (Mk.conEdge xk).IsValid := BaseMap.conEdge_isValid hMk xk hE2 hnl hunlab hnonreal
      obtain ⟨_, hsv_con, hsf_con, hFcard_con, hχ_con⟩ := NodeMap.conEdge_props hMk.1.1 xk hE2 hnl
      have hMk'_F : (Mk.conEdge xk).F = ak - 4 := by
        have h1 : (Mk.toMap.dual.deleteEdge xk).F + 4 = Mk.toMap.dual.F :=
          Map.deleteEdge_F_add_four (Map.dual_isClosed_iff.mpr hMk.1.1) xk
        change (Mk.toMap.dual.deleteEdge xk).F = ak - 4
        change (Mk.toMap.dual.deleteEdge xk).F + 4 = Mk.F at h1
        wr_omega
      have hlt_next := spliceT1_lt (dead := dk) (mode := 0) lg.len_t1 hlt_all (hxk_eq ▸ hzx_lt)
      have hslice_iff_yk : ∀ a : Fin Mk.F,
          (lg.equiv a).1.1 ∈ (q.drop lo).take (hi - lo) ↔ Mk.SameVertex yk a := by
        intro a
        constructor
        · intro ha
          have horb := (hf.slice_is_orb k (by wr_omega) (lg.equiv a).1 hzy_lt).mp ha
          have hmv : M.SameVertex ⟨zy, hzy_lt⟩ (lg.equiv a).1 :=
            (sameOrb_vertex_iff M.toMap ⟨zy, hzy_lt⟩ (lg.equiv a).1).mp horb
          exact (hsv_out yk a (by rw [hlo_eq, hyk_eq]; exact hzy_not_prev)).mpr
            (by rwa [hyk_fin])
        · intro hsv
          have hmv : M.SameVertex ⟨zy, hzy_lt⟩ (lg.equiv a).1 := by
            have h1 := (hsv_out yk a (by rw [hlo_eq, hyk_eq]; exact hzy_not_prev)).mp hsv
            rwa [hyk_fin] at h1
          exact (hf.slice_is_orb k (by wr_omega) (lg.equiv a).1 hzy_lt).mpr
            ((sameOrb_vertex_iff M.toMap ⟨zy, hzy_lt⟩ (lg.equiv a).1).mpr hmv)
      have hse_in_hi : ∀ w : Fin Mk.F, Mk.SameEdge xk w → (lg.equiv w).1.1 ∈ q.take hi := by
        intro w hw
        rw [q_take_split_slice (q := q) hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append]
        rcases (Mk.toMap.sameEdge_iff hMk.1.1).mp hw with rfl | rfl | rfl | rfl
        · exact Or.inl (hxk_eq ▸ hzx_in_prev)
        · exact Or.inr ((hslice_iff_yk (Mk.t0 xk)).mpr (hxk_t0 ▸ Mk.toMap.sameVertex_refl yk))
        · by_cases hmem : (lg.equiv (Mk.t2 xk)).1.1 ∈ q.take lo
          · exact Or.inl hmem
          · exfalso
            have hmv : M.SameVertex (lg.equiv (Mk.t2 xk)).1 (lg.equiv xk).1 :=
              (hsv_out (Mk.t2 xk) xk (hlo_eq.symm ▸ hmem)).mp (Mk.toMap.sameVertex_t2 xk).symm
            exact hmem ((hlo_closed (lg.equiv (Mk.t2 xk)).1 (lg.equiv xk).1 hmv).mpr (hxk_eq ▸ hzx_in_prev))
        · exact Or.inr ((hslice_iff_yk (Mk.t0 (Mk.t2 xk))).mpr
            (by rw [← hxk_t0, hMk.1.1.t0_t2]; exact Mk.toMap.sameVertex_t2 _))
      refine ⟨Mk.conEdge xk, lg', hMk'_val, hMk'_F,
        hχ_con.trans hχ, (conEdge_isOrientable_iff hMk.1.1 xk hE2 hnl).trans hor,
        fun v => (NodeMap.conEdge_isNode_iff hMk.1 xk hE2 hnl hunlab v).trans (hnode v),
        fun u v => (BaseMap.conEdge_baseAdj_iff hMk xk hE2 hnl hunlab hnonreal u v).trans (hadj u v),
        hlt_next.2, by rw [fillSlice_length, hval_len], ?_, ?_, ?_, hFcard_con.trans hFcard, ?_, ?_, ?_, ?_⟩
      · intro i
        have hpos : (lg'.equiv i).1.1 = (lg.equiv (eCon i).1).1.1 := hlg'_eq i
        rw [hpos]
        classical
        change labCode (if (Classical.propDecidable (Mk.SameVertex (Mk.t0 xk) (eCon i).1)).decide
          then Mk.lab xk else Mk.lab (eCon i).1) = _
        by_cases hsv : Mk.SameVertex yk (eCon i).1
        · have hsv' : Mk.SameVertex (Mk.t0 xk) (eCon i).1 := hxk_t0.symm ▸ hsv
          simp only [decide_eq_true hsv', ↓reduceIte]
          rw [hlab_eq xk]
          have hmem : (lg.equiv (eCon i).1).1.1 ∈ (q.drop lo).take (hi - lo) :=
            (hslice_iff_yk (eCon i).1).mpr hsv
          exact (fillSlice_getD_mem (by rw [hval_len]; exact (lg.equiv _).1.2) hmem).symm
        · have hsv' : ¬ Mk.SameVertex (Mk.t0 xk) (eCon i).1 := hxk_t0.symm ▸ hsv
          simp only [decide_eq_false hsv', Bool.false_eq_true, ↓reduceIte]
          rw [hlab_eq (eCon i).1]
          have hnot : (lg.equiv (eCon i).1).1.1 ∉ (q.drop lo).take (hi - lo) :=
            fun h => hsv ((hslice_iff_yk (eCon i).1).mp h)
          exact (fillSlice_getD_not_mem hnot).symm
      · intro z hz
        rw [hhi_eq] at hz
        have hnot_lo : z.1 ∉ q.take lo := fun h => by
          apply hz; rw [q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_left _ h
        have hdz : dk.getD z.1 0 = 0 := hdead_out z (hlo_eq.symm ▸ hnot_lo)
        have hspec := (markEdgeDead_spec hMk.1.1 lg xk).2.1 z
        refine hspec.mpr ⟨hdz, fun hse => hz ?_⟩
        simpa using hse_in_hi (lg.equiv.symm ⟨z, hdz⟩) hse
      · intro a b
        rw [hsf_con a b, hsf_eq (eCon a).1 (eCon b).1]
        have ha : (lg'.equiv a).1 = (lg.equiv (eCon a).1).1 := Fin.ext (hlg'_eq a)
        have hb : (lg'.equiv b).1 = (lg.equiv (eCon b).1).1 := Fin.ext (hlg'_eq b)
        rw [ha, hb]
      · intro f ω hnd ha a hsf_fa
        have ha' : (lg'.equiv a).1 = (lg.equiv (eCon a).1).1 := Fin.ext (hlg'_eq a)
        rw [ha'] at hsf_fa
        exact NodeMap.conEdge_appearsAround hMk.1 xk hE2 hnl hunlab hnd (happ f ω hnd ha (eCon a).1 hsf_fa)
      · intro a b ha_out
        rw [hhi_eq] at ha_out
        have ha_eq : (lg'.equiv a).1 = (lg.equiv (eCon a).1).1 := Fin.ext (hlg'_eq a)
        have hb_eq : (lg'.equiv b).1 = (lg.equiv (eCon b).1).1 := Fin.ext (hlg'_eq b)
        rw [ha_eq, hb_eq]
        have ha_not_lo : (lg.equiv (eCon a).1).1.1 ∉ q.take lo := fun h => by
          apply ha_out; rw [ha_eq, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_left _ h
        have ha_not_slice : (lg.equiv (eCon a).1).1.1 ∉ (q.drop lo).take (hi - lo) := fun h => by
          apply ha_out; rw [ha_eq, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_right _ h
        have ha_not_yk : ¬ Mk.SameVertex yk (eCon a).1 := fun h => ha_not_slice ((hslice_iff_yk _).mpr h)
        have ha_not_xk : ¬ Mk.SameVertex xk (eCon a).1 := fun h => by
          have hmv := (hsv_out (eCon a).1 xk (hlo_eq.symm ▸ ha_not_lo)).mp h.symm
          exact ha_not_lo ((hlo_closed _ _ hmv).mpr (hxk_eq ▸ hzx_in_prev))
        rw [hsv_con a b]
        have hiff : (Mk.SameVertex (eCon a).1 (eCon b).1 ∨
            (Mk.SameVertex xk (eCon a).1 ∧ Mk.SameVertex (Mk.t0 xk) (eCon b).1) ∨
            (Mk.SameVertex (Mk.t0 xk) (eCon a).1 ∧ Mk.SameVertex xk (eCon b).1)) ↔
            Mk.SameVertex (eCon a).1 (eCon b).1 := by
          rw [hxk_t0]
          exact ⟨fun h => h.elim id (fun h => h.elim (fun ⟨hx, _⟩ => (ha_not_xk hx).elim)
            (fun ⟨hy, _⟩ => (ha_not_yk hy).elim)), Or.inl⟩
        rw [hiff]
        exact hsv_out (eCon a).1 (eCon b).1 (hlo_eq.symm ▸ ha_not_lo)
      · intro a ha_out
        rw [hhi_eq] at ha_out
        have ha_eq : (lg'.equiv a).1.1 = (lg.equiv (eCon a).1).1.1 := hlg'_eq a
        have ha_not_lo : (lg.equiv (eCon a).1).1.1 ∉ q.take lo := fun h => by
          apply ha_out; rw [ha_eq, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_left _ h
        have ha_not_slice : (lg.equiv (eCon a).1).1.1 ∉ (q.drop lo).take (hi - lo) := fun h => by
          apply ha_out; rw [ha_eq, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_right _ h
        have ha_not_yk : ¬ Mk.SameVertex (Mk.t0 xk) (eCon a).1 := by
          rw [hxk_t0]; exact fun h => ha_not_slice ((hslice_iff_yk _).mpr h)
        classical
        change (if (Classical.propDecidable (Mk.SameVertex (Mk.t0 xk) (eCon a).1)).decide
          then Mk.lab xk else Mk.lab (eCon a).1) = none
        simp only [decide_eq_false ha_not_yk, Bool.false_eq_true, ↓reduceIte]
        exact hlab_out (eCon a).1 (hlo_eq.symm ▸ ha_not_lo)
      · intro _
        rcases hcol_in hal with hlab_all | hsame_all
        · left
          intro a ha_in
          rw [hhi_eq, hlg'_eq a, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append] at ha_in
          classical
          change (if (Classical.propDecidable (Mk.SameVertex (Mk.t0 xk) (eCon a).1)).decide
            then Mk.lab xk else Mk.lab (eCon a).1) ≠ none
          split_ifs with h
          · exact hlab_all xk (hlo_eq.symm ▸ (hxk_eq ▸ hzx_in_prev))
          · rcases ha_in with hlo_a | hsl_a
            · exact hlab_all (eCon a).1 (hlo_eq.symm ▸ hlo_a)
            · exfalso; apply h; rw [decide_eq_true (hxk_t0.symm ▸ (hslice_iff_yk (eCon a).1).mp hsl_a)]
        · right
          intro a b ha_in hb_in
          rw [hhi_eq, hlg'_eq a, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append] at ha_in
          rw [hhi_eq, hlg'_eq b, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append] at hb_in
          rw [hsv_con a b, hxk_t0]
          rcases ha_in with ha_lo | ha_sl <;> rcases hb_in with hb_lo | hb_sl
          · exact Or.inl (hsame_all (eCon a).1 (eCon b).1 (hlo_eq.symm ▸ ha_lo) (hlo_eq.symm ▸ hb_lo))
          · exact Or.inr (Or.inl ⟨hsame_all xk (eCon a).1 (hlo_eq.symm ▸ (hxk_eq ▸ hzx_in_prev)) (hlo_eq.symm ▸ ha_lo),
              (hslice_iff_yk (eCon b).1).mp hb_sl⟩)
          · exact Or.inr (Or.inr ⟨(hslice_iff_yk (eCon a).1).mp ha_sl,
              hsame_all xk (eCon b).1 (hlo_eq.symm ▸ (hxk_eq ▸ hzx_in_prev)) (hlo_eq.symm ▸ hb_lo)⟩)
          · exact Or.inl (((hslice_iff_yk (eCon a).1).mp ha_sl).symm.trans ((hslice_iff_yk (eCon b).1).mp hb_sl))
    · rw [applyForestState_succ_neg hst hal]
      dsimp only
      have hlo_eq : forestPrefix tl0 orbHi k = orbLo.getD k 0 := forestPrefix_eq_lo hf (by wr_omega)
      have hhi_eq : forestPrefix tl0 orbHi (k + 1) = orbHi.getD k 0 := rfl
      have hlo_lt_hi : orbLo.getD k 0 < orbHi.getD k 0 := (hf.slice_bounds k (by wr_omega)).1
      have hhi_le : orbHi.getD k 0 ≤ M.F := (hf.slice_bounds k (by wr_omega)).2
      have hnot_hi_to_lo : ∀ z : Fin M.F, z.1 ∉ q.take (orbHi.getD k 0) → z.1 ∉ q.take (orbLo.getD k 0) :=
        fun z hz h => hz (by rw [q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]; exact List.mem_append_left _ h)
      exact ⟨Mk, lg, hMk, hMkF, hχ, hor, hnode, hadj, ht1_lt, hval_len, hlab_eq,
        fun z hz => hdead_out z (hlo_eq.symm ▸ hnot_hi_to_lo z (hhi_eq ▸ hz)),
        hsf_eq, hFcard, happ,
        fun a b ha => hsv_out a b (hlo_eq.symm ▸ hnot_hi_to_lo _ (hhi_eq ▸ ha)),
        fun a ha => hlab_out a (hlo_eq.symm ▸ hnot_hi_to_lo _ (hhi_eq ▸ ha)),
        fun hgt => absurd hgt hal⟩

/-- **Pass-2 (dual deletion) inductive correctness (`pass2_forest_ind`):**
Applying `applyForestState` with `mode = 1` along a dual BFS forest `hf` starting from `M.encode`
and initial face-representative labels `faceId` (`faceId[a] = faceId[b] ↔ M.SameFace a b`) produces
at every step `k ≤ eCnt` a valid `BaseMap` `M_k` represented by `LiveGeom`, preserving surface
invariants (`eulerChar`, `IsOrientable`, `IsNode`, `BaseAdj`, vertex count, and `all labeled`),
maintaining `curFace[a] = curFace[b] ↔ M_k.SameFace a b`, preserving `vFaces` distinctness and
`AppearsAround`, and merging every non-root face until either `M_k.F = 4` or every face in
`q.take (forestPrefix k)` is marked / real-incident (Case A) or merges into one face (Case B). -/
theorem pass2_forest_ind {M : BaseMap} (hM : M.IsValid) {b tl0 : ℕ}
    {faces : Fin b → Fin M.F} {ωs : Fin b → List ℕ}
    (hω_nd : ∀ i : Fin b, (ωs i).Nodup)
    (hω_app : ∀ i : Fin b, M.AppearsAround (faces i) (ωs i))
    (_hfaces_disj : ∀ i j : Fin b, i ≠ j → ¬ M.SameFace (faces i) (faces j))
    {faceId q eList orbLo orbHi : List ℕ} {eCnt : ℕ}
    (hfaceId_len : faceId.length = M.F)
    (hfaceId_lt : ∀ z < M.F, faceId.getD z 0 < M.F)
    (hfaceId_iff : ∀ a b : Fin M.F, faceId.getD a.1 0 = faceId.getD b.1 0 ↔ M.SameFace a b)
    (hf : ForestData M.F
      (List.ofFn fun i : Fin M.F => (M.t0 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t1 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.t2 i : ℕ))
      (List.ofFn fun i : Fin M.F => (M.real i).toNat)
      tl0 q eList orbLo orbHi eCnt)
    (hseed_closed : ∀ a b : Fin M.F, M.SameFace a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0))
    (hseed_faces : ∀ i : Fin b, (faces i).1 ∈ q.take tl0)
    (hseed_kind :
      (∀ z : Fin M.F, z.1 ∈ q.take tl0 →
        (∃ i : Fin b, M.SameFace (faces i) z) ∨ (∃ w : Fin M.F, M.SameFace z w ∧ M.real w = true)) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameFace a b))
    {k : ℕ} (hk : k ≤ eCnt) :
    let t0 := List.ofFn fun i : Fin M.F => (M.t0 i : ℕ)
    let t1 := List.ofFn fun i : Fin M.F => (M.t1 i : ℕ)
    let t2 := List.ofFn fun i : Fin M.F => (M.t2 i : ℕ)
    let real := List.ofFn fun i : Fin M.F => (M.real i).toNat
    let dead0 := List.replicate M.F 0
    let st := applyForestState t0 t1 t2 dead0 faceId q eList orbLo orbHi 1 M.F k
    ∃ (Mk : BaseMap) (lg : LiveGeom M.F t0 st.1 t2 real st.2.1 Mk),
      Mk.IsValid ∧ Mk.F = st.2.2.2 ∧
      Mk.eulerChar = M.eulerChar ∧ (Mk.IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, Mk.IsNode v ↔ M.IsNode v) ∧ (∀ u v, Mk.BaseAdj u v ↔ M.BaseAdj u v) ∧
      Nat.card (Quot Mk.vStep) = Nat.card (Quot M.vStep) ∧
      ((∀ z : Fin M.F, M.lab z ≠ none) → ∀ z : Fin Mk.F, Mk.lab z ≠ none) ∧
      (∀ i : Fin Mk.F, labCode (Mk.lab i) = labCode (M.lab (lg.equiv i).1)) ∧
      (∀ i < M.F, st.1.getD i 0 < M.F) ∧
      st.2.2.1.length = M.F ∧
      (∀ z < M.F, st.2.2.1.getD z 0 < M.F) ∧
      (∀ z : Fin M.F, z.1 ∈ q.take tl0 → st.2.2.1.getD z.1 0 = faceId.getD z.1 0) ∧
      (∀ a b : Fin Mk.F, st.2.2.1.getD (lg.equiv a).1.1 0 = st.2.2.1.getD (lg.equiv b).1.1 0 ↔
        Mk.SameFace a b) ∧
      (∀ z : Fin M.F, z.1 ∉ q.take (forestPrefix tl0 orbHi k) → st.2.1.getD z.1 0 = 0) ∧
      (∀ a b : Fin Mk.F, (lg.equiv a).1.1 ∉ q.take (forestPrefix tl0 orbHi k) →
        (Mk.SameFace a b ↔ M.SameFace (lg.equiv a).1 (lg.equiv b).1)) ∧
      (∀ i : Fin b, ∃ z : Fin Mk.F, st.2.2.1.getD (lg.equiv z).1.1 0 = faceId.getD (faces i).1 0) ∧
      (∀ (i : Fin b) (z : Fin Mk.F),
        st.2.2.1.getD (lg.equiv z).1.1 0 = faceId.getD (faces i).1 0 → Mk.AppearsAround z (ωs i)) ∧
      (4 < st.2.2.2 →
        (∀ a : Fin Mk.F, (lg.equiv a).1.1 ∈ q.take (forestPrefix tl0 orbHi k) →
          (∃ i : Fin b, st.2.2.1.getD (lg.equiv a).1.1 0 = faceId.getD (faces i).1 0) ∨
          (∃ w : Fin Mk.F, Mk.SameFace a w ∧ Mk.real w = true)) ∨
        (∀ a b : Fin Mk.F, (lg.equiv a).1.1 ∈ q.take (forestPrefix tl0 orbHi k) →
          (lg.equiv b).1.1 ∈ q.take (forestPrefix tl0 orbHi k) → Mk.SameFace a b)) := by
  intro t0 t1 t2 real dead0
  have hlt_base : ∀ i < M.F, t0.getD i 0 < M.F ∧ t2.getD i 0 < M.F := fun i hi => by
    simp only [t0, t2, getD_ofFn _ hi]; exact ⟨(M.t0 ⟨i, hi⟩).2, (M.t2 ⟨i, hi⟩).2⟩
  have hpref_closed : ∀ j ≤ eCnt, ∀ u v : Fin M.F, M.SameFace u v →
      (u.1 ∈ q.take (forestPrefix tl0 orbHi j) ↔ v.1 ∈ q.take (forestPrefix tl0 orbHi j)) :=
    fun j hj u v huv => forest_prefix_closed hf (fun i hi => (hlt_base i hi).2)
      (fun a b hab => hseed_closed a b ((sameOrb_face_iff M.toMap a b).mp hab))
      hj u v ((sameOrb_face_iff M.toMap u v).mpr huv)
  induction k with
  | zero =>
    dsimp only [applyForestState, forestPrefix]
    refine ⟨M, initialLiveGeom M, hM, rfl, rfl, Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      rfl, id, fun _ => rfl,
      fun i hi => by
        rw [getD_ofFn (fun j : Fin M.F => (M.t1 j : ℕ)) hi]; exact (M.t1 ⟨i, hi⟩).2,
      hfaceId_len, hfaceId_lt, fun _ _ => rfl, hfaceId_iff,
      fun z _ => by
        change (List.replicate M.F 0).getD z.1 0 = 0
        rw [getD_eq_getElem' (by simp [z.2])]; simp,
      fun _ _ _ => Iff.rfl,
      fun i => ⟨faces i, rfl⟩,
      fun i z hz => by
        have hsf : M.SameFace (faces i) z := ((hfaceId_iff z (faces i)).mp hz).symm
        obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := hω_app i
        exact ⟨y, hsf.symm.trans hfy, pos, hmono, hlt, hlab⟩,
      fun _ => ?_⟩
    rcases hseed_kind with hA | hB
    · left; intro a ha
      rcases hA a ha with ⟨i, hi⟩ | hw
      · exact Or.inl ⟨i, (hfaceId_iff a (faces i)).mpr hi.symm⟩
      · exact Or.inr hw
    · exact Or.inr hB
  | succ k ih =>
    have hih := ih (by wr_omega)
    rcases hst : applyForestState t0 t1 t2 dead0 faceId q eList orbLo orbHi 1 M.F k with ⟨t1k, dk, vk, ak⟩
    rw [hst] at hih
    obtain ⟨Mk, lg, hMk, hMkF, hχ, hor, hnode, hadj, hVcard, hall_lab, hlab_pres, ht1_lt,
      hval_len, hval_lt, hval_tl0, hval_sf, hdead_out, hsf_out, hface_surv, hface_app, hcol_in⟩ := hih
    dsimp only at lg hMkF ht1_lt hval_len hval_lt hval_tl0 hval_sf hdead_out hface_surv hface_app hcol_in
    by_cases hal : 4 < ak
    · rw [applyForestState_succ_pos hst hal]
      dsimp only
      have hE2 : 2 ≤ Nat.card (Quot Mk.eStep) := by
        have := Mk.toMap.F_eq_four_mul_edges hMk.1.1; wr_omega
      wr_set lo := orbLo.getD k 0
      wr_set hi := orbHi.getD k 0
      have hlo_eq : forestPrefix tl0 orbHi k = lo := forestPrefix_eq_lo hf (by wr_omega)
      have hhi_eq : forestPrefix tl0 orbHi (k + 1) = hi := rfl
      have hlo_lt_hi : lo < hi := (hf.slice_bounds k (by wr_omega)).1
      have hhi_le : hi ≤ M.F := (hf.slice_bounds k (by wr_omega)).2
      have hlo_closed : ∀ u v : Fin M.F, M.SameFace u v → (u.1 ∈ q.take lo ↔ v.1 ∈ q.take lo) :=
        hlo_eq ▸ hpref_closed k (by wr_omega)
      have hzx_in_prev : eList.getD k 0 ∈ q.take lo := hf.edge_in_prev k (by wr_omega)
      have hzx_lt : eList.getD k 0 < M.F := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hzx_in_prev
        simp only [List.length_take, hf.q_len] at hidx
        rw [List.getElem_take] at heq
        rw [← heq, ← getD_eq_getElem' (by rw [hf.q_len]; wr_omega)]
        exact hf.q_lt idx (by wr_omega)
      wr_set zy := t2.getD (eList.getD k 0) 0
      have hzy_lt : zy < M.F := (hlt_base (eList.getD k 0) hzx_lt).2
      have hzy_in_slice : zy ∈ (q.drop lo).take (hi - lo) :=
        (hf.slice_is_orb k (by wr_omega) ⟨zy, hzy_lt⟩ hzy_lt).mpr (Relation.EqvGen.refl _)
      have hzy_not_prev : zy ∉ q.take lo := fun h =>
        q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; wr_omega) h hzy_in_slice
      have hzy_alive : dk.getD zy 0 = 0 := hdead_out ⟨zy, hzy_lt⟩ (hlo_eq.symm ▸ hzy_not_prev)
      let yk : Fin Mk.F := lg.equiv.symm ⟨⟨zy, hzy_lt⟩, hzy_alive⟩
      have hyk_eq : (lg.equiv yk).1.1 = zy := by simp [yk]
      have hyk_fin : (lg.equiv yk).1 = ⟨zy, hzy_lt⟩ := Fin.ext hyk_eq
      let xk : Fin Mk.F := Mk.t2 yk
      have hxk_eq : (lg.equiv xk).1.1 = eList.getD k 0 := by
        rw [lg.map_t2 yk, hyk_eq]
        simp only [zy, t2, getD_ofFn _ hzx_lt, getD_ofFn _ (M.t2 ⟨eList.getD k 0, hzx_lt⟩).2]
        exact congrArg Fin.val (hM.1.1.t2_t2 ⟨eList.getD k 0, hzx_lt⟩)
      have hxk_fin : (lg.equiv xk).1 = ⟨eList.getD k 0, hzx_lt⟩ := Fin.ext hxk_eq
      have hxk_t2 : Mk.t2 xk = yk := hMk.1.1.t2_t2 yk
      have hnf : ¬ Mk.SameFace xk (Mk.t2 xk) := by
        rw [hxk_t2]; intro hsf
        have hmf : M.SameFace ⟨zy, hzy_lt⟩ ⟨eList.getD k 0, hzx_lt⟩ := by
          have h1 := (hsf_out yk xk (by rw [hlo_eq, hyk_eq]; exact hzy_not_prev)).mp hsf.symm
          rwa [hyk_fin, hxk_fin] at h1
        have hzx_slice : eList.getD k 0 ∈ (q.drop lo).take (hi - lo) :=
          (hf.slice_is_orb k (by wr_omega) ⟨eList.getD k 0, hzx_lt⟩ hzy_lt).mpr
            ((sameOrb_face_iff M.toMap ⟨zy, hzy_lt⟩ ⟨eList.getD k 0, hzx_lt⟩).mpr hmf)
        exact q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; wr_omega) hzx_in_prev hzx_slice
      have hnonreal : Mk.real xk = false := by
        have hr := lg.map_real xk
        rw [hxk_eq, hf.edge_nonreal k (by wr_omega)] at hr
        cases h : Mk.real xk <;> simp [h] at hr ⊢
      have hlt_all : ∀ i < M.F, t0.getD i 0 < M.F ∧ t1k.getD i 0 < M.F ∧ t2.getD i 0 < M.F :=
        fun i hi => ⟨(hlt_base i hi).1, ht1_lt i hi, (hlt_base i hi).2⟩
      have hsp := spliceT1_spec hMk.1.1 lg xk (mode := 1)
      simp only [one_ne_zero, ↓reduceIte] at hsp
      have hsp' : ∀ z : Fin M.F, (markEdgeDead t0 t2 dk (lg.equiv xk).1.1).getD z.1 0 = 0 →
          (spliceT1 t0 t1k t2 dk 1 (lg.equiv xk).1.1).getD z.1 0 =
            skipDead t2 t1k (markEdgeDead t0 t2 dk (lg.equiv xk).1.1) z.1 := hsp.2
      obtain ⟨lg', hlg'_eq⟩ := liveGeom_splice_delEdge hMk.1.1 lg xk hsp.1 hsp'
      rw [← hxk_eq]
      let eDel := Mk.toMap.deleteEdgeEquiv xk
      have hMk'_val : (Mk.delEdge xk).IsValid := BaseMap.delEdge_isValid hMk xk hE2 hnf
      obtain ⟨hMk'_cl, hVcard_del, hsf_del, _, hχ_del, hor_del⟩ :=
        Map.deleteEdge_of_not_sameFace hMk.1.1 xk hE2 hnf
      have hMk'_F : (Mk.delEdge xk).F = ak - 4 := by
        have h1 : (Mk.toMap.deleteEdge xk).F + 4 = Mk.F := Map.deleteEdge_F_add_four hMk.1.1 xk
        change (Mk.toMap.deleteEdge xk).F = ak - 4
        wr_omega
      have hlt_next := spliceT1_lt (dead := dk) (mode := 1) lg.len_t1 hlt_all (hxk_eq ▸ hzx_lt)
      have hslice_iff_yk : ∀ a : Fin Mk.F,
          (lg.equiv a).1.1 ∈ (q.drop lo).take (hi - lo) ↔ Mk.SameFace yk a := by
        intro a
        constructor
        · intro ha
          have horb := (hf.slice_is_orb k (by wr_omega) (lg.equiv a).1 hzy_lt).mp ha
          have hmf : M.SameFace ⟨zy, hzy_lt⟩ (lg.equiv a).1 :=
            (sameOrb_face_iff M.toMap ⟨zy, hzy_lt⟩ (lg.equiv a).1).mp horb
          exact (hsf_out yk a (by rw [hlo_eq, hyk_eq]; exact hzy_not_prev)).mpr
            (by rwa [hyk_fin])
        · intro hsf
          have hmf : M.SameFace ⟨zy, hzy_lt⟩ (lg.equiv a).1 := by
            have h1 := (hsf_out yk a (by rw [hlo_eq, hyk_eq]; exact hzy_not_prev)).mp hsf
            rwa [hyk_fin] at h1
          exact (hf.slice_is_orb k (by wr_omega) (lg.equiv a).1 hzy_lt).mpr
            ((sameOrb_face_iff M.toMap ⟨zy, hzy_lt⟩ (lg.equiv a).1).mpr hmf)
      have hse_in_hi : ∀ w : Fin Mk.F, Mk.SameEdge xk w → (lg.equiv w).1.1 ∈ q.take hi := by
        intro w hw
        rw [q_take_split_slice (q := q) hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append]
        rcases (Mk.toMap.sameEdge_iff hMk.1.1).mp hw with rfl | rfl | rfl | rfl
        · exact Or.inl (hxk_eq ▸ hzx_in_prev)
        · by_cases hmem : (lg.equiv (Mk.t0 xk)).1.1 ∈ q.take lo
          · exact Or.inl hmem
          · exfalso
            have hmf : M.SameFace (lg.equiv (Mk.t0 xk)).1 (lg.equiv xk).1 :=
              (hsf_out (Mk.t0 xk) xk (hlo_eq.symm ▸ hmem)).mp (Mk.toMap.sameFace_t0 xk).symm
            exact hmem ((hlo_closed (lg.equiv (Mk.t0 xk)).1 (lg.equiv xk).1 hmf).mpr (hxk_eq ▸ hzx_in_prev))
        · exact Or.inr ((hslice_iff_yk (Mk.t2 xk)).mpr (hxk_t2 ▸ Mk.toMap.sameFace_refl yk))
        · exact Or.inr ((hslice_iff_yk (Mk.t0 (Mk.t2 xk))).mpr
            (by rw [hxk_t2]; exact Mk.toMap.sameFace_t0 yk))
      have htl0_le_lo : tl0 ≤ lo := by
        clear hse_in_hi hslice_iff_yk
        have hstep_le : ∀ j, j ≤ eCnt → tl0 ≤ forestPrefix tl0 orbHi j := by
          intro j
          induction j with
          | zero => intro _; exact le_refl _
          | succ j ihj =>
            intro hj
            have h1 := forestPrefix_mono hf (by wr_omega : j < eCnt)
            have h2 := ihj (by wr_omega)
            wr_omega
        rw [← hlo_eq]; exact hstep_le k (by wr_omega)
      classical
      have hval_eval : ∀ a : Fin (Mk.delEdge xk).F,
          (fillSlice vk q lo hi (vk.getD (lg.equiv xk).1.1 0)).getD (lg'.equiv a).1.1 0 =
          if Mk.SameFace yk (eDel a).1 then vk.getD (lg.equiv xk).1.1 0
          else vk.getD (lg.equiv (eDel a).1).1.1 0 := by
        intro a
        rw [hlg'_eq a]
        split_ifs with h
        · exact fillSlice_getD_mem (by rw [hval_len]; exact (lg.equiv _).1.2) ((hslice_iff_yk _).mpr h)
        · exact fillSlice_getD_not_mem (fun hm => h ((hslice_iff_yk _).mp hm))
      have hyk_not_face : ∀ i : Fin b,
          vk.getD (lg.equiv yk).1.1 0 ≠ faceId.getD (faces i).1 0 := by
        intro i heq
        have hval_zy : vk.getD zy 0 = faceId.getD zy 0 := by
          clear heq
          have hsub : ∀ j, j ≤ k → (applyForestState t0 t1 t2 dead0 faceId q eList orbLo orbHi 1 M.F j).2.2.1.getD zy 0 =
              faceId.getD zy 0 := by
            intro j
            induction j with
            | zero => intro _; rfl
            | succ j ihj =>
              intro hj
              dsimp only [applyForestState]
              split_ifs
              · have hnot_sl : zy ∉ (q.drop (orbLo.getD j 0)).take (orbHi.getD j 0 - orbLo.getD j 0) := by
                  intro hm
                  apply hzy_not_prev
                  have hj_le : orbHi.getD j 0 ≤ lo := by
                    rw [← hlo_eq]
                    have hmono_le : ∀ b a, a ≤ b → b ≤ eCnt → forestPrefix tl0 orbHi a ≤ forestPrefix tl0 orbHi b := by
                      intro b
                      induction b with
                      | zero =>
                        intro a hab _
                        have ha0 : a = 0 := by wr_omega
                        subst ha0; exact le_refl _
                      | succ b ihb =>
                        intro a hab hb
                        by_cases h' : a = b + 1
                        · subst h'; exact le_refl _
                        · exact (ihb a (by wr_omega) (by wr_omega)).trans (forestPrefix_mono hf (by wr_omega)).le
                    exact hmono_le k (j + 1) (by wr_omega) (by wr_omega)
                  have hbdj := hf.slice_bounds j (by wr_omega)
                  have h1 : zy ∈ q.take (orbHi.getD j 0) := by
                    rw [q_take_split_slice hbdj.1.le (by rw [hf.q_len]; wr_omega)]; exact List.mem_append_right _ hm
                  rw [q_take_split_slice hj_le (by rw [hf.q_len]; wr_omega)]; exact List.mem_append_left _ h1
                rw [fillSlice_getD_not_mem hnot_sl]; exact ihj (by wr_omega)
              · exact ihj (by wr_omega)
          have h := hsub k (le_refl k)
          rw [hst] at h; exact h
        rw [hyk_eq, hval_zy] at heq
        have hmf : M.SameFace ⟨zy, hzy_lt⟩ (faces i) := (hfaceId_iff ⟨zy, hzy_lt⟩ (faces i)).mp heq
        have hzy_tl0 : zy ∈ q.take tl0 := (hseed_closed ⟨zy, hzy_lt⟩ (faces i) hmf).mpr (hseed_faces i)
        apply hzy_not_prev
        rw [q_take_split_slice htl0_le_lo (by rw [hf.q_len]; wr_omega)]
        exact List.mem_append_left _ hzy_tl0
      refine ⟨Mk.delEdge xk, lg', hMk'_val, hMk'_F,
        hχ_del.trans hχ, hor_del.trans hor,
        fun v => (NodeMap.delEdge_isNode_iff hMk.1 xk hE2 hnf v).trans (hnode v),
        fun u v => (BaseMap.delEdge_baseAdj_iff hMk xk hnonreal u v).trans (hadj u v),
        hVcard_del.trans hVcard,
        fun hall z => hall_lab hall (eDel z).1,
        fun i => by
          have := hlab_pres (eDel i).1
          have hi : (lg'.equiv i).1 = (lg.equiv (eDel i).1).1 := Fin.ext (hlg'_eq i)
          rw [hi]; exact this,
        hlt_next.2, by rw [fillSlice_length, hval_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        by_cases hm : z ∈ (q.drop lo).take (hi - lo)
        · rw [fillSlice_getD_mem (by rw [hval_len]; exact hz) hm]; exact hval_lt _ (hxk_eq ▸ hzx_lt)
        · rw [fillSlice_getD_not_mem hm]; exact hval_lt z hz
      · intro z hz
        have hnot_sl : z.1 ∉ (q.drop lo).take (hi - lo) := fun hm => by
          have hz_lo : z.1 ∈ q.take lo := by
            rw [q_take_split_slice htl0_le_lo (by rw [hf.q_len]; wr_omega)]; exact List.mem_append_left _ hz
          exact q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; wr_omega) hz_lo hm
        rw [fillSlice_getD_not_mem hnot_sl]; exact hval_tl0 z hz
      · intro a b
        rw [hval_eval a, hval_eval b, hsf_del a b, hxk_t2]
        split_ifs with ha hb hb
        · simp only [true_iff]; exact Or.inl (ha.symm.trans hb)
        · rw [hval_sf xk (eDel b).1]
          constructor
          · intro hxb; exact Or.inr (Or.inr ⟨ha, hxb⟩)
          · rintro (hab | ⟨hxa, _⟩ | ⟨_, hxb⟩)
            · exact absurd (ha.trans hab) hb
            · exact absurd (hxa.trans ha.symm) (hxk_t2 ▸ hnf)
            · exact hxb
        · rw [hval_sf (eDel a).1 xk]
          constructor
          · intro hax; exact Or.inr (Or.inl ⟨hax.symm, hb⟩)
          · rintro (hab | ⟨hxa, _⟩ | ⟨hya, _⟩)
            · exact absurd (hb.trans hab.symm) ha
            · exact hxa.symm
            · exact absurd hya ha
        · rw [hval_sf (eDel a).1 (eDel b).1]
          constructor
          · intro hab; exact Or.inl hab
          · rintro (hab | ⟨_, hyb⟩ | ⟨hya, _⟩)
            · exact hab
            · exact absurd hyb hb
            · exact absurd hya ha
      · intro z hz
        rw [hhi_eq] at hz
        have hnot_lo : z.1 ∉ q.take lo := fun h => by
          apply hz; rw [q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_left _ h
        have hdz : dk.getD z.1 0 = 0 := hdead_out z (hlo_eq.symm ▸ hnot_lo)
        have hspec := (markEdgeDead_spec hMk.1.1 lg xk).2.1 z
        refine hspec.mpr ⟨hdz, fun hse => hz ?_⟩
        simpa using hse_in_hi (lg.equiv.symm ⟨z, hdz⟩) hse
      · intro a b ha_out
        rw [hhi_eq] at ha_out
        have ha_eq : (lg'.equiv a).1 = (lg.equiv (eDel a).1).1 := Fin.ext (hlg'_eq a)
        have hb_eq : (lg'.equiv b).1 = (lg.equiv (eDel b).1).1 := Fin.ext (hlg'_eq b)
        rw [ha_eq, hb_eq]
        have ha_not_lo : (lg.equiv (eDel a).1).1.1 ∉ q.take lo := fun h => by
          apply ha_out; rw [ha_eq, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_left _ h
        have ha_not_slice : (lg.equiv (eDel a).1).1.1 ∉ (q.drop lo).take (hi - lo) := fun h => by
          apply ha_out; rw [ha_eq, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]
          exact List.mem_append_right _ h
        have ha_not_yk : ¬ Mk.SameFace yk (eDel a).1 := fun h => ha_not_slice ((hslice_iff_yk _).mpr h)
        have ha_not_xk : ¬ Mk.SameFace xk (eDel a).1 := fun h => by
          have hmf := (hsf_out (eDel a).1 xk (hlo_eq.symm ▸ ha_not_lo)).mp h.symm
          exact ha_not_lo ((hlo_closed _ _ hmf).mpr (hxk_eq ▸ hzx_in_prev))
        rw [hsf_del a b]
        have hiff : (Mk.SameFace (eDel a).1 (eDel b).1 ∨
            (Mk.SameFace xk (eDel a).1 ∧ Mk.SameFace (Mk.t2 xk) (eDel b).1) ∨
            (Mk.SameFace (Mk.t2 xk) (eDel a).1 ∧ Mk.SameFace xk (eDel b).1)) ↔
            Mk.SameFace (eDel a).1 (eDel b).1 := by
          rw [hxk_t2]
          exact ⟨fun h => h.elim id (fun h => h.elim (fun ⟨hx, _⟩ => (ha_not_xk hx).elim)
            (fun ⟨hy, _⟩ => (ha_not_yk hy).elim)), Or.inl⟩
        rw [hiff]
        exact hsf_out (eDel a).1 (eDel b).1 (hlo_eq.symm ▸ ha_not_lo)
      · intro i
        obtain ⟨z, hz⟩ := hface_surv i
        by_cases hxz : Mk.SameFace xk z
        · obtain ⟨w, hw⟩ := delEdge_merged_face_survives hMk.1.1 xk hE2 hnf
          refine ⟨w, ?_⟩
          rw [hval_eval w]
          rcases hw with hwx | hwy
          · have hny : ¬ Mk.SameFace yk (eDel w).1 := fun h => hnf (hxk_t2 ▸ (hwx.trans h.symm))
            simp only [hny, ↓reduceIte]
            exact ((hval_sf (eDel w).1 z).mpr (hwx.symm.trans hxz)).trans hz
          · rw [hxk_t2] at hwy
            have hwy' : Mk.SameFace yk (eDel w).1 := hwy
            simp only [hwy', ↓reduceIte]
            exact ((hval_sf xk z).mpr hxz).trans hz
        · have hz_ns : ¬ Mk.SameEdge xk z := by
            intro hse
            rcases (Mk.toMap.sameEdge_iff hMk.1.1).mp hse with rfl | rfl | rfl | rfl
            · exact hxz (Mk.toMap.sameFace_refl xk)
            · exact hxz (Mk.toMap.sameFace_t0 xk)
            · exact hyk_not_face i (by rw [← hxk_t2]; exact hz)
            · exact hyk_not_face i (((hval_sf yk (Mk.t0 (Mk.t2 xk))).mpr
                (hxk_t2 ▸ Mk.toMap.sameFace_t0 _)).trans hz)
          let z' : Fin (Mk.delEdge xk).F := eDel.symm ⟨z, hz_ns⟩
          have hz'_coe : (eDel z').1 = z := by simp [z', eDel]
          have hny : ¬ Mk.SameFace yk z := fun h => hyk_not_face i (((hval_sf yk z).mpr h).trans hz)
          refine ⟨z', ?_⟩
          rw [hval_eval z', hz'_coe]; simp only [hny, ↓reduceIte]
          exact hz
      · intro i z hz
        rw [hval_eval z] at hz
        by_cases hzy_f : Mk.SameFace yk (eDel z).1
        · simp only [hzy_f, ↓reduceIte] at hz
          have ha_x : Mk.AppearsAround xk (ωs i) := hface_app i xk hz
          exact delEdge_appearsAround_merged_any hMk.1 xk hE2 hnf (Or.inr (hxk_t2 ▸ hzy_f)) (hω_nd i) ha_x
        · simp only [hzy_f, ↓reduceIte] at hz
          by_cases hzx_f : Mk.SameFace xk (eDel z).1
          · have hxk_val : vk.getD (lg.equiv xk).1.1 0 = faceId.getD (faces i).1 0 :=
              ((hval_sf xk (eDel z).1).mpr hzx_f).trans hz
            have ha_x : Mk.AppearsAround xk (ωs i) := hface_app i xk hxk_val
            exact delEdge_appearsAround_merged_any hMk.1 xk hE2 hnf (Or.inl hzx_f) (hω_nd i) ha_x
          · exact NodeMap.delEdge_appearsAround_untouched hMk.1 xk hE2 hnf hzx_f (hxk_t2 ▸ hzy_f)
              (hface_app i (eDel z).1 hz)
      · intro _
        rcases hcol_in hal with hA | hB
        · left
          intro a ha_in
          rw [hhi_eq, hlg'_eq a, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append] at ha_in
          have hreal_not_se : ∀ w : Fin Mk.F, Mk.real w = true → ¬ Mk.SameEdge xk w := fun w hrw hse => by
            rcases (Mk.toMap.sameEdge_iff hMk.1.1).mp hse with rfl | rfl | rfl | rfl
            · rw [hnonreal] at hrw; cases hrw
            · rw [(hMk.2.1 xk).1, hnonreal] at hrw; cases hrw
            · rw [(hMk.2.1 xk).2, hnonreal] at hrw; cases hrw
            · rw [(hMk.2.1 _).1, (hMk.2.1 xk).2, hnonreal] at hrw; cases hrw
          rcases ha_in with ha_lo | ha_sl
          · have hny : ¬ Mk.SameFace yk (eDel a).1 := fun h =>
              q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; wr_omega) ha_lo ((hslice_iff_yk _).mpr h)
            rcases hA (eDel a).1 (hlo_eq.symm ▸ ha_lo) with ⟨i, hi_eq⟩ | ⟨w, haw, hrw⟩
            · left; refine ⟨i, ?_⟩; rw [hval_eval a]; simp only [hny, ↓reduceIte]; exact hi_eq
            · right
              let w' : Fin (Mk.delEdge xk).F := eDel.symm ⟨w, hreal_not_se w hrw⟩
              have hw'_coe : (eDel w').1 = w := by simp [w', eDel]
              refine ⟨w', (hsf_del a w').mpr (Or.inl (hw'_coe.symm ▸ haw)), ?_⟩
              change Mk.real (eDel w').1 = true; rw [hw'_coe]; exact hrw
          · have hay : Mk.SameFace yk (eDel a).1 := (hslice_iff_yk (eDel a).1).mp ha_sl
            rcases hA xk (hlo_eq.symm ▸ (hxk_eq ▸ hzx_in_prev)) with ⟨i, hi_eq⟩ | ⟨w, hxw, hrw⟩
            · left; refine ⟨i, ?_⟩; rw [hval_eval a]; simp only [hay, ↓reduceIte]; exact hi_eq
            · right
              let w' : Fin (Mk.delEdge xk).F := eDel.symm ⟨w, hreal_not_se w hrw⟩
              have hw'_coe : (eDel w').1 = w := by simp [w', eDel]
              refine ⟨w', (hsf_del a w').mpr (Or.inr (Or.inr ⟨hxk_t2 ▸ hay, hw'_coe.symm ▸ hxw⟩)), ?_⟩
              change Mk.real (eDel w').1 = true; rw [hw'_coe]; exact hrw
        · right
          intro a b ha_in hb_in
          rw [hhi_eq, hlg'_eq a, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append] at ha_in
          rw [hhi_eq, hlg'_eq b, q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega), List.mem_append] at hb_in
          rw [hsf_del a b, hxk_t2]
          rcases ha_in with ha_lo | ha_sl <;> rcases hb_in with hb_lo | hb_sl
          · exact Or.inl (hB (eDel a).1 (eDel b).1 (hlo_eq.symm ▸ ha_lo) (hlo_eq.symm ▸ hb_lo))
          · exact Or.inr (Or.inl ⟨hB xk (eDel a).1 (hlo_eq.symm ▸ (hxk_eq ▸ hzx_in_prev)) (hlo_eq.symm ▸ ha_lo),
              (hslice_iff_yk (eDel b).1).mp hb_sl⟩)
          · exact Or.inr (Or.inr ⟨(hslice_iff_yk (eDel a).1).mp ha_sl,
              hB xk (eDel b).1 (hlo_eq.symm ▸ (hxk_eq ▸ hzx_in_prev)) (hlo_eq.symm ▸ hb_lo)⟩)
          · exact Or.inl (((hslice_iff_yk (eDel a).1).mp ha_sl).symm.trans ((hslice_iff_yk (eDel b).1).mp hb_sl))
    · rw [applyForestState_succ_neg hst hal]
      dsimp only
      have hlo_eq : forestPrefix tl0 orbHi k = orbLo.getD k 0 := forestPrefix_eq_lo hf (by wr_omega)
      have hhi_eq : forestPrefix tl0 orbHi (k + 1) = orbHi.getD k 0 := rfl
      have hlo_lt_hi : orbLo.getD k 0 < orbHi.getD k 0 := (hf.slice_bounds k (by wr_omega)).1
      have hhi_le : orbHi.getD k 0 ≤ M.F := (hf.slice_bounds k (by wr_omega)).2
      have hnot_hi_to_lo : ∀ z : Fin M.F, z.1 ∉ q.take (orbHi.getD k 0) → z.1 ∉ q.take (orbLo.getD k 0) :=
        fun z hz h => hz (by rw [q_take_split_slice hlo_lt_hi.le (by rw [hf.q_len]; wr_omega)]; exact List.mem_append_left _ h)
      exact ⟨Mk, lg, hMk, hMkF, hχ, hor, hnode, hadj, hVcard, hall_lab, hlab_pres, ht1_lt,
        hval_len, hval_lt, hval_tl0, hval_sf,
        fun z hz => hdead_out z (hlo_eq.symm ▸ hnot_hi_to_lo z (hhi_eq ▸ hz)),
        fun a b ha => hsf_out a b (hlo_eq.symm ▸ hnot_hi_to_lo _ (hhi_eq ▸ ha)),
        hface_surv, hface_app, fun hgt => absurd hgt hal⟩

end MinorDecomp
