/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleDet
public import MinorDecomp.Nest.BandAlgoLetterKindLemmas
public import MinorDecomp.Nest.BandAlgoLetterBuildMath
public import MinorDecomp.Nest.BandAlgoPasteMath
public import MinorDecomp.Nest.Lemma107PlanarCore
public import MinorDecomp.Nest.Lemma107LetterRev
public import MinorDecomp.Nest.Lemma107LetterGivenIso
public import MinorDecomp.Nest.DiskPaste
public import MinorDecomp.Wall.Lemma131PeelHelpers
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a letter band, from the program's map: the steps both kinds share

The host of a crosscap or of a handle (Lemma 10.7 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*) is a skeleton with pieces
pasted into its faces. The pieces are the far sides of the sources and the near side of the traced
sphere. The mathematics (`letterCrossHost`, `letterHandleHost`) cuts with `NodeMap.splitSide` and
pastes with `NodeMap.pasteSimpleFace`, and only says that a host exists. The programs
(`letterCrossHostDet`, `letterHandleHostDet`) cut with `lcPeelDet` and paste with `lcPasteNDet`,
which number the flags in a fixed way. To show that the program's host is a host, we follow the
proof of the mathematics step by step with the program's objects. This file gives the steps that are
the same for both kinds.

1. *A paste* (`lcPasteNDet_spec`). When the two faces read the same labels, `lcPasteNDet` is
   the paste `NodeMap.pasteN`. We give its two embeddings with their values, which are the flag
   maps that the program returns, and all the facts the proofs use.
2. *A cut* (`lcPeelDet_spec`). The map `lcPeelDet M C f` is isomorphic to `M.splitSide C f`. The
   isomorphism sends a kept flag to the number in the table of the program, and the sealing flag
   to the flag that the program returns. The side table of the program reads the side
   (`lcPeelDet_side`), and the new face meets the old faces of the side as the cut of the
   mathematics does (`lcCut_in_sameFace`, `lcCut_in_ne_bdry`, `lcCut_in_app`).
3. *The flag at which the near side is pasted* (`lcAlignFlag_spec`). The face of the near side
   reads a list `L` in one of two directions, and the opening face of the skeleton reads `L`
   backwards. The program finds the start of the opening face and checks the next node. In both
   directions it returns a flag that reads the opening face.
4. *The sphere* (`LetterHost.ofTransportIso`). The mathematics builds the host for the sphere moved
   along an isomorphism. A host for the moved sphere is a host for the sphere.
5. *The cells* (`finRange_filter_map`, `farCell_eq`). The mathematics lists the cells of a piece
   by a test on `Fin` and moves a cell to the face of one of its two faces on the far side. The
   program lists them by a test on numbers and reads the face from its tables. These lemmas
   turn the first list into the second.
-/

namespace MinorDecomp.LetterHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## 1. A paste -/

/-- When the two faces have the same length and the face of the piece is simple, `lcPasteNDet` is
the paste `NodeMap.pasteN` with its two flag maps. -/
theorem lcPasteNDet_eq {M₁ M₂ : NodeMap} (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (h1 : M₁.IsClosed)
    (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) :
    lcPasteNDet M₁ M₂ x₁.1 x₂.1 =
      (M₁.pasteN M₂ x₁ x₂ h1 h2 hL hS₂, M₁.pasteInLN x₁, M₁.pasteInRN M₂ x₁ x₂) := by
  have h : ∃ (hx1 : x₁.1 < M₁.F) (hx2 : x₂.1 < M₂.F), M₁.IsClosed ∧ M₂.IsClosed ∧
      M₁.faceLength ⟨x₁.1, hx1⟩ = M₂.faceLength ⟨x₂.1, hx2⟩ ∧ M₂.IsSimpleFace ⟨x₂.1, hx2⟩ :=
    ⟨x₁.2, x₂.2, h1, h2, hL, hS₂⟩
  unfold lcPasteNDet
  rw [dite_eq_left h]

/-- **A paste of the program** (`pasteSimpleFace_ex` of `LetterHandleHostPaste`, with the paste
`lcPasteNDet` of the program). When the two faces read the same labels and share only their
nodes, the paste has two embeddings whose values are the two flag maps that `lcPasteNDet`
returns, and it has all the facts that the proofs of the hosts use. -/
theorem lcPasteNDet_spec {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    {r : NodeMap × (ℕ → ℕ) × (ℕ → ℕ)} (hr : lcPasteNDet M₁ M₂ x₁.1 x₂.1 = r)
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hlabs : M₁.faceLabs x₁ = M₂.faceLabs x₂)
    (hdisj : ∀ v, M₁.IsNode v → M₂.IsNode v → some v ∈ M₁.faceLabs x₁) :
    ∃ (inL : ∀ f : Fin M₁.F, ¬ M₁.SameFace x₁ f → Fin r.1.F)
      (inR : ∀ f : Fin M₂.F, ¬ M₂.SameFace x₂ f → Fin r.1.F),
      (∀ f hf, (inL f hf).1 = r.2.1 f.1) ∧ (∀ f hf, (inR f hf).1 = r.2.2 f.1) ∧
      r.1.IsValid ∧
      r.1.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
      (r.1.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable) ∧
      (∀ v, r.1.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
      (∀ f hf, r.1.faceLabs (inL f hf) = M₁.faceLabs f ∧
        (M₁.IsSimpleFace f → r.1.IsSimpleFace (inL f hf)) ∧
        ∀ ps, M₁.AppearsAround f ps → r.1.AppearsAround (inL f hf) ps) ∧
      (∀ f hf, r.1.faceLabs (inR f hf) = M₂.faceLabs f ∧
        (M₂.IsSimpleFace f → r.1.IsSimpleFace (inR f hf)) ∧
        ∀ ps, M₂.AppearsAround f ps → r.1.AppearsAround (inR f hf) ps) ∧
      (∀ a ha b hb, r.1.SameFace (inL a ha) (inL b hb) ↔ M₁.SameFace a b) ∧
      (∀ a ha b hb, r.1.SameFace (inR a ha) (inR b hb) ↔ M₂.SameFace a b) ∧
      (∀ a ha b hb, ¬ r.1.SameFace (inL a ha) (inR b hb)) := by
  have hL : M₁.faceLength x₁ = M₂.faceLength x₂ := by
    have := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hr' : r = (M₁.pasteN M₂ x₁ x₂ h1.1 h2.1 hL hS₂, M₁.pasteInLN x₁, M₁.pasteInRN M₂ x₁ x₂) :=
    hr.symm.trans (lcPasteNDet_eq x₁ x₂ h1.1 h2.1 hL hS₂)
  subst hr'
  obtain ⟨_, hvL, hvR, hval, hχ, hori, hnode, hfL, hfR, hSFL, hSFR, hSFLR, _, _⟩ :=
    pasteN_by_faceLabs h1 h2 hS₁ hS₂ hlabs hdisj
  exact ⟨_, _, hvL, hvR, hval, hχ, hori, hnode,
    fun f hf => ⟨(hfL f hf).1, (hfL f hf).2, fun _ ha => NodeMap.renumber_appearsAround _
      (pasteSimpleFace_appearsAround_L_aux h1 h2 hS₂ hL hf ha)⟩,
    fun f hf => ⟨(hfR f hf).1, (hfR f hf).2, fun _ ha => NodeMap.renumber_appearsAround _
      (NodeMap.pasteSimpleFace_appearsAround_R h1.1 h2.1 hL hS₂ hf ha)⟩,
    hSFL, hSFR, hSFLR⟩

/-! ## 2. A cut -/

private theorem alignCycleBySideDet_eq' {M : Map} {C : List (Fin M.F)} {f_side : Fin M.F}
    {side : List ℕ} (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z) :
    alignCycleBySideDet M C side = M.alignCycleToSide C f_side := by
  unfold alignCycleBySideDet Map.alignCycleToSide
  apply List.map_congr_left
  intro c _
  by_cases hc : M.SameFaceSide C f_side c
  · rw [ite_eq_left ((hside c).mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc ((hside c).mp h)), ite_eq_right hc]

/-- **A cut of the program.** The map `lcPeelDet M C f` is isomorphic to `M.splitSide C f`. Its
side mask marks the side of `f`, a kept flag `z` goes to the number `otn z` of the table of the
program, and the sealing flag goes to the flag that the program returns. -/
theorem lcPeelDet_spec {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) :
    (∀ z : Fin M.F, (lcPeelDet M C f_side).2.1.getD z.1 0 = 1 ↔
      M.toMap.SameFaceSide C f_side z) ∧
    ∃ ψ : NodeMapIso (M.splitSide hM hχ C hC f_side) (lcPeelDet M C f_side).1,
      (∀ z hz, (ψ.e (M.toMap.splitIn hM.1 hχ C hC f_side z hz)).1 =
        (lcPeelDet M C f_side).2.2.1.getD z.1 0) ∧
      (ψ.e (M.toMap.splitBdryFlag hM.1 hχ C hC f_side)).1 = (lcPeelDet M C f_side).2.2.2 := by
  classical
  have hside := LetterKind.lcSideMaskDet_getD_eq_one M.toMap C f_side
  have hC'0 : 0 < (M.toMap.alignCycleToSide C f_side).length := by
    rw [Map.alignCycleToSide_length]; exact hC.1
  have hpl : lcPeelDet M C f_side =
      (concretePeelMap M (M.toMap.alignCycleToSide C f_side)
        (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap C f_side)),
      lcSideMaskDet M.toMap C f_side, oldToNewTable M.toMap (lcSideMaskDet M.toMap C f_side),
      (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap C f_side)).idxOf
        (M.t2 ((M.toMap.alignCycleToSide C f_side)[0]'hC'0))) := by
    unfold lcPeelDet
    simp only [alignCycleBySideDet_eq' hside, List.getD_eq_getElem _ _ hC'0]
  rw [hpl]
  refine ⟨hside, (peelMapDetIso hM hχ hC f_side _ hside).symm, fun z hz => ?_, ?_⟩
  · -- a kept flag goes to its number in the table
    have hv := LetterKind.peelMapDetIso_symm_val hM hχ hC f_side _ hside
      (M.toMap.splitIn hM.1 hχ C hC f_side z hz)
    rw [Map.splitOut_splitIn] at hv
    have hlt : (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap C f_side)).idxOf z <
        (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap C f_side)).length := by
      rw [← hv]; exact ((peelMapDetIso hM hχ hC f_side _ hside).symm.e _).2
    exact hv.trans (oldToNewTable_getD_eq M.toMap _ z (List.idxOf_lt_length_iff.mp hlt)).symm
  · -- the sealing flag
    have h0 : normCycleFlag M.toMap C f_side ⟨0, hC.1⟩ =
        (M.toMap.alignCycleToSide C f_side)[0]'hC'0 := by
      simp only [Map.alignCycleToSide, normCycleFlag, List.getElem_map, onChosenSide]
      by_cases h1 : M.SameFaceSide C f_side (C[0]'hC.1)
      · have h1' : M.SameFaceSide C (C[0]'hC.1) f_side := h1.symm
        simp [h1, h1']
      · have h1' : ¬ M.SameFaceSide C (C[0]'hC.1) f_side := fun h => h1 h.symm
        simp [h1, h1']
    have hv := LetterKind.peelMapDetIso_symm_val hM hχ hC f_side _ hside
      (M.toMap.splitBdryFlag hM.1 hχ C hC f_side)
    have hb : M.toMap.splitOut hM.1 hχ C hC f_side (M.toMap.splitBdryFlag hM.1 hχ C hC f_side) =
        M.t2 ((M.toMap.alignCycleToSide C f_side)[0]'hC'0) := by
      have h := Map.splitSide_bdryFace_iterate hM.1 hχ hC (side := f_side) 0
      rw [Function.iterate_zero_apply] at h
      rw [h, ← h0]
      simp only [Nat.zero_mod]
    rw [hb] at hv
    exact hv

/-- The flags of a cut, moved along an isomorphism `ψ` of the cut to another map: a flag of the
kept side is not on the sealing face, two flags of the kept side share a face when they did before,
and a face of the kept side reads the same labels. These are the facts the proofs of the hosts use
for the far and near pieces. -/
theorem lcCut_in_ne_bdry {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) {side : Fin M.F} {P : NodeMap}
    (ψ : NodeMapIso (M.splitSide hM hχ C hC side) P) (k : ℕ) {f : Fin M.F}
    (hf : onChosenSide M.toMap C side f) :
    ¬ P.SameFace (ψ.e ((M.splitSide hM hχ C hC side).faceStep^[k]
        (M.toMap.splitBdryFlag hM.1 hχ C hC side)))
      (ψ.e (M.toMap.splitIn hM.1 hχ C hC side f (Or.inl hf))) := fun h =>
  (Map.splitSide_bdryFace_iff hM.1 hχ hC _).mp
    (((M.splitSide hM hχ C hC side).toMap.sameFace_faceStep_iterate _ k).trans
      ((ψ.sameFace_iff _ _).mp h))
    (by rw [Map.splitOut_splitIn]; exact hf)

theorem lcCut_in_sameFace {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) {side : Fin M.F} {P : NodeMap}
    (ψ : NodeMapIso (M.splitSide hM hχ C hC side) P) {f₁ f₂ : Fin M.F}
    (h₁ : onChosenSide M.toMap C side f₁) (h₂ : onChosenSide M.toMap C side f₂) :
    P.SameFace (ψ.e (M.toMap.splitIn hM.1 hχ C hC side f₁ (Or.inl h₁)))
        (ψ.e (M.toMap.splitIn hM.1 hχ C hC side f₂ (Or.inl h₂))) ↔ M.SameFace f₁ f₂ :=
  (ψ.sameFace_iff _ _).trans <|
    (Map.splitSide_sameFace_inSide hM.1 hχ hC (by rw [Map.splitOut_splitIn]; exact h₁)).trans
      (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])

theorem lcCut_in_app {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) {side : Fin M.F} {P : NodeMap}
    (ψ : NodeMapIso (M.splitSide hM hχ C hC side) P) {f : Fin M.F}
    (hf : onChosenSide M.toMap C side f) {ω : List ℕ} (happ : M.AppearsAround f ω) :
    P.AppearsAround (ψ.e (M.toMap.splitIn hM.1 hχ C hC side f (Or.inl hf))) ω :=
  (ψ.appearsAround_iff _ _).mpr (NodeMap.splitSide_appearsAround_inSide hM hχ hC hf happ)

/-- A flag of the kept side does not depend on the proof that it is kept. -/
theorem splitIn_congr {M : Map} {hM : M.IsClosed} {hχ : M.eulerChar = 2} {C : List (Fin M.F)}
    {hC : M.IsCycle C} {side : Fin M.F} {z z' : Fin M.F} (h : z = z')
    (hz : onChosenSide M C side z ∨ M.OnCycle C z) (hz' : onChosenSide M C side z' ∨ M.OnCycle C z') :
    M.splitIn hM hχ C hC side z hz = M.splitIn hM hχ C hC side z' hz' := by
  subst h; rfl

/-! ## 3. The flag at which the near side is pasted -/

private theorem faceLength_le_F {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    M.faceLength x ≤ M.F := by
  classical
  rw [← hM.card_faceOrbit_eq_faceLength x, Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_injective
    (fun y : {y : Fin M.F // M.SameFaceOrbit x y} => y.1) Subtype.val_injective
  simpa using hle

/-- Two rotations of a list without repeats that start with the same entry are equal. -/
private theorem rotate_eq_of_head? {L : List ℕ} (hnd : L.Nodup) {i j : ℕ}
    (h : (L.rotate i).head? = (L.rotate j).head?) : L.rotate i = L.rotate j := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]; simp
  rw [← List.rotate_mod L i, ← List.rotate_mod L j] at h ⊢
  rw [List.head?_rotate (Nat.mod_lt _ hpos), List.head?_rotate (Nat.mod_lt _ hpos),
    List.getElem?_eq_getElem (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos),
    Option.some.injEq, hnd.getElem_inj_iff] at h
  rw [h]

/-- Moving the first entry to the end and reading backwards keeps the first entry. -/
private theorem head?_reverse_rotate_one (l : List ℕ) :
    ((l.rotate 1).reverse).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [show (a :: t).rotate 1 = (t ++ [a]).rotate 0 from List.rotate_cons_succ _ _ _]
    simp

private theorem head?_eq_getD {l : List ℕ} (h : l ≠ []) : l.head? = some (l.getD 0 0) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

/-- In a list without repeats of length at least `3`, the second entry is not the last one. So
the list and its reading backwards from its first entry differ in the second entry. -/
private theorem getD_one_ne_of_rotate {t : List ℕ} {a : ℕ} (hnd : (a :: t).Nodup)
    (h2 : 2 ≤ t.length) : (a :: t).getD 1 0 ≠ (((a :: t).rotate 1).reverse).getD 1 0 := by
  obtain ⟨b, u, rfl⟩ : ∃ b u, t = b :: u := by
    cases t with
    | nil => simp at h2
    | cons b u => exact ⟨b, u, rfl⟩
  have hu : u ≠ [] := by rintro rfl; simp at h2
  have hb : b ∉ u := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hrev : ((a :: b :: u).rotate 1).reverse = a :: (u.reverse ++ [b]) := by
    rw [show (a :: b :: u).rotate 1 = ((b :: u) ++ [a]).rotate 0 from List.rotate_cons_succ _ _ _]
    simp
  rw [hrev]
  obtain ⟨c, w, hw⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu)
  have hc : c ∈ u := by rw [← List.mem_reverse, hw]; exact List.mem_cons_self
  rw [hw]
  intro h
  simp at h
  exact hb (by rw [h]; exact hc)

/-- The list behind the choice of `lcAlignFlag`. Let `L` have no repeats and length at least `3`,
let `T` read `L` backwards, and let `L'` read `L` forwards or backwards and start like `T`. If the
second entries of `L'` and `T` agree, then `L'` is `T`. If they do not, then `L'` read backwards
from its first entry is `T`. -/
private theorem align_lists {L T L' : List ℕ} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (hT : ∃ s, T = L.reverse.rotate s)
    (hL' : (∃ r, L' = L.rotate r) ∨ ∃ r, L' = L.reverse.rotate r)
    (hhead : L'.head? = T.head?) :
    (L'.getD 1 0 = T.getD 1 0 → L' = T) ∧
      (L'.getD 1 0 ≠ T.getD 1 0 → (L'.rotate 1).reverse = T) := by
  obtain ⟨s, rfl⟩ := hT
  have hndr : L.reverse.Nodup := List.nodup_reverse.mpr hnd
  rcases hL' with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · -- `L'` reads `L` forwards: read backwards from its start, it is a rotation of `L.reverse`
    -- with the start of `T`, so it is `T`, and the second entries differ
    have hT' : ((L.rotate r).rotate 1).reverse = L.reverse.rotate s := by
      rw [List.rotate_rotate, List.reverse_rotate]
      apply rotate_eq_of_head? hndr
      rw [← List.reverse_rotate, ← List.rotate_rotate, head?_reverse_rotate_one, hhead]
    refine ⟨fun h1 => absurd h1 ?_, fun _ => hT'⟩
    rw [← hT']
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (l := L.rotate r) (by
      intro h; have := congrArg List.length h
      simp only [List.length_rotate, List.length_nil] at this; wr_omega)
    have hlen : t.length + 1 = L.length := by
      have := congrArg List.length ht
      simp only [List.length_rotate, List.length_cons] at this; wr_omega
    rw [ht]
    exact getD_one_ne_of_rotate (by rw [← ht]; exact List.nodup_rotate.mpr hnd) (by wr_omega)
  · -- `L'` reads `L` backwards: it is a rotation of `L.reverse` with the start of `T`
    have heq := rotate_eq_of_head? hndr hhead
    exact ⟨fun _ => heq, fun h => absurd (by rw [heq]) h⟩

/-- The value of `lcAlignFlag` when the program has found a flag with the first label. -/
private theorem lcAlignFlag_of_start {M : NodeMap} (hM : M.IsValid) {z : Fin M.F}
    (hS : M.IsSimpleFace z) {L T : List ℕ} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (hz : (∃ r, M.faceLabs z = (L.rotate r).map some) ∨
      ∃ r, M.faceLabs z = ((L.rotate r).reverse).map some)
    (hT : ∃ s, T = L.reverse.rotate s) (j0 : ℕ)
    (hj0 : M.lab (M.faceStep^[j0] z) = some (T.getD 0 0)) :
    let y := M.faceStep^[j0] z
    ∃ x : Fin M.F,
      x.1 = (if M.lab (M.faceStep y) = some (T.getD 1 0) then y.1 else (M.t1 y).1) ∧
      M.SameFace z x ∧ M.IsSimpleFace x ∧ M.faceLabs x = T.map some := by
  intro y
  have hy_labs : M.faceLabs y = (M.faceLabs z).rotate j0 := faceLabs_rotate' hM z j0
  have hy_simple : M.IsSimpleFace y := isSimpleFace_rotate' hM hS j0
  have hy_sf : M.SameFace z y := M.toMap.sameFace_faceStep_iterate z j0
  -- the list `L'` that the face reads from `y`
  obtain ⟨L', hL'_eq, hL'⟩ : ∃ L', M.faceLabs y = L'.map some ∧
      ((∃ r, L' = L.rotate r) ∨ ∃ r, L' = L.reverse.rotate r) := by
    rw [hy_labs]
    rcases hz with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨(L.rotate r).rotate j0, by rw [hr]; exact (List.map_rotate _ _ _).symm,
        Or.inl ⟨r + j0, List.rotate_rotate _ _ _⟩⟩
    · exact ⟨(L.rotate r).reverse.rotate j0, by rw [hr]; exact (List.map_rotate _ _ _).symm,
        Or.inr ⟨L.length - r % L.length + j0, by rw [List.reverse_rotate, List.rotate_rotate]⟩⟩
  have hL'len : L'.length = L.length := by
    rcases hL' with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> simp
  have hTlen : T.length = L.length := by obtain ⟨s, rfl⟩ := hT; simp
  have hlab_get : ∀ i, i < L.length → M.lab (M.faceStep^[i] y) = some (L'.getD i 0) := by
    intro i hi
    have hfl : (M.faceLabs y).length = L.length := by rw [hL'_eq, List.length_map, hL'len]
    have h1 : (M.faceLabs y)[i]'(by wr_omega) = M.lab (M.faceStep^[i] y) := by
      simp [NodeMap.faceLabs, Map.faceFlags]
    rw [← h1, List.getElem_of_eq hL'_eq, List.getElem_map, List.getD_eq_getElem _ _ (by wr_omega)]
  have hhead : L'.head? = T.head? := by
    have h0 := hlab_get 0 (by wr_omega)
    rw [Function.iterate_zero_apply, hj0, Option.some.injEq] at h0
    rw [head?_eq_getD (List.ne_nil_of_length_pos (by wr_omega)),
      head?_eq_getD (List.ne_nil_of_length_pos (by wr_omega)), h0]
  obtain ⟨hsame, hdiff⟩ := align_lists hnd h3 hT hL' hhead
  have hnext : M.lab (M.faceStep y) = some (L'.getD 1 0) := by
    simpa using hlab_get 1 (by wr_omega)
  by_cases hc : L'.getD 1 0 = T.getD 1 0
  · refine ⟨y, ?_, hy_sf, hy_simple, ?_⟩
    · rw [ite_eq_left (by rw [hnext, hc])]
    · rw [hL'_eq, hsame hc]
  · refine ⟨M.t1 y, ?_, hy_sf.trans (M.toMap.sameFace_t1 y), letterSimpleFace_t1 hM hy_simple, ?_⟩
    · rw [ite_eq_right (by rw [hnext]; simpa using hc)]
    · rw [letterFaceLabs_t1 hM, hL'_eq, ← List.map_rotate, ← List.map_reverse, hdiff hc]

/-- **The flag at which the near side is pasted.** Let the face of a simple flag `z` read a list
`L` without repeats, of length at least `3`, forwards or backwards, and let `T` read `L`
backwards. Then `lcAlignFlag` at the first two entries of `T` gives a flag of the face of `z`
that reads `T`. -/
theorem lcAlignFlag_spec {M : NodeMap} (hM : M.IsValid) {z : Fin M.F} (hS : M.IsSimpleFace z)
    {L T : List ℕ} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (hz : (∃ r, M.faceLabs z = (L.rotate r).map some) ∨
      ∃ r, M.faceLabs z = ((L.rotate r).reverse).map some)
    (hT : ∃ s, T = L.reverse.rotate s) :
    ∃ x : Fin M.F, x.1 = lcAlignFlag M z (T.getD 0 0) (T.getD 1 0) ∧ M.SameFace z x ∧
      M.IsSimpleFace x ∧ M.faceLabs x = T.map some := by
  classical
  have hTlen : T.length = L.length := by obtain ⟨s, rfl⟩ := hT; simp
  -- the first entry of `T` is a label of the face of `z`
  have haL : T.getD 0 0 ∈ L := by
    have hmem : T.getD 0 0 ∈ T := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    obtain ⟨s, rfl⟩ := hT
    rwa [List.mem_rotate, List.mem_reverse] at hmem
  have ha_face : some (T.getD 0 0) ∈ M.faceLabs z := by
    rcases hz with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [hr]
    · exact List.mem_map_of_mem (List.mem_rotate.mpr haL)
    · exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_rotate.mpr haL))
  obtain ⟨y0, hy0, hy0lab⟩ := List.mem_map.mp ha_face
  obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_ofFn.mp hy0
  have hjF : j < M.F := lt_of_lt_of_le hj (faceLength_le_F hM.1 z)
  -- the program finds a step that carries this label
  have hfind : M.lab (M.faceStep^[lcFindFaceRot M z M.F (T.getD 0 0)] z) = some (T.getD 0 0) := by
    unfold lcFindFaceRot
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun r => M.lab (M.faceStep^[r] z) == some (T.getD 0 0))).mpr
        ⟨j, List.mem_range.mpr hjF, by simpa using hy0lab⟩)
    rw [hr0, Option.getD_some]
    simpa using List.find?_some hr0
  exact lcAlignFlag_of_start hM hS hnd h3 hz hT _ hfind

/-! ## 4. The sphere -/

/-- **A host for a moved sphere is a host for the sphere.** The mathematics builds the host for
the sphere moved along an isomorphism of its map (`BandSphere.transportIso`). The moved sphere
has the same closed inside, core and top list, so the same rendition is a host for the sphere. -/
noncomputable def _root_.MinorDecomp.LetterHost.ofTransportIso {S : Society} {n : ℕ}
    {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n} {A : NodeMap}
    (e : NodeMapIso sph.M A) {ℓ : SurfaceLetter}
    (H : LetterHost S Z Vout Eout (sph.transportIso e) ℓ) : LetterHost S Z Vout Eout sph ℓ :=
  H.transportSph (BandSphere.transportIso_coreV sph e).symm
    (BandSphere.transportIso_coreE sph e).symm (BandSphere.transportIso_topList sph e).symm

theorem _root_.MinorDecomp.LetterHost.ofTransportIso_host {S : Society} {n : ℕ}
    {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n} {A : NodeMap}
    (e : NodeMapIso sph.M A) {ℓ : SurfaceLetter}
    (H : LetterHost S Z Vout Eout (sph.transportIso e) ℓ) :
    (LetterHost.ofTransportIso e H).host = H.host ∧ (LetterHost.ofTransportIso e H).hole.1 = H.hole.1 :=
  ⟨rfl, rfl⟩

/-! ## 5. The cells of the host -/

/-- A filter of `List.finRange n`, mapped, is the same filter of `List.range n`, mapped, when the
tests and the maps agree at each index. The mathematics lists the cells over `Fin n`, and the
programs over the numbers below `n`. -/
theorem finRange_filter_map {α : Type*} {n : ℕ} (b : Fin n → Bool) (q : ℕ → Bool) (g : Fin n → α)
    (g' : ℕ → α) (hbq : ∀ k : Fin n, b k = q k.1) (hg : ∀ k : Fin n, b k = true → g k = g' k.1) :
    ((List.finRange n).filter b).map g = ((List.range n).filter q).map g' := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map,
    List.filter_congr (p := q ∘ fun x : Fin n => (x : ℕ)) (q := b) fun k _ => (hbq k).symm]
  exact List.map_congr_left fun k hk => hg k (List.of_mem_filter hk)

/-- An entry of a table over `List.finRange n`. -/
theorem getD_finRange_map {n : ℕ} (g : Fin n → ℕ) (k : Fin n) :
    ((List.finRange n).map g).getD k.1 0 = g k := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The kept side of a cut, read from the side table of the program. -/
theorem lcPeelDet_side {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (side z : Fin M.F) :
    (lcPeelDet M C side).2.1.getD z.1 0 = 1 ↔ onChosenSide M.toMap C side z :=
  ((lcPeelDet_spec hM hχ hC side).1 z).trans ⟨bs_symm, bs_symm⟩

open Classical in
/-- **A cell of a far side, moved to the host.** The mathematics moves the cell to the face of
`faceA` when `faceA` is on the far side, and else to the face of `faceB`. The program reads the
side table at `faceA` and moves the cell by the flag table and the lift `mp`. -/
theorem farCell_eq {M P : NodeMap} (c : Cell) (a b : Fin M.F) (onS : Fin M.F → Prop)
    (side otn : List ℕ) (mp : ℕ → ℕ) (hside : ∀ z, side.getD z.1 0 = 1 ↔ onS z)
    (hab : onS a ∨ onS b) (emb : ∀ z, onS z → Fin P.F)
    (hemb : ∀ z h, (emb z h).1 = mp (otn.getD z.1 0)) :
    (if hA : onS a then { c with face := (emb a hA).1 }
      else if hB : onS b then { c with face := (emb b hB).1 } else c) =
      Cell.mk c.ports c.verts c.edges
        (mp (otn.getD (if side.getD a.1 0 = 1 then a.1 else b.1) 0)) := by
  by_cases hA : onS a
  · rw [dite_eq_left hA, ite_eq_left ((hside a).mpr hA), hemb]
  · rw [dite_eq_right hA, dite_eq_left (hab.resolve_left hA),
      ite_eq_right (fun h => hA ((hside a).mp h)), hemb]

end

end MinorDecomp.LetterHostCert
