module

public import MinorDecomp.Maps.Faces
public import MinorDecomp.Plane.EdgeOps
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Edge contraction on closed maps and node maps

Thin specialization of `Map.contractEdge` (`MinorDecomp/Plane/EdgeOps.lean`) to a non-loop edge
whose two endpoints have degree at least two (`Map.contractSimpleEdge`), together with its lift to
`NodeMap` (`NodeMap.contractSimpleEdge`) where the `τ₀ x` endpoint is unlabeled and absorbed into
the vertex of `x`.
-/

namespace MinorDecomp

public section

namespace Map

section ContractEdge

variable {M : Map} {x : Fin M.F}

theorem not_sameEdge_t1_of_deg (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    ¬ M.SameEdge x (M.t1 x) ∧
    ¬ M.SameEdge x (M.t1 (M.t0 x)) ∧
    ¬ M.SameEdge x (M.t1 (M.t2 x)) ∧
    ¬ M.SameEdge x (M.t1 (M.t0 (M.t2 x))) := by
  have hsameV_t0_t02 : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
    rw [hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x)
  have hnotV_x_t02 : ¬ M.SameVertex x (M.t0 (M.t2 x)) := fun h =>
    hnonloop (h.trans hsameV_t0_t02.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · exact hM.t1_ne x h
    · exact hnonloop ((M.sameVertex_t1 x).trans (by rw [h]))
    · exact hdeg1 h
    · exact hnotV_x_t02 ((M.sameVertex_t1 x).trans (by rw [h]))
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · have hv := (M.sameVertex_t1 (M.t0 x)).symm; rw [h] at hv; exact hnonloop hv
    · exact hM.t1_ne (M.t0 x) h
    · have hv := (M.sameVertex_t1 (M.t0 x)).symm; rw [h] at hv; exact hnonloop ((M.sameVertex_t2 x).trans hv)
    · rw [hM.t0_t2] at h; exact hdeg2 h
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · exact hdeg1 (hM.t1_injective (by rw [hM.t1_t1, h]))
    · exact hnonloop (((M.sameVertex_t2 x).trans (M.sameVertex_t1 (M.t2 x))).trans (by rw [h]))
    · exact hM.t1_ne (M.t2 x) h
    · exact hnotV_x_t02 (((M.sameVertex_t2 x).trans (M.sameVertex_t1 (M.t2 x))).trans (by rw [h]))
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · have hv := (M.sameVertex_t1 (M.t0 (M.t2 x))).symm; rw [h] at hv; exact hnotV_x_t02 hv
    · apply hdeg2
      have h' : M.t1 (M.t0 x) = M.t0 (M.t2 x) := hM.t1_injective (by rw [hM.t1_t1, h])
      rw [hM.t0_t2] at h'; exact h'
    · have hv := (M.sameVertex_t1 (M.t0 (M.t2 x))).symm; rw [h] at hv; exact hnotV_x_t02 ((M.sameVertex_t2 x).trans hv)
    · exact hM.t1_ne (M.t0 (M.t2 x)) h

private theorem two_le_card_eStep_of_deg (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    2 ≤ Nat.card (Quot M.eStep) := by
  have hns := (not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2).1
  have hne : Quot.mk M.eStep x ≠ Quot.mk M.eStep (M.t1 x) := fun h =>
    hns (sameEdge_iff_eqvGen.mpr (Quot.eq.mp h))
  let f : Fin 2 → Quot M.eStep := fun i =>
    if i.1 = 0 then Quot.mk M.eStep x else Quot.mk M.eStep (M.t1 x)
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  simpa using Nat.card_le_card_of_injective f hinj

/-- Contract the non-loop edge of `x` (with both endpoints of degree ≥ 2), delegating to
`Map.contractEdge` (`MinorDecomp/Plane/EdgeOps.lean`). -/
noncomputable abbrev contractSimpleEdge (M : Map) (_hM : M.IsClosed) (x : Fin M.F)
    (_hnonloop : ¬ M.SameVertex x (M.t0 x))
    (_hdeg1 : M.t1 x ≠ M.t2 x) (_hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) : Map :=
  M.contractEdge x

/-- The original flag in `M` corresponding to a flag of `M.contractSimpleEdge ...`. -/
noncomputable def contractVal (M : Map) (_hM : M.IsClosed) (x : Fin M.F)
    (i : Fin (M.contractEdge x).F) : Fin M.F :=
  (M.contractEdgeEquiv x i).1

/-- The flag in `M.contractSimpleEdge ...` corresponding to a surviving flag `z` of `M`. -/
noncomputable def contractFlag (M : Map) (_hM : M.IsClosed) (x z : Fin M.F)
    (hz : ¬ M.SameEdge x z) : Fin (M.contractEdge x).F :=
  (M.contractEdgeEquiv x).symm ⟨z, hz⟩

theorem contractVal_injective (hM : M.IsClosed) (x : Fin M.F) :
    Function.Injective (M.contractVal hM x) := fun _ _ h =>
  (M.contractEdgeEquiv x).injective (Subtype.ext h)

@[simp] theorem contractVal_contractFlag (hM : M.IsClosed) (x z : Fin M.F)
    (hz : ¬ M.SameEdge x z) :
    M.contractVal hM x (M.contractFlag hM x z hz) = z :=
  congrArg Subtype.val (Equiv.apply_symm_apply (M.contractEdgeEquiv x) ⟨z, hz⟩)

theorem contractSimpleEdge_val_t0 (hM : M.IsClosed) (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t0 i) =
      M.t0 (M.contractVal hM x i) :=
  M.contractEdgeEquiv_t0 x i

theorem contractSimpleEdge_val_t2 (hM : M.IsClosed) (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t2 i) =
      M.t2 (M.contractVal hM x i) :=
  M.contractEdgeEquiv_t2 x i

theorem contractSimpleEdge_isClosed (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).IsClosed :=
  (contractEdge_of_nonLoop hM x (two_le_card_eStep_of_deg hM hnonloop hdeg1 hdeg2) hnonloop).1

theorem contractSimpleEdge_sameFace_iff (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i j : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).SameFace i j ↔
      M.SameFace (M.contractVal hM x i) (M.contractVal hM x j) :=
  contractEdge_sameFace_iff hM x i j

theorem contractSimpleEdge_sameVertex_iff (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i j : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).SameVertex i j ↔
      M.SameVertex (M.contractVal hM x i) (M.contractVal hM x j) ∨
      ((M.SameVertex x (M.contractVal hM x i) ∨ M.SameVertex (M.t0 x) (M.contractVal hM x i)) ∧
       (M.SameVertex x (M.contractVal hM x j) ∨ M.SameVertex (M.t0 x) (M.contractVal hM x j))) := by
  have h := (contractEdge_of_nonLoop hM x
    (two_le_card_eStep_of_deg hM hnonloop hdeg1 hdeg2) hnonloop).2.2.1 i j
  refine h.trans ⟨?_, ?_⟩
  · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨Or.inl h1, Or.inr h2⟩
    · exact Or.inr ⟨Or.inr h1, Or.inl h2⟩
  · rintro (h0 | ⟨h1 | h1, h2 | h2⟩)
    · exact Or.inl h0
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inl (h1.symm.trans h2)

theorem contractSimpleEdge_eulerChar (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).eulerChar = M.eulerChar :=
  (contractEdge_of_nonLoop hM x
    (two_le_card_eStep_of_deg hM hnonloop hdeg1 hdeg2) hnonloop).2.2.2.2.1

theorem contractSimpleEdge_deg_ge_two (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (hdeg : ∀ z, M.t1 z ≠ M.t2 z)
    (i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t1 i ≠
      (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t2 i := by
  intro heq
  let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  have hM' := contractSimpleEdge_isClosed hM hnonloop hdeg1 hdeg2
  have hclosed_pair : ∀ {a b : Fin M'.F}, M'.SameVertex a b →
      (a = i ∨ a = M'.t2 i) → (b = i ∨ b = M'.t2 i) := by
    intro a b hab
    rw [sameVertex_iff_eqvGen] at hab
    have hstep : ∀ {u v : Fin M'.F}, M'.vStep u v →
        ((u = i ∨ u = M'.t2 i) ↔ (v = i ∨ v = M'.t2 i)) := by
      intro u v huv
      rcases huv with rfl | rfl
      · constructor
        · rintro (rfl | rfl)
          · exact Or.inr heq
          · exact Or.inl (by rw [← heq, hM'.t1_t1])
        · intro hv
          rcases hv with h | h
          · exact Or.inr (by have h' := congrArg M'.t1 h; rw [hM'.t1_t1] at h'; exact h'.trans heq)
          · exact Or.inl (by rw [← heq] at h; exact hM'.t1_injective h)
      · constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (hM'.t2_t2 i)
        · rintro (h | h)
          · exact Or.inr (by rw [← h, hM'.t2_t2])
          · exact Or.inl (hM'.t2_injective h)
    have hiff : (a = i ∨ a = M'.t2 i) ↔ (b = i ∨ b = M'.t2 i) := by
      induction hab with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ h => exact hstep h
    exact hiff.mp
  by_cases hse : ¬ M.SameEdge x (M.t1 (M.contractVal hM x i))
  · have ht1 : M.contractVal hM x (M'.t1 i) = M.t1 (M.contractVal hM x i) :=
      M.contractEdgeEquiv_t1_of_not_sameEdge x i hse
    have ht2 : M.contractVal hM x (M'.t2 i) = M.t2 (M.contractVal hM x i) :=
      M.contractEdgeEquiv_t2 x i
    exact hdeg _ (ht1.symm.trans ((congrArg (M.contractVal hM x) heq).trans ht2))
  · push Not at hse
    have hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
    have hns_t2 : ¬ M.SameEdge x (M.t2 (M.t1 x)) := fun h =>
      hns.1 (h.trans (M.sameEdge_t2 (M.t1 x)).symm)
    have hvi : M.SameVertex x (M.contractVal hM x i) ∨
        M.SameVertex (M.t0 x) (M.contractVal hM x i) := by
      rw [sameEdge_iff hM] at hse
      set z := M.contractVal hM x i
      have ht1i : M.SameVertex (M.t1 z) z := (M.sameVertex_t1 z).symm
      rcases hse with h | h | h | h
      · exact Or.inl (by rw [h] at ht1i; exact ht1i)
      · exact Or.inr (by rw [h] at ht1i; exact ht1i)
      · exact Or.inl ((M.sameVertex_t2 x).trans (by rw [h] at ht1i; exact ht1i))
      · exact Or.inr ((by rw [hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x) :
          M.SameVertex (M.t0 x) (M.t0 (M.t2 x))).trans (by rw [h] at ht1i; exact ht1i))
    let a := M.contractFlag hM x (M.t1 x) hns.1
    let b := M.contractFlag hM x (M.t2 (M.t1 x)) hns_t2
    let c := M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1
    have ha : M'.SameVertex i a := (contractSimpleEdge_sameVertex_iff hM hnonloop hdeg1 hdeg2 i a).mpr
      (Or.inr ⟨hvi, Or.inl (by simp [a]; exact M.sameVertex_t1 x)⟩)
    have hb : M'.SameVertex i b := (contractSimpleEdge_sameVertex_iff hM hnonloop hdeg1 hdeg2 i b).mpr
      (Or.inr ⟨hvi, Or.inl (by simp [b]; exact (M.sameVertex_t1 x).trans (M.sameVertex_t2 _))⟩)
    have hc : M'.SameVertex i c := (contractSimpleEdge_sameVertex_iff hM hnonloop hdeg1 hdeg2 i c).mpr
      (Or.inr ⟨hvi, Or.inr (by simp [c]; exact M.sameVertex_t1 (M.t0 x))⟩)
    have hab : a ≠ b := fun h => hM.t2_ne (M.t1 x)
      (by have := congrArg (M.contractVal hM x) h; simp [a, b] at this; exact this.symm)
    have hac : a ≠ c := fun h => hnonloop
      (by have := congrArg (M.contractVal hM x) h; simp [a, c] at this
          exact (M.sameVertex_t1 x).trans (this ▸ (M.sameVertex_t1 (M.t0 x)).symm))
    have hbc : b ≠ c := fun h => hnonloop
      (by have := congrArg (M.contractVal hM x) h; simp [b, c] at this
          exact ((M.sameVertex_t1 x).trans (M.sameVertex_t2 _)).trans
            (this ▸ (M.sameVertex_t1 (M.t0 x)).symm))
    rcases hclosed_pair ha (Or.inl rfl) with ha' | ha' <;>
    rcases hclosed_pair hb (Or.inl rfl) with hb' | hb' <;>
    rcases hclosed_pair hc (Or.inl rfl) with hc' | hc'
    · exact hab (ha'.trans hb'.symm)
    · exact hab (ha'.trans hb'.symm)
    · exact hac (ha'.trans hc'.symm)
    · exact hbc (hb'.trans hc'.symm)
    · exact hbc (hb'.trans hc'.symm)
    · exact hac (ha'.trans hc'.symm)
    · exact hab (ha'.trans hb'.symm)
    · exact hab (ha'.trans hb'.symm)

/-- On a face not containing the contracted edge, `faceStep` is completely unchanged. -/
theorem contractSimpleEdge_faceStep_untouched (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.contractVal hM x i))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.contractVal hM x i)) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceStep i) =
      M.faceStep (M.contractVal hM x i) := by
  set z := M.contractVal hM x i
  have hnot_se : ¬ M.SameEdge x (M.t1 (M.t0 z)) := by
    rw [sameEdge_iff hM]
    have hsf : M.SameFace (M.t1 (M.t0 z)) z :=
      (M.sameFace_t1 (M.t0 z)).symm.trans (M.sameFace_t0 z).symm
    rintro (h | h | h | h)
    · exact hf1 (by rw [h] at hsf; exact hsf)
    · exact hf1 ((M.sameFace_t0 x).trans (by rw [h] at hsf; exact hsf))
    · exact hf2 (by rw [h] at hsf; exact hsf)
    · exact hf2 ((M.sameFace_t0 (M.t2 x)).trans (by rw [h] at hsf; exact hsf))
  change M.contractVal hM x ((M.contractEdge x).t1 ((M.contractEdge x).t0 i)) = M.t1 (M.t0 z)
  have ht0 : M.contractVal hM x ((M.contractEdge x).t0 i) = M.t0 z := M.contractEdgeEquiv_t0 x i
  have ht1 : M.contractVal hM x ((M.contractEdge x).t1 ((M.contractEdge x).t0 i)) =
      M.t1 (M.contractVal hM x ((M.contractEdge x).t0 i)) :=
    M.contractEdgeEquiv_t1_of_not_sameEdge x ((M.contractEdge x).t0 i) (by rw [← ht0] at hnot_se; exact hnot_se)
  rw [ht1, ht0]

/-- On a face not containing the contracted edge, `faceStep^[n]` commutes with `contractVal`. -/
theorem contractSimpleEdge_faceStep_iterate_untouched (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.contractVal hM x i))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.contractVal hM x i)) (n : ℕ) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceStep^[n] i) =
      M.faceStep^[n] (M.contractVal hM x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hsf := M.sameFace_faceStep_iterate (M.contractVal hM x i) n
    rw [contractSimpleEdge_faceStep_untouched hM hnonloop hdeg1 hdeg2
        (by rw [ih]; exact fun h => hf1 (h.trans hsf.symm))
        (by rw [ih]; exact fun h => hf2 (h.trans hsf.symm)), ih]

/-- On a face not containing the contracted edge, `faceLength` is unchanged. -/
theorem contractSimpleEdge_faceLength_untouched (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.contractVal hM x i))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.contractVal hM x i)) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceLength i =
      M.faceLength (M.contractVal hM x i) := by
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceStep^[n] i = i ↔
    M.faceStep^[n] (M.contractVal hM x i) = M.contractVal hM x i
  rw [← (M.contractVal_injective hM x).eq_iff,
      contractSimpleEdge_faceStep_iterate_untouched hM hnonloop hdeg1 hdeg2 hf1 hf2 n]

end ContractEdge

end Map

/-! ## Lifting `contractSimpleEdge` to `NodeMap` -/

namespace NodeMap

/-- Contract a non-loop edge of `x` whose `τ₀ x` endpoint is unlabeled (`M.lab (M.t0 x) = none`),
keeping the label of `x` on the merged vertex. -/
noncomputable abbrev contractSimpleEdge (M : NodeMap) (hM : M.IsClosed) (x : Fin M.F)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) : NodeMap where
  toMap := M.toMap.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  lab i :=
    let z := M.toMap.contractVal hM x i
    if Classical.dec (M.SameVertex (M.t0 x) z) |>.decide then M.lab x else M.lab z

private theorem lab_eq_of_sameVertex_nm {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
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

theorem contractSimpleEdge_isValid {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).IsValid := by
  classical
  let M' := M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2
  have hlab_eval : ∀ i : Fin M'.F, M'.lab i =
      if M.SameVertex (M.t0 x) (M.toMap.contractVal hM.1 x i) then M.lab x
      else M.lab (M.toMap.contractVal hM.1 x i) := by
    intro i; simp [M']
  have hlab_inv : ∀ a b : Fin M'.F, M'.SameVertex a b → M'.lab a = M'.lab b := by
    intro a b hab
    rw [hlab_eval, hlab_eval]
    have hsv := (Map.contractSimpleEdge_sameVertex_iff hM.1 hnonloop hdeg1 hdeg2 a b).mp hab
    split_ifs with ha hb hb
    · rfl
    · rcases hsv with h | ⟨_, h1 | h2⟩
      · exact absurd (ha.trans h) hb
      · exact lab_eq_of_sameVertex_nm hM h1
      · exact absurd h2 hb
    · rcases hsv with h | ⟨h1 | h2, _⟩
      · exact absurd (hb.trans h.symm) ha
      · exact (lab_eq_of_sameVertex_nm hM h1).symm
      · exact absurd h2 ha
    · rcases hsv with h | ⟨h1 | h2, h3 | h4⟩
      · exact lab_eq_of_sameVertex_nm hM h
      · exact (lab_eq_of_sameVertex_nm hM h1).symm.trans (lab_eq_of_sameVertex_nm hM h3)
      · exact absurd h4 hb
      · exact absurd h2 ha
      · exact absurd h2 ha
  refine ⟨Map.contractSimpleEdge_isClosed hM.1 hnonloop hdeg1 hdeg2, ?_, ?_⟩
  · intro i
    exact ⟨hlab_inv _ _ (M'.toMap.sameVertex_t1 i).symm,
           hlab_inv _ _ (M'.toMap.sameVertex_t2 i).symm⟩
  · intro a b v ha hb
    rw [hlab_eval] at ha hb
    refine (Map.contractSimpleEdge_sameVertex_iff hM.1 hnonloop hdeg1 hdeg2 a b).mpr ?_
    split_ifs at ha hb with h1 h2 h2
    · exact Or.inr ⟨Or.inr h1, Or.inr h2⟩
    · exact Or.inr ⟨Or.inr h1, Or.inl (hM.2.2 x _ v ha hb)⟩
    · exact Or.inr ⟨Or.inl (hM.2.2 x _ v hb ha), Or.inr h2⟩
    · exact Or.inl (hM.2.2 _ _ v ha hb)

theorem contractSimpleEdge_isNode_iff {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none) (v : ℕ) :
    (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).IsNode v ↔ M.IsNode v := by
  classical
  have hns := Map.not_sameEdge_t1_of_deg hM.1 hnonloop hdeg1 hdeg2
  constructor
  · rintro ⟨i, hi⟩
    simp only [decide_eq_true_eq] at hi
    split_ifs at hi with h
    · exact ⟨x, hi⟩
    · exact ⟨M.toMap.contractVal hM.1 x i, hi⟩
  · rintro ⟨z, hz⟩
    by_cases hse : ¬ M.SameEdge x z
    · refine ⟨M.toMap.contractFlag hM.1 x z hse, ?_⟩
      simp only [Map.contractVal_contractFlag, decide_eq_true_eq]
      split_ifs with ht0
      · exfalso
        have := (lab_eq_of_sameVertex_nm hM ht0).symm.trans hunlab
        rw [hz] at this; cases this
      · exact hz
    · push Not at hse
      rw [Map.sameEdge_iff hM.1] at hse
      rcases hse with hz' | hz' | hz' | hz'
      · refine ⟨M.toMap.contractFlag hM.1 x (M.t1 x) hns.1, ?_⟩
        have hnot : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
          hnonloop ((M.toMap.sameVertex_t1 x).trans h.symm)
        simp only [Map.contractVal_contractFlag, decide_eq_true_eq, hnot, ↓reduceIte]
        rw [(hM.2.1 x).1, ← hz', hz]
      · rw [hz', hunlab] at hz; cases hz
      · refine ⟨M.toMap.contractFlag hM.1 x (M.t1 x) hns.1, ?_⟩
        have hnot : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
          hnonloop ((M.toMap.sameVertex_t1 x).trans h.symm)
        simp only [Map.contractVal_contractFlag, decide_eq_true_eq, hnot, ↓reduceIte]
        rw [(hM.2.1 x).1, ← (hM.2.1 x).2, ← hz', hz]
      · exfalso
        have hsv : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
          rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 (M.t0 x)
        have := (lab_eq_of_sameVertex_nm hM hsv).symm.trans hunlab
        rw [hz'] at hz; rw [hz] at this; cases this

/-- `AppearsAround` is preserved on every face not containing the contracted edge, provided the
absorbed endpoint `τ₀ x` is unlabeled. -/
theorem contractSimpleEdge_appearsAround_untouched {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none)
    {f₀ : Fin (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.toMap.contractVal hM.1 x f₀))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.toMap.contractVal hM.1 x f₀))
    {ω : List ℕ} (ha : M.AppearsAround (M.toMap.contractVal hM.1 x f₀) ω) :
    (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).AppearsAround f₀ ω := by
  classical
  let M' := M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2
  obtain ⟨f, hff, pos, hmono, hlt, hlab⟩ := ha
  have hnf1 : ¬ M.SameFace x f := fun h => hf1 (h.trans hff.symm)
  have hnf2 : ¬ M.SameFace (M.t2 x) f := fun h => hf2 (h.trans hff.symm)
  have hf_surv : ¬ M.SameEdge x f := by
    rw [Map.sameEdge_iff hM.1]
    rintro (hf | hf | hf | hf)
    · exact hnf1 (by rw [hf]; exact M.toMap.sameFace_refl x)
    · exact hnf1 (by rw [hf]; exact M.toMap.sameFace_t0 x)
    · exact hnf2 (by rw [hf]; exact M.toMap.sameFace_refl _)
    · exact hnf2 (by rw [hf]; exact M.toMap.sameFace_t0 _)
  let f' := M.toMap.contractFlag hM.1 x f hf_surv
  have hsf' : M'.SameFace f₀ f' := by
    refine (Map.contractSimpleEdge_sameFace_iff hM.1 hnonloop hdeg1 hdeg2 f₀ f').mpr ?_
    simpa [f'] using hff
  refine ⟨f', hsf', pos, hmono, ?_, ?_⟩
  · intro i
    have hfl := Map.contractSimpleEdge_faceLength_untouched hM.1 hnonloop hdeg1 hdeg2 (i := f')
      (by simpa [f'] using hnf1) (by simpa [f'] using hnf2)
    simpa [f', hfl] using hlt i
  · intro i
    have hiter := Map.contractSimpleEdge_faceStep_iterate_untouched hM.1 hnonloop hdeg1 hdeg2
      (i := f') (by simpa [f'] using hnf1) (by simpa [f'] using hnf2) (pos i)
    simp only [f', Map.contractVal_contractFlag] at hiter
    have hlab_i : M.lab (M.toMap.contractVal hM.1 x
        ((M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).faceStep^[pos i] f')) = some ω[i] := by
      dsimp only [f']; rw [hiter]; exact hlab i
    have hnot_t0 : ¬ M.SameVertex (M.t0 x) (M.toMap.contractVal hM.1 x
        ((M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).faceStep^[pos i] f')) := by
      intro hsv
      have heq := (lab_eq_of_sameVertex_nm hM hsv).symm.trans hunlab
      rw [hlab_i] at heq
      cases heq
    change (if (Classical.dec (M.SameVertex (M.t0 x) _)).decide then M.lab x else M.lab _) = some ω[i]
    rw [decide_eq_false hnot_t0]
    exact hlab_i

end NodeMap

end

end MinorDecomp
