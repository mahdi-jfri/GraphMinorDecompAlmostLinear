/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertCycles
public import MinorDecomp.Nest.BandAlgoPlanarKind
public import MinorDecomp.Nest.BandAlgoLetterHostCert
public import MinorDecomp.Nest.L107ChildPeelLabN
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 5 Helper Lemmas for Planar Lemma 10.7 (`BandAlgoPlanarCertSpheresHelpers`)

Mask-bit equalities, `oldToNewTable` bounds, `onChosenSide` closure, and cycle lifting
across `NodeMap.splitSide`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.LetterHostCert


public lemma lcPeelDet_otn_lt {M : NodeMap} {C : List (Fin M.F)} {f_side : Fin M.F}
    (hpos : 0 < (lcPeelDet M C f_side).1.F) (z : ℕ) :
    (lcPeelDet M C f_side).2.2.1.getD z 0 < (lcPeelDet M C f_side).1.F := by
  unfold lcPeelDet
  exact oldToNewTable_lt hpos z

private lemma foldl_mark_bits (xs : List ℕ) (acc : List ℕ)
    (hacc : ∀ i < acc.length, acc.getD i 0 = 0 ∨ acc.getD i 0 = 1) :
    ∀ i < (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) acc).length,
      (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) acc).getD i 0 = 0 ∨
      (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) acc).getD i 0 = 1 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    refine ih _ fun i hi => ?_
    by_cases hx : x < acc.length
    · rw [ite_eq_left hx] at hi ⊢
      have hi' : i < acc.length := by simpa using hi
      rw [List.getD_eq_getElem _ _ hi, List.getElem_set]
      by_cases hxi : x = i
      · rw [ite_eq_left hxi]; exact Or.inr rfl
      · rw [ite_eq_right hxi, ← List.getD_eq_getElem _ _ hi']; exact hacc i hi'
    · rw [ite_eq_right hx] at hi ⊢; exact hacc i hi

private lemma foldl_flags_bits (M : NodeMap) (pred : ℕ → Prop) [DecidablePred pred]
    (zs : List ℕ) (acc : List ℕ)
    (hacc : ∀ i < acc.length, acc.getD i 0 = 0 ∨ acc.getD i 0 = 1) :
    ∀ i < (zs.foldl (fun a z => if pred z then
        let c := M.labN z
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a else a) acc).length,
      (zs.foldl (fun a z => if pred z then
        let c := M.labN z
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a else a) acc).getD i 0 = 0 ∨
      (zs.foldl (fun a z => if pred z then
        let c := M.labN z
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a else a) acc).getD i 0 = 1 := by
  induction zs generalizing acc with
  | nil => exact hacc
  | cons z rest ih =>
    simp only [List.foldl_cons]
    refine ih _ fun i hi => ?_
    by_cases hp : pred z
    · rw [ite_eq_left hp] at hi ⊢
      by_cases hc : M.labN z = 0
      · rw [ite_eq_left hc] at hi ⊢; exact hacc i hi
      · rw [ite_eq_right hc] at hi ⊢
        by_cases hlt : M.labN z - 1 < acc.length
        · rw [ite_eq_left hlt] at hi ⊢
          have hi' : i < acc.length := by simpa using hi
          rw [List.getD_eq_getElem _ _ hi, List.getElem_set]
          by_cases hxi : M.labN z - 1 = i
          · rw [ite_eq_left hxi]; exact Or.inr rfl
          · rw [ite_eq_right hxi, ← List.getD_eq_getElem _ _ hi']; exact hacc i hi'
        · rw [ite_eq_right hlt] at hi ⊢; exact hacc i hi
    · rw [ite_eq_right hp] at hi ⊢; exact hacc i hi

private lemma foldl_cells_bits (cells : List Cell) (f : Cell → List ℕ) (pred : ℕ → Prop)
    [DecidablePred pred] (ks : List ℕ) (acc : List ℕ)
    (hacc : ∀ i < acc.length, acc.getD i 0 = 0 ∨ acc.getD i 0 = 1) :
    ∀ i < (ks.foldl (fun a k => if pred k then
        (f (cells.getD k ⟨[], [], [], 0⟩)).foldl
          (fun b v => if v < b.length then b.set v 1 else b) a else a) acc).length,
      (ks.foldl (fun a k => if pred k then
        (f (cells.getD k ⟨[], [], [], 0⟩)).foldl
          (fun b v => if v < b.length then b.set v 1 else b) a else a) acc).getD i 0 = 0 ∨
      (ks.foldl (fun a k => if pred k then
        (f (cells.getD k ⟨[], [], [], 0⟩)).foldl
          (fun b v => if v < b.length then b.set v 1 else b) a else a) acc).getD i 0 = 1 := by
  induction ks generalizing acc with
  | nil => exact hacc
  | cons k rest ih =>
    simp only [List.foldl_cons]
    refine ih _ fun i hi => ?_
    by_cases hp : pred k
    · rw [ite_eq_left hp] at hi ⊢; exact foldl_mark_bits _ _ hacc i hi
    · rw [ite_eq_right hp] at hi ⊢; exact hacc i hi

private lemma replicate_zero_bits (N : ℕ) :
    ∀ i < (List.replicate N 0).length,
      (List.replicate N 0).getD i 0 = 0 ∨ (List.replicate N 0).getD i 0 = 1 := fun i hi => by
  rw [List.getD_eq_getElem _ _ hi, List.getElem_replicate]; exact Or.inl rfl

public section

/-- Any 0/1 list of length `N` whose `1`-positions are `X` equals `setMask N X`. -/
theorem list_eq_setMask_of_bits (N : ℕ) (X : Set ℕ) (l : List ℕ)
    (hlen : l.length = N)
    (hbits : ∀ i < N, l.getD i 0 = 0 ∨ l.getD i 0 = 1)
    (hiff : ∀ i < N, l.getD i 0 = 1 ↔ i ∈ X) :
    l = setMask N X := by
  classical
  apply List.ext_getElem
  · simp [setMask, hlen]
  · intro i h1 h2
    have hi : i < N := hlen ▸ h1
    rw [← List.getD_eq_getElem l 0 h1]
    simp only [setMask, List.getElem_ofFn]
    by_cases hm : i ∈ X
    · rw [ite_eq_left hm]; exact (hiff i hi).mpr hm
    · rw [ite_eq_right hm]
      rcases hbits i hi with h0 | h1'
      · exact h0
      · exact absurd ((hiff i hi).mp h1') hm

end

public lemma bandInsideVertMaskDet_eq_setMask {G : Graph} {n : ℕ} (B : BandSphere G n)
    (i : Fin (3 * n + 2)) (sideMask faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔
      onChosenSide B.M.toMap (B.Γ i) B.fOpen z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    bandInsideVertMaskDet G.n B.M sideMask B.cells faceAs (B.D i) = setMask G.n (B.insideV i) := by
  obtain ⟨hlen, hiff⟩ := bandInsideVertMaskDet_spec B i sideMask faceAs hside hfaceAs
  refine list_eq_setMask_of_bits G.n (B.insideV i) _ hlen (fun v hv => ?_) hiff
  unfold bandInsideVertMaskDet
  exact foldl_mark_bits _ _ (foldl_cells_bits _ _ _ _ _ (foldl_flags_bits _ _ _ _ (replicate_zero_bits G.n)))
    v (by simpa [bandInsideVertMaskDet] using hlen.symm ▸ hv)

public lemma bandInsideEdgeMaskDet_eq_setMask {G : Graph} {n : ℕ} (B : BandSphere G n)
    (i : Fin (3 * n + 2)) (sideMask faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔
      onChosenSide B.M.toMap (B.Γ i) B.fOpen z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    bandInsideEdgeMaskDet G.m sideMask B.cells faceAs (B.D i) = setMask G.m (B.insideE i) := by
  obtain ⟨hlen, hiff⟩ := bandInsideEdgeMaskDet_spec B i sideMask faceAs hside hfaceAs
  refine list_eq_setMask_of_bits G.m (B.insideE i) _ hlen (fun e he => ?_) hiff
  unfold bandInsideEdgeMaskDet
  exact foldl_mark_bits _ _ (foldl_cells_bits _ _ _ _ _ (replicate_zero_bits G.m))
    e (by simpa [bandInsideEdgeMaskDet] using hlen.symm ▸ he)

public lemma bandCoreVertMaskDet_eq_setMask {G : Graph} {n : ℕ} (B : BandSphere G n)
    (sideMask onC faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔
      onChosenSide B.M.toMap (B.Γ (BandSphere.top n)) B.fOpen z)
    (honC : ∀ z : Fin B.M.F, onC.getD z.1 0 = 1 ↔
      B.M.OnCycle (B.Γ (BandSphere.top n)) z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    bandCoreVertMaskDet G.n B.M sideMask onC B.cells faceAs = setMask G.n B.coreV := by
  obtain ⟨hlen, hiff⟩ := bandCoreVertMaskDet_spec B sideMask onC faceAs hside honC hfaceAs
  refine list_eq_setMask_of_bits G.n B.coreV _ hlen (fun v hv => ?_) hiff
  unfold bandCoreVertMaskDet
  exact foldl_cells_bits _ _ _ _ _ (foldl_flags_bits _ _ _ _ (replicate_zero_bits G.n))
    v (by simpa [bandCoreVertMaskDet] using hlen.symm ▸ hv)

public lemma bandCoreEdgeMaskDet_eq_setMask {G : Graph} {n : ℕ} (B : BandSphere G n)
    (sideMask faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔
      onChosenSide B.M.toMap (B.Γ (BandSphere.top n)) B.fOpen z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    bandCoreEdgeMaskDet G.m sideMask B.cells faceAs = setMask G.m B.coreE := by
  obtain ⟨hlen, hiff⟩ := bandCoreEdgeMaskDet_spec B sideMask faceAs hside hfaceAs
  refine list_eq_setMask_of_bits G.m B.coreE _ hlen (fun e he => ?_) hiff
  unfold bandCoreEdgeMaskDet
  exact foldl_cells_bits _ _ _ _ _ (replicate_zero_bits G.m)
    e (by simpa [bandCoreEdgeMaskDet] using hlen.symm ▸ he)

/-- If every flag `c` of `Γ₁` has both `c` and `t2 c` in `onChosenSide M C side`, then any flag
`z` with `M.OnCycle Γ₁ z` has both `z` and `t2 z` in `onChosenSide M C side`. -/
public theorem onChosenSide_of_onCycle {M : Map} (hM : M.IsClosed) {C Γ₁ : List (Fin M.F)}
    {side : Fin M.F}
    (hΓ₁ : ∀ c ∈ Γ₁, onChosenSide M C side c ∧ onChosenSide M C side (M.t2 c))
    {z : Fin M.F} (hz : M.OnCycle Γ₁ z) :
    onChosenSide M C side z ∧ onChosenSide M C side (M.t2 z) := by
  obtain ⟨c, hc, hse⟩ := hz
  have hstep : ∀ a b : Fin M.F, Relation.EqvGen M.eStep a b →
      ((onChosenSide M C side a ∧ onChosenSide M C side (M.t2 a)) ↔
       (onChosenSide M C side b ∧ onChosenSide M C side (M.t2 b))) := by
    intro a b h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · constructor
        · rintro ⟨h1, h2⟩
          refine ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) h1, ?_⟩
          rw [← hM.t0_t2]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) h2
        · rintro ⟨h1, h2⟩
          refine ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) h1, ?_⟩
          rw [← hM.t0_t2] at h2
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) h2
      · constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [hM.t2_t2]; exact h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨by rw [hM.t2_t2] at h2; exact h2, h1⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hstep c z (Map.sameEdge_iff_eqvGen.mp hse)).mp (hΓ₁ c hc)

/-- Lifting an `OnCycle`-equivalent simple cycle across `M.splitSide` preserves `IsCycle`,
`OnCycle`, and vertex labels. -/
public theorem splitSide_lift_cycle {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (side : Fin M.F)
    {Γ₁ Γ₂ : List (Fin M.F)}
    (hΓ₁_in : ∀ c ∈ Γ₁, onChosenSide M.toMap C side c ∧ onChosenSide M.toMap C side (M.t2 c))
    (hΓ₂_cyc : M.toMap.IsCycle Γ₂)
    (honC : ∀ z : Fin M.F, M.toMap.OnCycle Γ₂ z ↔ M.toMap.OnCycle Γ₁ z) :
    let S := M.splitSide hM hχ C hC side
    let hΓ₂_in : ∀ c ∈ Γ₂, onChosenSide M.toMap C side c ∧ onChosenSide M.toMap C side (M.t2 c) :=
      fun c hc => onChosenSide_of_onCycle hM.1 hΓ₁_in ((honC c).mp ⟨c, hc, M.toMap.sameEdge_refl c⟩)
    let Γ₁' := Γ₁.pmap (fun c hc => M.toMap.splitIn hM.1 hχ C hC side c (Or.inl (hΓ₁_in c hc).1)) (fun _ h => h)
    let Γ₂' := Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ C hC side c (Or.inl (hΓ₂_in c hc).1)) (fun _ h => h)
    S.toMap.IsCycle Γ₂' ∧
    (∀ x : Fin S.F, S.toMap.OnCycle Γ₂' x ↔ S.toMap.OnCycle Γ₁' x) ∧
    (Γ₂'.map fun x => S.lab x) = (Γ₂.map fun c => M.lab c) := by
  dsimp only [NodeMap.splitSide]
  let hMc : M.toMap.IsClosed := hM.1
  let Sm := M.toMap.splitSide hMc hχ C hC side
  let hΓ₂_in : ∀ c ∈ Γ₂, onChosenSide M.toMap C side c ∧ onChosenSide M.toMap C side (M.t2 c) :=
    fun c hc => onChosenSide_of_onCycle hMc hΓ₁_in ((honC c).mp ⟨c, hc, M.toMap.sameEdge_refl c⟩)
  let Γ₁' : List (Fin Sm.F) := Γ₁.pmap (fun c hc => M.toMap.splitIn hMc hχ C hC side c (Or.inl (hΓ₁_in c hc).1)) (fun _ h => h)
  let Γ₂' : List (Fin Sm.F) := Γ₂.pmap (fun c hc => M.toMap.splitIn hMc hχ C hC side c (Or.inl (hΓ₂_in c hc).1)) (fun _ h => h)
  have honC_t0 : ∀ r : Fin M.F, M.toMap.OnCycle C r ↔ M.toMap.OnCycle C (M.t0 r) := fun r =>
    ⟨fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (M.toMap.sameEdge_t0 r)⟩,
     fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (M.toMap.sameEdge_t0 r).symm⟩⟩
  have honC_t2 : ∀ r : Fin M.F, M.toMap.OnCycle C r ↔ M.toMap.OnCycle C (M.t2 r) := fun r =>
    ⟨fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (M.toMap.sameEdge_t2 r)⟩,
     fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (M.toMap.sameEdge_t2 r).symm⟩⟩
  have hse_iff : ∀ a b : Fin Sm.F, Sm.SameEdge a b ↔
      M.toMap.SameEdge (M.toMap.splitOut hMc hχ C hC side a) (M.toMap.splitOut hMc hχ C hC side b) := by
    intro a b
    constructor
    · intro h
      have hgen := Map.sameEdge_iff_eqvGen.mp h
      clear h
      apply Map.sameEdge_iff_eqvGen.mpr
      induction hgen with
      | rel u v huv =>
        apply Relation.EqvGen.rel
        rcases huv with rfl | rfl
        · exact Or.inl (Map.splitSide_t0_out hMc hχ hC u)
        · exact Or.inr (Map.splitSide_t2_out hMc hχ hC u)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      have hgen := Map.sameEdge_iff_eqvGen.mp h
      clear h
      have hlift : ∀ u v : Fin M.F, Relation.EqvGen M.eStep u v →
          ∀ (x y : Fin Sm.F), M.toMap.splitOut hMc hχ C hC side x = u →
            M.toMap.splitOut hMc hχ C hC side y = v → Sm.SameEdge x y := by
        intro u v huv
        induction huv with
        | rel u' v' h' =>
          intro x y hx hy
          rcases h' with rfl | rfl
          · have hxy : y = Sm.t0 x := Map.splitOut_injective hMc hχ hC (by
              rw [hy, Map.splitSide_t0_out hMc hχ hC x, hx])
            rw [hxy]; exact Sm.sameEdge_t0 x
          · have hxy : y = Sm.t2 x := Map.splitOut_injective hMc hχ hC (by
              rw [hy, Map.splitSide_t2_out hMc hχ hC x, hx])
            rw [hxy]; exact Sm.sameEdge_t2 x
        | refl _ =>
          intro x y hx hy
          have hxy : x = y := Map.splitOut_injective hMc hχ hC (hx.trans hy.symm)
          rw [hxy]; exact Sm.sameEdge_refl y
        | symm _ _ _ ih => intro x y hx hy; exact (ih y x hy hx).symm
        | trans u' v' w' h1 h2 ih1 ih2 =>
          intro x y hx hy
          have hv_mem : onChosenSide M.toMap C side v' ∨ M.toMap.OnCycle C v' := by
            have hstep_mem : ∀ p q : Fin M.F, Relation.EqvGen M.eStep p q →
                ((onChosenSide M.toMap C side p ∨ M.toMap.OnCycle C p) ↔
                 (onChosenSide M.toMap C side q ∨ M.toMap.OnCycle C q)) := by
              intro p q hpq
              induction hpq with
              | rel r s hrs =>
                rcases hrs with rfl | rfl
                · constructor
                  · rintro (h1' | h2')
                    · exact Or.inl (Relation.EqvGen.trans _ _ _
                        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) h1')
                    · exact Or.inr ((honC_t0 r).mp h2')
                  · rintro (h1' | h2')
                    · exact Or.inl (Relation.EqvGen.trans _ _ _
                        (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) h1')
                    · exact Or.inr ((honC_t0 r).mpr h2')
                · by_cases hon : M.toMap.OnCycle C r
                  · exact ⟨fun _ => Or.inr ((honC_t2 r).mp hon), fun _ => Or.inr hon⟩
                  · constructor
                    · rintro (h1' | h2')
                      · exact Or.inl (Relation.EqvGen.trans _ _ _
                          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩))) h1')
                      · exact absurd h2' hon
                    · rintro (h1' | h2')
                      · exact Or.inl (Relation.EqvGen.trans _ _ _
                          (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩)) h1')
                      · exact absurd ((honC_t2 r).mpr h2') hon
              | refl _ => exact Iff.rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ ia ib => exact ia.trans ib
            exact (hstep_mem u' v' h1).mp (hx ▸ Map.splitOut_mem hMc hχ hC x)
          let m : Fin Sm.F := M.toMap.splitIn hMc hχ C hC side v' hv_mem
          exact (ih1 x m hx (Map.splitOut_splitIn hMc hχ hC v' hv_mem)).trans
            (ih2 m y (Map.splitOut_splitIn hMc hχ hC v' hv_mem) hy)
      exact hlift _ _ hgen a b rfl rfl
  have hΓ₂'_len : Γ₂'.length = Γ₂.length := List.length_pmap
  have hget2 : ∀ (i : Fin Γ₂'.length),
      M.toMap.splitOut hMc hχ C hC side Γ₂'[i] = Γ₂[i.1]'(hΓ₂'_len ▸ i.2) := fun i => by
    change M.toMap.splitOut hMc hχ C hC side (Γ₂.pmap _ _)[i.1] = _
    rw [List.getElem_pmap, Map.splitOut_splitIn]
  have hcyc : Sm.IsCycle Γ₂' := by
    refine ⟨hΓ₂'_len.symm ▸ hΓ₂_cyc.1, fun i j hij => ?_, fun i j hij => ?_, fun i => ?_⟩
    · have hi : i.1 < Γ₂.length := hΓ₂'_len ▸ i.2
      have hj : j.1 < Γ₂.length := hΓ₂'_len ▸ j.2
      have hij' : (⟨i.1, hi⟩ : Fin Γ₂.length) ≠ ⟨j.1, hj⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Map.splitSide_sameVertex_iff hMc hχ hC, hget2 i, hget2 j]
      exact hΓ₂_cyc.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij'
    · have hi : i.1 < Γ₂.length := hΓ₂'_len ▸ i.2
      have hj : j.1 < Γ₂.length := hΓ₂'_len ▸ j.2
      have hij' : (⟨i.1, hi⟩ : Fin Γ₂.length) ≠ ⟨j.1, hj⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      rw [hse_iff, hget2 i, hget2 j]
      exact hΓ₂_cyc.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij'
    · have hi : i.1 < Γ₂.length := hΓ₂'_len ▸ i.2
      rw [Map.splitSide_sameVertex_iff hMc hχ hC, Map.splitSide_t0_out hMc hχ hC, hget2 i]
      have hnxt : M.toMap.splitOut hMc hχ C hC side (Γ₂'[(i.1 + 1) % Γ₂'.length]'(Nat.mod_lt _ (hΓ₂'_len.symm ▸ hΓ₂_cyc.1))) =
          Γ₂[(i.1 + 1) % Γ₂.length]'(Nat.mod_lt _ hΓ₂_cyc.1) := by
        have h1 := hget2 ⟨(i.1 + 1) % Γ₂'.length, Nat.mod_lt _ (hΓ₂'_len.symm ▸ hΓ₂_cyc.1)⟩
        simpa [hΓ₂'_len] using h1
      rw [hnxt]
      exact hΓ₂_cyc.2.2.2 ⟨i.1, hi⟩
  have hon_iff : ∀ x : Fin Sm.F, Sm.OnCycle Γ₂' x ↔ Sm.OnCycle Γ₁' x := by
    intro x
    have h1 : Sm.OnCycle Γ₁' x ↔ M.toMap.OnCycle Γ₁ (M.toMap.splitOut hMc hχ C hC side x) := by
      constructor
      · rintro ⟨w, hw, hse⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hw
        refine ⟨c, hc, ?_⟩
        have := (hse_iff _ _).mp hse
        rwa [Map.splitOut_splitIn] at this
      · rintro ⟨c, hc, hse⟩
        refine ⟨M.toMap.splitIn hMc hχ C hC side c (Or.inl (hΓ₁_in c hc).1),
          List.mem_pmap.mpr ⟨c, hc, rfl⟩, (hse_iff _ _).mpr ?_⟩
        rwa [Map.splitOut_splitIn]
    have h2 : Sm.OnCycle Γ₂' x ↔ M.toMap.OnCycle Γ₂ (M.toMap.splitOut hMc hχ C hC side x) := by
      constructor
      · rintro ⟨w, hw, hse⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hw
        refine ⟨c, hc, ?_⟩
        have := (hse_iff _ _).mp hse
        rwa [Map.splitOut_splitIn] at this
      · rintro ⟨c, hc, hse⟩
        refine ⟨M.toMap.splitIn hMc hχ C hC side c (Or.inl (hΓ₂_in c hc).1),
          List.mem_pmap.mpr ⟨c, hc, rfl⟩, (hse_iff _ _).mpr ?_⟩
        rwa [Map.splitOut_splitIn]
    rw [h2, h1, honC]
  have hlab : (Γ₂'.map fun x => M.lab (M.toMap.splitOut hMc hχ C hC side x)) =
      (Γ₂.map fun c => M.lab c) := by
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hΓ₂'_len])
    intro i h1 h2
    have hi' : i < Γ₂'.length := by simpa [List.length_map] using h1
    rw [List.getElem_map, List.getElem_map]
    exact congrArg M.lab (hget2 ⟨i, hi'⟩)
  exact ⟨hcyc, hon_iff, hlab⟩

/-! ## 2. Generic Single-Opening Sphere Certification (`lpPeelSphereDet_cert`) -/

public lemma ofEq_e_val' {M₁ M₂ : NodeMap} (h : M₁ = M₂) (z : Fin M₁.F) :
    ((NodeMapIso.ofEq h).e z).1 = z.1 := by
  cases h; rfl

public theorem splitSide_eq_of_side_val {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) {f₁ f₂ : Fin M.F} (hf : f₁.1 = f₂.1) :
    M.splitSide hM hχ C hC f₁ = M.splitSide hM hχ C hC f₂ := by
  have : f₁ = f₂ := Fin.ext hf
  subst this; rfl


end MinorDecomp
