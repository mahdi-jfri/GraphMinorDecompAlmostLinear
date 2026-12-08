module

public import MinorDecomp.Rim.SquareQuery
public import MinorDecomp.Rim.RimBound
public import MinorDecomp.Grid.MarkedRows
import MinorDecomp.Maps.PasteFace
import MinorDecomp.Maps.ChangeSurface
import MinorDecomp.Society.Peel
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Clearing deep square-grid pockets (Lemma 9.4)

This file formalizes **Lemma 9.4 (Clearing preserves nonplanarity and permitted pairs)**
(Section 9) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **Sphere `NodeMap` gluing primitives:**
   - `NodeMap.restrictLab`: restrict node labels to a predicate while preserving validity.
   - `NodeMap.joinBridge`: bridge-join two valid sphere `NodeMap`s with disjoint label sets.
   - `NodeMap.pasteFace`: paste two valid sphere `NodeMap`s along simple faces of equal length
     with matching corner labels and disjoint interior label sets.
   - `NodeMap.subdivideAndChordTriangle`: replace a non-loop edge `(s₀, s₁)` with a clean simple
     triangular face `(s₀, none, s₁)` while retaining all edges (used in the 2-attachment case).
2. **Planar disk-deletion equivalence (`pocket_disk_deletion_iff_planar`):**
   if `B` is a component of `G - V(L)` for a simple cycle `L` (`|L| ≥ 4`) with `G[B ∪ V(L)]`
   planar, and `X ⊆ A ⊆ B` has `B \ A` connected and no edge from `A` to `V(L)`, then `G - X`
   embeds in the sphere iff `G` embeds in the sphere.
3. **Marked concentric perimeters and `lemma_9_4`:**
   under `RimHypotheses J Ω d b`, deleting the centre `x` of a square-grid pocket in a suffix
   quotient `F / U` preserves nonplanarity of `F` and preserves every permitted pair `(C, E_C, W, E_H)`.
-/

namespace MinorDecomp

/-! ## Section 1: Sphere `NodeMap` gluing primitives -/

private theorem clr_eqvGen_cls {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hstep : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hstep _ _ hr

private theorem clr_eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hstep : ∀ a b, r a b → Relation.EqvGen s (f a) (f b)) {a b : α}
    (h : Relation.EqvGen r a b) : Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel _ _ hr => exact hstep _ _ hr

private theorem clr_lab_sv {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (hsv : M.SameVertex a b) : M.lab a = M.lab b :=
  clr_eqvGen_cls M.lab (fun u v huv => by
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm) (Map.sameVertex_iff_eqvGen.mp hsv)

private theorem clr_sameEdge_ext_old_iff {A : Map} {t1' : Fin (A.F + 4) → Fin (A.F + 4)}
    {a b : Fin A.F} :
    (Map.mk (A.F + 4) A.extT0 t1' A.extT2).SameEdge (A.oldFlag a) (A.oldFlag b) ↔
      A.SameEdge a b := by
  let B : Map := ⟨A.F + 4, A.extT0, t1', A.extT2⟩
  let cls : Fin (A.F + 4) → Option (Quot A.eStep) := fun z =>
    if h : z.1 < A.F then some (Quot.mk A.eStep ⟨z.1, h⟩) else none
  constructor
  · intro h
    have heq : cls (A.oldFlag a) = cls (A.oldFlag b) :=
      clr_eqvGen_cls cls (fun u v huv => by
        rcases huv with rfl | rfl
        · rcases A.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (A.oldFlag w) = cls (A.extT0 (A.oldFlag w)); rw [Map.extT0_old]
            simp [cls, Map.oldFlag, w.2, (A.t0 w).2]; exact A.sameEdge_t0 w
          · change cls A.newFlag0 = cls (A.extT0 A.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls A.newFlag1 = cls (A.extT0 A.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls A.newFlag2 = cls (A.extT0 A.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls A.newFlag3 = cls (A.extT0 A.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases A.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (A.oldFlag w) = cls (A.extT2 (A.oldFlag w)); rw [Map.extT2_old]
            simp [cls, Map.oldFlag, w.2, (A.t2 w).2]; exact A.sameEdge_t2 w
          · change cls A.newFlag0 = cls (A.extT2 A.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls A.newFlag1 = cls (A.extT2 A.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls A.newFlag2 = cls (A.extT2 A.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls A.newFlag3 = cls (A.extT2 A.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3])
        (Map.sameEdge_iff_eqvGen.mp h)
    simp [cls, Map.oldFlag, a.2, b.2] at heq; exact heq
  · intro h
    exact Map.sameEdge_iff_eqvGen.mpr (clr_eqvGen_map A.oldFlag (fun u v huv => by
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Map.extT0_old A u).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Map.extT2_old A u).symm)) (Map.sameEdge_iff_eqvGen.mp h))

private theorem clr_not_sameEdge_ext_new_old {A : Map} {t1' : Fin (A.F + 4) → Fin (A.F + 4)}
    (w : Fin (A.F + 4)) (hw : A.F ≤ w.1) (z : Fin A.F) :
    ¬ (Map.mk (A.F + 4) A.extT0 t1' A.extT2).SameEdge w (A.oldFlag z) := by
  let cls : Fin (A.F + 4) → Bool := fun u => decide (u.1 < A.F)
  intro h
  have heq : cls w = cls (A.oldFlag z) :=
    clr_eqvGen_cls cls (fun u v huv => by
      rcases huv with rfl | rfl
      · rcases A.cases_add4 u with ⟨q, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (A.oldFlag q) = cls (A.extT0 (A.oldFlag q)); rw [Map.extT0_old]; simp [cls, Map.oldFlag, q.2, (A.t0 q).2]
        · change cls A.newFlag0 = cls (A.extT0 A.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls A.newFlag1 = cls (A.extT0 A.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls A.newFlag2 = cls (A.extT0 A.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls A.newFlag3 = cls (A.extT0 A.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases A.cases_add4 u with ⟨q, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (A.oldFlag q) = cls (A.extT2 (A.oldFlag q)); rw [Map.extT2_old]; simp [cls, Map.oldFlag, q.2, (A.t2 q).2]
        · change cls A.newFlag0 = cls (A.extT2 A.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls A.newFlag1 = cls (A.extT2 A.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls A.newFlag2 = cls (A.extT2 A.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls A.newFlag3 = cls (A.extT2 A.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3])
      (Map.sameEdge_iff_eqvGen.mp h)
  have h1 : cls w = false := by simp [cls, Nat.not_lt.mpr hw]
  have h2 : cls (A.oldFlag z) = true := by simp [cls, Map.oldFlag, z.2]
  rw [h1, h2] at heq; cases heq

private abbrev clrAddLabeledLeaf (M : NodeMap) (x : Fin M.F) (u : ℕ) : NodeMap where
  toMap := M.toMap.addLeaf x
  lab z := if h : z.1 < M.F then M.lab ⟨z.1, h⟩
           else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
           else some u

private theorem clrAddLabeledLeaf_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) {u : ℕ}
    (hu : ¬ M.IsNode u) : (clrAddLabeledLeaf M x u).IsValid := by
  have hbase := M.addLeaf_isValid hM x
  refine ⟨hbase.1, ?_, ?_⟩
  · intro z
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · constructor
      · by_cases hwx : w = x
        · subst hwx
          have ht1 : (M.toMap.addLeaf w).t1 (M.toMap.oldFlag w) = M.toMap.newFlag0 := by
            simp [Map.addLeaf, Map.oldFlag, w.2, Map.newFlag0]
          rw [ht1]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag0, Map.oldFlag, w.2]
        · by_cases hwx1 : w = M.t1 x
          · subst hwx1
            have ht1 : (M.toMap.addLeaf x).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 := by
              simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hM.1.t1_ne x, Map.newFlag2]
            rw [ht1]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, (hM.2.1 x).1]
          · have ht1 : (M.toMap.addLeaf x).t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) := by
              simp [Map.addLeaf, Map.oldFlag, w.2, hwx, hwx1]
            rw [ht1]; dsimp [clrAddLabeledLeaf]; simp [Map.oldFlag, w.2, (M.t1 w).2, (hM.2.1 w).1]
      · have ht2 : (M.toMap.addLeaf x).t2 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t2 w) := M.toMap.extT2_old w
        rw [ht2]; dsimp [clrAddLabeledLeaf]; simp [Map.oldFlag, w.2, (M.t2 w).2, (hM.2.1 w).2]
    · exact ⟨by
        have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x := by simp [Map.addLeaf, Map.newFlag0, Map.oldFlag]
        rw [ht1]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag0, Map.oldFlag, x.2],
      by rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag0 = M.toMap.newFlag2 from M.toMap.extT2_new0]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag0, Map.newFlag2]⟩
    · exact ⟨by
        have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag1 = M.toMap.newFlag3 := by simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag1, Map.newFlag3],
      by rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag1 = M.toMap.newFlag3 from M.toMap.extT2_new1]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag1, Map.newFlag3]⟩
    · exact ⟨by
        have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) := by simp [Map.addLeaf, Map.newFlag2, Map.oldFlag]
        rw [ht1]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, (hM.2.1 x).1],
      by rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag2 = M.toMap.newFlag0 from M.toMap.extT2_new2]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag0, Map.newFlag2]⟩
    · exact ⟨by
        have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag3 = M.toMap.newFlag1 := by simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag1, Map.newFlag3],
      by rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag3 = M.toMap.newFlag1 from M.toMap.extT2_new3]; dsimp [clrAddLabeledLeaf]; simp [Map.newFlag1, Map.newFlag3]⟩
  · intro a b v ha hb
    have hlab_old_ne : ∀ w : Fin M.F, M.lab w ≠ some u := fun w hw => hu ⟨w, hw⟩
    by_cases hvu : v = u
    · subst hvu
      have h13 : (M.toMap.addLeaf x).SameVertex M.toMap.newFlag1 M.toMap.newFlag3 := by
        rw [show M.toMap.newFlag3 = (M.toMap.addLeaf x).t2 M.toMap.newFlag1 from M.toMap.extT2_new1.symm]
        exact (M.toMap.addLeaf x).sameVertex_t2 _
      have hmem : ∀ z : Fin (M.toMap.addLeaf x).F, (clrAddLabeledLeaf M x v).lab z = some v →
          z = M.toMap.newFlag1 ∨ z = M.toMap.newFlag3 := by
        intro z hz
        rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · dsimp [clrAddLabeledLeaf] at hz; simp [Map.oldFlag, w.2] at hz; exact absurd hz (hlab_old_ne w)
        · dsimp [clrAddLabeledLeaf] at hz; simp [Map.newFlag0] at hz; exact absurd hz (hlab_old_ne x)
        · exact Or.inl rfl
        · dsimp [clrAddLabeledLeaf] at hz; simp [Map.newFlag2] at hz; exact absurd hz (hlab_old_ne x)
        · exact Or.inr rfl
      rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
      · exact (M.toMap.addLeaf x).sameVertex_refl _
      · exact h13
      · exact h13.symm
      · exact (M.toMap.addLeaf x).sameVertex_refl _
    · have ha' : (M.addLeaf x).lab a = some v := by
        rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simpa [clrAddLabeledLeaf, NodeMap.addLeaf, Map.oldFlag, w.2] using ha
        · simpa [clrAddLabeledLeaf, NodeMap.addLeaf, Map.newFlag0] using ha
        · dsimp [clrAddLabeledLeaf] at ha; simp [Map.newFlag1] at ha; exact absurd ha.symm hvu
        · simpa [clrAddLabeledLeaf, NodeMap.addLeaf, Map.newFlag2] using ha
        · dsimp [clrAddLabeledLeaf] at ha; simp [Map.newFlag3] at ha; exact absurd ha.symm hvu
      have hb' : (M.addLeaf x).lab b = some v := by
        rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simpa [clrAddLabeledLeaf, NodeMap.addLeaf, Map.oldFlag, w.2] using hb
        · simpa [clrAddLabeledLeaf, NodeMap.addLeaf, Map.newFlag0] using hb
        · dsimp [clrAddLabeledLeaf] at hb; simp [Map.newFlag1] at hb; exact absurd hb.symm hvu
        · simpa [clrAddLabeledLeaf, NodeMap.addLeaf, Map.newFlag2] using hb
        · dsimp [clrAddLabeledLeaf] at hb; simp [Map.newFlag3] at hb; exact absurd hb.symm hvu
      exact hbase.2.2 a b v ha' hb'

/-- Restrict the vertex labels of a `NodeMap` to those satisfying `P`. -/
private def NodeMap.restrictLab (M : NodeMap) (P : ℕ → Prop) [DecidablePred P] : NodeMap where
  toMap := M.toMap
  lab z := match M.lab z with
    | some v => if P v then some v else none
    | none => none

private theorem NodeMap.restrictLab_isValid {M : NodeMap} (hM : M.IsValid)
    (P : ℕ → Prop) [DecidablePred P] : (M.restrictLab P).IsValid := by
  refine ⟨hM.1, fun z => ?_, fun a b v ha hb => ?_⟩
  · constructor
    · change (match M.lab (M.t1 z) with | some v => if P v then some v else none | none => none) = _
      rw [(hM.2.1 z).1]; rfl
    · change (match M.lab (M.t2 z) with | some v => if P v then some v else none | none => none) = _
      rw [(hM.2.1 z).2]; rfl
  · change (match M.lab a with | some w => if P w then some w else none | none => none) = some v at ha
    change (match M.lab b with | some w => if P w then some w else none | none => none) = some v at hb
    cases h1 : M.lab a with
    | none => simp [h1] at ha
    | some w1 =>
      rw [h1] at ha; simp only at ha; split_ifs at ha with hp1
      cases h2 : M.lab b with
      | none => simp [h2] at hb
      | some w2 =>
        rw [h2] at hb; simp only at hb; split_ifs at hb with hp2
        exact hM.2.2 a b v (by rw [h1, Option.some.inj ha]) (by rw [h2, Option.some.inj hb])

private theorem NodeMap.restrictLab_eq_some_iff {M : NodeMap} (P : ℕ → Prop) [DecidablePred P]
    {z : Fin M.F} {v : ℕ} :
    (M.restrictLab P).lab z = some v ↔ M.lab z = some v ∧ P v := by
  change (match M.lab z with | some w => if P w then some w else none | none => none) = some v ↔ _
  cases h : M.lab z with
  | none => simp
  | some w =>
    simp only
    by_cases hp : P w
    · simp only [hp, ↓reduceIte, Option.some.injEq]
      exact ⟨fun he => ⟨he, he ▸ hp⟩, fun ⟨he, _⟩ => he⟩
    · simp only [hp, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨he, hp'⟩; exact hp (Option.some.inj he ▸ hp')

/-- Bridge-join two valid sphere `NodeMap`s whose label sets are disjoint. -/
private def NodeMap.joinBridge (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) : NodeMap where
  toMap := M₁.toMap.joinBridge M₂.toMap x₁ x₂
  lab z :=
    if h1 : z.1 < M₁.F then M₁.lab ⟨z.1, h1⟩
    else if h2 : z.1 < M₁.F + M₂.F then M₂.lab ⟨z.1 - M₁.F, by omega⟩
    else if z.1 = M₁.F + M₂.F ∨ z.1 = M₁.F + M₂.F + 2 then M₁.lab x₁
    else M₂.lab x₂

private theorem NodeMap.joinBridge_props {M₁ M₂ : NodeMap}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hdisj : ∀ v, M₁.IsNode v → ¬ M₂.IsNode v)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) :
    let J := M₁.joinBridge M₂ x₁ x₂
    J.IsValid ∧
    J.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
    (∀ u : Fin M₁.F,
      J.lab ⟨u.1, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩ = M₁.lab u ∧
      J.lab (J.t0 ⟨u.1, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩) = M₁.lab (M₁.t0 u)) ∧
    (∀ v : Fin M₂.F,
      J.lab ⟨M₁.F + v.1, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩ = M₂.lab v ∧
      J.lab (J.t0 ⟨M₁.F + v.1, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩) = M₂.lab (M₂.t0 v)) ∧
    J.lab ⟨M₁.F + M₂.F, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩ = M₁.lab x₁ ∧
    J.lab (J.t0 ⟨M₁.F + M₂.F, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩) = M₂.lab x₂ := by
  intro J
  have hcl : J.toMap.IsClosed := Map.joinBridge_isClosed h1.1 h2.1
  have hχ : J.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 := Map.eulerChar_joinBridge h1.1 h2.1
  let inL : Fin M₁.F → Fin J.F := fun u => ⟨u.1, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩
  let inR : Fin M₂.F → Fin J.F := fun v => ⟨M₁.F + v.1, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩
  let inN : Fin 4 → Fin J.F := fun k => ⟨M₁.F + M₂.F + k.1, by dsimp [J, joinBridge, Map.joinBridge]; omega⟩
  have hlabL : ∀ u, J.lab (inL u) = M₁.lab u := fun u => by simp [J, joinBridge, inL, u.2]
  have hlabR : ∀ v, J.lab (inR v) = M₂.lab v := fun v => by
    simp [J, joinBridge, inR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2]
  have hlabN0 : J.lab (inN 0) = M₁.lab x₁ := by
    dsimp [J, joinBridge, inN]; split_ifs <;> first | rfl | omega
  have hlabN1 : J.lab (inN 1) = M₂.lab x₂ := by
    dsimp [J, joinBridge, inN]; split_ifs <;> first | rfl | omega
  have hlabN2 : J.lab (inN 2) = M₁.lab x₁ := by
    dsimp [J, joinBridge, inN]; split_ifs <;> first | rfl | omega
  have hlabN3 : J.lab (inN 3) = M₂.lab x₂ := by
    dsimp [J, joinBridge, inN]; split_ifs <;> first | rfl | omega
  have ht0L : ∀ u, J.t0 (inL u) = inL (M₁.t0 u) := fun u => by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inL, u.2]
  have ht0R : ∀ v, J.t0 (inR v) = inR (M₂.t0 v) := fun v => by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2]
  have ht0N0 : J.t0 (inN 0) = inN 1 := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inN]; split_ifs <;> dsimp <;> omega
  have ht2L : ∀ u, J.t2 (inL u) = inL (M₁.t2 u) := fun u => by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inL, u.2]
  have ht2R : ∀ v, J.t2 (inR v) = inR (M₂.t2 v) := fun v => by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2]
  have ht2N0 : J.t2 (inN 0) = inN 2 := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inN]; split_ifs <;> dsimp <;> omega
  have ht2N1 : J.t2 (inN 1) = inN 3 := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inN]; split_ifs <;> dsimp <;> omega
  have ht2N2 : J.t2 (inN 2) = inN 0 := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inN]; split_ifs <;> dsimp <;> omega
  have ht2N3 : J.t2 (inN 3) = inN 1 := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inN]; split_ifs <;> dsimp <;> omega
  have ht1L_x1 : J.t1 (inL x₁) = inN 0 := by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inL, inN, x₁.2]
  have ht1L_t1x1 : J.t1 (inL (M₁.t1 x₁)) = inN 2 := by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inL, inN, (M₁.t1 x₁).2, h1.1.t1_ne x₁]
  have ht1L_other : ∀ u, u ≠ x₁ → u ≠ M₁.t1 x₁ → J.t1 (inL u) = inL (M₁.t1 u) := fun u h1' h2' => by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inL, u.2, h1', h2']
  have ht1R_x2 : J.t1 (inR x₂) = inN 3 := by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inR, inN, show ¬ M₁.F + x₂.1 < M₁.F by omega, x₂.2]
  have ht1R_t1x2 : J.t1 (inR (M₂.t1 x₂)) = inN 1 := by
    apply Fin.ext
    simp [J, joinBridge, Map.joinBridge, inR, inN, show ¬ M₁.F + (M₂.t1 x₂).1 < M₁.F by omega,
      (M₂.t1 x₂).2, h2.1.t1_ne x₂]
  have ht1R_other : ∀ v, v ≠ x₂ → v ≠ M₂.t1 x₂ → J.t1 (inR v) = inR (M₂.t1 v) := fun v h1' h2' => by
    apply Fin.ext; simp [J, joinBridge, Map.joinBridge, inR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2, h1', h2']
  have ht1N0 : J.t1 (inN 0) = inL x₁ := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inL, inN]; split_ifs <;> dsimp <;> omega
  have ht1N1 : J.t1 (inN 1) = inR (M₂.t1 x₂) := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inR, inN]; split_ifs <;> dsimp <;> omega
  have ht1N2 : J.t1 (inN 2) = inL (M₁.t1 x₁) := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inL, inN]; split_ifs <;> dsimp <;> omega
  have ht1N3 : J.t1 (inN 3) = inR x₂ := by
    apply Fin.ext; dsimp [J, joinBridge, Map.joinBridge, inR, inN]; split_ifs <;> dsimp <;> omega
  have hcases : ∀ z : Fin J.F,
      (∃ u, z = inL u) ∨ (∃ v, z = inR v) ∨ z = inN 0 ∨ z = inN 1 ∨ z = inN 2 ∨ z = inN 3 := by
    intro z
    by_cases ha : z.1 < M₁.F
    · exact Or.inl ⟨⟨z.1, ha⟩, Fin.ext rfl⟩
    · by_cases hb : z.1 < M₁.F + M₂.F
      · exact Or.inr (Or.inl ⟨⟨z.1 - M₁.F, by omega⟩, Fin.ext (by dsimp [inR]; omega)⟩)
      · have hk : z.1 = M₁.F + M₂.F ∨ z.1 = M₁.F + M₂.F + 1 ∨ z.1 = M₁.F + M₂.F + 2 ∨ z.1 = M₁.F + M₂.F + 3 := by
          have := z.2; dsimp [J, joinBridge, Map.joinBridge] at this; omega
        rcases hk with h0 | h1' | h2' | h3'
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [inN]; omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [inN]; omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [inN]; omega))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp [inN]; omega))))))
  have hvL_t1 : ∀ u, J.SameVertex (inL u) (inL (M₁.t1 u)) := by
    have hx' : J.SameVertex (inL x₁) (inL (M₁.t1 x₁)) :=
      ((J.sameVertex_t1 (inL x₁)).trans (by rw [ht1L_x1])).trans
        (((J.sameVertex_t2 (inN 0)).trans (by rw [ht2N0])).trans
          ((J.sameVertex_t1 (inN 2)).trans (by rw [ht1N2])))
    intro u
    by_cases ha : u = x₁
    · subst ha; exact hx'
    · by_cases hb : u = M₁.t1 x₁
      · subst hb; rw [h1.1.t1_t1]; exact hx'.symm
      · rw [← ht1L_other u ha hb]; exact J.sameVertex_t1 _
  have hvR_t1 : ∀ v, J.SameVertex (inR v) (inR (M₂.t1 v)) := by
    have hx' : J.SameVertex (inR x₂) (inR (M₂.t1 x₂)) :=
      ((J.sameVertex_t1 (inR x₂)).trans (by rw [ht1R_x2])).trans
        (((J.sameVertex_t2 (inN 3)).trans (by rw [ht2N3])).trans
          ((J.sameVertex_t1 (inN 1)).trans (by rw [ht1N1])))
    intro v
    by_cases ha : v = x₂
    · subst ha; exact hx'
    · by_cases hb : v = M₂.t1 x₂
      · subst hb; rw [h2.1.t1_t1]; exact hx'.symm
      · rw [← ht1R_other v ha hb]; exact J.sameVertex_t1 _
  have hvL : ∀ u₁ u₂, M₁.SameVertex u₁ u₂ → J.SameVertex (inL u₁) (inL u₂) := fun u₁ u₂ h =>
    Map.sameVertex_iff_eqvGen.mpr (clr_eqvGen_map inL (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Map.sameVertex_iff_eqvGen.mp (hvL_t1 a)
      · exact Map.sameVertex_iff_eqvGen.mp (by rw [← ht2L a]; exact J.sameVertex_t2 _))
      (Map.sameVertex_iff_eqvGen.mp h))
  have hvR : ∀ v₁ v₂, M₂.SameVertex v₁ v₂ → J.SameVertex (inR v₁) (inR v₂) := fun v₁ v₂ h =>
    Map.sameVertex_iff_eqvGen.mpr (clr_eqvGen_map inR (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Map.sameVertex_iff_eqvGen.mp (hvR_t1 a)
      · exact Map.sameVertex_iff_eqvGen.mp (by rw [← ht2R a]; exact J.sameVertex_t2 _))
      (Map.sameVertex_iff_eqvGen.mp h))
  have hval : J.IsValid := by
    refine ⟨hcl, fun z => ?_, fun a b v ha hb => ?_⟩
    · rcases hcases z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl | rfl | rfl
      · refine ⟨?_, by rw [ht2L, hlabL, hlabL, (h1.2.1 u).2]⟩
        by_cases ha : u = x₁
        · subst ha; rw [ht1L_x1, hlabN0, hlabL]
        · by_cases hb : u = M₁.t1 x₁
          · subst hb; rw [ht1L_t1x1, hlabN2, hlabL, (h1.2.1 x₁).1]
          · rw [ht1L_other u ha hb, hlabL, hlabL, (h1.2.1 u).1]
      · refine ⟨?_, by rw [ht2R, hlabR, hlabR, (h2.2.1 v).2]⟩
        by_cases ha : v = x₂
        · subst ha; rw [ht1R_x2, hlabN3, hlabR]
        · by_cases hb : v = M₂.t1 x₂
          · subst hb; rw [ht1R_t1x2, hlabN1, hlabR, (h2.2.1 x₂).1]
          · rw [ht1R_other v ha hb, hlabR, hlabR, (h2.2.1 v).1]
      · exact ⟨by rw [ht1N0, hlabL, hlabN0], by rw [ht2N0, hlabN2, hlabN0]⟩
      · exact ⟨by rw [ht1N1, hlabR, (h2.2.1 x₂).1, hlabN1], by rw [ht2N1, hlabN3, hlabN1]⟩
      · exact ⟨by rw [ht1N2, hlabL, (h1.2.1 x₁).1, hlabN2], by rw [ht2N2, hlabN0, hlabN2]⟩
      · exact ⟨by rw [ht1N3, hlabR, hlabN3], by rw [ht2N3, hlabN1, hlabN3]⟩
    · have hred : ∀ z : Fin J.F, J.lab z = some v →
          (∃ u : Fin M₁.F, M₁.lab u = some v ∧ J.SameVertex z (inL u)) ∨
          (∃ w : Fin M₂.F, M₂.lab w = some v ∧ J.SameVertex z (inR w)) := by
        intro z hz
        rcases hcases z with ⟨u, rfl⟩ | ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨u, by rwa [hlabL] at hz, J.sameVertex_refl _⟩
        · exact Or.inr ⟨w, by rwa [hlabR] at hz, J.sameVertex_refl _⟩
        · exact Or.inl ⟨x₁, by rwa [hlabN0] at hz, (J.sameVertex_t1 _).trans (by rw [ht1N0])⟩
        · exact Or.inr ⟨M₂.t1 x₂, by rw [(h2.2.1 x₂).1]; rwa [hlabN1] at hz,
            (J.sameVertex_t1 _).trans (by rw [ht1N1])⟩
        · exact Or.inl ⟨M₁.t1 x₁, by rw [(h1.2.1 x₁).1]; rwa [hlabN2] at hz,
            (J.sameVertex_t1 _).trans (by rw [ht1N2])⟩
        · exact Or.inr ⟨x₂, by rwa [hlabN3] at hz, (J.sameVertex_t1 _).trans (by rw [ht1N3])⟩
      rcases hred a ha with ⟨u₁, hu₁, ha₁⟩ | ⟨w₁, hw₁, ha₁⟩ <;>
      rcases hred b hb with ⟨u₂, hu₂, hb₁⟩ | ⟨w₂, hw₂, hb₁⟩
      · exact ha₁.trans ((hvL u₁ u₂ (h1.2.2 u₁ u₂ v hu₁ hu₂)).trans hb₁.symm)
      · exact absurd ⟨w₂, hw₂⟩ (hdisj v ⟨u₁, hu₁⟩)
      · exact absurd ⟨w₁, hw₁⟩ (hdisj v ⟨u₂, hu₂⟩)
      · exact ha₁.trans ((hvR w₁ w₂ (h2.2.2 w₁ w₂ v hw₁ hw₂)).trans hb₁.symm)
  exact ⟨hval, hχ,
    fun u => ⟨hlabL u, by change J.lab (J.t0 (inL u)) = _; rw [ht0L, hlabL]⟩,
    fun v => ⟨hlabR v, by change J.lab (J.t0 (inR v)) = _; rw [ht0R, hlabR]⟩,
    hlabN0, by change J.lab (J.t0 (inN 0)) = _; rw [ht0N0, hlabN1]⟩

/-- Face-bijection preserves labels when corners of two equal-length faces have matching labels. -/
private theorem faceBij_lab_eq {M₁ M₂ : NodeMap} (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hmatch : ∀ i : Fin (M₁.faceLength x₁),
      M₁.lab (M₁.faceStep^[i.1] x₁) = M₂.lab (M₂.faceStep^[i.1] x₂))
    (w : { z : Fin M₁.F // M₁.SameFace x₁ z }) :
    M₁.lab w.1 = M₂.lab (Map.faceBij h1.1 h2.1 x₁ x₂ hL w).1 := by
  let L := M₁.faceLength x₁
  have hLpos : 0 < L := h1.1.faceLength_pos x₁
  obtain ⟨⟨i, b⟩, hw⟩ := (Map.faceFlagsEquiv h1.1 x₁).surjective w
  subst hw
  have hbij : Map.faceBij h1.1 h2.1 x₁ x₂ hL (Map.faceFlagsEquiv h1.1 x₁ (i, b)) =
      Map.faceFlagsEquiv h2.1 x₂ (finCongr hL i, b) :=
    Map.faceBij_apply_equiv h1.1 h2.1 x₁ x₂ hL i b
  rw [hbij]
  cases b
  · rw [Map.faceFlagsEquiv_apply_false, Map.faceFlagsEquiv_apply_false]; exact hmatch i
  · -- `t0 (faceStep^[i] x₁)` shares a vertex with `faceStep^[(i + 1) % L] x₁`!
    let j : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
    have hsv1 : M₁.SameVertex (M₁.t0 (M₁.faceStep^[i.1] x₁)) (M₁.faceStep^[j.1] x₁) := by
      have h1' : M₁.t1 (M₁.t0 (M₁.faceStep^[i.1] x₁)) = M₁.faceStep^[j.1] x₁ := by
        change M₁.faceStep (M₁.faceStep^[i.1] x₁) = _
        rw [← Function.iterate_succ_apply' M₁.faceStep i.1 x₁]
        exact (M₁.toMap.faceStep_iterate_mod_faceLength x₁ (i.1 + 1)).symm
      rw [← h1']; exact M₁.sameVertex_t1 _
    have hsv2 : M₂.SameVertex (M₂.t0 (M₂.faceStep^[i.1] x₂)) (M₂.faceStep^[j.1] x₂) := by
      have h2' : M₂.t1 (M₂.t0 (M₂.faceStep^[i.1] x₂)) = M₂.faceStep^[j.1] x₂ := by
        change M₂.faceStep (M₂.faceStep^[i.1] x₂) = _
        rw [← Function.iterate_succ_apply' M₂.faceStep i.1 x₂]
        have hmod : (i.1 + 1) % M₂.faceLength x₂ = j.1 := by dsimp [j, L]; rw [← hL]
        rw [← hmod]
        exact (M₂.toMap.faceStep_iterate_mod_faceLength x₂ (i.1 + 1)).symm
      rw [← h2']; exact M₂.sameVertex_t1 _
    rw [Map.faceFlagsEquiv_apply_true, Map.faceFlagsEquiv_apply_true]
    change M₁.lab (M₁.t0 (M₁.faceStep^[i.1] x₁)) = M₂.lab (M₂.t0 (M₂.faceStep^[i.1] x₂))
    rw [clr_lab_sv h1 hsv1, clr_lab_sv h2 hsv2]
    exact hmatch j

/-- Outside a simple face `x`, all flags of a vertex `u` outside `x` are `vStep`-connected without
entering `x` (either `u` is disjoint from `x` or `u` is a corner `faceStep^[i] x`). -/
private theorem simpleFace_outside_vStep_conn {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hS : M.IsSimpleFace x) :
    let R := { z : Fin M.F // ¬ M.SameFace x z }
    let rStep : R → R → Prop := fun a b => b.1 = M.t1 a.1 ∨ b.1 = M.t2 a.1
    ∀ a b : R, M.SameVertex a.1 b.1 → Relation.EqvGen rStep a b := by
  intro R rStep a b hab
  by_cases hhit : ∃ i : Fin (M.faceLength x), M.SameVertex a.1 (M.faceStep^[i.1] x)
  · obtain ⟨i, hi⟩ := hhit
    let u := M.faceStep^[i.1] x
    let d := Function.minimalPeriod M.vertexStep u
    have hd_pos : 0 < d := hM.vertexStep_pos_period u
    have huf : M.SameFace x u := M.sameFace_faceStep_iterate x i.1
    have hu2 : ¬ M.SameFace x (M.t2 u) := hS.1 u huf
    have hsf_inter : ∀ z : Fin M.F, M.SameFace x z → M.SameVertex u z → z = u ∨ z = M.t1 u := by
      intro z hzf hzv
      rcases hM.corner_orbit_split hzf with ⟨ho1, _⟩ | ⟨_, ho2⟩
      · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
        have hij := hS.2 i ⟨j, hj⟩ hzv
        exact Or.inl (by rw [show j = i.1 from (congrArg Fin.val hij).symm])
      · obtain ⟨j, hj, hjeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
        have hij := hS.2 i ⟨j, hj⟩ (by rw [hjeq]; exact hzv.trans (M.sameVertex_t1 z))
        have hji : j = i.1 := (congrArg Fin.val hij).symm
        subst hji
        exact Or.inr (hM.t1_injective (by rw [hM.t1_t1]; exact hjeq.symm))
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      have hfix : M.vertexStep u = u := by
        have hper : M.vertexStep^[d] u = u := Function.iterate_minimalPeriod
        rwa [hd1, Function.iterate_one] at hper
      have ht2u : M.t2 u = M.t1 u := hM.t2_injective (by rw [hM.t2_t2]; exact hfix.symm)
      exact hu2 (by rw [ht2u]; exact huf.trans (M.sameFace_t1 u))
    have hv_iter_same : ∀ j, M.SameVertex u (M.vertexStep^[j] u) := fun j => by
      induction j with
      | zero => exact M.sameVertex_refl u
      | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
    have hmem1 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.vertexStep^[j] u) := fun j hj1 hjd hf => by
      rcases hsf_inter _ hf (hv_iter_same j) with h1 | h2
      · have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h1; omega
      · exact hM.not_sameVertexOrbit_t1 u ⟨j, h2⟩
    have hmem2 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.t1 (M.vertexStep^[j] u)) := fun j hj1 hjd hf => by
      rcases hsf_inter _ hf ((hv_iter_same j).trans (M.sameVertex_t1 _)) with h1 | h2
      · exact hM.not_sameVertexOrbit_t1 u ⟨j, hM.t1_injective (by rw [h1, hM.t1_t1])⟩
      · have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp (hM.t1_injective h2); omega
    have hend : M.t1 (M.vertexStep^[d - 1] u) = M.t2 u := by
      have hper : M.vertexStep^[d - 1 + 1] u = u := by
        rw [show d - 1 + 1 = d by omega]; exact Function.iterate_minimalPeriod
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t2_injective (by rw [hM.t2_t2]; exact hper)
    have hpath : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
        Relation.EqvGen rStep ⟨M.vertexStep^[1] u, hmem1 1 le_rfl (by omega)⟩
          ⟨M.vertexStep^[j] u, hmem1 j hj1 hjd⟩ := by
      intro j; induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro hj1 hjd
        by_cases hj0 : j = 0
        · subst hj0; exact Relation.EqvGen.refl _
        · have hj1' : 1 ≤ j := by omega
          exact Relation.EqvGen.trans _ _ _ (ih hj1' (by omega))
            (Relation.EqvGen.trans _ ⟨M.t1 (M.vertexStep^[j] u), hmem2 j hj1' (by omega)⟩ _
              (Relation.EqvGen.rel _ _ (Or.inl rfl))
              (Relation.EqvGen.rel _ _ (Or.inr (by dsimp only; rw [Function.iterate_succ_apply']; rfl))))
    have hstart_to_end : Relation.EqvGen rStep
        ⟨M.vertexStep^[1] u, hmem1 1 le_rfl (by omega)⟩ ⟨M.t2 u, hu2⟩ :=
      Relation.EqvGen.trans _ ⟨M.vertexStep^[d - 1] u, hmem1 (d - 1) (by omega) (by omega)⟩ _
        (hpath (d - 1) (by omega) (by omega)) (Relation.EqvGen.rel _ _ (Or.inl hend.symm))
    have hto_t2u : ∀ z : R, M.SameVertex u z.1 → Relation.EqvGen rStep z ⟨M.t2 u, hu2⟩ := by
      rintro ⟨z, hzR⟩ hzv
      rcases hM.sameVertex_iff_orbits.mp hzv with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · let r := k % d
        have hr : r < d := Nat.mod_lt k hd_pos
        have hmod : M.vertexStep^[r] u = M.vertexStep^[k] u := Function.iterate_mod_minimalPeriod_eq
        have hr1 : 1 ≤ r := by
          by_contra h0; have hr0 : r = 0 := by omega
          rw [hr0] at hmod; exact hzR (by rw [← hmod]; exact huf)
        have hEq : (⟨M.vertexStep^[k] u, hzR⟩ : R) = ⟨M.vertexStep^[r] u, hmem1 r hr1 hr⟩ :=
          Subtype.ext hmod.symm
        rw [hEq]
        exact Relation.EqvGen.trans _ _ _ (hpath r hr1 hr).symm hstart_to_end
      · have h1 : M.t1 (M.vertexStep^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u := by
          change M.t1 ((M.t2 ∘ M.t1)^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u
          rw [DihedralPair.left_iterate_comp M.t1 M.t2 k (M.t1 u), hM.t1_t1]
        obtain ⟨m, hm⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive u k
        have hz_eq : M.vertexStep^[k] (M.t1 u) = M.t1 (M.vertexStep^[m] u) :=
          hM.t1_injective (by rw [h1, ← hm, hM.t1_t1]; rfl)
        let r := m % d
        have hr : r < d := Nat.mod_lt m hd_pos
        have hmod : M.vertexStep^[r] u = M.vertexStep^[m] u := Function.iterate_mod_minimalPeriod_eq
        have hz_eq' : M.vertexStep^[k] (M.t1 u) = M.t1 (M.vertexStep^[r] u) :=
          hz_eq.trans (congrArg M.t1 hmod.symm)
        have hr1 : 1 ≤ r := by
          by_contra h0; have hr0 : r = 0 := by omega
          rw [hr0] at hz_eq'; exact hzR (by rw [hz_eq']; exact huf.trans (M.sameFace_t1 u))
        have hEq : (⟨M.vertexStep^[k] (M.t1 u), hzR⟩ : R) =
            ⟨M.t1 (M.vertexStep^[r] u), hmem2 r hr1 hr⟩ := Subtype.ext hz_eq'
        rw [hEq]
        exact Relation.EqvGen.trans _ ⟨M.vertexStep^[r] u, hmem1 r hr1 hr⟩ _
          (Relation.EqvGen.rel (r := rStep) ⟨M.vertexStep^[r] u, hmem1 r hr1 hr⟩
            ⟨M.t1 (M.vertexStep^[r] u), hmem2 r hr1 hr⟩ (Or.inl rfl)).symm
          (Relation.EqvGen.trans _ _ _ (hpath r hr1 hr).symm hstart_to_end)
    exact Relation.EqvGen.trans _ ⟨M.t2 u, hu2⟩ _
      (hto_t2u a hi.symm) (hto_t2u b (hi.symm.trans hab)).symm
  · -- Vertex of `a` never meets face `x`! So every flag in the vertex lies in `R`.
    push Not at hhit
    have hno_face : ∀ z : Fin M.F, M.SameVertex a.1 z → ¬ M.SameFace x z := by
      intro z hzv hzf
      rcases hM.corner_orbit_split hzf with ⟨ho1, _⟩ | ⟨_, ho2⟩
      · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
        exact hhit ⟨j, hj⟩ hzv
      · obtain ⟨j, hj, hjeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
        exact hhit ⟨j, hj⟩ (hzv.trans ((M.sameVertex_t1 z).trans (by rw [hjeq])))
    have hlift : ∀ {u v : Fin M.F}, Relation.EqvGen M.vStep u v →
        ∀ (hu : M.SameVertex a.1 u) (hv : M.SameVertex a.1 v),
        Relation.EqvGen rStep ⟨u, hno_face u hu⟩ ⟨v, hno_face v hv⟩ := by
      intro u v h
      induction h with
      | refl _ => intro _ _; exact Relation.EqvGen.refl _
      | symm _ _ _ ih => intro hu hv; exact (ih hv hu).symm
      | trans u w v h1 h2 ih1 ih2 =>
        intro hu hv
        have hw : M.SameVertex a.1 w := hu.trans (Map.sameVertex_iff_eqvGen.mpr h1)
        exact Relation.EqvGen.trans _ ⟨w, hno_face w hw⟩ _ (ih1 hu hw) (ih2 hw hv)
      | rel u v huv =>
        intro hu hv
        rcases huv with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    exact hlift (Map.sameVertex_iff_eqvGen.mp hab) (M.sameVertex_refl a.1) hab

/-- Paste two valid `NodeMap`s along simple faces `x₁` and `x₂` of equal length whose corner labels
match and whose only shared labels lie on the pasted face. -/
private noncomputable def NodeMap.pasteFace (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) : NodeMap where
  toMap := M₁.toMap.pasteFace M₂.toMap x₁ x₂ h1 h2 hL hS₂
  lab z := match Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with
    | Sum.inl p => M₁.lab p.1
    | Sum.inr p => M₂.lab p.1

private theorem NodeMap.pasteFace_props {M₁ M₂ : NodeMap}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hmatch : ∀ i : Fin (M₁.faceLength x₁),
      M₁.lab (M₁.faceStep^[i.1] x₁) = M₂.lab (M₂.faceStep^[i.1] x₂))
    (hshared : ∀ v, M₁.IsNode v → M₂.IsNode v →
      ∃ i : Fin (M₁.faceLength x₁), M₁.lab (M₁.faceStep^[i.1] x₁) = some v) :
    let P := M₁.pasteFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
    P.IsValid ∧
    P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
    (∀ u : Fin M₁.F, ∃ z : Fin P.F, P.lab z = M₁.lab u ∧ P.lab (P.t0 z) = M₁.lab (M₁.t0 u)) ∧
    (∀ u : Fin M₂.F, ∃ z : Fin P.F, P.lab z = M₂.lab u ∧ P.lab (P.t0 z) = M₂.lab (M₂.t0 u)) := by
  classical
  intro P
  let e := Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂
  let ψ := Map.faceBij h1.1 h2.1 x₁ x₂ hL
  let inL : {z : Fin M₁.F // ¬ M₁.SameFace x₁ z} → Fin P.F :=
    fun p => Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ p.1 p.2
  let inR : {z : Fin M₂.F // ¬ M₂.SameFace x₂ z} → Fin P.F :=
    fun p => Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ p.1 p.2
  have hcases : ∀ z : Fin P.F, (∃ p, z = inL p) ∨ (∃ p, z = inR p) := fun z => by
    rcases he : e z with p | p
    · exact Or.inl ⟨p, by dsimp [inL]; rw [Map.pasteInL_eq, ← he]; exact (e.symm_apply_apply z).symm⟩
    · exact Or.inr ⟨p, by dsimp [inR]; rw [Map.pasteInR_eq, ← he]; exact (e.symm_apply_apply z).symm⟩
  have hlabL : ∀ p, P.lab (inL p) = M₁.lab p.1 := fun p => by
    dsimp [P, pasteFace, inL]; rw [Map.pasteInL_eq]; simp
  have hlabR : ∀ p, P.lab (inR p) = M₂.lab p.1 := fun p => by
    dsimp [P, pasteFace, inR]; rw [Map.pasteInR_eq]; simp
  have ht0L : ∀ p, P.t0 (inL p) = inL ⟨M₁.t0 p.1, fun h => p.2 (h.trans (M₁.sameFace_t0 p.1).symm)⟩ :=
    fun p => Map.pasteFace_t0_L h1.1 h2.1 hL hS₂ p.1 p.2
  have ht0R : ∀ p, P.t0 (inR p) = inR ⟨M₂.t0 p.1, fun h => p.2 (h.trans (M₂.sameFace_t0 p.1).symm)⟩ :=
    fun p => Map.pasteFace_t0_R h1.1 h2.1 hL hS₂ p.1 p.2
  have ht1L : ∀ p, P.t1 (inL p) = inL ⟨M₁.t1 p.1, fun h => p.2 (h.trans (M₁.sameFace_t1 p.1).symm)⟩ :=
    fun p => Map.pasteFace_t1_L h1.1 h2.1 hL hS₂ p.1 p.2
  have ht1R : ∀ p, P.t1 (inR p) = inR ⟨M₂.t1 p.1, fun h => p.2 (h.trans (M₂.sameFace_t1 p.1).symm)⟩ :=
    fun p => Map.pasteFace_t1_R h1.1 h2.1 hL hS₂ p.1 p.2
  have ht2L_out : ∀ p (h : ¬ M₁.SameFace x₁ (M₁.t2 p.1)), P.t2 (inL p) = inL ⟨M₁.t2 p.1, h⟩ :=
    fun p h => Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ p.1 p.2 h
  have ht2L_in : ∀ p (h : M₁.SameFace x₁ (M₁.t2 p.1)),
      P.t2 (inL p) = inR ⟨M₂.t2 (ψ ⟨M₁.t2 p.1, h⟩).1, hS₂.1 _ (ψ ⟨M₁.t2 p.1, h⟩).2⟩ :=
    fun p h => Map.pasteFace_t2_L_in h1.1 h2.1 hL hS₂ p.1 p.2 h
  have ht2R_out : ∀ p (h : ¬ M₂.SameFace x₂ (M₂.t2 p.1)), P.t2 (inR p) = inR ⟨M₂.t2 p.1, h⟩ :=
    fun p h => Map.pasteFace_t2_R_out h1.1 h2.1 hL hS₂ p.1 p.2 h
  have ht2R_in : ∀ p (h : M₂.SameFace x₂ (M₂.t2 p.1)),
      P.t2 (inR p) = inL ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, hS₁.1 _ (ψ.symm ⟨M₂.t2 p.1, h⟩).2⟩ :=
    fun p h => Map.pasteFace_t2_R_toL h1.1 h2.1 hL hS₂ p.1 p.2 h (hS₁.1 _ (ψ.symm ⟨M₂.t2 p.1, h⟩).2)
  have hcl : P.toMap.IsClosed := Map.pasteFace_isClosed h1.1 h2.1 hL hS₂
  have hχ : P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 := Map.eulerChar_pasteFace h1.1 h2.1 hL hS₂
  have hL_vstep : ∀ a b : {z : Fin M₁.F // ¬ M₁.SameFace x₁ z},
      M₁.SameVertex a.1 b.1 → P.SameVertex (inL a) (inL b) := by
    intro a b hab
    have hconn := simpleFace_outside_vStep_conn h1.1 hS₁ a b hab
    exact Map.sameVertex_iff_eqvGen.mpr (clr_eqvGen_map inL (fun u v huv => by
      rcases huv with h | h
      · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [ht1L]; exact congrArg inL (Subtype.ext h)))
      · have hnot : ¬ M₁.SameFace x₁ (M₁.t2 u.1) := by rw [← h]; exact v.2
        exact Relation.EqvGen.rel _ _ (Or.inr (by rw [ht2L_out u hnot]; exact congrArg inL (Subtype.ext h)))) hconn)
  have hR_vstep : ∀ a b : {z : Fin M₂.F // ¬ M₂.SameFace x₂ z},
      M₂.SameVertex a.1 b.1 → P.SameVertex (inR a) (inR b) := by
    intro a b hab
    have hconn := simpleFace_outside_vStep_conn h2.1 hS₂ a b hab
    exact Map.sameVertex_iff_eqvGen.mpr (clr_eqvGen_map inR (fun u v huv => by
      rcases huv with h | h
      · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [ht1R]; exact congrArg inR (Subtype.ext h)))
      · have hnot : ¬ M₂.SameFace x₂ (M₂.t2 u.1) := by rw [← h]; exact v.2
        exact Relation.EqvGen.rel _ _ (Or.inr (by rw [ht2R_out u hnot]; exact congrArg inR (Subtype.ext h)))) hconn)
  have hcorner_glue : ∀ i : Fin (M₁.faceLength x₁),
      P.SameVertex
        (inL ⟨M₁.t2 (M₁.faceStep^[i.1] x₁), hS₁.1 _ (M₁.sameFace_faceStep_iterate x₁ i.1)⟩)
        (inR ⟨M₂.t2 (M₂.faceStep^[i.1] x₂), hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ i.1)⟩) := by
    intro i
    let p : {z : Fin M₁.F // ¬ M₁.SameFace x₁ z} :=
      ⟨M₁.t2 (M₁.faceStep^[i.1] x₁), hS₁.1 _ (M₁.sameFace_faceStep_iterate x₁ i.1)⟩
    have hsf : M₁.SameFace x₁ (M₁.t2 p.1) := by dsimp [p]; rw [h1.1.t2_t2]; exact M₁.sameFace_faceStep_iterate x₁ i.1
    have hψ_val : (ψ ⟨M₁.t2 p.1, hsf⟩).1 = M₂.faceStep^[i.1] x₂ := by
      have hEq : (⟨M₁.t2 p.1, hsf⟩ : {z : Fin M₁.F // M₁.SameFace x₁ z}) =
          ⟨M₁.faceStep^[i.1] x₁, M₁.sameFace_faceStep_iterate x₁ i.1⟩ := Subtype.ext (h1.1.t2_t2 _)
      rw [hEq]
      exact Map.faceBij_apply_false h1.1 h2.1 x₁ x₂ hL i
    have ht2 := ht2L_in p hsf
    have hsv : P.SameVertex (inL p) (P.t2 (inL p)) := P.sameVertex_t2 _
    rw [ht2] at hsv
    convert hsv using 2
    exact Subtype.ext (by dsimp only; rw [hψ_val])
  have hval : P.IsValid := by
    refine ⟨hcl, fun z => ?_, fun a b v ha hb => ?_⟩
    · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · refine ⟨by rw [ht1L, hlabL, hlabL, (h1.2.1 p.1).1], ?_⟩
        by_cases h : M₁.SameFace x₁ (M₁.t2 p.1)
        · rw [ht2L_in p h, hlabR, hlabL, (h2.2.1 _).2,
              ← faceBij_lab_eq h1 h2 hL hmatch ⟨M₁.t2 p.1, h⟩, (h1.2.1 p.1).2]
        · rw [ht2L_out p h, hlabL, hlabL, (h1.2.1 p.1).2]
      · refine ⟨by rw [ht1R, hlabR, hlabR, (h2.2.1 p.1).1], ?_⟩
        by_cases h : M₂.SameFace x₂ (M₂.t2 p.1)
        · rw [ht2R_in p h, hlabL, hlabR, (h1.2.1 _).2]
          have hfb := faceBij_lab_eq h1 h2 hL hmatch (ψ.symm ⟨M₂.t2 p.1, h⟩)
          have hinv : ψ (ψ.symm ⟨M₂.t2 p.1, h⟩) = ⟨M₂.t2 p.1, h⟩ := Equiv.apply_symm_apply _ _
          dsimp only [ψ] at hinv
          rw [hinv] at hfb
          exact hfb.trans (h2.2.1 p.1).2
        · rw [ht2R_out p h, hlabR, hlabR, (h2.2.1 p.1).2]
    · rcases hcases a with ⟨pa, rfl⟩ | ⟨pa, rfl⟩ <;> rcases hcases b with ⟨pb, rfl⟩ | ⟨pb, rfl⟩
      · rw [hlabL] at ha hb
        exact hL_vstep pa pb (h1.2.2 pa.1 pb.1 v ha hb)
      · rw [hlabL] at ha; rw [hlabR] at hb
        obtain ⟨i, hi⟩ := hshared v ⟨pa.1, ha⟩ ⟨pb.1, hb⟩
        have h1_sv : M₁.SameVertex pa.1 (M₁.t2 (M₁.faceStep^[i.1] x₁)) :=
          (h1.2.2 pa.1 (M₁.faceStep^[i.1] x₁) v ha hi).trans (M₁.sameVertex_t2 _)
        have h2_sv : M₂.SameVertex (M₂.t2 (M₂.faceStep^[i.1] x₂)) pb.1 :=
          (M₂.sameVertex_t2 _).symm.trans (h2.2.2 (M₂.faceStep^[i.1] x₂) pb.1 v ((hmatch i).symm.trans hi) hb)
        exact (hL_vstep pa _ h1_sv).trans ((hcorner_glue i).trans (hR_vstep _ pb h2_sv))
      · rw [hlabR] at ha; rw [hlabL] at hb
        obtain ⟨i, hi⟩ := hshared v ⟨pb.1, hb⟩ ⟨pa.1, ha⟩
        have h1_sv : M₁.SameVertex (M₁.t2 (M₁.faceStep^[i.1] x₁)) pb.1 :=
          (M₁.sameVertex_t2 _).symm.trans (h1.2.2 (M₁.faceStep^[i.1] x₁) pb.1 v hi hb)
        have h2_sv : M₂.SameVertex pa.1 (M₂.t2 (M₂.faceStep^[i.1] x₂)) :=
          (h2.2.2 pa.1 (M₂.faceStep^[i.1] x₂) v ha ((hmatch i).symm.trans hi)).trans (M₂.sameVertex_t2 _)
        exact (hR_vstep pa _ h2_sv).trans ((hcorner_glue i).symm.trans (hL_vstep _ pb h1_sv))
      · rw [hlabR] at ha hb
        exact hR_vstep pa pb (h2.2.2 pa.1 pb.1 v ha hb)
  refine ⟨hval, hχ, fun u => ?_, fun u => ?_⟩
  · by_cases hu : M₁.SameFace x₁ u
    · have hu2 : ¬ M₁.SameFace x₁ (M₁.t2 u) := hS₁.1 u hu
      refine ⟨inL ⟨M₁.t2 u, hu2⟩, ?_, ?_⟩
      · rw [hlabL, (h1.2.1 u).2]
      · rw [ht0L, hlabL]; change M₁.lab (M₁.t0 (M₁.t2 u)) = _; rw [h1.1.t0_t2, (h1.2.1 (M₁.t0 u)).2]
    · refine ⟨inL ⟨u, hu⟩, hlabL _, by rw [ht0L, hlabL]⟩
  · by_cases hu : M₂.SameFace x₂ u
    · have hu2 : ¬ M₂.SameFace x₂ (M₂.t2 u) := hS₂.1 u hu
      refine ⟨inR ⟨M₂.t2 u, hu2⟩, ?_, ?_⟩
      · rw [hlabR, (h2.2.1 u).2]
      · rw [ht0R, hlabR]; change M₂.lab (M₂.t0 (M₂.t2 u)) = _; rw [h2.1.t0_t2, (h2.2.1 (M₂.t0 u)).2]
    · refine ⟨inR ⟨u, hu⟩, hlabR _, by rw [ht0R, hlabR]⟩

/-- Shifting the starting corner of a simple face by `s` steps keeps `faceLength` and `IsSimpleFace`. -/
private theorem simpleFace_shift {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hS : M.IsSimpleFace x) (s : ℕ) :
    let y := M.faceStep^[s] x
    M.faceLength y = M.faceLength x ∧
    M.IsSimpleFace y ∧
    ∀ j : ℕ, M.faceStep^[j] y = M.faceStep^[(s + j) % M.faceLength x] x := by
  intro y
  have hLpos : 0 < M.faceLength x := hM.faceLength_pos x
  have hiter : ∀ j, M.faceStep^[j] y = M.faceStep^[(s + j) % M.faceLength x] x := fun j => by
    dsimp [y]
    rw [← Function.iterate_add_apply, Nat.add_comm j s]
    exact (M.faceStep_iterate_mod_faceLength x (s + j)).symm
  have hfl : M.faceLength y = M.faceLength x := by
    unfold Map.faceLength
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro k
    change M.faceStep^[k] y = y ↔ M.faceStep^[k] x = x
    rw [hiter k, show y = M.faceStep^[s % M.faceLength x] x from (M.faceStep_iterate_mod_faceLength x s).symm]
    have h1 : M.faceStep^[(s + k) % M.faceLength x] x = M.faceStep^[s % M.faceLength x] x ↔
        (s + k) % M.faceLength x = s % M.faceLength x :=
      Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt (s + k) hLpos) (Nat.mod_lt s hLpos)
    have h2 : M.faceStep^[k] x = x ↔ k % M.faceLength x = 0 := by
      have h' : M.faceStep^[k % M.faceLength x] x = M.faceStep^[0] x ↔ k % M.faceLength x = 0 :=
        Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt k hLpos) hLpos
      rw [M.faceStep_iterate_mod_faceLength x k, Function.iterate_zero_apply] at h'
      exact h'
    rw [h1, h2]
    constructor
    · intro hEq
      have hdiv : M.faceLength x ∣ (s + k) - s := by
        have hmod : (s + k) % M.faceLength x = s % M.faceLength x := hEq
        exact (Nat.modEq_iff_dvd' (n := M.faceLength x) (Nat.le_add_right s k)).mp hmod.symm
      rw [Nat.add_sub_cancel_left] at hdiv
      exact Nat.mod_eq_zero_of_dvd hdiv
    · intro hk0
      rw [Nat.add_mod, hk0, Nat.add_zero, Nat.mod_mod]
  have hsf_iff : ∀ z, M.SameFace y z ↔ M.SameFace x z := fun z =>
    ⟨fun h => (M.sameFace_faceStep_iterate x s).trans h,
     fun h => (M.sameFace_faceStep_iterate x s).symm.trans h⟩
  refine ⟨hfl, ⟨fun z hz => by rw [hsf_iff] at hz ⊢; exact hS.1 z hz, fun i j hij => ?_⟩, hiter⟩
  rw [hiter i.1, hiter j.1] at hij
  have hidx := hS.2 ⟨(s + i.1) % M.faceLength x, Nat.mod_lt _ hLpos⟩
    ⟨(s + j.1) % M.faceLength x, Nat.mod_lt _ hLpos⟩ hij
  have hmod : (s + i.1) % M.faceLength x = (s + j.1) % M.faceLength x := congrArg Fin.val hidx
  have hiL : i.1 < M.faceLength x := by rw [← hfl]; exact i.2
  have hjL : j.1 < M.faceLength x := by rw [← hfl]; exact j.2
  have hsh : ∀ t < M.faceLength x,
      (s % M.faceLength x + t) % M.faceLength x =
        if s % M.faceLength x + t < M.faceLength x then s % M.faceLength x + t
        else s % M.faceLength x + t - M.faceLength x := fun t ht => by
    have hs := Nat.mod_lt s hLpos
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc (s % M.faceLength x + t) % M.faceLength x
          = ((s % M.faceLength x + t - M.faceLength x) + M.faceLength x) % M.faceLength x := by congr 1; omega
        _ = (s % M.faceLength x + t - M.faceLength x) % M.faceLength x := Nat.add_mod_right _ _
        _ = s % M.faceLength x + t - M.faceLength x := Nat.mod_eq_of_lt (by omega)
  have hmod' : (s % M.faceLength x + i.1) % M.faceLength x =
      (s % M.faceLength x + j.1) % M.faceLength x := by
    rw [Nat.add_mod s i.1, Nat.add_mod s j.1] at hmod
    rw [Nat.add_mod (s % M.faceLength x) i.1, Nat.add_mod (s % M.faceLength x) j.1, Nat.mod_mod]
    exact hmod
  rw [hsh i.1 hiL, hsh j.1 hjL] at hmod'
  have hs := Nat.mod_lt s hLpos
  apply Fin.ext
  split_ifs at hmod' <;> omega

/-- Reversing the orientation of a simple face via `y = M.t1 (M.faceStep^[s] x)` keeps `faceLength`
and `IsSimpleFace`, and traverses corners in reverse cyclic order. -/
private theorem simpleFace_reverse {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hS : M.IsSimpleFace x) (s : ℕ) :
    let L := M.faceLength x
    let y := M.t1 (M.faceStep^[s] x)
    M.faceLength y = L ∧
    M.IsSimpleFace y ∧
    ∀ j : ℕ, M.faceStep^[j] y = M.t1 (M.faceStep^[(s % L + L - j % L) % L] x) := by
  intro L y
  have hLpos : 0 < L := hM.faceLength_pos x
  have hstep_rev : ∀ k : ℕ,
      M.faceStep (M.t1 (M.faceStep^[k] x)) = M.t1 (M.faceStep^[(k % L + L - 1) % L] x) := by
    intro k
    let p := (k % L + L - 1) % L
    have hp1 : M.faceStep (M.faceStep^[p] x) = M.faceStep^[k] x := by
      rw [← Function.iterate_succ_apply' M.faceStep p x]
      rw [← M.faceStep_iterate_mod_faceLength x (p + 1), ← M.faceStep_iterate_mod_faceLength x k]
      congr 1
      have hkp : k % L < L := Nat.mod_lt k hLpos
      dsimp [p]
      by_cases hk0 : k % L = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show L - 1 + 1 = L by omega, Nat.mod_self]
      · have hmod : (k % L + L - 1) % L = k % L - 1 := by
          calc (k % L + L - 1) % L = ((k % L - 1) + L) % L := by congr 1; omega
            _ = (k % L - 1) % L := Nat.add_mod_right _ _
            _ = k % L - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show k % L - 1 + 1 = k % L by omega, Nat.mod_eq_of_lt hkp]
    have ht1 : M.t1 (M.faceStep^[k] x) = M.t0 (M.faceStep^[p] x) := by
      rw [← hp1]; change M.t1 (M.t1 (M.t0 (M.faceStep^[p] x))) = _; rw [hM.t1_t1]
    change M.t1 (M.t0 (M.t1 (M.faceStep^[k] x))) = _
    rw [ht1, hM.t0_t0]
  have hiter : ∀ j : ℕ, M.faceStep^[j] y = M.t1 (M.faceStep^[(s % L + L - j % L) % L] x) := by
    intro j
    induction j with
    | zero =>
      change M.t1 (M.faceStep^[s] x) = M.t1 (M.faceStep^[(s % L + L - 0 % L) % L] x)
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
      exact congrArg M.t1 (M.faceStep_iterate_mod_faceLength x s).symm
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hstep_rev]
      congr 1
      have harg : (((s % L + L - j % L) % L) % L + L - 1) % L =
          (s % L + L - (j + 1) % L) % L := by
        rw [Nat.mod_mod]
        have hs := Nat.mod_lt s hLpos
        have hj := Nat.mod_lt j hLpos
        by_cases hjL : j % L + 1 < L
        · have h1 : (j + 1) % L = j % L + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hjL]
          rw [h1]
          by_cases hlt : j % L < s % L
          · have ha : (s % L + L - j % L) % L = s % L - j % L := by
              calc (s % L + L - j % L) % L = ((s % L - j % L) + L) % L := by congr 1; omega
                _ = (s % L - j % L) % L := Nat.add_mod_right _ _
                _ = s % L - j % L := Nat.mod_eq_of_lt (by omega)
            rw [ha]; congr 1; omega
          · by_cases heq : j % L = s % L
            · rw [heq, show s % L + L - s % L = L by omega, Nat.mod_self, Nat.zero_add]
              congr 1; omega
            · have ha : (s % L + L - j % L) % L = s % L + L - j % L := Nat.mod_eq_of_lt (by omega)
              rw [ha]
              calc (s % L + L - j % L + L - 1) % L = ((s % L + L - (j % L + 1)) + L) % L := by congr 1; omega
                _ = (s % L + L - (j % L + 1)) % L := Nat.add_mod_right _ _
        · have hj_eq : j % L = L - 1 := by omega
          have hj1 : (j + 1) % L = 0 := by
            rw [Nat.add_mod, hj_eq]
            by_cases hL1 : L = 1
            · simp [hL1]
            · rw [Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega, Nat.mod_self]
          rw [hj_eq, hj1, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
          by_cases hsL : s % L + 1 < L
          · have ha : (s % L + L - (L - 1)) % L = s % L + 1 := by
              rw [show s % L + L - (L - 1) = s % L + 1 by omega, Nat.mod_eq_of_lt hsL]
            rw [ha, show s % L + 1 + L - 1 = s % L + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
          · have hs_eq : s % L = L - 1 := by omega
            rw [hs_eq, show L - 1 + L - (L - 1) = L by omega, Nat.mod_self, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      rw [harg]
  have hfl : M.faceLength y = L := by
    dsimp only [L]; unfold Map.faceLength
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro k
    change M.faceStep^[k] y = y ↔ M.faceStep^[k] x = x
    rw [hiter k, show y = M.t1 (M.faceStep^[s % L] x) from congrArg M.t1 (M.faceStep_iterate_mod_faceLength x s).symm]
    have h1 : M.t1 (M.faceStep^[(s % L + L - k % L) % L] x) = M.t1 (M.faceStep^[s % L] x) ↔
        (s % L + L - k % L) % L = s % L := by
      constructor
      · intro hEq
        exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hLpos) (Nat.mod_lt s hLpos)).mp
          (hM.t1_injective hEq)
      · intro hEq; rw [hEq]
    have h2 : M.faceStep^[k] x = x ↔ k % L = 0 := by
      have h' : M.faceStep^[k % M.faceLength x] x = M.faceStep^[0] x ↔ k % M.faceLength x = 0 :=
        Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt k hLpos) hLpos
      rw [M.faceStep_iterate_mod_faceLength x k, Function.iterate_zero_apply] at h'
      exact h'
    rw [h1, h2]
    have hs := Nat.mod_lt s hLpos
    have hk := Nat.mod_lt k hLpos
    by_cases hle : k % L ≤ s % L
    · have hmod : (s % L + L - k % L) % L = s % L - k % L := by
        calc (s % L + L - k % L) % L = ((s % L - k % L) + L) % L := by congr 1; omega
          _ = (s % L - k % L) % L := Nat.add_mod_right _ _
          _ = s % L - k % L := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    · have hmod : (s % L + L - k % L) % L = s % L + L - k % L := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
  have hsf_iff : ∀ z, M.SameFace y z ↔ M.SameFace x z := fun z =>
    ⟨fun h => ((M.sameFace_faceStep_iterate x s).trans (M.sameFace_t1 _)).trans h,
     fun h => ((M.sameFace_faceStep_iterate x s).trans (M.sameFace_t1 _)).symm.trans h⟩
  refine ⟨hfl, ⟨fun z hz => by rw [hsf_iff] at hz ⊢; exact hS.1 z hz, fun i j hij => ?_⟩, hiter⟩
  rw [hiter i.1, hiter j.1] at hij
  have hsv : M.SameVertex (M.faceStep^[(s % L + L - i.1 % L) % L] x)
      (M.faceStep^[(s % L + L - j.1 % L) % L] x) :=
    (M.sameVertex_t1 _).trans (hij.trans (M.sameVertex_t1 _).symm)
  have hidx := hS.2 ⟨(s % L + L - i.1 % L) % L, Nat.mod_lt _ hLpos⟩
    ⟨(s % L + L - j.1 % L) % L, Nat.mod_lt _ hLpos⟩ hsv
  have hmod : (s % L + L - i.1 % L) % L = (s % L + L - j.1 % L) % L := congrArg Fin.val hidx
  have hiL : i.1 < L := by rw [← hfl]; exact i.2
  have hjL : j.1 < L := by rw [← hfl]; exact j.2
  rw [Nat.mod_eq_of_lt hiL, Nat.mod_eq_of_lt hjL] at hmod
  have hrv : ∀ t < L, (s % L + L - t) % L = if t ≤ s % L then s % L - t else s % L + L - t := fun t ht => by
    have hs := Nat.mod_lt s hLpos
    split_ifs with hle
    · calc (s % L + L - t) % L = ((s % L - t) + L) % L := by congr 1; omega
        _ = (s % L - t) % L := Nat.add_mod_right _ _
        _ = s % L - t := Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hrv i.1 hiL, hrv j.1 hjL] at hmod
  have hs := Nat.mod_lt s hLpos
  apply Fin.ext
  split_ifs at hmod <;> omega

/-- Subdivide a non-loop edge `(s₀, s₁)` in a valid sphere `NodeMap` and add a parallel chord
across the subdivided edge, producing a valid sphere `NodeMap` realizing all edges of `M` and
containing a clean simple triangular face with corner labels `[some s₀, none, some s₁]`. -/
private theorem NodeMap.subdivide_and_chord_triangle {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {e : Fin M.F} {s₀ s₁ : ℕ} (hs₀ : M.lab e = some s₀) (hs₁ : M.lab (M.t0 e) = some s₁)
    (hne : s₀ ≠ s₁) :
    ∃ (M' : NodeMap) (f_tri : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : Fin M'.F, ∀ v, M'.lab z = some v → M.IsNode v) ∧
      (∀ u : Fin M.F, ∃ z : Fin M'.F, M'.lab z = M.lab u ∧ M'.lab (M'.t0 z) = M.lab (M.t0 u)) ∧
      M'.faceLength f_tri = 3 ∧
      M'.IsSimpleFace f_tri ∧
      M'.lab f_tri = some s₀ ∧
      M'.lab (M'.faceStep f_tri) = none ∧
      M'.lab (M'.faceStep^[2] f_tri) = some s₁ := by
  -- Step 1: Subdivide edge `e` with an unlabeled degree-2 midpoint.
  let Ms : NodeMap :=
    { toMap := M.toMap.subdivideEdge e
      lab := fun z => if h : z.1 < M.F then M.lab ⟨z.1, h⟩ else none }
  have hMs_cl : Ms.toMap.IsClosed := Map.subdivideEdge_isClosed hM.1 e
  have hMs_χ : Ms.eulerChar = 2 := (Map.eulerChar_subdivideEdge hM.1 e).trans hχ
  have hMs_lab_old : ∀ u : Fin M.F, Ms.lab (M.toMap.oldFlag u) = M.lab u := fun u => by
    simp [Ms, Map.oldFlag, u.2]
  have hMs_lab_new : ∀ z : Fin Ms.F, M.F ≤ z.1 → Ms.lab z = none := fun z hz => by
    simp [Ms, Nat.not_lt.mpr hz]
  have hMs_val : Ms.IsValid := by
    refine ⟨hMs_cl, fun z => ?_, fun a b v ha hb => ?_⟩
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · constructor
        · change Ms.lab ((M.toMap.subdivideEdge e).t1 (M.toMap.oldFlag u)) = _
          have ht1 : (M.toMap.subdivideEdge e).t1 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t1 u) := by
            simp [Map.subdivideEdge, Map.oldFlag, u.2]
          rw [ht1, hMs_lab_old, hMs_lab_old, (hM.2.1 u).1]
        · change Ms.lab (M.toMap.extT2 (M.toMap.oldFlag u)) = _
          rw [Map.extT2_old, hMs_lab_old, hMs_lab_old, (hM.2.1 u).2]
      · exact ⟨by
            have ht1 : Ms.t1 M.toMap.newFlag0 = M.toMap.newFlag1 := by simp [Ms, Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
            rw [ht1, hMs_lab_new _ (by simp [Map.newFlag1]), hMs_lab_new _ (by simp [Map.newFlag0])],
          by
            have ht2 : Ms.t2 M.toMap.newFlag0 = M.toMap.newFlag2 := M.toMap.extT2_new0
            rw [ht2, hMs_lab_new _ (by simp [Map.newFlag2]), hMs_lab_new _ (by simp [Map.newFlag0])]⟩
      · exact ⟨by
            have ht1 : Ms.t1 M.toMap.newFlag1 = M.toMap.newFlag0 := by simp [Ms, Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
            rw [ht1, hMs_lab_new _ (by simp [Map.newFlag0]), hMs_lab_new _ (by simp [Map.newFlag1])],
          by
            have ht2 : Ms.t2 M.toMap.newFlag1 = M.toMap.newFlag3 := M.toMap.extT2_new1
            rw [ht2, hMs_lab_new _ (by simp [Map.newFlag3]), hMs_lab_new _ (by simp [Map.newFlag1])]⟩
      · exact ⟨by
            have ht1 : Ms.t1 M.toMap.newFlag2 = M.toMap.newFlag3 := by simp [Ms, Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
            rw [ht1, hMs_lab_new _ (by simp [Map.newFlag3]), hMs_lab_new _ (by simp [Map.newFlag2])],
          by
            have ht2 : Ms.t2 M.toMap.newFlag2 = M.toMap.newFlag0 := M.toMap.extT2_new2
            rw [ht2, hMs_lab_new _ (by simp [Map.newFlag0]), hMs_lab_new _ (by simp [Map.newFlag2])]⟩
      · exact ⟨by
            have ht1 : Ms.t1 M.toMap.newFlag3 = M.toMap.newFlag2 := by simp [Ms, Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
            rw [ht1, hMs_lab_new _ (by simp [Map.newFlag2]), hMs_lab_new _ (by simp [Map.newFlag3])],
          by
            have ht2 : Ms.t2 M.toMap.newFlag3 = M.toMap.newFlag1 := M.toMap.extT2_new3
            rw [ht2, hMs_lab_new _ (by simp [Map.newFlag1]), hMs_lab_new _ (by simp [Map.newFlag3])]⟩
    · have ha_lt : a.1 < M.F := by by_contra h; rw [hMs_lab_new a (by omega)] at ha; cases ha
      have hb_lt : b.1 < M.F := by by_contra h; rw [hMs_lab_new b (by omega)] at hb; cases hb
      have ha' : M.lab ⟨a.1, ha_lt⟩ = some v := by simpa [Ms, ha_lt] using ha
      have hb' : M.lab ⟨b.1, hb_lt⟩ = some v := by simpa [Ms, hb_lt] using hb
      exact (Map.sameVertex_subdivideEdge_old_iff M.toMap e).mpr (hM.2.2 ⟨a.1, ha_lt⟩ ⟨b.1, hb_lt⟩ v ha' hb')
  -- Compute `faceStep` in `Ms` starting at `x := M.toMap.oldFlag e`.
  let x : Fin Ms.F := M.toMap.oldFlag e
  let y : Fin Ms.F := M.toMap.oldFlag (M.faceStep e)
  have hstep1 : Ms.faceStep x = M.toMap.newFlag1 := by
    change Ms.t1 (Ms.t0 (M.toMap.oldFlag e)) = _
    have ht0 : Ms.t0 (M.toMap.oldFlag e) = M.toMap.newFlag0 := by simp [Ms, Map.subdivideEdge, Map.oldFlag, e.2]
    rw [ht0]; simp [Ms, Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
  have hstep2 : Ms.faceStep M.toMap.newFlag1 = y := by
    change Ms.t1 (Ms.t0 M.toMap.newFlag1) = _
    have ht0 : Ms.t0 M.toMap.newFlag1 = M.toMap.oldFlag (M.t0 e) := by simp [Ms, Map.subdivideEdge, Map.newFlag1]
    rw [ht0]; simp [Ms, Map.subdivideEdge, Map.oldFlag, (M.t0 e).2, y, Map.faceStep]
  have hiter2 : Ms.faceStep^[2] x = y := by
    change Ms.faceStep (Ms.faceStep x) = y; rw [hstep1, hstep2]
  have hlab_x : Ms.lab x = some s₀ := (hMs_lab_old e).trans hs₀
  have hlab_n1 : Ms.lab M.toMap.newFlag1 = none := hMs_lab_new _ (by simp [Map.newFlag1])
  have hlab_y : Ms.lab y = some s₁ := by
    rw [hMs_lab_old]; exact (clr_lab_sv hM (M.sameVertex_t1 (M.t0 e)).symm).trans hs₁
  have hxy_ne : x ≠ y := fun h => by
    have := congrArg Ms.lab h; rw [hlab_x, hlab_y] at this; exact hne (Option.some.inj this)
  have hxy_orb : Ms.SameFaceOrbit x y := ⟨2, hiter2⟩
  have hfl_gt2 : 2 < Ms.faceLength x := by
    by_contra hle
    have hpos := hMs_cl.faceLength_pos x
    have h12 : Ms.faceLength x = 1 ∨ Ms.faceLength x = 2 := by omega
    rcases h12 with h1 | h2
    · have hp := Ms.toMap.faceStep_iterate_faceLength x
      rw [h1, Function.iterate_one, hstep1] at hp
      have := congrArg Ms.lab hp; rw [hlab_n1, hlab_x] at this; cases this
    · have hp := Ms.toMap.faceStep_iterate_faceLength x
      rw [h2, hiter2] at hp; exact hxy_ne hp.symm
  -- Step 2: Add chord `(x, y)` in `Ms`.
  let M' : NodeMap := Ms.addEdge x y
  let f_tri : Fin M'.F := Ms.toMap.oldFlag x
  have hM'_val : M'.IsValid := Ms.addEdge_isValid hMs_val hxy_orb hxy_ne
  have hM'_χ : M'.eulerChar = 2 := (Ms.addEdge_eulerChar hMs_val hxy_orb hxy_ne).trans hMs_χ
  have hfl_tri : M'.faceLength f_tri = 3 := (Map.faceLength_addEdge hMs_cl hxy_orb hxy_ne hfl_gt2 hiter2).1
  obtain ⟨hpref1, hk_step, hk1_step, _, _, _⟩ := Map.addEdge_faceStep_prefix hMs_cl hxy_orb hxy_ne hfl_gt2 hiter2
  have hf0 : M'.faceStep^[0] f_tri = Ms.toMap.oldFlag x := rfl
  have hf1 : M'.faceStep^[1] f_tri = Ms.toMap.oldFlag M.toMap.newFlag1 := by
    have h1 := hpref1 1 (by omega)
    simp only [Function.iterate_one] at h1
    exact h1.trans (congrArg Ms.toMap.oldFlag hstep1)
  have hf2 : M'.faceStep^[2] f_tri = Ms.toMap.newFlag1 := hk_step
  have hlab_f0 : M'.lab f_tri = some s₀ := by
    change M'.lab (Ms.toMap.oldFlag x) = _; dsimp [M', NodeMap.addEdge]; simp [Map.oldFlag, x.2, hlab_x]
  have hlab_f1 : M'.lab (M'.faceStep f_tri) = none := by
    change M'.lab (M'.faceStep^[1] f_tri) = _; rw [hf1]
    dsimp [M', NodeMap.addEdge]; simp [Map.oldFlag, hlab_n1]
  have hlab_f2 : M'.lab (M'.faceStep^[2] f_tri) = some s₁ := by
    rw [hf2]; dsimp [M', NodeMap.addEdge]; simp [Map.newFlag1, hlab_y]
  -- Prove `M'.IsSimpleFace f_tri`:
  have hS_tri : M'.IsSimpleFace f_tri := by
    -- Enumerate all 6 flags of `f_tri`: `f0, f1, f2` and their `t0`-partners.
    have hface_6 : ∀ z : Fin M'.F, M'.SameFace f_tri z →
        z = Ms.toMap.oldFlag x ∨ z = Ms.toMap.oldFlag M.toMap.newFlag0 ∨
        z = Ms.toMap.oldFlag M.toMap.newFlag1 ∨ z = Ms.toMap.oldFlag (M.toMap.oldFlag (M.t0 e)) ∨
        z = Ms.toMap.newFlag1 ∨ z = Ms.toMap.newFlag0 := by
      intro z hz
      have hbi := (Map.faceFlagsEquiv hM'_val.1 f_tri).surjective ⟨z, hz⟩
      obtain ⟨⟨⟨i, hi⟩, b⟩, hEq⟩ := hbi
      have hval := congrArg Subtype.val hEq
      rw [hfl_tri] at hi
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      cases b <;> rcases hi3 with rfl | rfl | rfl
      · rw [Map.faceFlagsEquiv_apply_false] at hval; exact Or.inl hval.symm
      · rw [Map.faceFlagsEquiv_apply_false, hf1] at hval; exact Or.inr (Or.inr (Or.inl hval.symm))
      · rw [Map.faceFlagsEquiv_apply_false, hf2] at hval; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hval.symm))))
      · rw [Map.faceFlagsEquiv_apply_true] at hval
        simp only [Function.iterate_zero_apply] at hval
        have ht0 : M'.t0 (Ms.toMap.oldFlag x) = Ms.toMap.oldFlag M.toMap.newFlag0 := by
          change Ms.toMap.extT0 (Ms.toMap.oldFlag x) = _
          rw [Map.extT0_old]; congr 1; simp [Ms, Map.subdivideEdge, x, Map.oldFlag, e.2]
        exact Or.inr (Or.inl (hval.symm.trans ht0))
      · rw [Map.faceFlagsEquiv_apply_true] at hval
        change M'.t0 (M'.faceStep^[1] f_tri) = z at hval
        rw [hf1] at hval
        have ht0 : M'.t0 (Ms.toMap.oldFlag M.toMap.newFlag1) = Ms.toMap.oldFlag (M.toMap.oldFlag (M.t0 e)) := by
          change Ms.toMap.extT0 (Ms.toMap.oldFlag M.toMap.newFlag1) = _
          rw [Map.extT0_old]; congr 1; simp [Ms, Map.subdivideEdge, Map.newFlag1]
        exact Or.inr (Or.inr (Or.inr (Or.inl (hval.symm.trans ht0))))
      · rw [Map.faceFlagsEquiv_apply_true] at hval
        change M'.t0 (M'.faceStep^[2] f_tri) = z at hval
        rw [hf2] at hval
        have ht0 : M'.t0 Ms.toMap.newFlag1 = Ms.toMap.newFlag0 := Ms.toMap.extT0_new1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hval.symm.trans ht0)))))
    refine ⟨fun z hz htz => ?_, fun i j hij => ?_⟩
    · -- No flag of `f_tri` has its `t2` in `f_tri`!
      have ht2_val : ∀ a : Fin M.F, M'.t2 (Ms.toMap.oldFlag (M.toMap.oldFlag a)) =
          Ms.toMap.oldFlag (M.toMap.oldFlag (M.t2 a)) := fun a => by
        change Ms.toMap.extT2 (Ms.toMap.oldFlag (M.toMap.oldFlag a)) = _
        rw [Map.extT2_old]; congr 1; exact M.toMap.extT2_old a
      rcases hface_6 z hz with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ht2_val e] at htz
        rcases hface_6 _ htz with h | h | h | h | h | h
        · exact hM.1.t2_ne e (M.toMap.oldFlag_injective (Ms.toMap.oldFlag_injective h))
        · exact M.toMap.oldFlag_ne_newFlag0 _ (Ms.toMap.oldFlag_injective h)
        · exact M.toMap.oldFlag_ne_newFlag1 _ (Ms.toMap.oldFlag_injective h)
        · exact hM.1.t2_ne_t0 e (M.toMap.oldFlag_injective (Ms.toMap.oldFlag_injective h))
        · exact Ms.toMap.oldFlag_ne_newFlag1 _ h
        · exact Ms.toMap.oldFlag_ne_newFlag0 _ h
      · have h2 : M'.t2 (Ms.toMap.oldFlag M.toMap.newFlag0) = Ms.toMap.oldFlag M.toMap.newFlag2 := by
          change Ms.toMap.extT2 (Ms.toMap.oldFlag M.toMap.newFlag0) = _
          rw [Map.extT2_old]; exact congrArg Ms.toMap.oldFlag M.toMap.extT2_new0
        rw [h2] at htz
        rcases hface_6 _ htz with h | h | h | h | h | h
        · exact M.toMap.oldFlag_ne_newFlag2 _ (Ms.toMap.oldFlag_injective h).symm
        · have := congrArg Fin.val (Ms.toMap.oldFlag_injective h); simp [Map.newFlag0, Map.newFlag2] at this
        · have := congrArg Fin.val (Ms.toMap.oldFlag_injective h); simp [Map.newFlag1, Map.newFlag2] at this
        · exact M.toMap.oldFlag_ne_newFlag2 _ (Ms.toMap.oldFlag_injective h).symm
        · exact Ms.toMap.oldFlag_ne_newFlag1 _ h
        · exact Ms.toMap.oldFlag_ne_newFlag0 _ h
      · have h2 : M'.t2 (Ms.toMap.oldFlag M.toMap.newFlag1) = Ms.toMap.oldFlag M.toMap.newFlag3 := by
          change Ms.toMap.extT2 (Ms.toMap.oldFlag M.toMap.newFlag1) = _
          rw [Map.extT2_old]; exact congrArg Ms.toMap.oldFlag M.toMap.extT2_new1
        rw [h2] at htz
        rcases hface_6 _ htz with h | h | h | h | h | h
        · exact M.toMap.oldFlag_ne_newFlag3 _ (Ms.toMap.oldFlag_injective h).symm
        · have := congrArg Fin.val (Ms.toMap.oldFlag_injective h); simp [Map.newFlag0, Map.newFlag3] at this
        · have := congrArg Fin.val (Ms.toMap.oldFlag_injective h); simp [Map.newFlag1, Map.newFlag3] at this
        · exact M.toMap.oldFlag_ne_newFlag3 _ (Ms.toMap.oldFlag_injective h).symm
        · exact Ms.toMap.oldFlag_ne_newFlag1 _ h
        · exact Ms.toMap.oldFlag_ne_newFlag0 _ h
      · rw [ht2_val (M.t0 e)] at htz
        rcases hface_6 _ htz with h | h | h | h | h | h
        · exact hM.1.t0_t2_ne e (by rw [hM.1.t0_t2]; exact M.toMap.oldFlag_injective (Ms.toMap.oldFlag_injective h))
        · exact M.toMap.oldFlag_ne_newFlag0 _ (Ms.toMap.oldFlag_injective h)
        · exact M.toMap.oldFlag_ne_newFlag1 _ (Ms.toMap.oldFlag_injective h)
        · exact hM.1.t2_ne (M.t0 e) (M.toMap.oldFlag_injective (Ms.toMap.oldFlag_injective h))
        · exact Ms.toMap.oldFlag_ne_newFlag1 _ h
        · exact Ms.toMap.oldFlag_ne_newFlag0 _ h
      · have h2 : M'.t2 Ms.toMap.newFlag1 = Ms.toMap.newFlag3 := Ms.toMap.extT2_new1
        rw [h2] at htz
        rcases hface_6 _ htz with h | h | h | h | h | h
        · exact Ms.toMap.oldFlag_ne_newFlag3 _ h.symm
        · exact Ms.toMap.oldFlag_ne_newFlag3 _ h.symm
        · exact Ms.toMap.oldFlag_ne_newFlag3 _ h.symm
        · exact Ms.toMap.oldFlag_ne_newFlag3 _ h.symm
        · have := congrArg Fin.val h; simp [Map.newFlag1, Map.newFlag3] at this
        · have := congrArg Fin.val h; simp [Map.newFlag0, Map.newFlag3] at this
      · have h2 : M'.t2 Ms.toMap.newFlag0 = Ms.toMap.newFlag2 := Ms.toMap.extT2_new0
        rw [h2] at htz
        rcases hface_6 _ htz with h | h | h | h | h | h
        · exact Ms.toMap.oldFlag_ne_newFlag2 _ h.symm
        · exact Ms.toMap.oldFlag_ne_newFlag2 _ h.symm
        · exact Ms.toMap.oldFlag_ne_newFlag2 _ h.symm
        · exact Ms.toMap.oldFlag_ne_newFlag2 _ h.symm
        · have := congrArg Fin.val h; simp [Map.newFlag1, Map.newFlag2] at this
        · have := congrArg Fin.val h; simp [Map.newFlag0, Map.newFlag2] at this
    · -- All 3 corners have distinct labels (`some s₀`, `none`, `some s₁`), hence distinct vertices!
      have hl := clr_lab_sv hM'_val hij
      have hi3 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
      have hj3 : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by have := j.2; omega
      rcases hi3 with hi0 | hi1 | hi2 <;> rcases hj3 with hj0 | hj1 | hj2
      · exact Fin.ext (by omega)
      · rw [hi0, hj1] at hl; change M'.lab f_tri = M'.lab (M'.faceStep f_tri) at hl
        rw [hlab_f0, hlab_f1] at hl; cases hl
      · rw [hi0, hj2] at hl; change M'.lab f_tri = M'.lab (M'.faceStep^[2] f_tri) at hl
        rw [hlab_f0, hlab_f2] at hl; exact absurd (Option.some.inj hl) hne
      · rw [hi1, hj0] at hl; change M'.lab (M'.faceStep f_tri) = M'.lab f_tri at hl
        rw [hlab_f0, hlab_f1] at hl; cases hl
      · exact Fin.ext (by omega)
      · rw [hi1, hj2] at hl; change M'.lab (M'.faceStep f_tri) = M'.lab (M'.faceStep^[2] f_tri) at hl
        rw [hlab_f1, hlab_f2] at hl; cases hl
      · rw [hi2, hj0] at hl; change M'.lab (M'.faceStep^[2] f_tri) = M'.lab f_tri at hl
        rw [hlab_f0, hlab_f2] at hl; exact absurd (Option.some.inj hl).symm hne
      · rw [hi2, hj1] at hl; change M'.lab (M'.faceStep^[2] f_tri) = M'.lab (M'.faceStep f_tri) at hl
        rw [hlab_f1, hlab_f2] at hl; cases hl
      · exact Fin.ext (by omega)
  refine ⟨M', f_tri, hM'_val, hM'_χ, fun z v hv => ?_, fun u => ?_, hfl_tri, hS_tri, hlab_f0, hlab_f1, hlab_f2⟩
  · have hz_is : M'.IsNode v := ⟨z, hv⟩
    rw [NodeMap.addEdge_isNode_iff] at hz_is
    obtain ⟨w, hw⟩ := hz_is
    have hw_lt : w.1 < M.F := by by_contra h; rw [hMs_lab_new w (by omega)] at hw; cases hw
    exact ⟨⟨w.1, hw_lt⟩, by simpa [Ms, hw_lt] using hw⟩
  · -- Every edge `u` of `M`: if `u` is on edge `e`, realized by the new chord `newFlag0`/`newFlag1`;
    -- otherwise untouched by both `subdivideEdge` and `addEdge`!
    by_cases h1 : u = e
    · subst h1
      refine ⟨Ms.toMap.newFlag0, ?_, ?_⟩
      · dsimp [M', NodeMap.addEdge]; simp [Map.newFlag0, hlab_x, hs₀]
      · change M'.lab (Ms.toMap.extT0 Ms.toMap.newFlag0) = _; rw [Map.extT0_new0]
        dsimp [M', NodeMap.addEdge]; simp [Map.newFlag1, hlab_y, hs₁]
    · by_cases h2 : u = M.t0 e
      · subst h2
        refine ⟨Ms.toMap.newFlag1, ?_, ?_⟩
        · dsimp [M', NodeMap.addEdge]; simp [Map.newFlag1, hlab_y, hs₁]
        · change M'.lab (Ms.toMap.extT0 Ms.toMap.newFlag1) = _; rw [Map.extT0_new1]
          dsimp [M', NodeMap.addEdge]; simp [Map.newFlag0, hlab_x, hM.1.t0_t0, hs₀]
      · by_cases h3 : u = M.t2 e
        · subst h3
          refine ⟨Ms.toMap.newFlag0, ?_, ?_⟩
          · dsimp [M', NodeMap.addEdge]; simp [Map.newFlag0, hlab_x, hs₀, (hM.2.1 e).2]
          · change M'.lab (Ms.toMap.extT0 Ms.toMap.newFlag0) = _; rw [Map.extT0_new0]
            dsimp [M', NodeMap.addEdge]; simp [Map.newFlag1, hlab_y, hM.1.t0_t2, (hM.2.1 (M.t0 e)).2, hs₁]
        · by_cases h4 : u = M.t0 (M.t2 e)
          · subst h4
            refine ⟨Ms.toMap.newFlag1, ?_, ?_⟩
            · dsimp [M', NodeMap.addEdge]; simp [Map.newFlag1, hlab_y, hM.1.t0_t2, (hM.2.1 (M.t0 e)).2, hs₁]
            · change M'.lab (Ms.toMap.extT0 Ms.toMap.newFlag1) = _; rw [Map.extT0_new1]
              dsimp [M', NodeMap.addEdge]; simp [Map.newFlag0, hlab_x, hM.1.t0_t0, (hM.2.1 e).2, hs₀]
          · refine ⟨Ms.toMap.oldFlag (M.toMap.oldFlag u), ?_, ?_⟩
            · have hlt : (Ms.toMap.oldFlag (M.toMap.oldFlag u)).1 < Ms.F := (M.toMap.oldFlag u).2
              have hlab_eq : M'.lab (Ms.toMap.oldFlag (M.toMap.oldFlag u)) = Ms.lab (M.toMap.oldFlag u) := by
                change (if h : (Ms.toMap.oldFlag (M.toMap.oldFlag u)).1 < Ms.F then Ms.lab ⟨_, h⟩ else _) = _
                rw [dite_eq_left hlt]; rfl
              exact hlab_eq.trans (hMs_lab_old u)
            · change M'.lab (Ms.toMap.extT0 (Ms.toMap.oldFlag (M.toMap.oldFlag u))) = _
              rw [Map.extT0_old]
              have ht0 : Ms.t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) := by
                simp [Ms, Map.subdivideEdge, Map.oldFlag, u.2, h1, h2, h3, h4]
              rw [ht0]
              have hlt : (Ms.toMap.oldFlag (M.toMap.oldFlag (M.t0 u))).1 < Ms.F := (M.toMap.oldFlag (M.t0 u)).2
              have hlab_eq : M'.lab (Ms.toMap.oldFlag (M.toMap.oldFlag (M.t0 u))) = Ms.lab (M.toMap.oldFlag (M.t0 u)) := by
                change (if h : (Ms.toMap.oldFlag (M.toMap.oldFlag (M.t0 u))).1 < Ms.F then Ms.lab ⟨_, h⟩ else _) = _
                rw [dite_eq_left hlt]; rfl
              exact hlab_eq.trans (hMs_lab_old (M.t0 u))

/-- Join a valid sphere `NodeMap` with a planar graph on a disjoint set of vertex labels,
producing a valid sphere `NodeMap` realizing all edges of both. -/
private theorem NodeMap.join_disjoint_planar {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {H : Graph} (hH : H.IsValid) (hplan : H.EmbedsIn 2 True)
    {S : Finset ℕ} (_hS : ∀ v ∈ S, v < H.n)
    (hdisj : ∀ v ∈ S, ¬ M.IsNode v) :
    ∃ M' : NodeMap,
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ u : Fin M.F, ∃ z : Fin M'.F, M'.lab z = M.lab u ∧ M'.lab (M'.t0 z) = M.lab (M.t0 u)) ∧
      (∀ u v, u ∈ S → v ∈ S → H.adj.Adj u v →
        ∃ z : Fin M'.F, M'.lab z = some u ∧ M'.lab (M'.t0 z) = some v) := by
  classical
  obtain ⟨NH, hNH, hNHχ, _, hNHadj⟩ := (embedsIn_sphere_iff_adj_nodeMap hH).mp hplan
  let NHr := NH.restrictLab (· ∈ S)
  have hNHr_val : NHr.IsValid := NH.restrictLab_isValid hNH (· ∈ S)
  have hdisj' : ∀ v, M.IsNode v → ¬ NHr.IsNode v := by
    intro v hv ⟨z, hz⟩
    exact hdisj v ((NodeMap.restrictLab_eq_some_iff (· ∈ S)).mp hz).2 hv
  obtain ⟨hJval, hJχ, hJL, hJR, _, _⟩ :=
    M.joinBridge_props hM hNHr_val hdisj' ⟨0, hM.1.1⟩ ⟨0, hNHr_val.1.1⟩
  have hNHr_χ : NHr.eulerChar = 2 := hNHχ
  refine ⟨M.joinBridge NHr ⟨0, hM.1.1⟩ ⟨0, hNHr_val.1.1⟩, hJval, by omega,
    fun u => ⟨_, hJL u⟩, fun u v hu hv huv => ?_⟩
  obtain ⟨z, hzu, hzv⟩ := hNHadj u v huv
  have hz' : NHr.lab z = some u := (NodeMap.restrictLab_eq_some_iff (· ∈ S)).mpr ⟨hzu, hu⟩
  have hzt0' : NHr.lab (NHr.t0 z) = some v := (NodeMap.restrictLab_eq_some_iff (· ∈ S)).mpr ⟨hzv, hv⟩
  obtain ⟨h1, h2⟩ := hJR z
  exact ⟨_, h1.trans hz', h2.trans hzt0'⟩

public section

/-- Turn a valid sphere `NodeMap` realizing all edges of a valid graph `G` into `G.EmbedsIn 2 True`
by adding labeled leaves for any missing isolated vertices `< G.n`. -/
theorem embedsIn_sphere_of_realizing_nodeMap {G : Graph} (hG : G.IsValid)
    {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (hadj : ∀ u v, G.adj.Adj u v → ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) :
    G.EmbedsIn 2 True := by
  classical
  suffices hadd : ∀ (k : ℕ), ∃ M' : NodeMap,
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ v < k, M'.IsNode v) ∧
      (∀ u v, G.adj.Adj u v → ∃ z : Fin M'.F, M'.lab z = some u ∧ M'.lab (M'.t0 z) = some v) by
    obtain ⟨M', hM', hχ', hnodes, hadj'⟩ := hadd G.n
    exact (embedsIn_sphere_iff_adj_nodeMap hG).mpr ⟨M', hM', hχ', hnodes, hadj'⟩
  intro k
  induction k with
  | zero => exact ⟨M, hM, hχ, fun _ h => by omega, hadj⟩
  | succ k ih =>
    obtain ⟨Mk, hMk, hχk, hnodesk, hadjk⟩ := ih
    by_cases hk : Mk.IsNode k
    · exact ⟨Mk, hMk, hχk, fun v hv => if h : v < k then hnodesk v h else (show v = k by omega) ▸ hk, hadjk⟩
    · let M' := clrAddLabeledLeaf Mk ⟨0, hMk.1.1⟩ k
      have hM'v : M'.IsValid := clrAddLabeledLeaf_isValid hMk ⟨0, hMk.1.1⟩ hk
      have hM'χ : M'.eulerChar = 2 := (Map.eulerChar_addLeaf hMk.1 ⟨0, hMk.1.1⟩).trans hχk
      refine ⟨M', hM'v, hM'χ, fun v hv => ?_, fun u w huw => ?_⟩
      · by_cases hlt : v < k
        · obtain ⟨z, hz⟩ := hnodesk v hlt
          exact ⟨Mk.toMap.oldFlag z, by dsimp [M', clrAddLabeledLeaf]; simp [Map.oldFlag, z.2, hz]⟩
        · have rfl_v : v = k := by omega
          subst rfl_v
          exact ⟨Mk.toMap.newFlag1, by dsimp [M', clrAddLabeledLeaf]; simp [Map.newFlag1]⟩
      · obtain ⟨z, hzu, hzw⟩ := hadjk u w huw
        refine ⟨Mk.toMap.oldFlag z, ?_, ?_⟩
        · dsimp [M', clrAddLabeledLeaf]; simp [Map.oldFlag, z.2, hzu]
        · change M'.lab (Mk.toMap.extT0 (Mk.toMap.oldFlag z)) = _
          rw [Map.extT0_old]
          dsimp [M', clrAddLabeledLeaf]; simp [Map.oldFlag, (Mk.t0 z).2, hzw]

end

/-! ## Section 2: Planar disk-deletion equivalence (Lemma 9.4) -/

/-- Helper: cyclic order bijection lemma. If `ω` and `C` are nodup lists of equal length `k ≥ 3`
with the same elements, then either `ω` is a cyclic shift/reversal of `C` (every consecutive pair
of `C` is consecutive in `ω`) OR there exists `i : Fin k` such that `C[i]` and `C[(i+1)%k]` are
NOT consecutive in `ω`, yielding two other elements `c, d ∈ C` with `Crosses ω C[i] C[(i+1)%k] c d`. -/
private theorem cyclic_order_shift_or_crosses {C ω : List ℕ}
    (hC3 : 3 ≤ C.length) (hlen : ω.length = C.length)
    (hCnd : C.Nodup) (hωnd : ω.Nodup)
    (hmem : ∀ x, x ∈ ω ↔ x ∈ C) :
    (∃ s < C.length,
      (∀ j : Fin C.length, ω[j.1]'(by omega) = C[(s + j.1) % C.length]'(Nat.mod_lt _ (by omega))) ∨
      (∀ j : Fin C.length, ω[j.1]'(by omega) = C[(s + C.length - j.1) % C.length]'(Nat.mod_lt _ (by omega)))) ∨
    (∃ i : Fin C.length, ∃ c ∈ C, ∃ d ∈ C,
      c ≠ C[i] ∧ c ≠ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∧
      d ≠ C[i] ∧ d ≠ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∧
      Crosses ω C[i] (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) c d) := by
  classical
  let k := C.length
  by_cases hall : ∀ i : Fin k,
      let a := ω.idxOf C[i]
      let b := ω.idxOf (C[(i.1 + 1) % k]'(Nat.mod_lt _ (by omega)))
      b = (a + 1) % k ∨ a = (b + 1) % k
  · -- Every consecutive pair of `C` is consecutive in `ω`: hence `C` is a cyclic shift/reversal of `ω`,
    -- and inverting gives `ω` as a cyclic shift/reversal of `C`!
    left
    let pos (i : ℕ) : ℕ := ω.idxOf (C[i % k]'(Nat.mod_lt _ (by omega)))
    have hpos_lt : ∀ i, pos i < k := fun i => by
      have hmem' : C[i % k]'(Nat.mod_lt _ (by omega)) ∈ ω := (hmem _).mpr (List.getElem_mem _)
      have hlt' : pos i < ω.length := List.idxOf_lt_length_iff.mpr hmem'
      dsimp [k]; omega
    have hpos_inj : ∀ i j, i < k → j < k → pos i = pos j → i = j := by
      intro i j hi hj hEq
      have hci : C[i]'hi ∈ ω := (hmem _).mpr (List.getElem_mem hi)
      have hcj : C[j]'hj ∈ ω := (hmem _).mpr (List.getElem_mem hj)
      have h1 : pos i = ω.idxOf C[i] := by simp [pos, Nat.mod_eq_of_lt hi]
      have h2 : pos j = ω.idxOf C[j] := by simp [pos, Nat.mod_eq_of_lt hj]
      rw [h1, h2] at hEq
      have hget : ω[ω.idxOf C[i]]'(List.idxOf_lt_length_iff.mpr hci) =
                  ω[ω.idxOf C[j]]'(List.idxOf_lt_length_iff.mpr hcj) := by
        simp only [hEq]
      rw [List.getElem_idxOf, List.getElem_idxOf] at hget
      exact (List.Nodup.getElem_inj_iff hCnd).mp hget
    have hstep : ∀ i < k, pos (i + 1) = (pos i + 1) % k ∨ pos i = (pos (i + 1) + 1) % k := by
      intro i hi
      have h := hall ⟨i, hi⟩
      dsimp only [pos]
      have h1 : C[i % k]'(Nat.mod_lt _ (by omega)) = C[i]'hi := by congr 1; exact Nat.mod_eq_of_lt hi
      rw [h1]; exact h
    have hdir : (∀ i < k, pos i = (pos 0 + i) % k) ∨ (∀ i < k, pos i = (pos 0 + k - i) % k) := by
      rcases hstep 0 (by omega) with hf | hb
      · left
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
          intro hi
          cases i with
          | zero => exact (Nat.mod_eq_of_lt (hpos_lt 0)).symm
          | succ i =>
            have hi' := ih i (by omega) (by omega)
            rcases hstep i (by omega) with h1 | h2
            · rw [h1, hi', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            · exfalso
              by_cases hi0 : i = 0
              · subst hi0; rw [hf] at h2
                have h0 := hpos_lt 0
                have h2' : pos 0 = (pos 0 + 2) % k := by
                  calc pos 0 = ((pos 0 + 1) % k + 1) % k := h2
                    _ = (pos 0 + 1 + 1) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    _ = (pos 0 + 2) % k := by congr 1
                have hsh : (pos 0 + 2) % k = if pos 0 + 2 < k then pos 0 + 2 else pos 0 + 2 - k := by
                  split_ifs with hlt
                  · exact Nat.mod_eq_of_lt hlt
                  · calc (pos 0 + 2) % k = ((pos 0 + 2 - k) + k) % k := by congr 1; omega
                      _ = (pos 0 + 2 - k) % k := Nat.add_mod_right _ _
                      _ = pos 0 + 2 - k := Nat.mod_eq_of_lt (by omega)
                rw [hsh] at h2'; split_ifs at h2' <;> omega
              · have hprev := ih (i - 1) (by omega) (by omega)
                have hEq : pos (i + 1) = pos (i - 1) := by
                  have hlt1 := hpos_lt (i + 1); have hlt2 := hpos_lt (i - 1)
                  have h1' : (pos (i + 1) + 1) % k = (pos (i - 1) + 1) % k := by
                    calc (pos (i + 1) + 1) % k = pos i := h2.symm
                      _ = (pos 0 + i) % k := hi'
                      _ = (pos 0 + (i - 1) + 1) % k := by congr 1; omega
                      _ = ((pos 0 + (i - 1)) % k + 1) % k := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                      _ = (pos (i - 1) + 1) % k := by rw [hprev]
                  have hsh : ∀ x < k, (x + 1) % k = if x + 1 < k then x + 1 else 0 := fun x hx => by
                    split_ifs with hlt
                    · exact Nat.mod_eq_of_lt hlt
                    · rw [show x + 1 = k by omega, Nat.mod_self]
                  rw [hsh _ hlt1, hsh _ hlt2] at h1'; split_ifs at h1' <;> omega
                have := hpos_inj (i + 1) (i - 1) hi (by omega) hEq; omega
      · right
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
          intro hi
          cases i with
          | zero => rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (hpos_lt 0)]
          | succ i =>
            have hi' := ih i (by omega) (by omega)
            rcases hstep i (by omega) with h1 | h2
            · exfalso
              by_cases hi0 : i = 0
              · subst hi0; rw [h1] at hb
                have h0 := hpos_lt 0
                have h2' : pos 0 = (pos 0 + 2) % k := by
                  calc pos 0 = ((pos 0 + 1) % k + 1) % k := hb
                    _ = (pos 0 + 1 + 1) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    _ = (pos 0 + 2) % k := by congr 1
                have hsh : (pos 0 + 2) % k = if pos 0 + 2 < k then pos 0 + 2 else pos 0 + 2 - k := by
                  split_ifs with hlt
                  · exact Nat.mod_eq_of_lt hlt
                  · calc (pos 0 + 2) % k = ((pos 0 + 2 - k) + k) % k := by congr 1; omega
                      _ = (pos 0 + 2 - k) % k := Nat.add_mod_right _ _
                      _ = pos 0 + 2 - k := Nat.mod_eq_of_lt (by omega)
                rw [hsh] at h2'; split_ifs at h2' <;> omega
              · have hprev := ih (i - 1) (by omega) (by omega)
                have hEq : pos (i + 1) = pos (i - 1) := by
                  rw [h1, hi', hprev, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  congr 1; omega
                have := hpos_inj (i + 1) (i - 1) hi (by omega) hEq; omega
            · have hlt := hpos_lt (i + 1); have h0 := hpos_lt 0
              have hsh : ∀ x < k, (x + 1) % k = if x + 1 < k then x + 1 else 0 := fun x hx => by
                split_ifs with hlt'
                · exact Nat.mod_eq_of_lt hlt'
                · rw [show x + 1 = k by omega, Nat.mod_self]
              have hEq : (pos (i + 1) + 1) % k = ((pos 0 + k - (i + 1)) % k + 1) % k := by
                rw [← h2, hi', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
              rw [hsh _ hlt, hsh _ (Nat.mod_lt _ (by omega))] at hEq
              have hlt' : (pos 0 + k - (i + 1)) % k < k := Nat.mod_lt _ (by omega)
              split_ifs at hEq <;> omega
    rcases hdir with hf | hb
    · let s := (k - pos 0) % k
      refine ⟨s, Nat.mod_lt _ (by omega), Or.inl fun j => ?_⟩
      let i := (s + j.1) % k
      have hi : i < k := Nat.mod_lt _ (by omega)
      have hpi : pos i = j.1 := by
        rw [hf i hi]
        have h0 := hpos_lt 0
        have : (pos 0 + i) % k = j.1 := by
          dsimp [i, s]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          by_cases h0z : pos 0 = 0
          · rw [h0z, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt j.2]
          · rw [Nat.mod_eq_of_lt (by omega : k - pos 0 < k),
                show pos 0 + (k - pos 0 + j.1) = j.1 + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        exact this
      have hci : C[i]'hi ∈ ω := (hmem _).mpr (List.getElem_mem hi)
      have hidx : ω.idxOf (C[i]'hi) = j.1 := by simpa [pos, Nat.mod_eq_of_lt hi] using hpi
      have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hci)
      simpa [hidx] using hget
    · let s := pos 0
      refine ⟨s, hpos_lt 0, Or.inr fun j => ?_⟩
      let i := (s + k - j.1) % k
      have hi : i < k := Nat.mod_lt _ (by omega)
      have hpi : pos i = j.1 := by
        rw [hb i hi]
        have h0 := hpos_lt 0
        have hj := j.2
        dsimp [i, s]
        by_cases hle : j.1 ≤ pos 0
        · have h1 : (pos 0 + k - j.1) % k = pos 0 - j.1 := by
            calc (pos 0 + k - j.1) % k = ((pos 0 - j.1) + k) % k := by congr 1; omega
              _ = (pos 0 - j.1) % k := Nat.add_mod_right _ _
              _ = pos 0 - j.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show pos 0 + k - (pos 0 - j.1) = j.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have h1 : (pos 0 + k - j.1) % k = pos 0 + k - j.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show pos 0 + k - (pos 0 + k - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
      have hci : C[i]'hi ∈ ω := (hmem _).mpr (List.getElem_mem hi)
      have hidx : ω.idxOf (C[i]'hi) = j.1 := by simpa [pos, Nat.mod_eq_of_lt hi] using hpi
      have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hci)
      simpa [hidx] using hget
  · -- Some consecutive pair `C[i], C[(i+1)%k]` is NOT consecutive in `ω`!
    right
    push Not at hall
    obtain ⟨i, hi_not⟩ := hall
    dsimp only at hi_not
    push Not at hi_not
    obtain ⟨hnot1, hnot2⟩ := hi_not
    let u := C[i]
    let v := C[(i.1 + 1) % k]'(Nat.mod_lt _ (by omega))
    have huω : u ∈ ω := (hmem u).mpr (List.getElem_mem i.2)
    have hvω : v ∈ ω := (hmem v).mpr (List.getElem_mem _)
    have huv : u ≠ v := fun hEq => by
      have := (List.Nodup.getElem_inj_iff hCnd).mp hEq
      have hi := i.2
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · rw [show i.1 + 1 = k by omega, Nat.mod_self] at this; omega
    let a := ω.idxOf u
    let b := ω.idxOf v
    have ha : a < k := by have := List.idxOf_lt_length_iff.mpr huω; omega
    have hb : b < k := by have := List.idxOf_lt_length_iff.mpr hvω; omega
    have hab : a ≠ b := fun hEq => huv (by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr huω)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hvω)
      rw [← h1, ← h2]; simp only [a, b] at hEq; simp only [hEq])
    -- Pick `p₁ = (a + 1) % k` (strictly between `a` and `b`) and `p₂ = (b + 1) % k` (strictly between `b` and `a`)!
    let p₁ := (a + 1) % k
    let p₂ := (b + 1) % k
    have hp₁ : p₁ < k := Nat.mod_lt _ (by omega)
    have hp₂ : p₂ < k := Nat.mod_lt _ (by omega)
    let c := ω[p₁]'(by omega)
    let d := ω[p₂]'(by omega)
    have hc_idx : ω.idxOf c = p₁ := List.Nodup.idxOf_getElem hωnd p₁ (by omega)
    have hd_idx : ω.idxOf d = p₂ := List.Nodup.idxOf_getElem hωnd p₂ (by omega)
    have hp₁_ne_a : p₁ ≠ a := by
      dsimp [p₁]; by_cases hlt : a + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show a + 1 = k by omega, Nat.mod_self]; omega
    have hp₁_ne_b : p₁ ≠ b := fun h => hnot1 h.symm
    have hp₂_ne_a : p₂ ≠ a := fun h => hnot2 h.symm
    have hp₂_ne_b : p₂ ≠ b := by
      dsimp [p₂]; by_cases hlt : b + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show b + 1 = k by omega, Nat.mod_self]; omega
    have hc_ne_u : c ≠ u := fun h => hp₁_ne_a (hc_idx.symm.trans (congrArg ω.idxOf h))
    have hc_ne_v : c ≠ v := fun h => hp₁_ne_b (hc_idx.symm.trans (congrArg ω.idxOf h))
    have hd_ne_u : d ≠ u := fun h => hp₂_ne_a (hd_idx.symm.trans (congrArg ω.idxOf h))
    have hd_ne_v : d ≠ v := fun h => hp₂_ne_b (hd_idx.symm.trans (congrArg ω.idxOf h))
    refine ⟨i, c, (hmem c).mp (List.getElem_mem _), d, (hmem d).mp (List.getElem_mem _),
      hc_ne_u, hc_ne_v, hd_ne_u, hd_ne_v, ?_⟩
    unfold Crosses CyclicBetween
    rw [hc_idx, hd_idx]
    change (let a := a; let b := b; _)
    left
    have hsh : ∀ x < k, (x + 1) % k = if x + 1 < k then x + 1 else 0 := fun x hx => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show x + 1 = k by omega, Nat.mod_self]
    change (if a < b then a < p₁ ∧ p₁ < b else p₁ > a ∨ p₁ < b) ∧
           (if b < a then b < p₂ ∧ p₂ < a else p₂ > b ∨ p₂ < a)
    dsimp only [p₁, p₂]
    rw [hsh a ha, hsh b hb]
    have hnot1' : b ≠ if a + 1 < k then a + 1 else 0 := by rwa [← hsh a ha]
    have hnot2' : a ≠ if b + 1 < k then b + 1 else 0 := by rwa [← hsh b hb]
    constructor <;> split_ifs at hnot1' hnot2' ⊢ <;> omega

/-- Walk along a simple cycle `L` between two indices `i` and `j`, avoiding `L[j]` except at the end
(or avoiding `L[i]`, `L[j]` in the complement). Used for the `L`-arcs in `pocket_disk_deletion_iff_planar`. -/
private theorem simple_cycle_arc_connected {G : Graph} {L : List ℕ}
    (hL3 : 3 ≤ L.length) (_hLnd : L.Nodup)
    (hLadj : ∀ i : Fin L.length, G.adj.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i))))
    (start len : ℕ) (hlen : 1 ≤ len) (_hlen_le : len ≤ L.length) :
    let S : Finset ℕ := (Finset.range len).image fun t => L[(start + t) % L.length]'(Nat.mod_lt _ (by omega))
    G.IsConnectedSet (S : Set ℕ) := by
  intro S
  have hmem : ∀ t < len, L[(start + t) % L.length]'(Nat.mod_lt _ (by omega)) ∈ S := fun t ht =>
    Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
  have hreach : ∀ t (ht : t < len),
      (G.adj.induce (S : Set ℕ)).Reachable
        ⟨L[(start + t) % L.length]'(Nat.mod_lt _ (by omega)), hmem t ht⟩
        ⟨L[(start + 0) % L.length]'(Nat.mod_lt _ (by omega)), hmem 0 (by omega)⟩ := by
    intro t; induction t with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ t ih =>
      intro ht
      have hidx : ((start + t) % L.length + 1) % L.length = (start + (t + 1)) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hadj0 := hLadj ⟨(start + t) % L.length, Nat.mod_lt _ (by omega)⟩
      have hadj : G.adj.Adj (L[(start + t) % L.length]'(Nat.mod_lt _ (by omega)))
          (L[(start + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega))) := by
        simpa [hidx] using hadj0
      have hstep : (G.adj.induce (S : Set ℕ)).Adj
          ⟨L[(start + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega)), hmem (t + 1) ht⟩
          ⟨L[(start + t) % L.length]'(Nat.mod_lt _ (by omega)), hmem t (by omega)⟩ := hadj.symm
      exact hstep.reachable.trans (ih (by omega))
  refine { nonempty := ⟨⟨_, hmem 0 (by omega)⟩⟩, preconnected := fun a b => ?_ }
  obtain ⟨ta, hta, ha⟩ := Finset.mem_image.mp a.2
  obtain ⟨tb, htb, hb⟩ := Finset.mem_image.mp b.2
  rw [Finset.mem_range] at hta htb
  rw [show a = ⟨L[(start + ta) % L.length]'(Nat.mod_lt _ (by omega)), hmem ta hta⟩ from Subtype.ext ha.symm,
      show b = ⟨L[(start + tb) % L.length]'(Nat.mod_lt _ (by omega)), hmem tb htb⟩ from Subtype.ext hb.symm]
  exact (hreach ta hta).trans (hreach tb htb).symm

/-- Extract a sphere `NodeMap` realizing `G[C_0]` with a simple `k`-face tracing the cyclic order
around a hub `h_B` of degree `k ≥ 3` whose neighbors all have degree `≥ 2` in `G[C_0]`. -/
private theorem peel_hub_neighborhood_to_simple_face {G_star : Graph} (hGs : G_star.IsValid)
    (hGs_plan : G_star.EmbedsIn 2 True)
    {C_0 S_att : Finset ℕ} {h_B : ℕ}
    (_hC0_sub : ∀ v ∈ C_0, v < G_star.n)
    (hC0_conn : G_star.IsConnectedSet (C_0 : Set ℕ))
    (hhB_mem : h_B ∈ C_0)
    (hS_sub : S_att ⊆ C_0.erase h_B)
    (hS_card : 3 ≤ S_att.card)
    (hhB_nbrs : ∀ v ∈ C_0, G_star.adj.Adj h_B v ↔ v ∈ S_att)
    (hS_deg : ∀ s ∈ S_att, ∃ w ∈ C_0.erase h_B, G_star.adj.Adj s w)
    (hex_other_edge : ∃ a ∈ C_0.erase h_B, ∃ b ∈ C_0.erase h_B, G_star.adj.Adj a b) :
    ∃ (NM_out : NodeMap) (f_out : Fin NM_out.F) (ω : List ℕ),
      NM_out.IsValid ∧ NM_out.eulerChar = 2 ∧
      (∀ z : Fin NM_out.F, ∀ v, NM_out.lab z = some v → v ∈ C_0.erase h_B) ∧
      (∀ u ∈ C_0.erase h_B, ∀ v ∈ C_0.erase h_B, G_star.adj.Adj u v →
        ∃ z : Fin NM_out.F, NM_out.lab z = some u ∧ NM_out.lab (NM_out.t0 z) = some v) ∧
      NM_out.faceLength f_out = S_att.card ∧
      NM_out.IsSimpleFace f_out ∧
      ω.length = S_att.card ∧ ω.Nodup ∧ (∀ x, x ∈ ω ↔ x ∈ S_att) ∧
      (∀ i : Fin ω.length, NM_out.lab (NM_out.faceStep^[i.1] f_out) = some ω[i]) := by
  classical
  let H := residualGraph G_star C_0
  have hH_val : H.IsValid := residualGraph_isValid hGs C_0
  have hH_adj_iff : ∀ u v, H.adj.Adj u v ↔ u ∈ C_0 ∧ v ∈ C_0 ∧ G_star.adj.Adj u v :=
    fun u v => residualGraph_adj_iff
  have hH_plan : H.EmbedsIn 2 True :=
    embedsIn_sphere_of_adj_le hH_val hGs (fun u v huv => ((hH_adj_iff u v).mp huv).2.2) hGs_plan
  obtain ⟨NM₀, hNM₀, hχ₀, _, hadj₀⟩ := (embedsIn_sphere_iff_adj_nodeMap hH_val).mp hH_plan
  -- Step 1: Peel `NM₀` to keep exactly ONE edge per adjacency of `H`.
  have hrep_ex : ∀ p : Sym2 ℕ, (∃ u v, p = s(u, v) ∧ H.adj.Adj u v) →
      ∃ z : Fin NM₀.F, ∃ u v, p = s(u, v) ∧ H.adj.Adj u v ∧
        NM₀.lab z = some u ∧ NM₀.lab (NM₀.t0 z) = some v := by
    rintro p ⟨u, v, rfl, huv⟩
    obtain ⟨z, hzu, hzv⟩ := hadj₀ u v huv
    exact ⟨z, u, v, rfl, huv, hzu, hzv⟩
  let keep : Fin NM₀.F → Prop := fun z =>
    ∃ p : Sym2 ℕ, ∃ hp : ∃ u v, p = s(u, v) ∧ H.adj.Adj u v, NM₀.SameEdge z (hrep_ex p hp).choose
  have hkeep_se : ∀ a b, NM₀.SameEdge a b → (keep a ↔ keep b) := fun a b hab =>
    ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, hab.symm.trans h⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, hab.trans h⟩⟩
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S_att.card)
  have hs₀_C0 : s₀ ∈ C_0 := (Finset.mem_erase.mp (hS_sub hs₀)).2
  have hhBs₀ : H.adj.Adj h_B s₀ := (hH_adj_iff _ _).mpr ⟨hhB_mem, hs₀_C0, (hhB_nbrs s₀ hs₀_C0).mpr hs₀⟩
  have hp₀ : ∃ u v, s(h_B, s₀) = s(u, v) ∧ H.adj.Adj u v := ⟨h_B, s₀, rfl, hhBs₀⟩
  have hkeep_ne : ∃ z, keep z := ⟨(hrep_ex s(h_B, s₀) hp₀).choose, s(h_B, s₀), hp₀, NM₀.sameEdge_refl _⟩
  have hrep_lab : ∀ (p : Sym2 ℕ) (hp : ∃ u v, p = s(u, v) ∧ H.adj.Adj u v) (z : Fin NM₀.F),
      NM₀.SameEdge z (hrep_ex p hp).choose →
      ∃ u v, p = s(u, v) ∧ H.adj.Adj u v ∧ NM₀.lab z = some u ∧ NM₀.lab (NM₀.t0 z) = some v := by
    intro p hp z hse
    obtain ⟨u, v, hp_eq, huv, hlu, hlv⟩ := (hrep_ex p hp).choose_spec
    rcases (NM₀.sameEdge_iff hNM₀.1).mp hse.symm with h | h | h | h
    · exact ⟨u, v, hp_eq, huv, h ▸ hlu, h ▸ hlv⟩
    · exact ⟨v, u, hp_eq.trans (Sym2.eq_swap), huv.symm, h ▸ hlv, by rw [h, hNM₀.1.t0_t0]; exact hlu⟩
    · exact ⟨u, v, hp_eq, huv, by rw [h, (hNM₀.2.1 _).2]; exact hlu,
        by rw [h, hNM₀.1.t0_t2, (hNM₀.2.1 _).2]; exact hlv⟩
    · exact ⟨v, u, hp_eq.trans Sym2.eq_swap, huv.symm,
        by rw [h, hNM₀.1.t0_t2, (hNM₀.2.1 _).2]; exact hlv,
        by rw [h, hNM₀.1.t0_t0, (hNM₀.2.1 _).2]; exact hlu⟩
  have hkeep_conn : ∀ a b : Fin NM₀.F, keep a → keep b →
      ∃ w : NM₀.toMap.graph.Walk (Quot.mk NM₀.vStep a) (Quot.mk NM₀.vStep b),
        ∀ x y, s(x, y) ∈ w.edges → ∃ z : Fin NM₀.F, keep z ∧
          ((Quot.mk NM₀.vStep z = x ∧ Quot.mk NM₀.vStep (NM₀.t0 z) = y) ∨
           (Quot.mk NM₀.vStep z = y ∧ Quot.mk NM₀.vStep (NM₀.t0 z) = x)) := by
    intro a b ⟨pa, hpa, ha⟩ ⟨pb, hpb, hb⟩
    obtain ⟨ua, _, _, hua_adj, hla, _⟩ := hrep_lab pa hpa a ha
    obtain ⟨ub, _, _, hub_adj, hlb, _⟩ := hrep_lab pb hpb b hb
    have hua_C0 : ua ∈ C_0 := ((hH_adj_iff _ _).mp hua_adj).1
    have hub_C0 : ub ∈ C_0 := ((hH_adj_iff _ _).mp hub_adj).1
    obtain ⟨q⟩ := hC0_conn.preconnected ⟨ua, hua_C0⟩ ⟨ub, hub_C0⟩
    have hlift : ∀ {x y : {v // v ∈ C_0}} (p : (G_star.adj.induce (C_0 : Set ℕ)).Walk x y)
        (fa fb : Fin NM₀.F), NM₀.lab fa = some x.1 → NM₀.lab fb = some y.1 →
        ∃ w : NM₀.toMap.graph.Walk (Quot.mk NM₀.vStep fa) (Quot.mk NM₀.vStep fb),
          ∀ r t, s(r, t) ∈ w.edges → ∃ z : Fin NM₀.F, keep z ∧
            ((Quot.mk NM₀.vStep z = r ∧ Quot.mk NM₀.vStep (NM₀.t0 z) = t) ∨
             (Quot.mk NM₀.vStep z = t ∧ Quot.mk NM₀.vStep (NM₀.t0 z) = r)) := by
      intro x y p
      induction p with
      | nil =>
        intro fa fb hfa hfb
        have hsv : NM₀.SameVertex fa fb := hNM₀.2.2 fa fb _ hfa hfb
        rw [hsv]; exact ⟨.nil, fun _ _ h => by simp at h⟩
      | @cons x y z hxy rest ih =>
        intro fa fb hfa hfb
        have hxyH : H.adj.Adj x.1 y.1 := (hH_adj_iff _ _).mpr ⟨x.2, y.2, hxy⟩
        have hp : ∃ u v, s(x.1, y.1) = s(u, v) ∧ H.adj.Adj u v := ⟨x.1, y.1, rfl, hxyH⟩
        let r0 := (hrep_ex s(x.1, y.1) hp).choose
        obtain ⟨u0, v0, hseq, _, hlu0, hlv0⟩ := (hrep_ex s(x.1, y.1) hp).choose_spec
        have hkeep_r0 : keep r0 := ⟨s(x.1, y.1), hp, NM₀.sameEdge_refl _⟩
        have hxy_f : ∃ f : Fin NM₀.F, keep f ∧ NM₀.lab f = some x.1 ∧ NM₀.lab (NM₀.t0 f) = some y.1 := by
          rw [Sym2.eq_iff] at hseq
          rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨r0, hkeep_r0, hlu0, hlv0⟩
          · exact ⟨NM₀.t0 r0, (hkeep_se r0 (NM₀.t0 r0) (NM₀.sameEdge_t0 r0)).mp hkeep_r0,
              hlv0, by rw [hNM₀.1.t0_t0]; exact hlu0⟩
        obtain ⟨f, hkf, hfx, hfy⟩ := hxy_f
        have hne_v : Quot.mk NM₀.vStep f ≠ Quot.mk NM₀.vStep (NM₀.t0 f) := fun hEq =>
          G_star.adj.ne_of_adj hxy (Option.some.inj (hfx.symm.trans ((clr_lab_sv hNM₀ hEq).trans hfy)))
        have hadj_g : NM₀.toMap.graph.Adj (Quot.mk NM₀.vStep f) (Quot.mk NM₀.vStep (NM₀.t0 f)) :=
          ⟨hne_v, f, Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨w_r, hw_r⟩ := ih (NM₀.t0 f) fb hfy hfb
        have hfa_f : NM₀.SameVertex fa f := hNM₀.2.2 fa f _ hfa hfx
        rw [hfa_f]
        refine ⟨.cons hadj_g w_r, fun r t hrt => ?_⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hrt
        rcases hrt with heq | hrt'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨f, hkf, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨f, hkf, Or.inr ⟨rfl, rfl⟩⟩
        · exact hw_r r t hrt'
    exact hlift q a b hla hlb
  obtain ⟨NM_s, e_s, hNMs, hχs, hes_lab, hes_t0, hes_t2, hes_sv, hes_se, _⟩ :=
    NM₀.peelToConnectedSubgraph hNM₀ hχ₀ hkeep_se hkeep_ne hkeep_conn
  -- Every flag of `NM_s` corresponds to a unique edge of `H`, and every adjacency of `H` is realized.
  have hNMs_flag_adj : ∀ z : Fin NM_s.F, ∃ u v, H.adj.Adj u v ∧
      NM_s.lab z = some u ∧ NM_s.lab (NM_s.t0 z) = some v := by
    intro z
    obtain ⟨p, hp, hse⟩ := (e_s.symm z).2
    obtain ⟨u, v, _, huv, hlu, hlv⟩ := hrep_lab p hp (e_s.symm z).1 hse
    refine ⟨u, v, huv, ?_, ?_⟩
    · have := hes_lab (e_s.symm z); simpa using this.trans hlu
    · have ht0 := hes_t0 (e_s.symm z)
      have hl := hes_lab (e_s.symm (NM_s.t0 z))
      simp only [Equiv.apply_symm_apply] at ht0 hl
      rw [hl, ht0]; exact hlv
  have hNMs_realize : ∀ u v, H.adj.Adj u v →
      ∃ z : Fin NM_s.F, NM_s.lab z = some u ∧ NM_s.lab (NM_s.t0 z) = some v := by
    intro u v huv
    have hp : ∃ a b, s(u, v) = s(a, b) ∧ H.adj.Adj a b := ⟨u, v, rfl, huv⟩
    let r0 := (hrep_ex s(u, v) hp).choose
    obtain ⟨a, b, hseq, _, hla, hlb⟩ := (hrep_ex s(u, v) hp).choose_spec
    have hkr0 : keep r0 := ⟨s(u, v), hp, NM₀.sameEdge_refl _⟩
    rw [Sym2.eq_iff] at hseq
    rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨e_s ⟨r0, hkr0⟩, (hes_lab _).trans hla, ?_⟩
      have hl := hes_lab (e_s.symm (NM_s.t0 (e_s ⟨r0, hkr0⟩)))
      simp only [Equiv.apply_symm_apply] at hl
      rw [hl, hes_t0]; exact hlb
    · have hkr0' : keep (NM₀.t0 r0) := (hkeep_se r0 _ (NM₀.sameEdge_t0 r0)).mp hkr0
      refine ⟨e_s ⟨NM₀.t0 r0, hkr0'⟩, (hes_lab _).trans hlb, ?_⟩
      have hl := hes_lab (e_s.symm (NM_s.t0 (e_s ⟨NM₀.t0 r0, hkr0'⟩)))
      simp only [Equiv.apply_symm_apply] at hl
      rw [hl, hes_t0, hNM₀.1.t0_t0]; exact hla
  have hNMs_unique_edge : ∀ z₁ z₂ : Fin NM_s.F, ∀ u v,
      NM_s.lab z₁ = some u → NM_s.lab (NM_s.t0 z₁) = some v →
      NM_s.lab z₂ = some u → NM_s.lab (NM_s.t0 z₂) = some v →
      NM_s.SameEdge z₁ z₂ := by
    intro z₁ z₂ u v h1u h1v h2u h2v
    obtain ⟨p₁, hp₁, hse₁⟩ := (e_s.symm z₁).2
    obtain ⟨p₂, hp₂, hse₂⟩ := (e_s.symm z₂).2
    obtain ⟨a₁, b₁, hp₁eq, _, h1a, h1b⟩ := hrep_lab p₁ hp₁ (e_s.symm z₁).1 hse₁
    obtain ⟨a₂, b₂, hp₂eq, _, h2a, h2b⟩ := hrep_lab p₂ hp₂ (e_s.symm z₂).1 hse₂
    have hlab_eq : ∀ w : Fin NM_s.F, NM₀.lab (e_s.symm w).1 = NM_s.lab w ∧
        NM₀.lab (NM₀.t0 (e_s.symm w).1) = NM_s.lab (NM_s.t0 w) := fun w => by
      constructor
      · have := hes_lab (e_s.symm w); simpa using this.symm
      · have ht0 := hes_t0 (e_s.symm w); have hl := hes_lab (e_s.symm (NM_s.t0 w))
        simp only [Equiv.apply_symm_apply] at ht0 hl; rw [← ht0, ← hl]
    have ha₁ : a₁ = u := Option.some.inj (h1a.symm.trans ((hlab_eq z₁).1.trans h1u))
    have hb₁ : b₁ = v := Option.some.inj (h1b.symm.trans ((hlab_eq z₁).2.trans h1v))
    have ha₂ : a₂ = u := Option.some.inj (h2a.symm.trans ((hlab_eq z₂).1.trans h2u))
    have hb₂ : b₂ = v := Option.some.inj (h2b.symm.trans ((hlab_eq z₂).2.trans h2v))
    have hp_eq : p₁ = p₂ := by rw [hp₁eq, hp₂eq, ha₁, hb₁, ha₂, hb₂]
    subst hp_eq
    have hse0 : NM₀.SameEdge (e_s.symm z₁).1 (e_s.symm z₂).1 := hse₁.trans hse₂.symm
    have := (hes_se (e_s.symm z₁) (e_s.symm z₂)).mpr hse0
    simpa using this
  -- Step 2: Enumerate the `k = S_att.card` spokes around `h_B` in `vertexStep`-order.
  let k := S_att.card
  obtain ⟨z₀, hz₀_hB, _⟩ := hNMs_realize h_B s₀ hhBs₀
  let d := Function.minimalPeriod NM_s.vertexStep z₀
  have hd_pos : 0 < d := hNMs.1.vertexStep_pos_period z₀
  have hvs_lab : ∀ j, NM_s.lab (NM_s.vertexStep^[j] z₀) = some h_B := fun j => by
    induction j with
    | zero => exact hz₀_hB
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (clr_lab_sv hNMs ((NM_s.sameVertex_t1 _).trans (NM_s.sameVertex_t2 _)).symm).trans ih
  have hvs_nbr : ∀ j, ∃ s ∈ S_att, NM_s.lab (NM_s.t0 (NM_s.vertexStep^[j] z₀)) = some s := by
    intro j
    obtain ⟨u, v, huv, hlu, hlv⟩ := hNMs_flag_adj (NM_s.vertexStep^[j] z₀)
    have hu : h_B = u := Option.some.inj ((hvs_lab j).symm.trans hlu)
    rw [← hu] at huv
    obtain ⟨_, hvC0, hadj⟩ := (hH_adj_iff h_B v).mp huv
    exact ⟨v, (hhB_nbrs v hvC0).mp hadj, hlv⟩
  let spokeSite (j : ℕ) : ℕ := (hvs_nbr j).choose
  have hspokeSite_mem : ∀ j, spokeSite j ∈ S_att := fun j => (hvs_nbr j).choose_spec.1
  have hspokeSite_lab : ∀ j, NM_s.lab (NM_s.t0 (NM_s.vertexStep^[j] z₀)) = some (spokeSite j) :=
    fun j => (hvs_nbr j).choose_spec.2
  have hspokeSite_inj : ∀ i j, i < d → j < d → spokeSite i = spokeSite j → i = j := by
    intro i j hi hj hEq
    have hse := hNMs_unique_edge (NM_s.vertexStep^[i] z₀) (NM_s.vertexStep^[j] z₀) h_B (spokeSite i)
      (hvs_lab i) (hspokeSite_lab i) (hvs_lab j) (hEq ▸ hspokeSite_lab j)
    rcases (NM_s.sameEdge_iff hNMs.1).mp hse with h | h | h | h
    · exact ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj hi).mp h).symm
    · exfalso
      have hs := hspokeSite_mem i
      have hne : h_B ≠ spokeSite i := (Finset.mem_erase.mp (hS_sub hs)).1.symm
      exact hne (Option.some.inj ((hvs_lab j).symm.trans (by rw [h]; exact hspokeSite_lab i)))
    · exfalso
      -- `t2 (vertexStep^[i] z₀)` lies in the `t1 z₀`-orbit, disjoint from the `z₀`-orbit!
      have ht2_t1 : NM_s.t2 (NM_s.vertexStep^[i] z₀) =
          NM_s.t1 (NM_s.vertexStep^[(i + d - 1) % d] z₀) := by
        have hsucc : NM_s.vertexStep (NM_s.vertexStep^[(i + d - 1) % d] z₀) = NM_s.vertexStep^[i] z₀ := by
          rw [← Function.iterate_succ_apply' NM_s.vertexStep ((i + d - 1) % d) z₀]
          have hmod := Function.iterate_mod_minimalPeriod_eq (f := NM_s.vertexStep) (x := z₀)
            (n := (i + d - 1) % d + 1)
          rw [← hmod]
          have harg : ((i + d - 1) % d + 1) % d = i := by
            by_cases hi0 : i = 0
            · subst hi0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
                  show d - 1 + 1 = d by omega, Nat.mod_self]
            · have hm : (i + d - 1) % d = i - 1 := by
                calc (i + d - 1) % d = ((i - 1) + d) % d := by congr 1; omega
                  _ = (i - 1) % d := Nat.add_mod_right _ _
                  _ = i - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
          change NM_s.vertexStep^[((i + d - 1) % d + 1) % d] z₀ = _
          rw [harg]
        rw [← hsucc]; change NM_s.t2 (NM_s.t2 (NM_s.t1 _)) = _; rw [hNMs.1.t2_t2]
      rw [ht2_t1] at h
      have horb : NM_s.SameVertexOrbit (NM_s.vertexStep^[(i + d - 1) % d] z₀)
          (NM_s.t1 (NM_s.vertexStep^[(i + d - 1) % d] z₀)) := by
        rw [← h]
        have h1 : NM_s.SameVertexOrbit z₀ (NM_s.vertexStep^[(i + d - 1) % d] z₀) := ⟨_, rfl⟩
        have h2 : NM_s.SameVertexOrbit z₀ (NM_s.vertexStep^[j] z₀) := ⟨_, rfl⟩
        obtain ⟨n1, hn1⟩ := hNMs.1.sameVertexOrbit_symm h1
        obtain ⟨n2, hn2⟩ := h2
        exact ⟨n2 + n1, by rw [Function.iterate_add_apply, hn1, hn2]⟩
      exact hNMs.1.not_sameVertexOrbit_t1 _ horb
    · exfalso
      have hs := hspokeSite_mem i
      have hne : h_B ≠ spokeSite i := (Finset.mem_erase.mp (hS_sub hs)).1.symm
      have hlab' : NM_s.lab (NM_s.t0 (NM_s.t2 (NM_s.vertexStep^[i] z₀))) = some (spokeSite i) := by
        rw [hNMs.1.t0_t2, (hNMs.2.1 _).2]; exact hspokeSite_lab i
      exact hne (Option.some.inj ((hvs_lab j).symm.trans (by rw [h]; exact hlab')))
  have hspokeSite_surj : ∀ s ∈ S_att, ∃ j < d, spokeSite j = s := by
    intro s hs
    have hsC0 : s ∈ C_0 := (Finset.mem_erase.mp (hS_sub hs)).2
    obtain ⟨f, hfhB, hfs⟩ := hNMs_realize h_B s ((hH_adj_iff _ _).mpr ⟨hhB_mem, hsC0, (hhB_nbrs s hsC0).mpr hs⟩)
    have hsv : NM_s.SameVertex z₀ f := hNMs.2.2 z₀ f h_B hz₀_hB hfhB
    rcases hNMs.1.sameVertex_iff_orbits.mp hsv with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m % d, Nat.mod_lt m hd_pos, ?_⟩
      have hmod : NM_s.vertexStep^[m % d] z₀ = f :=
        (Function.iterate_mod_minimalPeriod_eq (f := NM_s.vertexStep) (x := z₀) (n := m)).trans hm
      exact Option.some.inj ((hspokeSite_lab (m % d)).symm.trans (by rw [hmod]; exact hfs))
    · -- `f = vertexStep^[m] (t1 z₀)` so `t2 f` is in the `z₀`-orbit!
      have h1 : NM_s.t1 (NM_s.vertexStep^[m] (NM_s.t1 z₀)) = (NM_s.t1 ∘ NM_s.t2)^[m] z₀ := by
        change NM_s.t1 ((NM_s.t2 ∘ NM_s.t1)^[m] (NM_s.t1 z₀)) = _;
        rw [DihedralPair.left_iterate_comp NM_s.t1 NM_s.t2 m (NM_s.t1 z₀), hNMs.1.t1_t1]
      obtain ⟨r, hr⟩ := DihedralPair.inv_in_orbit hNMs.1.t1_involutive hNMs.1.t2_involutive z₀ m
      have hf_eq : f = NM_s.t1 (NM_s.vertexStep^[r] z₀) :=
        hNMs.1.t1_injective (by rw [← hm, h1, ← hr, hNMs.1.t1_t1]; rfl)
      have ht2f : NM_s.t2 f = NM_s.vertexStep^[r + 1] z₀ := by
        rw [hf_eq, Function.iterate_succ_apply']; rfl
      refine ⟨(r + 1) % d, Nat.mod_lt _ hd_pos, ?_⟩
      have hmod : NM_s.vertexStep^[(r + 1) % d] z₀ = NM_s.t2 f :=
        (Function.iterate_mod_minimalPeriod_eq (f := NM_s.vertexStep) (x := z₀) (n := r + 1)).trans ht2f.symm
      have hlab_t2f : NM_s.lab (NM_s.t0 (NM_s.t2 f)) = some s := by
        rw [hNMs.1.t0_t2, (hNMs.2.1 _).2]; exact hfs
      exact Option.some.inj ((hspokeSite_lab ((r + 1) % d)).symm.trans (by rw [hmod]; exact hlab_t2f))
  have hd_eq : d = k := by
    have hbij : (Finset.range d).image spokeSite = S_att := by
      ext s; simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨j, _, h⟩ => h ▸ hspokeSite_mem j, fun hs => hspokeSite_surj s hs⟩
    have hcard := Finset.card_image_of_injOn (s := Finset.range d) (f := spokeSite)
      (fun i hi j hj hEq => hspokeSite_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hEq)
    rw [hbij, Finset.card_range] at hcard; exact hcard.symm
  -- Every society vertex `s ∈ S_att` has degree ≥ 2 in `NM_s` (`t1 f ≠ t2 f`).
  have hsite_deg2 : ∀ f : Fin NM_s.F, ∀ s ∈ S_att, NM_s.lab f = some s → NM_s.t1 f ≠ NM_s.t2 f := by
    intro f s hs hfs heq
    obtain ⟨w, hwC0, hsw⟩ := hS_deg s hs
    have hsC0 : s ∈ C_0 := (Finset.mem_erase.mp (hS_sub hs)).2
    have hwC0' : w ∈ C_0 := (Finset.mem_erase.mp hwC0).2
    have hwhB : w ≠ h_B := (Finset.mem_erase.mp hwC0).1
    obtain ⟨f1, hf1s, hf1w⟩ := hNMs_realize s w ((hH_adj_iff _ _).mpr ⟨hsC0, hwC0', hsw⟩)
    obtain ⟨f2, hf2s, hf2h⟩ := hNMs_realize s h_B ((hH_adj_iff _ _).mpr ⟨hsC0, hhB_mem, ((hhB_nbrs s hsC0).mpr hs).symm⟩)
    -- If `t1 f = t2 f`, then every flag with `SameVertex f g` is either `f` or `t1 f`!
    have hsv_2 : ∀ g : Fin NM_s.F, NM_s.SameVertex f g → g = f ∨ g = NM_s.t1 f := by
      intro g hg
      have hcl : ∀ x y, NM_s.vStep x y → (x = f ∨ x = NM_s.t1 f) → (y = f ∨ y = NM_s.t1 f) := by
        intro x y hxy hx
        rcases hxy with rfl | rfl
        · rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (hNMs.1.t1_t1 f)
        · rcases hx with rfl | rfl
          · exact Or.inr heq.symm
          · rw [heq, hNMs.1.t2_t2]; exact Or.inl rfl
      have hsym : ∀ x y, NM_s.vStep x y → NM_s.vStep y x := by
        intro x y hxy; rcases hxy with rfl | rfl
        · exact Or.inl (hNMs.1.t1_t1 x).symm
        · exact Or.inr (hNMs.1.t2_t2 x).symm
      have heqv : ∀ x y, Relation.EqvGen NM_s.vStep x y → ((x = f ∨ x = NM_s.t1 f) ↔ (y = f ∨ y = NM_s.t1 f)) := by
        intro x y h; induction h with
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        | rel u v huv => exact ⟨hcl u v huv, hcl v u (hsym u v huv)⟩
      exact (heqv f g (Map.sameVertex_iff_eqvGen.mp hg)).mp (Or.inl rfl)
    have h1 := hsv_2 f1 (hNMs.2.2 f f1 s hfs hf1s)
    have h2 := hsv_2 f2 (hNMs.2.2 f f2 s hfs hf2s)
    -- Both `f1` and `f2` lie in `{f, t1 f} = {f, t2 f}`, so `NM_s.lab (NM_s.t0 f1) = NM_s.lab (NM_s.t0 f2)`!
    have hlab_eq : NM_s.lab (NM_s.t0 f1) = NM_s.lab (NM_s.t0 f2) := by
      have hft1 : NM_s.lab (NM_s.t0 (NM_s.t1 f)) = NM_s.lab (NM_s.t0 f) := by
        rw [heq, hNMs.1.t0_t2, (hNMs.2.1 _).2]
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · exact hft1.symm
      · exact hft1
      · rfl
    rw [hf1w, hf2h] at hlab_eq
    exact hwhB (Option.some.inj hlab_eq)
  -- Step 3: Add `k` chords `(w_j, u_j)` around `h_B` by induction on `m ≤ k`.
  let zf (j : ℕ) : Fin NM_s.F := NM_s.vertexStep^[j % k] z₀
  let wf (j : ℕ) : Fin NM_s.F := NM_s.t0 (NM_s.t1 (zf j))
  let uf (j : ℕ) : Fin NM_s.F := NM_s.t1 (NM_s.t0 (zf j))
  have hzf_mod : ∀ j, NM_s.vertexStep^[j] z₀ = zf j := fun j => by
    dsimp [zf]; rw [← hd_eq]; exact (Function.iterate_mod_minimalPeriod_eq (f := NM_s.vertexStep) (x := z₀) (n := j)).symm
  have hzf_next : ∀ j, NM_s.t2 (NM_s.t1 (zf j)) = zf (j + 1) := fun j => by
    rw [← hzf_mod j, ← hzf_mod (j + 1), Function.iterate_succ_apply']; rfl
  have hwf_t2 : ∀ j, NM_s.t2 (wf j) = NM_s.t0 (zf (j + 1)) := fun j => by
    dsimp [wf]; rw [← hNMs.1.t0_t2, hzf_next j]
  have hzf_lab : ∀ j, NM_s.lab (zf j) = some h_B := fun j => hvs_lab (j % k)
  have hwf_lab : ∀ j, NM_s.lab (wf j) = some (spokeSite ((j + 1) % k)) := fun j => by
    have h1 : NM_s.lab (wf j) = NM_s.lab (NM_s.t2 (wf j)) := (hNMs.2.1 _).2.symm
    rw [h1, hwf_t2 j]; exact hspokeSite_lab ((j + 1) % k)
  have huf_lab : ∀ j, NM_s.lab (uf j) = some (spokeSite (j % k)) := fun j => by
    dsimp [uf]; rw [(hNMs.2.1 _).1]; exact hspokeSite_lab (j % k)
  have hspoke_ne : ∀ i j, i < k → j < k → i ≠ j → spokeSite i ≠ spokeSite j :=
    fun i j hi hj hne hEq => hne (hspokeSite_inj i j (by omega) (by omega) hEq)
  have hspoke_ne_hB : ∀ j, spokeSite j ≠ h_B := fun j => (Finset.mem_erase.mp (hS_sub (hspokeSite_mem j))).1
  have hzf_ne_t1 : ∀ i j, zf i ≠ NM_s.t1 (zf j) := fun i j hEq => by
    have h1 : NM_s.SameVertexOrbit z₀ (zf i) := ⟨i % k, rfl⟩
    have h2 : NM_s.SameVertexOrbit z₀ (zf j) := ⟨j % k, rfl⟩
    obtain ⟨n1, hn1⟩ := hNMs.1.sameVertexOrbit_symm h2
    obtain ⟨n2, hn2⟩ := h1
    exact hNMs.1.not_sameVertexOrbit_t1 (zf j) ⟨n2 + n1, by rw [Function.iterate_add_apply, hn1, hn2, hEq]⟩
  have hadd_chords : ∀ m ≤ k,
      ∃ (Mm : NodeMap) (ι : Fin NM_s.F → Fin Mm.F) (ch0 ch1 : Fin m → Fin Mm.F),
        Mm.IsValid ∧ Mm.eulerChar = 2 ∧
        Function.Injective ι ∧
        (∀ a, Mm.lab (ι a) = NM_s.lab a) ∧
        (∀ a, Mm.t0 (ι a) = ι (NM_s.t0 a)) ∧
        (∀ a, Mm.t2 (ι a) = ι (NM_s.t2 a)) ∧
        (∀ j, m ≤ j → j < k →
          Mm.t1 (ι (NM_s.t1 (zf j))) = ι (zf j) ∧
          Mm.t1 (ι (NM_s.t0 (zf j))) = ι (uf j)) ∧
        (∀ j : Fin m,
          Mm.lab (ch1 j) = some (spokeSite j.1) ∧
          Mm.lab (ch0 j) = some (spokeSite ((j.1 + 1) % k)) ∧
          Mm.t0 (ch1 j) = ch0 j ∧
          (∀ a, ch0 j ≠ ι a ∧ ch1 j ≠ ι a) ∧
          (∀ j' : Fin m, j' ≠ j → ¬ Mm.SameEdge (ch1 j) (ch1 j')) ∧
          (∀ a, ¬ Mm.SameEdge (ch1 j) (ι a)) ∧
          (∀ q : Fin Mm.F, Mm.SameFace (ι (zf j.1)) q ↔
            q = ι (wf j.1) ∨ q = ι (NM_s.t1 (zf j.1)) ∨ q = ι (zf j.1) ∨
            q = ι (NM_s.t0 (zf j.1)) ∨ q = ch1 j ∨ q = ch0 j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨NM_s, id, Fin.elim0, Fin.elim0, hNMs, hχs, Function.injective_id,
        fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun j _ _ => ⟨hNMs.1.t1_t1 _, rfl⟩, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm
      obtain ⟨Mm, ι, ch0, ch1, hMm, hχm, hι_inj, hι_lab, hι_t0, hι_t2, hrem, hdone⟩ := ih (by omega)
      have hm_lt : m < k := by omega
      let x : Fin Mm.F := ι (wf m)
      let y : Fin Mm.F := ι (uf m)
      have hx_lab : Mm.lab x = some (spokeSite ((m + 1) % k)) := (hι_lab _).trans (hwf_lab m)
      have hy_lab : Mm.lab y = some (spokeSite m) := by
        rw [hι_lab, huf_lab, Nat.mod_eq_of_lt hm_lt]
      have hxy_ne : x ≠ y := fun hEq => by
        have hl := congrArg Mm.lab hEq; rw [hx_lab, hy_lab] at hl
        have hne_idx : (m + 1) % k ≠ m := by
          by_cases hlt : m + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show m + 1 = k by omega, Nat.mod_self]; omega
        exact hspoke_ne ((m + 1) % k) m (Nat.mod_lt _ (by omega)) hm_lt hne_idx (Option.some.inj hl)
      have hfs1 : Mm.faceStep x = ι (zf m) := by
        change Mm.t1 (Mm.t0 (ι (wf m))) = _
        rw [hι_t0]; dsimp [wf]; rw [hNMs.1.t0_t0]
        exact (hrem m le_rfl hm_lt).1
      have hfs2 : Mm.faceStep (ι (zf m)) = y := by
        change Mm.t1 (Mm.t0 (ι (zf m))) = _
        rw [hι_t0]; exact (hrem m le_rfl hm_lt).2
      have hxy_orb : Mm.SameFaceOrbit x y := ⟨2, by change Mm.faceStep (Mm.faceStep x) = y; rw [hfs1, hfs2]⟩
      have hfl_gt2 : 2 < Mm.faceLength x := by
        by_contra hle
        have hpos := hMm.1.faceLength_pos x
        have h12 : Mm.faceLength x = 1 ∨ Mm.faceLength x = 2 := by omega
        rcases h12 with h1 | h2
        · have hp := Mm.toMap.faceStep_iterate_faceLength x
          rw [h1, Function.iterate_one, hfs1] at hp
          have hl := congrArg Mm.lab hp; rw [hι_lab, hzf_lab, hx_lab] at hl
          exact hspoke_ne_hB _ (Option.some.inj hl).symm
        · have hp := Mm.toMap.faceStep_iterate_faceLength x
          rw [h2] at hp; change Mm.faceStep (Mm.faceStep x) = x at hp
          rw [hfs1, hfs2] at hp; exact hxy_ne hp.symm
      -- Check `x` and `y` are untouched with respect to `t1` on remaining indices `j ≥ m + 1`:
      let M' : NodeMap := Mm.addEdge x y
      let ι' : Fin NM_s.F → Fin M'.F := fun a => Mm.toMap.oldFlag (ι a)
      let ch0' : Fin (m + 1) → Fin M'.F := fun j =>
        if h : j.1 < m then Mm.toMap.oldFlag (ch0 ⟨j.1, h⟩) else Mm.toMap.newFlag0
      let ch1' : Fin (m + 1) → Fin M'.F := fun j =>
        if h : j.1 < m then Mm.toMap.oldFlag (ch1 ⟨j.1, h⟩) else Mm.toMap.newFlag1
      have hM'v : M'.IsValid := Mm.addEdge_isValid hMm hxy_orb hxy_ne
      have hM'χ : M'.eulerChar = 2 := (Mm.addEdge_eulerChar hMm hxy_orb hxy_ne).trans hχm
      have hι'_inj : Function.Injective ι' := (Map.oldFlag_injective Mm.toMap).comp hι_inj
      have hM'_lab_old : ∀ z : Fin Mm.F, M'.lab (Mm.toMap.oldFlag z) = Mm.lab z := fun z => by
        dsimp [M', NodeMap.addEdge]; simp [Map.oldFlag, z.2]
      have hM'_t0_old : ∀ z : Fin Mm.F, M'.t0 (Mm.toMap.oldFlag z) = Mm.toMap.oldFlag (Mm.t0 z) := fun z =>
        Mm.toMap.extT0_old z
      have hM'_t2_old : ∀ z : Fin Mm.F, M'.t2 (Mm.toMap.oldFlag z) = Mm.toMap.oldFlag (Mm.t2 z) := fun z =>
        Mm.toMap.extT2_old z
      have hM'_t1_other : ∀ z : Fin Mm.F, z ≠ x → z ≠ Mm.t1 x → z ≠ y → z ≠ Mm.t1 y →
          M'.t1 (Mm.toMap.oldFlag z) = Mm.toMap.oldFlag (Mm.t1 z) := fun z h1 h2 h3 h4 => by
        simp [M', NodeMap.addEdge, Map.addEdge, Map.oldFlag, z.2, h1, h2, h3, h4]
      have hnot_sf_prev : ∀ j : Fin m, ¬ Mm.SameFace (ι (zf j.1)) x := by
        intro j hsf
        rw [(hdone j).2.2.2.2.2.2 x] at hsf
        rcases hsf with h | h | h | h | h | h
        · have hw := hι_inj h
          have hz_eq := hNMs.1.t1_injective (hNMs.1.t0_injective hw)
          have hlt1 : m % k < Function.minimalPeriod NM_s.vertexStep z₀ := by
            have := Nat.mod_lt m (by omega : 0 < k); change m % k < d; omega
          have hlt2 : j.1 % k < Function.minimalPeriod NM_s.vertexStep z₀ := by
            have := Nat.mod_lt j.1 (by omega : 0 < k); change j.1 % k < d; omega
          have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt1 hlt2).mp hz_eq
          rw [Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt (by omega)] at this; omega
        · have hl := congrArg Mm.lab h; rw [hx_lab, hι_lab, (hNMs.2.1 _).1, hzf_lab] at hl
          exact hspoke_ne_hB _ (Option.some.inj hl)
        · have hl := congrArg Mm.lab h; rw [hx_lab, hι_lab, hzf_lab] at hl
          exact hspoke_ne_hB _ (Option.some.inj hl)
        · exact hzf_ne_t1 j.1 m (hNMs.1.t0_injective (hι_inj h)).symm
        · exact ((hdone j).2.2.2.1 (wf m)).2 h.symm
        · exact ((hdone j).2.2.2.1 (wf m)).1 h.symm
      refine ⟨M', ι', ch0', ch1', hM'v, hM'χ, hι'_inj,
        fun a => (hM'_lab_old _).trans (hι_lab a),
        fun a => by rw [hM'_t0_old, hι_t0],
        fun a => by rw [hM'_t2_old, hι_t2],
        fun j hjm hjk => ?_, fun j => ?_⟩
      · -- Remaining `j ≥ m + 1` still have untouched `t1` at `ι' (t1 zf j)` and `ι' (t0 zf j)`!
        have hrem_j := hrem j (by omega) hjk
        have hnot4_hB : ∀ w : Fin Mm.F, Mm.lab w = some h_B →
            w ≠ x ∧ w ≠ Mm.t1 x ∧ w ≠ y ∧ w ≠ Mm.t1 y := fun w hw => by
          refine ⟨fun h => hspoke_ne_hB _ (Option.some.inj (hx_lab.symm.trans (h ▸ hw))),
                  fun h => hspoke_ne_hB _ (Option.some.inj (hx_lab.symm.trans ((hMm.2.1 x).1.symm.trans (h ▸ hw)))),
                  fun h => hspoke_ne_hB _ (Option.some.inj (hy_lab.symm.trans (h ▸ hw))),
                  fun h => hspoke_ne_hB _ (Option.some.inj (hy_lab.symm.trans ((hMm.2.1 y).1.symm.trans (h ▸ hw))))⟩
        have h1_4 := hnot4_hB (ι (NM_s.t1 (zf j))) (by rw [hι_lab, (hNMs.2.1 _).1, hzf_lab])
        have h1 : M'.t1 (ι' (NM_s.t1 (zf j))) = ι' (zf j) := by
          rw [hM'_t1_other _ h1_4.1 h1_4.2.1 h1_4.2.2.1 h1_4.2.2.2, hrem_j.1]
        -- Now check `ι (NM_s.t0 (zf j)) ∉ {x, t1 x, y, t1 y}`:
        have htz_lab : Mm.lab (ι (NM_s.t0 (zf j))) = some (spokeSite j) := by
          rw [hι_lab]; simpa [zf, Nat.mod_eq_of_lt hjk] using hspokeSite_lab j
        have hne_x : ι (NM_s.t0 (zf j)) ≠ x := fun h => hzf_ne_t1 j m (hNMs.1.t0_injective (hι_inj h))
        have hne_y : ι (NM_s.t0 (zf j)) ≠ y := fun h => by
          have hl := congrArg Mm.lab h; rw [htz_lab, hy_lab] at hl
          exact hspoke_ne j m hjk hm_lt (by omega) (Option.some.inj hl)
        have hne_t1y : ι (NM_s.t0 (zf j)) ≠ Mm.t1 y := fun h => by
          have hl := congrArg Mm.lab h; rw [htz_lab, (hMm.2.1 y).1, hy_lab] at hl
          exact hspoke_ne j m hjk hm_lt (by omega) (Option.some.inj hl)
        have hne_t1x : ι (NM_s.t0 (zf j)) ≠ Mm.t1 x := fun h => by
          have hwx : x = Mm.t1 (ι (NM_s.t0 (zf j))) := hMm.1.t1_injective (by rw [hMm.1.t1_t1]; exact h.symm)
          rw [hrem_j.2] at hwx
          have hw_eq : wf m = uf j := hι_inj hwx
          -- `wf m` has label `spokeSite ((m + 1) % k)` and `uf j` has label `spokeSite j`, so `j = (m + 1) % k`!
          have hl := congrArg NM_s.lab hw_eq
          rw [hwf_lab m, huf_lab j, Nat.mod_eq_of_lt hjk] at hl
          have hj_eq : j = (m + 1) % k :=
            (hspokeSite_inj ((m + 1) % k) j (by rw [hd_eq]; exact Nat.mod_lt _ (by omega))
              (by rw [hd_eq]; exact hjk) (Option.some.inj hl)).symm
          have hwf_t2' : NM_s.t2 (NM_s.t0 (zf j)) = wf m := by
            have h1' : zf j = zf (m + 1) := by dsimp [zf]; rw [Nat.mod_eq_of_lt hjk, hj_eq]
            rw [h1', ← hwf_t2 m, hNMs.1.t2_t2]
          -- Now `NM_s.t1 (NM_s.t0 (zf j)) = uf j = wf m = NM_s.t2 (NM_s.t0 (zf j))` — contradicts `hsite_deg2`!
          exact hsite_deg2 (NM_s.t0 (zf j)) (spokeSite j) (hspokeSite_mem j)
            (by simpa [zf, Nat.mod_eq_of_lt hjk] using hspokeSite_lab j) (hw_eq.symm.trans hwf_t2'.symm)
        have h2 : M'.t1 (ι' (NM_s.t0 (zf j))) = ι' (uf j) := by
          rw [hM'_t1_other _ hne_x hne_t1x hne_y hne_t1y, hrem_j.2]
        exact ⟨h1, h2⟩
      · -- Properties of `ch0' j`, `ch1' j`, and the 3-face of `ι' (zf j)`!
        by_cases hj : j.1 < m
        · let j0 : Fin m := ⟨j.1, hj⟩
          have hch0_eq : ch0' j = Mm.toMap.oldFlag (ch0 j0) := by simp [ch0', hj, j0]
          have hch1_eq : ch1' j = Mm.toMap.oldFlag (ch1 j0) := by simp [ch1', hj, j0]
          have hdj := hdone j0
          refine ⟨by rw [hch1_eq, hM'_lab_old]; exact hdj.1,
                  by rw [hch0_eq, hM'_lab_old]; exact hdj.2.1,
                  by rw [hch1_eq, hch0_eq, hM'_t0_old, hdj.2.2.1],
                  fun a => ⟨fun h => (hdj.2.2.2.1 a).1 (Mm.toMap.oldFlag_injective (hch0_eq ▸ h)),
                            fun h => (hdj.2.2.2.1 a).2 (Mm.toMap.oldFlag_injective (hch1_eq ▸ h))⟩,
                  fun j' hj' => ?_,
                  fun a hse => hdj.2.2.2.2.2.1 a (by
                    rw [hch1_eq] at hse
                    exact (clr_sameEdge_ext_old_iff (A := Mm.toMap) (t1' := M'.t1)).mp hse),
                  fun q => ?_⟩
          · rw [hch1_eq]
            by_cases hj'm : j'.1 < m
            · have hch1'_eq : ch1' j' = Mm.toMap.oldFlag (ch1 ⟨j'.1, hj'm⟩) := by simp [ch1', hj'm]
              rw [hch1'_eq]
              intro hse
              have hne0 : (⟨j'.1, hj'm⟩ : Fin m) ≠ j0 := fun h => hj' (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              exact hdj.2.2.2.2.1 ⟨j'.1, hj'm⟩ hne0
                ((clr_sameEdge_ext_old_iff (A := Mm.toMap) (t1' := M'.t1)).mp hse)
            · have hch1'_eq : ch1' j' = Mm.toMap.newFlag1 := by simp [ch1', hj'm]
              rw [hch1'_eq]
              intro hse
              exact clr_not_sameEdge_ext_new_old (A := Mm.toMap) (t1' := M'.t1) Mm.toMap.newFlag1
                (by simp [Map.newFlag1]) (ch1 j0) hse.symm
          · -- Untouched face of `ι (zf j0)`!
            have hnot_sf : ¬ Mm.SameFace x (ι (zf j0.1)) := fun h => hnot_sf_prev j0 h.symm
            have hfl_old : M'.faceLength (ι' (zf j0.1)) = Mm.faceLength (ι (zf j0.1)) :=
              Map.addEdge_faceLength_untouched hMm.1 hxy_orb hnot_sf
            have hiter_old : ∀ n, M'.faceStep^[n] (ι' (zf j0.1)) = Mm.toMap.oldFlag (Mm.faceStep^[n] (ι (zf j0.1))) := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn]
                exact Map.addEdge_faceStep_untouched hMm.1 hxy_orb
                  (fun h => hnot_sf (h.trans (Mm.sameFace_faceStep_iterate _ n).symm))
            rw [hch0_eq, hch1_eq]
            constructor
            · intro hsf
              obtain ⟨⟨⟨idx, hidx⟩, b⟩, hEq⟩ := (Map.faceFlagsEquiv hM'v.1 (ι' (zf j0.1))).surjective ⟨q, hsf⟩
              have hval : ((Map.faceFlagsEquiv hM'v.1 (ι' (zf j0.1))) (⟨idx, hidx⟩, b)).1 = q := congrArg Subtype.val hEq
              cases b
              · rw [Map.faceFlagsEquiv_apply_false] at hval
                have hval' : Mm.toMap.oldFlag (Mm.faceStep^[idx] (ι (zf j0.1))) = q := (hiter_old idx).symm.trans hval
                have hsf_m : Mm.SameFace (ι (zf j0.1)) (Mm.faceStep^[idx] (ι (zf j0.1))) :=
                  Mm.sameFace_faceStep_iterate _ idx
                rw [hdj.2.2.2.2.2.2] at hsf_m
                rw [← hval']
                rcases hsf_m with h | h | h | h | h | h <;> simp [h, ι', j0]
              · rw [Map.faceFlagsEquiv_apply_true] at hval
                have hval' : Mm.toMap.oldFlag (Mm.t0 (Mm.faceStep^[idx] (ι (zf j0.1)))) = q := by
                  rw [← hM'_t0_old, ← hiter_old idx]; exact hval
                have hsf_m : Mm.SameFace (ι (zf j0.1)) (Mm.t0 (Mm.faceStep^[idx] (ι (zf j0.1)))) :=
                  (Mm.sameFace_faceStep_iterate _ idx).trans (Mm.sameFace_t0 _)
                rw [hdj.2.2.2.2.2.2] at hsf_m
                rw [← hval']
                rcases hsf_m with h | h | h | h | h | h <;> simp [h, ι', j0]
            · intro hq
              have hq_old : ∃ u : Fin Mm.F, q = Mm.toMap.oldFlag u ∧ Mm.SameFace (ι (zf j0.1)) u := by
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨_, rfl, (hdj.2.2.2.2.2.2 _).mpr (Or.inl rfl)⟩
                · exact ⟨_, rfl, (hdj.2.2.2.2.2.2 _).mpr (Or.inr (Or.inl rfl))⟩
                · exact ⟨_, rfl, (hdj.2.2.2.2.2.2 _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
                · exact ⟨_, rfl, (hdj.2.2.2.2.2.2 _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
                · exact ⟨_, rfl, (hdj.2.2.2.2.2.2 _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
                · exact ⟨_, rfl, (hdj.2.2.2.2.2.2 _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
              obtain ⟨u, rfl, hsf_u⟩ := hq_old
              obtain ⟨⟨⟨idx, hidx⟩, b⟩, hEq⟩ := (Map.faceFlagsEquiv hMm.1 (ι (zf j0.1))).surjective ⟨u, hsf_u⟩
              have hval := congrArg Subtype.val hEq
              cases b
              · rw [Map.faceFlagsEquiv_apply_false] at hval
                have hu_eq : Mm.toMap.oldFlag u = M'.faceStep^[idx] (ι' (zf j0.1)) := by
                  rw [hiter_old idx]; exact congrArg Mm.toMap.oldFlag hval.symm
                rw [hu_eq]; exact M'.sameFace_faceStep_iterate _ idx
              · rw [Map.faceFlagsEquiv_apply_true] at hval
                have hu_eq : Mm.toMap.oldFlag u = M'.t0 (M'.faceStep^[idx] (ι' (zf j0.1))) := by
                  rw [hiter_old idx, hM'_t0_old]; exact congrArg Mm.toMap.oldFlag hval.symm
                rw [hu_eq]; exact (M'.sameFace_faceStep_iterate _ idx).trans (M'.sameFace_t0 _)
        · -- Brand-new chord `j.1 = m`!
          have hj_eq : j.1 = m := by omega
          have hch0_eq : ch0' j = Mm.toMap.newFlag0 := by simp [ch0', hj]
          have hch1_eq : ch1' j = Mm.toMap.newFlag1 := by simp [ch1', hj]
          have hfl_tri : M'.faceLength (Mm.toMap.oldFlag x) = 3 :=
            (Map.faceLength_addEdge hMm.1 hxy_orb hxy_ne hfl_gt2 (by change Mm.faceStep (Mm.faceStep x) = y; rw [hfs1, hfs2])).1
          obtain ⟨hpref1, hk_step, _, _, _, _⟩ :=
            Map.addEdge_faceStep_prefix hMm.1 hxy_orb hxy_ne hfl_gt2 (by change Mm.faceStep (Mm.faceStep x) = y; rw [hfs1, hfs2])
          have hf1 : M'.faceStep^[1] (Mm.toMap.oldFlag x) = ι' (zf m) := by
            have h1 := hpref1 1 (by omega)
            simp only [Function.iterate_one] at h1
            exact h1.trans (congrArg Mm.toMap.oldFlag hfs1)
          have hf2 : M'.faceStep^[2] (Mm.toMap.oldFlag x) = Mm.toMap.newFlag1 := hk_step
          have hsf_x_zm : M'.SameFace (Mm.toMap.oldFlag x) (ι' (zf m)) := by
            rw [← hf1]; exact M'.sameFace_faceStep_iterate _ 1
          refine ⟨by rw [hch1_eq, hj_eq]; dsimp [M', NodeMap.addEdge]; simp [Map.newFlag1, hy_lab],
                  by rw [hch0_eq, hj_eq]; dsimp [M', NodeMap.addEdge]; simp [Map.newFlag0, hx_lab],
                  by rw [hch1_eq, hch0_eq]; exact Mm.toMap.extT0_new1,
                  fun a => ⟨by rw [hch0_eq]; exact (Mm.toMap.oldFlag_ne_newFlag0 _).symm,
                            by rw [hch1_eq]; exact (Mm.toMap.oldFlag_ne_newFlag1 _).symm⟩,
                  fun j' hj' => ?_,
                  fun a hse => by
                    rw [hch1_eq] at hse
                    exact clr_not_sameEdge_ext_new_old (A := Mm.toMap) (t1' := M'.t1) Mm.toMap.newFlag1
                      (by simp [Map.newFlag1]) (ι a) hse,
                  fun q => ?_⟩
          · have hj'm : j'.1 < m := by
              have := j'.2; have hne : j'.1 ≠ m := fun h => hj' (Fin.ext (h.trans hj_eq.symm)); omega
            have hch1'_eq : ch1' j' = Mm.toMap.oldFlag (ch1 ⟨j'.1, hj'm⟩) := by simp [ch1', hj'm]
            rw [hch1_eq, hch1'_eq]
            exact clr_not_sameEdge_ext_new_old (A := Mm.toMap) (t1' := M'.t1) Mm.toMap.newFlag1
              (by simp [Map.newFlag1]) (ch1 ⟨j'.1, hj'm⟩)
          · rw [hj_eq, hch0_eq, hch1_eq]
            have ht0_x : M'.t0 (Mm.toMap.oldFlag x) = ι' (NM_s.t1 (zf m)) := by
              rw [hM'_t0_old]; dsimp [x, wf, ι']; rw [hι_t0, hNMs.1.t0_t0]
            have ht0_zm : M'.t0 (ι' (zf m)) = ι' (NM_s.t0 (zf m)) := by
              rw [hM'_t0_old, hι_t0]
            have ht0_n1 : M'.t0 Mm.toMap.newFlag1 = Mm.toMap.newFlag0 := Mm.toMap.extT0_new1
            constructor
            · intro hsf
              have hsf_x : M'.SameFace (Mm.toMap.oldFlag x) q := hsf_x_zm.trans hsf
              obtain ⟨⟨⟨idx, hidx⟩, b⟩, hEq⟩ := (Map.faceFlagsEquiv hM'v.1 (Mm.toMap.oldFlag x)).surjective ⟨q, hsf_x⟩
              have hval := congrArg Subtype.val hEq
              rw [hfl_tri] at hidx
              have hi3 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
              cases b <;> rcases hi3 with rfl | rfl | rfl
              · rw [Map.faceFlagsEquiv_apply_false] at hval; exact Or.inl hval.symm
              · rw [Map.faceFlagsEquiv_apply_false, hf1] at hval; exact Or.inr (Or.inr (Or.inl hval.symm))
              · rw [Map.faceFlagsEquiv_apply_false, hf2] at hval; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hval.symm))))
              · rw [Map.faceFlagsEquiv_apply_true] at hval; simp only [Function.iterate_zero_apply] at hval
                exact Or.inr (Or.inl (hval.symm.trans ht0_x))
              · rw [Map.faceFlagsEquiv_apply_true] at hval
                change M'.t0 (M'.faceStep^[1] (Mm.toMap.oldFlag x)) = q at hval
                rw [hf1] at hval; exact Or.inr (Or.inr (Or.inr (Or.inl (hval.symm.trans ht0_zm))))
              · rw [Map.faceFlagsEquiv_apply_true] at hval
                change M'.t0 (M'.faceStep^[2] (Mm.toMap.oldFlag x)) = q at hval
                rw [hf2] at hval; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hval.symm.trans ht0_n1)))))
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · exact hsf_x_zm.symm
              · rw [← ht0_x]; exact hsf_x_zm.symm.trans (M'.sameFace_t0 _)
              · exact M'.sameFace_refl _
              · rw [← ht0_zm]; exact M'.sameFace_t0 _
              · rw [← hf2]; exact hsf_x_zm.symm.trans (M'.sameFace_faceStep_iterate _ 2)
              · rw [← ht0_n1, ← hf2]; exact hsf_x_zm.symm.trans ((M'.sameFace_faceStep_iterate _ 2).trans (M'.sameFace_t0 _))
  -- Step 4: Form the hub cycle `C_hub` in `Mk` and peel to the non-hub side!
  obtain ⟨Mk, ι, ch0, ch1, hMk, hχk, hι_inj, hι_lab, hι_t0, hι_t2, _, hdone⟩ := hadd_chords k le_rfl
  let C_hub : List (Fin Mk.F) := List.ofFn ch1
  have hChub_len : C_hub.length = k := List.length_ofFn
  have hChub_cyc : Mk.IsCycle C_hub := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hl := clr_lab_sv hMk hsv
      simp only [C_hub, Fin.getElem_fin, List.getElem_ofFn] at hl
      rw [(hdone ⟨i.1, by omega⟩).1, (hdone ⟨j.1, by omega⟩).1] at hl
      exact hspoke_ne i.1 j.1 (by omega) (by omega) (fun h => hij (Fin.ext h)) (Option.some.inj hl)
    · intro i j hij
      have hne_i : (⟨i.1, by omega⟩ : Fin k) ≠ ⟨j.1, by omega⟩ :=
        fun h => hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      simpa [C_hub, Fin.getElem_fin] using (hdone ⟨i.1, by omega⟩).2.2.2.2.1 ⟨j.1, by omega⟩ hne_i.symm
    · intro i
      simp only [C_hub, Fin.getElem_fin, List.getElem_ofFn, hChub_len]
      rw [(hdone ⟨i.1, by omega⟩).2.2.1]
      exact hMk.2.2 _ _ (spokeSite ((i.1 + 1) % k))
        (hdone ⟨i.1, by omega⟩).2.1 (hdone ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1
  -- Show the union of the `k` hub triangles `T_hub` is a closed `SameFaceSide C_hub` class!
  let T_hub : Fin Mk.F → Prop := fun q => ∃ j : Fin k, Mk.SameFace (ι (zf j.1)) q
  have hThub_step : ∀ a b : Fin Mk.F,
      (Mk.fStep a b ∨ (b = Mk.t2 a ∧ ¬ Mk.OnCycle C_hub a)) → (T_hub a ↔ T_hub b) := by
    have hdir : ∀ a b : Fin Mk.F,
        (Mk.fStep a b ∨ (b = Mk.t2 a ∧ ¬ Mk.OnCycle C_hub a)) → T_hub a → T_hub b := by
      rintro a b (hfs | ⟨rfl, hnot⟩) ⟨j, hj⟩
      · exact ⟨j, hj.trans (Map.sameFace_iff_eqvGen.mpr (Relation.EqvGen.rel _ _ hfs))⟩
      · rw [(hdone j).2.2.2.2.2.2] at hj
        have hon_ch1 : Mk.OnCycle C_hub (ch1 j) :=
          ⟨ch1 j, by simp [C_hub], Mk.sameEdge_refl _⟩
        have hon_ch0 : Mk.OnCycle C_hub (ch0 j) :=
          ⟨ch1 j, by simp [C_hub], by rw [← (hdone j).2.2.1]; exact Mk.sameEdge_t0 _⟩
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
        · -- `t2 (ι (wf j)) = ι (t0 (zf (j+1)))` ∈ triangle `(j + 1) % k`
          refine ⟨⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, ((hdone _).2.2.2.2.2.2 _).mpr ?_⟩
          rw [hι_t2, hwf_t2 j.1]
          have hzf_eq : zf (j.1 + 1) = zf ((j.1 + 1) % k) := by dsimp [zf]; rw [Nat.mod_mod]
          rw [hzf_eq]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · -- `t2 (ι (t1 zf j)) = ι (zf (j+1))` ∈ triangle `(j + 1) % k`
          refine ⟨⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, ((hdone _).2.2.2.2.2.2 _).mpr ?_⟩
          rw [hι_t2, hzf_next j.1]
          have hzf_eq : zf (j.1 + 1) = zf ((j.1 + 1) % k) := by dsimp [zf]; rw [Nat.mod_mod]
          rw [hzf_eq]; exact Or.inr (Or.inr (Or.inl rfl))
        · -- `t2 (ι (zf j)) = ι (t1 zf ((j + k - 1) % k))` ∈ triangle `(j + k - 1) % k`
          let jp : Fin k := ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
          have hnext_jp : zf (jp.1 + 1) = zf j.1 := by
            dsimp [zf, jp]
            congr 1
            have hj := j.2
            by_cases hj0 : j.1 = 0
            · rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                  show k - 1 + 1 = k by omega, Nat.mod_self, Nat.zero_mod]
            · have hm : (j.1 + k - 1) % k = j.1 - 1 := by
                calc (j.1 + k - 1) % k = ((j.1 - 1) + k) % k := by congr 1; omega
                  _ = (j.1 - 1) % k := Nat.add_mod_right _ _
                  _ = j.1 - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm, show j.1 - 1 + 1 = j.1 by omega]
          refine ⟨jp, ((hdone jp).2.2.2.2.2.2 _).mpr ?_⟩
          rw [hι_t2, ← hnext_jp, ← hzf_next jp.1, hNMs.1.t2_t2]
          exact Or.inr (Or.inl rfl)
        · -- `t2 (ι (t0 zf j)) = ι (wf ((j + k - 1) % k))` ∈ triangle `(j + k - 1) % k`
          let jp : Fin k := ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
          have hnext_jp : zf (jp.1 + 1) = zf j.1 := by
            dsimp [zf, jp]
            congr 1
            have hj := j.2
            by_cases hj0 : j.1 = 0
            · rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                  show k - 1 + 1 = k by omega, Nat.mod_self, Nat.zero_mod]
            · have hm : (j.1 + k - 1) % k = j.1 - 1 := by
                calc (j.1 + k - 1) % k = ((j.1 - 1) + k) % k := by congr 1; omega
                  _ = (j.1 - 1) % k := Nat.add_mod_right _ _
                  _ = j.1 - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm, show j.1 - 1 + 1 = j.1 by omega]
          refine ⟨jp, ((hdone jp).2.2.2.2.2.2 _).mpr ?_⟩
          rw [hι_t2, ← hnext_jp, ← hwf_t2 jp.1, hNMs.1.t2_t2]
          exact Or.inl rfl
        · exact absurd hon_ch1 hnot
        · exact absurd hon_ch0 hnot
    intro a b hab
    refine ⟨hdir a b hab, hdir b a ?_⟩
    rcases hab with (rfl | rfl) | ⟨rfl, hnot⟩
    · exact Or.inl (Or.inl (hMk.1.t0_t0 a).symm)
    · exact Or.inl (Or.inr (hMk.1.t1_t1 a).symm)
    · exact Or.inr ⟨(hMk.1.t2_t2 a).symm, fun ⟨c, hc, hse⟩ => hnot ⟨c, hc, hse.trans (Mk.sameEdge_t2 a).symm⟩⟩
  have hThub_sfs : ∀ a b : Fin Mk.F, Mk.SameFaceSide C_hub a b → (T_hub a ↔ T_hub b) := by
    intro a b h
    induction h with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv => exact hThub_step u v huv
  -- Pick a reference flag `f_out0 = ι e_ref` on an edge of `G_star[C_0 \ {h_B}]` (outside `T_hub`!).
  obtain ⟨a_ref, ha_ref, b_ref, hb_ref, hab_ref⟩ := hex_other_edge
  obtain ⟨e_ref, he_a, he_b⟩ := hNMs_realize a_ref b_ref
    ((hH_adj_iff _ _).mpr ⟨(Finset.mem_erase.mp ha_ref).2, (Finset.mem_erase.mp hb_ref).2, hab_ref⟩)
  have hnot_Thub_of_nonhB : ∀ f : Fin NM_s.F, NM_s.lab f ≠ some h_B → NM_s.lab (NM_s.t0 f) ≠ some h_B →
      ¬ T_hub (ι f) := by
    intro f hf1 hf2 ⟨j, hj⟩
    rw [(hdone j).2.2.2.2.2.2] at hj
    rcases hj with h | h | h | h | h | h
    · have h1 := hι_inj h
      have h2 : NM_s.t0 f = NM_s.t1 (zf j.1) := by rw [h1]; dsimp [wf]; exact hNMs.1.t0_t0 _
      exact hf2 (by rw [h2, (hNMs.2.1 _).1, hzf_lab])
    · exact hf1 (by rw [hι_inj h, (hNMs.2.1 _).1, hzf_lab])
    · exact hf1 (by rw [hι_inj h, hzf_lab])
    · have h1 := hι_inj h
      have h2 : NM_s.t0 f = zf j.1 := by rw [h1, hNMs.1.t0_t0]
      exact hf2 (by rw [h2, hzf_lab])
    · exact ((hdone j).2.2.2.1 f).2 h.symm
    · exact ((hdone j).2.2.2.1 f).1 h.symm
  have href_not_Thub : ¬ T_hub (ι e_ref) :=
    hnot_Thub_of_nonhB e_ref
      (by rw [he_a]; intro h; exact (Finset.mem_erase.mp ha_ref).1 (Option.some.inj h))
      (by rw [he_b]; intro h; exact (Finset.mem_erase.mp hb_ref).1 (Option.some.inj h))
  -- Any flag `q` outside `T_hub` MUST lie in `SameFaceSide C_hub (ι e_ref)` (by `Map.cycle_two_sides`)!
  have hsfs_of_not_Thub : ∀ q : Fin Mk.F, ¬ T_hub q → Mk.SameFaceSide C_hub (ι e_ref) q := by
    intro q hnq
    have htwo := Map.cycle_two_sides hMk.1 hχk hChub_cyc
    let c0 : Fin Mk.F := ch1 ⟨0, by omega⟩
    have hc0_mem : c0 ∈ C_hub := by simp [c0, C_hub]
    have hc0_Thub : T_hub c0 :=
      ⟨⟨0, by omega⟩, ((hdone ⟨0, by omega⟩).2.2.2.2.2.2 c0).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    have h1 := htwo.2.2 c0 hc0_mem (ι e_ref)
    have h2 := htwo.2.2 c0 hc0_mem q
    rcases h1 with h1 | h1
    · exact absurd ((hThub_sfs _ _ h1).mpr hc0_Thub) href_not_Thub
    · rcases h2 with h2 | h2
      · exact absurd ((hThub_sfs _ _ h2).mpr hc0_Thub) hnq
      · exact Relation.EqvGen.trans _ (Mk.t2 c0) _ h1 h2.symm
  -- Peel `Mk` to the `(ι e_ref)`-side of `C_hub`!
  obtain ⟨NM_out, e_o, f_out, hNM_out, hχ_out, heo_lab, heo_t0, heo_t2, heo_sv, heo_se, _,
      hfout_len, hfout_onC, hfout_distV, hfout_distE, _⟩ :=
    Mk.peel_to_cycle_side hMk hχk hChub_cyc (by omega) (ι e_ref)
  -- Show `f_out` is a simple face of length `k` tracing a nodup permutation `ω` of `S_att`.
  let NM_out_r : NodeMap := NM_out.restrictLab (· ∈ C_0.erase h_B)
  have hNM_out_r_val : NM_out_r.IsValid := NM_out.restrictLab_isValid hNM_out (· ∈ C_0.erase h_B)
  have hfout_simple : NM_out.IsSimpleFace f_out := by
    refine ⟨fun z hz htz => ?_, fun i j hij => ?_⟩
    · obtain ⟨⟨⟨i, hi⟩, bi⟩, hEq1⟩ := (Map.faceFlagsEquiv hNM_out.1 f_out).surjective ⟨z, hz⟩
      obtain ⟨⟨⟨j, hj⟩, bj⟩, hEq2⟩ := (Map.faceFlagsEquiv hNM_out.1 f_out).surjective ⟨NM_out.t2 z, htz⟩
      have hv1 : ((Map.faceFlagsEquiv hNM_out.1 f_out) (⟨i, hi⟩, bi)).1 = z := congrArg Subtype.val hEq1
      have hv2 : ((Map.faceFlagsEquiv hNM_out.1 f_out) (⟨j, hj⟩, bj)).1 = NM_out.t2 z := congrArg Subtype.val hEq2
      have hse_z1 : NM_out.SameEdge (NM_out.faceStep^[i] f_out) z := by
        cases bi
        · rw [Map.faceFlagsEquiv_apply_false] at hv1; rw [hv1]; exact NM_out.sameEdge_refl _
        · rw [Map.faceFlagsEquiv_apply_true] at hv1; rw [← hv1]; exact NM_out.sameEdge_t0 _
      have hse_z2 : NM_out.SameEdge (NM_out.faceStep^[j] f_out) (NM_out.t2 z) := by
        cases bj
        · rw [Map.faceFlagsEquiv_apply_false] at hv2; rw [hv2]; exact NM_out.sameEdge_refl _
        · rw [Map.faceFlagsEquiv_apply_true] at hv2; rw [← hv2]; exact NM_out.sameEdge_t0 _
      have hse_ij : NM_out.SameEdge (NM_out.faceStep^[i] f_out) (NM_out.faceStep^[j] f_out) :=
        (hse_z1.trans (NM_out.sameEdge_t2 z)).trans hse_z2.symm
      have hij : i = j := by
        by_contra hne
        exact hfout_distE ⟨i, by omega⟩ ⟨j, by omega⟩ (fun h => hne (congrArg (Fin.val : Fin C_hub.length → ℕ) h)) hse_ij
      subst hij
      cases bi <;> cases bj
      · rw [Map.faceFlagsEquiv_apply_false] at hv1 hv2
        exact hNM_out.1.t2_ne _ (hv2.symm.trans hv1)
      · rw [Map.faceFlagsEquiv_apply_false] at hv1; rw [Map.faceFlagsEquiv_apply_true] at hv2
        exact hNM_out.1.t0_ne_t2 _ (hv2.trans (congrArg NM_out.t2 hv1.symm))
      · rw [Map.faceFlagsEquiv_apply_true] at hv1; rw [Map.faceFlagsEquiv_apply_false] at hv2
        have hEq : NM_out.t2 (NM_out.t0 (NM_out.faceStep^[i] f_out)) = NM_out.faceStep^[i] f_out :=
          (congrArg NM_out.t2 hv1).trans hv2.symm
        rw [← hNM_out.1.t0_t2] at hEq
        exact hNM_out.1.t0_ne_t2 _ (hNM_out.1.t0_injective (by rw [hNM_out.1.t0_t0]; exact hEq.symm))
      · rw [Map.faceFlagsEquiv_apply_true] at hv1 hv2
        exact hNM_out.1.t2_ne _ (hv2.symm.trans hv1)
    · by_contra hne
      exact hfout_distV ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin C_hub.length → ℕ) h))) hij
  have honC_lab : ∀ q : Fin Mk.F, Mk.OnCycle C_hub q → ∃ s ∈ S_att, Mk.lab q = some s := by
    intro q ⟨c, hc, hse⟩
    simp only [C_hub, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    rcases (Mk.sameEdge_iff hMk.1).mp hse with h | h | h | h
    · exact ⟨spokeSite j.1, hspokeSite_mem j.1, h ▸ (hdone j).1⟩
    · exact ⟨spokeSite ((j.1 + 1) % k), hspokeSite_mem _, by rw [h, (hdone j).2.2.1]; exact (hdone j).2.1⟩
    · exact ⟨spokeSite j.1, hspokeSite_mem j.1, by rw [h, (hMk.2.1 _).2]; exact (hdone j).1⟩
    · exact ⟨spokeSite ((j.1 + 1) % k), hspokeSite_mem _,
        by rw [h, hMk.1.t0_t2, (hMk.2.1 _).2, (hdone j).2.2.1]; exact (hdone j).2.1⟩
  let ω : List ℕ := List.ofFn fun i : Fin k => (NM_out.lab (NM_out.faceStep^[i.1] f_out)).getD 0
  have hω_len : ω.length = k := List.length_ofFn
  have hω_lab : ∀ i : Fin k, NM_out.lab (NM_out.faceStep^[i.1] f_out) = some (ω[i.1]'(by omega)) ∧
      ω[i.1]'(by omega) ∈ S_att := by
    intro i
    have hon := hfout_onC ⟨i.1, by omega⟩
    obtain ⟨s, hs, hls⟩ := honC_lab _ hon
    have hl' : NM_out.lab (NM_out.faceStep^[i.1] f_out) = some s := by
      have := heo_lab (e_o.symm (NM_out.faceStep^[i.1] f_out)); simpa using this.trans hls
    have hget : ω[i.1]'(by omega) = s := by simp [ω, hl']
    exact ⟨hget ▸ hl', hget ▸ hs⟩
  have hω_nd : ω.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    have hi := (hω_lab ⟨i.1, by omega⟩).1
    have hj := (hω_lab ⟨j.1, by omega⟩).1
    have hsv := hNM_out.2.2 _ _ _ hi (hj.trans (congrArg some hEq.symm))
    by_contra hne
    exact hfout_distV ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin C_hub.length → ℕ) h))) hsv
  have hω_mem : ∀ x, x ∈ ω ↔ x ∈ S_att := by
    have hsub : ω.toFinset ⊆ S_att := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      exact (hω_lab ⟨i, by omega⟩).2
    have hcard : ω.toFinset.card = S_att.card := by
      rw [List.toFinset_card_of_nodup hω_nd, hω_len]
    have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro x; rw [← List.mem_toFinset, hEq]
  refine ⟨NM_out_r, f_out, ω, hNM_out_r_val, hχ_out,
    fun z v hv => ((NodeMap.restrictLab_eq_some_iff _).mp hv).2,
    fun u hu v hv huv => ?_,
    hfout_len.trans hChub_len, hfout_simple, hω_len, hω_nd, hω_mem,
    fun i => (NodeMap.restrictLab_eq_some_iff _).mpr ⟨(hω_lab ⟨i.1, by omega⟩).1, hS_sub (hω_lab ⟨i.1, by omega⟩).2⟩⟩
  -- Every edge `(u, v)` of `G_star` with `u, v ∈ C_0.erase h_B` is realized in `NM_out_r`!
  obtain ⟨f, hfu, hfv⟩ := hNMs_realize u v ((hH_adj_iff _ _).mpr ⟨(Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hv).2, huv⟩)
  have hnotT : ¬ T_hub (ι f) := hnot_Thub_of_nonhB f
    (by rw [hfu]; intro h; exact (Finset.mem_erase.mp hu).1 (Option.some.inj h))
    (by rw [hfv]; intro h; exact (Finset.mem_erase.mp hv).1 (Option.some.inj h))
  have hsfs : Mk.SameFaceSide C_hub (ι e_ref) (ι f) := hsfs_of_not_Thub (ι f) hnotT
  refine ⟨e_o ⟨ι f, Or.inl hsfs⟩, ?_, ?_⟩
  · exact (NodeMap.restrictLab_eq_some_iff _).mpr ⟨(heo_lab _).trans ((hι_lab f).trans hfu), hu⟩
  · have ht0 := heo_t0 ⟨ι f, Or.inl hsfs⟩
    have hl := heo_lab (e_o.symm (NM_out.t0 (e_o ⟨ι f, Or.inl hsfs⟩)))
    simp only [Equiv.apply_symm_apply] at hl
    exact (NodeMap.restrictLab_eq_some_iff _).mpr
      ⟨hl.trans (by rw [ht0, hι_t0, hι_lab, hfv]), hv⟩

set_option maxHeartbeats 1600000 in
/-- **Planar disk-deletion equivalence** (Lemma 9.4, Section 9):
if `L` is a simple cycle of length at least `4` in a valid graph `G`, `B` is a component of
`G - V(L)` with `G[B ∪ V(L)]` planar, and `X ⊆ A ⊆ B` has `B \ A` connected in `G` and no edge
of `G` between `A` and `V(L)`, then `G - X` embeds in the sphere if and only if `G` does. -/
theorem pocket_disk_deletion_iff_planar {G : Graph} (hG : G.IsValid)
    {L : List ℕ} (hL4 : 4 ≤ L.length) (hLnd : L.Nodup)
    (hLlt : ∀ v ∈ L, v < G.n)
    (hLadj : ∀ i : Fin L.length, G.adj.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i))))
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.range G.n)
    (hB_comp : IsComponentOff G B L.toFinset)
    (hPkt_plan : (residualGraph G (B ∪ L.toFinset)).EmbedsIn 2 True)
    {A X : Finset ℕ} (hXA : X ⊆ A) (hAB : A ⊆ B)
    (hBkeep_conn : G.IsConnectedSet ((B \ A : Finset ℕ) : Set ℕ))
    (hA_no_L : ∀ a ∈ A, ∀ v ∈ L, ¬ G.adj.Adj a v) :
    (residualGraph G (Finset.range G.n \ X)).EmbedsIn 2 True ↔ G.EmbedsIn 2 True := by
  classical
  constructor
  swap
  · intro hplan
    exact embedsIn_sphere_of_adj_le (residualGraph_isValid hG _) hG
      (fun u v huv => (residualGraph_adj_iff.mp huv).2.2) hplan
  intro hGX_plan
  let G_noA := residualGraph G (Finset.range G.n \ A)
  have hGnoA_val : G_noA.IsValid := residualGraph_isValid hG _
  have hGnoA_plan : G_noA.EmbedsIn 2 True :=
    embedsIn_sphere_of_adj_le hGnoA_val (residualGraph_isValid hG _)
      (fun u v huv => by
        obtain ⟨hu, hv, hadj⟩ := residualGraph_adj_iff.mp huv
        exact residualGraph_adj_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun hx => (Finset.mem_sdiff.mp hu).2 (hXA hx)⟩,
           Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun hx => (Finset.mem_sdiff.mp hv).2 (hXA hx)⟩,
           hadj⟩) hGX_plan
  let Pkt := residualGraph G (B ∪ L.toFinset)
  have hPkt_val : Pkt.IsValid := residualGraph_isValid hG _
  -- Define the attachment set `S_att ⊆ L` of vertices in `L` with a neighbor in `B`.
  let S_att : Finset ℕ := L.toFinset.filter fun v => ∃ u ∈ B, G.adj.Adj u v
  have hS_sub_L : ∀ v ∈ S_att, v ∈ L := fun v hv => List.mem_toFinset.mp (Finset.mem_filter.mp hv).1
  have hS_lt : ∀ v ∈ S_att, v < G.n := fun v hv => hLlt v (hS_sub_L v hv)
  have hS_not_B : ∀ v ∈ S_att, v ∉ B := fun v hv hvB =>
    Finset.disjoint_left.mp hB_comp.1 hvB (Finset.mem_filter.mp hv).1
  have hS_nbr_Bkeep : ∀ v ∈ S_att, ∃ u ∈ B \ A, G.adj.Adj u v := by
    intro v hv
    obtain ⟨hvL, u, huB, huv⟩ := Finset.mem_filter.mp hv
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huB, fun huA => hA_no_L u huA v (List.mem_toFinset.mp hvL) huv⟩, huv⟩
  -- Helper: any edge of `G` with one end in `B` and one end outside `B` has the outside end in `S_att`!
  have hedge_B_out : ∀ {u v}, u ∈ B → v ∉ B → G.adj.Adj u v → v ∈ S_att := by
    intro u v huB hv_notB huv
    have hv_lt : v < G.n := by
      obtain ⟨_, e, he, hJ⟩ := huv; obtain ⟨h1, h2⟩ := hG e he
      rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2; exact h1
    have hvL : v ∈ L.toFinset := by
      by_contra hv_notL
      exact hv_notB (hB_comp.2.2 u huB v hv_lt hv_notL huv)
    exact Finset.mem_filter.mpr ⟨hvL, u, huB, huv⟩
  -- Helper: any vertex `v < G.n` with `G.adj.Adj u v` has `v < G.n`.
  have hadj_lt : ∀ {u v}, G.adj.Adj u v → u < G.n ∧ v < G.n := fun ⟨_, e, he, hJ⟩ => by
    obtain ⟨h1, h2⟩ := hG e he
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  let G_out := residualGraph G (Finset.range G.n \ B)
  have hGout_val : G_out.IsValid := residualGraph_isValid hG _
  have hGout_plan : G_out.EmbedsIn 2 True :=
    embedsIn_sphere_of_adj_le hGout_val hGnoA_val
      (fun u v huv => by
        obtain ⟨hu, hv, hadj⟩ := residualGraph_adj_iff.mp huv
        exact residualGraph_adj_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun ha => (Finset.mem_sdiff.mp hu).2 (hAB ha)⟩,
           Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun ha => (Finset.mem_sdiff.mp hv).2 (hAB ha)⟩,
           hadj⟩) hGnoA_plan
  -- Case split on `k = S_att.card`: `0`, `1`, `2`, `≥ 3`!
  by_cases hk0 : S_att.card = 0
  · -- Case `k = 0`: `G` is the disjoint union of `G - B` and `G[B]`!
    have hS_empty : ∀ v, v ∉ S_att := fun v hv => by
      have := Finset.card_pos.mpr ⟨v, hv⟩; omega
    obtain ⟨NM_out, hNM_out, hχ_out, _, hadj_out⟩ := (embedsIn_sphere_iff_adj_nodeMap hGout_val).mp hGout_plan
    let NM_out_r := NM_out.restrictLab (· ∉ B)
    have hNM_out_r : NM_out_r.IsValid := NM_out.restrictLab_isValid hNM_out (· ∉ B)
    obtain ⟨NM_all, hNM_all, hχ_all, hL_edges, hR_edges⟩ :=
      NM_out_r.join_disjoint_planar hNM_out_r hχ_out hPkt_val hPkt_plan
        (S := B) (fun v hv => Finset.mem_range.mp (hB_sub hv))
        (fun v hv ⟨z, hz⟩ => ((NodeMap.restrictLab_eq_some_iff (· ∉ B)).mp hz).2 hv)
    refine embedsIn_sphere_of_realizing_nodeMap hG hNM_all hχ_all fun u v huv => ?_
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
    · exact hR_edges u v huB hvB (residualGraph_adj_iff.mpr
        ⟨Finset.mem_union_left _ huB, Finset.mem_union_left _ hvB, huv⟩)
    · exact absurd (hedge_B_out huB hvB huv) (hS_empty v)
    · exact absurd (hedge_B_out hvB huB huv.symm) (hS_empty u)
    · obtain ⟨hu_lt, hv_lt⟩ := hadj_lt huv
      obtain ⟨z, hzu, hzv⟩ := hadj_out u v (residualGraph_adj_iff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, huB⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hvB⟩, huv⟩)
      obtain ⟨z', hz1, hz2⟩ := hL_edges z
      exact ⟨z', hz1.trans ((NodeMap.restrictLab_eq_some_iff (· ∉ B)).mpr ⟨hzu, huB⟩),
        hz2.trans ((NodeMap.restrictLab_eq_some_iff (· ∉ B)).mpr ⟨hzv, hvB⟩)⟩
  · by_cases hk1 : S_att.card = 1
    · -- Case `k = 1`: `S_att = {s₀}`; bridge-join `G - B` and `G[B ∪ {s₀}]` (with `s₀` copied to `G.n`) and contract!
      obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp hk1
      have hs₀_mem : s₀ ∈ S_att := by rw [hs₀_eq]; simp
      have hs₀_notB : s₀ ∉ B := hS_not_B s₀ hs₀_mem
      have hs₀_lt : s₀ < G.n := hS_lt s₀ hs₀_mem
      obtain ⟨NM_out, hNM_out, hχ_out, hnodes_out, hadj_out⟩ := (embedsIn_sphere_iff_adj_nodeMap hGout_val).mp hGout_plan
      obtain ⟨NM_in, hNM_in, hχ_in, hnodes_in, hadj_in⟩ := (embedsIn_sphere_iff_adj_nodeMap hPkt_val).mp hPkt_plan
      let NM_out_r := NM_out.restrictLab (fun v => v < G.n ∧ v ∉ B)
      have hNM_out_r : NM_out_r.IsValid := NM_out.restrictLab_isValid hNM_out _
      let swapS (v : ℕ) : ℕ := if v = s₀ then G.n else if v = G.n then s₀ else v
      have hswapS_inj : Function.Injective swapS := by
        intro a b hEq; dsimp [swapS] at hEq; split_ifs at hEq <;> omega
      let NM_in_r := (NM_in.restrictLab (fun v => v ∈ B ∨ v = s₀)).relabel swapS
      have hNM_in_r : NM_in_r.IsValid :=
        NodeMap.relabel_isValid (NM_in.restrictLab_isValid hNM_in _) hswapS_inj
      have hdisj : ∀ v, NM_out_r.IsNode v → ¬ NM_in_r.IsNode v := by
        intro v ⟨z1, hz1⟩ ⟨z2, hz2⟩
        have h1 := (NodeMap.restrictLab_eq_some_iff (fun x => x < G.n ∧ x ∉ B)).mp hz1
        change Option.map swapS _ = some v at hz2
        rcases Option.map_eq_some_iff.mp hz2 with ⟨w, hw, hsw⟩
        have h2 := (NodeMap.restrictLab_eq_some_iff (fun x => x ∈ B ∨ x = s₀)).mp hw
        rcases h2.2 with hwB | rfl
        · have hw_lt : w < G.n := Finset.mem_range.mp (hB_sub hwB)
          have hne1 : w ≠ s₀ := fun h => hs₀_notB (h ▸ hwB)
          have hne2 : w ≠ G.n := by omega
          simp [swapS, hne1, hne2] at hsw
          exact h1.2.2 (hsw ▸ hwB)
        · simp [swapS] at hsw; have := h1.2.1; omega
      obtain ⟨x₁, hx₁⟩ := hnodes_out s₀ hs₀_lt
      have hx₁_r : NM_out_r.lab x₁ = some s₀ :=
        (NodeMap.restrictLab_eq_some_iff _).mpr ⟨hx₁, hs₀_lt, hs₀_notB⟩
      obtain ⟨x₂, hx₂⟩ := hnodes_in s₀ hs₀_lt
      have hx₂_r : NM_in_r.lab x₂ = some G.n := by
        change Option.map swapS _ = some G.n
        rw [show (NM_in.restrictLab (fun v => v ∈ B ∨ v = s₀)).lab x₂ = some s₀ from
          (NodeMap.restrictLab_eq_some_iff _).mpr ⟨hx₂, Or.inr rfl⟩]
        simp [swapS]
      obtain ⟨hJval, hJχ, hJL, hJR, hbr0, hbr1⟩ :=
        NM_out_r.joinBridge_props hNM_out_r hNM_in_r hdisj x₁ x₂
      let J := NM_out_r.joinBridge NM_in_r x₁ x₂
      have hNM_out_r_χ : NM_out_r.eulerChar = 2 := hχ_out
      have hNM_in_r_χ : NM_in_r.eulerChar = 2 := hχ_in
      have hJχ2 : J.eulerChar = 2 := by dsimp [J]; omega
      obtain ⟨NM_all, hNM_all, hχ_all, _, hadj_all⟩ :=
        J.contract_nonLoop hJval hJχ2 (hbr0.trans hx₁_r) (hbr1.trans hx₂_r) (by omega)
      refine embedsIn_sphere_of_realizing_nodeMap hG hNM_all hχ_all fun u v huv => ?_
      have hne_uv : u ≠ v := G.adj.ne_of_adj huv
      obtain ⟨hu_lt, hv_lt⟩ := hadj_lt huv
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
      · obtain ⟨z, hzu, hzv⟩ := hadj_in u v (residualGraph_adj_iff.mpr
          ⟨Finset.mem_union_left _ huB, Finset.mem_union_left _ hvB, huv⟩)
        have h1 : NM_in_r.lab z = some u := by
          change Option.map swapS _ = some u
          rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzu, Or.inl huB⟩]
          simp [swapS, show u ≠ s₀ from fun h => hs₀_notB (h ▸ huB), show u ≠ G.n by omega]
        have h2 : NM_in_r.lab (NM_in_r.t0 z) = some v := by
          change Option.map swapS ((NM_in.restrictLab (fun v => v ∈ B ∨ v = s₀)).lab (NM_in.t0 z)) = some v
          rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzv, Or.inl hvB⟩]
          simp [swapS, show v ≠ s₀ from fun h => hs₀_notB (h ▸ hvB), show v ≠ G.n by omega]
        exact hadj_all u v hne_uv (by omega) (by omega)
          ⟨_, Or.inl ((hJR z).1.trans h1), Or.inl ((hJR z).2.trans h2)⟩
      · have hvs₀ : v = s₀ := by
          have := hedge_B_out huB hvB huv; rw [hs₀_eq, Finset.mem_singleton] at this; exact this
        subst v
        obtain ⟨z, hzu, hzv⟩ := hadj_in u s₀ (residualGraph_adj_iff.mpr
          ⟨Finset.mem_union_left _ huB, Finset.mem_union_right _ (List.mem_toFinset.mpr (hS_sub_L s₀ hs₀_mem)), huv⟩)
        have h1 : NM_in_r.lab z = some u := by
          change Option.map swapS _ = some u
          rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzu, Or.inl huB⟩]
          simp [swapS, show u ≠ s₀ from fun h => hs₀_notB (h ▸ huB), show u ≠ G.n by omega]
        have h2 : NM_in_r.lab (NM_in_r.t0 z) = some G.n := by
          change Option.map swapS ((NM_in.restrictLab (fun v => v ∈ B ∨ v = s₀)).lab (NM_in.t0 z)) = some G.n
          rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzv, Or.inr rfl⟩]
          simp [swapS]
        exact hadj_all u s₀ hne_uv (by omega) (by omega)
          ⟨_, Or.inl ((hJR z).1.trans h1), Or.inr ⟨rfl, (hJR z).2.trans h2⟩⟩
      · have hus₀ : u = s₀ := by
          have := hedge_B_out hvB huB huv.symm; rw [hs₀_eq, Finset.mem_singleton] at this; exact this
        subst u
        obtain ⟨z, hzu, hzv⟩ := hadj_in s₀ v (residualGraph_adj_iff.mpr
          ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (hS_sub_L s₀ hs₀_mem)), Finset.mem_union_left _ hvB, huv⟩)
        have h1 : NM_in_r.lab z = some G.n := by
          change Option.map swapS _ = some G.n
          rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzu, Or.inr rfl⟩]
          simp [swapS]
        have h2 : NM_in_r.lab (NM_in_r.t0 z) = some v := by
          change Option.map swapS ((NM_in.restrictLab (fun v => v ∈ B ∨ v = s₀)).lab (NM_in.t0 z)) = some v
          rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzv, Or.inl hvB⟩]
          simp [swapS, show v ≠ s₀ from fun h => hs₀_notB (h ▸ hvB), show v ≠ G.n by omega]
        exact hadj_all s₀ v hne_uv (by omega) (by omega)
          ⟨_, Or.inr ⟨rfl, (hJR z).1.trans h1⟩, Or.inl ((hJR z).2.trans h2)⟩
      · obtain ⟨z, hzu, hzv⟩ := hadj_out u v (residualGraph_adj_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, huB⟩,
           Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hvB⟩, huv⟩)
        exact hadj_all u v hne_uv (by omega) (by omega)
          ⟨_, Or.inl ((hJL z).1.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzu, hu_lt, huB⟩)),
              Or.inl ((hJL z).2.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hzv, hv_lt, hvB⟩))⟩
    · by_cases hk2 : S_att.card = 2
      · -- Case `k = 2`: `S_att = {s₀, s₁}` (`s₀ ≠ s₁`); contract `(B \ A) ∪ {s₀}` in `G - A` and
        -- one `L`-arc from `s₀` to `s₁` in `G[B ∪ L]`, subdivide + chord into matching simple
        -- 3-faces `(s₀, none, s₁)`, and paste!
        obtain ⟨s₀, s₁, hs₀₁, hS_eq⟩ := Finset.card_eq_two.mp hk2
        have hs₀_mem : s₀ ∈ S_att := by rw [hS_eq]; simp
        have hs₁_mem : s₁ ∈ S_att := by rw [hS_eq]; simp
        have hs₀_lt : s₀ < G.n := hS_lt s₀ hs₀_mem
        have hs₁_lt : s₁ < G.n := hS_lt s₁ hs₁_mem
        have hs₀_notB : s₀ ∉ B := hS_not_B s₀ hs₀_mem
        have hs₁_notB : s₁ ∉ B := hS_not_B s₁ hs₁_mem
        -- 1. Contract `K_out = insert s₀ (B \ A)` to `s₀` in a sphere `NodeMap` of `G - A`.
        obtain ⟨NM_noA, hNM_noA, hχ_noA, _, hadj_noA⟩ := (embedsIn_sphere_iff_adj_nodeMap hGnoA_val).mp hGnoA_plan
        let K_out : Finset ℕ := insert s₀ (B \ A)
        obtain ⟨b₀, hb₀, hs₀b₀⟩ := hS_nbr_Bkeep s₀ hs₀_mem
        obtain ⟨b₁, hb₁, hs₁b₁⟩ := hS_nbr_Bkeep s₁ hs₁_mem
        have hKout_conn : G_noA.IsConnectedSet (K_out : Set ℕ) := by
          have hb₀_in : b₀ ∈ K_out := Finset.mem_insert_of_mem hb₀
          have hs₀_in : s₀ ∈ K_out := Finset.mem_insert_self _ _
          have hstep0 : (G_noA.adj.induce (K_out : Set ℕ)).Adj ⟨b₀, hb₀_in⟩ ⟨s₀, hs₀_in⟩ :=
            residualGraph_adj_iff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp hb₀).1, (Finset.mem_sdiff.mp hb₀).2⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hs₀_lt, fun ha => hs₀_notB (hAB ha)⟩, hs₀b₀⟩
          have hBk_reach : ∀ b (hb : b ∈ B \ A),
              (G_noA.adj.induce (K_out : Set ℕ)).Reachable ⟨b, Finset.mem_insert_of_mem hb⟩ ⟨b₀, hb₀_in⟩ := by
            intro b hb
            obtain ⟨p⟩ := hBkeep_conn.preconnected ⟨b, hb⟩ ⟨b₀, hb₀⟩
            let f : (G.adj.induce ((B \ A : Finset ℕ) : Set ℕ)) →g (G_noA.adj.induce (K_out : Set ℕ)) :=
              ⟨fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun {x y} hxy =>
                residualGraph_adj_iff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp x.2).1, (Finset.mem_sdiff.mp x.2).2⟩,
                   Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp y.2).1, (Finset.mem_sdiff.mp y.2).2⟩, hxy⟩⟩
            exact ⟨p.map f⟩
          refine { nonempty := ⟨⟨s₀, hs₀_in⟩⟩, preconnected := fun x y => ?_ }
          have hto : ∀ z : {v // v ∈ K_out},
              (G_noA.adj.induce (K_out : Set ℕ)).Reachable z ⟨s₀, hs₀_in⟩ := fun z => by
            rcases Finset.mem_insert.mp z.2 with hz | hz
            · rw [show z = ⟨s₀, hs₀_in⟩ from Subtype.ext hz]
            · exact (hBk_reach z.1 hz).trans hstep0.reachable
          exact (hto x).trans (hto y).symm
        obtain ⟨NM_o0, hNMo0, hχo0, _, hadj_o0⟩ :=
          NM_noA.contract_connectedSet hNM_noA hχ_noA hadj_noA (Finset.mem_insert_self s₀ (B \ A)) hKout_conn
        let NM_o := NM_o0.restrictLab (fun v => v < G.n ∧ v ∉ B)
        have hNMo : NM_o.IsValid := NM_o0.restrictLab_isValid hNMo0 _
        have hNMo_s0s1 : ∃ e : Fin NM_o.F, NM_o.lab e = some s₀ ∧ NM_o.lab (NM_o.t0 e) = some s₁ := by
          have hb₁s₁_noA : G_noA.adj.Adj b₁ s₁ := residualGraph_adj_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp hb₁).1, (Finset.mem_sdiff.mp hb₁).2⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hs₁_lt, fun ha => hs₁_notB (hAB ha)⟩, hs₁b₁⟩
          obtain ⟨z, hz1, hz2⟩ := hadj_noA b₁ s₁ hb₁s₁_noA
          obtain ⟨z', hz'1, hz'2⟩ := hadj_o0 s₀ s₁ hs₀₁ (Or.inr rfl)
            (Or.inl (fun h => by
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact hs₀₁ h1.symm
              · exact hs₁_notB (Finset.mem_sdiff.mp h2).1))
            ⟨z, Or.inr ⟨rfl, b₁, Finset.mem_insert_of_mem hb₁, hz1⟩, Or.inl hz2⟩
          exact ⟨z', (NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz'1, hs₀_lt, hs₀_notB⟩,
            (NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz'2, hs₁_lt, hs₁_notB⟩⟩
        obtain ⟨eo, heo0, heo1⟩ := hNMo_s0s1
        obtain ⟨Mo, fo, hMo, hχMo, hMo_nodes, hMo_edges, hfo_len, hfo_simp, hfo0, hfo1, hfo2⟩ :=
          NM_o.subdivide_and_chord_triangle hNMo hχo0 heo0 heo1 hs₀₁
        -- 2. Contract the `L`-arc from `s₀` to just before `s₁` in a sphere `NodeMap` of `Pkt`.
        obtain ⟨NM_pkt, hNM_pkt, hχ_pkt, _, hadj_pkt⟩ := (embedsIn_sphere_iff_adj_nodeMap hPkt_val).mp hPkt_plan
        have hs₀L : s₀ ∈ L := hS_sub_L s₀ hs₀_mem
        have hs₁L : s₁ ∈ L := hS_sub_L s₁ hs₁_mem
        let i₀ := L.idxOf s₀
        let i₁ := L.idxOf s₁
        have hi₀ : i₀ < L.length := List.idxOf_lt_length_iff.mpr hs₀L
        have hi₁ : i₁ < L.length := List.idxOf_lt_length_iff.mpr hs₁L
        have hi₀₁ : i₀ ≠ i₁ := fun h => hs₀₁ (by
          have h1 := List.getElem_idxOf hi₀; have h2 := List.getElem_idxOf hi₁
          rw [← h1, ← h2]; simp only [i₀, i₁] at h; simp only [h])
        let arcLen := (i₁ + L.length - i₀) % L.length
        have harc_pos : 1 ≤ arcLen := by
          dsimp [arcLen]
          by_cases hlt : i₀ < i₁
          · have : (i₁ + L.length - i₀) % L.length = i₁ - i₀ := by
              calc (i₁ + L.length - i₀) % L.length = ((i₁ - i₀) + L.length) % L.length := by congr 1; omega
                _ = (i₁ - i₀) % L.length := Nat.add_mod_right _ _
                _ = i₁ - i₀ := Nat.mod_eq_of_lt (by omega)
            omega
          · have : (i₁ + L.length - i₀) % L.length = i₁ + L.length - i₀ := Nat.mod_eq_of_lt (by omega)
            omega
        have harc_lt : arcLen < L.length := Nat.mod_lt _ (by omega)
        have harc_end : (i₀ + arcLen) % L.length = i₁ := by
          dsimp [arcLen]
          by_cases hlt : i₀ < i₁
          · have : (i₁ + L.length - i₀) % L.length = i₁ - i₀ := by
              calc (i₁ + L.length - i₀) % L.length = ((i₁ - i₀) + L.length) % L.length := by congr 1; omega
                _ = (i₁ - i₀) % L.length := Nat.add_mod_right _ _
                _ = i₁ - i₀ := Nat.mod_eq_of_lt (by omega)
            rw [this, show i₀ + (i₁ - i₀) = i₁ by omega, Nat.mod_eq_of_lt hi₁]
          · have : (i₁ + L.length - i₀) % L.length = i₁ + L.length - i₀ := Nat.mod_eq_of_lt (by omega)
            rw [this, show i₀ + (i₁ + L.length - i₀) = i₁ + L.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi₁]
        let Arc : Finset ℕ := (Finset.range arcLen).image fun t => L[(i₀ + t) % L.length]'(Nat.mod_lt _ (by omega))
        have hArc_sub_L : ∀ v ∈ Arc, v ∈ L := fun v hv => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv; exact List.getElem_mem _
        have hs₀_Arc : s₀ ∈ Arc := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hi₀]; exact List.getElem_idxOf hi₀⟩
        have hs₁_not_Arc : s₁ ∉ Arc := by
          intro h
          obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp h
          rw [Finset.mem_range] at ht
          have hidx := (List.Nodup.getElem_inj_iff hLnd).mp (hEq.trans (List.getElem_idxOf hi₁).symm)
          change (i₀ + t) % L.length = i₁ at hidx
          rw [← harc_end] at hidx
          have hsh : ∀ x < L.length, (i₀ + x) % L.length = if i₀ + x < L.length then i₀ + x else i₀ + x - L.length :=
            fun x hx => by
              split_ifs with hlt'
              · exact Nat.mod_eq_of_lt hlt'
              · calc (i₀ + x) % L.length = ((i₀ + x - L.length) + L.length) % L.length := by congr 1; omega
                  _ = (i₀ + x - L.length) % L.length := Nat.add_mod_right _ _
                  _ = i₀ + x - L.length := Nat.mod_eq_of_lt (by omega)
          rw [hsh t (by omega), hsh arcLen harc_lt] at hidx
          split_ifs at hidx <;> omega
        have hArc_conn : Pkt.IsConnectedSet (Arc : Set ℕ) :=
          simple_cycle_arc_connected (by omega) hLnd (fun i => residualGraph_adj_iff.mpr
            ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem i.2)),
             Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)), hLadj i⟩)
            i₀ arcLen harc_pos (by omega)
        obtain ⟨NM_i0, hNMi0, hχi0, _, hadj_i0⟩ :=
          NM_pkt.contract_connectedSet hNM_pkt hχ_pkt hadj_pkt hs₀_Arc hArc_conn
        let NM_i := NM_i0.restrictLab (fun v => v ∈ B ∨ v = s₀ ∨ v = s₁)
        have hNMi : NM_i.IsValid := NM_i0.restrictLab_isValid hNMi0 _
        have hNMi_s0s1 : ∃ e : Fin NM_i.F, NM_i.lab e = some s₀ ∧ NM_i.lab (NM_i.t0 e) = some s₁ := by
          let lastIdx := (i₀ + (arcLen - 1)) % L.length
          let wLast := L[lastIdx]'(Nat.mod_lt _ (by omega))
          have hwLast_Arc : wLast ∈ Arc := Finset.mem_image.mpr ⟨arcLen - 1, Finset.mem_range.mpr (by omega), rfl⟩
          have hnext_eq : (lastIdx + 1) % L.length = i₁ := by
            dsimp [lastIdx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i₀ + (arcLen - 1) + 1 = i₀ + arcLen by omega]
            exact harc_end
          have hadj_ls : Pkt.adj.Adj wLast s₁ := by
            have h0 := hLadj ⟨lastIdx, Nat.mod_lt _ (by omega)⟩
            have hget : L[(lastIdx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = s₁ := by
              simp only [hnext_eq]; exact List.getElem_idxOf hi₁
            rw [hget] at h0
            exact residualGraph_adj_iff.mpr
              ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)),
               Finset.mem_union_right _ (List.mem_toFinset.mpr hs₁L), h0⟩
          obtain ⟨z, hz1, hz2⟩ := hadj_pkt wLast s₁ hadj_ls
          obtain ⟨z', hz'1, hz'2⟩ := hadj_i0 s₀ s₁ hs₀₁ (Or.inr rfl) (Or.inl hs₁_not_Arc)
            ⟨z, Or.inr ⟨rfl, wLast, hwLast_Arc, hz1⟩, Or.inl hz2⟩
          exact ⟨z', (NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz'1, Or.inr (Or.inl rfl)⟩,
            (NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz'2, Or.inr (Or.inr rfl)⟩⟩
        obtain ⟨ei, hei0, hei1⟩ := hNMi_s0s1
        obtain ⟨Mi, fi, hMi, hχMi, hMi_nodes, hMi_edges, hfi_len, hfi_simp, hfi0, hfi1, hfi2⟩ :=
          NM_i.subdivide_and_chord_triangle hNMi hχi0 hei0 hei1 hs₀₁
        -- 3. Paste `Mo` and `Mi` along their matching simple 3-faces `fo` and `fi`!
        have hL_eq : Mo.faceLength fo = Mi.faceLength fi := hfo_len.trans hfi_len.symm
        have hmatch : ∀ j : Fin (Mo.faceLength fo),
            Mo.lab (Mo.faceStep^[j.1] fo) = Mi.lab (Mi.faceStep^[j.1] fi) := by
          intro j; have hj3 : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by have := j.2; omega
          rcases hj3 with h0 | h1 | h2
          · rw [h0]; exact hfo0.trans hfi0.symm
          · rw [h1]; exact hfo1.trans hfi1.symm
          · rw [h2]; exact hfo2.trans hfi2.symm
        have hshared : ∀ v, Mo.IsNode v → Mi.IsNode v →
            ∃ j : Fin (Mo.faceLength fo), Mo.lab (Mo.faceStep^[j.1] fo) = some v := by
          intro v ⟨z1, hz1⟩ ⟨z2, hz2⟩
          obtain ⟨w1, hw1⟩ := hMo_nodes z1 v hz1
          obtain ⟨w2, hw2⟩ := hMi_nodes z2 v hz2
          have h1 := ((NodeMap.restrictLab_eq_some_iff (fun x => x < G.n ∧ x ∉ B)).mp hw1).2
          have h2 := ((NodeMap.restrictLab_eq_some_iff (fun x => x ∈ B ∨ x = s₀ ∨ x = s₁)).mp hw2).2
          rcases h2 with hvB | rfl | rfl
          · exact absurd hvB h1.2
          · exact ⟨⟨0, by omega⟩, hfo0⟩
          · exact ⟨⟨2, by omega⟩, hfo2⟩
        obtain ⟨hPval, hPχ, hPL, hPR⟩ :=
          Mo.pasteFace_props hMo hMi hL_eq hfo_simp hfi_simp hmatch hshared
        let P := Mo.pasteFace Mi fo fi hMo.1 hMi.1 hL_eq hfi_simp
        refine embedsIn_sphere_of_realizing_nodeMap hG hPval (by omega) fun u v huv => ?_
        have hne_uv : u ≠ v := G.adj.ne_of_adj huv
        obtain ⟨hu_lt, hv_lt⟩ := hadj_lt huv
        by_cases huB : u ∈ B
        · have hv_in : v ∈ B ∨ v = s₀ ∨ v = s₁ := by
            by_cases hvB : v ∈ B
            · exact Or.inl hvB
            · have hvS := hedge_B_out huB hvB huv
              rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hvS
              exact Or.inr hvS
          have huv_pkt : Pkt.adj.Adj u v := residualGraph_adj_iff.mpr
            ⟨Finset.mem_union_left _ huB,
             by rcases hv_in with h | rfl | rfl
                · exact Finset.mem_union_left _ h
                · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hs₀L)
                · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hs₁L), huv⟩
          obtain ⟨z0, hz0u, hz0v⟩ := hadj_pkt u v huv_pkt
          have hu_notArc : u ∉ Arc := fun h => Finset.disjoint_left.mp hB_comp.1 huB (List.mem_toFinset.mpr (hArc_sub_L u h))
          have hv_Arc_ok : v ∉ Arc ∨ v = s₀ := by
            rcases hv_in with h | rfl | rfl
            · exact Or.inl (fun ha => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (hArc_sub_L v ha)))
            · exact Or.inr rfl
            · exact Or.inl hs₁_not_Arc
          obtain ⟨z1, hz1u, hz1v⟩ := hadj_i0 u v hne_uv (Or.inl hu_notArc) hv_Arc_ok ⟨z0, Or.inl hz0u, Or.inl hz0v⟩
          obtain ⟨z2, hz2u, hz2v⟩ := hMi_edges z1
          obtain ⟨z3, hz3u, hz3v⟩ := hPR z2
          exact ⟨z3, hz3u.trans (hz2u.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1u, Or.inl huB⟩)),
            hz3v.trans (hz2v.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1v, hv_in⟩))⟩
        · by_cases hvB : v ∈ B
          · have hu_in : u = s₀ ∨ u = s₁ := by
              have huS := hedge_B_out hvB huB huv.symm
              rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at huS; exact huS
            have huv_pkt : Pkt.adj.Adj u v := residualGraph_adj_iff.mpr
              ⟨by rcases hu_in with rfl | rfl
                  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hs₀L)
                  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hs₁L),
               Finset.mem_union_left _ hvB, huv⟩
            obtain ⟨z0, hz0u, hz0v⟩ := hadj_pkt u v huv_pkt
            have hv_notArc : v ∉ Arc := fun h => Finset.disjoint_left.mp hB_comp.1 hvB (List.mem_toFinset.mpr (hArc_sub_L v h))
            have hu_Arc_ok : u ∉ Arc ∨ u = s₀ := by
              rcases hu_in with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl hs₁_not_Arc
            obtain ⟨z1, hz1u, hz1v⟩ := hadj_i0 u v hne_uv hu_Arc_ok (Or.inl hv_notArc) ⟨z0, Or.inl hz0u, Or.inl hz0v⟩
            obtain ⟨z2, hz2u, hz2v⟩ := hMi_edges z1
            obtain ⟨z3, hz3u, hz3v⟩ := hPR z2
            exact ⟨z3, hz3u.trans (hz2u.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1u, Or.inr hu_in⟩)),
              hz3v.trans (hz2v.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1v, Or.inl hvB⟩))⟩
          · -- Both `u, v ∉ B`: edge of `G_noA`!
            have huv_noA : G_noA.adj.Adj u v := residualGraph_adj_iff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, fun ha => huB (hAB ha)⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, fun ha => hvB (hAB ha)⟩, huv⟩
            obtain ⟨z0, hz0u, hz0v⟩ := hadj_noA u v huv_noA
            have hu_ok : u ∉ K_out ∨ u = s₀ := by
              by_cases hus : u = s₀
              · exact Or.inr hus
              · exact Or.inl fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2
                  · exact hus h1
                  · exact huB (Finset.mem_sdiff.mp h2).1
            have hv_ok : v ∉ K_out ∨ v = s₀ := by
              by_cases hvs : v = s₀
              · exact Or.inr hvs
              · exact Or.inl fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2
                  · exact hvs h1
                  · exact hvB (Finset.mem_sdiff.mp h2).1
            obtain ⟨z1, hz1u, hz1v⟩ := hadj_o0 u v hne_uv hu_ok hv_ok ⟨z0, Or.inl hz0u, Or.inl hz0v⟩
            obtain ⟨z2, hz2u, hz2v⟩ := hMo_edges z1
            obtain ⟨z3, hz3u, hz3v⟩ := hPL z2
            exact ⟨z3, hz3u.trans (hz2u.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1u, hu_lt, huB⟩)),
              hz3v.trans (hz2v.trans ((NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1v, hv_lt, hvB⟩))⟩
      · -- Case `k ≥ 3`!
        have hk3 : 3 ≤ S_att.card := by omega
        let C_att : List ℕ := L.filter fun v => decide (v ∈ S_att)
        have hCatt_nd : C_att.Nodup := hLnd.filter _
        have hCatt_mem : ∀ v, v ∈ C_att ↔ v ∈ S_att := fun v => by
          simp only [C_att, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hS_sub_L v h, h⟩⟩
        have hCatt_len : C_att.length = S_att.card := by
          have hEq : C_att.toFinset = S_att := by ext v; rw [List.mem_toFinset, hCatt_mem]
          rw [← List.toFinset_card_of_nodup hCatt_nd, hEq]
        let k := S_att.card
        -- Index of `C_att[i]` in `L`: strictly increasing!
        have hCatt_idx_lt : ∀ i : Fin C_att.length, L.idxOf C_att[i] < L.length := fun i =>
          List.idxOf_lt_length_iff.mpr (hS_sub_L _ ((hCatt_mem _).mp (List.getElem_mem i.2)))
        have hCatt_idx_strict : ∀ i j : Fin C_att.length, i.1 < j.1 →
            L.idxOf C_att[i] < L.idxOf C_att[j] := by
          -- Induction on `L` showing `filter` preserves order of `idxOf` on a `Nodup` list!
          suffices hfilt : ∀ (xs : List ℕ) (p : ℕ → Bool), xs.Nodup →
              ∀ (i j : ℕ) (hi : i < (xs.filter p).length) (hj : j < (xs.filter p).length),
                i < j → xs.idxOf (xs.filter p)[i] < xs.idxOf (xs.filter p)[j] by
            intro i j hij; exact hfilt L (fun v => decide (v ∈ S_att)) hLnd i.1 j.1 i.2 j.2 hij
          intro xs p hnd
          induction xs with
          | nil => intro i j hi; simp at hi
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd
            intro i j hi hj hij
            by_cases hpa : p a = true
            · simp only [List.filter_cons_of_pos hpa] at hi hj ⊢
              cases i with
              | zero =>
                cases j with
                | zero => omega
                | succ j =>
                  have hne : (rest.filter p)[j]'(by simpa using hj) ≠ a := fun h =>
                    hnd.1 ((List.mem_filter.mp (h ▸ List.getElem_mem (by simpa using hj))).1)
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.idxOf_cons_self,
                    List.idxOf_cons_ne _ hne.symm]
                  omega
              | succ i =>
                cases j with
                | zero => omega
                | succ j =>
                  have hne_i : (rest.filter p)[i]'(by simpa using hi) ≠ a := fun h =>
                    hnd.1 ((List.mem_filter.mp (h ▸ List.getElem_mem (by simpa using hi))).1)
                  have hne_j : (rest.filter p)[j]'(by simpa using hj) ≠ a := fun h =>
                    hnd.1 ((List.mem_filter.mp (h ▸ List.getElem_mem (by simpa using hj))).1)
                  simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne_i.symm,
                    List.idxOf_cons_ne _ hne_j.symm]
                  have := ih hnd.2 i j (by simpa using hi) (by simpa using hj) (by omega)
                  omega
            · simp only [List.filter_cons_of_neg (Bool.eq_false_iff.mp (Bool.not_eq_true _ |>.mp hpa))] at hi hj ⊢
              have hne_i : (rest.filter p)[i]'hi ≠ a := fun h =>
                hnd.1 ((List.mem_filter.mp (h ▸ List.getElem_mem hi)).1)
              have hne_j : (rest.filter p)[j]'hj ≠ a := fun h =>
                hnd.1 ((List.mem_filter.mp (h ▸ List.getElem_mem hj)).1)
              simp only [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm]
              have := ih hnd.2 i j hi hj hij
              omega
        have hCatt3 : 3 ≤ C_att.length := by omega
        -- Define the `k` half-open `L`-arcs `Arc i` from `C_att[i]` to just before `C_att[(i+1)%k]`.
        let idxC (i : Fin C_att.length) : ℕ := L.idxOf C_att[i]
        have hidxC_lt : ∀ i : Fin C_att.length, idxC i < L.length := hCatt_idx_lt
        have hidxC_strict : ∀ i j : Fin C_att.length, i.1 < j.1 → idxC i < idxC j := hCatt_idx_strict
        let arcLenC (i : Fin C_att.length) : ℕ :=
          (idxC ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩ + L.length - idxC i) % L.length
        have harcLenC_eq : ∀ i : Fin C_att.length,
            arcLenC i = if hlt : i.1 + 1 < C_att.length then
                idxC ⟨i.1 + 1, hlt⟩ - idxC i
              else idxC ⟨0, by omega⟩ + L.length - idxC i := by
          intro i
          dsimp [arcLenC]
          split_ifs with hlt
          · have hmod : (i.1 + 1) % C_att.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
            have hlt_idx := hidxC_strict i ⟨i.1 + 1, hlt⟩ (by simp)
            have hi2 := hidxC_lt ⟨i.1 + 1, hlt⟩
            have hEq : idxC ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩ = idxC ⟨i.1 + 1, hlt⟩ := by
              congr 1; exact Fin.ext hmod
            rw [hEq]
            calc (idxC ⟨i.1 + 1, hlt⟩ + L.length - idxC i) % L.length
                = ((idxC ⟨i.1 + 1, hlt⟩ - idxC i) + L.length) % L.length := by congr 1; omega
              _ = (idxC ⟨i.1 + 1, hlt⟩ - idxC i) % L.length := Nat.add_mod_right _ _
              _ = idxC ⟨i.1 + 1, hlt⟩ - idxC i := Nat.mod_eq_of_lt (by omega)
          · have hmod : (i.1 + 1) % C_att.length = 0 := by rw [show i.1 + 1 = C_att.length by omega, Nat.mod_self]
            have hlt_idx := hidxC_strict ⟨0, by omega⟩ i (by change (0 : ℕ) < i.1; omega)
            have hi_lt := hidxC_lt i
            have hEq : idxC ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩ = idxC ⟨0, by omega⟩ := by
              congr 1; exact Fin.ext hmod
            rw [hEq]
            exact Nat.mod_eq_of_lt (by omega)
        have harcLenC_bounds : ∀ i : Fin C_att.length, 1 ≤ arcLenC i ∧ arcLenC i < L.length := by
          intro i; rw [harcLenC_eq i]; split_ifs with hlt
          · have h1 := hidxC_strict i ⟨i.1 + 1, hlt⟩ (by simp)
            have h2 := hidxC_lt ⟨i.1 + 1, hlt⟩; omega
          · have h1 := hidxC_strict ⟨0, by omega⟩ i (by change (0 : ℕ) < i.1; omega)
            have h2 := hidxC_lt i; omega
        have harcLenC_end : ∀ i : Fin C_att.length,
            (idxC i + arcLenC i) % L.length = idxC ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩ := by
          intro i; rw [harcLenC_eq i]; split_ifs with hlt
          · have hmod : (i.1 + 1) % C_att.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
            have h1 := hidxC_strict i ⟨i.1 + 1, hlt⟩ (by simp)
            have h2 := hidxC_lt ⟨i.1 + 1, hlt⟩
            have hEq : idxC ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩ = idxC ⟨i.1 + 1, hlt⟩ := by
              congr 1; exact Fin.ext hmod
            rw [hEq, show idxC i + (idxC ⟨i.1 + 1, hlt⟩ - idxC i) = idxC ⟨i.1 + 1, hlt⟩ by omega,
                Nat.mod_eq_of_lt h2]
          · have hmod : (i.1 + 1) % C_att.length = 0 := by rw [show i.1 + 1 = C_att.length by omega, Nat.mod_self]
            have h1 := hidxC_strict ⟨0, by omega⟩ i (by change (0 : ℕ) < i.1; omega)
            have h2 := hidxC_lt ⟨0, by omega⟩
            have hi_lt := hidxC_lt i
            have hEq : idxC ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩ = idxC ⟨0, by omega⟩ := by
              congr 1; exact Fin.ext hmod
            rw [hEq, show idxC i + (idxC ⟨0, by omega⟩ + L.length - idxC i) = idxC ⟨0, by omega⟩ + L.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        let ArcC (i : Fin C_att.length) : Finset ℕ :=
          (Finset.range (arcLenC i)).image fun t => L[(idxC i + t) % L.length]'(Nat.mod_lt _ (by omega))
        have hArcC_mem_L : ∀ i v, v ∈ ArcC i → v ∈ L := fun i v hv => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv; exact List.getElem_mem _
        have hArcC_head : ∀ i : Fin C_att.length, C_att[i] ∈ ArcC i := fun i =>
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by have := (harcLenC_bounds i).1; omega), by
            have hidx_eq : (idxC i + 0) % L.length = L.idxOf C_att[i] := by
              dsimp [idxC]; exact Nat.mod_eq_of_lt (hCatt_idx_lt i)
            simp only [hidx_eq]
            exact List.getElem_idxOf (hCatt_idx_lt i)⟩
        have hArcC_pos_iff : ∀ (i : Fin C_att.length) (x : ℕ) (hx : x < L.length),
            L[x]'hx ∈ ArcC i ↔
              if h : i.1 + 1 < C_att.length then idxC i ≤ x ∧ x < idxC ⟨i.1 + 1, h⟩
              else idxC i ≤ x ∨ x < idxC ⟨0, by omega⟩ := by
          intro i x hx
          simp only [ArcC, Finset.mem_image, Finset.mem_range]
          rw [harcLenC_eq i]
          split_ifs with hlt
          · have h1 := hidxC_strict i ⟨i.1 + 1, hlt⟩ (by simp)
            have h2 := hidxC_lt ⟨i.1 + 1, hlt⟩
            constructor
            · rintro ⟨t, ht, hEq⟩
              have hidx := (List.Nodup.getElem_inj_iff hLnd).mp hEq
              rw [Nat.mod_eq_of_lt (by omega : idxC i + t < L.length)] at hidx; omega
            · rintro ⟨hge, hlt'⟩
              refine ⟨x - idxC i, by omega, ?_⟩
              congr 1; rw [show idxC i + (x - idxC i) = x by omega, Nat.mod_eq_of_lt hx]
          · have h1 := hidxC_strict ⟨0, by omega⟩ i (by change (0 : ℕ) < i.1; omega)
            have h2 := hidxC_lt i
            constructor
            · rintro ⟨t, ht, hEq⟩
              have hidx := (List.Nodup.getElem_inj_iff hLnd).mp hEq
              by_cases hwrap : idxC i + t < L.length
              · rw [Nat.mod_eq_of_lt hwrap] at hidx; left; omega
              · have hm : (idxC i + t) % L.length = idxC i + t - L.length := by
                  calc (idxC i + t) % L.length = ((idxC i + t - L.length) + L.length) % L.length := by congr 1; omega
                    _ = (idxC i + t - L.length) % L.length := Nat.add_mod_right _ _
                    _ = idxC i + t - L.length := Nat.mod_eq_of_lt (by omega)
                rw [hm] at hidx; right; omega
            · rintro (hge | hlt')
              · refine ⟨x - idxC i, by omega, ?_⟩
                congr 1; rw [show idxC i + (x - idxC i) = x by omega, Nat.mod_eq_of_lt hx]
              · refine ⟨x + L.length - idxC i, by omega, ?_⟩
                congr 1
                rw [show idxC i + (x + L.length - idxC i) = x + L.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have hArcC_disj : ∀ i j : Fin C_att.length, i ≠ j → Disjoint (ArcC i) (ArcC j) := by
          intro i j hij
          rw [Finset.disjoint_left]
          intro v hvi hvj
          have hvL := hArcC_mem_L i v hvi
          obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hvL
          rw [hArcC_pos_iff i x hx] at hvi
          rw [hArcC_pos_iff j x hx] at hvj
          split_ifs at hvi with hi <;> split_ifs at hvj with hj
          · by_cases hlt : i.1 < j.1
            · have hle : idxC ⟨i.1 + 1, hi⟩ ≤ idxC j := by
                by_cases heq : i.1 + 1 = j.1
                · exact le_of_eq (congrArg idxC (Fin.ext heq))
                · exact le_of_lt (hidxC_strict ⟨i.1 + 1, hi⟩ j (by change i.1 + 1 < j.1; omega))
              omega
            · have hle : idxC ⟨j.1 + 1, hj⟩ ≤ idxC i := by
                by_cases heq : j.1 + 1 = i.1
                · exact le_of_eq (congrArg idxC (Fin.ext heq))
                · exact le_of_lt (hidxC_strict ⟨j.1 + 1, hj⟩ i (by change j.1 + 1 < i.1; omega))
              omega
          · have h1 : idxC ⟨0, by omega⟩ ≤ idxC i := by
              by_cases hi0 : i.1 = 0
              · exact le_of_eq (congrArg idxC (Fin.ext hi0.symm))
              · exact le_of_lt (hidxC_strict ⟨0, by omega⟩ i (by change (0 : ℕ) < i.1; omega))
            have h2 : idxC ⟨i.1 + 1, hi⟩ ≤ idxC j := by
              have hj_last : j.1 = C_att.length - 1 := by omega
              by_cases heq : i.1 + 1 = j.1
              · exact le_of_eq (congrArg idxC (Fin.ext heq))
              · exact le_of_lt (hidxC_strict ⟨i.1 + 1, hi⟩ j (by change i.1 + 1 < j.1; omega))
            omega
          · have h1 : idxC ⟨0, by omega⟩ ≤ idxC j := by
              by_cases hj0 : j.1 = 0
              · exact le_of_eq (congrArg idxC (Fin.ext hj0.symm))
              · exact le_of_lt (hidxC_strict ⟨0, by omega⟩ j (by change (0 : ℕ) < j.1; omega))
            have h2 : idxC ⟨j.1 + 1, hj⟩ ≤ idxC i := by
              have hi_last : i.1 = C_att.length - 1 := by omega
              by_cases heq : j.1 + 1 = i.1
              · exact le_of_eq (congrArg idxC (Fin.ext heq))
              · exact le_of_lt (hidxC_strict ⟨j.1 + 1, hj⟩ i (by change j.1 + 1 < i.1; omega))
            omega
          · exact hij (Fin.ext (by omega))
        -- Part A (`NM_in`): Contract all `k` arcs `ArcC 0, …, ArcC (k-1)` in `NM_pkt` to get `NM_in0`,
        -- then peel to the `B`-side of the `C_att`-cycle!
        obtain ⟨NM_pkt, hNM_pkt, hχ_pkt, _, hadj_pkt⟩ := (embedsIn_sphere_iff_adj_nodeMap hPkt_val).mp hPkt_plan
        have hArcC_conn : ∀ i : Fin C_att.length, Pkt.IsConnectedSet (ArcC i : Set ℕ) := fun i =>
          simple_cycle_arc_connected (by omega) hLnd (fun j => residualGraph_adj_iff.mpr
            ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem j.2)),
             Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)), hLadj j⟩)
            (idxC i) (arcLenC i) (harcLenC_bounds i).1 (le_of_lt (harcLenC_bounds i).2)
        have hcontract_arcs : ∀ m ≤ C_att.length,
            ∃ NM : NodeMap, NM.IsValid ∧ NM.eulerChar = 2 ∧
              (∀ u v, u ≠ v →
                (∀ i : Fin C_att.length, i.1 < m → u ∈ ArcC i → u = C_att[i]) →
                (∀ i : Fin C_att.length, i.1 < m → v ∈ ArcC i → v = C_att[i]) →
                (∃ a b, Pkt.adj.Adj a b ∧
                  (a = u ∨ ∃ i : Fin C_att.length, i.1 < m ∧ u = C_att[i] ∧ a ∈ ArcC i) ∧
                  (b = v ∨ ∃ i : Fin C_att.length, i.1 < m ∧ v = C_att[i] ∧ b ∈ ArcC i)) →
                ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v) := by
          intro m
          induction m with
          | zero =>
            intro _
            refine ⟨NM_pkt, hNM_pkt, hχ_pkt, fun u v _ _ _ ⟨a, b, hab, ha, hb⟩ => ?_⟩
            rcases ha with rfl | ⟨_, hi, _⟩; swap; omega
            rcases hb with rfl | ⟨_, hi, _⟩; swap; omega
            exact hadj_pkt a b hab
          | succ m ih =>
            intro hm
            obtain ⟨NMm, hNMm, hχm, hadjm⟩ := ih (by omega)
            let im : Fin C_att.length := ⟨m, by omega⟩
            have hArcm_adj : ∀ a b, (residualGraph Pkt (ArcC im)).adj.Adj a b →
                ∃ z : Fin NMm.F, NMm.lab z = some a ∧ NMm.lab (NMm.t0 z) = some b := by
              intro a b hab
              obtain ⟨ha, hb, habP⟩ := residualGraph_adj_iff.mp hab
              exact hadjm a b (Pkt.adj.ne_of_adj habP)
                (fun i hi hia => absurd hia (Finset.disjoint_left.mp (hArcC_disj im i (fun h => by have := congrArg Fin.val h; dsimp [im] at this; omega)) ha))
                (fun i hi hib => absurd hib (Finset.disjoint_left.mp (hArcC_disj im i (fun h => by have := congrArg Fin.val h; dsimp [im] at this; omega)) hb))
                ⟨a, b, habP, Or.inl rfl, Or.inl rfl⟩
            have hArcm_conn_res : (residualGraph Pkt (ArcC im)).IsConnectedSet (ArcC im : Set ℕ) := by
              have hc := hArcC_conn im
              refine { nonempty := hc.nonempty, preconnected := fun x y => ?_ }
              obtain ⟨p⟩ := hc.preconnected x y
              let hom : (Pkt.adj.induce (ArcC im : Set ℕ)) →g ((residualGraph Pkt (ArcC im)).adj.induce (ArcC im : Set ℕ)) :=
                { toFun := id, map_rel' := fun {r t} hrt => residualGraph_adj_iff.mpr ⟨r.2, t.2, hrt⟩ }
              exact ⟨p.map hom⟩
            obtain ⟨NM', hNM', hχ', _, hadj'⟩ :=
              NMm.contract_connectedSet hNMm hχm hArcm_adj (hArcC_head im) hArcm_conn_res
            refine ⟨NM', hNM', hχ', fun u v huv hu hv ⟨a, b, hab, ha, hb⟩ => ?_⟩
            have hu_ok : u ∉ ArcC im ∨ u = C_att[im] := by
              by_cases hum : u ∈ ArcC im; exact Or.inr (hu im (by simp [im]) hum); exact Or.inl hum
            have hv_ok : v ∉ ArcC im ∨ v = C_att[im] := by
              by_cases hvm : v ∈ ArcC im; exact Or.inr (hv im (by simp [im]) hvm); exact Or.inl hvm
            -- Choose pre-contraction endpoints `u₁, v₁` in `NMm`!
            have hu1_ex : ∃ u₁, (u₁ = u ∨ (u = C_att[im] ∧ u₁ ∈ ArcC im)) ∧
                (∀ i : Fin C_att.length, i.1 < m → u₁ ∈ ArcC i → u₁ = C_att[i]) ∧
                (a = u₁ ∨ ∃ i : Fin C_att.length, i.1 < m ∧ u₁ = C_att[i] ∧ a ∈ ArcC i) := by
              rcases ha with rfl | ⟨i, hi, hu_eq, hai⟩
              · exact ⟨a, Or.inl rfl, fun i hi' hai' => hu i (by omega) hai', Or.inl rfl⟩
              · by_cases him : i.1 = m
                · have hieq : i = im := Fin.ext him
                  subst hieq
                  exact ⟨a, Or.inr ⟨hu_eq, hai⟩, fun j hj haj =>
                    absurd haj (Finset.disjoint_left.mp (hArcC_disj im j (fun h => by have := congrArg Fin.val h; dsimp [im] at this; omega)) hai),
                    Or.inl rfl⟩
                · exact ⟨u, Or.inl rfl, fun j hj huj => hu j (by omega) huj, Or.inr ⟨i, by omega, hu_eq, hai⟩⟩
            have hv1_ex : ∃ v₁, (v₁ = v ∨ (v = C_att[im] ∧ v₁ ∈ ArcC im)) ∧
                (∀ i : Fin C_att.length, i.1 < m → v₁ ∈ ArcC i → v₁ = C_att[i]) ∧
                (b = v₁ ∨ ∃ i : Fin C_att.length, i.1 < m ∧ v₁ = C_att[i] ∧ b ∈ ArcC i) := by
              rcases hb with rfl | ⟨i, hi, hv_eq, hbi⟩
              · exact ⟨b, Or.inl rfl, fun i hi' hbi' => hv i (by omega) hbi', Or.inl rfl⟩
              · by_cases him : i.1 = m
                · have hieq : i = im := Fin.ext him
                  subst hieq
                  exact ⟨b, Or.inr ⟨hv_eq, hbi⟩, fun j hj hbj =>
                    absurd hbj (Finset.disjoint_left.mp (hArcC_disj im j (fun h => by have := congrArg Fin.val h; dsimp [im] at this; omega)) hbi),
                    Or.inl rfl⟩
                · exact ⟨v, Or.inl rfl, fun j hj hvj => hv j (by omega) hvj, Or.inr ⟨i, by omega, hv_eq, hbi⟩⟩
            obtain ⟨u₁, hu1_rel, hu1_cond, ha1⟩ := hu1_ex
            obtain ⟨v₁, hv1_rel, hv1_cond, hb1⟩ := hv1_ex
            have hu1v1 : u₁ ≠ v₁ := by
              intro hEq; subst hEq
              rcases hu1_rel with rfl | ⟨rfl, hu1m⟩ <;> rcases hv1_rel with h | ⟨rfl, hv1m⟩
              · exact huv h
              · rcases hu_ok with h1 | h2
                · exact h1 hv1m
                · exact huv h2
              · subst h
                rcases hv_ok with h1 | h2
                · exact h1 hu1m
                · exact huv h2.symm
              · exact huv rfl
            obtain ⟨zm, hzm1, hzm2⟩ := hadjm u₁ v₁ hu1v1 hu1_cond hv1_cond ⟨a, b, hab, ha1, hb1⟩
            exact hadj' u v huv hu_ok hv_ok ⟨zm,
              by rcases hu1_rel with rfl | ⟨rfl, h⟩; exact Or.inl hzm1; exact Or.inr ⟨rfl, u₁, h, hzm1⟩,
              by rcases hv1_rel with rfl | ⟨rfl, h⟩; exact Or.inl hzm2; exact Or.inr ⟨rfl, v₁, h, hzm2⟩⟩
        obtain ⟨NM_in0, hNM_in0, hχ_in0, hadj_in0⟩ := hcontract_arcs C_att.length le_rfl
        -- `NM_in0` realizes all `B`-incident edges of `G` and all cycle edges of `C_att`!
        have hNM_in0_B : ∀ u v, (u ∈ B ∨ v ∈ B) → G.adj.Adj u v →
            ∃ z : Fin NM_in0.F, NM_in0.lab z = some u ∧ NM_in0.lab (NM_in0.t0 z) = some v := by
          intro u v hBuv huv
          have hne_uv := G.adj.ne_of_adj huv
          have hu_in : u ∈ B ∪ L.toFinset := by
            rcases hBuv with huB | hvB
            · exact Finset.mem_union_left _ huB
            · by_cases huB : u ∈ B
              · exact Finset.mem_union_left _ huB
              · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hS_sub_L u (hedge_B_out hvB huB huv.symm)))
          have hv_in : v ∈ B ∪ L.toFinset := by
            rcases hBuv with huB | hvB
            · by_cases hvB : v ∈ B
              · exact Finset.mem_union_left _ hvB
              · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hS_sub_L v (hedge_B_out huB hvB huv)))
            · exact Finset.mem_union_left _ hvB
          have hu_cond : ∀ i : Fin C_att.length, i.1 < C_att.length → u ∈ ArcC i → u = C_att[i] := by
            intro i _ hui
            have hu_notB : u ∉ B := fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (hArcC_mem_L i u hui))
            have hvB : v ∈ B := hBuv.resolve_left hu_notB
            have huC : u ∈ C_att := (hCatt_mem u).mpr (hedge_B_out hvB hu_notB huv.symm)
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huC
            by_contra hne
            have hne_fin : i ≠ ⟨j, hj⟩ := fun h => hne (by rw [h]; rfl)
            exact Finset.disjoint_left.mp (hArcC_disj i ⟨j, hj⟩ hne_fin) hui (hArcC_head ⟨j, hj⟩)
          have hv_cond : ∀ i : Fin C_att.length, i.1 < C_att.length → v ∈ ArcC i → v = C_att[i] := by
            intro i _ hvi
            have hv_notB : v ∉ B := fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (hArcC_mem_L i v hvi))
            have huB : u ∈ B := hBuv.resolve_right hv_notB
            have hvC : v ∈ C_att := (hCatt_mem v).mpr (hedge_B_out huB hv_notB huv)
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvC
            by_contra hne
            have hne_fin : i ≠ ⟨j, hj⟩ := fun h => hne (by rw [h]; rfl)
            exact Finset.disjoint_left.mp (hArcC_disj i ⟨j, hj⟩ hne_fin) hvi (hArcC_head ⟨j, hj⟩)
          exact hadj_in0 u v hne_uv hu_cond hv_cond
            ⟨u, v, residualGraph_adj_iff.mpr ⟨hu_in, hv_in, huv⟩, Or.inl rfl, Or.inl rfl⟩
        have hNM_in0_cyc : ∀ i : Fin C_att.length,
            ∃ z : Fin NM_in0.F, NM_in0.lab z = some C_att[i] ∧
              NM_in0.lab (NM_in0.t0 z) = some (C_att[(i.1 + 1) % C_att.length]'(Nat.mod_lt _ (Fin.pos i))) := by
          intro i
          let inext : Fin C_att.length := ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩
          have hne_fin : i ≠ inext := by
            intro h; have := congrArg Fin.val h; dsimp [inext] at this
            by_cases hlt : i.1 + 1 < C_att.length
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [show i.1 + 1 = C_att.length by omega, Nat.mod_self] at this; omega
          have hne_v : C_att[i] ≠ C_att[inext] := fun h => hne_fin (Fin.ext ((List.Nodup.getElem_inj_iff hCatt_nd).mp h))
          let lastIdx := (idxC i + (arcLenC i - 1)) % L.length
          let wLast := L[lastIdx]'(Nat.mod_lt _ (by omega))
          have hwLast_Arc : wLast ∈ ArcC i :=
            Finset.mem_image.mpr ⟨arcLenC i - 1, Finset.mem_range.mpr (by have := (harcLenC_bounds i).1; omega), rfl⟩
          have hnext_eq : (lastIdx + 1) % L.length = idxC inext := by
            dsimp [lastIdx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show idxC i + (arcLenC i - 1) + 1 = idxC i + arcLenC i by have := (harcLenC_bounds i).1; omega]
            exact harcLenC_end i
          have hadj_ls : Pkt.adj.Adj wLast C_att[inext] := by
            have h0 := hLadj ⟨lastIdx, Nat.mod_lt _ (by omega)⟩
            have hget : L[(lastIdx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = C_att[inext] := by
              simp only [hnext_eq]; exact List.getElem_idxOf (hCatt_idx_lt inext)
            rw [hget] at h0
            exact residualGraph_adj_iff.mpr
              ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)),
               Finset.mem_union_right _ (List.mem_toFinset.mpr (hS_sub_L _ ((hCatt_mem _).mp (List.getElem_mem inext.2)))), h0⟩
          refine hadj_in0 C_att[i] C_att[inext] hne_v
            (fun j _ hmem => by
              by_contra hne; have hne' : j ≠ i := fun h => hne (by rw [h])
              exact Finset.disjoint_left.mp (hArcC_disj j i hne') hmem (hArcC_head i))
            (fun j _ hmem => by
              by_contra hne; have hne' : j ≠ inext := fun h => hne (by rw [h])
              exact Finset.disjoint_left.mp (hArcC_disj j inext hne') hmem (hArcC_head inext))
            ⟨wLast, C_att[inext], hadj_ls, Or.inr ⟨i, i.2, rfl, hwLast_Arc⟩, Or.inl rfl⟩
        -- Build flag-cycle `C_in` in `NM_in0` tracing `C_att` and peel to the `B`-side!
        let C_in : List (Fin NM_in0.F) := List.ofFn fun i : Fin C_att.length => (hNM_in0_cyc i).choose
        have hCin_len : C_in.length = C_att.length := List.length_ofFn
        have hCin_lab : ∀ i : Fin C_att.length, NM_in0.lab (C_in[i.1]'(by omega)) = some C_att[i] ∧
            NM_in0.lab (NM_in0.t0 (C_in[i.1]'(by omega))) = some (C_att[(i.1 + 1) % C_att.length]'(Nat.mod_lt _ (Fin.pos i))) :=
          fun i => by simp only [C_in, List.getElem_ofFn]; exact (hNM_in0_cyc i).choose_spec
        have hCin_cyc : NM_in0.IsCycle C_in := by
          refine ⟨by omega, ?_, ?_, ?_⟩
          · intro i j hij hsv
            have hl := clr_lab_sv hNM_in0 hsv
            simp only [Fin.getElem_fin] at hl
            rw [(hCin_lab ⟨i.1, by omega⟩).1, (hCin_lab ⟨j.1, by omega⟩).1] at hl
            exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hCatt_nd).mp (Option.some.inj hl)))
          · intro i j hij hse
            have h1 := hCin_lab ⟨i.1, by omega⟩
            have h2 := hCin_lab ⟨j.1, by omega⟩
            simp only [Fin.getElem_fin] at hse
            have h4 : (C_att[i.1]'(by omega) = C_att[j.1]'(by omega) ∧
                        C_att[(i.1 + 1) % C_att.length]'(Nat.mod_lt _ (by omega)) = C_att[(j.1 + 1) % C_att.length]'(Nat.mod_lt _ (by omega))) ∨
                      (C_att[i.1]'(by omega) = C_att[(j.1 + 1) % C_att.length]'(Nat.mod_lt _ (by omega)) ∧
                        C_att[(i.1 + 1) % C_att.length]'(Nat.mod_lt _ (by omega)) = C_att[j.1]'(by omega)) := by
              rcases (NM_in0.sameEdge_iff hNM_in0.1).mp hse with h | h | h | h
              · rw [h] at h2
                exact Or.inl ⟨Option.some.inj (h1.1.symm.trans h2.1), Option.some.inj (h1.2.symm.trans h2.2)⟩
              · rw [h, hNM_in0.1.t0_t0] at h2
                exact Or.inr ⟨Option.some.inj (h1.1.symm.trans h2.2), Option.some.inj (h1.2.symm.trans h2.1)⟩
              · rw [h, hNM_in0.1.t0_t2, (hNM_in0.2.1 _).2, (hNM_in0.2.1 _).2] at h2
                exact Or.inl ⟨Option.some.inj (h1.1.symm.trans h2.1), Option.some.inj (h1.2.symm.trans h2.2)⟩
              · rw [h, hNM_in0.1.t0_t0, hNM_in0.1.t0_t2, (hNM_in0.2.1 _).2, (hNM_in0.2.1 _).2] at h2
                exact Or.inr ⟨Option.some.inj (h1.1.symm.trans h2.2), Option.some.inj (h1.2.symm.trans h2.1)⟩
            rcases h4 with ⟨he1, _⟩ | ⟨he1, he2⟩
            · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hCatt_nd).mp he1))
            · have hi_eq := (List.Nodup.getElem_inj_iff hCatt_nd).mp he1
              have hj_eq := (List.Nodup.getElem_inj_iff hCatt_nd).mp he2
              have hi_lt : i.1 < C_att.length := by omega
              have hj_lt : j.1 < C_att.length := by omega
              have hsh : ∀ x < C_att.length, (x + 1) % C_att.length = if x + 1 < C_att.length then x + 1 else 0 := fun x hx => by
                split_ifs with hlt; exact Nat.mod_eq_of_lt hlt; rw [show x + 1 = C_att.length by omega, Nat.mod_self]
              rw [hsh j.1 hj_lt] at hi_eq; rw [hsh i.1 hi_lt] at hj_eq
              split_ifs at hi_eq hj_eq <;> omega
          · intro i
            simp only [hCin_len]
            exact hNM_in0.2.2 _ _ _ (hCin_lab ⟨i.1, by omega⟩).2 (hCin_lab ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (by omega)⟩).1
        -- Pick a reference flag `f_B` at some `b_ref ∈ B`! All flags at `B` lie in `SameFaceSide C_in f_B`!
        obtain ⟨b_ref, hb_ref, hsb_ref⟩ := hS_nbr_Bkeep C_att[0] ((hCatt_mem _).mp (List.getElem_mem (by omega)))
        have hb_ref_B : b_ref ∈ B := (Finset.mem_sdiff.mp hb_ref).1
        obtain ⟨f_B, hf_B, _⟩ := hNM_in0_B b_ref C_att[0] (Or.inl hb_ref_B) hsb_ref
        have hnot_onCin_of_B : ∀ z : Fin NM_in0.F, ∀ b ∈ B, NM_in0.lab z = some b → ¬ NM_in0.OnCycle C_in z := by
          intro z b hbB hzb ⟨c, hc, hse⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have h1 := hCin_lab ⟨i, by omega⟩
          have hbC : b ∈ C_att := by
            rcases (NM_in0.sameEdge_iff hNM_in0.1).mp hse with h | h | h | h
            · rw [h, h1.1] at hzb; rw [← Option.some.inj hzb]; exact List.getElem_mem (by omega)
            · rw [h, h1.2] at hzb; rw [← Option.some.inj hzb]; exact List.getElem_mem _
            · rw [h, (hNM_in0.2.1 _).2, h1.1] at hzb; rw [← Option.some.inj hzb]; exact List.getElem_mem (by omega)
            · rw [h, hNM_in0.1.t0_t2, (hNM_in0.2.1 _).2, h1.2] at hzb; rw [← Option.some.inj hzb]; exact List.getElem_mem _
          exact hS_not_B b ((hCatt_mem b).mp hbC) hbB
        have hB_sameSide : ∀ z : Fin NM_in0.F, ∀ b ∈ B, NM_in0.lab z = some b →
            NM_in0.SameFaceSide C_in f_B z := by
          -- Step 1: Any two flags at the same `b ∈ B` are in the same `SameFaceSide C_in` (since `vStep` at `b` never hits `OnCycle C_in`).
          have hsame_v : ∀ b ∈ B, ∀ z₁ z₂ : Fin NM_in0.F, NM_in0.lab z₁ = some b → NM_in0.lab z₂ = some b →
              NM_in0.SameFaceSide C_in z₁ z₂ := by
            intro b hbB z₁ z₂ h1 h2
            have hv := Map.sameVertex_iff_eqvGen.mp (hNM_in0.2.2 z₁ z₂ b h1 h2)
            have hwalk : ∀ {p q : Fin NM_in0.F}, Relation.EqvGen NM_in0.vStep p q →
                NM_in0.lab p = some b → NM_in0.SameFaceSide C_in p q := by
              intro p q hpq
              induction hpq with
              | refl _ => intro _; exact Relation.EqvGen.refl _
              | symm p q hpq ih =>
                intro hq
                have hp : NM_in0.lab p = some b := (clr_lab_sv hNM_in0 (Map.sameVertex_iff_eqvGen.mpr hpq)).trans hq
                exact (ih hp).symm
              | trans p r q h1' h2' ih1 ih2 =>
                intro hp
                have hr : NM_in0.lab r = some b := (clr_lab_sv hNM_in0 (Map.sameVertex_iff_eqvGen.mpr h1')).symm.trans hp
                exact Relation.EqvGen.trans _ r _ (ih1 hp) (ih2 hr)
              | rel p q hpq =>
                intro hp
                rcases hpq with rfl | rfl
                · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
                · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onCin_of_B p b hbB hp⟩)
            exact hwalk hv h1
          -- Step 2: Walk in `G[B]` (connected by `hB_comp.2.1`) from `b_ref` to `b`!
          intro z b hbB hzb
          obtain ⟨p⟩ := hB_comp.2.1.preconnected ⟨b_ref, hb_ref_B⟩ ⟨b, hbB⟩
          have hlift_B : ∀ {x y : {w // w ∈ (B : Set ℕ)}} (q : (G.adj.induce (B : Set ℕ)).Walk x y)
              (fx fy : Fin NM_in0.F), NM_in0.lab fx = some x.1 → NM_in0.lab fy = some y.1 →
              NM_in0.SameFaceSide C_in fx fy := by
            intro x y q
            induction q with
            | @nil u => intro fx fy h1 h2; exact hsame_v u.1 u.2 fx fy h1 h2
            | @cons x y w hxy rest ih =>
              intro fx fy hfx hfy
              obtain ⟨f, hfx', hfy'⟩ := hNM_in0_B x.1 y.1 (Or.inl x.2) hxy
              exact Relation.EqvGen.trans _ f _ (hsame_v x.1 x.2 fx f hfx hfx')
                (Relation.EqvGen.trans _ (NM_in0.t0 f) _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
                  (ih (NM_in0.t0 f) fy hfy' hfy))
          exact hlift_B p f_B z hf_B hzb
        obtain ⟨NM_in1, e_i, f_in, hNM_in1, hχ_in1, hei_lab, hei_t0, hei_t2, hei_sv, hei_se, _,
            hfin_len, hfin_onC, hfin_distV, hfin_distE, _⟩ :=
          NM_in0.peel_to_cycle_side hNM_in0 hχ_in0 hCin_cyc (by omega) f_B
        let NM_in : NodeMap := NM_in1.restrictLab (fun v => v ∈ B ∨ v ∈ S_att)
        have hNM_in : NM_in.IsValid := NM_in1.restrictLab_isValid hNM_in1 _
        have hfin_simple : NM_in.IsSimpleFace f_in := by
          refine ⟨fun z hz htz => ?_, fun i j hij => ?_⟩
          · obtain ⟨⟨⟨i, hi⟩, bi⟩, hEq1⟩ := (Map.faceFlagsEquiv hNM_in1.1 f_in).surjective ⟨z, hz⟩
            obtain ⟨⟨⟨j, hj⟩, bj⟩, hEq2⟩ := (Map.faceFlagsEquiv hNM_in1.1 f_in).surjective ⟨NM_in1.t2 z, htz⟩
            have hv1 : ((Map.faceFlagsEquiv hNM_in1.1 f_in) (⟨i, hi⟩, bi)).1 = z := congrArg Subtype.val hEq1
            have hv2 : ((Map.faceFlagsEquiv hNM_in1.1 f_in) (⟨j, hj⟩, bj)).1 = NM_in1.t2 z := congrArg Subtype.val hEq2
            have hse1 : NM_in1.SameEdge (NM_in1.faceStep^[i] f_in) z := by
              cases bi
              · rw [Map.faceFlagsEquiv_apply_false] at hv1; rw [hv1]; exact NM_in1.sameEdge_refl _
              · rw [Map.faceFlagsEquiv_apply_true] at hv1; rw [← hv1]; exact NM_in1.sameEdge_t0 _
            have hse2 : NM_in1.SameEdge (NM_in1.faceStep^[j] f_in) (NM_in1.t2 z) := by
              cases bj
              · rw [Map.faceFlagsEquiv_apply_false] at hv2; rw [hv2]; exact NM_in1.sameEdge_refl _
              · rw [Map.faceFlagsEquiv_apply_true] at hv2; rw [← hv2]; exact NM_in1.sameEdge_t0 _
            have hij : i = j := by
              by_contra hne
              exact hfin_distE ⟨i, by omega⟩ ⟨j, by omega⟩ (fun h => hne (congrArg (Fin.val : Fin C_in.length → ℕ) h))
                ((hse1.trans (NM_in1.sameEdge_t2 z)).trans hse2.symm)
            subst hij
            cases bi <;> cases bj
            · rw [Map.faceFlagsEquiv_apply_false] at hv1 hv2; simp only at hv1 hv2
              exact hNM_in1.1.t2_ne _ (hv2.symm.trans hv1)
            · rw [Map.faceFlagsEquiv_apply_false] at hv1; rw [Map.faceFlagsEquiv_apply_true] at hv2; simp only at hv1 hv2
              exact hNM_in1.1.t0_ne_t2 _ (hv2.trans (congrArg NM_in1.t2 hv1.symm))
            · rw [Map.faceFlagsEquiv_apply_true] at hv1; rw [Map.faceFlagsEquiv_apply_false] at hv2; simp only at hv1 hv2
              have hEq : NM_in1.t2 (NM_in1.t0 (NM_in1.faceStep^[i] f_in)) = NM_in1.faceStep^[i] f_in :=
                (congrArg NM_in1.t2 hv1).trans hv2.symm
              rw [← hNM_in1.1.t0_t2] at hEq
              exact hNM_in1.1.t0_ne_t2 _ (hNM_in1.1.t0_injective (by rw [hNM_in1.1.t0_t0]; exact hEq.symm))
            · rw [Map.faceFlagsEquiv_apply_true] at hv1 hv2; simp only at hv1 hv2
              exact hNM_in1.1.t2_ne _ (hv2.symm.trans hv1)
          · by_contra hne
            have hiL : i.1 < C_in.length := hfin_len ▸ i.2
            have hjL : j.1 < C_in.length := hfin_len ▸ j.2
            exact hfin_distV ⟨i.1, hiL⟩ ⟨j.1, hjL⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin C_in.length → ℕ) h))) hij
        -- Extract the corner label sequence `α` of `f_in`: it is a cyclic shift or reversal of `C_att`!
        let α : List ℕ := List.ofFn fun i : Fin C_att.length => (NM_in1.lab (NM_in1.faceStep^[i.1] f_in)).getD 0
        have hα_len : α.length = C_att.length := List.length_ofFn
        have honCin_lab : ∀ q : Fin NM_in0.F, NM_in0.OnCycle C_in q → ∃ s ∈ S_att, NM_in0.lab q = some s := by
          intro q ⟨c, hc, hse⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          have h1 := hCin_lab ⟨j, by omega⟩
          rcases (NM_in0.sameEdge_iff hNM_in0.1).mp hse with h | h | h | h
          · exact ⟨C_att[j]'(by omega), (hCatt_mem _).mp (List.getElem_mem (by omega)), h ▸ h1.1⟩
          · exact ⟨C_att[(j + 1) % C_att.length]'(Nat.mod_lt _ (by omega)), (hCatt_mem _).mp (List.getElem_mem _), h ▸ h1.2⟩
          · exact ⟨C_att[j]'(by omega), (hCatt_mem _).mp (List.getElem_mem (by omega)), by rw [h, (hNM_in0.2.1 _).2]; exact h1.1⟩
          · exact ⟨C_att[(j + 1) % C_att.length]'(Nat.mod_lt _ (by omega)), (hCatt_mem _).mp (List.getElem_mem _),
              by rw [h, hNM_in0.1.t0_t2, (hNM_in0.2.1 _).2]; exact h1.2⟩
        have hα_lab : ∀ i : Fin C_att.length,
            NM_in.lab (NM_in.faceStep^[i.1] f_in) = some (α[i.1]'(by omega)) ∧ α[i.1]'(by omega) ∈ S_att := by
          intro i
          obtain ⟨s, hs, hls⟩ := honCin_lab _ (hfin_onC ⟨i.1, by omega⟩)
          have hl1 : NM_in1.lab (NM_in1.faceStep^[i.1] f_in) = some s := by
            have := hei_lab (e_i.symm (NM_in1.faceStep^[i.1] f_in)); simpa using this.trans hls
          have hget : α[i.1]'(by omega) = s := by simp [α, hl1]
          exact ⟨(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hget ▸ hl1, Or.inr (hget ▸ hs)⟩, hget ▸ hs⟩
        have hα_nd : α.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hEq
          have hi := (hα_lab ⟨i.1, by omega⟩).1; have hj := (hα_lab ⟨j.1, by omega⟩).1
          have hEq' : α[i.1]'(by omega) = α[j.1]'(by omega) := hEq
          have hsv := hNM_in.2.2 _ _ _ hi (by rw [hj, ← hEq'])
          by_contra hne
          exact hfin_distV ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin C_in.length → ℕ) h))) hsv
        have hα_mem : ∀ x, x ∈ α ↔ x ∈ C_att := by
          have hsub : α.toFinset ⊆ S_att := fun x hx => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx); exact (hα_lab ⟨i, by omega⟩).2
          have hcard : α.toFinset.card = S_att.card := by rw [List.toFinset_card_of_nodup hα_nd, hα_len, hCatt_len]
          have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          intro x; rw [hCatt_mem, ← hEq, List.mem_toFinset]
        have hα_step : ∀ i : Fin C_att.length,
            let a := C_att.idxOf (α[i.1]'(by omega))
            let b := C_att.idxOf (α[(i.1 + 1) % C_att.length]'(by rw [hα_len]; exact Nat.mod_lt _ (Fin.pos i)))
            b = (a + 1) % C_att.length ∨ a = (b + 1) % C_att.length := by
          intro i
          let zi := NM_in1.faceStep^[i.1] f_in
          let znext := NM_in1.faceStep^[(i.1 + 1) % C_att.length] f_in
          have hstep_eq : NM_in1.faceStep zi = znext := by
            dsimp [zi, znext]
            by_cases hlt : i.1 + 1 < C_att.length
            · rw [Nat.mod_eq_of_lt hlt]; exact (Function.iterate_succ_apply' NM_in1.faceStep i.1 f_in).symm
            · have hEq : i.1 + 1 = C_att.length := by omega
              rw [hEq, Nat.mod_self]
              change NM_in1.faceStep (NM_in1.faceStep^[i.1] f_in) = f_in
              rw [← Function.iterate_succ_apply' NM_in1.faceStep i.1 f_in, show i.1.succ = NM_in1.faceLength f_in by omega]
              exact NM_in1.toMap.faceStep_iterate_faceLength f_in
          have hlab_zi : NM_in1.lab zi = some (α[i.1]'(by omega)) :=
            ((NodeMap.restrictLab_eq_some_iff _).mp (hα_lab i).1).1
          have hlab_t0zi : NM_in1.lab (NM_in1.t0 zi) = some (α[(i.1 + 1) % C_att.length]'(by rw [hα_len]; exact Nat.mod_lt _ (Fin.pos i))) := by
            have hsv : NM_in1.SameVertex (NM_in1.t0 zi) znext := by rw [← hstep_eq]; exact NM_in1.sameVertex_t1 _
            exact (clr_lab_sv hNM_in1 hsv).trans ((NodeMap.restrictLab_eq_some_iff _).mp (hα_lab ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩).1).1
          let w := (e_i.symm zi).1
          have hlab_w : NM_in0.lab w = some (α[i.1]'(by omega)) := by
            have h0 := hei_lab (e_i.symm zi)
            rw [Equiv.apply_symm_apply] at h0
            exact h0.symm.trans hlab_zi
          have hlab_t0w : NM_in0.lab (NM_in0.t0 w) = some (α[(i.1 + 1) % C_att.length]'(by rw [hα_len]; exact Nat.mod_lt _ (Fin.pos i))) := by
            have ht0 : NM_in0.t0 w = (e_i.symm (NM_in1.t0 zi)).1 := by simpa [w] using (hei_t0 (e_i.symm zi)).symm
            rw [ht0]
            have h0 := hei_lab (e_i.symm (NM_in1.t0 zi))
            rw [Equiv.apply_symm_apply] at h0
            exact h0.symm.trans hlab_t0zi
          obtain ⟨c, hc, hse⟩ := hfin_onC ⟨i.1, by omega⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          have hjC : j < C_att.length := by omega
          have hjn : (j + 1) % C_att.length < C_att.length := Nat.mod_lt _ (by omega)
          have hlj := hCin_lab ⟨j, hjC⟩
          have hidx_j : C_att.idxOf (C_att[j]'hjC) = j := List.Nodup.idxOf_getElem hCatt_nd j hjC
          have hidx_jn : C_att.idxOf (C_att[(j + 1) % C_att.length]'hjn) = (j + 1) % C_att.length :=
            List.Nodup.idxOf_getElem hCatt_nd _ hjn
          rcases (NM_in0.sameEdge_iff hNM_in0.1).mp hse with hEq | hEq | hEq | hEq
          · change w = C_in[j]'hj at hEq
            have ha : α[i.1]'(by omega) = C_att[j]'hjC := Option.some.inj (hlab_w.symm.trans (by rw [hEq]; exact hlj.1))
            have hb : α[(i.1 + 1) % C_att.length]'(by rw [hα_len]; exact Nat.mod_lt _ (Fin.pos i)) = C_att[(j + 1) % C_att.length]'hjn :=
              Option.some.inj (hlab_t0w.symm.trans (by rw [hEq]; exact hlj.2))
            left; rw [ha, hb, hidx_j, hidx_jn]
          · change w = NM_in0.t0 (C_in[j]'hj) at hEq
            have ha : α[i.1]'(by omega) = C_att[(j + 1) % C_att.length]'hjn :=
              Option.some.inj (hlab_w.symm.trans (by rw [hEq]; exact hlj.2))
            have hb : α[(i.1 + 1) % C_att.length]'(by rw [hα_len]; exact Nat.mod_lt _ (Fin.pos i)) = C_att[j]'hjC :=
              Option.some.inj (hlab_t0w.symm.trans (by rw [hEq, hNM_in0.1.t0_t0]; exact hlj.1))
            right; rw [ha, hb, hidx_j, hidx_jn]
          · change w = NM_in0.t2 (C_in[j]'hj) at hEq
            have ha : α[i.1]'(by omega) = C_att[j]'hjC :=
              Option.some.inj (hlab_w.symm.trans (by rw [hEq, (hNM_in0.2.1 _).2]; exact hlj.1))
            have hb : α[(i.1 + 1) % C_att.length]'(by rw [hα_len]; exact Nat.mod_lt _ (Fin.pos i)) = C_att[(j + 1) % C_att.length]'hjn :=
              Option.some.inj (hlab_t0w.symm.trans (by rw [hEq, hNM_in0.1.t0_t2, (hNM_in0.2.1 _).2]; exact hlj.2))
            left; rw [ha, hb, hidx_j, hidx_jn]
          · change w = NM_in0.t0 (NM_in0.t2 (C_in[j]'hj)) at hEq
            have ha : α[i.1]'(by omega) = C_att[(j + 1) % C_att.length]'hjn :=
              Option.some.inj (hlab_w.symm.trans (by rw [hEq, hNM_in0.1.t0_t2, (hNM_in0.2.1 _).2]; exact hlj.2))
            have hb : α[(i.1 + 1) % C_att.length]'(by rw [hα_len]; exact Nat.mod_lt _ (Fin.pos i)) = C_att[j]'hjC :=
              Option.some.inj (hlab_t0w.symm.trans (by rw [hEq, hNM_in0.1.t0_t0, (hNM_in0.2.1 _).2]; exact hlj.1))
            right; rw [ha, hb, hidx_j, hidx_jn]
        -- Therefore `C_att` is a cyclic shift/reversal of `α` (using `cyclic_order_shift_or_crosses` in reverse!).
        have hα_shift_Catt : ∃ s < C_att.length,
            (∀ j : Fin C_att.length, α[j.1]'(by omega) = C_att[(s + j.1) % C_att.length]'(Nat.mod_lt _ (by omega))) ∨
            (∀ j : Fin C_att.length, α[j.1]'(by omega) = C_att[(s + C_att.length - j.1) % C_att.length]'(Nat.mod_lt _ (by omega))) := by
          rcases cyclic_order_shift_or_crosses (C := α) (ω := C_att) (by omega) hα_len.symm hα_nd hCatt_nd
              (fun x => (hα_mem x).symm) with ⟨s, hs, hf | hb⟩ | ⟨i, c, _, d, _, _, _, _, _, hcr⟩
          · -- `C_att[j] = α[(s + j) % k]`, so `α[j] = C_att[((k - s) % k + j) % k]`!
            refine ⟨(C_att.length - s) % C_att.length, Nat.mod_lt _ (by omega), Or.inl fun j => ?_⟩
            have h1 := hf ⟨(C_att.length - s + j.1) % C_att.length, by rw [hα_len]; exact Nat.mod_lt _ (by omega)⟩
            have harg1 : ((C_att.length - s) % C_att.length + j.1) % C_att.length =
                (C_att.length - s + j.1) % C_att.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have harg2 : (s + (C_att.length - s + j.1) % C_att.length) % C_att.length = j.1 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show s + (C_att.length - s + j.1) = j.1 + C_att.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
            simp only [hα_len, harg2] at h1
            simp only [harg1]
            exact h1.symm
          · -- `C_att[j] = α[(s + k - j) % k]`, so `α[j] = C_att[(s + k - j) % k]`!
            refine ⟨s, by omega, Or.inr fun j => ?_⟩
            have h1 := hb ⟨(s + C_att.length - j.1) % C_att.length, by rw [hα_len]; exact Nat.mod_lt _ (by omega)⟩
            have harg : (s + C_att.length - (s + C_att.length - j.1) % C_att.length) % C_att.length = j.1 := by
              have hj := j.2
              by_cases hle : j.1 ≤ s
              · have hm : (s + C_att.length - j.1) % C_att.length = s - j.1 := by
                  calc (s + C_att.length - j.1) % C_att.length = ((s - j.1) + C_att.length) % C_att.length := by congr 1; omega
                    _ = (s - j.1) % C_att.length := Nat.add_mod_right _ _
                    _ = s - j.1 := Nat.mod_eq_of_lt (by omega)
                rw [hm, show s + C_att.length - (s - j.1) = j.1 + C_att.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              · have hm : (s + C_att.length - j.1) % C_att.length = s + C_att.length - j.1 := Nat.mod_eq_of_lt (by omega)
                rw [hm, show s + C_att.length - (s + C_att.length - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
            simp only [hα_len, harg] at h1
            exact h1.symm
          · exfalso
            -- Contradicts `hα_step`: consecutive elements of `α` are consecutive in `C_att`, so no element lies strictly between them!
            have hst := hα_step ⟨i.1, by omega⟩
            dsimp only at hst
            have ha := List.idxOf_lt_length_iff.mpr ((hα_mem _).mp (List.getElem_mem i.2))
            have hb := List.idxOf_lt_length_iff.mpr ((hα_mem _).mp (List.getElem_mem (show (i.1 + 1) % α.length < α.length from Nat.mod_lt _ (by omega))))
            have hc' := List.idxOf_lt_length_iff.mpr ((hα_mem c).mp ‹c ∈ α›)
            have hd' := List.idxOf_lt_length_iff.mpr ((hα_mem d).mp ‹d ∈ α›)
            have hmod_eq : (i.1 + 1) % α.length = (i.1 + 1) % C_att.length := congrArg ((i.1 + 1) % ·) hα_len
            simp only [Fin.getElem_fin, hmod_eq] at hcr hb
            unfold Crosses CyclicBetween at hcr
            have hsh : ∀ x < C_att.length, (x + 1) % C_att.length = if x + 1 < C_att.length then x + 1 else 0 := fun x hx => by
              split_ifs with hlt; exact Nat.mod_eq_of_lt hlt; rw [show x + 1 = C_att.length by omega, Nat.mod_self]
            rcases hst with h1 | h1
            · rw [hsh _ ha] at h1
              rcases hcr with ⟨hcb1, hcb2⟩ | ⟨hcb1, hcb2⟩ <;> split_ifs at h1 hcb1 hcb2 <;> omega
            · rw [hsh _ hb] at h1
              rcases hcr with ⟨hcb1, hcb2⟩ | ⟨hcb1, hcb2⟩ <;> split_ifs at h1 hcb1 hcb2 <;> omega
        -- Part B (`NM_out`): Construct `G_star = (G - B) + star(G.n, S_att)` via contracting `B \ A` in `G - A`,
        -- then apply `peel_hub_neighborhood_to_simple_face` to its `G.n`-component `C_0`!
        let G_star : Graph := ⟨G.n + 1, (G_out.edges.filter fun e => decide (e.1 ≠ e.2)) ++
          (S_att.toList.map fun s => (G.n, s))⟩
        have hGs_val : G_star.IsValid := by
          intro e he
          simp only [G_star, List.mem_append, List.mem_filter, List.mem_map, Finset.mem_toList] at he
          rcases he with ⟨he', _⟩ | ⟨s, hs, rfl⟩
          · obtain ⟨h1, h2⟩ := hGout_val e he'; dsimp [G_star, G_out, residualGraph] at h1 h2 ⊢; exact ⟨by omega, by omega⟩
          · dsimp [G_star]; exact ⟨by omega, by have := hS_lt s hs; omega⟩
        have hGs_adj_iff : ∀ u v, G_star.adj.Adj u v ↔
            G_out.adj.Adj u v ∨ (u = G.n ∧ v ∈ S_att) ∨ (v = G.n ∧ u ∈ S_att) := by
          intro u v
          constructor
          · rintro ⟨hne, e, he, hJ⟩
            simp only [G_star, List.mem_append, List.mem_filter, List.mem_map, Finset.mem_toList] at he
            rcases he with ⟨he', _⟩ | ⟨s, hs, rfl⟩
            · exact Or.inl ⟨hne, e, he', hJ⟩
            · rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, hs⟩)
              · exact Or.inr (Or.inr ⟨rfl, hs⟩)
          · rintro (h | ⟨rfl, hv⟩ | ⟨rfl, hu⟩)
            · obtain ⟨hne, e, he, hJ⟩ := h
              have he_ne : e.1 ≠ e.2 := by rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne; exact hne.symm
              exact ⟨hne, e, List.mem_append_left _ (List.mem_filter.mpr ⟨he, decide_eq_true he_ne⟩), hJ⟩
            · exact ⟨by have := hS_lt v hv; omega, (G.n, v),
                List.mem_append_right _ (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨by have := hS_lt u hu; omega, (G.n, u),
                List.mem_append_right _ (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩), Or.inr ⟨rfl, rfl⟩⟩
        have hGs_plan : G_star.EmbedsIn 2 True := by
          obtain ⟨NM_noA, hNM_noA, hχ_noA, _, hadj_noA⟩ := (embedsIn_sphere_iff_adj_nodeMap hGnoA_val).mp hGnoA_plan
          have hBk_conn_noA : G_noA.IsConnectedSet ((B \ A : Finset ℕ) : Set ℕ) := by
            refine { nonempty := hBkeep_conn.nonempty, preconnected := fun x y => ?_ }
            obtain ⟨p⟩ := hBkeep_conn.preconnected x y
            let hom : (G.adj.induce ((B \ A : Finset ℕ) : Set ℕ)) →g (G_noA.adj.induce ((B \ A : Finset ℕ) : Set ℕ)) :=
              { toFun := id, map_rel' := fun {r t} hrt => residualGraph_adj_iff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp r.2).1, (Finset.mem_sdiff.mp r.2).2⟩,
                   Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp t.2).1, (Finset.mem_sdiff.mp t.2).2⟩, hrt⟩ }
            exact ⟨p.map hom⟩
          obtain ⟨NM_c, hNMc, hχc, _, hadj_c⟩ :=
            NM_noA.contract_connectedSet hNM_noA hχ_noA hadj_noA hb_ref hBk_conn_noA
          let swapB (v : ℕ) : ℕ := if v = b_ref then G.n else if v = G.n then b_ref else v
          have hswapB_inj : Function.Injective swapB := fun a b hEq => by
            dsimp [swapB] at hEq; split_ifs at hEq <;> omega
          let NM_gs := (NM_c.restrictLab (fun v => (v < G.n ∧ v ∉ B) ∨ v = b_ref)).relabel swapB
          have hNM_gs : NM_gs.IsValid := NodeMap.relabel_isValid (NM_c.restrictLab_isValid hNMc _) hswapB_inj
          refine embedsIn_sphere_of_realizing_nodeMap hGs_val hNM_gs hχc fun u v huv => ?_
          rw [hGs_adj_iff] at huv
          rcases huv with hout | ⟨rfl, hvS⟩ | ⟨rfl, huS⟩
          · obtain ⟨hu, hv, hadjG⟩ := residualGraph_adj_iff.mp hout
            have hu_lt := Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1
            have hu_notB := (Finset.mem_sdiff.mp hu).2
            have hv_lt := Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
            have hv_notB := (Finset.mem_sdiff.mp hv).2
            have huv_noA : G_noA.adj.Adj u v := residualGraph_adj_iff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, fun ha => hu_notB (hAB ha)⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, fun ha => hv_notB (hAB ha)⟩, hadjG⟩
            obtain ⟨z0, hz0u, hz0v⟩ := hadj_noA u v huv_noA
            obtain ⟨z1, hz1u, hz1v⟩ := hadj_c u v (G.adj.ne_of_adj hadjG)
              (Or.inl fun h => hu_notB (Finset.mem_sdiff.mp h).1)
              (Or.inl fun h => hv_notB (Finset.mem_sdiff.mp h).1) ⟨z0, Or.inl hz0u, Or.inl hz0v⟩
            refine ⟨z1, ?_, ?_⟩
            · change Option.map swapB _ = some u
              rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1u, Or.inl ⟨hu_lt, hu_notB⟩⟩]
              simp [swapB, show u ≠ b_ref from fun h => hu_notB (h ▸ hb_ref_B), show u ≠ G.n by omega]
            · change Option.map swapB ((NM_c.restrictLab _).lab (NM_c.t0 z1)) = some v
              rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1v, Or.inl ⟨hv_lt, hv_notB⟩⟩]
              simp [swapB, show v ≠ b_ref from fun h => hv_notB (h ▸ hb_ref_B), show v ≠ G.n by omega]
          · obtain ⟨w, hw, hwv⟩ := hS_nbr_Bkeep v hvS
            have hv_lt := hS_lt v hvS; have hv_notB := hS_not_B v hvS
            have hwv_noA : G_noA.adj.Adj w v := residualGraph_adj_iff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, fun ha => hv_notB (hAB ha)⟩, hwv⟩
            obtain ⟨z0, hz0w, hz0v⟩ := hadj_noA w v hwv_noA
            obtain ⟨z1, hz1b, hz1v⟩ := hadj_c b_ref v (fun h => hv_notB (h ▸ hb_ref_B))
              (Or.inr rfl) (Or.inl fun h => hv_notB (Finset.mem_sdiff.mp h).1)
              ⟨z0, Or.inr ⟨rfl, w, hw, hz0w⟩, Or.inl hz0v⟩
            refine ⟨z1, ?_, ?_⟩
            · change Option.map swapB ((NM_c.restrictLab _).lab z1) = some G.n
              rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1b, Or.inr rfl⟩]; simp [swapB]
            · change Option.map swapB ((NM_c.restrictLab _).lab (NM_c.t0 z1)) = some v
              rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1v, Or.inl ⟨hv_lt, hv_notB⟩⟩]
              simp [swapB, show v ≠ b_ref from fun h => hv_notB (h ▸ hb_ref_B), show v ≠ G.n by omega]
          · obtain ⟨w, hw, hwu⟩ := hS_nbr_Bkeep u huS
            have hu_lt := hS_lt u huS; have hu_notB := hS_not_B u huS
            have huw_noA : G_noA.adj.Adj u w := residualGraph_adj_iff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, fun ha => hu_notB (hAB ha)⟩,
               Finset.mem_sdiff.mpr ⟨hB_sub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩, hwu.symm⟩
            obtain ⟨z0, hz0u, hz0w⟩ := hadj_noA u w huw_noA
            obtain ⟨z1, hz1u, hz1b⟩ := hadj_c u b_ref (fun h => hu_notB (h.symm ▸ hb_ref_B))
              (Or.inl fun h => hu_notB (Finset.mem_sdiff.mp h).1) (Or.inr rfl)
              ⟨z0, Or.inl hz0u, Or.inr ⟨rfl, w, hw, hz0w⟩⟩
            refine ⟨z1, ?_, ?_⟩
            · change Option.map swapB ((NM_c.restrictLab _).lab z1) = some u
              rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1u, Or.inl ⟨hu_lt, hu_notB⟩⟩]
              simp [swapB, show u ≠ b_ref from fun h => hu_notB (h ▸ hb_ref_B), show u ≠ G.n by omega]
            · change Option.map swapB ((NM_c.restrictLab _).lab (NM_c.t0 z1)) = some G.n
              rw [(NodeMap.restrictLab_eq_some_iff _).mpr ⟨hz1b, Or.inr rfl⟩]; simp [swapB]
        let C_0 : Finset ℕ := (Finset.range (G.n + 1)).filter fun v => G_star.adj.Reachable G.n v
        have hC0_sub : ∀ v ∈ C_0, v < G_star.n := fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1
        have hGn_C0 : G.n ∈ C_0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), SimpleGraph.Reachable.refl _⟩
        have hC0_notB : ∀ v ∈ C_0.erase G.n, v < G.n ∧ v ∉ B := by
          intro v hv
          obtain ⟨hvne, hvC0⟩ := Finset.mem_erase.mp hv
          have hvlt : v < G.n := by have := hC0_sub v hvC0; dsimp [G_star] at this; omega
          refine ⟨hvlt, fun hvB => ?_⟩
          obtain ⟨p⟩ := (Finset.mem_filter.mp hvC0).2
          -- No edge of `G_star` enters `B`!
          have hnoB : ∀ {a b : ℕ} (q : G_star.adj.Walk a b), a ∉ B → b ∉ B := by
            intro a b q; induction q with
            | nil => exact id
            | @cons x y z hxy _ ih =>
              intro hx; apply ih
              rw [hGs_adj_iff] at hxy
              rcases hxy with hout | ⟨rfl, hyS⟩ | ⟨rfl, _⟩
              · exact (Finset.mem_sdiff.mp (residualGraph_adj_iff.mp hout).2.1).2
              · exact hS_not_B y hyS
              · exact fun h => by have := Finset.mem_range.mp (hB_sub h); omega
          exact hnoB p (fun h => by have := Finset.mem_range.mp (hB_sub h); omega) hvB
        have hC0_conn : G_star.IsConnectedSet (C_0 : Set ℕ) := by
          refine { nonempty := ⟨⟨G.n, hGn_C0⟩⟩, preconnected := fun a b => ?_ }
          have hto : ∀ x : {v // v ∈ C_0}, (G_star.adj.induce (C_0 : Set ℕ)).Reachable ⟨G.n, hGn_C0⟩ x := by
            intro x
            obtain ⟨p⟩ := (Finset.mem_filter.mp x.2).2
            have hlift : ∀ {u v : ℕ} (q : G_star.adj.Walk u v) (hu : u ∈ C_0) (hv : v ∈ C_0),
                (G_star.adj.induce (C_0 : Set ℕ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
              intro u v q; induction q with
              | @nil u => intro hu hv; exact SimpleGraph.Reachable.refl _
              | @cons u w z huw rest ih =>
                intro hu hz
                have hw_lt : w < G_star.n := by
                  obtain ⟨_, e, he, hJ⟩ := huw; obtain ⟨h1, h2⟩ := hGs_val e he
                  rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2; exact h1
                have hw : w ∈ C_0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt,
                  (Finset.mem_filter.mp hu).2.trans huw.reachable⟩
                exact SimpleGraph.Adj.reachable (show (G_star.adj.induce (C_0 : Set ℕ)).Adj ⟨u, hu⟩ ⟨w, hw⟩ from huw) |>.trans (ih hw hz)
            exact hlift p hGn_C0 x.2
          exact (hto a).symm.trans (hto b)
        have hS_C0 : S_att ⊆ C_0.erase G.n := fun s hs =>
          Finset.mem_erase.mpr ⟨by have := hS_lt s hs; omega,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hS_lt s hs; omega),
              ((hGs_adj_iff G.n s).mpr (Or.inr (Or.inl ⟨rfl, hs⟩))).reachable⟩⟩
        have hL_C0 : ∀ v ∈ L, v ∈ C_0.erase G.n := by
          have hL_conn_Gs : G_star.IsConnectedSet (L.toFinset : Set ℕ) := by
            have hc := simple_cycle_arc_connected (G := G_star) (by omega) hLnd (fun i =>
              (hGs_adj_iff _ _).mpr (Or.inl (residualGraph_adj_iff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem i.2)),
                  fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem i.2))⟩,
                 Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem _)),
                  fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem _))⟩,
                 hLadj i⟩))) 0 L.length (by omega) le_rfl
            have hEq : (Finset.range L.length).image (fun t => L[(0 + t) % L.length]'(Nat.mod_lt _ (by omega))) = L.toFinset := by
              ext x; simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, Nat.zero_add]
              constructor
              · rintro ⟨t, _, rfl⟩; exact List.getElem_mem _
              · intro hx; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
                exact ⟨t, ht, by simp [Nat.mod_eq_of_lt ht]⟩
            rwa [hEq] at hc
          intro v hvL
          have hs0 := C_att[0]'(by omega)
          have hs0S : C_att[0]'(by omega) ∈ S_att := (hCatt_mem _).mp (List.getElem_mem (by omega))
          have hs0L : C_att[0]'(by omega) ∈ L := hS_sub_L _ hs0S
          obtain ⟨p⟩ := hL_conn_Gs.preconnected ⟨C_att[0]'(by omega), List.mem_toFinset.mpr hs0L⟩ ⟨v, List.mem_toFinset.mpr hvL⟩
          have hreach : G_star.adj.Reachable G.n v :=
            ((hGs_adj_iff G.n _).mpr (Or.inr (Or.inl ⟨rfl, hs0S⟩))).reachable.trans ⟨p.map ⟨Subtype.val, fun h => h⟩⟩
          exact Finset.mem_erase.mpr ⟨by have := hLlt v hvL; omega,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hLlt v hvL; omega), hreach⟩⟩
        have hhB_nbrs : ∀ v ∈ C_0, G_star.adj.Adj G.n v ↔ v ∈ S_att := fun v _ => by
          rw [hGs_adj_iff]
          constructor
          · rintro (hout | ⟨_, hvS⟩ | ⟨_, hGnS⟩)
            · exfalso; have := Finset.mem_range.mp (Finset.mem_sdiff.mp (residualGraph_adj_iff.mp hout).1).1; omega
            · exact hvS
            · exfalso; have := hS_lt G.n hGnS; omega
          · exact fun hvS => Or.inr (Or.inl ⟨rfl, hvS⟩)
        have hS_deg : ∀ s ∈ S_att, ∃ w ∈ C_0.erase G.n, G_star.adj.Adj s w := by
          intro s hs
          have hsL := hS_sub_L s hs
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsL
          let w := L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))
          refine ⟨w, hL_C0 w (List.getElem_mem _), (hGs_adj_iff _ _).mpr (Or.inl (residualGraph_adj_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ hsL),
              fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr hsL)⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt w (List.getElem_mem _)),
              fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem _))⟩,
             hLadj ⟨i, hi⟩⟩))⟩
        have hex_L_edge : ∃ a ∈ C_0.erase G.n, ∃ b ∈ C_0.erase G.n, G_star.adj.Adj a b := by
          refine ⟨L[0]'(by omega), hL_C0 _ (List.getElem_mem (by omega)),
                  L[1]'(by omega), hL_C0 _ (List.getElem_mem (by omega)), ?_⟩
          have h0 := hLadj ⟨0, by omega⟩
          simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < L.length)] at h0
          exact (hGs_adj_iff _ _).mpr (Or.inl (residualGraph_adj_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem (by omega))),
              fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem (by omega))),
              fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩,
             h0⟩))
        obtain ⟨NM_out, f_out, ω, hNM_out, hχ_out, hNM_out_lab, hNM_out_adj, hfout_len, hfout_simp,
            hω_len, hω_nd, hω_mem, hω_lab⟩ :=
          peel_hub_neighborhood_to_simple_face hGs_val hGs_plan hC0_sub hC0_conn hGn_C0 hS_C0 hk3
            hhB_nbrs hS_deg hex_L_edge
        -- Part C: Prove `ω` MUST be a cyclic shift or reversal of `C_att` using `no_alternating_contacts_crosses`!
        have hω_shift_Catt : ∃ s < C_att.length,
            (∀ j : Fin C_att.length, ω[j.1]'(by omega) = C_att[(s + j.1) % C_att.length]'(Nat.mod_lt _ (by omega))) ∨
            (∀ j : Fin C_att.length, ω[j.1]'(by omega) = C_att[(s + C_att.length - j.1) % C_att.length]'(Nat.mod_lt _ (by omega))) := by
          rcases cyclic_order_shift_or_crosses (by omega) (hω_len.trans hCatt_len.symm) hCatt_nd hω_nd
              (fun x => (hω_mem x).trans (hCatt_mem x).symm) with hgood | ⟨i, c, hcC, d, hdC, hcu, hcv, hdu, hdv, hcross⟩
          · exact hgood
          · exfalso
            -- `P_1` = closed `L`-arc from `C_att[i]` to `C_att[(i+1)%k]`, `P_2` = complementary `L`-arc containing `c, d`!
            let inext : Fin C_att.length := ⟨(i.1 + 1) % C_att.length, Nat.mod_lt _ (Fin.pos i)⟩
            let len1 := arcLenC i + 1
            let len2 := L.length - len1
            have hlen1_lt : len1 < L.length := by
              -- `k ≥ 3` means there is at least one other element of `C_att` strictly outside `P_1`, so `len1 < L.length`!
              have hc_not : c ∉ ArcC i ∧ c ≠ C_att[inext] := by
                refine ⟨fun h => ?_, hcv⟩
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcC
                have hne : i ≠ ⟨j, hj⟩ := fun hEq => hcu (by rw [hEq]; rfl)
                exact Finset.disjoint_left.mp (hArcC_disj i ⟨j, hj⟩ hne) h (hArcC_head ⟨j, hj⟩)
              have hcL := hS_sub_L c ((hCatt_mem c).mp hcC)
              obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hcL
              have hne_end : x ≠ idxC inext := fun h => hc_not.2 (by
                have hget : L[x]'hx = L[L.idxOf C_att[inext]]'(hCatt_idx_lt inext) := by congr 1
                exact hget.trans (List.getElem_idxOf (hCatt_idx_lt inext)))
              have hnot_arc := (hArcC_pos_iff i x hx).not.mp hc_not.1
              dsimp only [len1]
              rw [harcLenC_eq i]
              split_ifs at hnot_arc ⊢ with hlt
              · have hEq : idxC inext = idxC ⟨i.1 + 1, hlt⟩ := congrArg idxC (Fin.ext (Nat.mod_eq_of_lt hlt))
                have h1 := hidxC_strict i ⟨i.1 + 1, hlt⟩ (by simp)
                have h2 := hidxC_lt ⟨i.1 + 1, hlt⟩; omega
              · have hEq : idxC inext = idxC ⟨0, by omega⟩ :=
                  congrArg idxC (Fin.ext (by dsimp [inext]; rw [show i.1 + 1 = C_att.length by omega, Nat.mod_self]))
                have h1 := hidxC_strict ⟨0, by omega⟩ i (by change (0 : ℕ) < i.1; omega)
                have h2 := hidxC_lt i; omega
            let P1 : Finset ℕ := (Finset.range len1).image fun t => L[(idxC i + t) % L.length]'(Nat.mod_lt _ (by omega))
            let P2 : Finset ℕ := (Finset.range len2).image fun t => L[(idxC i + len1 + t) % L.length]'(Nat.mod_lt _ (by omega))
            have hP1_sub_L : ∀ v ∈ P1, v ∈ L := fun v hv => by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv; exact List.getElem_mem _
            have hP2_sub_L : ∀ v ∈ P2, v ∈ L := fun v hv => by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv; exact List.getElem_mem _
            have hP12_disj : Disjoint P1 P2 := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hv1
              obtain ⟨t2, ht2, hEq⟩ := Finset.mem_image.mp hv2
              rw [Finset.mem_range] at ht1 ht2
              have hidx := (List.Nodup.getElem_inj_iff hLnd).mp hEq
              have hsh : ∀ x < L.length, (idxC i + x) % L.length =
                  if idxC i + x < L.length then idxC i + x else idxC i + x - L.length := fun x hx => by
                have := hidxC_lt i
                split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
                calc (idxC i + x) % L.length = ((idxC i + x - L.length) + L.length) % L.length := by congr 1; omega
                  _ = (idxC i + x - L.length) % L.length := Nat.add_mod_right _ _
                  _ = idxC i + x - L.length := Nat.mod_eq_of_lt (by omega)
              rw [show idxC i + len1 + t2 = idxC i + (len1 + t2) by omega,
                  hsh t1 (by omega), hsh (len1 + t2) (by omega)] at hidx
              split_ifs at hidx <;> omega
            have hP12_cover : ∀ v ∈ L, v ∈ P1 ∨ v ∈ P2 := by
              intro v hvL
              obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hvL
              let off := (x + L.length - idxC i) % L.length
              have hoff_lt : off < L.length := Nat.mod_lt _ (by omega)
              have hoff_eq : (idxC i + off) % L.length = x := by
                have := hidxC_lt i; dsimp [off]
                by_cases hle : idxC i ≤ x
                · have hm : (x + L.length - idxC i) % L.length = x - idxC i := by
                    calc (x + L.length - idxC i) % L.length = ((x - idxC i) + L.length) % L.length := by congr 1; omega
                      _ = (x - idxC i) % L.length := Nat.add_mod_right _ _
                      _ = x - idxC i := Nat.mod_eq_of_lt (by omega)
                  rw [hm, show idxC i + (x - idxC i) = x by omega, Nat.mod_eq_of_lt hx]
                · have hm : (x + L.length - idxC i) % L.length = x + L.length - idxC i := Nat.mod_eq_of_lt (by omega)
                  rw [hm, show idxC i + (x + L.length - idxC i) = x + L.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              by_cases h1 : off < len1
              · left; exact Finset.mem_image.mpr ⟨off, Finset.mem_range.mpr h1, by simp only [hoff_eq]⟩
              · right; exact Finset.mem_image.mpr ⟨off - len1, Finset.mem_range.mpr (by omega),
                  by simp only [show idxC i + len1 + (off - len1) = idxC i + off by omega, hoff_eq]⟩
            have hu_P1 : C_att[i] ∈ P1 := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by
              have hidx0 : (idxC i + 0) % L.length = L.idxOf C_att[i] := by dsimp [idxC]; exact Nat.mod_eq_of_lt (hCatt_idx_lt i)
              simp only [hidx0]; exact List.getElem_idxOf (hCatt_idx_lt i)⟩
            have hv_P1 : C_att[inext] ∈ P1 := Finset.mem_image.mpr ⟨arcLenC i, Finset.mem_range.mpr (by omega), by
              simp only [harcLenC_end i]; exact List.getElem_idxOf (hCatt_idx_lt inext)⟩
            have hnot_P1_of_other : ∀ w ∈ C_att, w ≠ C_att[i] → w ≠ C_att[inext] → w ∉ P1 := by
              intro w hwC hwu hwv hwP1
              obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hwP1
              rw [Finset.mem_range] at ht
              by_cases htl : t = arcLenC i
              · subst htl; simp only [harcLenC_end i] at hEq
                exact hwv (hEq.symm.trans (List.getElem_idxOf (hCatt_idx_lt inext)))
              · have hwArc : w ∈ ArcC i := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), hEq⟩
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwC
                have hne : i ≠ ⟨j, hj⟩ := fun h => hwu (by rw [h]; rfl)
                exact Finset.disjoint_left.mp (hArcC_disj i ⟨j, hj⟩ hne) hwArc (hArcC_head ⟨j, hj⟩)
            have hc_P2 : c ∈ P2 := (hP12_cover c (hS_sub_L c ((hCatt_mem c).mp hcC))).resolve_left (hnot_P1_of_other c hcC hcu hcv)
            have hd_P2 : d ∈ P2 := (hP12_cover d (hS_sub_L d ((hCatt_mem d).mp hdC))).resolve_left (hnot_P1_of_other d hdC hdu hdv)
            -- Lift `P1` and `P2` to connected disjoint vertex sets `K₁, K₂` in `NM_out.toMap.graph`!
            have hP1_conn : G_star.IsConnectedSet (P1 : Set ℕ) :=
              simple_cycle_arc_connected (G := G_star) (by omega) hLnd (fun j =>
                (hGs_adj_iff _ _).mpr (Or.inl (residualGraph_adj_iff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem j.2)),
                    fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem j.2))⟩,
                   Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem _)),
                    fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem _))⟩,
                   hLadj j⟩))) (idxC i) len1 (by omega) (by omega)
            have hP2_conn : G_star.IsConnectedSet (P2 : Set ℕ) :=
              simple_cycle_arc_connected (G := G_star) (by omega) hLnd (fun j =>
                (hGs_adj_iff _ _).mpr (Or.inl (residualGraph_adj_iff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem j.2)),
                    fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem j.2))⟩,
                   Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hLlt _ (List.getElem_mem _)),
                    fun h => Finset.disjoint_left.mp hB_comp.1 h (List.mem_toFinset.mpr (List.getElem_mem _))⟩,
                   hLadj j⟩))) (idxC i + len1) len2 (by omega) (by omega)
            let K₁ : Set (Quot NM_out.vStep) := {q | ∃ z : Fin NM_out.F, Quot.mk NM_out.vStep z = q ∧ ∃ v ∈ P1, NM_out.lab z = some v}
            let K₂ : Set (Quot NM_out.vStep) := {q | ∃ z : Fin NM_out.F, Quot.mk NM_out.vStep z = q ∧ ∃ v ∈ P2, NM_out.lab z = some v}
            have hK_disj : Disjoint K₁ K₂ := by
              rw [Set.disjoint_left]
              rintro q ⟨z1, rfl, v1, hv1, hl1⟩ ⟨z2, hq, v2, hv2, hl2⟩
              have hveq : v1 = v2 := Option.some.inj (hl1.symm.trans ((clr_lab_sv hNM_out hq.symm).trans hl2))
              exact Finset.disjoint_left.mp hP12_disj hv1 (hveq ▸ hv2)
            have hK_conn : ∀ (P : Finset ℕ), (∀ v ∈ P, v ∈ L) → G_star.IsConnectedSet (P : Set ℕ) →
                let KP : Set (Quot NM_out.vStep) := {q | ∃ z : Fin NM_out.F, Quot.mk NM_out.vStep z = q ∧ ∃ v ∈ P, NM_out.lab z = some v}
                ∀ u ∈ KP, ∀ v ∈ KP, ∃ w : NM_out.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ KP := by
              intro P hPL hPconn KP
              rintro q1 ⟨z1, rfl, v1, hv1, hl1⟩ q2 ⟨z2, rfl, v2, hv2, hl2⟩
              obtain ⟨w⟩ := hPconn.preconnected ⟨v1, hv1⟩ ⟨v2, hv2⟩
              have hlift : ∀ {a b : {x // x ∈ (P : Set ℕ)}} (q : (G_star.adj.induce (P : Set ℕ)).Walk a b)
                  (fa fb : Fin NM_out.F) (ha : NM_out.lab fa = some a.1) (hb : NM_out.lab fb = some b.1),
                  ∃ wk : NM_out.toMap.graph.Walk (Quot.mk NM_out.vStep fa) (Quot.mk NM_out.vStep fb),
                    ∀ z ∈ wk.support, z ∈ KP := by
                intro a b q; induction q with
                | @nil a =>
                  intro fa fb ha hb
                  have hsv : Quot.mk NM_out.vStep fa = Quot.mk NM_out.vStep fb := hNM_out.2.2 fa fb _ ha hb
                  rw [hsv]
                  exact ⟨SimpleGraph.Walk.nil, fun z hz => by
                    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                    exact hz ▸ ⟨fb, rfl, a.1, a.2, hb⟩⟩
                | @cons a b c hab rest ih =>
                  intro fa fb ha hb
                  obtain ⟨f, hfa, hfb⟩ := hNM_out_adj a.1 (hL_C0 a.1 (hPL a.1 a.2)) b.1 (hL_C0 b.1 (hPL b.1 b.2)) hab
                  have hsv_a : Quot.mk NM_out.vStep fa = Quot.mk NM_out.vStep f := hNM_out.2.2 fa f _ ha hfa
                  have hne : Quot.mk NM_out.vStep f ≠ Quot.mk NM_out.vStep (NM_out.t0 f) := fun hEq =>
                    G_star.adj.ne_of_adj hab (Option.some.inj (hfa.symm.trans ((clr_lab_sv hNM_out hEq).trans hfb)))
                  have hadj_q : NM_out.toMap.graph.Adj (Quot.mk NM_out.vStep f) (Quot.mk NM_out.vStep (NM_out.t0 f)) :=
                    ⟨hne, f, Or.inl ⟨rfl, rfl⟩⟩
                  obtain ⟨wk, hwk⟩ := ih (NM_out.t0 f) fb hfb hb
                  rw [hsv_a]
                  refine ⟨SimpleGraph.Walk.cons hadj_q wk, fun z hz => ?_⟩
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with rfl | hz'
                  · exact ⟨f, rfl, a.1, a.2, hfa⟩
                  · exact hwk z hz'
              exact hlift w z1 z2 hl1 hl2
            have hApp : NM_out.AppearsAround f_out ω :=
              ⟨f_out, NM_out.sameFace_refl f_out, fun j => j.1, fun _ _ h => h,
               fun j => by rw [hfout_len]; exact j.2.trans_le (le_of_eq hω_len),
               fun j => hω_lab ⟨j.1, by omega⟩⟩
            have hne_uv : C_att[i] ≠ C_att[inext] := fun h => by
              have := (List.Nodup.getElem_inj_iff hCatt_nd).mp h
              dsimp [inext] at this
              by_cases hlt : i.1 + 1 < C_att.length
              · rw [Nat.mod_eq_of_lt hlt] at this; omega
              · rw [show i.1 + 1 = C_att.length by omega, Nat.mod_self] at this; omega
            exact NodeMap.no_alternating_contacts_crosses hNM_out hχ_out hApp hK_disj
              (hK_conn P1 hP1_sub_L hP1_conn) (hK_conn P2 hP2_sub_L hP2_conn)
              ((hω_mem _).mpr ((hCatt_mem _).mp (List.getElem_mem i.2)))
              ((hω_mem _).mpr ((hCatt_mem _).mp (List.getElem_mem inext.2)))
              ((hω_mem _).mpr ((hCatt_mem _).mp hcC))
              ((hω_mem _).mpr ((hCatt_mem _).mp hdC))
              hne_uv
              (fun z hz => ⟨z, rfl, _, hu_P1, hz⟩)
              (fun z hz => ⟨z, rfl, _, hv_P1, hz⟩)
              (fun z hz => ⟨z, rfl, _, hc_P2, hz⟩)
              (fun z hz => ⟨z, rfl, _, hd_P2, hz⟩)
              hcross
        -- Part D: Align `f_in` to `f_out` (shift or reverse), paste via `NodeMap.pasteFace`, and bridge-join `V_rest`!
        obtain ⟨s₁, hs₁, hα_dir⟩ := hα_shift_Catt
        obtain ⟨s₂, hs₂, hω_dir⟩ := hω_shift_Catt
        -- Find a starting flag `x_in` on face `f_in` of `NM_in` matching `f_out` corner-by-corner!
        have halign_ex : ∃ x_in : Fin NM_in.F,
            NM_in.faceLength x_in = NM_out.faceLength f_out ∧
            NM_in.IsSimpleFace x_in ∧
            ∀ j : Fin (NM_out.faceLength f_out),
              NM_out.lab (NM_out.faceStep^[j.1] f_out) = NM_in.lab (NM_in.faceStep^[j.1] x_in) := by
          have hfl_in : NM_in.faceLength f_in = C_att.length := hfin_len.trans hCin_len
          have hfl_out : NM_out.faceLength f_out = C_att.length := hfout_len.trans hCatt_len.symm
          -- Case split on the 4 combinations of orientations `(hα_dir, hω_dir)`:
          rcases hα_dir with hαf | hαb <;> rcases hω_dir with hωf | hωb
          · -- Both forward: shift `f_in` by `(s₂ + k - s₁) % k`!
            let sh := (s₂ + C_att.length - s₁) % C_att.length
            obtain ⟨hfl_y, hS_y, hiter_y⟩ := simpleFace_shift hNM_in.1 hfin_simple sh
            refine ⟨NM_in.faceStep^[sh] f_in, by omega, hS_y, fun j => ?_⟩
            rw [hiter_y j.1, hfl_in]
            have h1 := hω_lab ⟨j.1, by omega⟩
            have h2 := (hα_lab ⟨(sh + j.1) % C_att.length, Nat.mod_lt _ (by omega)⟩).1
            rw [h1, h2]; congr 1; simp only [Fin.getElem_fin]
            rw [hωf ⟨j.1, by omega⟩, hαf ⟨(sh + j.1) % C_att.length, Nat.mod_lt _ (by omega)⟩]
            congr 1; dsimp only
            have h1' : (s₁ + ((sh + j.1) % C_att.length)) % C_att.length = (s₁ + (sh + j.1)) % C_att.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2' : (s₁ + (sh + j.1)) % C_att.length = (s₁ + (s₂ + C_att.length - s₁ + j.1)) % C_att.length := by
              dsimp [sh]; rw [Nat.add_mod s₁, Nat.add_mod ((s₂ + C_att.length - s₁) % C_att.length), Nat.mod_mod,
                ← Nat.add_mod (s₂ + C_att.length - s₁), ← Nat.add_mod s₁]
            rw [h1', h2', show s₁ + (s₂ + C_att.length - s₁ + j.1) = (s₂ + j.1) + C_att.length by omega,
                Nat.add_mod_right]
          · -- `α` forward, `ω` backward: reverse `f_in` at `(s₂ + k - s₁) % k`!
            let sh := (s₂ + C_att.length - s₁) % C_att.length
            obtain ⟨hfl_y, hS_y, hiter_y⟩ := simpleFace_reverse hNM_in.1 hfin_simple sh
            refine ⟨NM_in.t1 (NM_in.faceStep^[sh] f_in), by omega, hS_y, fun j => ?_⟩
            rw [hiter_y j.1, hfl_in, (hNM_in.2.1 _).1]
            have h1 := hω_lab ⟨j.1, by omega⟩
            have h2 := (hα_lab ⟨(sh % C_att.length + C_att.length - j.1 % C_att.length) % C_att.length, Nat.mod_lt _ (by omega)⟩).1
            rw [h1, h2]; congr 1; simp only [Fin.getElem_fin]
            rw [hωb ⟨j.1, by omega⟩, hαf ⟨_, Nat.mod_lt _ (by omega)⟩]
            congr 1; dsimp only
            have hj_lt : j.1 < C_att.length := by omega
            rw [Nat.mod_eq_of_lt hj_lt, show sh % C_att.length = sh from Nat.mod_mod _ _]
            have hsh_lt : sh < C_att.length := Nat.mod_lt _ (by omega)
            rw [Nat.add_mod s₁, Nat.mod_mod, ← Nat.add_mod]
            have hsum : (s₁ + (sh + C_att.length - j.1)) % C_att.length = (s₂ + C_att.length - j.1) % C_att.length := by
              by_cases h12 : s₁ ≤ s₂
              · have hsh_v : sh = s₂ - s₁ := by
                  dsimp [sh]; calc (s₂ + C_att.length - s₁) % C_att.length = ((s₂ - s₁) + C_att.length) % C_att.length := by congr 1; omega
                    _ = (s₂ - s₁) % C_att.length := Nat.add_mod_right _ _
                    _ = s₂ - s₁ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v]; congr 1; omega
              · have hsh_v : sh = s₂ + C_att.length - s₁ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v, show s₁ + (s₂ + C_att.length - s₁ + C_att.length - j.1) = (s₂ + C_att.length - j.1) + C_att.length by omega,
                    Nat.add_mod_right]
            exact hsum.symm
          · -- `α` backward, `ω` forward: reverse `f_in` at `(s₁ + k - s₂) % k`!
            let sh := (s₁ + C_att.length - s₂) % C_att.length
            obtain ⟨hfl_y, hS_y, hiter_y⟩ := simpleFace_reverse hNM_in.1 hfin_simple sh
            refine ⟨NM_in.t1 (NM_in.faceStep^[sh] f_in), by omega, hS_y, fun j => ?_⟩
            rw [hiter_y j.1, hfl_in, (hNM_in.2.1 _).1]
            have h1 := hω_lab ⟨j.1, by omega⟩
            have h2 := (hα_lab ⟨(sh % C_att.length + C_att.length - j.1 % C_att.length) % C_att.length, Nat.mod_lt _ (by omega)⟩).1
            rw [h1, h2]; congr 1; simp only [Fin.getElem_fin]
            rw [hωf ⟨j.1, by omega⟩, hαb ⟨_, Nat.mod_lt _ (by omega)⟩]
            congr 1; dsimp only
            have hj_lt : j.1 < C_att.length := by omega
            rw [Nat.mod_eq_of_lt hj_lt, show sh % C_att.length = sh from Nat.mod_mod _ _]
            have hsh_lt : sh < C_att.length := Nat.mod_lt _ (by omega)
            by_cases hjs : j.1 ≤ sh
            · have hm : (sh + C_att.length - j.1) % C_att.length = sh - j.1 := by
                calc (sh + C_att.length - j.1) % C_att.length = ((sh - j.1) + C_att.length) % C_att.length := by congr 1; omega
                  _ = (sh - j.1) % C_att.length := Nat.add_mod_right _ _
                  _ = sh - j.1 := Nat.mod_eq_of_lt (by omega)
              rw [hm]
              by_cases h21 : s₂ ≤ s₁
              · have hsh_v : sh = s₁ - s₂ := by
                  dsimp [sh]; calc (s₁ + C_att.length - s₂) % C_att.length = ((s₁ - s₂) + C_att.length) % C_att.length := by congr 1; omega
                    _ = (s₁ - s₂) % C_att.length := Nat.add_mod_right _ _
                    _ = s₁ - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v, show s₁ + C_att.length - (s₁ - s₂ - j.1) = (s₂ + j.1) + C_att.length by omega, Nat.add_mod_right]
              · have hsh_v : sh = s₁ + C_att.length - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v]; congr 1; omega
            · have hm : (sh + C_att.length - j.1) % C_att.length = sh + C_att.length - j.1 := Nat.mod_eq_of_lt (by omega)
              rw [hm]
              by_cases h21 : s₂ ≤ s₁
              · have hsh_v : sh = s₁ - s₂ := by
                  dsimp [sh]; calc (s₁ + C_att.length - s₂) % C_att.length = ((s₁ - s₂) + C_att.length) % C_att.length := by congr 1; omega
                    _ = (s₁ - s₂) % C_att.length := Nat.add_mod_right _ _
                    _ = s₁ - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v]; congr 1; omega
              · have hsh_v : sh = s₁ + C_att.length - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v, show s₂ + j.1 = (s₂ + j.1 - C_att.length) + C_att.length by omega, Nat.add_mod_right]
                congr 1; omega
          · -- Both backward: shift `f_in` by `(s₁ + k - s₂) % k`!
            let sh := (s₁ + C_att.length - s₂) % C_att.length
            obtain ⟨hfl_y, hS_y, hiter_y⟩ := simpleFace_shift hNM_in.1 hfin_simple sh
            refine ⟨NM_in.faceStep^[sh] f_in, by omega, hS_y, fun j => ?_⟩
            rw [hiter_y j.1, hfl_in]
            have h1 := hω_lab ⟨j.1, by omega⟩
            have h2 := (hα_lab ⟨(sh + j.1) % C_att.length, Nat.mod_lt _ (by omega)⟩).1
            rw [h1, h2]; congr 1; simp only [Fin.getElem_fin]
            rw [hωb ⟨j.1, by omega⟩, hαb ⟨(sh + j.1) % C_att.length, Nat.mod_lt _ (by omega)⟩]
            congr 1; dsimp only
            have hj_lt : j.1 < C_att.length := by omega
            have hsh_lt : sh < C_att.length := Nat.mod_lt _ (by omega)
            by_cases hsum : sh + j.1 < C_att.length
            · rw [Nat.mod_eq_of_lt hsum]
              by_cases h21 : s₂ ≤ s₁
              · have hsh_v : sh = s₁ - s₂ := by
                  dsimp [sh]; calc (s₁ + C_att.length - s₂) % C_att.length = ((s₁ - s₂) + C_att.length) % C_att.length := by congr 1; omega
                    _ = (s₁ - s₂) % C_att.length := Nat.add_mod_right _ _
                    _ = s₁ - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v]; congr 1; omega
              · have hsh_v : sh = s₁ + C_att.length - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v, show s₂ + C_att.length - j.1 = (s₂ - j.1) + C_att.length by omega, Nat.add_mod_right]
                congr 1; omega
            · have hm : (sh + j.1) % C_att.length = sh + j.1 - C_att.length := by
                calc (sh + j.1) % C_att.length = ((sh + j.1 - C_att.length) + C_att.length) % C_att.length := by congr 1; omega
                  _ = (sh + j.1 - C_att.length) % C_att.length := Nat.add_mod_right _ _
                  _ = sh + j.1 - C_att.length := Nat.mod_eq_of_lt (by omega)
              rw [hm]
              by_cases h21 : s₂ ≤ s₁
              · have hsh_v : sh = s₁ - s₂ := by
                  dsimp [sh]; calc (s₁ + C_att.length - s₂) % C_att.length = ((s₁ - s₂) + C_att.length) % C_att.length := by congr 1; omega
                    _ = (s₁ - s₂) % C_att.length := Nat.add_mod_right _ _
                    _ = s₁ - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v, show s₁ + C_att.length - (s₁ - s₂ + j.1 - C_att.length) =
                    (s₂ + C_att.length - j.1) + C_att.length by omega, Nat.add_mod_right]
              · have hsh_v : sh = s₁ + C_att.length - s₂ := Nat.mod_eq_of_lt (by omega)
                rw [hsh_v]; congr 1; omega
        obtain ⟨x_in, hx_len, hx_simp, hx_match⟩ := halign_ex
        have hshared : ∀ v, NM_out.IsNode v → NM_in.IsNode v →
            ∃ j : Fin (NM_out.faceLength f_out), NM_out.lab (NM_out.faceStep^[j.1] f_out) = some v := by
          intro v ⟨z1, hz1⟩ ⟨z2, hz2⟩
          have hv1 := hNM_out_lab z1 v hz1
          have hv2 := ((NodeMap.restrictLab_eq_some_iff (fun x => x ∈ B ∨ x ∈ S_att)).mp hz2).2
          have hvS : v ∈ S_att := hv2.resolve_left (hC0_notB v hv1).2
          have hvω : v ∈ ω := (hω_mem v).mpr hvS
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvω
          exact ⟨⟨j, by omega⟩, hω_lab ⟨j, by omega⟩⟩
        obtain ⟨hPval, hPχ, hPL, hPR⟩ :=
          NM_out.pasteFace_props hNM_out hNM_in hx_len.symm hfout_simp hx_simp hx_match hshared
        let P_main := NM_out.pasteFace NM_in f_out x_in hNM_out.1 hNM_in.1 hx_len.symm hx_simp
        -- Finally, bridge-join `P_main` with `G_out` on `V_rest := Finset.range G.n \ (B ∪ C_0.erase G.n)`!
        let V_rest : Finset ℕ := Finset.range G.n \ (B ∪ C_0.erase G.n)
        have hPmain_disj_rest : ∀ v ∈ V_rest, ¬ P_main.IsNode v := by
          intro v hv ⟨z, hz⟩
          have hv_not := (Finset.mem_sdiff.mp hv).2
          dsimp [P_main, NodeMap.pasteFace] at hz
          cases he : Map.pasteEquiv NM_out.toMap NM_in.toMap f_out x_in z with
          | inl p =>
            rw [he] at hz
            exact hv_not (Finset.mem_union_right _ (hNM_out_lab p.1 v hz))
          | inr p =>
            rw [he] at hz
            rcases ((NodeMap.restrictLab_eq_some_iff _).mp hz).2 with h1 | h2
            · exact hv_not (Finset.mem_union_left _ h1)
            · exact hv_not (Finset.mem_union_right _ (hS_C0 h2))
        have hPχ2 : P_main.eulerChar = 2 := by
          have h1 : NM_out.eulerChar = 2 := hχ_out
          have h2 : NM_in.eulerChar = 2 := hχ_in1
          dsimp [P_main]; omega
        obtain ⟨NM_all, hNM_all, hχ_all, hMain_edges, hRest_edges⟩ :=
          P_main.join_disjoint_planar hPval hPχ2 hGout_val hGout_plan
            (S := V_rest) (fun v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1) hPmain_disj_rest
        refine embedsIn_sphere_of_realizing_nodeMap hG hNM_all hχ_all fun u v huv => ?_
        obtain ⟨hu_lt, hv_lt⟩ := hadj_lt huv
        by_cases hBuv : u ∈ B ∨ v ∈ B
        · -- Edge incident to `B`: realized in `NM_in`, hence in `P_main`, hence in `NM_all`!
          obtain ⟨z0, hz0u, hz0v⟩ := hNM_in0_B u v hBuv huv
          have hkeep_z0 : NM_in0.SameFaceSide C_in f_B z0 ∨ NM_in0.OnCycle C_in z0 := by
            rcases hBuv with huB | hvB
            · exact Or.inl (hB_sameSide z0 u huB hz0u)
            · exact Or.inl (Relation.EqvGen.trans _ (NM_in0.t0 z0) _
                (hB_sameSide (NM_in0.t0 z0) v hvB hz0v) (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hNM_in0.1.t0_t0 z0).symm))))
          have hu_in : u ∈ B ∨ u ∈ S_att := by
            by_cases huB : u ∈ B; exact Or.inl huB
            exact Or.inr (hedge_B_out (hBuv.resolve_left huB) huB huv.symm)
          have hv_in : v ∈ B ∨ v ∈ S_att := by
            by_cases hvB : v ∈ B; exact Or.inl hvB
            exact Or.inr (hedge_B_out (hBuv.resolve_right hvB) hvB huv)
          let z1 := e_i ⟨z0, hkeep_z0⟩
          have hz1u : NM_in.lab z1 = some u :=
            (NodeMap.restrictLab_eq_some_iff _).mpr ⟨(hei_lab _).trans hz0u, hu_in⟩
          have hz1v : NM_in.lab (NM_in.t0 z1) = some v := by
            have ht0 := hei_t0 ⟨z0, hkeep_z0⟩
            have hl := hei_lab (e_i.symm (NM_in1.t0 z1))
            simp only [Equiv.apply_symm_apply] at hl
            exact (NodeMap.restrictLab_eq_some_iff _).mpr ⟨hl.trans (by rw [ht0, hz0v]), hv_in⟩
          obtain ⟨z2, hz2u, hz2v⟩ := hPR z1
          obtain ⟨z3, hz3u, hz3v⟩ := hMain_edges z2
          exact ⟨z3, hz3u.trans (hz2u.trans hz1u), hz3v.trans (hz2v.trans hz1v)⟩
        · -- Both `u, v ∉ B`: either both in `C_0.erase G.n` or both in `V_rest`!
          push Not at hBuv
          have huv_out : G_out.adj.Adj u v := residualGraph_adj_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, hBuv.1⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hBuv.2⟩, huv⟩
          have huv_Gs : G_star.adj.Adj u v := (hGs_adj_iff u v).mpr (Or.inl huv_out)
          by_cases huC0 : u ∈ C_0.erase G.n
          · have hvC0 : v ∈ C_0.erase G.n := Finset.mem_erase.mpr ⟨by omega,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                (Finset.mem_filter.mp (Finset.mem_erase.mp huC0).2).2.trans huv_Gs.reachable⟩⟩
            obtain ⟨z1, hz1u, hz1v⟩ := hNM_out_adj u huC0 v hvC0 huv_Gs
            obtain ⟨z2, hz2u, hz2v⟩ := hPL z1
            obtain ⟨z3, hz3u, hz3v⟩ := hMain_edges z2
            exact ⟨z3, hz3u.trans (hz2u.trans hz1u), hz3v.trans (hz2v.trans hz1v)⟩
          · have hv_notC0 : v ∉ C_0.erase G.n := fun hvC0 => huC0 (Finset.mem_erase.mpr ⟨by omega,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                (Finset.mem_filter.mp (Finset.mem_erase.mp hvC0).2).2.trans huv_Gs.symm.reachable⟩⟩)
            have huR : u ∈ V_rest := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt,
              fun h => by rcases Finset.mem_union.mp h with h1 | h2; exact hBuv.1 h1; exact huC0 h2⟩
            have hvR : v ∈ V_rest := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt,
              fun h => by rcases Finset.mem_union.mp h with h1 | h2; exact hBuv.2 h1; exact hv_notC0 h2⟩
            exact hRest_edges u v huR hvR huv_out

/-! ## Section 3: Marked concentric perimeters and clean separating cycle -/

/-- Auxiliary: if `grid R C` has a `p × p` grid minor model `M_g`, `φ : ℕ → ℕ` is an injective
adjacency-preserving map from `grid R C` into `grid h' h'` avoiding `bad`, and `M_in` is a
`grid h' h'` minor model in `F` with `x ∈ M_in.branchSet bad`, then composing them gives a
`grid p p` minor model in `F - x` (and rooted in `W` if each `M_g`-branch hits a `W`-marked
`M_in`-branch). -/
private theorem compose_grid_hom_minor {R C h' p bad x : ℕ} {F : Graph}
    {M_g M_in : MinorModel} {φ : ℕ → ℕ} {W : Finset ℕ}
    (hMg : M_g.IsModel (grid p p) (grid R C))
    (hMin : M_in.IsModel (grid h' h') F)
    (hφ_lt : ∀ u < R * C, φ u < h' * h')
    (hφ_inj : ∀ u < R * C, ∀ v < R * C, φ u = φ v → u = v)
    (hφ_adj : ∀ u v, (grid R C).adj.Adj u v → (grid h' h').adj.Adj (φ u) (φ v))
    (hφ_bad : ∀ u < R * C, φ u ≠ bad)
    (hbad_lt : bad < h' * h')
    (hx_bad : x ∈ M_in.branchSet bad)
    (hroot_hit : ∀ z : Fin (p * p), ∃ u ∈ M_g.branchSet z.1, ∃ w ∈ M_in.branchSet (φ u), w ∈ W) :
    ∃ M_out : MinorModel,
      M_out.IsModel (grid p p) (residualGraph F (Finset.range F.n \ {x})) ∧
      M_out.IsRootedIn (grid p p) (W : Set ℕ) := by
  classical
  let Fx := residualGraph F (Finset.range F.n \ {x})
  have hMin_adj : ∀ {g₁ g₂ : ℕ}, (grid h' h').adj.Adj g₁ g₂ →
      ∃ a ∈ M_in.branchSet g₁, ∃ b ∈ M_in.branchSet g₂, F.adj.Adj a b := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hMin.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid h' h' _ (List.getElem_mem hk)
    change a ∈ M_in.branchSet ((grid h' h').edges[k]'hk).1 at ha
    change b ∈ M_in.branchSet ((grid h' h').edges[k]'hk).2 at hb
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      have hab : a ≠ b := fun hEq => Set.disjoint_left.mp
        (hMin.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) ha (hEq ▸ hb)
      exact ⟨a, ha, b, hb, ⟨hab, F.edge ⟨M_in.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at ha; rw [h2] at hb
      have hba : b ≠ a := fun hEq => Set.disjoint_left.mp
        (hMin.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hb (hEq ▸ ha)
      exact ⟨b, hb, a, ha, ⟨hba, F.edge ⟨M_in.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  have hMg_adj : ∀ {z₁ z₂ : ℕ}, (grid p p).adj.Adj z₁ z₂ →
      ∃ u₁ ∈ M_g.branchSet z₁, ∃ u₂ ∈ M_g.branchSet z₂, (grid R C).adj.Adj u₁ u₂ := by
    intro z₁ z₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, u₁, hu₁, u₂, hu₂, hjoin⟩ := hMg.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid p p _ (List.getElem_mem hk)
    change u₁ ∈ M_g.branchSet ((grid p p).edges[k]'hk).1 at hu₁
    change u₂ ∈ M_g.branchSet ((grid p p).edges[k]'hk).2 at hu₂
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hu₁; rw [h2] at hu₂
      have hu12 : u₁ ≠ u₂ := fun hEq => Set.disjoint_left.mp
        (hMg.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) hu₁ (hEq ▸ hu₂)
      exact ⟨u₁, hu₁, u₂, hu₂, ⟨hu12, (grid R C).edge ⟨M_g.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at hu₁; rw [h2] at hu₂
      have hu21 : u₂ ≠ u₁ := fun hEq => Set.disjoint_left.mp
        (hMg.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hu₂ (hEq ▸ hu₁)
      exact ⟨u₂, hu₂, u₁, hu₁, ⟨hu21, (grid R C).edge ⟨M_g.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  let brList : List (List ℕ) := List.ofFn fun z : Fin (p * p) =>
    ((M_g.branch.getD z.1 []).flatMap fun u => M_in.branch.getD (φ u) []).dedup
  have hbr_mem : ∀ z (hz : z < p * p) (v : ℕ),
      v ∈ brList.getD z [] ↔ ∃ u ∈ M_g.branchSet z, v ∈ M_in.branchSet (φ u) := by
    intro z hz v
    have hlen : z < brList.length := by simp [brList, hz]
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [brList, List.getElem_ofFn, List.mem_dedup, List.mem_flatMap, MinorModel.branchSet, Set.mem_ofPred_eq]
  have hbr_no_x : ∀ z < p * p, ∀ v, v ∈ brList.getD z [] → v ∈ Finset.range F.n \ {x} := by
    intro z hz v hv
    obtain ⟨u, hu, hv_in⟩ := (hbr_mem z hz v).mp hv
    have hu_lt : u < R * C := hMg.2.2.1 z hz u hu
    have hv_lt : v < F.n := hMin.2.2.1 (φ u) (hφ_lt u hu_lt) v hv_in
    have hv_ne : v ≠ x := fun hEq => Set.disjoint_left.mp
      (hMin.2.2.2.2.1 (φ u) (hφ_lt u hu_lt) bad hbad_lt (hφ_bad u hu_lt)) hv_in (hEq ▸ hx_bad)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, Finset.notMem_singleton.mpr hv_ne⟩
  -- For each edge `j` of `grid p p`, choose an edge index `< Fx.m` joining the two branches.
  have hedge_ex : ∀ j : Fin (grid p p).m,
      ∃ eIdx : Fin Fx.m,
        ∃ a ∈ brList.getD ((grid p p).edge j).1 [],
          ∃ b ∈ brList.getD ((grid p p).edge j).2 [],
            Joins (Fx.edge eIdx) a b := by
    intro j
    have hlt := grid_isValid p p _ (List.getElem_mem j.2)
    have hne : ((grid p p).edge j).1 ≠ ((grid p p).edge j).2 :=
      (grid_isSimple p p).2.1 _ (List.getElem_mem j.2)
    have hadj_p : (grid p p).adj.Adj ((grid p p).edge j).1 ((grid p p).edge j).2 :=
      ⟨hne, (grid p p).edge j, List.getElem_mem j.2, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hadj_RC⟩ := hMg_adj hadj_p
    obtain ⟨a, ha, b, hb, hadj_F⟩ := hMin_adj (hφ_adj u₁ u₂ hadj_RC)
    have ha_br : a ∈ brList.getD ((grid p p).edge j).1 [] := (hbr_mem _ hlt.1 a).mpr ⟨u₁, hu₁, ha⟩
    have hb_br : b ∈ brList.getD ((grid p p).edge j).2 [] := (hbr_mem _ hlt.2 b).mpr ⟨u₂, hu₂, hb⟩
    have hadj_Fx : Fx.adj.Adj a b :=
      residualGraph_adj_iff.mpr ⟨hbr_no_x _ hlt.1 a ha_br, hbr_no_x _ hlt.2 b hb_br, hadj_F⟩
    obtain ⟨_, e, he, hJ⟩ := hadj_Fx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨idx, hidx⟩, a, ha_br, b, hb_br, hJ⟩
  let M_out : MinorModel :=
    { branch := brList
      edge := List.ofFn fun j : Fin (grid p p).m => (hedge_ex j).choose.1 }
  have hMout_br : ∀ z < p * p, ∀ v, v ∈ M_out.branchSet z ↔ ∃ u ∈ M_g.branchSet z, v ∈ M_in.branchSet (φ u) :=
    fun z hz v => hbr_mem z hz v
  refine ⟨M_out, ⟨by simp [M_out, brList, grid], by simp [M_out], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz v hv
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hbr_no_x z hz v hv)).1
  · intro z hz
    obtain ⟨⟨u₀, hu₀⟩⟩ := (hMg.2.2.2.1 z hz).nonempty
    have hu₀_lt : u₀ < R * C := hMg.2.2.1 z hz u₀ hu₀
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hMin.2.2.2.1 (φ u₀) (hφ_lt u₀ hu₀_lt)).nonempty
    refine { nonempty := ⟨⟨v₀, (hMout_br z hz v₀).mpr ⟨u₀, hu₀, hv₀⟩⟩⟩, preconnected := fun a b => ?_ }
    obtain ⟨ua, hua, hva⟩ := (hMout_br z hz a.1).mp a.2
    obtain ⟨ub, hub, hvb⟩ := (hMout_br z hz b.1).mp b.2
    -- Helper: any two vertices in the same `M_in.branchSet (φ u)` (`u ∈ M_g.branchSet z`) are reachable in `Fx[M_out.branchSet z]`.
    have hsame_u : ∀ u (hu : u ∈ M_g.branchSet z) (v₁ v₂ : ℕ)
        (hv1 : v₁ ∈ M_in.branchSet (φ u)) (hv2 : v₂ ∈ M_in.branchSet (φ u)),
        (Fx.adj.induce (M_out.branchSet z)).Reachable
          ⟨v₁, (hMout_br z hz v₁).mpr ⟨u, hu, hv1⟩⟩ ⟨v₂, (hMout_br z hz v₂).mpr ⟨u, hu, hv2⟩⟩ := by
      intro u hu v₁ v₂ hv1 hv2
      have hu_lt : u < R * C := hMg.2.2.1 z hz u hu
      obtain ⟨w⟩ := (hMin.2.2.2.1 (φ u) (hφ_lt u hu_lt)).preconnected ⟨v₁, hv1⟩ ⟨v₂, hv2⟩
      let hom : (F.adj.induce (M_in.branchSet (φ u))) →g (Fx.adj.induce (M_out.branchSet z)) :=
        { toFun := fun t => ⟨t.1, (hMout_br z hz t.1).mpr ⟨u, hu, t.2⟩⟩
          map_rel' := fun {r t} hrt => residualGraph_adj_iff.mpr
            ⟨hbr_no_x z hz r.1 ((hMout_br z hz r.1).mpr ⟨u, hu, r.2⟩),
             hbr_no_x z hz t.1 ((hMout_br z hz t.1).mpr ⟨u, hu, t.2⟩), hrt⟩ }
      exact ⟨w.map hom⟩
    obtain ⟨q⟩ := (hMg.2.2.2.1 z hz).preconnected ⟨ua, hua⟩ ⟨ub, hub⟩
    have hlift : ∀ {u₁ u₂ : {u // u ∈ M_g.branchSet z}}
        (walk : ((grid R C).adj.induce (M_g.branchSet z)).Walk u₁ u₂)
        (v₁ v₂ : ℕ) (hv1 : v₁ ∈ M_in.branchSet (φ u₁.1)) (hv2 : v₂ ∈ M_in.branchSet (φ u₂.1)),
        (Fx.adj.induce (M_out.branchSet z)).Reachable
          ⟨v₁, (hMout_br z hz v₁).mpr ⟨u₁.1, u₁.2, hv1⟩⟩ ⟨v₂, (hMout_br z hz v₂).mpr ⟨u₂.1, u₂.2, hv2⟩⟩ := by
      intro u₁ u₂ walk
      induction walk with
      | @nil u => intro v₁ v₂ hv1 hv2; exact hsame_u u.1 u.2 v₁ v₂ hv1 hv2
      | @cons u₁ u₂ u₃ hu12 rest ih =>
        intro v₁ v₃ hv1 hv3
        obtain ⟨c₁, hc₁, c₂, hc₂, hadj_c⟩ := hMin_adj (hφ_adj u₁.1 u₂.1 hu12)
        have hstep : (Fx.adj.induce (M_out.branchSet z)).Adj
            ⟨c₁, (hMout_br z hz c₁).mpr ⟨u₁.1, u₁.2, hc₁⟩⟩
            ⟨c₂, (hMout_br z hz c₂).mpr ⟨u₂.1, u₂.2, hc₂⟩⟩ :=
          residualGraph_adj_iff.mpr
            ⟨hbr_no_x z hz c₁ ((hMout_br z hz c₁).mpr ⟨u₁.1, u₁.2, hc₁⟩),
             hbr_no_x z hz c₂ ((hMout_br z hz c₂).mpr ⟨u₂.1, u₂.2, hc₂⟩), hadj_c⟩
        exact ((hsame_u u₁.1 u₁.2 v₁ c₁ hv1 hc₁).trans hstep.reachable).trans (ih c₂ v₃ hc₂ hv3)
    exact hlift q a.1 b.1 hva hvb
  · intro z₁ hz₁ z₂ hz₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    obtain ⟨u₁, hu₁, hv1'⟩ := (hMout_br z₁ hz₁ v).mp hv1
    obtain ⟨u₂, hu₂, hv2'⟩ := (hMout_br z₂ hz₂ v).mp hv2
    have hu1_lt : u₁ < R * C := hMg.2.2.1 z₁ hz₁ u₁ hu₁
    have hu2_lt : u₂ < R * C := hMg.2.2.1 z₂ hz₂ u₂ hu₂
    have hφ_eq : φ u₁ = φ u₂ := by
      by_contra hne_φ
      exact Set.disjoint_left.mp (hMin.2.2.2.2.1 _ (hφ_lt u₁ hu1_lt) _ (hφ_lt u₂ hu2_lt) hne_φ) hv1' hv2'
    have hu_eq : u₁ = u₂ := hφ_inj u₁ hu1_lt u₂ hu2_lt hφ_eq
    exact Set.disjoint_left.mp (hMg.2.2.2.2.1 z₁ hz₁ z₂ hz₂ hne) hu₁ (hu_eq ▸ hu₂)
  · intro j
    have hlen : j.1 < M_out.edge.length := by simp [M_out]
    have hget : M_out.edge.getD j.1 0 = (hedge_ex j).choose.1 := by
      rw [List.getD_eq_getElem _ _ hlen]; simp [M_out]
    refine ⟨by rw [hget]; exact (hedge_ex j).choose.2, ?_⟩
    obtain ⟨a, ha, b, hb, hJ⟩ := (hedge_ex j).choose_spec
    have hfin : (⟨M_out.edge.getD j.1 0, by rw [hget]; exact (hedge_ex j).choose.2⟩ : Fin Fx.m) = (hedge_ex j).choose :=
      Fin.ext hget
    exact ⟨a, ha, b, hb, by rw [hfin]; exact hJ⟩
  · intro z hz
    obtain ⟨u, hu, w, hw_in, hwW⟩ := hroot_hit ⟨z, hz⟩
    exact ⟨w, (hMout_br z hz w).mpr ⟨u, hu, hw_in⟩, hwW⟩

/-- Uniform half-rectangle embedding of `grid c' h'` into `grid h' h'` (`h' = 2 * c' + 1`) for the
4 orientations `s : Fin 4` (North, South, West, East), always avoiding the centre `(c', c')`. -/
private theorem grid_half_rect_hom {c' h' : ℕ} (hh' : h' = 2 * c' + 1) (s : Fin 4) :
    ∃ φ : ℕ → ℕ,
      (∀ r < c', ∀ col < h', φ (gridVertex h' r col) =
        match s.1 with
        | 0 => gridVertex h' r col
        | 1 => gridVertex h' (h' - 1 - r) col
        | 2 => gridVertex h' col r
        | _ => gridVertex h' col (h' - 1 - r)) ∧
      (∀ u < c' * h', φ u < h' * h') ∧
      (∀ u < c' * h', ∀ v < c' * h', φ u = φ v → u = v) ∧
      (∀ u v, (grid c' h').adj.Adj u v → (grid h' h').adj.Adj (φ u) (φ v)) ∧
      (∀ u < c' * h', φ u ≠ gridVertex h' c' c') := by
  have hs4 : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 3 := by have := s.2; omega
  have hh'_pos : 0 < h' := by omega
  let φ : ℕ → ℕ := fun u =>
    let r := u / h'
    let col := u % h'
    if s.1 = 0 then gridVertex h' r col
    else if s.1 = 1 then gridVertex h' (h' - 1 - r) col
    else if s.1 = 2 then gridVertex h' col r
    else gridVertex h' col (h' - 1 - r)
  have hφ_gc : ∀ r < c', ∀ col < h', φ (gridVertex h' r col) =
      match s.1 with
      | 0 => gridVertex h' r col
      | 1 => gridVertex h' (h' - 1 - r) col
      | 2 => gridVertex h' col r
      | _ => gridVertex h' col (h' - 1 - r) := by
    intro r _ col hcol
    have hdiv : gridVertex h' r col / h' = r := by
      unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_div hh'_pos, Nat.div_eq_of_lt hcol, Nat.add_zero]
    have hmod : gridVertex h' r col % h' = col := by
      unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]
    dsimp only [φ]; rw [hdiv, hmod]
    rcases hs4 with h | h | h | h <;> rw [h] <;> rfl
  have hdiv_lt : ∀ u < c' * h', u / h' < c' := fun u hu => (Nat.div_lt_iff_lt_mul hh'_pos).mpr hu
  have hmod_lt : ∀ u, u % h' < h' := fun u => Nat.mod_lt u hh'_pos
  have hsub_lt : ∀ q < c', h' - 1 - q < h' := fun q hq => by omega
  have hφ_lt : ∀ u < c' * h', φ u < h' * h' := by
    intro u hu
    have hr := hdiv_lt u hu; have hc := hmod_lt u
    have hsub := hsub_lt (u / h') hr
    rcases hs4 with h0 | h1 | h2 | h3
    · simp only [φ, h0, ↓reduceIte]; exact gridVertex_lt (by omega) hc
    · simp only [φ, h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; exact gridVertex_lt hsub hc
    · simp only [φ, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; exact gridVertex_lt hc (by omega)
    · simp only [φ, h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]; exact gridVertex_lt hc hsub
  have hφ_inj : ∀ u < c' * h', ∀ v < c' * h', φ u = φ v → u = v := by
    intro u hu v hv hEq
    have hru := hdiv_lt u hu; have hcu := hmod_lt u
    have hrv := hdiv_lt v hv; have hcv := hmod_lt v
    have hsu := hsub_lt (u / h') hru; have hsv' := hsub_lt (v / h') hrv
    have hrc : u / h' = v / h' ∧ u % h' = v % h' := by
      rcases hs4 with h0 | h1 | h2 | h3
      · simp only [φ, h0, ↓reduceIte] at hEq; exact gridVertex_inj hcu hcv hEq
      · simp only [φ, h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hEq; have h := gridVertex_inj hcu hcv hEq; omega
      · simp only [φ, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hEq
        have h := gridVertex_inj (by omega : u / h' < h') (by omega : v / h' < h') hEq; exact ⟨h.2, h.1⟩
      · simp only [φ, h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hEq
        have h := gridVertex_inj hsu hsv' hEq; omega
    rw [← Nat.div_add_mod u h', ← Nat.div_add_mod v h', hrc.1, hrc.2]
  have hφ_adj : ∀ u v, (grid c' h').adj.Adj u v → (grid h' h').adj.Adj (φ u) (φ v) := by
    have hdir : ∀ u v, (u, v) ∈ (grid c' h').edges → (grid h' h').adj.Adj (φ u) (φ v) := by
      intro u v he
      simp only [grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at he
      rcases he with ⟨r, hr, col, hcol, hEq⟩ | ⟨r, hr, col, hcol, hEq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [hφ_gc r hr col (by omega), hφ_gc r hr (col + 1) (by omega)]
        rcases hs4 with h0 | h1 | h2 | h3
        · rw [h0]; exact grid_adj_horiz (by omega) (by omega)
        · rw [h1]; exact grid_adj_horiz (by omega) (by omega)
        · rw [h2]; exact grid_adj_vert (by omega) (by omega)
        · rw [h3]; exact grid_adj_vert (by omega) (by omega)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [hφ_gc r (by omega) col hcol, hφ_gc (r + 1) (by omega) col hcol]
        rcases hs4 with h0 | h1 | h2 | h3
        · rw [h0]; exact grid_adj_vert (by omega) (by omega)
        · rw [h1, show h' - 1 - r = (h' - 1 - (r + 1)) + 1 by omega]; exact (grid_adj_vert (by omega) (by omega)).symm
        · rw [h2]; exact grid_adj_horiz (by omega) (by omega)
        · rw [h3, show h' - 1 - r = (h' - 1 - (r + 1)) + 1 by omega]; exact (grid_adj_horiz (by omega) (by omega)).symm
    intro u v ⟨_, e, he, hJ⟩
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdir _ _ he
    · exact (hdir _ _ he).symm
  have hφ_bad : ∀ u < c' * h', φ u ≠ gridVertex h' c' c' := by
    intro u hu hEq
    have hr := hdiv_lt u hu; have hc := hmod_lt u
    have hsu := hsub_lt (u / h') hr
    rcases hs4 with h0 | h1 | h2 | h3
    · simp only [φ, h0, ↓reduceIte] at hEq; have h := gridVertex_inj hc (by omega : c' < h') hEq; omega
    · simp only [φ, h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hEq; have h := gridVertex_inj hc (by omega : c' < h') hEq; omega
    · simp only [φ, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hEq
      have h := gridVertex_inj (by omega : u / h' < h') (by omega : c' < h') hEq; omega
    · simp only [φ, h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hEq
      have h := gridVertex_inj hsu (by omega : c' < h') hEq; omega
  exact ⟨φ, hφ_gc, hφ_lt, hφ_inj, hφ_adj, hφ_bad⟩

/-- **Clean concentric perimeter via Lemma 9.3** (Lemma 9.4, Section 9):
if no `p × p` grid minor model in `F - x` is rooted in `W`, then among the `4p²` concentric
perimeters `K_r` (`p + 1 ≤ r ≤ p + 4p²`) of `hit.M`, at least one misses `W` completely. -/
private theorem exists_clean_concentric_perimeter {p y x : ℕ} {F Q : Graph}
    (hp : 1 ≤ p)
    (hit : SquareGridHit p Q y x)
    {M_in : MinorModel}
    (hMin : M_in.IsModel (grid (hParam p - 2) (hParam p - 2)) F)
    (hMin_br : ∀ r < hParam p - 2, ∀ c < hParam p - 2,
      M_in.branchSet (gridVertex (hParam p - 2) r c) =
        hit.M.branchSet (gridVertex (hParam p) (r + 1) (c + 1)))
    {W : Finset ℕ}
    (hno_grid : ¬ ∃ M_p : MinorModel,
      M_p.IsModel (grid p p) (residualGraph F (Finset.range F.n \ {x})) ∧
      M_p.IsRootedIn (grid p p) (W : Set ℕ)) :
    ∃ (r : ℕ) (_ : p + 1 ≤ r) (_ : r ≤ p + 4 * p * p)
      (K : PhysicalPerimeter Q (hParam p) r hit.M),
      ∀ v ∈ K.verts, v ∉ W := by
  classical
  let h := hParam p
  let h' := h - 2
  let c := gridCenterRow p
  let c' := c - 1
  have h84 : 8 * p * p = 2 * (4 * p * p) := by
    rw [show (8 : ℕ) = 2 * 4 by rfl]; simp only [Nat.mul_assoc]
  have hh_eq : h = 2 * c + 1 := hParam_eq p
  have hh'_eq : h' = 2 * c' + 1 := by dsimp only [h', c', c, h]; unfold hParam gridCenterRow; omega
  have hc'_eq : c' = 4 * p * p + p + 1 := by dsimp only [c', c]; unfold gridCenterRow; omega
  have hring_ok : ∀ t : Fin (4 * p * p), 2 * (p + 1 + t.1) + 3 ≤ h := fun t => by
    have ht := t.2; dsimp only [h]; unfold hParam; omega
  -- Choose one perimeter cycle in the original graph `K_t` for each `t : Fin (4 * p * p)`.
  let K_of (t : Fin (4 * p * p)) : PhysicalPerimeter Q h (p + 1 + t.1) hit.M :=
    (exists_physicalPerimeter (hring_ok t) hit.hM).some
  by_contra hnone
  push Not at hnone
  have hhit : ∀ t : Fin (4 * p * p), ∃ v ∈ (K_of t).verts, v ∈ W := fun t =>
    hnone (p + 1 + t.1) (by omega) (by have := t.2; omega) (K_of t)
  -- For each `t`, locate its `W`-mark on one of the 4 sides of cycle `p + t.1` in `grid h' h'`.
  have hmark_ex : ∀ t : Fin (4 * p * p),
      ∃ (s : Fin 4) (row' col' : ℕ),
        p + t.1 ≤ row' ∧ row' ≤ h' - 1 - (p + t.1) ∧
        p + t.1 ≤ col' ∧ col' ≤ h' - 1 - (p + t.1) ∧
        (match s.1 with
         | 0 => row' = p + t.1
         | 1 => row' = h' - 1 - (p + t.1)
         | 2 => col' = p + t.1
         | _ => col' = h' - 1 - (p + t.1)) ∧
        ∃ w ∈ M_in.branchSet (gridVertex h' row' col'), w ∈ W := by
    intro t
    obtain ⟨w, hwK, hwW⟩ := hhit t
    obtain ⟨k, hk⟩ := (K_of t).verts_mem_iff.mp hwK
    have hw_br : w ∈ hit.M.branchSet (ringVert h (p + 1 + t.1) k.1) := (K_of t).seg_in_branch k w hk
    have hbd := ringCoord_bounds (hring_ok t) k.2
    let row := (ringCoord h (p + 1 + t.1) k.1).1
    let col := (ringCoord h (p + 1 + t.1) k.1).2
    change p + 1 + t.1 ≤ row ∧ row ≤ h - 1 - (p + 1 + t.1) ∧
      p + 1 + t.1 ≤ col ∧ col ≤ h - 1 - (p + 1 + t.1) ∧
      (row = p + 1 + t.1 ∨ row = h - 1 - (p + 1 + t.1) ∨
       col = p + 1 + t.1 ∨ col = h - 1 - (p + 1 + t.1)) at hbd
    have hrow_ge : 1 ≤ row := by omega
    have hcol_ge : 1 ≤ col := by omega
    have hrow'_lt : row - 1 < h' := by dsimp only [h']; omega
    have hcol'_lt : col - 1 < h' := by dsimp only [h']; omega
    have hw_in : w ∈ M_in.branchSet (gridVertex h' (row - 1) (col - 1)) := by
      rw [hMin_br (row - 1) hrow'_lt (col - 1) hcol'_lt,
          show row - 1 + 1 = row by omega, show col - 1 + 1 = col by omega]
      exact hw_br
    have hh'_sub : h - 1 - (p + 1 + t.1) - 1 = h' - 1 - (p + t.1) := by dsimp only [h']; omega
    rcases hbd.2.2.2.2 with h0 | h1 | h2 | h3
    · exact ⟨0, row - 1, col - 1, by omega, by omega, by omega, by omega, show row - 1 = p + t.1 by omega, w, hw_in, hwW⟩
    · exact ⟨1, row - 1, col - 1, by omega, by omega, by omega, by omega, show row - 1 = h' - 1 - (p + t.1) by omega, w, hw_in, hwW⟩
    · exact ⟨2, row - 1, col - 1, by omega, by omega, by omega, by omega, show col - 1 = p + t.1 by omega, w, hw_in, hwW⟩
    · exact ⟨3, row - 1, col - 1, by omega, by omega, by omega, by omega, show col - 1 = h' - 1 - (p + t.1) by omega, w, hw_in, hwW⟩
  choose side row' col' hrow1 hrow2 hcol1 hcol2 hside hmark_w using hmark_ex
  -- Pigeonhole: one of the 4 sides gets at least `p * p` marks!
  have hpig : ∃ s : Fin 4, p * p ≤ (Finset.univ.filter fun t : Fin (4 * p * p) => side t = s).card := by
    by_contra hall
    push Not at hall
    have hsum : (∑ s : Fin 4, (Finset.univ.filter fun t : Fin (4 * p * p) => side t = s).card) = 4 * p * p := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := side) (fun _ _ => Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
    have hsum4 : ∀ f : Fin 4 → ℕ, (∑ s : Fin 4, f s) = f 0 + f 1 + f 2 + f 3 := fun f => by
      rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
      simp [Nat.add_assoc]
    have hlt : (∑ s : Fin 4, (Finset.univ.filter fun t : Fin (4 * p * p) => side t = s).card) < 4 * p * p := by
      rw [hsum4]
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      have h4p : 4 * p * p = p * p + p * p + p * p + p * p := by rw [Nat.mul_assoc]; omega
      omega
    omega
  obtain ⟨s, hs_card⟩ := hpig
  let fib : Finset (Fin (4 * p * p)) := Finset.univ.filter fun t => side t = s
  let eqv := fib.equivFin
  let sel : Fin (p * p) → Fin (4 * p * p) := fun j => (eqv.symm ⟨j.1, lt_of_lt_of_le j.2 hs_card⟩).1
  have hsel_inj : Function.Injective sel := by
    intro j₁ j₂ hEq
    have hsub : eqv.symm ⟨j₁.1, lt_of_lt_of_le j₁.2 hs_card⟩ = eqv.symm ⟨j₂.1, lt_of_lt_of_le j₂.2 hs_card⟩ :=
      Subtype.ext hEq
    have hfin := eqv.symm.injective hsub
    exact Fin.ext (congrArg (Fin.val : Fin fib.card → ℕ) hfin)
  have hsel_side : ∀ j : Fin (p * p), side (sel j) = s := fun j =>
    (Finset.mem_filter.mp (eqv.symm ⟨j.1, lt_of_lt_of_le j.2 hs_card⟩).2).2
  -- Build `rows : Fin (p * p) → Fin c'` and `marks : Fin (p * p) → Fin h'` for `lemma_9_3`.
  let rows : Fin (p * p) → Fin c' := fun j => ⟨p + (sel j).1, by have := (sel j).2; omega⟩
  have hrows_inj : Function.Injective rows := fun j₁ j₂ hEq => by
    have hval := congrArg Fin.val hEq; dsimp [rows] at hval
    exact hsel_inj (Fin.ext (by omega))
  have hh'_ge3 : 3 ≤ h' := by omega
  let marks : Fin (p * p) → Fin h' := fun j =>
    if s.1 < 2 then ⟨col' (sel j), by have := hcol2 (sel j); omega⟩
    else ⟨row' (sel j), by have := hrow2 (sel j); omega⟩
  have hmarks_bd : ∀ j : Fin (p * p), p ≤ (marks j).1 ∧ (marks j).1 ≤ h' - 1 - p := by
    intro j; dsimp [marks]; split_ifs <;> simp only
    · have := hcol1 (sel j); have := hcol2 (sel j); omega
    · have := hrow1 (sel j); have := hrow2 (sel j); omega
  obtain ⟨M_g, hMg, e, he_mark⟩ := lemma_9_3 (R := c') (C := h') (p := p) (c₁ := p) (c₂ := h' - 1 - p)
    le_rfl (by omega) rows hrows_inj marks hmarks_bd
  obtain ⟨φ, hφ_gc, hφ_lt, hφ_inj, hφ_adj, hφ_bad⟩ := grid_half_rect_hom hh'_eq s
  have hx_bad : x ∈ M_in.branchSet (gridVertex h' c' c') := by
    rw [hMin_br c' (by omega) c' (by omega), show c' + 1 = c by omega]
    exact hit.hx_center
  apply hno_grid
  refine compose_grid_hom_minor hMg hMin hφ_lt hφ_inj hφ_adj hφ_bad
    (gridVertex_lt (by omega) (by omega)) hx_bad fun z => ?_
  let j := e z
  refine ⟨gridVertex h' (rows j).1 (marks j).1, he_mark z, ?_⟩
  rw [hφ_gc (rows j).1 (rows j).2 (marks j).1 (marks j).2]
  have hsj := hside (sel j)
  rw [hsel_side j] at hsj
  have hEq_vert : (match s.1 with
      | 0 => gridVertex h' (rows j).1 (marks j).1
      | 1 => gridVertex h' (h' - 1 - (rows j).1) (marks j).1
      | 2 => gridVertex h' (marks j).1 (rows j).1
      | _ => gridVertex h' (marks j).1 (h' - 1 - (rows j).1)) =
      gridVertex h' (row' (sel j)) (col' (sel j)) := by
    rcases s with ⟨sv, hsv⟩
    rcases (by omega : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3) with rfl | rfl | rfl | rfl
    · simp only [rows, marks, show (0 : ℕ) < 2 by omega, ↓reduceIte] at hsj ⊢; rw [hsj]
    · simp only [rows, marks, show (1 : ℕ) < 2 by omega, ↓reduceIte] at hsj ⊢; rw [hsj]
    · simp only [rows, marks, show ¬ ((2 : ℕ) < 2) by omega, ↓reduceIte] at hsj ⊢; rw [hsj]
    · simp only [rows, marks, show ¬ ((3 : ℕ) < 2) by omega, ↓reduceIte] at hsj ⊢; rw [hsj]
  rw [hEq_vert]
  exact hmark_w (sel j)

/-! ## Section 4: Centre component separation and Lemma 9.4 -/

public section

/-- Helper: given a simple cycle `C` (`4 ≤ C.length`) in a planar graph `P` with sphere `NodeMap`
`NM`, any walk in `P` avoiding `C` lifts to `NM.SameFaceSide C_flag` for any flag-cycle `C_flag`
tracing `C`. -/
theorem walk_avoiding_cycle_sameFaceSide {P : Graph} {NM : NodeMap}
    (hNM : NM.IsValid)
    (hadj_NM : ∀ u v, P.adj.Adj u v → ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v)
    {C : List ℕ} {C_flag : List (Fin NM.F)}
    (hCf_len : C_flag.length = C.length)
    (hCf_lab : ∀ i : Fin C.length,
      NM.lab (C_flag[i.1]'(by omega)) = some C[i] ∧
      NM.lab (NM.t0 (C_flag[i.1]'(by omega))) = some (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))))
    {a b : ℕ} (q : P.adj.Walk a b)
    (hnoC : ∀ v ∈ q.support, v ∉ C)
    {fa fb : Fin NM.F} (hfa : NM.lab fa = some a) (hfb : NM.lab fb = some b) :
    NM.SameFaceSide C_flag fa fb := by
  have hnot_onC : ∀ z : Fin NM.F, ∀ v, v ∉ C → NM.lab z = some v → ¬ NM.OnCycle C_flag z := by
    intro z v hvC hzv ⟨c, hc, hse⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have h1 := hCf_lab ⟨i, by omega⟩
    apply hvC
    rcases (NM.sameEdge_iff hNM.1).mp hse with h | h | h | h
    · rw [h, h1.1] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem (by omega)
    · rw [h, h1.2] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem _
    · rw [h, (hNM.2.1 _).2, h1.1] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem (by omega)
    · rw [h, hNM.1.t0_t2, (hNM.2.1 _).2, h1.2] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem _
  have hsame_v : ∀ v, v ∉ C → ∀ z₁ z₂ : Fin NM.F, NM.lab z₁ = some v → NM.lab z₂ = some v →
      NM.SameFaceSide C_flag z₁ z₂ := by
    intro v hvC z₁ z₂ h1 h2
    have hv := Map.sameVertex_iff_eqvGen.mp (hNM.2.2 z₁ z₂ v h1 h2)
    have hwalk : ∀ {p q : Fin NM.F}, Relation.EqvGen NM.vStep p q →
        NM.lab p = some v → NM.SameFaceSide C_flag p q := by
      intro p q hpq
      induction hpq with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm p q hpq ih =>
        intro hq
        have hp : NM.lab p = some v := (clr_lab_sv hNM (Map.sameVertex_iff_eqvGen.mpr hpq)).trans hq
        exact (ih hp).symm
      | trans p r q h1' h2' ih1 ih2 =>
        intro hp
        have hr : NM.lab r = some v := (clr_lab_sv hNM (Map.sameVertex_iff_eqvGen.mpr h1')).symm.trans hp
        exact Relation.EqvGen.trans _ r _ (ih1 hp) (ih2 hr)
      | rel p q hpq =>
        intro hp
        rcases hpq with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onC p v hvC hp⟩)
    exact hwalk hv h1
  induction q generalizing fa fb with
  | nil => exact hsame_v _ (hnoC _ (by simp)) fa fb hfa hfb
  | @cons u v w huv rest ih =>
    have huC : u ∉ C := hnoC u (by simp)
    have hnoC' : ∀ t ∈ rest.support, t ∉ C := fun t ht => hnoC t (by simp [ht])
    obtain ⟨f, hfu, hfv⟩ := hadj_NM u v huv
    exact Relation.EqvGen.trans _ f _ (hsame_v u huC fa f hfa hfu)
      (Relation.EqvGen.trans _ (NM.t0 f) _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        (ih hnoC' hfv hfb))

end

open Classical in
/-- **Centre component properties of a concentric perimeter `K_r`** (Lemma 9.4):
for `1 ≤ r ≤ gridCenterRow p - 1` and `K : PhysicalPerimeter Q (hParam p) r hit.M`, its centre
component `A` in `F - V(K)` contains `x`, is a component off `K.verts` in `F`, lies strictly inside
`hit.B` with no `F`-edge to `hit.L.verts`, and leaves `hit.B \ A` connected in `F`. -/
private theorem center_component_props {p x : ℕ} {F : Graph} {U : Finset ℕ}
    (hF : F.IsValid) (hU : U ⊆ Finset.range F.n)
    (hit : SquareGridHit p (suffixQuotient F U) F.n x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ gridCenterRow p - 1)
    (K : PhysicalPerimeter (suffixQuotient F U) (hParam p) r hit.M) :
    let A : Finset ℕ := (Finset.range F.n).filter fun v =>
      v ∉ K.verts ∧ (residualGraph F (Finset.range F.n \ K.verts.toFinset)).adj.Reachable x v
    x ∈ A ∧
    K.verts.toFinset ⊆ hit.B ∧
    K.verts.Nodup ∧
    8 ≤ K.verts.length ∧
    (∀ i : Fin K.verts.length,
      F.adj.Adj K.verts[i] (K.verts[(i.1 + 1) % K.verts.length]'(Nat.mod_lt _ (Fin.pos i)))) ∧
    IsComponentOff F A K.verts.toFinset ∧
    A ⊆ hit.B ∧
    (∀ a ∈ A, ∀ v ∈ hit.L.verts, ¬ F.adj.Adj a v) ∧
    F.IsConnectedSet ((hit.B \ A : Finset ℕ) : Set ℕ) := by
  let Q := suffixQuotient F U
  let h := hParam p
  let c := gridCenterRow p
  have hh_eq : h = 2 * c + 1 := hParam_eq p
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hr_bd : 2 * r + 3 ≤ h := by omega
  obtain ⟨hPkt_sub, _, hB_comp_F, hPkt_plan_F, hQF_adj, _⟩ := lift_pocket_to_residual hF hU hit
  have hB_sub_F : hit.B ⊆ Finset.range F.n := fun v hv =>
    (Finset.mem_sdiff.mp (hPkt_sub (Finset.mem_union_left _ hv))).1
  have hL_sub_F : hit.L.verts.toFinset ⊆ Finset.range F.n := fun v hv =>
    (Finset.mem_sdiff.mp (hPkt_sub (Finset.mem_union_right _ hv))).1
  have hK_sub_B : K.verts.toFinset ⊆ hit.B := by
    intro v hv
    obtain ⟨k, hk⟩ := K.verts_mem_iff.mp (List.mem_toFinset.mp hv)
    have hbd := ringCoord_bounds hr_bd k.2
    have hh_def : h = hParam p := rfl
    exact squareGridHit_inner_subset_B hit (row := (ringCoord h r k.1).1) (col := (ringCoord h r k.1).2)
      (by omega) (by omega) (by omega) (by omega) v
      (K.seg_in_branch k v hk)
  have hK_nd : K.verts.Nodup := K.verts_nodup hr_bd hit.hM
  have hK_len8 : 8 ≤ K.verts.length := le_trans (ringLen_pos hr_bd) K.verts_len_ge
  have hK_adj_F : ∀ i : Fin K.verts.length,
      F.adj.Adj K.verts[i] (K.verts[(i.1 + 1) % K.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := fun i => by
    have hQ_adj := K.verts_cycle_adj hr_bd i
    exact (hQF_adj _ (Finset.mem_union_left _ (hK_sub_B (List.mem_toFinset.mpr (List.getElem_mem i.2))))
      _ (Finset.mem_union_left _ (hK_sub_B (List.mem_toFinset.mpr (List.getElem_mem _))))).mp hQ_adj
  have hx_B : x ∈ hit.B := hit.hB_center x hit.hx_center
  have hx_lt : x < F.n := Finset.mem_range.mp (hB_sub_F hx_B)
  have hx_notK : x ∉ K.verts := by
    intro hxK
    obtain ⟨k, hk⟩ := K.verts_mem_iff.mp hxK
    have hbd := ringCoord_bounds hr_bd k.2
    have hne : ringVert h r k.1 ≠ gridVertex h c c := by
      intro hEq
      have hc_eq := gridVertex_inj (by omega) (by omega) hEq
      rcases hbd.2.2.2.2 with h1 | h2 | h3 | h4 <;> omega
    exact Set.disjoint_left.mp
      (hit.hM.2.2.2.2.1 _ (ringVert_lt hr_bd k.2) _ (gridVertex_lt (by omega) (by omega)) hne)
      (K.seg_in_branch k x hk) hit.hx_center
  let F_noK := residualGraph F (Finset.range F.n \ K.verts.toFinset)
  let A : Finset ℕ := (Finset.range F.n).filter fun v => v ∉ K.verts ∧ F_noK.adj.Reachable x v
  have hx_A : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hx_notK, SimpleGraph.Reachable.refl _⟩
  have hA_comp : IsComponentOff F A K.verts.toFinset := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro v hvA hvK
      exact (Finset.mem_filter.mp hvA).2.1 (List.mem_toFinset.mp hvK)
    · refine { nonempty := ⟨⟨x, hx_A⟩⟩, preconnected := fun a b => ?_ }
      have hto : ∀ u : {v // v ∈ (A : Set ℕ)}, (F.adj.induce (A : Set ℕ)).Reachable ⟨x, hx_A⟩ u := by
        intro u
        obtain ⟨q⟩ := (Finset.mem_filter.mp u.2).2.2
        have hlift : ∀ {s t : ℕ} (w : F_noK.adj.Walk s t) (hsA : s ∈ A),
            (F.adj.induce (A : Set ℕ)).Reachable ⟨s, hsA⟩
              ⟨t, by
                have hst : F_noK.adj.Reachable x t := (Finset.mem_filter.mp hsA).2.2.trans w.reachable
                cases w with
                | nil => exact hsA
                | cons hstep rest =>
                  have ht : t ∈ Finset.range F.n \ K.verts.toFinset := by
                    have : ∀ {a' b' : ℕ} (w' : F_noK.adj.Walk a' b'), a' ∈ Finset.range F.n \ K.verts.toFinset →
                        b' ∈ Finset.range F.n \ K.verts.toFinset := by
                      intro a' b' w'; induction w' with
                      | nil => exact id
                      | cons hs _ ih => intro _; exact ih (residualGraph_adj_iff.mp hs).2.1
                    exact this rest (residualGraph_adj_iff.mp hstep).2.1
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,
                    fun hK => (Finset.mem_sdiff.mp ht).2 (List.mem_toFinset.mpr hK), hst⟩⟩ := by
          intro s t w
          induction w with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons s t₁ t₂ hst1 rest ih =>
            intro hsA
            obtain ⟨_, ht1_in, hst1_F⟩ := residualGraph_adj_iff.mp hst1
            have ht1_A : t₁ ∈ A := Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp ht1_in).1, fun hK => (Finset.mem_sdiff.mp ht1_in).2 (List.mem_toFinset.mpr hK),
               (Finset.mem_filter.mp hsA).2.2.trans hst1.reachable⟩
            exact (SimpleGraph.Adj.reachable hst1_F : (F.adj.induce (A : Set ℕ)).Reachable ⟨s, hsA⟩ ⟨t₁, ht1_A⟩).trans (ih ht1_A)
        exact hlift q hx_A
      exact (hto a).symm.trans (hto b)
    · intro u huA v hv_lt hv_notK huv
      have hu_in : u ∈ Finset.range F.n \ K.verts.toFinset :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp huA).1, fun hK => (Finset.mem_filter.mp huA).2.1 (List.mem_toFinset.mp hK)⟩
      have hv_in : v ∈ Finset.range F.n \ K.verts.toFinset := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hv_notK⟩
      have huv_noK : F_noK.adj.Adj u v := residualGraph_adj_iff.mpr ⟨hu_in, hv_in, huv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, fun hK => hv_notK (List.mem_toFinset.mpr hK),
        (Finset.mem_filter.mp huA).2.2.trans huv_noK.reachable⟩
  -- Key separation via Claim 9.D (`concentric_perimeters_separate`): `A` misses `L` and has no edge
  -- to `L`!
  have hno_walk_to_L : ∀ u_L ∈ hit.L.verts, ¬ F_noK.adj.Reachable x u_L := by
    intro u_L hu_L ⟨w⟩
    -- Take the prefix of `w` up to the first vertex in `hit.L.verts`.
    have hfirst : ∀ {s t : ℕ} (q : F_noK.adj.Walk s t), s ∈ hit.B → t ∈ hit.L.verts →
        ∃ (t' : ℕ) (_ : t' ∈ hit.L.verts) (q' : (residualGraph F (hit.B ∪ hit.L.verts.toFinset)).adj.Walk s t'),
          ∀ v ∈ q'.support, v ∉ K.verts := by
      intro s t q
      induction q with
      | nil => intro hsB hsL; exact absurd (List.mem_toFinset.mpr hsL) (Finset.disjoint_left.mp hB_comp_F.1 hsB)
      | @cons s s₁ t hss1 rest ih =>
        intro hsB htL
        obtain ⟨hs_in, hs1_in, hss1_F⟩ := residualGraph_adj_iff.mp hss1
        have hs_notK : s ∉ K.verts := fun hK => (Finset.mem_sdiff.mp hs_in).2 (List.mem_toFinset.mpr hK)
        have hs1_notK : s₁ ∉ K.verts := fun hK => (Finset.mem_sdiff.mp hs1_in).2 (List.mem_toFinset.mpr hK)
        by_cases hs1L : s₁ ∈ hit.L.verts
        · refine ⟨s₁, hs1L, SimpleGraph.Walk.cons (residualGraph_adj_iff.mpr
              ⟨Finset.mem_union_left _ hsB, Finset.mem_union_right _ (List.mem_toFinset.mpr hs1L), hss1_F⟩)
              SimpleGraph.Walk.nil, fun v hv => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl; exact hs_notK; exact hs1_notK
        · have hs1B : s₁ ∈ hit.B := hB_comp_F.2.2 s hsB s₁ (Finset.mem_range.mp (Finset.mem_sdiff.mp hs1_in).1)
            (fun hL => hs1L (List.mem_toFinset.mp hL)) hss1_F
          obtain ⟨t', ht'L, q', hq'_noK⟩ := ih hs1B htL
          refine ⟨t', ht'L, SimpleGraph.Walk.cons (residualGraph_adj_iff.mpr
              ⟨Finset.mem_union_left _ hsB, Finset.mem_union_left _ hs1B, hss1_F⟩) q', fun v hv => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv'; exact hs_notK; exact hq'_noK v hv'
    obtain ⟨t', ht'L, q', hq'_noK⟩ := hfirst w hx_B hu_L
    -- Build a sphere `NodeMap` for `Pkt_F = residualGraph F (hit.B ∪ hit.L.verts.toFinset)`.
    let Pkt_F := residualGraph F (hit.B ∪ hit.L.verts.toFinset)
    have hPktF_val : Pkt_F.IsValid := residualGraph_isValid hF _
    obtain ⟨NM, hNM, hχ, hnodes, hadj_NM⟩ := (embedsIn_sphere_iff_adj_nodeMap hPktF_val).mp hPkt_plan_F
    have hadj_NM_Q : ∀ u v, (residualGraph Q (hit.B ∪ hit.L.verts.toFinset)).adj.Adj u v →
        ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v := by
      intro u v huv
      obtain ⟨hu, hv, huvQ⟩ := residualGraph_adj_iff.mp huv
      exact hadj_NM u v (residualGraph_adj_iff.mpr ⟨hu, hv, (hQF_adj u hu v hv).mp huvQ⟩)
    -- Build a flag-cycle `C_K` in `NM` tracing `K.verts`.
    have hK_edge : ∀ i : Fin K.verts.length,
        ∃ z : Fin NM.F, NM.lab z = some K.verts[i] ∧
          NM.lab (NM.t0 z) = some (K.verts[(i.1 + 1) % K.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := fun i =>
      hadj_NM _ _ (residualGraph_adj_iff.mpr
        ⟨Finset.mem_union_left _ (hK_sub_B (List.mem_toFinset.mpr (List.getElem_mem i.2))),
         Finset.mem_union_left _ (hK_sub_B (List.mem_toFinset.mpr (List.getElem_mem _))), hK_adj_F i⟩)
    let C_K : List (Fin NM.F) := List.ofFn fun i : Fin K.verts.length => (hK_edge i).choose
    have hCK_len : C_K.length = K.verts.length := List.length_ofFn
    have hCK_lab : ∀ i : Fin K.verts.length,
        NM.lab (C_K[i.1]'(by omega)) = some K.verts[i] ∧
        NM.lab (NM.t0 (C_K[i.1]'(by omega))) = some (K.verts[(i.1 + 1) % K.verts.length]'(Nat.mod_lt _ (Fin.pos i))) :=
      fun i => by simp only [C_K, List.getElem_ofFn]; exact (hK_edge i).choose_spec
    have hCK_cyc : NM.IsCycle C_K := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i j hij hsv
        have hl := clr_lab_sv hNM hsv
        simp only [Fin.getElem_fin] at hl
        rw [(hCK_lab ⟨i.1, by omega⟩).1, (hCK_lab ⟨j.1, by omega⟩).1] at hl
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hK_nd).mp (Option.some.inj hl)))
      · intro i j hij hse
        have h1 := hCK_lab ⟨i.1, by omega⟩
        have h2 := hCK_lab ⟨j.1, by omega⟩
        simp only [Fin.getElem_fin] at hse
        have h4 : (K.verts[i.1]'(by omega) = K.verts[j.1]'(by omega) ∧
                    K.verts[(i.1 + 1) % K.verts.length]'(Nat.mod_lt _ (by omega)) = K.verts[(j.1 + 1) % K.verts.length]'(Nat.mod_lt _ (by omega))) ∨
                  (K.verts[i.1]'(by omega) = K.verts[(j.1 + 1) % K.verts.length]'(Nat.mod_lt _ (by omega)) ∧
                    K.verts[(i.1 + 1) % K.verts.length]'(Nat.mod_lt _ (by omega)) = K.verts[j.1]'(by omega)) := by
          rcases (NM.sameEdge_iff hNM.1).mp hse with hEq | hEq | hEq | hEq
          · rw [hEq] at h2; exact Or.inl ⟨Option.some.inj (h1.1.symm.trans h2.1), Option.some.inj (h1.2.symm.trans h2.2)⟩
          · rw [hEq, hNM.1.t0_t0] at h2; exact Or.inr ⟨Option.some.inj (h1.1.symm.trans h2.2), Option.some.inj (h1.2.symm.trans h2.1)⟩
          · rw [hEq, hNM.1.t0_t2, (hNM.2.1 _).2, (hNM.2.1 _).2] at h2
            exact Or.inl ⟨Option.some.inj (h1.1.symm.trans h2.1), Option.some.inj (h1.2.symm.trans h2.2)⟩
          · rw [hEq, hNM.1.t0_t0, hNM.1.t0_t2, (hNM.2.1 _).2, (hNM.2.1 _).2] at h2
            exact Or.inr ⟨Option.some.inj (h1.1.symm.trans h2.2), Option.some.inj (h1.2.symm.trans h2.1)⟩
        rcases h4 with ⟨he1, _⟩ | ⟨he1, he2⟩
        · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hK_nd).mp he1))
        · have hi_eq := (List.Nodup.getElem_inj_iff hK_nd).mp he1
          have hj_eq := (List.Nodup.getElem_inj_iff hK_nd).mp he2
          have hi_lt : i.1 < K.verts.length := by omega
          have hj_lt : j.1 < K.verts.length := by omega
          have hsh : ∀ z < K.verts.length, (z + 1) % K.verts.length = if z + 1 < K.verts.length then z + 1 else 0 := fun z hz => by
            split_ifs with hlt; exact Nat.mod_eq_of_lt hlt; rw [show z + 1 = K.verts.length by omega, Nat.mod_self]
          rw [hsh j.1 hj_lt] at hi_eq; rw [hsh i.1 hi_lt] at hj_eq
          split_ifs at hi_eq hj_eq <;> omega
      · intro i
        simp only [hCK_len]
        exact hNM.2.2 _ _ _ (hCK_lab ⟨i.1, by omega⟩).2 (hCK_lab ⟨(i.1 + 1) % K.verts.length, Nat.mod_lt _ (by omega)⟩).1
    obtain ⟨f_ctr, hf_ctr⟩ := hnodes x hx_lt
    obtain ⟨f_L, hf_L⟩ := hnodes t' (Finset.mem_range.mp (hL_sub_F (List.mem_toFinset.mpr ht'L)))
    have hsfs : NM.SameFaceSide C_K f_ctr f_L :=
      walk_avoiding_cycle_sameFaceSide hNM hadj_NM hCK_len hCK_lab q' hq'_noK hf_ctr hf_L
    exact concentric_perimeters_separate (suffixQuotient_isSimple F U).1 hit.hM hit.L
      hit.hB_sub hit.hB_comp hit.hB_center hr1 hr2 K hNM hχ hadj_NM_Q
      hCK_cyc hCK_len (fun i => (hCK_lab i).1) ht'L hf_L hit.hx_center hf_ctr hsfs.symm
  have hA_sub_B : A ⊆ hit.B := by
    intro v hvA
    obtain ⟨q⟩ := hA_comp.2.1.preconnected ⟨x, hx_A⟩ ⟨v, hvA⟩
    have hstay : ∀ {s t : {w // w ∈ (A : Set ℕ)}} (w : (F.adj.induce (A : Set ℕ)).Walk s t),
        s.1 ∈ hit.B → t.1 ∈ hit.B := by
      intro s t w; induction w with
      | nil => exact id
      | @cons s t₁ t₂ hst1 _ ih =>
        intro hsB
        have ht1_notL : t₁.1 ∉ hit.L.verts.toFinset := fun ht1L =>
          hno_walk_to_L t₁.1 (List.mem_toFinset.mp ht1L) (Finset.mem_filter.mp t₁.2).2.2
        exact ih (hB_comp_F.2.2 s.1 hsB t₁.1 (Finset.mem_range.mp (Finset.mem_filter.mp t₁.2).1) ht1_notL hst1)
    exact hstay q hx_B
  have hA_no_L : ∀ a ∈ A, ∀ v ∈ hit.L.verts, ¬ F.adj.Adj a v := by
    intro a haA v hvL hav
    have hv_notK : v ∉ K.verts.toFinset := fun hvK =>
      Finset.disjoint_left.mp hB_comp_F.1 (hK_sub_B hvK) (List.mem_toFinset.mpr hvL)
    have hvA : v ∈ A := hA_comp.2.2 a haA v (Finset.mem_range.mp (hL_sub_F (List.mem_toFinset.mpr hvL))) hv_notK hav
    exact hno_walk_to_L v hvL (Finset.mem_filter.mp hvA).2.2
  have hBkeep_conn : F.IsConnectedSet ((hit.B \ A : Finset ℕ) : Set ℕ) := by
    have hk0_mem : K.verts[0]'(by omega) ∈ hit.B \ A := Finset.mem_sdiff.mpr
      ⟨hK_sub_B (List.mem_toFinset.mpr (List.getElem_mem (by omega))),
       fun hA => (Finset.mem_filter.mp hA).2.1 (List.getElem_mem (by omega))⟩
    have hK_conn : F.IsConnectedSet ((K.verts.toFinset : Finset ℕ) : Set ℕ) := by
      have hfull := simple_cycle_arc_connected (by omega) hK_nd hK_adj_F 0 K.verts.length (by omega) le_rfl
      have hset : ((Finset.range K.verts.length).image fun t => K.verts[(0 + t) % K.verts.length]'(Nat.mod_lt _ (by omega))) = K.verts.toFinset := by
        ext v; simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, Nat.zero_add]
        constructor
        · rintro ⟨t, _, rfl⟩; exact List.getElem_mem _
        · intro hv; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
          exact ⟨t, ht, by simp [Nat.mod_eq_of_lt ht]⟩
      rw [hset] at hfull; exact hfull
    refine { nonempty := ⟨⟨K.verts[0]'(by omega), hk0_mem⟩⟩, preconnected := fun a b => ?_ }
    have htoK : ∀ u : {v // v ∈ ((hit.B \ A : Finset ℕ) : Set ℕ)},
        (F.adj.induce ((hit.B \ A : Finset ℕ) : Set ℕ)).Reachable u ⟨K.verts[0]'(by omega), hk0_mem⟩ := by
      intro u
      obtain ⟨q⟩ := hB_comp_F.2.1.preconnected ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
        ⟨K.verts[0]'(by omega), hK_sub_B (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩
      have hfirstK : ∀ {s t : {v // v ∈ (hit.B : Set ℕ)}} (w : (F.adj.induce (hit.B : Set ℕ)).Walk s t)
          (hsA : s.1 ∉ A), t.1 ∈ K.verts.toFinset →
          ∃ (k : ℕ) (hk : k ∈ K.verts.toFinset),
            (F.adj.induce ((hit.B \ A : Finset ℕ) : Set ℕ)).Reachable
              ⟨s.1, Finset.mem_sdiff.mpr ⟨s.2, hsA⟩⟩
              ⟨k, Finset.mem_sdiff.mpr ⟨hK_sub_B hk, fun hA => Finset.disjoint_left.mp hA_comp.1 hA hk⟩⟩ := by
        intro s t w
        induction w with
        | @nil s => intro hsA hsK; exact ⟨s.1, hsK, SimpleGraph.Reachable.refl _⟩
        | @cons s s₁ t hss1 rest ih =>
          intro hsA htK
          by_cases hsK : s.1 ∈ K.verts.toFinset
          · exact ⟨s.1, hsK, SimpleGraph.Reachable.refl _⟩
          · have hs1_notA : s₁.1 ∉ A := fun hs1A => hsA (hA_comp.2.2 s₁.1 hs1A s.1
              (Finset.mem_range.mp (hB_sub_F s.2)) hsK hss1.symm)
            obtain ⟨k, hk, hreach⟩ := ih hs1_notA htK
            have hstep : (F.adj.induce ((hit.B \ A : Finset ℕ) : Set ℕ)).Adj
                ⟨s.1, Finset.mem_sdiff.mpr ⟨s.2, hsA⟩⟩
                ⟨s₁.1, Finset.mem_sdiff.mpr ⟨s₁.2, hs1_notA⟩⟩ := hss1
            exact ⟨k, hk, hstep.reachable.trans hreach⟩
      obtain ⟨k, hk, hreach_k⟩ := hfirstK q (Finset.mem_sdiff.mp u.2).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
      obtain ⟨pk⟩ := hK_conn.preconnected ⟨k, hk⟩ ⟨K.verts[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩
      let hom : (F.adj.induce ((K.verts.toFinset : Finset ℕ) : Set ℕ)) →g (F.adj.induce ((hit.B \ A : Finset ℕ) : Set ℕ)) :=
        { toFun := fun t => ⟨t.1, Finset.mem_sdiff.mpr ⟨hK_sub_B t.2, fun hA => Finset.disjoint_left.mp hA_comp.1 hA t.2⟩⟩
          map_rel' := fun h => h }
      exact hreach_k.trans ⟨pk.map hom⟩
    exact (htoK a).trans (htoK b).symm
  exact ⟨hx_A, hK_sub_B, hK_nd, hK_len8, hK_adj_F, hA_comp, hA_sub_B, hA_no_L, hBkeep_conn⟩

open Classical in
/-- **Side-three cycle inside the centre component `A` of `K_r`** (Lemma 9.4):
for `1 ≤ r ≤ gridCenterRow p - 2`, `K_3` (at cycle `gridCenterRow p - 1`) lies inside `A`, its
centre component `A_3` lies in `A` with no `F`-edge to `K.verts`, and `A \ A_3` is connected in `F`. -/
private theorem side3_inside_center_component {p x : ℕ} {F : Graph} {U : Finset ℕ}
    (hF : F.IsValid) (hU : U ⊆ Finset.range F.n)
    (hit : SquareGridHit p (suffixQuotient F U) F.n x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ gridCenterRow p - 2)
    (K : PhysicalPerimeter (suffixQuotient F U) (hParam p) r hit.M)
    (K3 : PhysicalPerimeter (suffixQuotient F U) (hParam p) (gridCenterRow p - 1) hit.M) :
    let A : Finset ℕ := (Finset.range F.n).filter fun v =>
      v ∉ K.verts ∧ (residualGraph F (Finset.range F.n \ K.verts.toFinset)).adj.Reachable x v
    let A3 : Finset ℕ := (Finset.range F.n).filter fun v =>
      v ∉ K3.verts ∧ (residualGraph F (Finset.range F.n \ K3.verts.toFinset)).adj.Reachable x v
    K3.verts.toFinset ⊆ A ∧
    A3 ⊆ A ∧
    (∀ a ∈ A3, ∀ v ∈ K.verts, ¬ F.adj.Adj a v) ∧
    F.IsConnectedSet ((A \ A3 : Finset ℕ) : Set ℕ) := by
  let Q := suffixQuotient F U
  let h := hParam p
  let c := gridCenterRow p
  have hh_eq : h = 2 * c + 1 := hParam_eq p
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hr_bd : 2 * r + 3 ≤ h := by omega
  have hr3_bd : 2 * (c - 1) + 3 ≤ h := by omega
  obtain ⟨hPkt_sub, _, hB_comp_F, _, hQF_adj, _⟩ := lift_pocket_to_residual hF hU hit
  have hB_sub_F : hit.B ⊆ Finset.range F.n := fun v hv =>
    (Finset.mem_sdiff.mp (hPkt_sub (Finset.mem_union_left _ hv))).1
  have hL_sub_F : hit.L.verts.toFinset ⊆ Finset.range F.n := fun v hv =>
    (Finset.mem_sdiff.mp (hPkt_sub (Finset.mem_union_right _ hv))).1
  obtain ⟨hx_A, hK_sub_B, _, hK_len8, hK_adj_F, hA_comp, _, _, _⟩ :=
    center_component_props hF hU hit hr1 (by omega) K
  obtain ⟨hx_A3, hK3_sub_B, hK3_nd, hK3_len8, hK3_adj_F, hA3_comp, hA3_sub_B, hA3_no_L, _⟩ :=
    center_component_props hF hU hit (by omega) le_rfl K3
  let F_noK := residualGraph F (Finset.range F.n \ K.verts.toFinset)
  let F_noK3 := residualGraph F (Finset.range F.n \ K3.verts.toFinset)
  let A : Finset ℕ := (Finset.range F.n).filter fun v => v ∉ K.verts ∧ F_noK.adj.Reachable x v
  let A3 : Finset ℕ := (Finset.range F.n).filter fun v => v ∉ K3.verts ∧ F_noK3.adj.Reachable x v
  have hM_adj_Q : ∀ {g₁ g₂ : ℕ}, (grid h h).adj.Adj g₁ g₂ →
      ∃ a ∈ hit.M.branchSet g₁, ∃ b ∈ hit.M.branchSet g₂, Q.adj.Adj a b := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hit.hM.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid h h _ (List.getElem_mem hk)
    change a ∈ hit.M.branchSet ((grid h h).edges[k]'hk).1 at ha
    change b ∈ hit.M.branchSet ((grid h h).edges[k]'hk).2 at hb
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      have hab : a ≠ b := fun hEq => Set.disjoint_left.mp
        (hit.hM.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) ha (hEq ▸ hb)
      exact ⟨a, ha, b, hb, ⟨hab, Q.edge ⟨hit.M.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at ha; rw [h2] at hb
      have hba : b ≠ a := fun hEq => Set.disjoint_left.mp
        (hit.hM.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hb (hEq ▸ ha)
      exact ⟨b, hb, a, ha, ⟨hba, Q.edge ⟨hit.M.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  -- Helper: any inner branch `(row, col)` strictly inside cycle `r` lies inside `A` if connected to
  -- `(c, c)`.
  have hinner_branch_notK : ∀ row col, r < row → row < h - 1 - r → r < col → col < h - 1 - r →
      ∀ v ∈ hit.M.branchSet (gridVertex h row col), v ∉ K.verts := by
    intro row col hr_lo hr_hi hc_lo hc_hi v hv hvK
    obtain ⟨k, hk⟩ := K.verts_mem_iff.mp hvK
    have hbd := ringCoord_bounds hr_bd k.2
    have hne : ringVert h r k.1 ≠ gridVertex h row col := by
      intro hEq; have hc_eq := gridVertex_inj (by omega) (by omega) hEq
      rcases hbd.2.2.2.2 with h1 | h2 | h3 | h4 <;> omega
    exact Set.disjoint_left.mp
      (hit.hM.2.2.2.2.1 _ (ringVert_lt hr_bd k.2) _ (gridVertex_lt (by omega) (by omega)) hne)
      (K.seg_in_branch k v hk) hv
  have hinner_branch_conn_A : ∀ row col, r < row → row < h - 1 - r → r < col → col < h - 1 - r →
      (∃ u ∈ hit.M.branchSet (gridVertex h row col), u ∈ A) →
      ∀ v ∈ hit.M.branchSet (gridVertex h row col), v ∈ A := by
    intro row col hr_lo hr_hi hc_lo hc_hi ⟨u, hu_br, huA⟩ v hv_br
    obtain ⟨q⟩ := (hit.hM.2.2.2.1 _ (gridVertex_lt (by omega) (by omega))).preconnected ⟨u, hu_br⟩ ⟨v, hv_br⟩
    have hstay : ∀ {s t : {w // w ∈ hit.M.branchSet (gridVertex h row col)}}
        (w : (Q.adj.induce (hit.M.branchSet (gridVertex h row col))).Walk s t),
        s.1 ∈ A → t.1 ∈ A := by
      intro s t w; induction w with
      | nil => exact id
      | @cons s t₁ t₂ hst1 _ ih =>
        intro hsA
        have hsB := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) s.1 s.2
        have ht1B := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) t₁.1 t₁.2
        have hst1_F : F.adj.Adj s.1 t₁.1 := (hQF_adj s.1 (Finset.mem_union_left _ hsB) t₁.1 (Finset.mem_union_left _ ht1B)).mp hst1
        have ht1_notK : t₁.1 ∉ K.verts.toFinset := fun hK =>
          hinner_branch_notK row col hr_lo hr_hi hc_lo hc_hi t₁.1 t₁.2 (List.mem_toFinset.mp hK)
        exact ih (hA_comp.2.2 s.1 hsA t₁.1 (Finset.mem_range.mp (hB_sub_F ht1B)) ht1_notK hst1_F)
    exact hstay q huA
  have hstep_branch_A : ∀ r1 c1 r2 c2,
      r < r1 → r1 < h - 1 - r → r < c1 → c1 < h - 1 - r →
      r < r2 → r2 < h - 1 - r → r < c2 → c2 < h - 1 - r →
      (grid h h).adj.Adj (gridVertex h r1 c1) (gridVertex h r2 c2) →
      (∀ v ∈ hit.M.branchSet (gridVertex h r1 c1), v ∈ A) →
      ∀ v ∈ hit.M.branchSet (gridVertex h r2 c2), v ∈ A := by
    intro r1 c1 r2 c2 h1 h2 h3 h4 h5 h6 h7 h8 hadj hbr1
    obtain ⟨a, ha, b, hb, habQ⟩ := hM_adj_Q hadj
    have haB := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) a ha
    have hbB := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) b hb
    have habF : F.adj.Adj a b := (hQF_adj a (Finset.mem_union_left _ haB) b (Finset.mem_union_left _ hbB)).mp habQ
    have hb_notK : b ∉ K.verts.toFinset := fun hK =>
      hinner_branch_notK r2 c2 h5 h6 h7 h8 b hb (List.mem_toFinset.mp hK)
    have hbA : b ∈ A := hA_comp.2.2 a (hbr1 a ha) b (Finset.mem_range.mp (hB_sub_F hbB)) hb_notK habF
    exact hinner_branch_conn_A r2 c2 h5 h6 h7 h8 ⟨b, hb, hbA⟩
  -- 1. All branches in `[c-1, c+1] × [c-1, c+1]` lie in `A`, hence `K3.verts.toFinset ⊆ A`.
  have hctr_A : ∀ v ∈ hit.M.branchSet (gridVertex h c c), v ∈ A :=
    hinner_branch_conn_A c c (by omega) (by omega) (by omega) (by omega) ⟨x, hit.hx_center, hx_A⟩
  have hcol_A : ∀ row, c - 1 ≤ row → row ≤ c + 1 → ∀ v ∈ hit.M.branchSet (gridVertex h row c), v ∈ A := by
    intro row hlo hhi
    have hcases : row = c - 1 ∨ row = c ∨ row = c + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hstep_branch_A c c (c - 1) c (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [show c = (c - 1) + 1 by omega]; exact (grid_adj_vert (by omega) (by omega)).symm) hctr_A
    · exact hctr_A
    · exact hstep_branch_A c c (c + 1) c (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (grid_adj_vert (by omega) (by omega)) hctr_A
  have hbox_A : ∀ row col, c - 1 ≤ row → row ≤ c + 1 → c - 1 ≤ col → col ≤ c + 1 →
      ∀ v ∈ hit.M.branchSet (gridVertex h row col), v ∈ A := by
    intro row col hrlo hrhi hclo hchi
    have hcases : col = c - 1 ∨ col = c ∨ col = c + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hstep_branch_A row c row (c - 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [show c = (c - 1) + 1 by omega]; exact (grid_adj_horiz (by omega) (by omega)).symm) (hcol_A row hrlo hrhi)
    · exact hcol_A row hrlo hrhi
    · exact hstep_branch_A row c row (c + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (grid_adj_horiz (by omega) (by omega)) (hcol_A row hrlo hrhi)
  have hK3_sub_A : K3.verts.toFinset ⊆ A := by
    intro v hv
    obtain ⟨k, hk⟩ := K3.verts_mem_iff.mp (List.mem_toFinset.mp hv)
    have hbd := ringCoord_bounds hr3_bd k.2
    exact hbox_A (ringCoord h (c - 1) k.1).1 (ringCoord h (c - 1) k.1).2
      (by omega) (by omega) (by omega) (by omega) v (K3.seg_in_branch k v hk)
  -- 2. North spoke from `K.verts` to `hit.L.verts` avoids `K3.verts`, so `A3` cannot meet or touch `K.verts`!
  have hnorth_notK3 : ∀ row, row ≤ r → ∀ v ∈ hit.M.branchSet (gridVertex h row c), v ∉ K3.verts := by
    intro row hrow v hv hvK3
    obtain ⟨k, hk⟩ := K3.verts_mem_iff.mp hvK3
    have hbd := ringCoord_bounds hr3_bd k.2
    have hne : ringVert h (c - 1) k.1 ≠ gridVertex h row c := by
      intro hEq; have hc_eq := gridVertex_inj (by omega) (by omega) hEq; omega
    exact Set.disjoint_left.mp
      (hit.hM.2.2.2.2.1 _ (ringVert_lt hr3_bd k.2) _ (gridVertex_lt (by omega) (by omega)) hne)
      (K3.seg_in_branch k v hk) hv
  have hK_notK3 : ∀ v ∈ K.verts, v ∉ K3.verts := by
    intro v hvK hvK3
    obtain ⟨k1, hk1⟩ := K.verts_mem_iff.mp hvK
    obtain ⟨k3, hk3⟩ := K3.verts_mem_iff.mp hvK3
    have hbd1 := ringCoord_bounds hr_bd k1.2
    have hbd3 := ringCoord_bounds hr3_bd k3.2
    have hne : ringVert h r k1.1 ≠ ringVert h (c - 1) k3.1 := by
      intro hEq; have hc_eq := gridVertex_inj (by omega) (by omega) hEq
      rcases hbd1.2.2.2.2 with h1 | h2 | h3 | h4 <;> omega
    exact Set.disjoint_left.mp
      (hit.hM.2.2.2.2.1 _ (ringVert_lt hr_bd k1.2) _ (ringVert_lt hr3_bd k3.2) hne)
      (K.seg_in_branch k1 v hk1) (K3.seg_in_branch k3 v hk3)
  -- Show no vertex of `K.verts` lies in `A3` (by walking up the north spoke `(r, c) → … → (0, c)` to `L`).
  have hnorth_notA3 : ∀ row, 1 ≤ row → row ≤ r → ∀ v ∈ hit.M.branchSet (gridVertex h row c), v ∉ A3 := by
    intro row
    induction row with
    | zero => intro h; omega
    | succ row ih =>
      intro _ hrow_le
      -- First show there is SOME vertex in `branch(row + 1, c)` not in `A3`.
      have hex_out : ∃ u ∈ hit.M.branchSet (gridVertex h (row + 1) c), u ∉ A3 := by
        by_cases h0 : row = 0
        · subst h0
          obtain ⟨a, ha, b, hb, habQ⟩ := hM_adj_Q (grid_adj_vert (r := h) (c := h) (by omega) (by omega) :
            (grid h h).adj.Adj (gridVertex h 0 c) (gridVertex h 1 c))
          -- `a ∈ branch(0, c)`, `b ∈ branch(1, c) ⊆ hit.B`.
          have hbB := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) b hb
          refine ⟨b, hb, fun hbA3 => ?_⟩
          by_cases haL : a ∈ hit.L.verts
          · have habF : F.adj.Adj b a := (hQF_adj b (Finset.mem_union_left _ hbB)
              a (Finset.mem_union_right _ (List.mem_toFinset.mpr haL))).mp habQ.symm
            exact hA3_no_L b hbA3 a haL habF
          · -- `a ∈ hit.B` (since `b ∈ hit.B` and `a ∉ L` and `Q.adj.Adj b a`), walk in `branch(0, c)` to `L`!
            have ha_ltQ : a < Q.n := hit.hM.2.2.1 _ (gridVertex_lt (by omega) (by omega)) a ha
            have haB : a ∈ hit.B := hit.hB_comp.2.2 b hbB a ha_ltQ (fun hL => haL (List.mem_toFinset.mp hL)) habQ.symm
            have hbaF : F.adj.Adj b a := (hQF_adj b (Finset.mem_union_left _ hbB) a (Finset.mem_union_left _ haB)).mp habQ.symm
            have haA3 : a ∈ A3 := hA3_comp.2.2 b hbA3 a (Finset.mem_range.mp (hB_sub_F haB))
              (fun hK3 => hnorth_notK3 0 (by omega) a ha (List.mem_toFinset.mp hK3)) hbaF
            -- Pick `uL ∈ hit.L.verts ∩ branch(0, c)` (index `c` on cycle `0`).
            let kL : Fin (ringLen h 0) := ⟨c, by unfold ringLen; omega⟩
            have hring0 : ringVert h 0 kL.1 = gridVertex h 0 c := by
              unfold ringVert ringCoord kL; dsimp only; rw [ite_eq_left (by omega), Nat.zero_add]
            let uL := (hit.L.seg kL).head (hit.L.seg_ne kL)
            have huL_br : uL ∈ hit.M.branchSet (gridVertex h 0 c) :=
              hring0 ▸ hit.L.seg_in_branch kL uL (List.head_mem _)
            have huL_L : uL ∈ hit.L.verts := hit.L.verts_mem_iff.mpr ⟨kL, List.head_mem _⟩
            obtain ⟨q⟩ := (hit.hM.2.2.2.1 _ (gridVertex_lt (by omega) (by omega))).preconnected ⟨a, ha⟩ ⟨uL, huL_br⟩
            have hreach_L : ∀ {s t : {w // w ∈ hit.M.branchSet (gridVertex h 0 c)}}
                (w : (Q.adj.induce (hit.M.branchSet (gridVertex h 0 c))).Walk s t),
                s.1 ∈ A3 → t.1 ∈ hit.L.verts → False := by
              intro s t w; induction w with
              | @nil s => intro hsA3 hsL; exact Finset.disjoint_left.mp hB_comp_F.1 (hA3_sub_B hsA3) (List.mem_toFinset.mpr hsL)
              | @cons s s₁ t hss1 _ ihw =>
                intro hsA3 htL
                have hsB : s.1 ∈ hit.B := hA3_sub_B hsA3
                by_cases hs1L : s₁.1 ∈ hit.L.verts
                · have hss1_F : F.adj.Adj s.1 s₁.1 := (hQF_adj s.1 (Finset.mem_union_left _ hsB)
                    s₁.1 (Finset.mem_union_right _ (List.mem_toFinset.mpr hs1L))).mp hss1
                  exact hA3_no_L s.1 hsA3 s₁.1 hs1L hss1_F
                · have hs1_ltQ : s₁.1 < Q.n := hit.hM.2.2.1 _ (gridVertex_lt (by omega) (by omega)) s₁.1 s₁.2
                  have hs1B : s₁.1 ∈ hit.B := hit.hB_comp.2.2 s.1 hsB s₁.1 hs1_ltQ (fun hL => hs1L (List.mem_toFinset.mp hL)) hss1
                  have hss1_F : F.adj.Adj s.1 s₁.1 := (hQF_adj s.1 (Finset.mem_union_left _ hsB) s₁.1 (Finset.mem_union_left _ hs1B)).mp hss1
                  have hs1A3 : s₁.1 ∈ A3 := hA3_comp.2.2 s.1 hsA3 s₁.1 (Finset.mem_range.mp (hB_sub_F hs1B))
                    (fun hK3 => hnorth_notK3 0 (by omega) s₁.1 s₁.2 (List.mem_toFinset.mp hK3)) hss1_F
                  exact ihw hs1A3 htL
            exact hreach_L q haA3 huL_L
        · obtain ⟨a, ha, b, hb, habQ⟩ := hM_adj_Q (grid_adj_vert (r := h) (c := h) (by omega) (by omega) :
            (grid h h).adj.Adj (gridVertex h row c) (gridVertex h (row + 1) c))
          have haB := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) a ha
          have hbB := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) b hb
          have habF : F.adj.Adj b a := (hQF_adj b (Finset.mem_union_left _ hbB) a (Finset.mem_union_left _ haB)).mp habQ.symm
          have ha_notA3 : a ∉ A3 := ih (by omega) (by omega) a ha
          exact ⟨b, hb, fun hbA3 => ha_notA3 (hA3_comp.2.2 b hbA3 a (Finset.mem_range.mp (hB_sub_F haB))
            (fun hK3 => hnorth_notK3 row (by omega) a ha (List.mem_toFinset.mp hK3)) habF)⟩
      obtain ⟨u, hu_br, hu_notA3⟩ := hex_out
      intro v hv_br hvA3
      obtain ⟨q⟩ := (hit.hM.2.2.2.1 _ (gridVertex_lt (by omega) (by omega))).preconnected ⟨v, hv_br⟩ ⟨u, hu_br⟩
      have hstay : ∀ {s t : {w // w ∈ hit.M.branchSet (gridVertex h (row + 1) c)}}
          (w : (Q.adj.induce (hit.M.branchSet (gridVertex h (row + 1) c))).Walk s t),
          s.1 ∈ A3 → t.1 ∈ A3 := by
        intro s t w; induction w with
        | nil => exact id
        | @cons s s₁ t hss1 _ ihw =>
          intro hsA3
          have hsB := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) s.1 s.2
          have hs1B := squareGridHit_inner_subset_B hit (by omega) (by omega) (by omega) (by omega) s₁.1 s₁.2
          have hss1_F : F.adj.Adj s.1 s₁.1 := (hQF_adj s.1 (Finset.mem_union_left _ hsB) s₁.1 (Finset.mem_union_left _ hs1B)).mp hss1
          exact ihw (hA3_comp.2.2 s.1 hsA3 s₁.1 (Finset.mem_range.mp (hB_sub_F hs1B))
            (fun hK3 => hnorth_notK3 (row + 1) (by omega) s₁.1 s₁.2 (List.mem_toFinset.mp hK3)) hss1_F)
      exact hu_notA3 (hstay q hvA3)
  have hK_notA3 : ∀ v ∈ K.verts, v ∉ A3 := by
    -- Pick `uK ∈ K.verts ∩ branch(r, c)` (`k = c - r` on cycle `r`).
    let kR : Fin (ringLen h r) := ⟨c - r, by unfold ringLen; omega⟩
    have hring_r : ringVert h r kR.1 = gridVertex h r c := by
      unfold ringVert ringCoord kR; dsimp only; rw [ite_eq_left (by omega), show r + (c - r) = c by omega]
    let uK := (K.seg kR).head (K.seg_ne kR)
    have huK_br : uK ∈ hit.M.branchSet (gridVertex h r c) := hring_r ▸ K.seg_in_branch kR uK (List.head_mem _)
    have huK_K : uK ∈ K.verts := K.verts_mem_iff.mpr ⟨kR, List.head_mem _⟩
    have huK_notA3 : uK ∉ A3 := hnorth_notA3 r hr1 le_rfl uK huK_br
    -- Since `K.verts` is connected in `F` and avoids `K3.verts`, no vertex of `K.verts` can lie in `A3`!
    have hK_conn : F.IsConnectedSet ((K.verts.toFinset : Finset ℕ) : Set ℕ) := by
      have hfull := simple_cycle_arc_connected (by omega) (K.verts_nodup hr_bd hit.hM) hK_adj_F 0 K.verts.length (by omega) le_rfl
      have hset : ((Finset.range K.verts.length).image fun t => K.verts[(0 + t) % K.verts.length]'(Nat.mod_lt _ (by omega))) = K.verts.toFinset := by
        ext v; simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, Nat.zero_add]
        constructor
        · rintro ⟨t, _, rfl⟩; exact List.getElem_mem _
        · intro hv; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
          exact ⟨t, ht, by simp [Nat.mod_eq_of_lt ht]⟩
      rw [hset] at hfull; exact hfull
    intro v hvK hvA3
    obtain ⟨q⟩ := hK_conn.preconnected ⟨v, List.mem_toFinset.mpr hvK⟩ ⟨uK, List.mem_toFinset.mpr huK_K⟩
    have hstay : ∀ {s t : {w // w ∈ (K.verts.toFinset : Set ℕ)}}
        (w : (F.adj.induce (K.verts.toFinset : Set ℕ)).Walk s t), s.1 ∈ A3 → t.1 ∈ A3 := by
      intro s t w; induction w with
      | nil => exact id
      | @cons s s₁ t hss1 _ ihw =>
        intro hsA3
        have hs1_lt : s₁.1 < F.n := Finset.mem_range.mp (hB_sub_F (hK_sub_B s₁.2))
        have hs1_notK3 : s₁.1 ∉ K3.verts.toFinset := fun hK3 =>
          hK_notK3 s₁.1 (List.mem_toFinset.mp s₁.2) (List.mem_toFinset.mp hK3)
        exact ihw (hA3_comp.2.2 s.1 hsA3 s₁.1 hs1_lt hs1_notK3 hss1)
    exact huK_notA3 (hstay q hvA3)
  have hA3_no_K : ∀ a ∈ A3, ∀ v ∈ K.verts, ¬ F.adj.Adj a v := by
    intro a haA3 v hvK hav
    have hv_lt : v < F.n := Finset.mem_range.mp (hB_sub_F (hK_sub_B (List.mem_toFinset.mpr hvK)))
    have hv_notK3 : v ∉ K3.verts.toFinset := fun hK3 => hK_notK3 v hvK (List.mem_toFinset.mp hK3)
    exact hK_notA3 v hvK (hA3_comp.2.2 a haA3 v hv_lt hv_notK3 hav)
  have hA3_sub_A : A3 ⊆ A := by
    intro v hvA3
    obtain ⟨q⟩ := hA3_comp.2.1.preconnected ⟨x, hx_A3⟩ ⟨v, hvA3⟩
    have hstay : ∀ {s t : {w // w ∈ (A3 : Set ℕ)}} (w : (F.adj.induce (A3 : Set ℕ)).Walk s t),
        s.1 ∈ A → t.1 ∈ A := by
      intro s t w; induction w with
      | nil => exact id
      | @cons s s₁ t hss1 _ ihw =>
        intro hsA
        have hs1_lt : s₁.1 < F.n := Finset.mem_range.mp (Finset.mem_filter.mp s₁.2).1
        have hs1_notK : s₁.1 ∉ K.verts.toFinset := fun hK => hK_notA3 s₁.1 (List.mem_toFinset.mp hK) s₁.2
        exact ihw (hA_comp.2.2 s.1 hsA s₁.1 hs1_lt hs1_notK hss1)
    exact hstay q hx_A
  -- 3. `A \ A3` is connected in `F`: every vertex of `A \ A3` walks in `A` to first hit in `K3.verts ⊆ A \ A3`.
  have hAkeep_conn : F.IsConnectedSet ((A \ A3 : Finset ℕ) : Set ℕ) := by
    have hk0_mem : K3.verts[0]'(by omega) ∈ A \ A3 := Finset.mem_sdiff.mpr
      ⟨hK3_sub_A (List.mem_toFinset.mpr (List.getElem_mem (by omega))),
       fun hA3 => (Finset.mem_filter.mp hA3).2.1 (List.getElem_mem (by omega))⟩
    have hK3_conn : F.IsConnectedSet ((K3.verts.toFinset : Finset ℕ) : Set ℕ) := by
      have hfull := simple_cycle_arc_connected (by omega) hK3_nd hK3_adj_F 0 K3.verts.length (by omega) le_rfl
      have hset : ((Finset.range K3.verts.length).image fun t => K3.verts[(0 + t) % K3.verts.length]'(Nat.mod_lt _ (by omega))) = K3.verts.toFinset := by
        ext v; simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, Nat.zero_add]
        constructor
        · rintro ⟨t, _, rfl⟩; exact List.getElem_mem _
        · intro hv; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
          exact ⟨t, ht, by simp [Nat.mod_eq_of_lt ht]⟩
      rw [hset] at hfull; exact hfull
    refine { nonempty := ⟨⟨K3.verts[0]'(by omega), hk0_mem⟩⟩, preconnected := fun a b => ?_ }
    have htoK3 : ∀ u : {v // v ∈ ((A \ A3 : Finset ℕ) : Set ℕ)},
        (F.adj.induce ((A \ A3 : Finset ℕ) : Set ℕ)).Reachable u ⟨K3.verts[0]'(by omega), hk0_mem⟩ := by
      intro u
      obtain ⟨q⟩ := hA_comp.2.1.preconnected ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
        ⟨K3.verts[0]'(by omega), hK3_sub_A (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩
      have hfirstK3 : ∀ {s t : {v // v ∈ (A : Set ℕ)}} (w : (F.adj.induce (A : Set ℕ)).Walk s t)
          (hsA3 : s.1 ∉ A3), t.1 ∈ K3.verts.toFinset →
          ∃ (k : ℕ) (hk : k ∈ K3.verts.toFinset),
            (F.adj.induce ((A \ A3 : Finset ℕ) : Set ℕ)).Reachable
              ⟨s.1, Finset.mem_sdiff.mpr ⟨s.2, hsA3⟩⟩
              ⟨k, Finset.mem_sdiff.mpr ⟨hK3_sub_A hk, fun hA3 => Finset.disjoint_left.mp hA3_comp.1 hA3 hk⟩⟩ := by
        intro s t w; induction w with
        | @nil s => intro hsA3 hsK3; exact ⟨s.1, hsK3, SimpleGraph.Reachable.refl _⟩
        | @cons s s₁ t hss1 rest ih =>
          intro hsA3 htK3
          by_cases hsK3 : s.1 ∈ K3.verts.toFinset
          · exact ⟨s.1, hsK3, SimpleGraph.Reachable.refl _⟩
          · have hs1_notA3 : s₁.1 ∉ A3 := fun hs1A3 => hsA3 (hA3_comp.2.2 s₁.1 hs1A3 s.1
              (Finset.mem_range.mp (Finset.mem_filter.mp s.2).1) hsK3 hss1.symm)
            obtain ⟨k, hk, hreach⟩ := ih hs1_notA3 htK3
            have hstep : (F.adj.induce ((A \ A3 : Finset ℕ) : Set ℕ)).Adj
                ⟨s.1, Finset.mem_sdiff.mpr ⟨s.2, hsA3⟩⟩
                ⟨s₁.1, Finset.mem_sdiff.mpr ⟨s₁.2, hs1_notA3⟩⟩ := hss1
            exact ⟨k, hk, hstep.reachable.trans hreach⟩
      obtain ⟨k, hk, hreach_k⟩ := hfirstK3 q (Finset.mem_sdiff.mp u.2).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
      obtain ⟨pk⟩ := hK3_conn.preconnected ⟨k, hk⟩ ⟨K3.verts[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩
      let hom : (F.adj.induce ((K3.verts.toFinset : Finset ℕ) : Set ℕ)) →g (F.adj.induce ((A \ A3 : Finset ℕ) : Set ℕ)) :=
        { toFun := fun t => ⟨t.1, Finset.mem_sdiff.mpr ⟨hK3_sub_A t.2, fun hA3 => Finset.disjoint_left.mp hA3_comp.1 hA3 t.2⟩⟩
          map_rel' := fun h => h }
      exact hreach_k.trans ⟨pk.map hom⟩
    exact (htoK3 a).trans (htoK3 b).symm
  exact ⟨hK3_sub_A, hA3_sub_A, hA3_no_K, hAkeep_conn⟩

public section

set_option maxHeartbeats 1600000 in
/-- **Lemma 9.4 (Deleting a grid centre)** (`lem:r5c-clearing`, Section 9):
under `RimHypotheses J Ω d b`, if the vertex-induced residual `F = (rimAugGraph J Ω)[V_F]` is
nonplanar and `hit` is a square-grid hit of parameter `p = rimParam d b` in the suffix quotient
`F / U` reporting centre vertex `x`, then `x ∈ V_F`, deleting `x` preserves nonplanarity of `F`,
and deleting `x` preserves **exactly** the permitted pairs `(C, E_C, W, E_H)` with their original
vertex and edge copy identifiers. -/
theorem lemma_9_4 {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b)
    {V_F U : Finset ℕ} {x : ℕ}
    (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n)
    (hU : U ⊆ Finset.range (rimAugGraph J Ω).n)
    (hnonplan : ¬ (residualGraph (rimAugGraph J Ω) V_F).EmbedsIn 2 True)
    (hit : SquareGridHit (rimParam d b)
      (suffixQuotient (residualGraph (rimAugGraph J Ω) V_F) U)
      (rimAugGraph J Ω).n x) :
    x ∈ V_F ∧
    ¬ (residualGraph (rimAugGraph J Ω) (V_F.erase x)).EmbedsIn 2 True ∧
    ∀ (C E_C : List ℕ) (W E_H : Finset ℕ),
      IsPermittedPair J Ω d V_F C E_C W E_H ↔
        IsPermittedPair J Ω d (V_F.erase x) C E_C W E_H := by
  classical
  let F₀ := rimAugGraph J Ω
  let F := residualGraph F₀ V_F
  let Fx := residualGraph F₀ (V_F.erase x)
  let Q := suffixQuotient F U
  let p := rimParam d b
  let h := hParam p
  let c := gridCenterRow p
  have hp_def : p = rimParam d b := rfl
  have hpp_def : 4 * p * p = 4 * (rimParam d b) * (rimParam d b) := rfl
  have hp4 : 4 ≤ rimParam d b := by unfold rimParam; omega
  have hh_def : h = hParam (rimParam d b) := rfl
  have hc_def : c = gridCenterRow (rimParam d b) := rfl
  have hc_eq : gridCenterRow (rimParam d b) = 4 * (rimParam d b) * (rimParam d b) + (rimParam d b) + 2 := rfl
  have hh_eq : hParam (rimParam d b) = 2 * gridCenterRow (rimParam d b) + 1 := hParam_eq (rimParam d b)
  have hh5 : 5 ≤ hParam (rimParam d b) := hParam_ge_five (rimParam d b)
  have hc_ge6 : 6 ≤ gridCenterRow (rimParam d b) := by unfold gridCenterRow; omega
  have hF₀_val : F₀.IsValid := rimAugGraph_isValid hH.1
  have hF_val : F.IsValid := residualGraph_isValid hF₀_val V_F
  have hFx_val : Fx.IsValid := residualGraph_isValid hF₀_val (V_F.erase x)
  have hF_n : F.n = F₀.n := rfl
  obtain ⟨hPkt_sub, _, hB_comp_F, hPkt_plan_F, hQF_adj, M_in, hMin, hMin_br⟩ :=
    lift_pocket_to_residual hF_val hU hit
  have hB_sub_F : hit.B ⊆ Finset.range F.n := fun v hv =>
    (Finset.mem_sdiff.mp (hPkt_sub (Finset.mem_union_left _ hv))).1
  have hL_sub_F : hit.L.verts.toFinset ⊆ Finset.range F.n := fun v hv =>
    (Finset.mem_sdiff.mp (hPkt_sub (Finset.mem_union_right _ hv))).1
  have hL_nd : hit.L.verts.Nodup := hit.L.verts_nodup (by omega) hit.hM
  have hL_len8 : 8 ≤ hit.L.verts.length := le_trans (ringLen_pos (h := hParam p) (by omega)) hit.L.verts_len_ge
  have hL_adj_F : ∀ i : Fin hit.L.verts.length,
      F.adj.Adj hit.L.verts[i] (hit.L.verts[(i.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := fun i =>
    (hQF_adj _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem i.2)))
      _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))).mp
      (hit.L.verts_cycle_adj (by omega) i)
  -- 1. Show `x ∈ V_F` (since `hit.B` is connected in `F` of size ≥ 2, every vertex of `hit.B` has an `F`-edge).
  have hx_B : x ∈ hit.B := hit.hB_center x hit.hx_center
  have hx_VF : x ∈ V_F := by
    have h11 := squareGridHit_inner_subset_B hit (row := 1) (col := 1) le_rfl (by omega) le_rfl (by omega)
    obtain ⟨⟨a, ha⟩⟩ := (hit.hM.2.2.2.1 (gridVertex h 1 1) (gridVertex_lt (r := h) (c := h) (by omega) (by omega))).nonempty
    have hax_ne : a ≠ x := fun hEq => Set.disjoint_left.mp
      (hit.hM.2.2.2.2.1 (gridVertex h 1 1) (gridVertex_lt (r := h) (c := h) (by omega) (by omega))
        (gridVertex h c c) (gridVertex_lt (r := h) (c := h) (by omega) (by omega))
        (by intro hG; have := gridVertex_inj (by omega : 1 < h) (by omega : c < h) hG; omega))
      ha (by rw [hEq]; exact hit.hx_center)
    obtain ⟨q⟩ := hB_comp_F.2.1.preconnected ⟨x, hx_B⟩ ⟨a, h11 a ha⟩
    cases q with
    | nil => exact absurd rfl hax_ne.symm
    | cons hstep _ => exact (residualGraph_adj_iff.mp hstep).1
  -- Helper: `residualGraph F (Finset.range F.n \ {x})` and `Fx` have identical adjacencies.
  have hF_delx_adj : ∀ u v, (residualGraph F (Finset.range F.n \ {x})).adj.Adj u v ↔ Fx.adj.Adj u v := by
    intro u v
    simp only [F, Fx, residualGraph_adj_iff, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hu_ne⟩, ⟨_, hv_ne⟩, huVF, hvVF, huv⟩
      exact ⟨⟨hu_ne, huVF⟩, ⟨hv_ne, hvVF⟩, huv⟩
    · rintro ⟨⟨hu_ne, huVF⟩, ⟨hv_ne, hvVF⟩, huv⟩
      exact ⟨⟨Finset.mem_range.mp (hVF huVF), hu_ne⟩, ⟨Finset.mem_range.mp (hVF hvVF), hv_ne⟩, huVF, hvVF, huv⟩
  -- 2. For any `r` with `1 ≤ r ≤ c - 1` and `K : PhysicalPerimeter Q h r hit.M`, `F - A_r` is nonplanar!
  have hnonplan_minus_A : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ c - 1)
      (K : PhysicalPerimeter Q h r hit.M),
      let A : Finset ℕ := (Finset.range F.n).filter fun v =>
        v ∉ K.verts ∧ (residualGraph F (Finset.range F.n \ K.verts.toFinset)).adj.Reachable x v
      ¬ (residualGraph F (Finset.range F.n \ A)).EmbedsIn 2 True := by
    intro r hr1 hr2 K A hplan_noA
    obtain ⟨_, _, _, _, _, _, hA_sub_B, hA_no_L, hBkeep_conn⟩ := center_component_props hF_val hU hit hr1 hr2 K
    have hF_plan : F.EmbedsIn 2 True :=
      (pocket_disk_deletion_iff_planar hF_val (by omega) hL_nd
        (fun v hv => Finset.mem_range.mp (hL_sub_F (List.mem_toFinset.mpr hv)))
        hL_adj_F hB_sub_F hB_comp_F hPkt_plan_F Finset.Subset.rfl hA_sub_B hBkeep_conn hA_no_L).mp hplan_noA
    exact hnonplan hF_plan
  -- In particular, taking `K` at `r = 1`, `x ∈ A_1` so `F - x` is nonplanar!
  have hFx_nonplan : ¬ Fx.EmbedsIn 2 True := by
    intro hFx_plan
    obtain ⟨K1⟩ := exists_physicalPerimeter (r := 1) (by omega) hit.hM
    obtain ⟨hx_A1, _, _, _, _, _, _, _, _⟩ := center_component_props hF_val hU hit le_rfl (by omega) K1
    apply hnonplan_minus_A 1 le_rfl (by omega) K1
    refine embedsIn_sphere_of_adj_le (residualGraph_isValid hF_val _) hFx_val (fun u v huv => ?_) hFx_plan
    obtain ⟨hu, hv, huvF⟩ := residualGraph_adj_iff.mp huv
    refine (hF_delx_adj u v).mp (residualGraph_adj_iff.mpr ⟨?_, ?_, huvF⟩)
    · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun hx => (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mp hx ▸ hx_A1)⟩
    · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun hx => (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mp hx ▸ hx_A1)⟩
  -- 3. Permitted pairs agree in both directions!
  refine ⟨hx_VF, hFx_nonplan, fun C E_C W E_H => ?_⟩
  -- Shared core: if `(C, E_C, W, E_H)` is permitted in EITHER `V_F` or `V_F.erase x`, then there exists a clean
  -- perimeter `K_r` (`p + 1 ≤ r ≤ p + 4p²`) such that `W` misses `A_r ∪ V(K_r)`.
  have hclean_of_perm : (IsPermittedPair J Ω d V_F C E_C W E_H ∨ IsPermittedPair J Ω d (V_F.erase x) C E_C W E_H) →
      ∃ (r : ℕ) (_ : p + 1 ≤ r) (_ : r ≤ p + 4 * p * p) (K : PhysicalPerimeter Q h r hit.M),
        let A : Finset ℕ := (Finset.range F.n).filter fun v =>
          v ∉ K.verts ∧ (residualGraph F (Finset.range F.n \ K.verts.toFinset)).adj.Reachable x v
        (∀ v ∈ K.verts, v ∉ W) ∧ Disjoint W A := by
    intro hPor
    have hno_grid : ¬ ∃ M_p : MinorModel,
        M_p.IsModel (grid p p) (residualGraph F (Finset.range F.n \ {x})) ∧
        M_p.IsRootedIn (grid p p) (W : Set ℕ) := by
      rintro ⟨M_p, hMp, hMp_root⟩
      -- Convert `M_p` to a model in `Fx` (same adjacencies) and also in `F` (subrelation).
      have hMp_in : ∀ (G' : Graph), G'.n = F.n →
          (∀ u v, (residualGraph F (Finset.range F.n \ {x})).adj.Adj u v → G'.adj.Adj u v) →
          ∃ M' : MinorModel, M'.IsModel (grid p p) G' ∧ M'.IsRootedIn (grid p p) (W : Set ℕ) := by
        intro G' hGn hle
        have hedge : ∀ j : Fin (grid p p).m, ∃ idx : Fin G'.m,
            ∃ a ∈ M_p.branchSet ((grid p p).edge j).1, ∃ b ∈ M_p.branchSet ((grid p p).edge j).2,
              Joins (G'.edge idx) a b := by
          intro j
          obtain ⟨hgm, a, ha, b, hb, hJ⟩ := hMp.2.2.2.2.2 j
          have hlt := grid_isValid p p _ (List.getElem_mem j.2)
          have hne_g := (grid_isSimple p p).2.1 _ (List.getElem_mem j.2)
          have hab : a ≠ b := fun hEq => Set.disjoint_left.mp
            (hMp.2.2.2.2.1 _ hlt.1 _ hlt.2 hne_g) ha (hEq ▸ hb)
          have hadj' : G'.adj.Adj a b := hle a b ⟨hab, _, List.getElem_mem hgm, hJ⟩
          obtain ⟨_, e, he, hJ'⟩ := hadj'
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
          exact ⟨⟨idx, hidx⟩, a, ha, b, hb, hJ'⟩
        refine ⟨⟨M_p.branch, List.ofFn fun j : Fin (grid p p).m => (hedge j).choose.1⟩,
          ⟨hMp.1, by simp, fun z hz v hv => hGn ▸ hMp.2.2.1 z hz v hv, fun z hz => ?_, hMp.2.2.2.2.1, fun j => ?_⟩,
          hMp_root⟩
        · have hc := hMp.2.2.2.1 z hz
          refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
          obtain ⟨q⟩ := hc.preconnected a b
          let hom : ((residualGraph F (Finset.range F.n \ {x})).adj.induce (M_p.branchSet z)) →g (G'.adj.induce (M_p.branchSet z)) :=
            { toFun := id, map_rel' := fun h => hle _ _ h }
          exact ⟨q.map hom⟩
        · have hget : (List.ofFn fun j : Fin (grid p p).m => (hedge j).choose.1).getD j.1 0 = (hedge j).choose.1 := by
            rw [List.getD_eq_getElem _ _ (by simp)]; simp
          refine ⟨by rw [hget]; exact (hedge j).choose.2, ?_⟩
          obtain ⟨a, ha, b, hb, hJ⟩ := (hedge j).choose_spec
          exact ⟨a, ha, b, hb, by simpa [hget] using hJ⟩
      rcases hPor with hP | hPx
      · obtain ⟨M', hM', hM'r⟩ := hMp_in F rfl (fun u v h => (residualGraph_adj_iff.mp h).2.2)
        exact lemma_9_2_no_rooted_grid hH hP hM' hM'r
      · obtain ⟨M', hM', hM'r⟩ := hMp_in Fx rfl (fun u v h => (hF_delx_adj u v).mp h)
        exact lemma_9_2_no_rooted_grid hH hPx hM' hM'r
    obtain ⟨r, hr1, hr2, K, hK_clean⟩ :=
      exists_clean_concentric_perimeter (by omega) hit hMin hMin_br hno_grid
    let A : Finset ℕ := (Finset.range F.n).filter fun v =>
      v ∉ K.verts ∧ (residualGraph F (Finset.range F.n \ K.verts.toFinset)).adj.Reachable x v
    obtain ⟨hx_A, _, _, _, _, hA_comp, _, _, _⟩ :=
      center_component_props hF_val hU hit (by omega) (by omega) K
    -- `W` is connected in `F` (from `lemma_9_2_connected_residual` in either `V_F` or
    -- `V_F.erase x`).
    have hW_conn_F : F.IsConnectedSet (W : Set ℕ) := by
      rcases hPor with hP | hPx
      · exact lemma_9_2_connected_residual hH hP
      · have hc := lemma_9_2_connected_residual hH hPx
        refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
        obtain ⟨q⟩ := hc.preconnected a b
        let hom : (Fx.adj.induce (W : Set ℕ)) →g (F.adj.induce (W : Set ℕ)) :=
          { toFun := id, map_rel' := fun h =>
              let ⟨ha, hb, hab⟩ := residualGraph_adj_iff.mp h
              residualGraph_adj_iff.mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩ }
        exact ⟨q.map hom⟩
    -- If `W` met `A`, connectedness of `W` off `K.verts` would put `W ⊆ A`, making `F - A` a subgraph of the planar exterior!
    have hdisj_WA : Disjoint W A := by
      rw [Finset.disjoint_left]
      intro w₀ hw₀W hw₀A
      have hW_sub_A : W ⊆ A := by
        intro w hwW
        obtain ⟨q⟩ := hW_conn_F.preconnected ⟨w₀, hw₀W⟩ ⟨w, hwW⟩
        have hstay : ∀ {s t : {u // u ∈ (W : Set ℕ)}} (walk : (F.adj.induce (W : Set ℕ)).Walk s t),
            s.1 ∈ A → t.1 ∈ A := by
          intro s t walk; induction walk with
          | nil => exact id
          | @cons s s₁ t hss1 _ ih =>
            intro hsA
            have hs1_lt : s₁.1 < F.n := by
              rcases hPor with hP | hPx
              · exact Finset.mem_range.mp (hVF (hP.2.2.1 s₁.2))
              · exact Finset.mem_range.mp (hVF (Finset.mem_of_mem_erase (hPx.2.2.1 s₁.2)))
            have hs1_notK : s₁.1 ∉ K.verts.toFinset := fun hK => hK_clean s₁.1 (List.mem_toFinset.mp hK) s₁.2
            exact ih (hA_comp.2.2 s.1 hsA s₁.1 hs1_lt hs1_notK hss1)
        exact hstay q hw₀A
      -- Contradict `hnonplan_minus_A r ... K` using the planar exterior!
      apply hnonplan_minus_A r (by omega) (by omega) K
      have hsub_ext : ∀ (V' : Finset ℕ), (V' = V_F ∨ V' = V_F.erase x) →
          IsPermittedPair J Ω d V' C E_C W E_H →
          (residualGraph F (Finset.range F.n \ A)).EmbedsIn 2 True := by
        intro V' hV' hP'
        have hExt_val : (exteriorWithHub J Ω V' C W E_H).IsValid :=
          exteriorWithHub_isValid hH.1 hP'.2.1 W E_H
        refine embedsIn_sphere_of_adj_le (residualGraph_isValid hF_val _) hExt_val (fun u v huv => ?_) hP'.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨hu_noA, hv_noA, huvF⟩ := residualGraph_adj_iff.mp huv
        obtain ⟨huVF, hvVF, huv₀⟩ := residualGraph_adj_iff.mp huvF
        have hu_notA : u ∉ A := (Finset.mem_sdiff.mp hu_noA).2
        have hv_notA : v ∉ A := (Finset.mem_sdiff.mp hv_noA).2
        have hu_notW : u ∉ W := fun h => hu_notA (hW_sub_A h)
        have hv_notW : v ∉ W := fun h => hv_notA (hW_sub_A h)
        have hu_V' : u ∈ V' := by
          rcases hV' with rfl | rfl; exact huVF
          exact Finset.mem_erase.mpr ⟨fun h => hu_notA (h ▸ hx_A), huVF⟩
        have hv_V' : v ∈ V' := by
          rcases hV' with rfl | rfl; exact hvVF
          exact Finset.mem_erase.mpr ⟨fun h => hv_notA (h ▸ hx_A), hvVF⟩
        obtain ⟨hne, e, he, hJ⟩ := huv₀
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        change Joins (F₀.edge ⟨idx, hidx⟩) u v at hJ
        have hidx_notEH : idx ∉ E_H := by
          intro hEH
          obtain ⟨hjm, h1W, h2W⟩ := hP'.2.2.2.2.2.2.1 idx hEH
          have hedge_eq : F₀.edge ⟨idx, hidx⟩ = J.edge ⟨idx, hjm⟩ := rimAugGraph_edge_orig hjm
          rw [hedge_eq] at hJ
          rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu_notW (h1 ▸ h1W)
          · exact hu_notW (h2 ▸ h2W)
        refine ⟨hne, F₀.edge ⟨idx, hidx⟩, List.mem_append_left _ (List.mem_filterMap.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩), hJ⟩
        have h1_ext : (F₀.edge ⟨idx, hidx⟩).1 ∈ V' \ (W \ C.toFinset) := by
          rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact Finset.mem_sdiff.mpr ⟨hu_V', fun h => hu_notW (Finset.mem_sdiff.mp h).1⟩
          · rw [h1]; exact Finset.mem_sdiff.mpr ⟨hv_V', fun h => hv_notW (Finset.mem_sdiff.mp h).1⟩
        have h2_ext : (F₀.edge ⟨idx, hidx⟩).2 ∈ V' \ (W \ C.toFinset) := by
          rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact Finset.mem_sdiff.mpr ⟨hv_V', fun h => hv_notW (Finset.mem_sdiff.mp h).1⟩
          · rw [h2]; exact Finset.mem_sdiff.mpr ⟨hu_V', fun h => hu_notW (Finset.mem_sdiff.mp h).1⟩
        change (if idx ∉ E_H ∧ (F₀.edge ⟨idx, hidx⟩).1 ∈ V' \ (W \ C.toFinset) ∧ (F₀.edge ⟨idx, hidx⟩).2 ∈ V' \ (W \ C.toFinset)
          then some (F₀.edge ⟨idx, hidx⟩) else none) = some (F₀.edge ⟨idx, hidx⟩)
        simp only [hidx_notEH, not_false_eq_true, h1_ext, h2_ext, and_self, ↓reduceIte]
      rcases hPor with hP | hPx
      · exact hsub_ext V_F (Or.inl rfl) hP
      · exact hsub_ext (V_F.erase x) (Or.inr rfl) hPx
    exact ⟨r, hr1, hr2, K, hK_clean, hdisj_WA⟩
  -- Shared exterior planarity equivalence when `W` misses `A_r ∪ V(K_r)`.
  have hext_iff : ∀ (r : ℕ) (_ : p + 1 ≤ r) (_ : r ≤ p + 4 * p * p) (K : PhysicalPerimeter Q h r hit.M),
      let A : Finset ℕ := (Finset.range F.n).filter fun v =>
        v ∉ K.verts ∧ (residualGraph F (Finset.range F.n \ K.verts.toFinset)).adj.Reachable x v
      (∀ v ∈ K.verts, v ∉ W) → Disjoint W A →
      (∀ v ∈ C, v < J.n) → C.toFinset ⊆ W →
      (∀ j ∈ E_H, ∃ hj : j < J.m, (J.edge ⟨j, hj⟩).1 ∈ W ∧ (J.edge ⟨j, hj⟩).2 ∈ W) →
      ((exteriorWithHub J Ω V_F C W E_H).EmbedsIn 2 True ↔
        (exteriorWithHub J Ω (V_F.erase x) C W E_H).EmbedsIn 2 True) := by
    intro r hr1 hr2 K A hK_clean hdisj_WA hC_lt hC_sub hEH_ends
    have hr_c2 : r ≤ c - 2 := by omega
    obtain ⟨K3⟩ := exists_physicalPerimeter (r := c - 1) (by omega) hit.hM
    obtain ⟨hx_A, hK_sub_B, hK_nd, hK_len8, hK_adj_F, hA_comp, hA_sub_B, _, _⟩ :=
      center_component_props hF_val hU hit (by omega) (by omega) K
    obtain ⟨hx_A3, _, _, _, _, _, _, _, _⟩ :=
      center_component_props hF_val hU hit (by omega) le_rfl K3
    obtain ⟨_, hA3_sub_A, hA3_no_K, hAkeep_conn⟩ :=
      side3_inside_center_component hF_val hU hit (by omega) hr_c2 K K3
    let A3 : Finset ℕ := (Finset.range F.n).filter fun v =>
      v ∉ K3.verts ∧ (residualGraph F (Finset.range F.n \ K3.verts.toFinset)).adj.Reachable x v
    let F_ext := exteriorWithHub J Ω V_F C W E_H
    let F_ext' := exteriorWithHub J Ω (V_F.erase x) C W E_H
    have hFext_val : F_ext.IsValid := exteriorWithHub_isValid hH.1 hC_lt W E_H
    have hFext'_val : F_ext'.IsValid := exteriorWithHub_isValid hH.1 hC_lt W E_H
    -- Every vertex of `A ∪ K.verts` lies in `V_F \ W` (hence in `V_F \ (W \ C)` and `< J.n + 1`).
    have hAK_VF : ∀ v ∈ A ∪ K.verts.toFinset, v ∈ V_F ∧ v ∉ W := by
      intro v hv
      have hv_notW : v ∉ W := by
        rcases Finset.mem_union.mp hv with hvA | hvK
        · exact Finset.disjoint_right.mp hdisj_WA hvA
        · exact hK_clean v (List.mem_toFinset.mp hvK)
      have hvB : v ∈ hit.B := by
        rcases Finset.mem_union.mp hv with hvA | hvK
        · exact hA_sub_B hvA
        · exact hK_sub_B hvK
      have hv_VF : v ∈ V_F := by
        have h11 := squareGridHit_inner_subset_B hit (row := 1) (col := 1) le_rfl (by omega) le_rfl (by omega)
        have h12 := squareGridHit_inner_subset_B hit (row := 1) (col := 2) le_rfl (by omega) (by omega) (by omega)
        obtain ⟨⟨a, ha⟩⟩ := (hit.hM.2.2.2.1 (gridVertex h 1 1) (gridVertex_lt (by omega) (by omega))).nonempty
        obtain ⟨⟨b, hb⟩⟩ := (hit.hM.2.2.2.1 (gridVertex h 1 2) (gridVertex_lt (by omega) (by omega))).nonempty
        have hab_ne : a ≠ b := fun hEq => Set.disjoint_left.mp
          (hit.hM.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (gridVertex_lt (by omega) (by omega))
            (by unfold gridVertex; omega)) ha (hEq ▸ hb)
        obtain ⟨w, hwB, hw_ne⟩ : ∃ w ∈ hit.B, w ≠ v :=
          if hEq : a = v then ⟨b, h12 b hb, fun h => hab_ne (hEq.trans h.symm)⟩ else ⟨a, h11 a ha, hEq⟩
        obtain ⟨q⟩ := hB_comp_F.2.1.preconnected ⟨v, hvB⟩ ⟨w, hwB⟩
        cases q with
        | nil => exact absurd rfl hw_ne.symm
        | cons hstep _ => exact (residualGraph_adj_iff.mp hstep).1
      exact ⟨hv_VF, hv_notW⟩
    -- Adjacencies of `F_ext` inside `A ∪ K.verts` (and incident to `A`) match `F` identically!
    have hFext_adj_in : ∀ u ∈ A ∪ K.verts.toFinset, ∀ v ∈ A ∪ K.verts.toFinset,
        F_ext.adj.Adj u v ↔ F.adj.Adj u v := by
      intro u hu v hv
      obtain ⟨huVF, huW⟩ := hAK_VF u hu
      obtain ⟨hvVF, hvW⟩ := hAK_VF v hv
      have hu_lt : u < F₀.n := Finset.mem_range.mp (hVF huVF)
      have hv_lt : v < F₀.n := Finset.mem_range.mp (hVF hvVF)
      constructor
      · intro huv
        obtain ⟨hne, e, he, hJ⟩ := huv
        simp only [F_ext, exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange,
          List.mem_map] at he
        rcases he with ⟨j, _, hj⟩ | ⟨c', hc', rfl⟩
        · split_ifs at hj with hc
          simp only [Option.some.injEq] at hj; subst hj
          exact residualGraph_adj_iff.mpr ⟨huVF, hvVF, ⟨hne, F₀.edge j, List.getElem_mem j.2, hJ⟩⟩
        · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
          · change freshHub J = u at h1; unfold freshHub at h1; rw [rimAugGraph_n] at hu_lt; omega
          · change freshHub J = v at h1; unfold freshHub at h1; rw [rimAugGraph_n] at hv_lt; omega
      · intro huv
        obtain ⟨_, _, hne, e, he, hJ⟩ := residualGraph_adj_iff.mp huv
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        change Joins (F₀.edge ⟨idx, hidx⟩) u v at hJ
        have hnotEH : idx ∉ E_H := by
          intro hEH
          obtain ⟨hjm, h1W, h2W⟩ := hEH_ends idx hEH
          have hEq : F₀.edge ⟨idx, hidx⟩ = J.edge ⟨idx, hjm⟩ := rimAugGraph_edge_orig hjm
          rw [hEq] at hJ
          rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huW (h1 ▸ h1W)
          · exact huW (h2 ▸ h2W)
        have h1_ext : (F₀.edge ⟨idx, hidx⟩).1 ∈ V_F \ (W \ C.toFinset) := by
          rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact Finset.mem_sdiff.mpr ⟨huVF, fun h => huW (Finset.mem_sdiff.mp h).1⟩
          · rw [h1]; exact Finset.mem_sdiff.mpr ⟨hvVF, fun h => hvW (Finset.mem_sdiff.mp h).1⟩
        have h2_ext : (F₀.edge ⟨idx, hidx⟩).2 ∈ V_F \ (W \ C.toFinset) := by
          rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact Finset.mem_sdiff.mpr ⟨hvVF, fun h => hvW (Finset.mem_sdiff.mp h).1⟩
          · rw [h2]; exact Finset.mem_sdiff.mpr ⟨huVF, fun h => huW (Finset.mem_sdiff.mp h).1⟩
        refine ⟨hne, F₀.edge ⟨idx, hidx⟩, List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩), hJ⟩
        change (if idx ∉ E_H ∧ (F₀.edge ⟨idx, hidx⟩).1 ∈ V_F \ (W \ C.toFinset) ∧ (F₀.edge ⟨idx, hidx⟩).2 ∈ V_F \ (W \ C.toFinset)
          then some (F₀.edge ⟨idx, hidx⟩) else none) = some (F₀.edge ⟨idx, hidx⟩)
        simp only [hnotEH, not_false_eq_true, h1_ext, h2_ext, and_self, ↓reduceIte]
    have hFext_adj_A : ∀ u ∈ A, ∀ v, F_ext.adj.Adj u v → F.adj.Adj u v := by
      intro u huA v huv
      obtain ⟨huVF, huW⟩ := hAK_VF u (Finset.mem_union_left _ huA)
      have hu_lt : u < F₀.n := Finset.mem_range.mp (hVF huVF)
      obtain ⟨hne, e, he, hJ⟩ := huv
      simp only [F_ext, exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, List.mem_map] at he
      rcases he with ⟨j, _, hj⟩ | ⟨c', hc', rfl⟩
      · split_ifs at hj with hc
        simp only [Option.some.injEq] at hj; subst hj
        have hvVF : v ∈ V_F := by
          rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (Finset.mem_sdiff.mp (h2 ▸ hc.2.2)).1
          · exact (Finset.mem_sdiff.mp (h1 ▸ hc.2.1)).1
        exact residualGraph_adj_iff.mpr ⟨huVF, hvVF, ⟨hne, F₀.edge j, List.getElem_mem j.2, hJ⟩⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
        · change freshHub J = u at h1; unfold freshHub at h1; rw [rimAugGraph_n] at hu_lt; omega
        · exact absurd (hC_sub (List.mem_toFinset.mpr (h2 ▸ hc'))) huW
    -- Verify `pocket_disk_deletion_iff_planar` hypotheses for `(F_ext, K.verts, A, A3, {x})`!
    have hA_comp_ext : IsComponentOff F_ext A K.verts.toFinset := by
      refine ⟨hA_comp.1, ?_, ?_⟩
      · refine { nonempty := hA_comp.2.1.nonempty, preconnected := fun a b => ?_ }
        obtain ⟨q⟩ := hA_comp.2.1.preconnected a b
        let hom : (F.adj.induce (A : Set ℕ)) →g (F_ext.adj.induce (A : Set ℕ)) :=
          { toFun := id, map_rel' := fun {r t} hrt =>
              (hFext_adj_in r.1 (Finset.mem_union_left _ r.2) t.1 (Finset.mem_union_left _ t.2)).mpr hrt }
        exact ⟨q.map hom⟩
      · intro u huA v hv_lt hv_notK huv
        have huvF := hFext_adj_A u huA v huv
        have hv_ltF : v < F.n := Finset.mem_range.mp (hVF (residualGraph_adj_iff.mp huvF).2.1)
        exact hA_comp.2.2 u huA v hv_ltF hv_notK huvF
    have hPktA_plan : (residualGraph F_ext (A ∪ K.verts.toFinset)).EmbedsIn 2 True := by
      refine embedsIn_sphere_of_adj_le (residualGraph_isValid hFext_val _)
        (residualGraph_isValid hF_val _) (fun u v huv => ?_) hPkt_plan_F
      obtain ⟨hu, hv, huv_ext⟩ := residualGraph_adj_iff.mp huv
      have huvF := (hFext_adj_in u hu v hv).mp huv_ext
      have huB : u ∈ hit.B := by rcases Finset.mem_union.mp hu with h1 | h2; exact hA_sub_B h1; exact hK_sub_B h2
      have hvB : v ∈ hit.B := by rcases Finset.mem_union.mp hv with h1 | h2; exact hA_sub_B h1; exact hK_sub_B h2
      exact residualGraph_adj_iff.mpr ⟨Finset.mem_union_left _ huB, Finset.mem_union_left _ hvB, huvF⟩
    have hAkeep_ext : F_ext.IsConnectedSet ((A \ A3 : Finset ℕ) : Set ℕ) := by
      refine { nonempty := hAkeep_conn.nonempty, preconnected := fun a b => ?_ }
      obtain ⟨q⟩ := hAkeep_conn.preconnected a b
      let hom : (F.adj.induce ((A \ A3 : Finset ℕ) : Set ℕ)) →g (F_ext.adj.induce ((A \ A3 : Finset ℕ) : Set ℕ)) :=
        { toFun := id, map_rel' := fun {r t} hrt =>
            (hFext_adj_in r.1 (Finset.mem_union_left _ (Finset.mem_sdiff.mp r.2).1)
              t.1 (Finset.mem_union_left _ (Finset.mem_sdiff.mp t.2).1)).mpr hrt }
      exact ⟨q.map hom⟩
    have hiff_del := pocket_disk_deletion_iff_planar hFext_val (by omega) hK_nd
      (fun v hv => by have := Finset.mem_range.mp (hB_sub_F (hK_sub_B (List.mem_toFinset.mpr hv))); dsimp [F_ext, exteriorWithHub]; rw [hF_n, rimAugGraph_n] at this; omega)
      (fun i => (hFext_adj_in _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem i.2)))
        _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))).mpr (hK_adj_F i))
      (fun v hv => Finset.mem_range.mpr (by have := Finset.mem_range.mp (hB_sub_F (hA_sub_B hv)); dsimp [F_ext, exteriorWithHub]; rw [hF_n, rimAugGraph_n] at this; omega))
      hA_comp_ext hPktA_plan (Finset.singleton_subset_iff.mpr hx_A3) hA3_sub_A hAkeep_ext
      (fun a ha v hv hav => hA3_no_K a ha v hv (hFext_adj_A a (hA3_sub_A ha) v hav))
    -- Show `residualGraph F_ext (Finset.range F_ext.n \ {x})` and `F_ext'` have identical adjacencies!
    have hx_notC : x ∉ C := fun hxC => Finset.disjoint_left.mp hdisj_WA (hC_sub (List.mem_toFinset.mpr hxC)) hx_A
    have hsame_ext : ∀ u v, (residualGraph F_ext (Finset.range F_ext.n \ {x})).adj.Adj u v ↔ F_ext'.adj.Adj u v := by
      intro u v
      rw [residualGraph_adj_iff]
      have hVeq : V_F.erase x \ (W \ C.toFinset) = (V_F \ (W \ C.toFinset)).erase x := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      constructor
      · rintro ⟨hu, hv, hne, e, he, hJ⟩
        have hu_ne : u ≠ x := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
        have hv_ne : v ≠ x := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mpr h)
        simp only [F_ext, exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, List.mem_map] at he
        rcases he with ⟨j, _, hj⟩ | ⟨c', hc', rfl⟩
        · split_ifs at hj with hc
          simp only [Option.some.injEq] at hj; subst hj
          have h1_ne : (F₀.edge j).1 ≠ x := by rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩; exact h1 ▸ hu_ne; exact h1 ▸ hv_ne
          have h2_ne : (F₀.edge j).2 ≠ x := by rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩; exact h2 ▸ hv_ne; exact h2 ▸ hu_ne
          refine ⟨hne, F₀.edge j, List.mem_append_left _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange _, ?_⟩), hJ⟩
          change (if j.1 ∉ E_H ∧ (F₀.edge j).1 ∈ V_F.erase x \ (W \ C.toFinset) ∧ (F₀.edge j).2 ∈ V_F.erase x \ (W \ C.toFinset)
            then some (F₀.edge j) else none) = some (F₀.edge j)
          rw [hVeq]
          simp only [hc.1, not_false_eq_true, Finset.mem_erase.mpr ⟨h1_ne, hc.2.1⟩, Finset.mem_erase.mpr ⟨h2_ne, hc.2.2⟩, and_self, ↓reduceIte]
        · exact ⟨hne, (freshHub J, c'), List.mem_append_right _ (List.mem_map.mpr ⟨c', hc', rfl⟩), hJ⟩
      · rintro ⟨hne, e, he, hJ⟩
        have hu_lt : u < F_ext.n := by
          have := hFext'_val e he; rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [← h1]; exact this.1
          · rw [← h2]; exact this.2
        have hv_lt : v < F_ext.n := by
          have := hFext'_val e he; rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact this.2
          · rw [← h1]; exact this.1
        simp only [F_ext', exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, List.mem_map] at he
        rcases he with ⟨j, _, hj⟩ | ⟨c', hc', rfl⟩
        · split_ifs at hj with hc
          simp only [Option.some.injEq] at hj; subst hj
          rw [hVeq] at hc
          have h1 := Finset.mem_erase.mp hc.2.1; have h2 := Finset.mem_erase.mp hc.2.2
          have hu_ne : u ≠ x := by rcases hJ with ⟨h1', _⟩ | ⟨_, h2'⟩; exact h1' ▸ h1.1; exact h2' ▸ h2.1
          have hv_ne : v ≠ x := by rcases hJ with ⟨_, h2'⟩ | ⟨h1', _⟩; exact h2' ▸ h2.1; exact h1' ▸ h1.1
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, Finset.notMem_singleton.mpr hu_ne⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, Finset.notMem_singleton.mpr hv_ne⟩,
            hne, F₀.edge j, List.mem_append_left _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange _, ?_⟩), hJ⟩
          have hcond : j.1 ∉ E_H ∧ (F₀.edge j).1 ∈ V_F \ (W \ C.toFinset) ∧ (F₀.edge j).2 ∈ V_F \ (W \ C.toFinset) :=
            ⟨hc.1, h1.2, h2.2⟩
          change (if j.1 ∉ E_H ∧ (F₀.edge j).1 ∈ V_F \ (W \ C.toFinset) ∧ (F₀.edge j).2 ∈ V_F \ (W \ C.toFinset)
            then some (F₀.edge j) else none) = some (F₀.edge j)
          split_ifs
          rfl
        · have hx_lt : x < F₀.n := Finset.mem_range.mp (hVF hx_VF)
          have hhub_ne : freshHub J ≠ x := by unfold freshHub; rw [rimAugGraph_n] at hx_lt; omega
          have hc'_ne : c' ≠ x := fun h => hx_notC (h ▸ hc')
          have hu_ne : u ≠ x := by rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hhub_ne; exact h2 ▸ hc'_ne
          have hv_ne : v ≠ x := by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hc'_ne; exact h1 ▸ hhub_ne
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, Finset.notMem_singleton.mpr hu_ne⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, Finset.notMem_singleton.mpr hv_ne⟩,
            hne, (freshHub J, c'), List.mem_append_right _ (List.mem_map.mpr ⟨c', hc', rfl⟩), hJ⟩
    constructor
    · intro hplan
      exact embedsIn_sphere_of_adj_le hFext'_val (residualGraph_isValid hFext_val _)
        (fun u v h => (hsame_ext u v).mpr h) (hiff_del.mpr hplan)
    · intro hplan'
      exact hiff_del.mp (embedsIn_sphere_of_adj_le (residualGraph_isValid hFext_val _) hFext'_val
        (fun u v h => (hsame_ext u v).mp h) hplan')
  -- Assemble both directions of `IsPermittedPair`!
  constructor
  · intro hP
    obtain ⟨r, hr1, hr2, K, hK_clean, hdisj_WA⟩ := hclean_of_perm (Or.inl hP)
    obtain ⟨hx_A, _, _, _, _, hA_comp, _, _, _⟩ :=
      center_component_props hF_val hU hit (by omega) (by omega) K
    have hx_notW : x ∉ W := Finset.disjoint_right.mp hdisj_WA hx_A
    have hx_notC : x ∉ C := fun h => hx_notW (hP.2.2.2.2.1 (List.mem_toFinset.mpr h))
    have hno_nbr_x : ∀ v ∈ W, ¬ F₀.adj.Adj v x := by
      intro v hvW hvx
      have hvVF : v ∈ V_F := hP.2.2.1 hvW
      have hv_lt : v < F.n := Finset.mem_range.mp (hVF hvVF)
      have hv_notK : v ∉ K.verts.toFinset := fun hK => hK_clean v (List.mem_toFinset.mp hK) hvW
      have hvA := hA_comp.2.2 x hx_A v hv_lt hv_notK (residualGraph_adj_iff.mpr ⟨hx_VF, hvVF, hvx.symm⟩)
      exact Finset.disjoint_left.mp hdisj_WA hvW hvA
    obtain ⟨hCyc, hC_lt, hW_sub, hW_lt, hC_sub, hW_offΩ, hEH_ends, hDisj, hOffC_EH, hIntact, hDepth, hExt⟩ := hP
    refine ⟨⟨hCyc.1, hCyc.2.1, fun v hv => ⟨Finset.mem_erase.mpr ⟨fun h => hx_notC (h ▸ hv), (hCyc.2.2.1 v hv).1⟩, (hCyc.2.2.1 v hv).2⟩,
      hCyc.2.2.2⟩, hC_lt, fun v hv => Finset.mem_erase.mpr ⟨fun h => hx_notW (h ▸ hv), hW_sub hv⟩,
      hW_lt, hC_sub, hW_offΩ, hEH_ends, hDisj, hOffC_EH,
      fun v hv u hu huv => Finset.mem_erase.mpr ⟨fun h => hno_nbr_x v hv (h ▸ huv), hIntact v hv u hu huv⟩,
      hDepth, (hext_iff r hr1 hr2 K hK_clean hdisj_WA hC_lt hC_sub hEH_ends).mp hExt⟩
  · intro hPx
    obtain ⟨r, hr1, hr2, K, hK_clean, hdisj_WA⟩ := hclean_of_perm (Or.inr hPx)
    obtain ⟨hCyc, hC_lt, hW_sub, hW_lt, hC_sub, hW_offΩ, hEH_ends, hDisj, hOffC_EH, hIntact, hDepth, hExt'⟩ := hPx
    refine ⟨⟨hCyc.1, hCyc.2.1, fun v hv => ⟨Finset.mem_of_mem_erase (hCyc.2.2.1 v hv).1, (hCyc.2.2.1 v hv).2⟩,
      hCyc.2.2.2⟩, hC_lt, fun v hv => Finset.mem_of_mem_erase (hW_sub hv),
      hW_lt, hC_sub, hW_offΩ, hEH_ends, hDisj, hOffC_EH,
      fun v hv u hu huv => Finset.mem_of_mem_erase (hIntact v hv u hu huv),
      hDepth, (hext_iff r hr1 hr2 K hK_clean hdisj_WA hC_lt hC_sub hEH_ends).mpr hExt'⟩

end

end MinorDecomp




