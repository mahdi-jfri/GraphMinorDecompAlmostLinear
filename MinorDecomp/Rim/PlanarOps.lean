module

public import MinorDecomp.Rim.Defs
public import MinorDecomp.Society.Peel
public import MinorDecomp.Maps.Surfaces
public import MinorDecomp.Maps.PasteFace
public import MinorDecomp.Maps.ChangeSurface
public import MinorDecomp.Plane.EdgeOps
public import MinorDecomp.Plane.NonAlternating
import MinorDecomp.TreeDecomp.Basic
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere-map operations, minor-closedness of planarity, and outerplanar tree decompositions

This file collects reusable planar-graph lemmas on sphere maps (`Graph.EmbedsIn 2 True`) used
throughout Section 9 (Lemmas 9.2, 9.4, Claims 9.C–9.E, and Theorem 9.1):

1. **NodeMap characterization of sphere embeddings (`embedsIn_sphere_iff_adj_nodeMap`):**
   a valid graph `G` (possibly with loops and parallel edges) embeds in the sphere iff there is a
   valid sphere `NodeMap` labeling every vertex `u < G.n` and realizing every adjacency of `G.adj`.
   Consequences: subgraph monotonicity (`embedsIn_sphere_of_adj_le`), edge contraction
   (`NodeMap.contract_nonLoop`), and minor-closedness
   (`embedsIn_sphere_of_hasMinor`).
2. **Non-planarity of `K_5` and `K_{3,3}` (`not_k5_embedsIn_sphere`, `not_k33_embedsIn_sphere`,
   `not_k5_minor_of_planar`, `not_k33_minor_of_planar`):** proved via `NodeMap.peelToConnectedSubgraph`
   and Euler's formula (`3 * F ≤ 2 * E` for simple maps with `δ ≥ 2`; `4 * F ≤ 2 * E` for bipartite
   simple maps with `δ ≥ 2`).
3. **Outerplanar tree decomposition (`outerplanar_treeDecomp_bag_le_three`):** every graph on a
   cyclic vertex order `C` (`|C| ≥ 3`) with non-crossing chords admits a tree decomposition with
   every bag of cardinality at most `3` (Lemma 9.2).
-/

namespace MinorDecomp

/-! ## Shared helper lemmas on `EqvGen` and `+ 4`-flag map extensions -/

private theorem eqvGen_cls_eq' {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hstep : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hstep _ _ hr

private theorem nodeMap_lab_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (hsv : M.SameVertex a b) : M.lab a = M.lab b :=
  eqvGen_cls_eq' M.lab (fun u v huv => by
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm) (Map.sameVertex_iff_eqvGen.mp hsv)

private theorem sameEdge_ext_old_iff' {A : Map} {t1' : Fin (A.F + 4) → Fin (A.F + 4)}
    {a b : Fin A.F} :
    (Map.mk (A.F + 4) A.extT0 t1' A.extT2).SameEdge (A.oldFlag a) (A.oldFlag b) ↔
      A.SameEdge a b := by
  let B : Map := ⟨A.F + 4, A.extT0, t1', A.extT2⟩
  let cls : Fin (A.F + 4) → Option (Quot A.eStep) := fun z =>
    if h : z.1 < A.F then some (Quot.mk A.eStep ⟨z.1, h⟩) else none
  constructor
  · intro h
    have heq : cls (A.oldFlag a) = cls (A.oldFlag b) :=
      eqvGen_cls_eq' cls (fun u v huv => by
        rcases huv with rfl | rfl
        · rcases A.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (A.oldFlag w) = cls (A.extT0 (A.oldFlag w)); rw [Map.extT0_old]
            simp [cls, Map.oldFlag, w.2, (A.t0 w).2]; exact A.sameEdge_t0 w
          · change cls A.newFlag0 = cls (A.extT0 A.newFlag0); rw [Map.extT0_new0]
            simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls A.newFlag1 = cls (A.extT0 A.newFlag1); rw [Map.extT0_new1]
            simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls A.newFlag2 = cls (A.extT0 A.newFlag2); rw [Map.extT0_new2]
            simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls A.newFlag3 = cls (A.extT0 A.newFlag3); rw [Map.extT0_new3]
            simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases A.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (A.oldFlag w) = cls (A.extT2 (A.oldFlag w)); rw [Map.extT2_old]
            simp [cls, Map.oldFlag, w.2, (A.t2 w).2]; exact A.sameEdge_t2 w
          · change cls A.newFlag0 = cls (A.extT2 A.newFlag0); rw [Map.extT2_new0]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls A.newFlag1 = cls (A.extT2 A.newFlag1); rw [Map.extT2_new1]
            simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls A.newFlag2 = cls (A.extT2 A.newFlag2); rw [Map.extT2_new2]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls A.newFlag3 = cls (A.extT2 A.newFlag3); rw [Map.extT2_new3]
            simp [cls, Map.newFlag1, Map.newFlag3]) (Map.sameEdge_iff_eqvGen.mp h)
    simp [cls, Map.oldFlag, a.2, b.2] at heq; exact heq
  · intro h
    have hmap : ∀ {x y : Fin A.F}, Relation.EqvGen A.eStep x y →
        Relation.EqvGen B.eStep (A.oldFlag x) (A.oldFlag y) := by
      intro x y hxy
      induction hxy with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (Map.extT0_old A u).symm)
        · exact Relation.EqvGen.rel _ _ (Or.inr (Map.extT2_old A u).symm)
    exact Map.sameEdge_iff_eqvGen.mpr (hmap (Map.sameEdge_iff_eqvGen.mp h))

private theorem not_sameEdge_ext_new_old' {A : Map} {t1' : Fin (A.F + 4) → Fin (A.F + 4)}
    (w : Fin (A.F + 4)) (hw : A.F ≤ w.1) (z : Fin A.F) :
    ¬ (Map.mk (A.F + 4) A.extT0 t1' A.extT2).SameEdge w (A.oldFlag z) := by
  let cls : Fin (A.F + 4) → Bool := fun u => decide (u.1 < A.F)
  intro h
  have heq : cls w = cls (A.oldFlag z) :=
    eqvGen_cls_eq' cls (fun u v huv => by
      rcases huv with rfl | rfl
      · rcases A.cases_add4 u with ⟨q, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (A.oldFlag q) = cls (A.extT0 (A.oldFlag q)); rw [Map.extT0_old]
          simp [cls, Map.oldFlag, q.2, (A.t0 q).2]
        · change cls A.newFlag0 = cls (A.extT0 A.newFlag0); rw [Map.extT0_new0]
          simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls A.newFlag1 = cls (A.extT0 A.newFlag1); rw [Map.extT0_new1]
          simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls A.newFlag2 = cls (A.extT0 A.newFlag2); rw [Map.extT0_new2]
          simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls A.newFlag3 = cls (A.extT0 A.newFlag3); rw [Map.extT0_new3]
          simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases A.cases_add4 u with ⟨q, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (A.oldFlag q) = cls (A.extT2 (A.oldFlag q)); rw [Map.extT2_old]
          simp [cls, Map.oldFlag, q.2, (A.t2 q).2]
        · change cls A.newFlag0 = cls (A.extT2 A.newFlag0); rw [Map.extT2_new0]
          simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls A.newFlag1 = cls (A.extT2 A.newFlag1); rw [Map.extT2_new1]
          simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls A.newFlag2 = cls (A.extT2 A.newFlag2); rw [Map.extT2_new2]
          simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls A.newFlag3 = cls (A.extT2 A.newFlag3); rw [Map.extT2_new3]
          simp [cls, Map.newFlag1, Map.newFlag3]) (Map.sameEdge_iff_eqvGen.mp h)
  have h1 : cls w = false := by simp [cls, Nat.not_lt.mpr hw]
  have h2 : cls (A.oldFlag z) = true := by simp [cls, Map.oldFlag, z.2]
  rw [h1, h2] at heq; cases heq

private theorem sameEdge_mem_four {M : Map} (hM : M.IsClosed) {x z : Fin M.F}
    (hse : M.SameEdge x z) :
    z = x ∨ z = M.t0 x ∨ z = M.t2 x ∨ z = M.t0 (M.t2 x) := by
  let S (q : Fin M.F) : Prop :=
    q = x ∨ q = M.t0 x ∨ q = M.t2 x ∨ q = M.t0 (M.t2 x)
  have hS_step : ∀ p q, M.eStep p q → (S p ↔ S q) := by
    intro p q hpq
    rcases hpq with h | h
    · subst h
      constructor <;> rintro (h | h | h | h)
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inl (by rw [h, hM.t0_t0])
      · exact Or.inr (Or.inr (Or.inr (by rw [h])))
      · exact Or.inr (Or.inr (Or.inl (by rw [h, hM.t0_t0])))
      · exact Or.inr (Or.inl (by rw [← hM.t0_t0 p, h]))
      · exact Or.inl (by rw [← hM.t0_t0 p, h, hM.t0_t0])
      · exact Or.inr (Or.inr (Or.inr (by rw [← hM.t0_t0 p, h])))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hM.t0_t0 p, h, hM.t0_t0])))
    · subst h
      constructor <;> rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl (by rw [h])))
      · exact Or.inr (Or.inr (Or.inr (by rw [h, hM.t0_t2])))
      · exact Or.inl (by rw [h, hM.t2_t2])
      · exact Or.inr (Or.inl (by rw [h, ← hM.t0_t2, hM.t2_t2]))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hM.t2_t2 p, h])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hM.t2_t2 p, h, hM.t0_t2])))
      · exact Or.inl (by rw [← hM.t2_t2 p, h, hM.t2_t2])
      · exact Or.inr (Or.inl (by rw [← hM.t2_t2 p, h, ← hM.t0_t2, hM.t2_t2]))
  have hS_eqv : ∀ p q, Relation.EqvGen M.eStep p q → (S p ↔ S q) := by
    intro p q h
    induction h with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel _ _ hr => exact hS_step _ _ hr
  exact (hS_eqv _ _ (Map.sameEdge_iff_eqvGen.mp hse)).mp (Or.inl rfl)

/-! ## Labeled leaf addition on `NodeMap` -/

section LabeledLeaf

/-- Add a fresh leaf at corner `x` and label the new leaf vertex with `u`. -/
abbrev NodeMap.rimAddLabeledLeaf (M : NodeMap) (x : Fin M.F) (u : ℕ) : NodeMap where
  toMap := M.toMap.addLeaf x
  lab z := if h : z.1 < M.F then M.lab ⟨z.1, h⟩
           else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
           else some u

private theorem addLabeledLeaf_old {M : NodeMap} (x : Fin M.F) (u : ℕ) (z : Fin M.F) :
    (M.rimAddLabeledLeaf x u).lab (M.toMap.oldFlag z) = M.lab z := by
  simp [Map.oldFlag, z.2]

private theorem addLabeledLeaf_new1 {M : NodeMap} (x : Fin M.F) (u : ℕ) :
    (M.rimAddLabeledLeaf x u).lab M.toMap.newFlag1 = some u := by
  simp [Map.newFlag1]

theorem NodeMap.rimAddLabeledLeaf_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) {u : ℕ}
    (hu : ¬ M.IsNode u) : (M.rimAddLabeledLeaf x u).IsValid := by
  have hbase := M.addLeaf_isValid hM x
  refine ⟨hbase.1, ?_, ?_⟩
  · intro z
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · constructor
      · by_cases hwx : w = x
        · subst hwx
          have ht1 : (M.toMap.addLeaf w).t1 (M.toMap.oldFlag w) = M.toMap.newFlag0 := by
            simp [Map.addLeaf, Map.oldFlag, w.2, Map.newFlag0]
          rw [ht1]; simp [Map.newFlag0, Map.oldFlag, w.2]
        · by_cases hwx1 : w = M.t1 x
          · subst hwx1
            have ht1 : (M.toMap.addLeaf x).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 := by
              have hne : M.t1 x ≠ x := hM.1.t1_ne x
              simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hne, Map.newFlag2]
            rw [ht1]; simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, (hM.2.1 x).1]
          · have ht1 : (M.toMap.addLeaf x).t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) := by
              simp [Map.addLeaf, Map.oldFlag, w.2, hwx, hwx1]
            rw [ht1, addLabeledLeaf_old, addLabeledLeaf_old, (hM.2.1 w).1]
      · have ht2 : (M.toMap.addLeaf x).t2 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t2 w) :=
          M.toMap.extT2_old w
        rw [ht2, addLabeledLeaf_old, addLabeledLeaf_old, (hM.2.1 w).2]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x := by
          simp [Map.addLeaf, Map.newFlag0, Map.oldFlag]
        rw [ht1]; simp [Map.newFlag0, Map.oldFlag, x.2]
      · have ht2 : (M.toMap.addLeaf x).t2 M.toMap.newFlag0 = M.toMap.newFlag2 := M.toMap.extT2_new0
        rw [ht2]; simp [Map.newFlag0, Map.newFlag2]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag1 = M.toMap.newFlag3 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1]; simp [Map.newFlag1, Map.newFlag3]
      · have ht2 : (M.toMap.addLeaf x).t2 M.toMap.newFlag1 = M.toMap.newFlag3 := M.toMap.extT2_new1
        rw [ht2]; simp [Map.newFlag1, Map.newFlag3]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) := by
          simp [Map.addLeaf, Map.newFlag2, Map.oldFlag]
        rw [ht1]; simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, (hM.2.1 x).1]
      · have ht2 : (M.toMap.addLeaf x).t2 M.toMap.newFlag2 = M.toMap.newFlag0 := M.toMap.extT2_new2
        rw [ht2]; simp [Map.newFlag0, Map.newFlag2]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag3 = M.toMap.newFlag1 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1]; simp [Map.newFlag1, Map.newFlag3]
      · have ht2 : (M.toMap.addLeaf x).t2 M.toMap.newFlag3 = M.toMap.newFlag1 := M.toMap.extT2_new3
        rw [ht2]; simp [Map.newFlag1, Map.newFlag3]
  · intro a b v ha hb
    have hlab_old_ne : ∀ w : Fin M.F, M.lab w ≠ some u := fun w hw => hu ⟨w, hw⟩
    by_cases hvu : v = u
    · subst hvu
      have ha13 : a = M.toMap.newFlag1 ∨ a = M.toMap.newFlag3 := by
        rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [addLabeledLeaf_old] at ha; exact absurd ha (hlab_old_ne w)
        · simp [Map.newFlag0] at ha; exact absurd ha (hlab_old_ne x)
        · exact Or.inl rfl
        · simp [Map.newFlag2] at ha; exact absurd ha (hlab_old_ne x)
        · exact Or.inr rfl
      have hb13 : b = M.toMap.newFlag1 ∨ b = M.toMap.newFlag3 := by
        rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [addLabeledLeaf_old] at hb; exact absurd hb (hlab_old_ne w)
        · simp [Map.newFlag0] at hb; exact absurd hb (hlab_old_ne x)
        · exact Or.inl rfl
        · simp [Map.newFlag2] at hb; exact absurd hb (hlab_old_ne x)
        · exact Or.inr rfl
      have h13 : (M.toMap.addLeaf x).SameVertex M.toMap.newFlag1 M.toMap.newFlag3 := by
        have ht2 : (M.toMap.addLeaf x).t2 M.toMap.newFlag1 = M.toMap.newFlag3 := M.toMap.extT2_new1
        rw [← ht2]; exact Map.sameVertex_t2 _ _
      rcases ha13 with rfl | rfl <;> rcases hb13 with rfl | rfl
      · exact Map.sameVertex_refl _ _
      · exact h13
      · exact h13.symm
      · exact Map.sameVertex_refl _ _
    · have hbase_a : (M.addLeaf x).lab a = some v := by
        rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simpa [Map.oldFlag, w.2] using ha
        · simpa [Map.newFlag0] using ha
        · simp [Map.newFlag1] at ha; exact absurd ha.symm hvu
        · simpa [Map.newFlag2] using ha
        · simp [Map.newFlag3] at ha; exact absurd ha.symm hvu
      have hbase_b : (M.addLeaf x).lab b = some v := by
        rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simpa [Map.oldFlag, w.2] using hb
        · simpa [Map.newFlag0] using hb
        · simp [Map.newFlag1] at hb; exact absurd hb.symm hvu
        · simpa [Map.newFlag2] using hb
        · simp [Map.newFlag3] at hb; exact absurd hb.symm hvu
      exact hbase.2.2 a b v hbase_a hbase_b

theorem NodeMap.rimAddLabeledLeaf_eulerChar {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) (u : ℕ) :
    (M.rimAddLabeledLeaf x u).eulerChar = M.eulerChar :=
  Map.eulerChar_addLeaf hM.1 x

theorem NodeMap.rimAddLabeledLeaf_isNode_iff (M : NodeMap) (x : Fin M.F) (u v : ℕ) :
    (M.rimAddLabeledLeaf x u).IsNode v ↔ M.IsNode v ∨ v = u := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [addLabeledLeaf_old] at hz; exact Or.inl ⟨w, hz⟩
    · simp [Map.newFlag0] at hz; exact Or.inl ⟨x, hz⟩
    · simp [Map.newFlag1] at hz; exact Or.inr hz.symm
    · simp [Map.newFlag2] at hz; exact Or.inl ⟨x, hz⟩
    · simp [Map.newFlag3] at hz; exact Or.inr hz.symm
  · rintro (⟨w, hw⟩ | hvu)
    · exact ⟨M.toMap.oldFlag w, by rw [addLabeledLeaf_old]; exact hw⟩
    · subst hvu; exact ⟨M.toMap.newFlag1, addLabeledLeaf_new1 x v⟩

/-- Add missing labeled vertices `0, …, n - 1` as leaves to a valid `NodeMap`, preserving
`IsValid`, `eulerChar`, and all existing edges/adjacencies. -/
theorem NodeMap.addMissingNodes (M : NodeMap) (hM : M.IsValid) (n : ℕ) :
    ∃ M' : NodeMap,
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ u < n, M'.IsNode u) ∧
      (∀ v, M.IsNode v → M'.IsNode v) ∧
      (∀ u v, (∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) →
        ∃ z' : Fin M'.F, M'.lab z' = some u ∧ M'.lab (M'.t0 z') = some v) := by
  induction n with
  | zero => exact ⟨M, hM, rfl, fun _ h => by omega, fun _ h => h, fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨M₁, hM₁, hχ₁, hlt₁, hnode₁, hadj₁⟩ := ih
    by_cases hk : M₁.IsNode k
    · exact ⟨M₁, hM₁, hχ₁, fun u hu => by
        by_cases huk : u = k
        · exact huk ▸ hk
        · exact hlt₁ u (by omega), hnode₁, hadj₁⟩
    · let x₀ : Fin M₁.F := ⟨0, hM₁.1.F_pos⟩
      let M₂ := M₁.rimAddLabeledLeaf x₀ k
      refine ⟨M₂, M₁.rimAddLabeledLeaf_isValid hM₁ x₀ hk,
        (M₁.rimAddLabeledLeaf_eulerChar hM₁ x₀ k).trans hχ₁, ?_, ?_, ?_⟩
      · intro u hu
        rw [NodeMap.rimAddLabeledLeaf_isNode_iff]
        by_cases huk : u = k
        · exact Or.inr huk
        · exact Or.inl (hlt₁ u (by omega))
      · intro v hv
        rw [NodeMap.rimAddLabeledLeaf_isNode_iff]
        exact Or.inl (hnode₁ v hv)
      · intro u v huv
        obtain ⟨z, hz1, hz2⟩ := hadj₁ u v huv
        refine ⟨M₁.toMap.oldFlag z, ?_, ?_⟩
        · rw [addLabeledLeaf_old]; exact hz1
        · change M₂.lab (M₁.toMap.extT0 (M₁.toMap.oldFlag z)) = some v
          rw [Map.extT0_old, addLabeledLeaf_old]; exact hz2

end LabeledLeaf

/-! ## NodeMap characterization of `Graph.EmbedsIn 2 True` -/

public section

/-- **Sphere `NodeMap` characterization of planarity (`Graph.EmbedsIn 2 True`):**
A valid graph `G` (allowing loops and parallel edges) embeds in the sphere if and only if there is
a valid sphere `NodeMap` `M` whose labeled nodes include `0, …, G.n - 1` and which realizes every
adjacency of `G.adj` as an edge of `M`. -/
theorem embedsIn_sphere_iff_adj_nodeMap {G : Graph} (hG : G.IsValid) :
    G.EmbedsIn 2 True ↔
      ∃ M : NodeMap, M.IsValid ∧ M.eulerChar = 2 ∧
        (∀ u < G.n, M.IsNode u) ∧
        (∀ u v, G.adj.Adj u v → ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) := by
  classical
  constructor
  · rintro ⟨M, hM, hχ, _, φ, ψ, hφ_inj, _, hψ_end⟩
    let labFn (z : Fin M.F) : Option ℕ :=
      if h : ∃ u < G.n, M.SameVertex z (φ u) then some h.choose else none
    let NM : NodeMap := ⟨M, labFn⟩
    have hlab_eq : ∀ u < G.n, ∀ z : Fin M.F, M.SameVertex z (φ u) → NM.lab z = some u := by
      intro u hu z hz
      have hex : ∃ w < G.n, M.SameVertex z (φ w) := ⟨u, hu, hz⟩
      simp only [NM, labFn, hex, ↓reduceDIte, Option.some.injEq]
      exact hφ_inj hex.choose hex.choose_spec.1 u hu (hex.choose_spec.2.symm.trans hz)
    have hNM_valid : NM.IsValid := by
      refine ⟨hM, ?_, ?_⟩
      · intro x
        have hstep : ∀ y : Fin M.F, M.SameVertex y x → NM.lab y = NM.lab x := by
          intro y hy
          by_cases hex : ∃ u < G.n, M.SameVertex x (φ u)
          · obtain ⟨u, hu, hxu⟩ := hex
            rw [hlab_eq u hu x hxu, hlab_eq u hu y (hy.trans hxu)]
          · have hex' : ¬ ∃ u < G.n, M.SameVertex y (φ u) := by
              rintro ⟨u, hu, hyu⟩; exact hex ⟨u, hu, hy.symm.trans hyu⟩
            simp [NM, labFn, hex, hex']
        exact ⟨hstep _ (M.sameVertex_t1 x).symm, hstep _ (M.sameVertex_t2 x).symm⟩
      · intro a b v ha hb
        have ha' : ∃ u < G.n, M.SameVertex a (φ u) := by
          by_contra h; simp [NM, labFn, h] at ha
        have hb' : ∃ u < G.n, M.SameVertex b (φ u) := by
          by_contra h; simp [NM, labFn, h] at hb
        simp only [NM, labFn, ha', hb', ↓reduceDIte, Option.some.injEq] at ha hb
        exact (ha ▸ ha'.choose_spec.2).trans (hb ▸ hb'.choose_spec.2).symm
    refine ⟨NM, hNM_valid, hχ, ?_, ?_⟩
    · intro u hu; exact ⟨φ u, hlab_eq u hu (φ u) (M.sameVertex_refl _)⟩
    · intro u v huv
      obtain ⟨_, e, he, hJ⟩ := huv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨h1, h2⟩ := hψ_end ⟨j, hj⟩
      obtain ⟨he1, he2⟩ := hG _ (List.getElem_mem hj)
      rcases hJ with ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩
      · refine ⟨ψ ⟨j, hj⟩, ?_, ?_⟩
        · exact hlab_eq u (hu1 ▸ he1) _ (hu1 ▸ h1)
        · exact hlab_eq v (hv2 ▸ he2) _ (hv2 ▸ h2)
      · refine ⟨M.t0 (ψ ⟨j, hj⟩), ?_, ?_⟩
        · exact hlab_eq u (hu2 ▸ he2) _ (hu2 ▸ h2)
        · rw [hM.t0_t0]; exact hlab_eq v (hv1 ▸ he1) _ (hv1 ▸ h1)
  · rintro ⟨M₀, hM₀, hχ₀, hnodes₀, hadj₀⟩
    suffices hrec : ∀ (k : ℕ) (hk : k ≤ G.m),
        ∃ (M : NodeMap) (ψ : Fin k → Fin M.F),
          M.IsValid ∧ M.eulerChar = 2 ∧
          (∀ u < G.n, M.IsNode u) ∧
          (∀ u v, G.adj.Adj u v → ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) ∧
          (∀ i j : Fin k, M.SameEdge (ψ i) (ψ j) → i = j) ∧
          (∀ j : Fin k, M.lab (ψ j) = some (G.edge ⟨j.1, by omega⟩).1 ∧
            M.lab (M.t0 (ψ j)) = some (G.edge ⟨j.1, by omega⟩).2) by
      obtain ⟨M, ψ, hM, hχ, hnodes, _, hψ_inj, hψ_lab⟩ := hrec G.m le_rfl
      let φ (u : ℕ) : Fin M.F :=
        if h : u < G.n then (hnodes u h).choose else ⟨0, hM.1.F_pos⟩
      have hφ_lab : ∀ u < G.n, M.lab (φ u) = some u := fun u hu => by
        simp only [φ, hu, ↓reduceDIte]; exact (hnodes u hu).choose_spec
      refine ⟨M.toMap, hM.1, hχ, ⟨fun _ => trivial, fun _ => Map.isOrientable_of_eulerChar_eq_two hM.1 hχ⟩,
        φ, ψ, ?_, hψ_inj, ?_⟩
      · intro u hu v hv hsv
        have hlab_eq := nodeMap_lab_of_sameVertex hM hsv
        rw [hφ_lab u hu, hφ_lab v hv] at hlab_eq
        exact Option.some.inj hlab_eq
      · intro j
        obtain ⟨hl1, hl2⟩ := hψ_lab j
        obtain ⟨hu, hv⟩ := hG (G.edge j) (List.getElem_mem j.2)
        exact ⟨hM.2.2 _ _ _ hl1 (hφ_lab _ hu), hM.2.2 _ _ _ hl2 (hφ_lab _ hv)⟩
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨M₀, Fin.elim0, hM₀, hχ₀, hnodes₀, hadj₀, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, ψ, hM, hχ, hnodes, hadj, hψ_inj, hψ_lab⟩ := ih (by omega)
      have hk_lt : k < G.m := hk
      let e := G.edge ⟨k, hk_lt⟩
      obtain ⟨he1, he2⟩ := hG e (List.getElem_mem hk_lt)
      by_cases hloop : e.1 = e.2
      · obtain ⟨x, hx⟩ := hnodes e.1 he1
        let M' := M.addLoop x
        have hM' : M'.IsValid := M.addLoop_isValid hM x
        have hχ' : M'.eulerChar = 2 := (M.addLoop_eulerChar hM x).trans hχ
        let ψ' (j : Fin (k + 1)) : Fin M'.F :=
          if hj : j.1 < k then M.toMap.oldFlag (ψ ⟨j.1, hj⟩) else M.toMap.newFlag0
        refine ⟨M', ψ', hM', hχ',
          fun u hu => (M.addLoop_isNode_iff x u).mpr (hnodes u hu), ?_, ?_, ?_⟩
        · intro u v huv
          obtain ⟨z, hz1, hz2⟩ := hadj u v huv
          refine ⟨M.toMap.oldFlag z, ?_, ?_⟩
          · simp [M', Map.oldFlag, z.2, hz1]
          · change M'.lab (M.toMap.extT0 (M.toMap.oldFlag z)) = some v
            rw [Map.extT0_old]; simp [M', Map.oldFlag, (M.t0 z).2, hz2]
        · intro i j hse
          by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
          · simp only [ψ', hi, hj, ↓reduceDIte] at hse
            have hse' : M.toMap.SameEdge (ψ ⟨i.1, hi⟩) (ψ ⟨j.1, hj⟩) :=
              (sameEdge_ext_old_iff' (A := M.toMap) (t1' := M'.t1)).mp hse
            exact Fin.ext (congrArg (fun x : Fin k => x.1) (hψ_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hse'))
          · simp only [ψ', hi, hj, ↓reduceDIte] at hse
            exact absurd hse.symm (not_sameEdge_ext_new_old' M.toMap.newFlag0 (by simp [Map.newFlag0]) _)
          · simp only [ψ', hi, hj, ↓reduceDIte] at hse
            exact absurd hse (not_sameEdge_ext_new_old' M.toMap.newFlag0 (by simp [Map.newFlag0]) _)
          · exact Fin.ext (by omega)
        · intro j
          by_cases hj : j.1 < k
          · simp only [ψ', hj, ↓reduceDIte]
            obtain ⟨hl1, hl2⟩ := hψ_lab ⟨j.1, hj⟩
            refine ⟨by simp [M', Map.oldFlag, (ψ ⟨j.1, hj⟩).2, hl1], ?_⟩
            change M'.lab (M.toMap.extT0 (M.toMap.oldFlag (ψ ⟨j.1, hj⟩))) = _
            rw [Map.extT0_old]; simp [M', Map.oldFlag, (M.t0 (ψ ⟨j.1, hj⟩)).2, hl2]
          · have hjk : j.1 = k := by omega
            simp only [ψ', hj, ↓reduceDIte]
            have heq_e : G.edge ⟨j.1, by omega⟩ = e := by simp [e, hjk]
            rw [heq_e]
            refine ⟨by simp [M', Map.newFlag0, hx], ?_⟩
            change M'.lab (M.toMap.extT0 M.toMap.newFlag0) = some e.2
            rw [Map.extT0_new0]; simp [M', Map.newFlag1, hx, hloop]
      · have hadj_e : G.adj.Adj e.1 e.2 := ⟨hloop, e, List.getElem_mem hk_lt, Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨z, hz1, hz2⟩ := hadj e.1 e.2 hadj_e
        have hstep_lab : M.lab (M.faceStep z) = some e.2 := by
          unfold Map.faceStep; rw [(hM.2.1 (M.t0 z)).1]; exact hz2
        have hbig := M.addEdge_bigon_and_shrunk hM hz1 hstep_lab hloop
        let y := M.faceStep z
        let M' := M.addEdge z y
        have hM' : M'.IsValid := hbig.1
        have hχ' : M'.eulerChar = 2 := hbig.2.1.trans hχ
        let ψ' (j : Fin (k + 1)) : Fin M'.F :=
          if hj : j.1 < k then M.toMap.oldFlag (ψ ⟨j.1, hj⟩) else M.toMap.newFlag2
        refine ⟨M', ψ', hM', hχ',
          fun u hu => (hbig.2.2.1 u).mpr (hnodes u hu), ?_, ?_, ?_⟩
        · intro u v huv
          obtain ⟨q, hq1, hq2⟩ := hadj u v huv
          refine ⟨M.toMap.oldFlag q, ?_, ?_⟩
          · simp [M', Map.oldFlag, q.2, hq1]
          · change M'.lab (M.toMap.extT0 (M.toMap.oldFlag q)) = some v
            rw [Map.extT0_old]; simp [M', Map.oldFlag, (M.t0 q).2, hq2]
        · intro i j hse
          by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
          · simp only [ψ', hi, hj, ↓reduceDIte] at hse
            have hse' : M.toMap.SameEdge (ψ ⟨i.1, hi⟩) (ψ ⟨j.1, hj⟩) :=
              (sameEdge_ext_old_iff' (A := M.toMap) (t1' := M'.t1)).mp hse
            exact Fin.ext (congrArg (fun x : Fin k => x.1) (hψ_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hse'))
          · simp only [ψ', hi, hj, ↓reduceDIte] at hse
            exact absurd hse.symm (not_sameEdge_ext_new_old' M.toMap.newFlag2 (by simp [Map.newFlag2]) _)
          · simp only [ψ', hi, hj, ↓reduceDIte] at hse
            exact absurd hse (not_sameEdge_ext_new_old' M.toMap.newFlag2 (by simp [Map.newFlag2]) _)
          · exact Fin.ext (by omega)
        · intro j
          by_cases hj : j.1 < k
          · simp only [ψ', hj, ↓reduceDIte]
            obtain ⟨hl1, hl2⟩ := hψ_lab ⟨j.1, hj⟩
            refine ⟨by simp [M', Map.oldFlag, (ψ ⟨j.1, hj⟩).2, hl1], ?_⟩
            change M'.lab (M.toMap.extT0 (M.toMap.oldFlag (ψ ⟨j.1, hj⟩))) = _
            rw [Map.extT0_old]; simp [M', Map.oldFlag, (M.t0 (ψ ⟨j.1, hj⟩)).2, hl2]
          · have hjk : j.1 = k := by omega
            simp only [ψ', hj, ↓reduceDIte]
            have heq_e : G.edge ⟨j.1, by omega⟩ = e := by simp [e, hjk]
            rw [heq_e]
            exact ⟨hbig.2.2.2.2.2.2.2.1, hbig.2.2.2.2.2.2.2.2.1⟩

/-- Planarity is monotone under subgraph / adjacency inclusion (even with different vertex ranges
or parallel edges/loops). -/
theorem embedsIn_sphere_of_adj_le {G₁ G₂ : Graph} (hG₁ : G₁.IsValid) (hG₂ : G₂.IsValid)
    (hle : G₁.adj ≤ G₂.adj) (h2 : G₂.EmbedsIn 2 True) : G₁.EmbedsIn 2 True := by
  obtain ⟨M, hM, hχ, _, hadj⟩ := (embedsIn_sphere_iff_adj_nodeMap hG₂).mp h2
  obtain ⟨M', hM', hχ', hnodes', _, hadj'⟩ := M.addMissingNodes hM G₁.n
  exact (embedsIn_sphere_iff_adj_nodeMap hG₁).mpr
    ⟨M', hM', hχ'.trans hχ, hnodes', fun u v huv => hadj' u v (hadj u v (hle huv))⟩

/-! ## Edge contraction on a sphere `NodeMap` and minor-closedness of planarity -/

/-- Contract a single non-loop edge `x` between labeled vertices `u` and `v` (`u ≠ v`) in a valid
sphere `NodeMap`, merging label `v` into `u` while keeping all other labels and adjacencies. -/
theorem NodeMap.contract_nonLoop {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {x : Fin M.F} {u v : ℕ} (hux : M.lab x = some u) (hvx : M.lab (M.t0 x) = some v) (huv : u ≠ v) :
    ∃ M' : NodeMap,
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ w, w ≠ v → M.IsNode w → M'.IsNode w) ∧
      (∀ a b, a ≠ b → a ≠ v → b ≠ v →
        (∃ z : Fin M.F,
          (M.lab z = some a ∨ (a = u ∧ M.lab z = some v)) ∧
          (M.lab (M.t0 z) = some b ∨ (b = u ∧ M.lab (M.t0 z) = some v))) →
        ∃ z' : Fin M'.F, M'.lab z' = some a ∧ M'.lab (M'.t0 z') = some b) := by
  classical
  let M₁ := M.addLoop x
  have hM₁ : M₁.IsValid := M.addLoop_isValid hM x
  have hχ₁ : M₁.eulerChar = 2 := (M.addLoop_eulerChar hM x).trans hχ
  have hE2 : 2 ≤ Nat.card (Quot M₁.eStep) := by
    have hF := Map.F_eq_four_mul_edges hM₁.1
    have hF8 : 8 ≤ M₁.F := by
      have hF0 := Map.F_eq_four_mul_edges hM.1
      have hpos : 0 < M.F := hM.1.F_pos
      change 8 ≤ M.F + 4; omega
    omega
  let x₁ : Fin M₁.F := M.toMap.oldFlag x
  have hx₁_u : M₁.lab x₁ = some u := by simp [M₁, x₁, Map.oldFlag, x.2, hux]
  have hx₁_v : M₁.lab (M₁.t0 x₁) = some v := by
    change M₁.lab (M.toMap.extT0 (M.toMap.oldFlag x)) = some v
    rw [Map.extT0_old]; simp [M₁, Map.oldFlag, (M.t0 x).2, hvx]
  have hnl₁ : ¬ M₁.SameVertex x₁ (M₁.t0 x₁) := fun hsv => by
    have hlab := nodeMap_lab_of_sameVertex hM₁ hsv
    rw [hx₁_u, hx₁_v] at hlab; exact huv (Option.some.inj hlab)
  obtain ⟨hc, _, hsv_iff, _, hχ₂, _⟩ := Map.contractEdge_of_nonLoop hM₁.1 x₁ hE2 hnl₁
  let M₂Map := M₁.toMap.contractEdge x₁
  let eqv := M₁.toMap.contractEdgeEquiv x₁
  let mergeLab (o : Option ℕ) : Option ℕ :=
    match o with
    | some w => if w = v then some u else some w
    | none => none
  let M₂ : NodeMap := ⟨M₂Map, fun z => mergeLab (M₁.lab (eqv z).1)⟩
  have hM₂_valid : M₂.IsValid := by
    refine ⟨hc, ?_, ?_⟩
    · intro z
      have hml : ∀ a b : Fin M₂Map.F, M₂Map.SameVertex a b →
          mergeLab (M₁.lab (eqv a).1) = mergeLab (M₁.lab (eqv b).1) := by
        intro a b hab
        rcases (hsv_iff a b).mp hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [nodeMap_lab_of_sameVertex hM₁ h]
        · rw [← nodeMap_lab_of_sameVertex hM₁ h1, ← nodeMap_lab_of_sameVertex hM₁ h2, hx₁_u, hx₁_v]
          simp [mergeLab]
        · rw [← nodeMap_lab_of_sameVertex hM₁ h1, ← nodeMap_lab_of_sameVertex hM₁ h2, hx₁_u, hx₁_v]
          simp [mergeLab]
      exact ⟨(hml z (M₂Map.t1 z) (Map.sameVertex_t1 _ _)).symm,
        (hml z (M₂Map.t2 z) (Map.sameVertex_t2 _ _)).symm⟩
    · intro a b w ha hb
      rw [hsv_iff a b]
      have hcase : ∀ z : Fin M₂Map.F, mergeLab (M₁.lab (eqv z).1) = some w →
          (M₁.lab (eqv z).1 = some w ∧ w ≠ v) ∨ (w = u ∧ M₁.lab (eqv z).1 = some v) := by
        intro z hz
        cases hl : M₁.lab (eqv z).1 with
        | none => simp [mergeLab, hl] at hz
        | some t =>
          simp only [mergeLab, hl] at hz
          by_cases htv : t = v
          · simp only [htv, ↓reduceIte, Option.some.injEq] at hz
            exact Or.inr ⟨hz.symm, htv ▸ rfl⟩
          · simp only [htv, ↓reduceIte, Option.some.injEq] at hz
            exact Or.inl ⟨congrArg some hz, hz ▸ htv⟩
      rcases hcase a ha with ⟨ha1, _⟩ | ⟨rfl, ha1⟩ <;> rcases hcase b hb with ⟨hb1, _⟩ | ⟨hwu, hb1⟩
      · exact Or.inl (hM₁.2.2 _ _ _ ha1 hb1)
      · subst hwu; exact Or.inr (Or.inl ⟨hM₁.2.2 _ _ _ hx₁_u ha1, hM₁.2.2 _ _ _ hx₁_v hb1⟩)
      · exact Or.inr (Or.inr ⟨hM₁.2.2 _ _ _ hx₁_v ha1, hM₁.2.2 _ _ _ hx₁_u hb1⟩)
      · exact Or.inl (hM₁.2.2 _ _ _ ha1 hb1)
  have hne_loop_x₁ : ¬ M₁.SameEdge x₁ M.toMap.newFlag0 :=
    fun h => not_sameEdge_ext_new_old' M.toMap.newFlag0 (by simp [Map.newFlag0]) x h.symm
  refine ⟨M₂, hM₂_valid, hχ₂.trans hχ₁, ?_, ?_⟩
  · intro w hwv ⟨z, hz⟩
    by_cases hse : M₁.SameEdge x₁ (M.toMap.oldFlag z)
    · have hwu : w = u := by
        have hlab_z : M₁.lab (M.toMap.oldFlag z) = some w := by
          simp [M₁, Map.oldFlag, z.2, hz]
        rcases sameEdge_mem_four hM₁.1 hse with h | h | h | h
        · rw [h, hx₁_u] at hlab_z; exact (Option.some.inj hlab_z).symm
        · rw [h, hx₁_v] at hlab_z; exact absurd (Option.some.inj hlab_z).symm hwv
        · rw [h, (hM₁.2.1 x₁).2, hx₁_u] at hlab_z; exact (Option.some.inj hlab_z).symm
        · rw [h, hM₁.1.t0_t2, (hM₁.2.1 _).2, hx₁_v] at hlab_z; exact absurd (Option.some.inj hlab_z).symm hwv
      subst hwu
      refine ⟨eqv.symm ⟨M.toMap.newFlag0, hne_loop_x₁⟩, ?_⟩
      change mergeLab (M₁.lab (eqv (eqv.symm ⟨M.toMap.newFlag0, hne_loop_x₁⟩)).1) = some w
      rw [Equiv.apply_symm_apply]
      simp [M₁, Map.newFlag0, hux, mergeLab]
    · refine ⟨eqv.symm ⟨M.toMap.oldFlag z, hse⟩, ?_⟩
      change mergeLab (M₁.lab (eqv (eqv.symm ⟨M.toMap.oldFlag z, hse⟩)).1) = some w
      rw [Equiv.apply_symm_apply]
      simp [M₁, Map.oldFlag, z.2, hz, mergeLab, hwv]
  · intro a b hab hav hbv ⟨z, hza, hzb⟩
    have hlab_z : M₁.lab (M.toMap.oldFlag z) = M.lab z := by
      simp [M₁, Map.oldFlag, z.2]
    have hlab_t0z : M₁.lab (M₁.t0 (M.toMap.oldFlag z)) = M.lab (M.t0 z) := by
      change M₁.lab (M.toMap.extT0 (M.toMap.oldFlag z)) = M.lab (M.t0 z)
      rw [Map.extT0_old]; simp [M₁, Map.oldFlag, (M.t0 z).2]
    have hne_se : ¬ M₁.SameEdge x₁ (M.toMap.oldFlag z) := by
      intro hse
      have h4 : (M.lab z = some u ∧ M.lab (M.t0 z) = some v) ∨
          (M.lab z = some v ∧ M.lab (M.t0 z) = some u) := by
        rcases sameEdge_mem_four hM₁.1 hse with h | h | h | h
        · rw [← hlab_z, ← hlab_t0z, h]; exact Or.inl ⟨hx₁_u, hx₁_v⟩
        · rw [← hlab_z, ← hlab_t0z, h, hM₁.1.t0_t0]; exact Or.inr ⟨hx₁_v, hx₁_u⟩
        · rw [← hlab_z, ← hlab_t0z, h, (hM₁.2.1 x₁).2, hM₁.1.t0_t2, (hM₁.2.1 _).2]
          exact Or.inl ⟨hx₁_u, hx₁_v⟩
        · rw [← hlab_z, ← hlab_t0z, h]
          have h1 : M₁.lab (M₁.t0 (M₁.t2 x₁)) = some v := by
            rw [hM₁.1.t0_t2, (hM₁.2.1 _).2]; exact hx₁_v
          have h2 : M₁.lab (M₁.t0 (M₁.t0 (M₁.t2 x₁))) = some u := by
            rw [hM₁.1.t0_t0, (hM₁.2.1 _).2]; exact hx₁_u
          exact Or.inr ⟨h1, h2⟩
      rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hza with hza | ⟨rfl, hza⟩ <;> rcases hzb with hzb | ⟨rfl, hzb⟩
        · exact hbv (Option.some.inj (hzb.symm.trans h2))
        · exact hab (Option.some.inj (hza.symm.trans h1))
        · exact huv (Option.some.inj (h1.symm.trans hza))
        · exact hab rfl
      · rcases hza with hza | ⟨rfl, hza⟩ <;> rcases hzb with hzb | ⟨rfl, hzb⟩
        · exact hav (Option.some.inj (hza.symm.trans h1))
        · exact hav (Option.some.inj (hza.symm.trans h1))
        · exact hab (Option.some.inj (hzb.symm.trans h2)).symm
        · exact hab rfl
    refine ⟨eqv.symm ⟨M.toMap.oldFlag z, hne_se⟩, ?_, ?_⟩
    · change mergeLab (M₁.lab (eqv (eqv.symm ⟨M.toMap.oldFlag z, hne_se⟩)).1) = some a
      rw [Equiv.apply_symm_apply, hlab_z]
      rcases hza with hza | ⟨rfl, hza⟩
      · rw [hza]; simp [mergeLab, hav]
      · rw [hza]; simp [mergeLab]
    · have ht0 : (eqv (M₂Map.t0 (eqv.symm ⟨M.toMap.oldFlag z, hne_se⟩))).1 =
          M₁.t0 (M.toMap.oldFlag z) := by
        have h := Map.contractEdgeEquiv_t0 M₁.toMap x₁ (eqv.symm ⟨M.toMap.oldFlag z, hne_se⟩)
        simpa [eqv] using h
      change mergeLab (M₁.lab (eqv (M₂Map.t0 (eqv.symm ⟨M.toMap.oldFlag z, hne_se⟩))).1) = some b
      rw [ht0, hlab_t0z]
      rcases hzb with hzb | ⟨rfl, hzb⟩
      · rw [hzb]; simp [mergeLab, hbv]
      · rw [hzb]; simp [mergeLab]

/-- Contract a finite connected set `S` of labeled vertices in a sphere `NodeMap` down to a single
representative `r ∈ S`, preserving `IsValid`, `eulerChar = 2`, all labels outside `S`, and all
adjacencies (with endpoints in `S` rerouted to `r`). -/
theorem NodeMap.contract_connectedSet {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {G : Graph} (hadj : ∀ u v, G.adj.Adj u v → ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v)
    {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) (hconn : G.IsConnectedSet (S : Set ℕ)) :
    ∃ M' : NodeMap,
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ w, (w ∉ S ∨ w = r) → M.IsNode w → M'.IsNode w) ∧
      (∀ a b, a ≠ b → (a ∉ S ∨ a = r) → (b ∉ S ∨ b = r) →
        (∃ z : Fin M.F,
          (M.lab z = some a ∨ (a = r ∧ ∃ s ∈ S, M.lab z = some s)) ∧
          (M.lab (M.t0 z) = some b ∨ (b = r ∧ ∃ s ∈ S, M.lab (M.t0 z) = some s))) →
        ∃ z' : Fin M'.F, M'.lab z' = some a ∧ M'.lab (M'.t0 z') = some b) := by
  classical
  suffices hrec : ∀ (k : ℕ) (M : NodeMap), M.IsValid → M.eulerChar = 2 →
      ∀ (S : Finset ℕ), S.card = k → r ∈ S →
        (∀ u ∈ S, ∀ v ∈ S, (SimpleGraph.fromRel (fun a b => a ∈ S ∧ b ∈ S ∧
          ∃ z : Fin M.F, M.lab z = some a ∧ M.lab (M.t0 z) = some b)).Reachable u v) →
        ∃ M' : NodeMap,
          M'.IsValid ∧ M'.eulerChar = 2 ∧
          (∀ w, (w ∉ S ∨ w = r) → M.IsNode w → M'.IsNode w) ∧
          (∀ a b, a ≠ b → (a ∉ S ∨ a = r) → (b ∉ S ∨ b = r) →
            (∃ z : Fin M.F,
              (M.lab z = some a ∨ (a = r ∧ ∃ s ∈ S, M.lab z = some s)) ∧
              (M.lab (M.t0 z) = some b ∨ (b = r ∧ ∃ s ∈ S, M.lab (M.t0 z) = some s))) →
            ∃ z' : Fin M'.F, M'.lab z' = some a ∧ M'.lab (M'.t0 z') = some b) by
    refine hrec S.card M hM hχ S rfl hr fun u hu v hv => ?_
    obtain ⟨w⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    have hmap : ∀ {a b : (S : Set ℕ)}, (G.adj.induce (S : Set ℕ)).Walk a b →
        (SimpleGraph.fromRel (fun p q => p ∈ S ∧ q ∈ S ∧
          ∃ z : Fin M.F, M.lab z = some p ∧ M.lab (M.t0 z) = some q)).Reachable a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : (SimpleGraph.fromRel (fun p q => p ∈ S ∧ q ∈ S ∧
            ∃ z : Fin M.F, M.lab z = some p ∧ M.lab (M.t0 z) = some q)).Adj a.1 b.1 :=
          ⟨G.adj.ne_of_adj hab, Or.inl ⟨a.2, b.2, hadj a.1 b.1 hab⟩⟩
        exact hstep.reachable.trans ih
    exact hmap w
  intro k
  induction k with
  | zero => intro _ _ _ S hcard hrS; simp [Finset.card_eq_zero.mp hcard] at hrS
  | succ k ih =>
    intro M hM hχ S hcard hrS hreach
    by_cases hsingle : S = {r}
    · subst hsingle
      refine ⟨M, hM, hχ, fun _ _ h => h, fun a b _ _ _ ⟨z, hza, hzb⟩ => ?_⟩
      refine ⟨z, ?_, ?_⟩
      · rcases hza with h | ⟨rfl, s, hs, h⟩
        · exact h
        · rw [Finset.mem_singleton.mp hs] at h; exact h
      · rcases hzb with h | ⟨rfl, s, hs, h⟩
        · exact h
        · rw [Finset.mem_singleton.mp hs] at h; exact h
    · have hne_other : (S.erase r).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        apply hsingle; ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx; by_contra hxr; exact absurd (Finset.mem_erase.mpr ⟨hxr, hx⟩) (by rw [he]; simp)
        · rintro rfl; exact hrS
      obtain ⟨w₀, hw₀⟩ := hne_other
      obtain ⟨p⟩ := hreach r hrS w₀ (Finset.mem_of_mem_erase hw₀)
      have hex_nbr : ∃ v ∈ S, v ≠ r ∧ ∃ z : Fin M.F, M.lab z = some r ∧ M.lab (M.t0 z) = some v := by
        have hw₀_ne : r ≠ w₀ := (Finset.mem_erase.mp hw₀).1.symm
        cases p with
        | nil => exact absurd rfl hw₀_ne
        | @cons _ v _ hrv _ =>
          refine ⟨v, ?_, hrv.ne.symm, ?_⟩
          · rcases hrv.2 with ⟨_, hv, _⟩ | ⟨hv, _, _⟩ <;> exact hv
          · rcases hrv.2 with ⟨_, _, z, hz1, hz2⟩ | ⟨_, _, z, hz1, hz2⟩
            · exact ⟨z, hz1, hz2⟩
            · exact ⟨M.t0 z, hz2, by rw [hM.1.t0_t0]; exact hz1⟩
      obtain ⟨v, hvS, hvr, x, hxr, hxv⟩ := hex_nbr
      obtain ⟨M₁, hM₁, hχ₁, hnodes₁, hadj₁⟩ := M.contract_nonLoop hM hχ hxr hxv hvr.symm
      let S' := S.erase v
      have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hvS, hcard]; omega
      have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hvr.symm, hrS⟩
      have hreach₁ : ∀ a ∈ S', ∀ b ∈ S',
          (SimpleGraph.fromRel (fun p q => p ∈ S' ∧ q ∈ S' ∧
            ∃ z : Fin M₁.F, M₁.lab z = some p ∧ M₁.lab (M₁.t0 z) = some q)).Reachable a b := by
        let G₁ := SimpleGraph.fromRel (fun p q => p ∈ S' ∧ q ∈ S' ∧
          ∃ z : Fin M₁.F, M₁.lab z = some p ∧ M₁.lab (M₁.t0 z) = some q)
        let proj (u : ℕ) : ℕ := if u = v then r else u
        have hproj_mem : ∀ u ∈ S, proj u ∈ S' := fun u hu => by
          unfold proj; split_ifs with huv
          · exact hrS'
          · exact Finset.mem_erase.mpr ⟨huv, hu⟩
        intro a ha b hb
        obtain ⟨q⟩ := hreach a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        have hmap : ∀ {u w : ℕ},
            (SimpleGraph.fromRel (fun p q => p ∈ S ∧ q ∈ S ∧
              ∃ z : Fin M.F, M.lab z = some p ∧ M.lab (M.t0 z) = some q)).Walk u w →
            G₁.Reachable (proj u) (proj w) := by
          intro u w q'
          induction q' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u₁ u₂ _ h12 _ ih =>
            have hstep : G₁.Reachable (proj u₁) (proj u₂) := by
              by_cases heq : proj u₁ = proj u₂
              · rw [heq]
              · have hu₁S : u₁ ∈ S := by rcases h12.2 with ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> exact h
                have hu₂S : u₂ ∈ S := by rcases h12.2 with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> exact h
                have hpu₁_ne : proj u₁ ≠ v := (Finset.mem_erase.mp (hproj_mem u₁ hu₁S)).1
                have hpu₂_ne : proj u₂ ≠ v := (Finset.mem_erase.mp (hproj_mem u₂ hu₂S)).1
                have hz_ex : ∃ z : Fin M.F, M.lab z = some u₁ ∧ M.lab (M.t0 z) = some u₂ := by
                  rcases h12.2 with ⟨_, _, z, hz1, hz2⟩ | ⟨_, _, z, hz1, hz2⟩
                  · exact ⟨z, hz1, hz2⟩
                  · exact ⟨M.t0 z, hz2, by rw [hM.1.t0_t0]; exact hz1⟩
                obtain ⟨z, hz1, hz2⟩ := hz_ex
                have hz' := hadj₁ (proj u₁) (proj u₂) heq hpu₁_ne hpu₂_ne ⟨z,
                  by unfold proj; split_ifs with h; exact Or.inr ⟨rfl, h ▸ hz1⟩; exact Or.inl hz1,
                  by unfold proj; split_ifs with h; exact Or.inr ⟨rfl, h ▸ hz2⟩; exact Or.inl hz2⟩
                exact SimpleGraph.Adj.reachable ⟨heq, Or.inl ⟨hproj_mem u₁ hu₁S, hproj_mem u₂ hu₂S, hz'⟩⟩
            exact hstep.trans ih
        have hpa : proj a = a := by simp [proj, (Finset.mem_erase.mp ha).1]
        have hpb : proj b = b := by simp [proj, (Finset.mem_erase.mp hb).1]
        rw [← hpa, ← hpb]; exact hmap q
      obtain ⟨M₂, hM₂, hχ₂, hnodes₂, hadj₂⟩ := ih M₁ hM₁ hχ₁ S' hS'_card hrS' hreach₁
      refine ⟨M₂, hM₂, hχ₂, ?_, ?_⟩
      · intro w hw hn
        have hwv : w ≠ v := by rcases hw with h | rfl; exact fun hv => h (hv ▸ hvS); exact hvr.symm
        exact hnodes₂ w (by rcases hw with h | rfl; exact Or.inl (fun h' => h (Finset.mem_of_mem_erase h')); exact Or.inr rfl)
          (hnodes₁ w hwv hn)
      · intro a b hab ha hb ⟨z, hza, hzb⟩
        have hav : a ≠ v := by rcases ha with h | rfl; exact fun hv => h (hv ▸ hvS); exact hvr.symm
        have hbv : b ≠ v := by rcases hb with h | rfl; exact fun hv => h (hv ▸ hvS); exact hvr.symm
        have ha' : a ∉ S' ∨ a = r := by rcases ha with h | rfl; exact Or.inl (fun h' => h (Finset.mem_of_mem_erase h')); exact Or.inr rfl
        have hb' : b ∉ S' ∨ b = r := by rcases hb with h | rfl; exact Or.inl (fun h' => h (Finset.mem_of_mem_erase h')); exact Or.inr rfl
        have hza1 : ∃ a₁, (a₁ = a ∨ (a = r ∧ a₁ ∈ S')) ∧ a₁ ≠ v ∧
            (M.lab z = some a₁ ∨ (a₁ = r ∧ M.lab z = some v)) := by
          rcases hza with h | ⟨har, s, hs, h⟩
          · exact ⟨a, Or.inl rfl, hav, Or.inl h⟩
          · by_cases hsv : s = v
            · exact ⟨r, Or.inl har.symm, hvr.symm, Or.inr ⟨rfl, hsv ▸ h⟩⟩
            · exact ⟨s, Or.inr ⟨har, Finset.mem_erase.mpr ⟨hsv, hs⟩⟩, hsv, Or.inl h⟩
        have hzb1 : ∃ b₁, (b₁ = b ∨ (b = r ∧ b₁ ∈ S')) ∧ b₁ ≠ v ∧
            (M.lab (M.t0 z) = some b₁ ∨ (b₁ = r ∧ M.lab (M.t0 z) = some v)) := by
          rcases hzb with h | ⟨hbr, s, hs, h⟩
          · exact ⟨b, Or.inl rfl, hbv, Or.inl h⟩
          · by_cases hsv : s = v
            · exact ⟨r, Or.inl hbr.symm, hvr.symm, Or.inr ⟨rfl, hsv ▸ h⟩⟩
            · exact ⟨s, Or.inr ⟨hbr, Finset.mem_erase.mpr ⟨hsv, hs⟩⟩, hsv, Or.inl h⟩
        obtain ⟨a₁, ha₁_rel, ha₁v, hza₁⟩ := hza1
        obtain ⟨b₁, hb₁_rel, hb₁v, hzb₁⟩ := hzb1
        have ha₁b₁ : a₁ ≠ b₁ := by
          intro hEq; subst hEq
          rcases ha₁_rel with rfl | ⟨rfl, ha₁S'⟩ <;> rcases hb₁_rel with h | ⟨rfl, hb₁S'⟩
          · exact hab h
          · rcases ha with ha | rfl
            · exact ha (Finset.mem_of_mem_erase hb₁S')
            · exact hab rfl
          · subst h
            rcases hb with hb | rfl
            · exact hb (Finset.mem_of_mem_erase ha₁S')
            · exact hab rfl
          · exact hab rfl
        obtain ⟨z₁, hz₁a, hz₁b⟩ := hadj₁ a₁ b₁ ha₁b₁ ha₁v hb₁v ⟨z, hza₁, hzb₁⟩
        exact hadj₂ a b hab ha' hb' ⟨z₁,
          by rcases ha₁_rel with rfl | ⟨rfl, hs⟩; exact Or.inl hz₁a; exact Or.inr ⟨rfl, a₁, hs, hz₁a⟩,
          by rcases hb₁_rel with rfl | ⟨rfl, hs⟩; exact Or.inl hz₁b; exact Or.inr ⟨rfl, b₁, hs, hz₁b⟩⟩

/-- **Minor-closedness of planarity:** if `H` is a minor of `G` and `G` embeds in the sphere,
then `H` embeds in the sphere. -/
theorem embedsIn_sphere_of_hasMinor {H G : Graph} (hH : H.IsValid) (hG : G.IsValid)
    (hmin : H.HasMinor G) (hplan : G.EmbedsIn 2 True) : H.EmbedsIn 2 True := by
  classical
  obtain ⟨M, hM⟩ := hmin
  obtain ⟨NM₀, hNM₀, hχ₀, hnodes₀, hadj₀⟩ := (embedsIn_sphere_iff_adj_nodeMap hG).mp hplan
  have hrep_ex : ∀ x : Fin H.n, ∃ r ∈ M.branchSet x.1, r < G.n := fun x => by
    obtain ⟨⟨r, hr⟩⟩ := (hM.2.2.2.1 x.1 x.2).nonempty
    exact ⟨r, hr, hM.2.2.1 x.1 x.2 r hr⟩
  let rep (x : Fin H.n) : ℕ := (hrep_ex x).choose
  have hrep_mem : ∀ x : Fin H.n, rep x ∈ M.branchSet x.1 := fun x => (hrep_ex x).choose_spec.1
  let brFin (x : Fin H.n) : Finset ℕ := (M.branch.getD x.1 []).toFinset
  have hbr_iff : ∀ (x : Fin H.n) (v : ℕ), v ∈ brFin x ↔ v ∈ M.branchSet x.1 := by
    intro x v; simp [brFin, MinorModel.branchSet]
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ H.n),
      ∃ NM : NodeMap, NM.IsValid ∧ NM.eulerChar = 2 ∧
        (∀ x : Fin H.n, ∀ v ∈ brFin x, (k ≤ x.1 ∨ v = rep x) → NM.IsNode v) ∧
        (∀ u v, u ≠ v →
          (∀ x : Fin H.n, x.1 < k → u ∈ brFin x → u = rep x) →
          (∀ x : Fin H.n, x.1 < k → v ∈ brFin x → v = rep x) →
          (∃ a b, G.adj.Adj a b ∧
            (a = u ∨ ∃ x : Fin H.n, x.1 < k ∧ u = rep x ∧ a ∈ brFin x) ∧
            (b = v ∨ ∃ x : Fin H.n, x.1 < k ∧ v = rep x ∧ b ∈ brFin x)) →
          ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v) by
    obtain ⟨NM, hNM, hχ, _, hadjNM⟩ := hrec H.n le_rfl
    let repNat (x : ℕ) : ℕ := if h : x < H.n then rep ⟨x, h⟩ else 0
    have hrep_inj : ∀ u < H.n, ∀ v < H.n, repNat u = repNat v → u = v := by
      intro u hu v hv hEq
      simp only [repNat, hu, hv, ↓reduceDIte] at hEq
      by_contra hne
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 u hu v hv hne)
        (hrep_mem ⟨u, hu⟩) (hEq ▸ hrep_mem ⟨v, hv⟩)
    let labFn (z : Fin NM.F) : Option ℕ :=
      if h : ∃ u < H.n, NM.lab z = some (repNat u) then some h.choose else none
    let NM' : NodeMap := ⟨NM.toMap, labFn⟩
    have hlab_eq : ∀ u < H.n, ∀ z : Fin NM.F, NM.lab z = some (repNat u) → NM'.lab z = some u := by
      intro u hu z hz
      have hex : ∃ w < H.n, NM.lab z = some (repNat w) := ⟨u, hu, hz⟩
      simp only [NM', labFn, hex, ↓reduceDIte, Option.some.injEq]
      exact hrep_inj hex.choose hex.choose_spec.1 u hu (Option.some.inj (hex.choose_spec.2.symm.trans hz))
    have hNM' : NM'.IsValid := by
      refine ⟨hNM.1, ?_, ?_⟩
      · intro x; exact ⟨by simp [NM', labFn, (hNM.2.1 x).1], by simp [NM', labFn, (hNM.2.1 x).2]⟩
      · intro a b v ha hb
        have ha' : ∃ u < H.n, NM.lab a = some (repNat u) := by by_contra h; simp [NM', labFn, h] at ha
        have hb' : ∃ u < H.n, NM.lab b = some (repNat u) := by by_contra h; simp [NM', labFn, h] at hb
        simp only [NM', labFn, ha', hb', ↓reduceDIte, Option.some.injEq] at ha hb
        exact hNM.2.2 a b (repNat v) (ha ▸ ha'.choose_spec.2) (hb ▸ hb'.choose_spec.2)
    obtain ⟨NM'', hNM'', hχ'', hnodes'', _, hadj''⟩ := NM'.addMissingNodes hNM' H.n
    refine (embedsIn_sphere_iff_adj_nodeMap hH).mpr ⟨NM'', hNM'', hχ''.trans hχ, hnodes'', fun u v huv => ?_⟩
    obtain ⟨hu, hv⟩ := hH.adj_lt huv
    obtain ⟨hne, e, he, hJ⟩ := huv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
    have hru_ne_rv : repNat u ≠ repNat v := fun h => hne (hrep_inj u hu v hv h)
    have hru_only : ∀ x : Fin H.n, x.1 < H.n → repNat u ∈ brFin x → repNat u = rep x := by
      intro x _ hx
      simp only [repNat, hu, ↓reduceDIte] at hx ⊢
      have hxu : x.1 = u := by
        by_contra hne'; exact Set.disjoint_left.mp (hM.2.2.2.2.1 x.1 x.2 u hu hne')
          ((hbr_iff x _).mp hx) (hrep_mem ⟨u, hu⟩)
      congr 1; exact Fin.ext hxu.symm
    have hrv_only : ∀ x : Fin H.n, x.1 < H.n → repNat v ∈ brFin x → repNat v = rep x := by
      intro x _ hx
      simp only [repNat, hv, ↓reduceDIte] at hx ⊢
      have hxv : x.1 = v := by
        by_contra hne'; exact Set.disjoint_left.mp (hM.2.2.2.2.1 x.1 x.2 v hv hne')
          ((hbr_iff x _).mp hx) (hrep_mem ⟨v, hv⟩)
      congr 1; exact Fin.ext hxv.symm
    have hab_G : ∃ p q, G.adj.Adj p q ∧ p ∈ brFin ⟨u, hu⟩ ∧ q ∈ brFin ⟨v, hv⟩ := by
      change a ∈ M.branchSet (H.edges[j]'hj).1 at ha
      change b ∈ M.branchSet (H.edges[j]'hj).2 at hb
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at ha; rw [h2] at hb
        have hab_ne : a ≠ b := fun h => Set.disjoint_left.mp (hM.2.2.2.2.1 u hu v hv hne) ha (h ▸ hb)
        exact ⟨a, b, ⟨hab_ne, G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, hjoin⟩,
          (hbr_iff ⟨u, hu⟩ a).mpr ha, (hbr_iff ⟨v, hv⟩ b).mpr hb⟩
      · rw [h1] at ha; rw [h2] at hb
        have hba_ne : b ≠ a := fun h => Set.disjoint_left.mp (hM.2.2.2.2.1 u hu v hv hne) hb (h ▸ ha)
        exact ⟨b, a, ⟨hba_ne, G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩,
          (hbr_iff ⟨u, hu⟩ b).mpr hb, (hbr_iff ⟨v, hv⟩ a).mpr ha⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := hab_G
    obtain ⟨z, hz1, hz2⟩ := hadjNM (repNat u) (repNat v) hru_ne_rv hru_only hrv_only
      ⟨p, q, hpq,
        Or.inr ⟨⟨u, hu⟩, hu, by simp [repNat, hu], hp⟩,
        Or.inr ⟨⟨v, hv⟩, hv, by simp [repNat, hv], hq⟩⟩
    exact hadj'' u v ⟨z, hlab_eq u hu z hz1, hlab_eq v hv (NM.t0 z) hz2⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨NM₀, hNM₀, hχ₀, fun x v hv _ => hnodes₀ v (hM.2.2.1 x.1 x.2 v ((hbr_iff x v).mp hv)), ?_⟩
    intro u v _ _ _ ⟨a, b, hab, ha, hb⟩
    rcases ha with rfl | ⟨_, hlt, _⟩; swap; omega
    rcases hb with rfl | ⟨_, hlt, _⟩; swap; omega
    exact hadj₀ a b hab
  | succ k ih =>
    intro hk
    obtain ⟨NM, hNM, hχ, hnodes, hadjNM⟩ := ih (by omega)
    let xk : Fin H.n := ⟨k, hk⟩
    have hdisj_lt : ∀ u ∈ brFin xk, ∀ x : Fin H.n, x.1 < k → u ∉ brFin x := by
      intro u hu x hx hux
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 xk.1 xk.2 x.1 x.2 (by dsimp [xk]; omega))
        ((hbr_iff xk u).mp hu) ((hbr_iff x u).mp hux)
    have hhadj_xk : ∀ u v, (G.adj.induce (brFin xk : Set ℕ)).Adj u v →
        ∃ z : Fin NM.F, NM.lab z = some u.1 ∧ NM.lab (NM.t0 z) = some v.1 := by
      intro u v huv
      exact hadjNM u.1 v.1 (G.adj.ne_of_adj huv) (fun x hx hux => absurd hux (hdisj_lt u.1 u.2 x hx))
        (fun x hx hvx => absurd hvx (hdisj_lt v.1 v.2 x hx))
        ⟨u.1, v.1, huv, Or.inl rfl, Or.inl rfl⟩
    let Gk : Graph := ⟨G.n, TreeDecomp.edgesIn G (brFin xk)⟩
    have hGk_adj : ∀ u v, Gk.adj.Adj u v → ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v := by
      intro u v huv
      obtain ⟨hne, e, he, hJ⟩ := huv
      rw [TreeDecomp.mem_edgesIn] at he
      have hu_mem : u ∈ brFin xk := by rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he.2.1; exact he.2.2
      have hv_mem : v ∈ brFin xk := by rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he.2.2; exact he.2.1
      exact hhadj_xk ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ ⟨hne, e, he.1, hJ⟩
    have hGk_conn : Gk.IsConnectedSet (brFin xk : Set ℕ) := by
      have hset : (brFin xk : Set ℕ) = M.branchSet xk.1 := by ext v; exact hbr_iff xk v
      have hconn_G : G.IsConnectedSet (brFin xk : Set ℕ) := hset ▸ hM.2.2.2.1 xk.1 xk.2
      refine { nonempty := hconn_G.nonempty, preconnected := fun a b => ?_ }
      obtain ⟨p⟩ := hconn_G.preconnected a b
      exact ⟨p.map ⟨id, fun {u v} huv => by
        obtain ⟨hne, e, he, hJ⟩ := huv
        refine ⟨hne, e, TreeDecomp.mem_edgesIn.mpr ⟨he, ?_, ?_⟩, hJ⟩
        · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ u.2; exact h1 ▸ v.2]
        · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ v.2; exact h2 ▸ u.2]⟩⟩
    obtain ⟨NM', hNM', hχ', hnodes', hadj'⟩ :=
      NM.contract_connectedSet hNM hχ hGk_adj ((hbr_iff xk _).mpr (hrep_mem xk)) hGk_conn
    refine ⟨NM', hNM', hχ', ?_, ?_⟩
    · intro x v hv hcond
      have hkeep : v ∉ brFin xk ∨ v = rep xk := by
        by_cases hxk : x = xk
        · subst hxk
          rcases hcond with hge | rfl
          · exfalso; dsimp [xk] at hge; omega
          · exact Or.inr rfl
        · exact Or.inl fun hvk => Set.disjoint_left.mp
            (hM.2.2.2.2.1 x.1 x.2 xk.1 xk.2 (fun h => hxk (Fin.ext h)))
            ((hbr_iff x v).mp hv) ((hbr_iff xk v).mp hvk)
      refine hnodes' v hkeep (hnodes x v hv ?_)
      rcases hcond with hge | rfl
      · exact Or.inl (by omega)
      · exact Or.inr rfl
    · intro u v huv hu_only hv_only ⟨a, b, hab, ha, hb⟩
      have hu_keep : u ∉ brFin xk ∨ u = rep xk := by
        by_cases hu : u ∈ brFin xk
        · exact Or.inr (hu_only xk (by dsimp [xk]; omega) hu)
        · exact Or.inl hu
      have hv_keep : v ∉ brFin xk ∨ v = rep xk := by
        by_cases hv : v ∈ brFin xk
        · exact Or.inr (hv_only xk (by dsimp [xk]; omega) hv)
        · exact Or.inl hv
      have hu₁_ex : ∃ u₁, (u₁ = u ∨ (u = rep xk ∧ u₁ ∈ brFin xk)) ∧
          (∀ x : Fin H.n, x.1 < k → u₁ ∈ brFin x → u₁ = rep x) ∧
          (a = u₁ ∨ ∃ x : Fin H.n, x.1 < k ∧ u₁ = rep x ∧ a ∈ brFin x) := by
        rcases ha with rfl | ⟨x, hxk, rfl, hax⟩
        · exact ⟨a, Or.inl rfl, fun x hx h => hu_only x (by omega) h, Or.inl rfl⟩
        · by_cases hlt : x.1 < k
          · exact ⟨rep x, Or.inl rfl, fun y hy h => hu_only y (by omega) h, Or.inr ⟨x, hlt, rfl, hax⟩⟩
          · have hxe : x = xk := Fin.ext (by dsimp [xk]; omega)
            subst hxe
            exact ⟨a, Or.inr ⟨rfl, hax⟩, fun y hy hay => absurd hay (hdisj_lt a hax y hy), Or.inl rfl⟩
      have hv₁_ex : ∃ v₁, (v₁ = v ∨ (v = rep xk ∧ v₁ ∈ brFin xk)) ∧
          (∀ x : Fin H.n, x.1 < k → v₁ ∈ brFin x → v₁ = rep x) ∧
          (b = v₁ ∨ ∃ x : Fin H.n, x.1 < k ∧ v₁ = rep x ∧ b ∈ brFin x) := by
        rcases hb with rfl | ⟨x, hxk, rfl, hbx⟩
        · exact ⟨b, Or.inl rfl, fun x hx h => hv_only x (by omega) h, Or.inl rfl⟩
        · by_cases hlt : x.1 < k
          · exact ⟨rep x, Or.inl rfl, fun y hy h => hv_only y (by omega) h, Or.inr ⟨x, hlt, rfl, hbx⟩⟩
          · have hxe : x = xk := Fin.ext (by dsimp [xk]; omega)
            subst hxe
            exact ⟨b, Or.inr ⟨rfl, hbx⟩, fun y hy hby => absurd hby (hdisj_lt b hbx y hy), Or.inl rfl⟩
      obtain ⟨u₁, hu₁_rel, hu₁_only, ha₁⟩ := hu₁_ex
      obtain ⟨v₁, hv₁_rel, hv₁_only, hb₁⟩ := hv₁_ex
      have hu₁v₁ : u₁ ≠ v₁ := by
        intro hEq; subst hEq
        rcases hu₁_rel with rfl | ⟨rfl, hu₁k⟩ <;> rcases hv₁_rel with h | ⟨rfl, hv₁k⟩
        · exact huv h
        · exact huv (hu_only xk (by dsimp [xk]; omega) hv₁k)
        · subst h; exact huv (hv_only xk (by dsimp [xk]; omega) hu₁k).symm
        · exact huv rfl
      obtain ⟨z, hz1, hz2⟩ := hadjNM u₁ v₁ hu₁v₁ hu₁_only hv₁_only ⟨a, b, hab, ha₁, hb₁⟩
      exact hadj' u v huv hu_keep hv_keep ⟨z,
        by rcases hu₁_rel with rfl | ⟨rfl, hs⟩; exact Or.inl hz1; exact Or.inr ⟨rfl, u₁, hs, hz1⟩,
        by rcases hv₁_rel with rfl | ⟨rfl, hs⟩; exact Or.inl hz2; exact Or.inr ⟨rfl, v₁, hs, hz2⟩⟩

/-! ## Non-planarity of `K_5` and `K_{3,3}` via Euler's formula -/

private theorem faceLength_ge_of_simple_minDeg2 {H : Graph} (hH : H.IsSimple)
    (hconn : H.IsConnectedSet {v | v < H.n}) (hHn : 3 ≤ H.n)
    (hdeg2 : ∀ u < H.n, ∃ v₁ v₂, v₁ ≠ v₂ ∧ H.adj.Adj u v₁ ∧ H.adj.Adj u v₂)
    {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (φ : ℕ → Fin M.F) (ψ : Fin H.m → Fin M.F)
    (hφ_inj : ∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v)
    (hψ_inj : ∀ i j, M.SameEdge (ψ i) (ψ j) → i = j)
    (hψ_end : ∀ j, M.SameVertex (ψ j) (φ (H.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2)) :
    ∃ M' : Map, M'.IsClosed ∧ M'.eulerChar = 2 ∧
      Nat.card (Quot M'.vStep) = H.n ∧ Nat.card (Quot M'.eStep) = H.m ∧
      (∀ z : Fin M'.F, 3 ≤ M'.faceLength z) ∧
      ((∃ col : ℕ → Bool, ∀ e ∈ H.edges, col e.1 ≠ col e.2) →
        ∀ z : Fin M'.F, 4 ≤ M'.faceLength z) := by
  classical
  let labFn (z : Fin M.F) : Option ℕ :=
    if h : ∃ u < H.n, M.SameVertex z (φ u) then some h.choose else none
  let NM : NodeMap := ⟨M, labFn⟩
  have hlab_eq : ∀ u < H.n, ∀ z : Fin M.F, M.SameVertex z (φ u) → NM.lab z = some u := by
    intro u hu z hz
    have hex : ∃ w < H.n, M.SameVertex z (φ w) := ⟨u, hu, hz⟩
    simp only [NM, labFn, hex, ↓reduceDIte, Option.some.injEq]
    exact hφ_inj hex.choose hex.choose_spec.1 u hu (hex.choose_spec.2.symm.trans hz)
  have hNM : NM.IsValid := by
    refine ⟨hM, ?_, ?_⟩
    · intro x
      have hstep : ∀ y, M.SameVertex y x → NM.lab y = NM.lab x := fun y hy => by
        by_cases hex : ∃ u < H.n, M.SameVertex x (φ u)
        · obtain ⟨u, hu, hxu⟩ := hex; rw [hlab_eq u hu x hxu, hlab_eq u hu y (hy.trans hxu)]
        · have hex' : ¬ ∃ u < H.n, M.SameVertex y (φ u) := fun ⟨u, hu, hyu⟩ => hex ⟨u, hu, hy.symm.trans hyu⟩
          simp [NM, labFn, hex, hex']
      exact ⟨hstep _ (M.sameVertex_t1 x).symm, hstep _ (M.sameVertex_t2 x).symm⟩
    · intro a b v ha hb
      have ha' : ∃ u < H.n, M.SameVertex a (φ u) := by by_contra h; simp [NM, labFn, h] at ha
      have hb' : ∃ u < H.n, M.SameVertex b (φ u) := by by_contra h; simp [NM, labFn, h] at hb
      simp only [NM, labFn, ha', hb', ↓reduceDIte, Option.some.injEq] at ha hb
      exact (ha ▸ ha'.choose_spec.2).trans (hb ▸ hb'.choose_spec.2).symm
  let keep (z : Fin M.F) : Prop := ∃ j : Fin H.m, M.SameEdge (ψ j) z
  have hkeep_se : ∀ a b : Fin M.F, NM.SameEdge a b → (keep a ↔ keep b) := by
    intro a b hab
    have hab' : M.SameEdge a b := hab
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, hj.trans hab'⟩
    · rintro ⟨j, hj⟩; exact ⟨j, hj.trans hab'.symm⟩
  have hm_pos : 0 < H.m := by
    obtain ⟨_, _, _, ⟨_, e, he, _⟩, _⟩ := hdeg2 0 (by omega)
    exact List.length_pos_of_ne_nil (List.ne_nil_of_mem he)
  have hkeep_ne : ∃ z, keep z := ⟨ψ ⟨0, hm_pos⟩, ⟨0, hm_pos⟩, M.sameEdge_refl _⟩
  have hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    have hmem_phi : ∀ z, keep z → ∃ u < H.n, M.SameVertex z (φ u) := by
      rintro z ⟨j, hj⟩
      obtain ⟨he1, he2⟩ := hH.1 (H.edge j) (List.getElem_mem j.2)
      obtain ⟨h1, h2⟩ := hψ_end j
      rcases sameEdge_mem_four hM hj with rfl | rfl | rfl | rfl
      · exact ⟨_, he1, h1⟩
      · exact ⟨_, he2, h2⟩
      · exact ⟨_, he1, (M.sameVertex_t2 _).symm.trans h1⟩
      · exact ⟨_, he2, (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm.trans h2)⟩
    intro a b ha hb
    obtain ⟨ua, hua, hsa⟩ := hmem_phi a ha
    obtain ⟨ub, hub, hsb⟩ := hmem_phi b hb
    obtain ⟨p⟩ := hconn.preconnected ⟨ua, hua⟩ ⟨ub, hub⟩
    have hmap : ∀ {x y : {v | v < H.n}} (q : (H.adj.induce {v | v < H.n}).Walk x y),
        ∃ w : M.graph.Walk (Quot.mk M.vStep (φ x.1)) (Quot.mk M.vStep (φ y.1)),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro x y q
      induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, fun _ _ h => by simp at h⟩
      | @cons x y c hxy _ ih =>
        obtain ⟨w_rest, hw_rest⟩ := ih
        obtain ⟨hne, e, he, hJ⟩ := hxy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        obtain ⟨h1, h2⟩ := hψ_end ⟨j, hj⟩
        have hphi_ne : Quot.mk M.vStep (φ x.1) ≠ Quot.mk M.vStep (φ y.1) := fun h => hne (hφ_inj x.1 x.2 y.1 y.2 h)
        have hstep_adj : M.graph.Adj (Quot.mk M.vStep (φ x.1)) (Quot.mk M.vStep (φ y.1)) := by
          refine ⟨hphi_ne, ψ ⟨j, hj⟩, ?_⟩
          rcases hJ with ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
          · rw [show (H.edge ⟨j, hj⟩).1 = x.1 from hx1] at h1
            rw [show (H.edge ⟨j, hj⟩).2 = y.1 from hy2] at h2
            exact Or.inl ⟨h1, h2⟩
          · rw [show (H.edge ⟨j, hj⟩).1 = y.1 from hy1] at h1
            rw [show (H.edge ⟨j, hj⟩).2 = x.1 from hx2] at h2
            exact Or.inr ⟨h1, h2⟩
        refine ⟨SimpleGraph.Walk.cons hstep_adj w_rest, fun u v huv => ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
        rcases huv with heq | hmem
        · refine ⟨ψ ⟨j, hj⟩, ⟨⟨j, hj⟩, M.sameEdge_refl _⟩, ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hJ with ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
          · rw [show (H.edge ⟨j, hj⟩).1 = x.1 from hx1] at h1
            rw [show (H.edge ⟨j, hj⟩).2 = y.1 from hy2] at h2
            exact Or.inl ⟨h1, h2⟩
          · rw [show (H.edge ⟨j, hj⟩).1 = y.1 from hy1] at h1
            rw [show (H.edge ⟨j, hj⟩).2 = x.1 from hx2] at h2
            exact Or.inr ⟨h1, h2⟩
          · rw [show (H.edge ⟨j, hj⟩).1 = x.1 from hx1] at h1
            rw [show (H.edge ⟨j, hj⟩).2 = y.1 from hy2] at h2
            exact Or.inr ⟨h1, h2⟩
          · rw [show (H.edge ⟨j, hj⟩).1 = y.1 from hy1] at h1
            rw [show (H.edge ⟨j, hj⟩).2 = x.1 from hx2] at h2
            exact Or.inl ⟨h1, h2⟩
        · exact hw_rest u v hmem
    obtain ⟨w, hw⟩ := hmap p
    refine ⟨w.copy hsa.symm hsb.symm, fun u v huv => hw u v (by simpa [SimpleGraph.Walk.edges_copy] using huv)⟩
  obtain ⟨NM', e, hNM', hχ', hlab', ht0', _, _, hse', _⟩ :=
    NM.peelToConnectedSubgraph hNM hχ hkeep_se hkeep_ne hkeep_conn
  have hV_eq : Nat.card (Quot NM'.vStep) = H.n := by
    have hlab_some : ∀ z : Fin NM'.F, ∃ u < H.n, NM'.lab z = some u := by
      intro z
      obtain ⟨j, hj⟩ := (e.symm z).2
      obtain ⟨he1, he2⟩ := hH.1 (H.edge j) (List.getElem_mem j.2)
      obtain ⟨h1, h2⟩ := hψ_end j
      have hlabz : NM'.lab z = NM.lab (e.symm z).1 := by simpa using hlab' (e.symm z)
      rw [hlabz]
      rcases sameEdge_mem_four hM hj with h | h | h | h
      · exact ⟨_, he1, hlab_eq _ he1 _ (h ▸ h1)⟩
      · exact ⟨_, he2, hlab_eq _ he2 _ (h ▸ h2)⟩
      · exact ⟨_, he1, hlab_eq _ he1 _ (h ▸ (M.sameVertex_t2 _).symm.trans h1)⟩
      · exact ⟨_, he2, hlab_eq _ he2 _ (h ▸ by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm.trans h2)⟩
    let toFin : Quot NM'.vStep → Fin H.n := Quot.lift
      (fun z => ⟨(hlab_some z).choose, (hlab_some z).choose_spec.1⟩)
      (fun a b hab => Fin.ext (by
        have h1 := (hlab_some a).choose_spec.2
        have h2 := (hlab_some b).choose_spec.2
        have h3 : NM'.lab a = NM'.lab b := nodeMap_lab_of_sameVertex hNM' (Quot.sound hab)
        rw [h1, h2] at h3; exact Option.some.inj h3))
    have hbij : Function.Bijective toFin := by
      constructor
      · intro q₁ q₂ hEq
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
        have h1 := (hlab_some a).choose_spec.2
        have h2 := (hlab_some b).choose_spec.2
        have hv : (hlab_some a).choose = (hlab_some b).choose := congrArg Fin.val hEq
        exact hNM'.2.2 a b _ h1 (hv ▸ h2)
      · intro u
        obtain ⟨_, _, _, ⟨_, ed, hed, hJ⟩, _⟩ := hdeg2 u.1 u.2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hed
        obtain ⟨h1, h2⟩ := hψ_end ⟨j, hj⟩
        have hz_ex : ∃ z : {q : Fin M.F // keep q}, NM.lab z.1 = some u.1 := by
          rcases hJ with ⟨h1', _⟩ | ⟨_, h2'⟩
          · rw [show (H.edge ⟨j, hj⟩).1 = u.1 from h1'] at h1
            exact ⟨⟨ψ ⟨j, hj⟩, ⟨j, hj⟩, M.sameEdge_refl _⟩, hlab_eq u.1 u.2 _ h1⟩
          · rw [show (H.edge ⟨j, hj⟩).2 = u.1 from h2'] at h2
            exact ⟨⟨M.t0 (ψ ⟨j, hj⟩), ⟨j, hj⟩, M.sameEdge_t0 _⟩, hlab_eq u.1 u.2 _ h2⟩
        obtain ⟨z, hz⟩ := hz_ex
        refine ⟨Quot.mk NM'.vStep (e z), Fin.ext ?_⟩
        change (hlab_some (e z)).choose = u.1
        have hlab_ez : NM'.lab (e z) = some u.1 := (hlab' z).trans hz
        exact Option.some.inj ((hlab_some (e z)).choose_spec.2.symm.trans hlab_ez)
    rw [Nat.card_congr (Equiv.ofBijective toFin hbij), Nat.card_fin]
  have hE_eq : Nat.card (Quot NM'.eStep) = H.m := by
    let ofEdge (j : Fin H.m) : Quot NM'.eStep :=
      Quot.mk NM'.eStep (e ⟨ψ j, j, M.sameEdge_refl _⟩)
    have hbij : Function.Bijective ofEdge := by
      constructor
      · intro i j hEq
        exact hψ_inj i j ((hse' _ _).mp hEq)
      · intro q
        induction q using Quot.ind with | _ z =>
        obtain ⟨j, hj⟩ := (e.symm z).2
        refine ⟨j, ?_⟩
        change NM'.SameEdge (e ⟨ψ j, j, M.sameEdge_refl _⟩) z
        have hz_eq : z = e (e.symm z) := (e.apply_symm_apply z).symm
        rw [hz_eq, hse']
        exact hj
    rw [← Nat.card_congr (Equiv.ofBijective ofEdge hbij), Nat.card_fin]
  have hedge_info : ∀ z : Fin NM'.F, ∃ j : Fin H.m,
      (NM'.lab z = some (H.edge j).1 ∧ NM'.lab (NM'.t0 z) = some (H.edge j).2) ∨
      (NM'.lab z = some (H.edge j).2 ∧ NM'.lab (NM'.t0 z) = some (H.edge j).1) := by
    intro z
    obtain ⟨j, hj⟩ := (e.symm z).2
    obtain ⟨he1, he2⟩ := hH.1 (H.edge j) (List.getElem_mem j.2)
    obtain ⟨h1, h2⟩ := hψ_end j
    have hz_eq : z = e (e.symm z) := (e.apply_symm_apply z).symm
    have hlab_z : NM'.lab z = NM.lab (e.symm z).1 := by conv_lhs => rw [hz_eq]; exact hlab' (e.symm z)
    have hlab_t0 : NM'.lab (NM'.t0 z) = NM.lab (M.t0 (e.symm z).1) := by
      have ht := ht0' (e.symm z)
      rw [← hz_eq] at ht
      have hsub : NM'.t0 z = e (e.symm (NM'.t0 z)) := (e.apply_symm_apply _).symm
      rw [hsub, hlab', ht]
    refine ⟨j, ?_⟩
    rw [hlab_z, hlab_t0]
    rcases sameEdge_mem_four hM hj with h | h | h | h
    · rw [h]; exact Or.inl ⟨hlab_eq _ he1 _ h1, hlab_eq _ he2 _ h2⟩
    · rw [h, hM.t0_t0]; exact Or.inr ⟨hlab_eq _ he2 _ h2, hlab_eq _ he1 _ h1⟩
    · rw [h, (hNM.2.1 _).2, hM.t0_t2, (hNM.2.1 _).2]; exact Or.inl ⟨hlab_eq _ he1 _ h1, hlab_eq _ he2 _ h2⟩
    · rw [h]
      have hl1 : NM.lab (M.t0 (M.t2 (ψ j))) = some (H.edge j).2 := by
        rw [hM.t0_t2, (hNM.2.1 _).2]; exact hlab_eq _ he2 _ h2
      have hl2 : NM.lab (M.t0 (M.t0 (M.t2 (ψ j)))) = some (H.edge j).1 := by
        rw [hM.t0_t0, (hNM.2.1 _).2]; exact hlab_eq _ he1 _ h1
      exact Or.inr ⟨hl1, hl2⟩
  have hno_loop : ∀ z : Fin NM'.F, ¬ NM'.SameVertex z (NM'.t0 z) := fun z hsv => by
    obtain ⟨j, ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩⟩ := hedge_info z
    · have hEq := nodeMap_lab_of_sameVertex hNM' hsv
      rw [hl1, hl2] at hEq
      exact hH.2.1 (H.edge j) (List.getElem_mem j.2) (Option.some.inj hEq)
    · have hEq := nodeMap_lab_of_sameVertex hNM' hsv
      rw [hl1, hl2] at hEq
      exact hH.2.1 (H.edge j) (List.getElem_mem j.2) (Option.some.inj hEq).symm
  have hno_par : ∀ a b : Fin NM'.F,
      (NM'.SameVertex a b ∧ NM'.SameVertex (NM'.t0 a) (NM'.t0 b)) ∨
      (NM'.SameVertex a (NM'.t0 b) ∧ NM'.SameVertex (NM'.t0 a) b) → NM'.SameEdge a b := by
    intro a b hpar
    obtain ⟨ja, hja⟩ := (e.symm a).2
    obtain ⟨jb, hjb⟩ := (e.symm b).2
    have hlab_ends : ∀ z : Fin NM'.F, ∀ j : Fin H.m, M.SameEdge (ψ j) (e.symm z).1 →
        s(NM'.lab z, NM'.lab (NM'.t0 z)) = s(some (H.edge j).1, some (H.edge j).2) := by
      intro z j hj
      obtain ⟨he1, he2⟩ := hH.1 (H.edge j) (List.getElem_mem j.2)
      obtain ⟨h1, h2⟩ := hψ_end j
      have hz_eq : z = e (e.symm z) := (e.apply_symm_apply z).symm
      have hlab_z : NM'.lab z = NM.lab (e.symm z).1 := by conv_lhs => rw [hz_eq]; exact hlab' (e.symm z)
      have hlab_t0 : NM'.lab (NM'.t0 z) = NM.lab (M.t0 (e.symm z).1) := by
        have ht := ht0' (e.symm z); rw [← hz_eq] at ht
        have hsub : NM'.t0 z = e (e.symm (NM'.t0 z)) := (e.apply_symm_apply _).symm
        rw [hsub, hlab', ht]
      rw [hlab_z, hlab_t0]
      rcases sameEdge_mem_four hM hj with h | h | h | h
      · rw [h, hlab_eq _ he1 _ h1, hlab_eq _ he2 _ h2]
      · rw [h, hM.t0_t0, hlab_eq _ he1 _ h1, hlab_eq _ he2 _ h2, Sym2.eq_swap]
      · rw [h, (hNM.2.1 _).2, hM.t0_t2, (hNM.2.1 _).2, hlab_eq _ he1 _ h1, hlab_eq _ he2 _ h2]
      · rw [h]
        have hl1 : NM.lab (M.t0 (M.t2 (ψ j))) = some (H.edge j).2 := by
          rw [hM.t0_t2, (hNM.2.1 _).2]; exact hlab_eq _ he2 _ h2
        have hl2 : NM.lab (M.t0 (M.t0 (M.t2 (ψ j)))) = some (H.edge j).1 := by
          rw [hM.t0_t0, (hNM.2.1 _).2]; exact hlab_eq _ he1 _ h1
        rw [hl1, hl2, Sym2.eq_swap]
    have hsym_ab : s(NM'.lab a, NM'.lab (NM'.t0 a)) = s(NM'.lab b, NM'.lab (NM'.t0 b)) := by
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [nodeMap_lab_of_sameVertex hNM' h1, nodeMap_lab_of_sameVertex hNM' h2]
      · rw [nodeMap_lab_of_sameVertex hNM' h1, nodeMap_lab_of_sameVertex hNM' h2, Sym2.eq_swap]
    rw [hlab_ends a ja hja, hlab_ends b jb hjb] at hsym_ab
    have hsym_H : s((H.edge ja).1, (H.edge ja).2) = s((H.edge jb).1, (H.edge jb).2) := by
      rw [Sym2.eq_iff] at hsym_ab ⊢
      rcases hsym_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Option.some.inj h1, Option.some.inj h2⟩
      · exact Or.inr ⟨Option.some.inj h1, Option.some.inj h2⟩
    have hja_eq_jb : ja = jb := by
      have hget : (H.edges.map fun p => s(p.1, p.2))[ja.1]'(by rw [List.length_map]; exact ja.2) =
          (H.edges.map fun p => s(p.1, p.2))[jb.1]'(by rw [List.length_map]; exact jb.2) := by
        simp only [List.getElem_map]; exact hsym_H
      exact Fin.ext ((List.Nodup.getElem_inj_iff hH.2.2).mp hget)
    subst hja_eq_jb
    have ha_eq : a = e (e.symm a) := (e.apply_symm_apply a).symm
    have hb_eq : b = e (e.symm b) := (e.apply_symm_apply b).symm
    rw [ha_eq, hb_eq, hse']
    exact hja.symm.trans hjb
  have hno_pendant : ∀ z : Fin NM'.F, NM'.t1 z ≠ NM'.t2 z := fun z h12 => by
    obtain ⟨j, hj_ends⟩ := hedge_info z
    have hu_ex : ∃ u < H.n, ∃ v < H.n, NM'.lab z = some u ∧ NM'.lab (NM'.t0 z) = some v := by
      obtain ⟨he1, he2⟩ := hH.1 (H.edge j) (List.getElem_mem j.2)
      rcases hj_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, he1, _, he2, h1, h2⟩
      · exact ⟨_, he2, _, he1, h1, h2⟩
    obtain ⟨u, hu, v, _, hlu, hlv⟩ := hu_ex
    obtain ⟨v₁, v₂, hv12, huv₁, huv₂⟩ := hdeg2 u hu
    have hw_ex : ∃ w, w ≠ v ∧ H.adj.Adj u w := by
      by_cases h : v₁ = v
      · exact ⟨v₂, fun h' => hv12 (h.trans h'.symm), huv₂⟩
      · exact ⟨v₁, h, huv₁⟩
    obtain ⟨w, hwv, ⟨_, ed, hed, hJ⟩⟩ := hw_ex
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hed
    obtain ⟨h1', h2'⟩ := hψ_end ⟨j', hj'⟩
    obtain ⟨he1', he2'⟩ := hH.1 _ (List.getElem_mem hj')
    have hz'_ex : ∃ z' : Fin NM'.F, NM'.lab z' = some u ∧ NM'.lab (NM'.t0 z') = some w := by
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · let z₀ : {q : Fin M.F // keep q} := ⟨ψ ⟨j', hj'⟩, ⟨j', hj'⟩, M.sameEdge_refl _⟩
        rw [show (H.edge ⟨j', hj'⟩).1 = u from h1] at h1'
        rw [show (H.edge ⟨j', hj'⟩).2 = w from h2] at h2'
        refine ⟨e z₀, (hlab' z₀).trans (hlab_eq u hu _ h1'), ?_⟩
        have ht := ht0' z₀
        have hsub : NM'.t0 (e z₀) = e (e.symm (NM'.t0 (e z₀))) := (e.apply_symm_apply _).symm
        rw [hsub, hlab', ht]
        exact hlab_eq w (by simpa [h2] using he2') _ h2'
      · let z₀ : {q : Fin M.F // keep q} := ⟨M.t0 (ψ ⟨j', hj'⟩), ⟨j', hj'⟩, M.sameEdge_t0 _⟩
        rw [show (H.edge ⟨j', hj'⟩).1 = w from h1] at h1'
        rw [show (H.edge ⟨j', hj'⟩).2 = u from h2] at h2'
        refine ⟨e z₀, (hlab' z₀).trans (hlab_eq u hu _ h2'), ?_⟩
        have ht := ht0' z₀
        have hsub : NM'.t0 (e z₀) = e (e.symm (NM'.t0 (e z₀))) := (e.apply_symm_apply _).symm
        rw [hsub, hlab', ht, hM.t0_t0]
        exact hlab_eq w (by simpa [h1] using he1') _ h1'
    obtain ⟨z', hz'u, hz'w⟩ := hz'_ex
    have hsv_zz' : NM'.SameVertex z z' := hNM'.2.2 z z' u hlu hz'u
    have hz'_in : z' = z ∨ z' = NM'.t2 z := Map.sameVertex_of_t1_eq_t2 hNM'.1 h12 hsv_zz'
    rcases hz'_in with rfl | rfl
    · rw [hlv] at hz'w; exact hwv (Option.some.inj hz'w).symm
    · rw [hNM'.1.t0_t2, (hNM'.2.1 _).2, hlv] at hz'w; exact hwv (Option.some.inj hz'w).symm
  have hfl3 : ∀ z : Fin NM'.F, 3 ≤ NM'.faceLength z := by
    intro z
    have hpos : 0 < NM'.faceLength z := hNM'.1.faceLength_pos z
    by_contra hlt
    have h12 : NM'.faceLength z = 1 ∨ NM'.faceLength z = 2 := by omega
    rcases h12 with h1 | h2
    · have hfix : NM'.faceStep z = z := by
        simpa [h1] using NM'.toMap.faceStep_iterate_faceLength z
      have hsv : NM'.SameVertex (NM'.faceStep z) (NM'.t0 z) :=
        (NM'.toMap.sameVertex_t1 (NM'.t0 z)).symm
      rw [hfix] at hsv
      exact hno_loop z hsv
    · have hfix : NM'.faceStep (NM'.faceStep z) = z := by
        simpa [h2] using NM'.toMap.faceStep_iterate_faceLength z
      let y := NM'.faceStep z
      have hpar : NM'.SameEdge z y := hno_par z y (Or.inr
        ⟨by have hsv : NM'.SameVertex (NM'.faceStep y) (NM'.t0 y) :=
              (NM'.toMap.sameVertex_t1 (NM'.t0 y)).symm
            rw [show NM'.faceStep y = z from hfix] at hsv; exact hsv,
         NM'.toMap.sameVertex_t1 (NM'.t0 z)⟩)
      rcases sameEdge_mem_four hNM'.1 hpar with hy | hy | hy | hy
      · have hsv : NM'.SameVertex y (NM'.t0 z) := (NM'.toMap.sameVertex_t1 (NM'.t0 z)).symm
        rw [hy] at hsv
        exact hno_loop z hsv
      · exact hNM'.1.t1_ne (NM'.t0 z) hy
      · have hsv : NM'.SameVertex (NM'.t0 z) (NM'.t2 z) := by
          have : y = NM'.t2 z := hy
          rw [← this]; exact NM'.toMap.sameVertex_t1 (NM'.t0 z)
        exact hno_loop z ((NM'.toMap.sameVertex_t2 z).trans hsv.symm)
      · rw [hNM'.1.t0_t2] at hy
        exact hno_pendant (NM'.t0 z) hy
  have hfl4 : (∃ col : ℕ → Bool, ∀ e ∈ H.edges, col e.1 ≠ col e.2) →
      ∀ z : Fin NM'.F, 4 ≤ NM'.faceLength z := by
    rintro ⟨col, hcol⟩ z
    have h3 := hfl3 z
    have hflip : ∀ w : Fin NM'.F, ∀ u v : ℕ, NM'.lab w = some u → NM'.lab (NM'.faceStep w) = some v →
        col v = !col u := by
      intro w u v hu hv
      have hv' : NM'.lab (NM'.t0 w) = some v := by
        unfold Map.faceStep at hv; rwa [(hNM'.2.1 _).1] at hv
      obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hedge_info w
      · rw [hu] at h1; rw [hv'] at h2
        have hne := hcol (H.edge j) (List.getElem_mem j.2)
        rw [← Option.some.inj h1, ← Option.some.inj h2] at hne
        cases hc1 : col u <;> cases hc2 : col v <;> simp_all
      · rw [hu] at h1; rw [hv'] at h2
        have hne := hcol (H.edge j) (List.getElem_mem j.2)
        rw [← Option.some.inj h1, ← Option.some.inj h2] at hne
        cases hc1 : col u <;> cases hc2 : col v <;> simp_all
    have hlab_ex : ∀ w : Fin NM'.F, ∃ u, NM'.lab w = some u := fun w => by
      obtain ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := hedge_info w <;> exact ⟨_, h1⟩
    let flagCol (w : Fin NM'.F) : Bool := col (hlab_ex w).choose
    have hstep_col : ∀ w : Fin NM'.F, flagCol (NM'.faceStep w) = !flagCol w := fun w =>
      hflip w _ _ (hlab_ex w).choose_spec (hlab_ex (NM'.faceStep w)).choose_spec
    have hiter_col : ∀ k : ℕ, flagCol (NM'.faceStep^[k] z) = if k % 2 = 0 then flagCol z else !flagCol z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', hstep_col, ih]
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp [hk, hk1]
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp [hk, hk1]
    have hback := hiter_col (NM'.faceLength z)
    rw [NM'.toMap.faceStep_iterate_faceLength z] at hback
    have heven : NM'.faceLength z % 2 = 0 := by
      by_contra hodd
      simp [hodd] at hback
    omega
  exact ⟨NM'.toMap, hNM'.1, hχ', hV_eq, hE_eq, hfl3, hfl4⟩

private theorem sum_faceLength_eq_two_mul_edges {M : Map} (hM : M.IsClosed) {c : ℕ}
    (hmin : ∀ z : Fin M.F, c ≤ M.faceLength z) :
    c * Nat.card (Quot M.fStep) ≤ 2 * Nat.card (Quot M.eStep) := by
  classical
  have hF_eq : M.F = 4 * Nat.card (Quot M.eStep) := Map.F_eq_four_mul_edges hM
  let _ : Fintype (Quot M.fStep) := Fintype.ofSurjective (Quot.mk M.fStep) (fun q => Quot.exists_rep q)
  have hsum : ∑ q : Quot M.fStep, (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = q).card = M.F := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ.biUnion fun q : Quot M.fStep =>
          Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = q) = Finset.univ := by
        ext z; simp
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
  have hterm : ∀ q : Quot M.fStep,
      2 * c ≤ (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = q).card := by
    intro q
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have hcard_eq : (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = Quot.mk M.fStep x).card =
        Nat.card {z : Fin M.F // M.SameFace x z} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_bij (fun z _ => z)
        (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.symm)
        (fun _ _ _ _ h => h)
        (fun z hz => ⟨z, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.symm, rfl⟩)
    rw [hcard_eq]
    have hcf : Nat.card {z : Fin M.F // M.SameFace x z} = 2 * M.faceLength x := by
      rw [← Nat.card_congr (Map.faceFlagsEquiv hM x), Nat.card_prod, Nat.card_fin,
          Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]; omega
    rw [hcf]; have := hmin x; omega
  have hle : (2 * c) * Fintype.card (Quot M.fStep) ≤ M.F := by
    calc (2 * c) * Fintype.card (Quot M.fStep)
        = ∑ _q : Quot M.fStep, 2 * c := by simp [mul_comm]
      _ ≤ ∑ q : Quot M.fStep, (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = q).card :=
          Finset.sum_le_sum fun q _ => hterm q
      _ = M.F := hsum
  rw [Nat.card_eq_fintype_card]
  have hmul : 2 * (c * Fintype.card (Quot M.fStep)) ≤ 2 * (2 * Nat.card (Quot M.eStep)) := by
    calc 2 * (c * Fintype.card (Quot M.fStep))
        = (2 * c) * Fintype.card (Quot M.fStep) := (Nat.mul_assoc 2 c _).symm
      _ ≤ M.F := hle
      _ = 2 * (2 * Nat.card (Quot M.eStep)) := by omega
  omega

/-- `K_5` (`completeGraph 5`) does not embed in the sphere (`E = 10 > 3 * 5 - 6 = 9`). -/
theorem not_k5_embedsIn_sphere : ¬ (completeGraph 5).EmbedsIn 2 True := by
  rintro ⟨M, hM, hχ, _, φ, ψ, hφ_inj, hψ_inj, hψ_end⟩
  have hK5_simple : (completeGraph 5).IsSimple := completeGraph_isSimple 5
  have hK5_conn : (completeGraph 5).IsConnectedSet {v | v < (completeGraph 5).n} := by
    refine { nonempty := ⟨⟨0, by decide⟩⟩, preconnected := fun a b => ?_ }
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (completeGraph_adj_iff.mpr ⟨a.2, b.2, fun h => hab (Subtype.ext h)⟩)
  have hdeg2 : ∀ u < (completeGraph 5).n, ∃ v₁ v₂, v₁ ≠ v₂ ∧
      (completeGraph 5).adj.Adj u v₁ ∧ (completeGraph 5).adj.Adj u v₂ := by
    intro u hu
    change u < 5 at hu
    match u with
    | 0 => exact ⟨1, 2, by decide, completeGraph_adj_iff.mpr (by decide), completeGraph_adj_iff.mpr (by decide)⟩
    | 1 => exact ⟨0, 2, by decide, completeGraph_adj_iff.mpr (by decide), completeGraph_adj_iff.mpr (by decide)⟩
    | 2 => exact ⟨0, 1, by decide, completeGraph_adj_iff.mpr (by decide), completeGraph_adj_iff.mpr (by decide)⟩
    | 3 => exact ⟨0, 1, by decide, completeGraph_adj_iff.mpr (by decide), completeGraph_adj_iff.mpr (by decide)⟩
    | 4 => exact ⟨0, 1, by decide, completeGraph_adj_iff.mpr (by decide), completeGraph_adj_iff.mpr (by decide)⟩
    | n + 5 => omega
  obtain ⟨M', hM', hχ', hV', hE', hfl3, _⟩ :=
    faceLength_ge_of_simple_minDeg2 hK5_simple hK5_conn (by decide) hdeg2 hM hχ φ ψ hφ_inj hψ_inj hψ_end
  have hF_le := sum_faceLength_eq_two_mul_edges hM' hfl3
  have hK5_n : (completeGraph 5).n = 5 := rfl
  have hK5_m : (completeGraph 5).m = 10 := by decide
  rw [hK5_n] at hV'; rw [hK5_m] at hE'
  unfold Map.eulerChar at hχ'
  rw [hV', hE'] at hχ'
  rw [hE'] at hF_le
  omega

/-- `K_{3,3}` (`completeBipartite 3 3`) does not embed in the sphere (`E = 9 > 2 * 6 - 4 = 8`). -/
theorem not_k33_embedsIn_sphere : ¬ (completeBipartite 3 3).EmbedsIn 2 True := by
  rintro ⟨M, hM, hχ, _, φ, ψ, hφ_inj, hψ_inj, hψ_end⟩
  have hK33_simple : (completeBipartite 3 3).IsSimple := completeBipartite_isSimple 3 3
  have hK33_conn : (completeBipartite 3 3).IsConnectedSet {v | v < (completeBipartite 3 3).n} := by
    refine { nonempty := ⟨⟨0, by decide⟩⟩, preconnected := ?_ }
    have hto0 : ∀ a : {v | v < (completeBipartite 3 3).n},
        ((completeBipartite 3 3).adj.induce {v | v < (completeBipartite 3 3).n}).Reachable a ⟨0, by decide⟩ := by
      intro a
      by_cases ha : a.1 < 3
      · have h1 : ((completeBipartite 3 3).adj.induce {v | v < (completeBipartite 3 3).n}).Adj
            a ⟨3, by decide⟩ := completeBipartite_adj_lr ha (by decide : 0 < 3)
        have h2 : ((completeBipartite 3 3).adj.induce {v | v < (completeBipartite 3 3).n}).Adj
            ⟨3, by decide⟩ ⟨0, by decide⟩ := (completeBipartite_adj_lr (by decide : 0 < 3) (by decide : 0 < 3)).symm
        exact h1.reachable.trans h2.reachable
      · have ha6 : a.1 < 6 := a.2
        have ha3 : a.1 - 3 < 3 := by omega
        have heq : 3 + (a.1 - 3) = a.1 := by omega
        have h1 : ((completeBipartite 3 3).adj.induce {v | v < (completeBipartite 3 3).n}).Adj
            ⟨0, by decide⟩ a := by
          have := completeBipartite_adj_lr (a := 3) (b := 3) (i := 0) (j := a.1 - 3) (by decide) ha3
          rwa [heq] at this
        exact h1.reachable.symm
    intro a b; exact (hto0 a).trans (hto0 b).symm
  have hdeg2 : ∀ u < (completeBipartite 3 3).n, ∃ v₁ v₂, v₁ ≠ v₂ ∧
      (completeBipartite 3 3).adj.Adj u v₁ ∧ (completeBipartite 3 3).adj.Adj u v₂ := by
    intro u hu
    change u < 6 at hu
    match u with
    | 0 => exact ⟨3, 4, by decide,
        completeBipartite_adj_lr (a := 3) (b := 3) (i := 0) (j := 0) (by decide) (by decide),
        completeBipartite_adj_lr (a := 3) (b := 3) (i := 0) (j := 1) (by decide) (by decide)⟩
    | 1 => exact ⟨3, 4, by decide,
        completeBipartite_adj_lr (a := 3) (b := 3) (i := 1) (j := 0) (by decide) (by decide),
        completeBipartite_adj_lr (a := 3) (b := 3) (i := 1) (j := 1) (by decide) (by decide)⟩
    | 2 => exact ⟨3, 4, by decide,
        completeBipartite_adj_lr (a := 3) (b := 3) (i := 2) (j := 0) (by decide) (by decide),
        completeBipartite_adj_lr (a := 3) (b := 3) (i := 2) (j := 1) (by decide) (by decide)⟩
    | 3 => exact ⟨0, 1, by decide,
        (completeBipartite_adj_lr (a := 3) (b := 3) (i := 0) (j := 0) (by decide) (by decide)).symm,
        (completeBipartite_adj_lr (a := 3) (b := 3) (i := 1) (j := 0) (by decide) (by decide)).symm⟩
    | 4 => exact ⟨0, 1, by decide,
        (completeBipartite_adj_lr (a := 3) (b := 3) (i := 0) (j := 1) (by decide) (by decide)).symm,
        (completeBipartite_adj_lr (a := 3) (b := 3) (i := 1) (j := 1) (by decide) (by decide)).symm⟩
    | 5 => exact ⟨0, 1, by decide,
        (completeBipartite_adj_lr (a := 3) (b := 3) (i := 0) (j := 2) (by decide) (by decide)).symm,
        (completeBipartite_adj_lr (a := 3) (b := 3) (i := 1) (j := 2) (by decide) (by decide)).symm⟩
    | n + 6 => omega
  obtain ⟨M', hM', hχ', hV', hE', _, hfl4⟩ :=
    faceLength_ge_of_simple_minDeg2 hK33_simple hK33_conn (by decide) hdeg2 hM hχ φ ψ hφ_inj hψ_inj hψ_end
  have hbip : ∃ col : ℕ → Bool, ∀ e ∈ (completeBipartite 3 3).edges, col e.1 ≠ col e.2 := by
    refine ⟨fun v => decide (v < 3), fun e he => ?_⟩
    rw [mem_completeBipartite_edges_iff] at he
    simp [he.1, show ¬ e.2 < 3 by omega]
  have hF_le := sum_faceLength_eq_two_mul_edges hM' (hfl4 hbip)
  have hK33_n : (completeBipartite 3 3).n = 6 := rfl
  have hK33_m : (completeBipartite 3 3).m = 9 := by decide
  rw [hK33_n] at hV'; rw [hK33_m] at hE'
  unfold Map.eulerChar at hχ'
  rw [hV', hE'] at hχ'
  rw [hE'] at hF_le
  omega

/-- Every planar graph excludes `K_5` as a minor. -/
theorem not_k5_minor_of_planar {G : Graph} (hG : G.IsValid) (hplan : G.EmbedsIn 2 True) :
    ¬ (completeGraph 5).HasMinor G :=
  fun hmin => not_k5_embedsIn_sphere
    (embedsIn_sphere_of_hasMinor (completeGraph_isSimple 5).1 hG hmin hplan)

/-- Every planar graph excludes `K_{3,3}` as a minor. -/
theorem not_k33_minor_of_planar {G : Graph} (hG : G.IsValid) (hplan : G.EmbedsIn 2 True) :
    ¬ (completeBipartite 3 3).HasMinor G :=
  fun hmin => not_k33_embedsIn_sphere
    (embedsIn_sphere_of_hasMinor (completeBipartite_isSimple 3 3).1 hG hmin hplan)

/-! ## Outerplanar tree decomposition (bags of order ≤ 3, Lemma 9.2) -/

/-- Two edges `(u₁, v₁)` and `(u₂, v₂)` on a cyclic order `C` are *non-crossing* if no four
strictly increasing positions `i₁ < j₁ < i₂ < j₂` have an edge `(C[i₁], C[i₂])` and an edge
`(C[j₁], C[j₂])`. -/
@[expose] def NonCrossingOnCycle (C : List ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin C.length,
    i₁.1 < j₁.1 → j₁.1 < i₂.1 → i₂.1 < j₂.1 →
    (∃ e ∈ E, Joins e C[i₁] C[i₂]) → ¬ (∃ e ∈ E, Joins e C[j₁] C[j₂])

private theorem attachOne_isTreeDecompositionOnRaw'
    {V₁ V₂ : Finset ℕ} {E₁ E₂ : List (ℕ × ℕ)} {D₁ D₂ : TreeDecomp}
    (hD₁ : D₁.IsTreeDecompositionOnRaw V₁ E₁) (hD₂ : D₂.IsTreeDecompositionOnRaw V₂ E₂)
    (u : Fin D₁.k) (v : Fin D₂.k)
    (h1 : V₁ ∩ V₂ ⊆ D₁.bag u.1) (h2 : V₁ ∩ V₂ ⊆ D₂.bag v.1) :
    (TreeDecomp.attachOne D₁ D₂ u.1 v.1).IsTreeDecompositionOnRaw (V₁ ∪ V₂) (E₁ ++ E₂) := by
  let D := TreeDecomp.attachOne D₁ D₂ u.1 v.1
  refine ⟨TreeDecomp.attachOne_treeEdges_valid hD₁.1 hD₂.1 u v,
    TreeDecomp.attachOne_treeEdges_nodup hD₁.1 hD₂.1 hD₁.2.1 hD₂.2.1 u v,
    TreeDecomp.attachOne_isTree hD₁.1 hD₂.1 hD₁.2.2.1 hD₂.2.2.1 u v, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    by_cases ht : t.1 < D₁.k
    · rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 ht] at hx
      exact Finset.mem_union_left V₂ (hD₁.2.2.2.1 ⟨t.1, ht⟩ x hx)
    · have hge := Nat.le_of_not_lt ht
      rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge] at hx
      exact Finset.mem_union_right V₁ (hD₂.2.2.2.1 ⟨t.1 - D₁.k, TreeDecomp.attachOne_sub_lt t hge⟩ x hx)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨t, ht⟩ := hD₁.2.2.2.2.1 x hx1
      exact ⟨TreeDecomp.attachLeft D₁ D₂ u.1 v.1 t, by
        show x ∈ D.bag t.1; rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 t.2]; exact ht⟩
    · obtain ⟨t, ht⟩ := hD₂.2.2.2.2.1 x hx2
      exact ⟨TreeDecomp.attachRight D₁ D₂ u.1 v.1 t, by
        show x ∈ D.bag (t.1 + D₁.k); rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]; simpa using ht⟩
  · intro e he
    rcases List.mem_append.mp he with he1 | he2
    · obtain ⟨t, ht1, ht2⟩ := hD₁.2.2.2.2.2.1 e he1
      exact ⟨TreeDecomp.attachLeft D₁ D₂ u.1 v.1 t,
        by show e.1 ∈ D.bag t.1; rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 t.2]; exact ht1,
        by show e.2 ∈ D.bag t.1; rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 t.2]; exact ht2⟩
    · obtain ⟨t, ht1, ht2⟩ := hD₂.2.2.2.2.2.1 e he2
      exact ⟨TreeDecomp.attachRight D₁ D₂ u.1 v.1 t,
        by show e.1 ∈ D.bag (t.1 + D₁.k); rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]; simpa using ht1,
        by show e.2 ∈ D.bag (t.1 + D₁.k); rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]; simpa using ht2⟩
  · intro x hx
    let O := {t : Fin D.k | x ∈ D.bag t.1}
    let fL : (D₁.tree.induce {t : Fin D₁.k | x ∈ D₁.bag t.1}) →g (D.tree.induce O) :=
      ⟨fun z => ⟨TreeDecomp.attachLeft D₁ D₂ u.1 v.1 z.1, by
          show x ∈ D.bag z.1.1; rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 z.1.2]; exact z.2⟩,
       fun h => TreeDecomp.attachOne_adj_left h⟩
    let fR : (D₂.tree.induce {t : Fin D₂.k | x ∈ D₂.bag t.1}) →g (D.tree.induce O) :=
      ⟨fun z => ⟨TreeDecomp.attachRight D₁ D₂ u.1 v.1 z.1, by
          show x ∈ D.bag (z.1.1 + D₁.k)
          rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega), Nat.add_sub_cancel]; exact z.2⟩,
       fun h => TreeDecomp.attachOne_adj_right h⟩
    have hconn_to : ∀ (a b : O), (D.tree.induce O).Reachable a b := by
      intro a b
      by_cases ha : a.1.1 < D₁.k <;> by_cases hb : b.1.1 < D₁.k
      · have ha1 : x ∈ D₁.bag a.1.1 := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag a.1.1 := a.2
          rwa [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 ha] at h
        have hb1 : x ∈ D₁.bag b.1.1 := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag b.1.1 := b.2
          rwa [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hb] at h
        have hx1 : x ∈ V₁ := hD₁.2.2.2.1 ⟨a.1.1, ha⟩ x ha1
        obtain ⟨p⟩ := (hD₁.2.2.2.2.2.2 x hx1).preconnected ⟨⟨a.1.1, ha⟩, ha1⟩ ⟨⟨b.1.1, hb⟩, hb1⟩
        exact ⟨(p.map fL).copy (Subtype.ext (Fin.ext rfl)) (Subtype.ext (Fin.ext rfl))⟩
      · have ha1 : x ∈ D₁.bag a.1.1 := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag a.1.1 := a.2
          rwa [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 ha] at h
        have hge := Nat.le_of_not_lt hb
        have hb2 : x ∈ D₂.bag (b.1.1 - D₁.k) := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag b.1.1 := b.2
          rwa [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge] at h
        have hx1 : x ∈ V₁ := hD₁.2.2.2.1 ⟨a.1.1, ha⟩ x ha1
        have hx2 : x ∈ V₂ := hD₂.2.2.2.1 ⟨b.1.1 - D₁.k, TreeDecomp.attachOne_sub_lt b.1 hge⟩ x hb2
        have hxu : x ∈ D₁.bag u.1 := h1 (Finset.mem_inter.mpr ⟨hx1, hx2⟩)
        have hxv : x ∈ D₂.bag v.1 := h2 (Finset.mem_inter.mpr ⟨hx1, hx2⟩)
        obtain ⟨p1⟩ := (hD₁.2.2.2.2.2.2 x hx1).preconnected ⟨⟨a.1.1, ha⟩, ha1⟩ ⟨u, hxu⟩
        obtain ⟨p2⟩ := (hD₂.2.2.2.2.2.2 x hx2).preconnected ⟨v, hxv⟩ ⟨⟨b.1.1 - D₁.k, TreeDecomp.attachOne_sub_lt b.1 hge⟩, hb2⟩
        have hjoin : (D.tree.induce O).Adj (fL ⟨u, hxu⟩) (fR ⟨v, hxv⟩) := TreeDecomp.attachOne_adj_join u v
        have hr1 : (D.tree.induce O).Reachable a (fL ⟨u, hxu⟩) :=
          ⟨(p1.map fL).copy (Subtype.ext (Fin.ext rfl)) rfl⟩
        have hr2 : (D.tree.induce O).Reachable (fR ⟨v, hxv⟩) b :=
          ⟨(p2.map fR).copy rfl (Subtype.ext (Fin.ext (by show b.1.1 - D₁.k + D₁.k = b.1.1; omega)))⟩
        exact (hr1.trans hjoin.reachable).trans hr2
      · have hge := Nat.le_of_not_lt ha
        have ha2 : x ∈ D₂.bag (a.1.1 - D₁.k) := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag a.1.1 := a.2
          rwa [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge] at h
        have hb1 : x ∈ D₁.bag b.1.1 := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag b.1.1 := b.2
          rwa [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hb] at h
        have hx1 : x ∈ V₁ := hD₁.2.2.2.1 ⟨b.1.1, hb⟩ x hb1
        have hx2 : x ∈ V₂ := hD₂.2.2.2.1 ⟨a.1.1 - D₁.k, TreeDecomp.attachOne_sub_lt a.1 hge⟩ x ha2
        have hxu : x ∈ D₁.bag u.1 := h1 (Finset.mem_inter.mpr ⟨hx1, hx2⟩)
        have hxv : x ∈ D₂.bag v.1 := h2 (Finset.mem_inter.mpr ⟨hx1, hx2⟩)
        obtain ⟨p1⟩ := (hD₂.2.2.2.2.2.2 x hx2).preconnected ⟨⟨a.1.1 - D₁.k, TreeDecomp.attachOne_sub_lt a.1 hge⟩, ha2⟩ ⟨v, hxv⟩
        obtain ⟨p2⟩ := (hD₁.2.2.2.2.2.2 x hx1).preconnected ⟨u, hxu⟩ ⟨⟨b.1.1, hb⟩, hb1⟩
        have hjoin : (D.tree.induce O).Adj (fR ⟨v, hxv⟩) (fL ⟨u, hxu⟩) := (TreeDecomp.attachOne_adj_join u v).symm
        have hr1 : (D.tree.induce O).Reachable a (fR ⟨v, hxv⟩) :=
          ⟨(p1.map fR).copy (Subtype.ext (Fin.ext (by show a.1.1 - D₁.k + D₁.k = a.1.1; omega))) rfl⟩
        have hr2 : (D.tree.induce O).Reachable (fL ⟨u, hxu⟩) b :=
          ⟨(p2.map fL).copy rfl (Subtype.ext (Fin.ext rfl))⟩
        exact (hr1.trans hjoin.reachable).trans hr2
      · have hgea := Nat.le_of_not_lt ha
        have hgeb := Nat.le_of_not_lt hb
        have ha2 : x ∈ D₂.bag (a.1.1 - D₁.k) := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag a.1.1 := a.2
          rwa [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hgea] at h
        have hb2 : x ∈ D₂.bag (b.1.1 - D₁.k) := by
          have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag b.1.1 := b.2
          rwa [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hgeb] at h
        have hx2 : x ∈ V₂ := hD₂.2.2.2.1 ⟨a.1.1 - D₁.k, TreeDecomp.attachOne_sub_lt a.1 hgea⟩ x ha2
        obtain ⟨p⟩ := (hD₂.2.2.2.2.2.2 x hx2).preconnected
          ⟨⟨a.1.1 - D₁.k, TreeDecomp.attachOne_sub_lt a.1 hgea⟩, ha2⟩
          ⟨⟨b.1.1 - D₁.k, TreeDecomp.attachOne_sub_lt b.1 hgeb⟩, hb2⟩
        exact ⟨(p.map fR).copy
          (Subtype.ext (Fin.ext (by show a.1.1 - D₁.k + D₁.k = a.1.1; omega)))
          (Subtype.ext (Fin.ext (by show b.1.1 - D₁.k + D₁.k = b.1.1; omega)))⟩
    have hne : Nonempty O := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨t, ht⟩ := hD₁.2.2.2.2.1 x hx1
        exact ⟨fL ⟨t, ht⟩⟩
      · obtain ⟨t, ht⟩ := hD₂.2.2.2.2.1 x hx2
        exact ⟨fR ⟨t, ht⟩⟩
    exact { nonempty := hne, preconnected := hconn_to }

/-- **Outerplanar polygon triangulation tree decomposition** (Lemma 9.2):
Given a cyclic vertex list `C` (`3 ≤ C.length`, `C.Nodup`) and an edge list `E` on `C.toFinset`
whose chords are non-crossing on `C`, there is a tree decomposition `D` covering `C.toFinset`,
all edges in `E`, and all cycle edges of `C`, such that every bag of `D` has cardinality at most
`3`. -/
theorem outerplanar_treeDecomp_bag_le_three :
    ∀ (n : ℕ) (C : List ℕ) (E : List (ℕ × ℕ)),
      C.length = n → 3 ≤ n → C.Nodup →
      (∀ e ∈ E, e.1 ∈ C ∧ e.2 ∈ C) →
      NonCrossingOnCycle C E →
      ∃ D : TreeDecomp,
        D.IsTreeDecompositionOn C.toFinset (E ++ flaggedCycleEdges C) ∧
        ∀ t : Fin D.k, (D.bag t.1).card ≤ 3 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C E hlen hn hnd hE_in hnc
    by_cases h3 : n = 3
    · let D : TreeDecomp := ⟨[C], []⟩
      have hDk : D.k = 1 := rfl
      have hD_tree : D.tree.IsTree := by
        have : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
        have : Subsingleton (Fin D.k) := ⟨fun a b => Fin.ext (by have := a.2; have := b.2; omega)⟩
        exact SimpleGraph.IsTree.of_subsingleton
      refine ⟨D, ⟨⟨fun _ h => by simp [D] at h, by simp [D], hD_tree, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro t v hv
        have ht0 : t.1 = 0 := by have := t.2; omega
        simpa [D, TreeDecomp.bag, ht0] using hv
      · intro v hv
        exact ⟨⟨0, by omega⟩, by simpa [D, TreeDecomp.bag] using hv⟩
      · intro e he
        refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp only [D, TreeDecomp.bag, List.getD_cons_zero, List.mem_toFinset]
          rcases List.mem_append.mp he with he | he
          · exact (hE_in e he).1
          · rw [mem_flaggedCycleEdges_iff] at he; obtain ⟨i, rfl⟩ := he; exact List.getElem_mem i.2
        · simp only [D, TreeDecomp.bag, List.getD_cons_zero, List.mem_toFinset]
          rcases List.mem_append.mp he with he | he
          · exact (hE_in e he).2
          · rw [mem_flaggedCycleEdges_iff] at he; obtain ⟨i, rfl⟩ := he; exact List.getElem_mem _
      · intro v hv
        have : Nonempty {t : Fin D.k | v ∈ D.bag t.1} := ⟨⟨⟨0, by omega⟩, by simpa [D, TreeDecomp.bag] using hv⟩⟩
        refine { nonempty := this, preconnected := fun a b => ?_ }
        have ha : a.1.1 = 0 := by have := a.1.2; omega
        have hb : b.1.1 = 0 := by have := b.1.2; omega
        have : a = b := Subtype.ext (Fin.ext (ha.trans hb.symm))
        rw [this]
      · intro hemp; exfalso
        have hpos : 0 < C.toFinset.card := by rw [List.toFinset_card_of_nodup hnd, hlen]; omega
        rw [hemp] at hpos; simp at hpos
      · intro t
        have ht0 : t.1 = 0 := by have := t.2; omega
        simp only [D, TreeDecomp.bag, ht0, List.getD_cons_zero, List.toFinset_card_of_nodup hnd, hlen, h3]
        exact le_rfl
    · have hn4 : 4 ≤ n := by omega
      have hsplit_ex : ∃ a b : Fin C.length,
          a.1 + 2 ≤ b.1 ∧ b.1 + 2 ≤ a.1 + C.length ∧
          (∀ e ∈ E, ∀ p q : Fin C.length, Joins e C[p] C[q] →
            ((a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∧ (a.1 ≤ q.1 ∧ q.1 ≤ b.1)) ∨
            ((p.1 ≤ a.1 ∨ b.1 ≤ p.1) ∧ (q.1 ≤ a.1 ∨ b.1 ≤ q.1))) := by
        by_cases hch : ∃ a b : Fin C.length, a.1 + 2 ≤ b.1 ∧ b.1 + 2 ≤ a.1 + C.length ∧
            ∃ e ∈ E, Joins e C[a] C[b]
        · obtain ⟨a, b, hab1, hab2, ech, hech, hJch⟩ := hch
          refine ⟨a, b, hab1, hab2, fun e he p q hJ => ?_⟩
          by_contra hcross
          push Not at hcross
          have hopp : ((a.1 < p.1 ∧ p.1 < b.1) ∧ (q.1 < a.1 ∨ b.1 < q.1)) ∨
              ((a.1 < q.1 ∧ q.1 < b.1) ∧ (p.1 < a.1 ∨ b.1 < p.1)) := by omega
          rcases hopp with ⟨⟨hap, hpb⟩, hqa | hbq⟩ | ⟨⟨haq, hqb⟩, hpa | hbp⟩
          · exact hnc q a p b hqa hap hpb ⟨e, he, Or.symm hJ⟩ ⟨ech, hech, hJch⟩
          · exact hnc a p b q hap hpb hbq ⟨ech, hech, hJch⟩ ⟨e, he, hJ⟩
          · exact hnc p a q b hpa haq hqb ⟨e, he, hJ⟩ ⟨ech, hech, hJch⟩
          · exact hnc a q b p haq hqb hbp ⟨ech, hech, hJch⟩ ⟨e, he, Or.symm hJ⟩
        · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by dsimp; omega, by dsimp; omega, fun e he p q hJ => ?_⟩
          by_contra hnot
          dsimp only at hnot
          push Not at hnot
          have hp := p.2; have hq := q.2
          have hopp : (p.1 = 1 ∧ 3 ≤ q.1) ∨ (q.1 = 1 ∧ 3 ≤ p.1) := by omega
          rcases hopp with ⟨hp1, hq3⟩ | ⟨hq1, hp3⟩
          · exact hch ⟨p, q, by omega, by omega, e, he, hJ⟩
          · exact hch ⟨q, p, by omega, by omega, e, he, Or.symm hJ⟩
      obtain ⟨a, b, hab1, hab2, hside⟩ := hsplit_ex
      have ha_lt := a.2; have hb_lt := b.2
      let C₁ : List ℕ := (C.drop a.1).take (b.1 - a.1 + 1)
      let C₂ : List ℕ := C.drop b.1 ++ C.take (a.1 + 1)
      have hC₁_len : C₁.length = b.1 - a.1 + 1 := by simp [C₁]; omega
      have hC₂_len : C₂.length = C.length - b.1 + a.1 + 1 := by simp [C₂]; omega
      have hC₁_get : ∀ i : Fin C₁.length, C₁[i] = C[a.1 + i.1]'(by omega) := fun i => by
        simp [C₁]
      have hC₂_get : ∀ i : Fin C₂.length, C₂[i] =
          if hi : i.1 < C.length - b.1 then C[b.1 + i.1]'(by omega)
          else C[i.1 - (C.length - b.1)]'(by omega) := fun i => by
        have hi2 := i.2
        simp only [C₂, Fin.getElem_fin]
        split_ifs with hi
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp
      have hC₁_mem : ∀ v, v ∈ C₁ ↔ ∃ p : Fin C.length, a.1 ≤ p.1 ∧ p.1 ≤ b.1 ∧ C[p] = v := by
        intro v
        rw [List.mem_iff_getElem]
        constructor
        · rintro ⟨i, hi, rfl⟩
          refine ⟨⟨a.1 + i, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
          simpa [Fin.getElem_fin] using (hC₁_get ⟨i, hi⟩).symm
        · rintro ⟨p, hp1, hp2, rfl⟩
          refine ⟨p.1 - a.1, by omega, ?_⟩
          have := hC₁_get ⟨p.1 - a.1, by omega⟩
          simpa [Fin.getElem_fin, Nat.add_sub_cancel' hp1] using this
      have hC₂_mem : ∀ v, v ∈ C₂ ↔ ∃ p : Fin C.length, (p.1 ≤ a.1 ∨ b.1 ≤ p.1) ∧ C[p] = v := by
        intro v
        rw [List.mem_iff_getElem]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hg := hC₂_get ⟨i, hi⟩
          split_ifs at hg with hlt
          · dsimp only at hlt
            exact ⟨⟨b.1 + i, by omega⟩, Or.inr (by dsimp; omega), by simpa [Fin.getElem_fin] using hg.symm⟩
          · dsimp only at hlt
            exact ⟨⟨i - (C.length - b.1), by omega⟩, Or.inl (by dsimp; omega), by simpa [Fin.getElem_fin] using hg.symm⟩
        · rintro ⟨p, hp, rfl⟩
          have hp_lt := p.2
          rcases hp with hpa | hbp
          · refine ⟨C.length - b.1 + p.1, by omega, ?_⟩
            have hg := hC₂_get ⟨C.length - b.1 + p.1, by omega⟩
            have hnot : ¬ (C.length - b.1 + p.1 < C.length - b.1) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hg
            simpa [Fin.getElem_fin] using hg
          · refine ⟨p.1 - b.1, by omega, ?_⟩
            have hg := hC₂_get ⟨p.1 - b.1, by omega⟩
            have hlt : p.1 - b.1 < C.length - b.1 := by omega
            simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel' hbp] at hg
            simpa [Fin.getElem_fin] using hg
      have hC₁_nd : C₁.Nodup := (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
      have hC₂_nd : C₂.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd.sublist (List.drop_sublist _ _), hnd.sublist (List.take_sublist _ _), fun x hx y hy hEq => ?_⟩
        subst hEq
        obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hy
        simp only [List.length_drop, List.getElem_drop] at hi hix
        simp only [List.length_take, List.getElem_take] at hj hjx
        have hlt_j : j < C.length := by omega
        have hij := (List.Nodup.getElem_inj_iff hnd).mp (hix.trans hjx.symm)
        omega
      let E₁ := E.filter fun e => decide (e.1 ∈ C₁ ∧ e.2 ∈ C₁)
      let E₂ := E.filter fun e => decide (e.1 ∈ C₂ ∧ e.2 ∈ C₂)
      have hnc₁ : NonCrossingOnCycle C₁ E₁ := by
        intro i₁ j₁ i₂ j₂ h1 h2 h3 ⟨e, he, hJ₁⟩ ⟨e', he', hJ₂⟩
        simp only [E₁, List.mem_filter, decide_eq_true_eq] at he he'
        rw [hC₁_get i₁, hC₁_get i₂] at hJ₁
        rw [hC₁_get j₁, hC₁_get j₂] at hJ₂
        exact hnc ⟨a.1 + i₁.1, by have := i₁.2; omega⟩ ⟨a.1 + j₁.1, by have := j₁.2; omega⟩
          ⟨a.1 + i₂.1, by have := i₂.2; omega⟩ ⟨a.1 + j₂.1, by have := j₂.2; omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) ⟨e, he.1, hJ₁⟩ ⟨e', he'.1, hJ₂⟩
      have hnc₂ : NonCrossingOnCycle C₂ E₂ := by
        intro i₁ j₁ i₂ j₂ h1 h2 h3 ⟨e, he, hJ₁⟩ ⟨e', he', hJ₂⟩
        simp only [E₂, List.mem_filter, decide_eq_true_eq] at he he'
        let φ (i : Fin C₂.length) : Fin C.length :=
          if hi : i.1 < C.length - b.1 then ⟨b.1 + i.1, by omega⟩ else ⟨i.1 - (C.length - b.1), by have := i.2; omega⟩
        have hφ_eq : ∀ i : Fin C₂.length, C₂[i] = C[φ i] := fun i => by
          rw [hC₂_get i]; unfold φ; split_ifs <;> rfl
        rw [hφ_eq i₁, hφ_eq i₂] at hJ₁; rw [hφ_eq j₁, hφ_eq j₂] at hJ₂
        by_cases hi₁ : i₁.1 < C.length - b.1 <;> by_cases hj₁ : j₁.1 < C.length - b.1 <;>
          by_cases hi₂ : i₂.1 < C.length - b.1 <;> by_cases hj₂ : j₂.1 < C.length - b.1
        · exact hnc (φ i₁) (φ j₁) (φ i₂) (φ j₂) (by simp [φ, hi₁, hj₁]; omega) (by simp [φ, hj₁, hi₂]; omega)
            (by simp [φ, hi₂, hj₂]; omega) ⟨e, he.1, hJ₁⟩ ⟨e', he'.1, hJ₂⟩
        · exact hnc (φ j₂) (φ i₁) (φ j₁) (φ i₂) (by simp [φ, hj₂, hi₁]; have := j₂.2; omega) (by simp [φ, hi₁, hj₁]; omega)
            (by simp [φ, hj₁, hi₂]; omega) ⟨e', he'.1, Or.symm hJ₂⟩ ⟨e, he.1, hJ₁⟩
        · omega
        · exact hnc (φ i₂) (φ j₂) (φ i₁) (φ j₁) (by simp [φ, hi₂, hj₂]; omega) (by simp [φ, hj₂, hi₁]; have := j₂.2; omega)
            (by simp [φ, hi₁, hj₁]; omega) ⟨e, he.1, Or.symm hJ₁⟩ ⟨e', he'.1, Or.symm hJ₂⟩
        · omega
        · omega
        · omega
        · exact hnc (φ j₁) (φ i₂) (φ j₂) (φ i₁) (by simp [φ, hj₁, hi₂]; omega) (by simp [φ, hi₂, hj₂]; omega)
            (by simp [φ, hj₂, hi₁]; have := j₂.2; omega) ⟨e', he'.1, hJ₂⟩ ⟨e, he.1, Or.symm hJ₁⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact hnc (φ i₁) (φ j₁) (φ i₂) (φ j₂) (by simp [φ, hi₁, hj₁]; omega) (by simp [φ, hj₁, hi₂]; omega)
            (by simp [φ, hi₂, hj₂]; omega) ⟨e, he.1, hJ₁⟩ ⟨e', he'.1, hJ₂⟩
      obtain ⟨D₁, hD₁, hbag₁⟩ := ih C₁.length (by omega) C₁ E₁ rfl (by omega) hC₁_nd
        (fun e he => by simp [E₁] at he; exact he.2) hnc₁
      obtain ⟨D₂, hD₂, hbag₂⟩ := ih C₂.length (by omega) C₂ E₂ rfl (by omega) hC₂_nd
        (fun e he => by simp [E₂] at he; exact he.2) hnc₂
      have hch_in_1 : (C[b], C[a]) ∈ flaggedCycleEdges C₁ := by
        rw [mem_flaggedCycleEdges_iff]
        refine ⟨⟨C₁.length - 1, by omega⟩, ?_⟩
        have hlast : C₁[C₁.length - 1]'(by omega) = C[b] := by
          have := hC₁_get ⟨C₁.length - 1, by omega⟩
          simpa [Fin.getElem_fin, show a.1 + (C₁.length - 1) = b.1 by omega] using this
        have hzero : C₁[(C₁.length - 1 + 1) % C₁.length]'(Nat.mod_lt _ (by omega)) = C[a] := by
          have h0 : (C₁.length - 1 + 1) % C₁.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [h0]
          have := hC₁_get ⟨0, by omega⟩
          simpa [Fin.getElem_fin] using this
        exact Prod.ext hlast.symm hzero.symm
      have hch_in_2 : (C[a], C[b]) ∈ flaggedCycleEdges C₂ := by
        rw [mem_flaggedCycleEdges_iff]
        refine ⟨⟨C₂.length - 1, by omega⟩, ?_⟩
        have hlast : C₂[C₂.length - 1]'(by omega) = C[a] := by
          have hg := hC₂_get ⟨C₂.length - 1, by omega⟩
          have hnot : ¬ (C₂.length - 1 < C.length - b.1) := by omega
          simp only [hnot, ↓reduceDIte] at hg
          simpa [Fin.getElem_fin, show C₂.length - 1 - (C.length - b.1) = a.1 by omega] using hg
        have hzero : C₂[(C₂.length - 1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) = C[b] := by
          have h0 : (C₂.length - 1 + 1) % C₂.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [h0]
          have hg := hC₂_get ⟨0, by omega⟩
          have hlt : 0 < C.length - b.1 := by omega
          simp only [hlt, ↓reduceDIte, Nat.add_zero] at hg
          simpa [Fin.getElem_fin] using hg
        exact Prod.ext hlast.symm hzero.symm
      obtain ⟨t₁, ht₁b, ht₁a⟩ := hD₁.1.2.2.2.2.2.1 (C[b], C[a]) (List.mem_append_right _ hch_in_1)
      obtain ⟨t₂, ht₂a, ht₂b⟩ := hD₂.1.2.2.2.2.2.1 (C[a], C[b]) (List.mem_append_right _ hch_in_2)
      have hinter : C₁.toFinset ∩ C₂.toFinset = {C[a], C[b]} := by
        ext v
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
          hC₁_mem, hC₂_mem]
        constructor
        · rintro ⟨⟨p₁, hp₁a, hp₁b, rfl⟩, ⟨p₂, hp₂, hEq⟩⟩
          have hp_eq : p₁ = p₂ := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq.symm)
          subst hp_eq
          rcases hp₂ with hpa | hbp
          · left; congr 1; exact Fin.ext (by omega)
          · right; congr 1; exact Fin.ext (by omega)
        · rintro (rfl | rfl)
          · exact ⟨⟨a, le_rfl, by omega, rfl⟩, ⟨a, Or.inl le_rfl, rfl⟩⟩
          · exact ⟨⟨b, by omega, le_rfl, rfl⟩, ⟨b, Or.inr le_rfl, rfl⟩⟩
      have hunion : C₁.toFinset ∪ C₂.toFinset = C.toFinset := by
        ext v
        simp only [Finset.mem_union, List.mem_toFinset, hC₁_mem, hC₂_mem, List.mem_iff_getElem]
        constructor
        · rintro (⟨p, _, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact ⟨p.1, p.2, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          by_cases h1 : a.1 ≤ i ∧ i ≤ b.1
          · exact Or.inl ⟨⟨i, hi⟩, h1.1, h1.2, rfl⟩
          · exact Or.inr ⟨⟨i, hi⟩, by dsimp; omega, rfl⟩
      have hglue := attachOne_isTreeDecompositionOnRaw' hD₁.1 hD₂.1 t₁ t₂
        (by rw [hinter]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
        (by rw [hinter]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
      refine ⟨TreeDecomp.attachOne D₁ D₂ t₁.1 t₂.1, ⟨?_, ?_⟩, ?_⟩
      · refine ⟨hglue.1, hglue.2.1, hglue.2.2.1, ?_, ?_, ?_, ?_⟩
        · intro t v hv; rw [← hunion]; exact hglue.2.2.2.1 t v hv
        · intro v hv; rw [← hunion] at hv; exact hglue.2.2.2.2.1 v hv
        · intro e he
          have he_sub : e ∈ (E₁ ++ flaggedCycleEdges C₁) ++ (E₂ ++ flaggedCycleEdges C₂) := by
            rcases List.mem_append.mp he with heE | heC
            · obtain ⟨he1, he2⟩ := hE_in e heE
              obtain ⟨p, hp, hp_eq⟩ := List.mem_iff_getElem.mp he1
              obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp he2
              rcases hside e heE ⟨p, hp⟩ ⟨q, hq⟩ (Or.inl ⟨hp_eq.symm, hq_eq.symm⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr
                  ⟨heE, decide_eq_true ⟨(hC₁_mem _).mpr ⟨⟨p, hp⟩, h1.1, h1.2, hp_eq⟩,
                    (hC₁_mem _).mpr ⟨⟨q, hq⟩, h2.1, h2.2, hq_eq⟩⟩⟩))
              · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.mpr
                  ⟨heE, decide_eq_true ⟨(hC₂_mem _).mpr ⟨⟨p, hp⟩, h1, hp_eq⟩,
                    (hC₂_mem _).mpr ⟨⟨q, hq⟩, h2, hq_eq⟩⟩⟩))
            · rw [mem_flaggedCycleEdges_iff] at heC
              obtain ⟨i, rfl⟩ := heC
              by_cases hi1 : a.1 ≤ i.1 ∧ i.1 < b.1
              · refine List.mem_append_left _ (List.mem_append_right _ (mem_flaggedCycleEdges_iff.mpr ?_))
                refine ⟨⟨i.1 - a.1, by omega⟩, ?_⟩
                have hg1 := hC₁_get ⟨i.1 - a.1, by omega⟩
                have hg2 := hC₁_get ⟨(i.1 - a.1 + 1) % C₁.length, Nat.mod_lt _ (by omega)⟩
                have hmod1 : (i.1 - a.1 + 1) % C₁.length = i.1 - a.1 + 1 := Nat.mod_eq_of_lt (by omega)
                have hmod2 : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hmod1] at hg2
                exact Prod.ext (by simpa [Fin.getElem_fin, Nat.add_sub_cancel' hi1.1] using hg1.symm)
                  (by simp only [hmod1, hmod2]; simpa [Fin.getElem_fin, show a.1 + (i.1 - a.1 + 1) = i.1 + 1 by omega] using hg2.symm)
              · refine List.mem_append_right _ (List.mem_append_right _ (mem_flaggedCycleEdges_iff.mpr ?_))
                by_cases hbi : b.1 ≤ i.1
                · refine ⟨⟨i.1 - b.1, by omega⟩, ?_⟩
                  have hg1 := hC₂_get ⟨i.1 - b.1, by omega⟩
                  have hg2 := hC₂_get ⟨(i.1 - b.1 + 1) % C₂.length, Nat.mod_lt _ (by omega)⟩
                  have hlt1 : i.1 - b.1 < C.length - b.1 := by omega
                  simp only [hlt1, ↓reduceDIte, Nat.add_sub_cancel' hbi] at hg1
                  have hmod1 : (i.1 - b.1 + 1) % C₂.length = i.1 - b.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  simp only [hmod1] at hg2
                  by_cases hlast : i.1 + 1 < C.length
                  · have hlt2 : i.1 - b.1 + 1 < C.length - b.1 := by omega
                    have hmod2 : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
                    simp only [hlt2, ↓reduceDIte] at hg2
                    exact Prod.ext (by simpa [Fin.getElem_fin] using hg1.symm)
                      (by simp only [hmod1, hmod2]; simpa [Fin.getElem_fin, show b.1 + (i.1 - b.1 + 1) = i.1 + 1 by omega] using hg2.symm)
                  · have hnot2 : ¬ (i.1 - b.1 + 1 < C.length - b.1) := by omega
                    have hmod2 : (i.1 + 1) % C.length = 0 := by
                      have : i.1 + 1 = C.length := by omega
                      rw [this, Nat.mod_self]
                    simp only [hnot2, ↓reduceDIte] at hg2
                    exact Prod.ext (by simpa [Fin.getElem_fin] using hg1.symm)
                      (by simp only [hmod1, hmod2]; simpa [Fin.getElem_fin, show i.1 - b.1 + 1 - (C.length - b.1) = 0 by omega] using hg2.symm)
                · refine ⟨⟨C.length - b.1 + i.1, by omega⟩, ?_⟩
                  have hg1 := hC₂_get ⟨C.length - b.1 + i.1, by omega⟩
                  have hg2 := hC₂_get ⟨(C.length - b.1 + i.1 + 1) % C₂.length, Nat.mod_lt _ (by omega)⟩
                  have hnot1 : ¬ (C.length - b.1 + i.1 < C.length - b.1) := by omega
                  simp only [hnot1, ↓reduceDIte, Nat.add_sub_cancel_left] at hg1
                  have hmod1 : (C.length - b.1 + i.1 + 1) % C₂.length = C.length - b.1 + i.1 + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hnot2 : ¬ (C.length - b.1 + i.1 + 1 < C.length - b.1) := by omega
                  have hmod2 : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  simp only [hmod1, hnot2, ↓reduceDIte] at hg2
                  exact Prod.ext (by simpa [Fin.getElem_fin] using hg1.symm)
                    (by simp only [hmod1, hmod2]; simpa [Fin.getElem_fin, show C.length - b.1 + i.1 + 1 - (C.length - b.1) = i.1 + 1 by omega] using hg2.symm)
          exact hglue.2.2.2.2.2.1 e he_sub
        · intro v hv; rw [← hunion] at hv; exact hglue.2.2.2.2.2.2 v hv
      · intro hemp; exfalso
        have hpos : 0 < C.toFinset.card := by rw [List.toFinset_card_of_nodup hnd, hlen]; omega
        rw [hemp] at hpos; simp at hpos
      · intro t
        by_cases ht : t.1 < D₁.k
        · rw [TreeDecomp.attachOne_bag_left D₁ D₂ t₁.1 t₂.1 ht]; exact hbag₁ ⟨t.1, ht⟩
        · have ht2 : t.1 - D₁.k < D₂.k := TreeDecomp.attachOne_sub_lt t (Nat.le_of_not_lt ht)
          rw [TreeDecomp.attachOne_bag_right D₁ D₂ t₁.1 t₂.1 (Nat.le_of_not_lt ht)]
          exact hbag₂ ⟨t.1 - D₁.k, ht2⟩

end

end MinorDecomp
