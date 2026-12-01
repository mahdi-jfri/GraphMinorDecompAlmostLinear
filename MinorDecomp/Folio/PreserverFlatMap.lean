module

public import MinorDecomp.Grid.WallFlat
public import MinorDecomp.Society.Stars
public import MinorDecomp.Society.LinkedBag
public import MinorDecomp.Flpsz.Workspace
import MinorDecomp.Maps.Faces
import MinorDecomp.Society.Peel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Plane-graph, cycle-peeling, and wall-grid helpers for the flat-wall bound

This file provides three clean geometric/combinatorial building blocks on top of
`ExteriorDiskDrawing` (`MinorDecomp/Society/Stars.lean`), `NodeMap.peelToConnectedSubgraph`
(`MinorDecomp/Society/Peel.lean`), and `GridPartition` (`MinorDecomp/Flpsz/Workspace.lean`):

* `ExteriorDiskDrawing.toPlaneGraph`: turns an `ExteriorDiskDrawing H B Ω B H none` into a
  `PlaneGraph` on vertex set `B` with adjacency `H`, outer face `Ω`, and finite triangular faces
  for every off-`Ω` triangle of `H` (via `claim_8_A_triple_faces`).
* `PlaneGraph.restrictToCycle_triangles`: peels a `PlaneGraph` `Γ` down to the closed inner face of
  a real cycle `C`, preserving `BoundsOuterFace`, all interior vertices/edges, and every finite
  triangular face touching `InStrictInner C`.
* `gridPartition_absorb_remaining`: extends any pairwise-disjoint connected grid of nonempty cells
  in a `PlaneGraph` to a full `GridPartition` by flood-filling all remaining vertices.
* `gridPartition_of_wall_linkedBag`: partitions the `4`-linked bag `B` of a `(2M) × (2M)` wall
  compass into an `M × M` `GridPartition` of the torso `PlaneGraph` keeping all of
  `W.perimeterVerts ∩ B` inside the outermost cycle of cells.
-/

namespace MinorDecomp

/-! ## Section 1: `ExteriorDiskDrawing` → `PlaneGraph` -/

section ExtDiskToPlane

open Classical

/-- On a face of length `3`, `AppearsAround f [a, c, b]` implies `AppearsAround f [a, b, c]`. -/
private lemma appearsAround_triple_swap {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    {a b c : ℕ} (ha : M.AppearsAround f [a, c, b]) : M.AppearsAround f [a, b, c] := by
  have hrev : M.AppearsAround f [b, c, a] := by
    have := hM.appearsAround_reverse_iff.mpr ha
    simpa using this
  have hrot := NodeMap.appearsAround_rotate hM.1 2 hrev
  simpa using hrot

/-- Helper: in `ExteriorDiskDrawing`, the label of `t0 (faceStep^[i] f_out)` is `Ω[(i + 1) % Ω.length]`. -/
private lemma extDisk_lab_t0_rim {H : SimpleGraph ℕ} {B : Finset ℕ} {Ω : List ℕ}
    (D : ExteriorDiskDrawing H B Ω B H none) (k : ℕ) :
    D.map.lab (D.map.t0 (D.map.faceStep^[k] D.f_out)) =
      some (Ω[(k + 1) % Ω.length]'(Nat.mod_lt _ (by have := D.hΩ_len; omega))) := by
  have hstep1 : D.map.faceStep (D.map.faceStep^[k] D.f_out) = D.map.faceStep^[k + 1] D.f_out :=
    (Function.iterate_succ_apply' D.map.faceStep k D.f_out).symm
  have hmod1 : D.map.faceStep^[k + 1] D.f_out = D.map.faceStep^[(k + 1) % Ω.length] D.f_out := by
    rw [← D.f_out_len]
    exact (D.map.faceStep_iterate_mod_faceLength D.f_out (k + 1)).symm
  have hlab_step : D.map.lab (D.map.t0 (D.map.faceStep^[k] D.f_out)) =
      D.map.lab (D.map.faceStep (D.map.faceStep^[k] D.f_out)) :=
    (D.isValid.2.1 (D.map.t0 (D.map.faceStep^[k] D.f_out))).1.symm
  rw [hlab_step, hstep1, hmod1]
  exact D.f_out_lab ⟨(k + 1) % Ω.length, Nat.mod_lt _ (by have := D.hΩ_len; omega)⟩

public section

/-- Convert an `ExteriorDiskDrawing H B Ω B H none` (with no vortex) into a `PlaneGraph` whose
vertices are `B`, whose real edges are the non-rim edges (realizing `H`), and whose outer face is
`D.f_out` (with boundary vertices `Ω`). -/
noncomputable def ExteriorDiskDrawing.toPlaneGraph {H : SimpleGraph ℕ} {B : Finset ℕ} {Ω : List ℕ}
    (D : ExteriorDiskDrawing H B Ω B H none) : PlaneGraph :=
  let isRim : Fin D.map.F → Prop :=
    fun z => ∃ i : Fin Ω.length, D.map.SameEdge z (D.map.faceStep^[i.1] D.f_out)
  let bmap : BaseMap :=
    { toNodeMap := D.map
      real := fun z => decide (¬ isRim z) }
  have hrim_se : ∀ a b, D.map.SameEdge a b → (isRim a ↔ isRim b) := fun a b hab =>
    ⟨fun ⟨i, hi⟩ => ⟨i, hab.symm.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, hab.trans hi⟩⟩
  have hbmap_valid : bmap.IsValid := by
    refine ⟨D.isValid, fun z => ⟨?_, ?_⟩, fun z hz => ?_, fun x y hx hy hpair => ?_⟩
    · simp only [bmap, decide_eq_decide]
      exact not_congr (hrim_se (D.map.t0 z) z (D.map.sameEdge_t0 z).symm)
    · simp only [bmap, decide_eq_decide]
      exact not_congr (hrim_se (D.map.t2 z) z (D.map.sameEdge_t2 z).symm)
    · have hnr : ∀ i : Fin Ω.length, ¬ D.map.SameEdge z (D.map.faceStep^[i.1] D.f_out) := by
        intro i hi
        have : ¬ isRim z := decide_eq_true_eq.mp hz
        exact this ⟨i, hi⟩
      obtain ⟨u, v, hu, hv, hadj⟩ := D.nonRim_simple z hnr (fun _ _ h => by cases h)
      refine ⟨by simp [bmap, hu], by simp [bmap, hv], ?_⟩
      simp only [bmap, hu, hv, ne_eq, Option.some.injEq]
      exact hadj.ne
    · have hnr_x : ∀ i : Fin Ω.length, ¬ D.map.SameEdge x (D.map.faceStep^[i.1] D.f_out) := by
        intro i hi; exact (decide_eq_true_eq.mp hx) ⟨i, hi⟩
      have hnr_y : ∀ i : Fin Ω.length, ¬ D.map.SameEdge y (D.map.faceStep^[i.1] D.f_out) := by
        intro i hi; exact (decide_eq_true_eq.mp hy) ⟨i, hi⟩
      obtain ⟨u₁, v₁, hu₁, hv₁, _⟩ := D.nonRim_simple x hnr_x (fun _ _ h => by cases h)
      obtain ⟨u₂, v₂, hu₂, hv₂, _⟩ := D.nonRim_simple y hnr_y (fun _ _ h => by cases h)
      change s(D.map.lab x, D.map.lab (D.map.t0 x)) = s(D.map.lab y, D.map.lab (D.map.t0 y)) at hpair
      rw [hu₁, hv₁, hu₂, hv₂, Sym2.eq_iff] at hpair
      apply D.nonRim_unique x y hnr_x (fun _ _ h => by cases h) hnr_y (fun _ _ h => by cases h) u₁ v₁ hu₁ hv₁
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hu₂.trans (congrArg some (Option.some.inj h1).symm),
          hv₂.trans (congrArg some (Option.some.inj h2).symm)⟩
      · exact Or.inr ⟨hu₂.trans (congrArg some (Option.some.inj h2).symm),
          hv₂.trans (congrArg some (Option.some.inj h1).symm)⟩
  { map := bmap
    outerFace := D.f_out
    map_valid := hbmap_valid
    map_sphere := D.eulerChar }

theorem ExteriorDiskDrawing.toPlaneGraph_verts {H : SimpleGraph ℕ} {B : Finset ℕ} {Ω : List ℕ}
    (D : ExteriorDiskDrawing H B Ω B H none) :
    D.toPlaneGraph.verts = B := by
  ext v
  rw [PlaneGraph.mem_verts_iff]
  exact D.isNode_iff v

theorem ExteriorDiskDrawing.toPlaneGraph_adj {H : SimpleGraph ℕ} {B : Finset ℕ} {Ω : List ℕ}
    (D : ExteriorDiskDrawing H B Ω B H none) :
    D.toPlaneGraph.adj = H := by
  ext u v
  constructor
  · rintro ⟨z, hz, hu, hv⟩
    have hnr : ∀ i : Fin Ω.length, ¬ D.map.SameEdge z (D.map.faceStep^[i.1] D.f_out) := by
      intro i hi; exact (decide_eq_true_eq.mp hz) ⟨i, hi⟩
    obtain ⟨u', v', hu', hv', hadj⟩ := D.nonRim_simple z hnr (fun _ _ h => by cases h)
    have h1 : u = u' := Option.some.inj (hu.symm.trans hu')
    have h2 : v = v' := Option.some.inj (hv.symm.trans hv')
    rwa [h1, h2]
  · intro hadj
    obtain ⟨z, hu, hv, hnr, _⟩ := D.extEdge u v hadj
    refine ⟨z, ?_, hu, hv⟩
    change decide (¬ ∃ i : Fin Ω.length, D.map.SameEdge z (D.map.faceStep^[i.1] D.f_out)) = true
    rw [decide_eq_true_eq]
    rintro ⟨i, hi⟩
    exact hnr i hi

theorem ExteriorDiskDrawing.toPlaneGraph_onOuterFace {H : SimpleGraph ℕ} {B : Finset ℕ} {Ω : List ℕ}
    (D : ExteriorDiskDrawing H B Ω B H none) (v : ℕ) :
    D.toPlaneGraph.OnOuterFace v ↔ v ∈ Ω := by
  constructor
  · rintro ⟨x, hsf, hlab⟩
    change D.map.SameFace D.f_out x at hsf
    change D.map.lab x = some v at hlab
    have hM := D.isValid.1
    rcases (Map.IsClosed.sameFace_iff_orbits hM).mp hsf with ⟨k, rfl⟩ | ⟨k, hk⟩
    · have hmod : D.map.faceStep^[k] D.f_out = D.map.faceStep^[k % Ω.length] D.f_out := by
        rw [← D.f_out_len]; exact (D.map.faceStep_iterate_mod_faceLength D.f_out k).symm
      have hk_mod : k % Ω.length < Ω.length := Nat.mod_lt _ (by have := D.hΩ_len; omega)
      rw [hmod] at hlab
      have hv_eq : Ω[k % Ω.length] = v := Option.some.inj ((D.f_out_lab ⟨k % Ω.length, hk_mod⟩).symm.trans hlab)
      rw [← hv_eq]; exact List.getElem_mem hk_mod
    · have hconj : ∀ (n : ℕ) (y : Fin D.map.F),
          D.map.faceStep^[n] (D.map.t0 (D.map.faceStep^[n] y)) = D.map.t0 y := by
        intro n
        induction n with
        | zero => intro y; rfl
        | succ n ih =>
          intro y
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
          have hstep : D.map.faceStep (D.map.t0 (D.map.faceStep (D.map.faceStep^[n] y))) =
              D.map.t0 (D.map.faceStep^[n] y) := by
            simp only [Map.faceStep, hM.t0_t0, hM.t1_t1]
          rw [hstep, ih y]
      have hmul : D.map.faceStep^[k * Ω.length] D.f_out = D.f_out := by
        have hlen := D.f_out_len
        rw [mul_comm, Function.iterate_mul]
        have hfix : D.map.faceStep^[Ω.length] D.f_out = D.f_out := by
          rw [← hlen]; exact D.map.faceStep_iterate_faceLength D.f_out
        exact Function.IsFixedPt.iterate hfix k
      have hk_le : k ≤ k * Ω.length := Nat.le_mul_of_pos_right k (by have := D.hΩ_len; omega)
      have hx_eq : x = D.map.t0 (D.map.faceStep^[k * Ω.length - k] D.f_out) := by
        have hstep : D.map.faceStep^[k * Ω.length] D.f_out =
            D.map.faceStep^[k] (D.map.faceStep^[k * Ω.length - k] D.f_out) := by
          rw [← Function.iterate_add_apply, show k + (k * Ω.length - k) = k * Ω.length by omega]
        rw [← hk]
        conv_lhs => rw [← hmul, hstep]
        exact hconj k (D.map.faceStep^[k * Ω.length - k] D.f_out)
      rw [hx_eq, extDisk_lab_t0_rim D (k * Ω.length - k)] at hlab
      have hv_eq : Ω[(k * Ω.length - k + 1) % Ω.length]'(Nat.mod_lt _ (by have := D.hΩ_len; omega)) = v :=
        Option.some.inj hlab
      rw [← hv_eq]; exact List.getElem_mem _
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨D.map.faceStep^[i] D.f_out, D.map.sameFace_faceStep_iterate D.f_out i,
      D.f_out_lab ⟨i, hi⟩⟩

/-- Every triangle `{a, b, c} ⊆ B \ Ω` in `H` bounds a finite triangular face of `D.toPlaneGraph`
(via `claim_8_A_triple_faces`). -/
theorem ExteriorDiskDrawing.toPlaneGraph_hasFiniteTriangleFace
    {H : SimpleGraph ℕ} {B : Finset ℕ} {Ω : List ℕ}
    (D : ExteriorDiskDrawing H B Ω B H none)
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U Ω.toFinset →
      4 ≤ (simpleNbrs H B U).card)
    {a b c : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (haΩ : a ∉ Ω) (hbΩ : b ∉ Ω) (hcΩ : c ∉ Ω)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    D.toPlaneGraph.HasFiniteTriangleFace a b c := by
  obtain ⟨f_T, hlen, hnot_out, _, hlabs, happ⟩ :=
    claim_8_A_triple_faces D h4 ha hb hc hab hbc hca
  have happ_abc : D.map.AppearsAround f_T [a, b, c] := by
    rcases happ with h1 | h2
    · exact h1
    · exact appearsAround_triple_swap D.isValid h2
  refine ⟨f_T, fun h => hnot_out h.symm, hlen, happ_abc, fun z hsf => ?_⟩
  change decide (¬ ∃ i : Fin Ω.length, D.map.SameEdge z (D.map.faceStep^[i.1] D.f_out)) = true
  rw [decide_eq_true_eq]
  rintro ⟨i, hse⟩
  have hlab_z := hlabs z hsf
  have hrim_lab : ∀ w, D.map.SameEdge w (D.map.faceStep^[i.1] D.f_out) →
      ∃ u ∈ Ω, D.map.lab w = some u := by
    intro w hse_w
    rcases (D.map.toMap.sameEdge_iff D.isValid.1).mp hse_w.symm with rfl | rfl | rfl | rfl
    · exact ⟨Ω[i.1]'i.2, List.getElem_mem i.2, D.f_out_lab i⟩
    · exact ⟨Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by have := D.hΩ_len; omega)),
        List.getElem_mem _, extDisk_lab_t0_rim D i.1⟩
    · exact ⟨Ω[i.1]'i.2, List.getElem_mem i.2, (D.isValid.2.1 _).2.trans (D.f_out_lab i)⟩
    · rw [D.isValid.1.t0_t2]
      exact ⟨Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by have := D.hΩ_len; omega)),
        List.getElem_mem _, (D.isValid.2.1 _).2.trans (extDisk_lab_t0_rim D i.1)⟩
  obtain ⟨u, huΩ, hlu⟩ := hrim_lab z hse
  rcases hlab_z with h | h | h
  · exact haΩ ((Option.some.inj (h.symm.trans hlu)) ▸ huΩ)
  · exact hbΩ ((Option.some.inj (h.symm.trans hlu)) ▸ huΩ)
  · exact hcΩ ((Option.some.inj (h.symm.trans hlu)) ▸ huΩ)

end

end ExtDiskToPlane

/-! ## Section 2: Peeling a `PlaneGraph` to a real cycle while preserving inner triangles -/

section PeelWithTriangles

open Classical

public section

/-- Peeling a `PlaneGraph` `Γ` down to the closed inner face of a real cycle `C` (via
`NodeMap.peelToConnectedSubgraph`): produces a `PlaneGraph` `Γ'` with outer boundary cycle `C'`
(`Γ'.BoundsOuterFace C'`) preserving all vertices in `InClosedInner C`, all edges touching
`InStrictInner C`, and every finite triangular face of `Γ` touching `InStrictInner C`. -/
theorem PlaneGraph.restrictToCycle_triangles (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) :
    ∃ (Γ' : PlaneGraph) (C' : List (Fin Γ'.map.F)),
      (∀ v, v ∈ Γ'.verts ↔ Γ.InClosedInner C v) ∧
      Γ'.toFinSimpleGraph.IsSubgraph Γ.toFinSimpleGraph ∧
      (∀ u v, Γ.adj.Adj u v → (Γ.InStrictInner C u ∨ Γ.InStrictInner C v) → Γ'.adj.Adj u v) ∧
      (∀ v, Γ'.OnOuterFace v ↔ Γ.OnCycleVert C v) ∧
      Γ'.BoundsOuterFace C' ∧
      (∀ v, Γ'.OnCycleVert C' v ↔ Γ.OnCycleVert C v) ∧
      (∀ v, Γ'.InStrictInner C' v ↔ Γ.InStrictInner C v) ∧
      (∀ u v w, Γ.HasFiniteTriangleFace u v w →
        (Γ.InStrictInner C u ∨ Γ.InStrictInner C v ∨ Γ.InStrictInner C w) →
        Γ'.HasFiniteTriangleFace u v w) := by
  let M := Γ.map.toMap
  have hM : M.IsClosed := Γ.map_valid.1.1
  let keep : Fin Γ.map.F → Prop := fun z =>
    M.OnCycle C z ∨ ¬ M.SameFaceSide C Γ.outerFace z
  have hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b) := by
    intro a b hab
    have hon : M.OnCycle C a ↔ M.OnCycle C b :=
      ⟨fun ⟨c, hc, hca⟩ => ⟨c, hc, hca.trans hab⟩,
       fun ⟨c, hc, hcb⟩ => ⟨c, hc, hcb.trans hab.symm⟩⟩
    by_cases ha : M.OnCycle C a
    · simp only [keep, ha, hon.mp ha, true_or]
    · have hb : ¬ M.OnCycle C b := fun h => ha (hon.mpr h)
      have hside : M.SameFaceSide C a b := by
        rcases (M.sameEdge_iff hM).mp hab with rfl | rfl | rfl | rfl
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, ha⟩)
        · exact Relation.EqvGen.trans _ (M.t2 a) _
            (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, ha⟩))
            (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      simp only [keep, ha, hb, false_or]
      exact ⟨fun h h' => h (Relation.EqvGen.trans _ _ _ h' hside.symm),
        fun h h' => h (Relation.EqvGen.trans _ _ _ h' hside)⟩
  have hkeep_ne : ∃ z, keep z :=
    ⟨C[0]'hC.1.1, Or.inl ⟨C[0]'hC.1.1, List.getElem_mem hC.1.1, M.sameEdge_refl _⟩⟩
  have hreach_C0 : ∀ a : Fin Γ.map.F, keep a →
      ∃ w : M.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep (C[0]'hC.1.1)),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    have hC_walk : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ C.length),
        ∃ w : M.graph.Walk (Quot.mk M.vStep (C[C.length - k]'(by omega)))
          (Quot.mk M.vStep (C[0]'hC.1.1)),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro k
      induction k with
      | zero => intro hk1 _; omega
      | succ k ih =>
        intro _ hk2
        let idx := C.length - (k + 1)
        have hidx : idx < C.length := by omega
        have hstep_sv : M.SameVertex (M.t0 (C[idx]'hidx))
            (C[(idx + 1) % C.length]'(Nat.mod_lt _ hC.1.1)) := hC.1.2.2.2 ⟨idx, hidx⟩
        have hkeep_c : keep (C[idx]'hidx) :=
          Or.inl ⟨C[idx]'hidx, List.getElem_mem hidx, M.sameEdge_refl _⟩
        have hne_v : Quot.mk M.vStep (C[idx]'hidx) ≠ Quot.mk M.vStep (M.t0 (C[idx]'hidx)) := by
          intro heq
          have hne_lab := (Γ.map_valid.2.2.1 (C[idx]'hidx) (hC.2 _ (List.getElem_mem hidx))).2.2
          exact hne_lab (NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 heq)
        have hadj : M.graph.Adj (Quot.mk M.vStep (C[idx]'hidx))
            (Quot.mk M.vStep (C[(idx + 1) % C.length]'(Nat.mod_lt _ hC.1.1))) :=
          ⟨fun h => hne_v (h.trans hstep_sv.symm), C[idx]'hidx, Or.inl ⟨rfl, hstep_sv⟩⟩
        by_cases hk0 : k = 0
        · have hmod0 : (idx + 1) % C.length = 0 := by
            rw [show idx + 1 = C.length by omega, Nat.mod_self]
          have hstep0 : Quot.mk M.vStep (M.t0 (C[idx]'hidx)) = Quot.mk M.vStep (C[0]'hC.1.1) := by
            simpa [Map.SameVertex, hmod0] using hstep_sv
          have hadj0 : M.graph.Adj (Quot.mk M.vStep (C[idx]'hidx)) (Quot.mk M.vStep (C[0]'hC.1.1)) := by
            simpa [hmod0] using hadj
          refine ⟨SimpleGraph.Walk.cons hadj0 .nil, fun u v huv => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton,
            Sym2.eq_iff] at huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨C[idx]'hidx, hkeep_c, Or.inl ⟨rfl, hstep0⟩⟩
          · exact ⟨C[idx]'hidx, hkeep_c, Or.inr ⟨rfl, hstep0⟩⟩
        · obtain ⟨w_rest, hw_rest⟩ := ih (by omega) (by omega)
          have hmod : (idx + 1) % C.length = C.length - k := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hstep' : Quot.mk M.vStep (M.t0 (C[idx]'hidx)) =
              Quot.mk M.vStep (C[C.length - k]'(by omega)) := by
            simpa [Map.SameVertex, hmod] using hstep_sv
          have hadj' : M.graph.Adj (Quot.mk M.vStep (C[idx]'hidx))
              (Quot.mk M.vStep (C[C.length - k]'(by omega))) := by
            simpa [hmod] using hadj
          refine ⟨SimpleGraph.Walk.cons hadj' w_rest, fun u v huv => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
          rcases huv with heq | htail
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨C[idx]'hidx, hkeep_c, Or.inl ⟨rfl, hstep'⟩⟩
            · exact ⟨C[idx]'hidx, hkeep_c, Or.inr ⟨rfl, hstep'⟩⟩
          · exact hw_rest u v htail
    have hC_any : ∀ c ∈ C,
        ∃ w : M.graph.Walk (Quot.mk M.vStep c) (Quot.mk M.vStep (C[0]'hC.1.1)),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro c hc
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hget : C[C.length - (C.length - i)]'(by omega) = C[i]'hi := by congr 1; omega
      exact hget ▸ hC_walk (C.length - i) (by omega) (by omega)
    intro a ha
    by_cases haC : ∃ c ∈ C, M.SameVertex c a
    · rcases haC with ⟨c, hc, hsv⟩
      obtain ⟨w, hw⟩ := hC_any c hc
      have hq : Quot.mk M.vStep c = Quot.mk M.vStep a := hsv
      rw [← hq]; exact ⟨w, hw⟩
    · push Not at haC
      have ha_not_on : ¬ M.OnCycle C a := by
        rintro ⟨c, hc, hse⟩
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
        · exact haC C[i] (List.getElem_mem hi) (by rw [h]; exact M.sameVertex_refl _)
        · exact haC (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1)) (List.getElem_mem _)
            ((hC.1.2.2.2 ⟨i, hi⟩).symm.trans (by rw [h]; exact M.sameVertex_refl _))
        · exact haC C[i] (List.getElem_mem hi) ((M.sameVertex_t2 _).trans (by rw [h]))
        · have ht02 : M.SameVertex (M.t0 C[i]) (M.t0 (M.t2 C[i])) := by
            rw [hM.t0_t2]; exact M.sameVertex_t2 _
          exact haC (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1)) (List.getElem_mem _)
            ((hC.1.2.2.2 ⟨i, hi⟩).symm.trans (ht02.trans (by rw [h])))
      have ha_in : ¬ M.SameFaceSide C Γ.outerFace a := ha.resolve_left ha_not_on
      have hreach_all : ∀ x y : Fin Γ.map.F,
          Nonempty (M.graph.Walk (Quot.mk M.vStep x) (Quot.mk M.vStep y)) := by
        intro x y
        induction hM.connected x y with
        | refl _ => exact ⟨SimpleGraph.Walk.nil⟩
        | symm _ _ _ ih => obtain ⟨w⟩ := ih; exact ⟨w.reverse⟩
        | trans _ _ _ _ _ ih1 ih2 => obtain ⟨w1⟩ := ih1; obtain ⟨w2⟩ := ih2; exact ⟨w1.append w2⟩
        | rel u v huv =>
          rcases huv with rfl | rfl | rfl
          · by_cases hsame : Quot.mk M.vStep u = Quot.mk M.vStep (M.t0 u)
            · rw [hsame]; exact ⟨SimpleGraph.Walk.nil⟩
            · exact ⟨SimpleGraph.Walk.cons ⟨hsame, u, Or.inl ⟨rfl, rfl⟩⟩ SimpleGraph.Walk.nil⟩
          · rw [M.sameVertex_t1 u]; exact ⟨SimpleGraph.Walk.nil⟩
          · rw [M.sameVertex_t2 u]; exact ⟨SimpleGraph.Walk.nil⟩
      obtain ⟨w0⟩ := hreach_all a (C[0]'hC.1.1)
      have hpref : ∀ {u v : Quot M.vStep} (w : M.graph.Walk u v),
          v = Quot.mk M.vStep (C[0]'hC.1.1) →
          ∀ (fa : Fin Γ.map.F), Quot.mk M.vStep fa = u →
          (∀ c ∈ C, ¬ M.SameVertex c fa) → ¬ M.SameFaceSide C Γ.outerFace fa →
          ∃ w' : M.graph.Walk u v,
            ∀ p q, s(p, q) ∈ w'.edges → ∃ z : Fin Γ.map.F, keep z ∧
              ((Quot.mk M.vStep z = p ∧ Quot.mk M.vStep (M.t0 z) = q) ∨
               (Quot.mk M.vStep z = q ∧ Quot.mk M.vStep (M.t0 z) = p)) := by
        intro u v w
        induction w with
        | nil =>
          intro hv fa hfa hnot _
          exact absurd (hv.symm.trans hfa.symm) (hnot (C[0]'hC.1.1) (List.getElem_mem hC.1.1))
        | @cons p q r hpq rest ih =>
          intro hr fa hfa hnot hside
          obtain ⟨_, z, hz1, hz2⟩ := (hM.graph_adj_iff).mp hpq
          have hfa_z : M.SameFaceSide C fa z :=
            Map.sameFaceSide_of_sameVertex_not_on_cycle hM hC.1 hnot (hfa.trans hz1.symm)
          have hz_in : ¬ M.SameFaceSide C Γ.outerFace z := fun h =>
            hside (Relation.EqvGen.trans _ _ _ h hfa_z.symm)
          have hz_keep : keep z := Or.inr hz_in
          by_cases hqC : ∃ c ∈ C, Quot.mk M.vStep c = q
          · rcases hqC with ⟨c, hc, rfl⟩
            obtain ⟨wc, hwc⟩ := hC_any c hc
            subst hr
            refine ⟨SimpleGraph.Walk.cons hpq wc, fun x y hxy => ?_⟩
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
            rcases hxy with heq | htail
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨z, hz_keep, Or.inl ⟨hz1, hz2⟩⟩
              · exact ⟨z, hz_keep, Or.inr ⟨hz1, hz2⟩⟩
            · exact hwc x y htail
          · push Not at hqC
            have hstep : M.SameFaceSide C z (M.t0 z) :=
              Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
            have ht0_in : ¬ M.SameFaceSide C Γ.outerFace (M.t0 z) := fun h =>
              hz_in (Relation.EqvGen.trans _ _ _ h hstep.symm)
            obtain ⟨wr, hwr⟩ := ih hr (M.t0 z) hz2 (fun c hc h => hqC c hc (h.trans hz2)) ht0_in
            refine ⟨SimpleGraph.Walk.cons hpq wr, fun x y hxy => ?_⟩
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
            rcases hxy with heq | htail
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨z, hz_keep, Or.inl ⟨hz1, hz2⟩⟩
              · exact ⟨z, hz_keep, Or.inr ⟨hz1, hz2⟩⟩
            · exact hwr x y htail
      exact hpref w0 rfl a rfl haC ha_in
  have hkeep_conn : ∀ a b : Fin Γ.map.F, keep a → keep b →
      ∃ w : M.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    intro a b ha hb
    obtain ⟨wa, hwa⟩ := hreach_C0 a ha
    obtain ⟨wb, hwb⟩ := hreach_C0 b hb
    refine ⟨wa.append wb.reverse, fun u v huv => ?_⟩
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at huv
    rcases huv with h1 | h2
    · exact hwa u v h1
    · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h2
      exact hwb u v h2
  -- Peel `Γ.map.toNodeMap` down to `keep`.
  obtain ⟨M', e, hM'_val, hM'_χ, hlab, ht0, ht2, hsv, hse, hface⟩ :=
    NodeMap.peelToConnectedSubgraph Γ.map_valid.1 Γ.map_sphere hkeep_se hkeep_ne hkeep_conn
  have hlab_symm : ∀ z' : Fin M'.F, M'.lab z' = Γ.map.lab (e.symm z').1 := fun z' => by
    have := hlab (e.symm z'); simpa using this
  have ht0_symm : ∀ z' : Fin M'.F, (e.symm (M'.t0 z')).1 = M.t0 (e.symm z').1 := fun z' => by
    have := ht0 (e.symm z'); simpa using this
  have ht2_symm : ∀ z' : Fin M'.F, (e.symm (M'.t2 z')).1 = M.t2 (e.symm z').1 := fun z' => by
    have := ht2 (e.symm z'); simpa using this
  have hsv_symm : ∀ a b : Fin M'.F, M'.SameVertex a b ↔ M.SameVertex (e.symm a).1 (e.symm b).1 :=
    fun a b => by simpa using hsv (e.symm a) (e.symm b)
  have hse_symm : ∀ a b : Fin M'.F, M'.SameEdge a b ↔ M.SameEdge (e.symm a).1 (e.symm b).1 :=
    fun a b => by simpa using hse (e.symm a) (e.symm b)
  let map' : BaseMap :=
    { toNodeMap := M'
      real := fun z' => Γ.map.real (e.symm z').1 }
  have hmap'_val : map'.IsValid := by
    refine ⟨hM'_val, fun z' => ⟨?_, ?_⟩, fun z' hz' => ?_, fun a b ha hb hpair => ?_⟩
    · simp only [map', ht0_symm z']; exact (Γ.map_valid.2.1 _).1
    · simp only [map', ht2_symm z']; exact (Γ.map_valid.2.1 _).2
    · have hreal := Γ.map_valid.2.2.1 (e.symm z').1 hz'
      refine ⟨?_, ?_, ?_⟩
      · simpa only [map', hlab_symm z'] using hreal.1
      · simpa only [map', hlab_symm (M'.t0 z'), ht0_symm z'] using hreal.2.1
      · simpa only [map', hlab_symm z', hlab_symm (M'.t0 z'), ht0_symm z'] using hreal.2.2
    · refine (hse_symm a b).mpr (Γ.map_valid.2.2.2 (e.symm a).1 (e.symm b).1 ha hb ?_)
      simpa only [map', hlab_symm, ht0_symm] using hpair
  let c₀ : Fin Γ.map.F := C[0]'hC.1.1
  have hc₀_on : M.OnCycle C c₀ := ⟨c₀, List.getElem_mem hC.1.1, M.sameEdge_refl _⟩
  have hcov₀ := (Map.cycle_two_sides hM Γ.map_sphere hC.1).2.2 c₀ (List.getElem_mem hC.1.1) Γ.outerFace
  let f₀ : Fin Γ.map.F := if M.SameFaceSide C Γ.outerFace c₀ then c₀ else M.t2 c₀
  have hf₀_on : M.OnCycle C f₀ := by
    dsimp only [f₀]; split_ifs
    · exact hc₀_on
    · exact ⟨c₀, List.getElem_mem hC.1.1, M.sameEdge_t2 c₀⟩
  have hf₀_outer : M.SameFaceSide C Γ.outerFace f₀ := by
    dsimp only [f₀]; split_ifs with h
    · exact h
    · exact hcov₀.resolve_left h
  let Γ' : PlaneGraph :=
    { map := map'
      outerFace := e ⟨f₀, Or.inl hf₀_on⟩
      map_valid := hmap'_val
      map_sphere := hM'_χ }
  let C' : List (Fin Γ'.map.F) :=
    C.attach.map fun ⟨c, hc⟩ => e ⟨c, Or.inl ⟨c, hc, M.sameEdge_refl c⟩⟩
  have hC'_len : C'.length = C.length := by simp [C']
  have hC'_get : ∀ (i : ℕ) (hi : i < C.length),
      (e.symm (C'[i]'(by rw [hC'_len]; exact hi))).1 = C[i]'hi := by
    intro i hi; simp [C']
  have hC'_cyc : Γ'.map.toMap.IsCycle C' := by
    refine ⟨by rw [hC'_len]; exact hC.1.1, ?_, ?_, ?_⟩
    · intro i j hij h
      have hi : i.1 < C.length := hC'_len ▸ i.2
      have hj : j.1 < C.length := hC'_len ▸ j.2
      have h1 := (hsv_symm (C'[i.1]'i.2) (C'[j.1]'j.2)).mp h
      rw [hC'_get i.1 hi, hC'_get j.1 hj] at h1
      exact hC.1.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq))) h1
    · intro i j hij h
      have hi : i.1 < C.length := hC'_len ▸ i.2
      have hj : j.1 < C.length := hC'_len ▸ j.2
      have h1 := (hse_symm (C'[i.1]'i.2) (C'[j.1]'j.2)).mp h
      rw [hC'_get i.1 hi, hC'_get j.1 hj] at h1
      exact hC.1.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq))) h1
    · intro i
      have hi : i.1 < C.length := hC'_len ▸ i.2
      have hi_get : (e.symm (C'[i])).1 = C[i.1]'hi := hC'_get i.1 hi
      rw [hsv_symm, ht0_symm, hi_get]
      have hidx_eq : C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ (Fin.pos i)) =
          C'[(i.1 + 1) % C.length]'(by have := Nat.mod_lt (i.1 + 1) hC.1.1; omega) := by
        congr 1; exact congrArg ((i.1 + 1) % ·) hC'_len
      rw [hidx_eq, hC'_get ((i.1 + 1) % C.length) (Nat.mod_lt _ hC.1.1)]
      exact hC.1.2.2.2 ⟨i.1, hi⟩
  have hOnCycle_iff : ∀ z' : Fin Γ'.map.F,
      Γ'.map.toMap.OnCycle C' z' ↔ M.OnCycle C (e.symm z').1 := by
    intro z'; constructor
    · rintro ⟨c', hc', hsc'⟩
      rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
      have hiC : i < C.length := hC'_len ▸ hi
      refine ⟨C[i]'hiC, List.getElem_mem hiC, ?_⟩
      rw [← hC'_get i hiC]; exact (hse_symm _ _).mp hsc'
    · rintro ⟨c, hc, hsc⟩
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      refine ⟨C'[i]'(by rw [hC'_len]; exact hi), List.getElem_mem _, (hse_symm _ _).mpr ?_⟩
      rw [hC'_get i hi]; exact hsc
  let outerSide (z' : Fin Γ'.map.F) : Prop := M.SameFaceSide C Γ.outerFace (e.symm z').1
  have houterSide_onCycle : ∀ z' : Fin Γ'.map.F, outerSide z' → Γ'.map.toMap.OnCycle C' z' := by
    intro z' hz
    exact (hOnCycle_iff z').mpr ((e.symm z').2.resolve_right fun hno => hno hz)
  have houterSide_outerFace' : outerSide Γ'.outerFace := by
    dsimp only [outerSide, Γ']; simpa using hf₀_outer
  have hinner_face_untouched : ∀ z' : Fin Γ'.map.F, ¬ outerSide z' →
      ∀ w' : Fin Γ'.map.F, Γ'.map.toMap.SameFace z' w' ↔ M.SameFace (e.symm z').1 (e.symm w').1 := by
    intro z' hz' w'
    have hall : ∀ u : Fin Γ.map.F, M.SameFace (e.symm z').1 u → keep u := fun u hsf =>
      Or.inr fun ho => hz' (Relation.EqvGen.trans _ _ _ ho
        ((Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf).symm)
    have hff := (hface (e.symm z') hall).2.2.1 (e.symm w')
    simpa [Γ', map'] using hff
  have houterSide_of_sameFace : ∀ a b : Fin Γ'.map.F,
      Γ'.map.toMap.SameFace a b → (outerSide a ↔ outerSide b) := by
    intro a b hab
    constructor
    · intro ha; by_contra hb
      have hsfM := (hinner_face_untouched b hb a).mp hab.symm
      exact hb (Relation.EqvGen.trans _ _ _ ha
        ((Map.sameFace_iff_eqvGen.mp hsfM).mono fun _ _ hf => Or.inl hf).symm)
    · intro hb; by_contra ha
      have hsfM := (hinner_face_untouched a ha b).mp hab
      exact ha (Relation.EqvGen.trans _ _ _ hb
        ((Map.sameFace_iff_eqvGen.mp hsfM).mono fun _ _ hf => Or.inl hf).symm)
  have houterSide_of_sameFaceSide : ∀ a b : Fin Γ'.map.F,
      Γ'.map.toMap.SameFaceSide C' a b → (outerSide a ↔ outerSide b) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y hxy =>
      rcases hxy with hf | ⟨rfl, hnotC'⟩
      · exact houterSide_of_sameFace x y (Quot.sound hf)
      · have hnotC : ¬ M.OnCycle C (e.symm x).1 := fun h => hnotC' ((hOnCycle_iff x).mpr h)
        have hstep : M.SameFaceSide C (e.symm x).1 (M.t2 (e.symm x).1) :=
          Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotC⟩)
        dsimp only [outerSide]
        rw [ht2_symm x]
        exact ⟨fun hx => Relation.EqvGen.trans _ _ _ hx hstep,
          fun hy => Relation.EqvGen.trans _ _ _ hy hstep.symm⟩
  have houterSide_iff_sameFace : ∀ z' : Fin Γ'.map.F,
      outerSide z' ↔ Γ'.map.toMap.SameFace Γ'.outerFace z' := by
    intro z'; constructor
    · intro hoz
      have hside_z : Γ'.map.toMap.SameFaceSide C' Γ'.outerFace z' := by
        have hc0' : C'[0]'(by rw [hC'_len]; exact hC.1.1) ∈ C' := List.getElem_mem _
        have hcov' := (Map.cycle_two_sides hM'_val.1 hM'_χ hC'_cyc).2.2 _ hc0' z'
        have hcov_f0 := (Map.cycle_two_sides hM'_val.1 hM'_χ hC'_cyc).2.2 _ hc0' Γ'.outerFace
        have hc0_t2_diff : outerSide (C'[0]'(by rw [hC'_len]; exact hC.1.1)) ↔
            ¬ outerSide (Γ'.map.t2 (C'[0]'(by rw [hC'_len]; exact hC.1.1))) := by
          dsimp only [outerSide]
          rw [ht2_symm, hC'_get 0 hC.1.1]
          have htwo := Map.cycle_two_sides hM Γ.map_sphere hC.1
          have hdiff := htwo.2.1 c₀ (List.getElem_mem hC.1.1)
          constructor
          · intro h1 h2; exact hdiff (Relation.EqvGen.trans _ _ _ h1.symm h2)
          · intro hn; exact hcov₀.resolve_right hn
        by_cases hco : outerSide (C'[0]'(by rw [hC'_len]; exact hC.1.1))
        · have hf0_eq : Γ'.map.toMap.SameFaceSide C' Γ'.outerFace (C'[0]'(by rw [hC'_len]; exact hC.1.1)) :=
            hcov_f0.resolve_right fun h =>
              hc0_t2_diff.mp hco ((houterSide_of_sameFaceSide _ _ h).mp houterSide_outerFace')
          rcases hcov' with h1 | h2
          · exact Relation.EqvGen.trans _ _ _ hf0_eq h1.symm
          · exact absurd ((houterSide_of_sameFaceSide _ _ h2).mp hoz) (hc0_t2_diff.mp hco)
        · have hf0_eq : Γ'.map.toMap.SameFaceSide C' Γ'.outerFace (Γ'.map.t2 (C'[0]'(by rw [hC'_len]; exact hC.1.1))) :=
            hcov_f0.resolve_left fun h =>
              hco ((houterSide_of_sameFaceSide _ _ h).mp houterSide_outerFace')
          rcases hcov' with h1 | h2
          · exact absurd ((houterSide_of_sameFaceSide _ _ h1).mp hoz) hco
          · exact Relation.EqvGen.trans _ _ _ hf0_eq h2.symm
      have hwalk_sf : ∀ a b : Fin Γ'.map.F,
          Γ'.map.toMap.SameFaceSide C' a b → outerSide a → Γ'.map.toMap.SameFace a b := by
        intro a b hab
        induction hab with
        | refl _ => intro _; exact Map.sameFace_refl _ _
        | symm _ _ hxy ih => intro hy; exact (ih ((houterSide_of_sameFaceSide _ _ hxy.symm).mp hy)).symm
        | trans _ _ _ hxy _ ih1 ih2 =>
          intro hx; exact (ih1 hx).trans (ih2 ((houterSide_of_sameFaceSide _ _ hxy).mp hx))
        | rel x y hxy =>
          intro hx
          rcases hxy with hf | ⟨_, hnotC'⟩
          · exact Quot.sound hf
          · exact absurd (houterSide_onCycle x hx) hnotC'
      exact hwalk_sf Γ'.outerFace z' hside_z houterSide_outerFace'
    · intro hsf
      exact (houterSide_of_sameFaceSide Γ'.outerFace z'
        ((Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf)).mp houterSide_outerFace'
  have hC'_real : Γ'.IsRealCycle C' := by
    refine ⟨hC'_cyc, fun c' hc' => ?_⟩
    rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
    dsimp only [Γ', map']; rw [hC'_get i (by omega)]
    exact hC.2 _ (List.getElem_mem _)
  have hOnVert_C' : ∀ v, Γ'.OnCycleVert C' v ↔ Γ.OnCycleVert C v := by
    intro v; constructor
    · rintro ⟨c', hc', hlab'⟩
      rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
      refine ⟨C[i]'(by omega), List.getElem_mem _, ?_⟩
      rw [← hC'_get i (by omega)]; exact (hlab_symm _).symm.trans hlab'
    · rintro ⟨c, hc, hlabc⟩
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      refine ⟨C'[i]'(by rw [hC'_len]; exact hi), List.getElem_mem _, ?_⟩
      rw [hlab_symm, hC'_get i hi]; exact hlabc
  have hC'_side_iff : ∀ z' : Fin Γ'.map.F,
      Γ'.map.toMap.SameFaceSide C' Γ'.outerFace z' ↔ outerSide z' := fun z' =>
    ⟨fun h => (houterSide_of_sameFaceSide Γ'.outerFace z' h).mp houterSide_outerFace',
     fun h => (Map.sameFace_iff_eqvGen.mp ((houterSide_iff_sameFace z').mp h)).mono
       fun _ _ hf => Or.inl hf⟩
  have hStrict_C' : ∀ v, Γ'.InStrictInner C' v ↔ Γ.InStrictInner C v := by
    intro v; constructor
    · rintro ⟨_, hnotC', z', hlab', hside'⟩
      refine ⟨⟨(e.symm z').1, (hlab_symm z').symm.trans hlab'⟩,
        fun h => hnotC' ((hOnVert_C' v).mpr h), (e.symm z').1,
        (hlab_symm z').symm.trans hlab', fun h => hside' ((hC'_side_iff z').mpr h)⟩
    · rintro ⟨_, hnotC, x, hlabx, hnoC⟩
      let z' : Fin Γ'.map.F := e ⟨x, Or.inr hnoC⟩
      have hlab' : Γ'.map.lab z' = some v := (hlab _).trans hlabx
      refine ⟨⟨z', hlab'⟩, fun h => hnotC ((hOnVert_C' v).mp h), z', hlab', fun h => ?_⟩
      exact hnoC (by simpa [z', outerSide] using (hC'_side_iff z').mp h)
  have hVerts_iff : ∀ v, v ∈ Γ'.verts ↔ Γ.InClosedInner C v := by
    intro v
    rw [PlaneGraph.mem_verts_iff]
    constructor
    · rintro ⟨z', hlab'⟩
      have hlabM : Γ.map.lab (e.symm z').1 = some v := (hlab_symm z').symm.trans hlab'
      by_cases hvC : Γ.OnCycleVert C v
      · exact Or.inl hvC
      · right
        have hnot_on : ¬ M.OnCycle C (e.symm z').1 := by
          rintro ⟨c, hc, hse⟩
          rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
          rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
          · exact hvC ⟨C[i]'hi, List.getElem_mem hi, h ▸ hlabM⟩
          · exact hvC ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1), List.getElem_mem _,
              (NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 (hC.1.2.2.2 ⟨i, hi⟩).symm).trans (h ▸ hlabM)⟩
          · exact hvC ⟨C[i]'hi, List.getElem_mem hi, (Γ.map_valid.1.2.1 _).2.symm.trans (h ▸ hlabM)⟩
          · have ht02 : M.SameVertex (M.t0 (C[i]'hi)) (M.t0 (M.t2 (C[i]'hi))) := by
              rw [hM.t0_t2]; exact M.sameVertex_t2 _
            exact hvC ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1), List.getElem_mem _,
              (NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1
                ((hC.1.2.2.2 ⟨i, hi⟩).symm.trans ht02)).trans (h ▸ hlabM)⟩
        exact ⟨⟨(e.symm z').1, hlabM⟩, hvC, (e.symm z').1, hlabM,
          (e.symm z').2.resolve_left hnot_on⟩
    · rintro (hvC | hvIn)
      · rcases (hOnVert_C' v).mpr hvC with ⟨c', _, hlab'⟩; exact ⟨c', hlab'⟩
      · rcases (hStrict_C' v).mpr hvIn with ⟨hhas, _⟩; exact hhas
  refine ⟨Γ', C', hVerts_iff, ⟨fun v hv => ?_, fun u v hadj => ?_⟩, ?_, ?_,
    ⟨hC'_real, fun z' hsf' => houterSide_onCycle z' ((houterSide_iff_sameFace z').mpr hsf')⟩,
    hOnVert_C', hStrict_C', ?_⟩
  · change v ∈ Γ'.verts at hv; change v ∈ Γ.verts
    rw [PlaneGraph.mem_verts_iff] at hv ⊢
    rcases hv with ⟨z', hlab'⟩
    exact ⟨(e.symm z').1, (hlab_symm z').symm.trans hlab'⟩
  · rcases hadj with ⟨z', hreal', hu', hv'⟩
    exact ⟨(e.symm z').1, hreal', (hlab_symm z').symm.trans hu',
      (hlab_symm (M'.t0 z')).symm.trans hv' |> fun h => by rwa [ht0_symm z'] at h⟩
  · -- Every edge of `Γ` touching `InStrictInner C` survives in `Γ'`.
    intro u v ⟨z, hreal, hu, hv⟩ hstrict
    have hz_no : ¬ M.SameFaceSide C Γ.outerFace z := by
      rcases hstrict with huS | hvS
      · exact Γ.inStrictInner_forall hC.1 huS hu
      · have h1 := Γ.inStrictInner_forall hC.1 hvS hv
        intro h
        exact h1 (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
    let z' : Fin Γ'.map.F := e ⟨z, Or.inr hz_no⟩
    refine ⟨z', ?_, ?_, ?_⟩
    · dsimp only [Γ', map', z']; simpa using hreal
    · dsimp only [Γ', map', z']; exact (hlab _).trans hu
    · dsimp only [Γ', map', z']
      rw [hlab_symm, ht0_symm]
      simpa using hv
  · -- `Γ'.OnOuterFace v ↔ Γ.OnCycleVert C v`.
    intro v; constructor
    · rintro ⟨z', hsf', hlab'⟩
      have honC' : Γ'.map.toMap.OnCycle C' z' :=
        houterSide_onCycle z' ((houterSide_iff_sameFace z').mpr hsf')
      rcases honC' with ⟨c', hc', hse'⟩
      rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
      apply (hOnVert_C' v).mp
      rcases (M'.toMap.sameEdge_iff hM'_val.1).mp hse' with h | h | h | h
      · exact ⟨C'[i]'hi, List.getElem_mem hi, h ▸ hlab'⟩
      · exact ⟨C'[(i + 1) % C'.length]'(Nat.mod_lt _ hC'_cyc.1), List.getElem_mem _,
          (NodeMap.IsValid.lab_eq_of_sameVertex hM'_val (hC'_cyc.2.2.2 ⟨i, hi⟩).symm).trans (h ▸ hlab')⟩
      · exact ⟨C'[i]'hi, List.getElem_mem hi, (hM'_val.2.1 _).2.symm.trans (h ▸ hlab')⟩
      · have ht02 : M'.toMap.SameVertex (M'.t0 (C'[i]'hi)) (M'.t0 (M'.t2 (C'[i]'hi))) := by
          rw [hM'_val.1.t0_t2]; exact M'.toMap.sameVertex_t2 _
        exact ⟨C'[(i + 1) % C'.length]'(Nat.mod_lt _ hC'_cyc.1), List.getElem_mem _,
          (NodeMap.IsValid.lab_eq_of_sameVertex hM'_val
            ((hC'_cyc.2.2.2 ⟨i, hi⟩).symm.trans ht02)).trans (h ▸ hlab')⟩
    · intro hvC
      rcases (hOnVert_C' v).mpr hvC with ⟨c', hc', hlab'⟩
      have hc'_on : M.OnCycle C (e.symm c').1 := (hOnCycle_iff c').mp ⟨c', hc', M'.sameEdge_refl c'⟩
      rcases (Map.cycle_two_sides hM Γ.map_sphere hC.1).2.2 (e.symm c').1
          (by rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
              have hiC : i < C.length := hC'_len ▸ hi
              rw [hC'_get i hiC]; exact List.getElem_mem hiC) Γ.outerFace with h1 | h2
      · exact ⟨c', (houterSide_iff_sameFace c').mp h1, hlab'⟩
      · refine ⟨M'.t2 c', (houterSide_iff_sameFace (M'.t2 c')).mp ?_, (hM'_val.2.1 c').2.trans hlab'⟩
        dsimp only [outerSide]; rw [ht2_symm]; exact h2
  · -- Every finite triangular face touching `InStrictInner C` transfers verbatim!
    intro u v w ⟨f, _, hlen, happ, hreal_f⟩ hstrict
    -- Pick a flag `x` of face `f` labeled by whichever of `u, v, w` lies in `InStrictInner C`.
    rcases happ with ⟨x0, hfx0, pos, hmono, hpos_lt, hpos_lab⟩
    have hf_in : ¬ M.SameFaceSide C Γ.outerFace f := by
      have hflag_in : ∀ (a : ℕ) (idx : Fin 3),
          Γ.InStrictInner C a → ([u, v, w] : List ℕ)[idx] = a → ¬ M.SameFaceSide C Γ.outerFace f := by
        intro a idx ha_in hget
        have hlab_idx : Γ.map.lab (M.faceStep^[pos idx] x0) = some a := by
          simpa [hget] using hpos_lab idx
        have hno_idx := Γ.inStrictInner_forall hC.1 ha_in hlab_idx
        have hsf_idx : M.SameFace f (M.faceStep^[pos idx] x0) :=
          hfx0.trans (M.sameFace_faceStep_iterate x0 (pos idx))
        intro hfo
        exact hno_idx (Relation.EqvGen.trans _ _ _ hfo
          ((Map.sameFace_iff_eqvGen.mp hsf_idx).mono fun _ _ hf => Or.inl hf))
      rcases hstrict with huS | hvS | hwS
      · exact hflag_in u ⟨0, by decide⟩ huS rfl
      · exact hflag_in v ⟨1, by decide⟩ hvS rfl
      · exact hflag_in w ⟨2, by decide⟩ hwS rfl
    have hall_keep : ∀ z : Fin Γ.map.F, M.SameFace f z → keep z := fun z hsf =>
      Or.inr fun hzo => hf_in (Relation.EqvGen.trans _ _ _ hzo
        ((Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf).symm)
    let f' : Fin Γ'.map.F := e ⟨f, Or.inr hf_in⟩
    have hff := hface ⟨f, Or.inr hf_in⟩ hall_keep
    refine ⟨f', ?_, hff.2.1.trans hlen, hff.2.2.2 [u, v, w] ⟨x0, hfx0, pos, hmono, hpos_lt, hpos_lab⟩, ?_⟩
    · intro hsf_out
      have ho : outerSide f' := (houterSide_iff_sameFace f').mpr hsf_out.symm
      exact hf_in (by simpa [outerSide, f'] using ho)
    · intro z' hsf'
      have hsfM : M.SameFace f (e.symm z').1 := by
        have := (hff.2.2.1 (e.symm z')).mp (by simpa [f'] using hsf')
        exact this
      exact hreal_f (e.symm z').1 hsfM

end

end PeelWithTriangles

/-! ## Section 3: Flood-filling unassigned vertices into a `GridPartition` -/

section AbsorbRemaining

open Classical

public section

/-- Given a connected `PlaneGraph` `Γ` (more precisely, every vertex of `Γ` reaches some initial
cell) and pairwise-disjoint nonempty connected grid-adjacent cells `cell₀ : Fin a → Fin b → Finset ℕ`
with `(0, 0)` touching `Γ.outerFace`, flood-fill all remaining vertices of `Γ` into the cells to
obtain a `GridPartition Γ a b` covering all of `Γ.verts` and enlarging each initial cell. -/
theorem gridPartition_absorb_remaining {Γ : PlaneGraph} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (cell₀ : Fin a → Fin b → Finset ℕ)
    (hsub : ∀ r c, cell₀ r c ⊆ Γ.verts)
    (hne : ∀ r c, (cell₀ r c).Nonempty)
    (hdisj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (cell₀ r₁ c₁) (cell₀ r₂ c₂))
    (hconn : ∀ r c, ∀ u ∈ cell₀ r c, ∀ v ∈ cell₀ r c,
      ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ cell₀ r c)
    (hadj : ∀ p₁ p₂ : Fin a × Fin b, CellGridAdj p₁ p₂ →
      ∃ u ∈ cell₀ p₁.1 p₁.2, ∃ v ∈ cell₀ p₂.1 p₂.2, Γ.adj.Adj u v)
    (houter : ∃ v ∈ cell₀ ⟨0, ha⟩ ⟨0, hb⟩, Γ.OnOuterFace v)
    (hreach : ∀ v ∈ Γ.verts, ∃ r c, ∃ u ∈ cell₀ r c, Γ.adj.Reachable v u) :
    ∃ GP : GridPartition Γ a b,
      (∀ r c, cell₀ r c ⊆ GP.cell r c) ∧
      (∀ v ∈ Γ.verts, ∃ r c, v ∈ GP.cell r c) := by
  let U (f : Fin a → Fin b → Finset ℕ) : Finset ℕ :=
    Finset.univ.biUnion fun p : Fin a × Fin b => f p.1 p.2
  suffices hstep : ∀ n : ℕ, ∀ f : Fin a → Fin b → Finset ℕ,
      (Γ.verts \ U f).card = n →
      (∀ r c, f r c ⊆ Γ.verts) →
      (∀ r c, (f r c).Nonempty) →
      (∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (f r₁ c₁) (f r₂ c₂)) →
      (∀ r c, ∀ u ∈ f r c, ∀ v ∈ f r c, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ f r c) →
      (∀ p₁ p₂ : Fin a × Fin b, CellGridAdj p₁ p₂ →
        ∃ u ∈ f p₁.1 p₁.2, ∃ v ∈ f p₂.1 p₂.2, Γ.adj.Adj u v) →
      (∃ v ∈ f ⟨0, ha⟩ ⟨0, hb⟩, Γ.OnOuterFace v) →
      (∀ v ∈ Γ.verts, ∃ r c, ∃ u ∈ f r c, Γ.adj.Reachable v u) →
      ∃ g : Fin a → Fin b → Finset ℕ,
        (∀ r c, f r c ⊆ g r c) ∧
        (∀ r c, g r c ⊆ Γ.verts) ∧
        (∀ r c, (g r c).Nonempty) ∧
        (∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (g r₁ c₁) (g r₂ c₂)) ∧
        (∀ r c, ∀ u ∈ g r c, ∀ v ∈ g r c, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ g r c) ∧
        (∀ p₁ p₂ : Fin a × Fin b, CellGridAdj p₁ p₂ →
          ∃ u ∈ g p₁.1 p₁.2, ∃ v ∈ g p₂.1 p₂.2, Γ.adj.Adj u v) ∧
        (∃ v ∈ g ⟨0, ha⟩ ⟨0, hb⟩, Γ.OnOuterFace v) ∧
        (∀ v ∈ Γ.verts, ∃ r c, v ∈ g r c) by
    obtain ⟨g, hfg, hgsub, hgne, hgdisj, hgconn, hgadj, hgout, hgcov⟩ :=
      hstep (Γ.verts \ U cell₀).card cell₀ rfl hsub hne hdisj hconn hadj houter hreach
    let GP : GridPartition Γ a b :=
      { a_pos := ha
        b_pos := hb
        cell := g
        cell_sub := hgsub
        cell_nonempty := hgne
        cell_disj := hgdisj
        cell_conn := hgconn
        cell_adj := hgadj
        outer_cell := hgout
        outer_outside := fun v hv hno => by
          obtain ⟨r, c, hrc⟩ := hgcov v hv
          exact (hno r c hrc).elim }
    exact ⟨GP, hfg, hgcov⟩
  intro n
  induction n with
  | zero =>
    intro f hcard hfsub hfne hfdisj hfconn hfadj hfout _
    refine ⟨f, fun _ _ => Finset.Subset.refl _, hfsub, hfne, hfdisj, hfconn, hfadj, hfout, ?_⟩
    intro v hv
    by_contra hno
    push Not at hno
    have hv_sdiff : v ∈ Γ.verts \ U f := by
      refine Finset.mem_sdiff.mpr ⟨hv, fun hu => ?_⟩
      rcases Finset.mem_biUnion.mp hu with ⟨⟨r, c⟩, _, hrc⟩
      exact hno r c hrc
    have hpos := Finset.card_pos.mpr ⟨v, hv_sdiff⟩
    omega
  | succ n ih =>
    intro f hcard hfsub hfne hfdisj hfconn hfadj hfout hfreach
    obtain ⟨v₀, hv₀_sd⟩ := Finset.card_pos.mp (show 0 < (Γ.verts \ U f).card by omega)
    have hv₀V : v₀ ∈ Γ.verts := (Finset.mem_sdiff.mp hv₀_sd).1
    have hv₀_notU : v₀ ∉ U f := (Finset.mem_sdiff.mp hv₀_sd).2
    obtain ⟨r₀, c₀, u₀, hu₀, ⟨wk⟩⟩ := hfreach v₀ hv₀V
    have hu₀U : u₀ ∈ U f := Finset.mem_biUnion.mpr ⟨(r₀, c₀), Finset.mem_univ _, hu₀⟩
    -- Walk from `v₀ ∉ U f` to `u₀ ∈ U f`: find the last vertex outside `U f` adjacent to `U f`.
    have hfind : ∀ {x y : ℕ} (w : Γ.adj.Walk x y), x ∉ U f → y ∈ U f →
        ∃ a b, a ∈ Γ.verts ∧ a ∉ U f ∧ b ∈ U f ∧ Γ.adj.Adj a b := by
      intro x y w
      induction w with
      | nil => intro hx hy; exact (hx hy).elim
      | @cons p q t hpq rest ihw =>
        intro hp ht
        by_cases hq : q ∈ U f
        · exact ⟨p, q, (Γ.toFinSimpleGraph.adj_verts p q hpq).1, hp, hq, hpq⟩
        · exact ihw hq ht
    obtain ⟨a_v, b_v, haV, ha_notU, hbU, hab⟩ := hfind wk hv₀_notU hu₀U
    obtain ⟨⟨r₁, c₁⟩, _, hbr₁c₁⟩ := Finset.mem_biUnion.mp hbU
    let f' : Fin a → Fin b → Finset ℕ := fun r c =>
      if r = r₁ ∧ c = c₁ then insert a_v (f r c) else f r c
    have hf_sub_f' : ∀ r c, f r c ⊆ f' r c := fun r c => by
      dsimp only [f']; split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    have hUf'_eq : U f' = insert a_v (U f) := by
      ext x
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Prod.exists]
      constructor
      · rintro ⟨r, c, hrc⟩
        dsimp only [f'] at hrc
        split_ifs at hrc with heq
        · rcases Finset.mem_insert.mp hrc with rfl | h'
          · exact Or.inl rfl
          · exact Or.inr ⟨r, c, h'⟩
        · exact Or.inr ⟨r, c, hrc⟩
      · rintro (rfl | ⟨r, c, hrc⟩)
        · exact ⟨r₁, c₁, by dsimp only [f']; simp⟩
        · exact ⟨r, c, hf_sub_f' r c hrc⟩
    have hcard' : (Γ.verts \ U f').card = n := by
      have hsd : Γ.verts \ U f' = (Γ.verts \ U f).erase a_v := by
        rw [hUf'_eq]; ext x; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨haV, ha_notU⟩), hcard]
      omega
    have hf'sub : ∀ r c, f' r c ⊆ Γ.verts := fun r c x hx => by
      dsimp only [f'] at hx
      split_ifs at hx
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haV
        · exact hfsub r c hx'
      · exact hfsub r c hx
    have hf'ne : ∀ r c, (f' r c).Nonempty := fun r c => (hfne r c).mono (hf_sub_f' r c)
    have hf'disj : ∀ r₂ c₂ r₃ c₃, (r₂, c₂) ≠ (r₃, c₃) → Disjoint (f' r₂ c₂) (f' r₃ c₃) := by
      intro r₂ c₂ r₃ c₃ hne'
      rw [Finset.disjoint_left]
      intro x hx₂ hx₃
      have hnot_a : ∀ r c, a_v ∉ f r c := fun r c h =>
        ha_notU (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, h⟩)
      dsimp only [f'] at hx₂ hx₃
      split_ifs at hx₂ hx₃ with h2 h3 h3
      · exact hne' (by rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩; rfl)
      · rcases Finset.mem_insert.mp hx₂ with rfl | h2'
        · exact hnot_a r₃ c₃ hx₃
        · exact Finset.disjoint_left.mp (hfdisj r₂ c₂ r₃ c₃ hne') h2' hx₃
      · rcases Finset.mem_insert.mp hx₃ with rfl | h3'
        · exact hnot_a r₂ c₂ hx₂
        · exact Finset.disjoint_left.mp (hfdisj r₂ c₂ r₃ c₃ hne') hx₂ h3'
      · exact Finset.disjoint_left.mp (hfdisj r₂ c₂ r₃ c₃ hne') hx₂ hx₃
    have hf'conn : ∀ r c, ∀ u ∈ f' r c, ∀ v ∈ f' r c,
        ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ f' r c := by
      intro r c u hu v hv
      dsimp only [f'] at hu hv
      by_cases hrc : r = r₁ ∧ c = c₁
      · rcases hrc with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte] at hu hv
        have hmem_f' : ∀ x, x ∈ f r c → x ∈ f' r c := fun x hx => hf_sub_f' r c hx
        have ha_f' : a_v ∈ f' r c := by dsimp only [f']; simp
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨.nil, fun x hx => by simp at hx; exact hx ▸ ha_f'⟩
        · obtain ⟨w, hw⟩ := hfconn r c b_v hbr₁c₁ v hv'
          refine ⟨.cons hab w, fun x hx => ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ha_f'
          · exact hmem_f' x (hw x hx')
        · obtain ⟨w, hw⟩ := hfconn r c u hu' b_v hbr₁c₁
          refine ⟨w.concat hab.symm, fun x hx => ?_⟩
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · exact hmem_f' x (hw x hx')
          · exact ha_f'
        · obtain ⟨w, hw⟩ := hfconn r c u hu' v hv'
          exact ⟨w, fun x hx => hmem_f' x (hw x hx)⟩
      · simp only [hrc, ↓reduceIte] at hu hv
        obtain ⟨w, hw⟩ := hfconn r c u hu v hv
        exact ⟨w, fun x hx => hf_sub_f' r c (hw x hx)⟩
    have hf'adj : ∀ p₁ p₂ : Fin a × Fin b, CellGridAdj p₁ p₂ →
        ∃ u ∈ f' p₁.1 p₁.2, ∃ v ∈ f' p₂.1 p₂.2, Γ.adj.Adj u v := fun p₁ p₂ hp =>
      let ⟨u, hu, v, hv, huv⟩ := hfadj p₁ p₂ hp
      ⟨u, hf_sub_f' _ _ hu, v, hf_sub_f' _ _ hv, huv⟩
    have hf'out : ∃ v ∈ f' ⟨0, ha⟩ ⟨0, hb⟩, Γ.OnOuterFace v :=
      let ⟨v, hv, ho⟩ := hfout; ⟨v, hf_sub_f' _ _ hv, ho⟩
    have hf'reach : ∀ v ∈ Γ.verts, ∃ r c, ∃ u ∈ f' r c, Γ.adj.Reachable v u := fun v hv =>
      let ⟨r, c, u, hu, hr⟩ := hfreach v hv; ⟨r, c, u, hf_sub_f' r c hu, hr⟩
    obtain ⟨g, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ih f' hcard' hf'sub hf'ne hf'disj hf'conn hf'adj hf'out hf'reach
    exact ⟨g, fun r c => (hf_sub_f' r c).trans (h1 r c), h2, h3, h4, h5, h6, h7, h8⟩

end

end AbsorbRemaining

/-! ## Section 4: `M × M` `GridPartition` on the torso `PlaneGraph` of a `(2M) × (2M)` wall -/

section WallGridPartition

open Classical

/-- Grid coordinates `(i, j)` belonging to block `(r, c)` (`r, c : Fin M`) of the elementary
`(2M) × (2M)` wall: rows `{2r, 2r + 1}` and grid columns `{4c, 4c + 1, 4c + 2, 4c + 3}`
(excluding the two deleted wall corners). -/
private def wallBlockVerts (M : ℕ) (r c : Fin M) : Finset ℕ :=
  (elemWallVerts (2 * M) (2 * M)).filter fun u =>
    let i := u / (4 * M)
    let j := u % (4 * M)
    2 * r.1 ≤ i ∧ i ≤ 2 * r.1 + 1 ∧ 4 * c.1 ≤ j ∧ j ≤ 4 * c.1 + 3

private lemma mem_wallBlockVerts_iff {M : ℕ} (hM : 1 ≤ M) {r c : Fin M} {u : ℕ} :
    u ∈ wallBlockVerts M r c ↔
      ∃ i j, u = gridVertex (4 * M) i j ∧
        2 * r.1 ≤ i ∧ i ≤ 2 * r.1 + 1 ∧ 4 * c.1 ≤ j ∧ j ≤ 4 * c.1 + 3 ∧
        isElemWallCorner (2 * M) (2 * M) i j = false := by
  have h4M : 0 < 4 * M := by omega
  simp only [wallBlockVerts, Finset.mem_filter, mem_elemWallVerts_iff]
  constructor
  · rintro ⟨⟨i, j, rfl, _, hj, hc⟩, h1, h2, h3, h4⟩
    have hj' : j < 4 * M := by omega
    have hdiv : gridVertex (4 * M) i j / (4 * M) = i := by
      dsimp only [gridVertex]
      rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_div_left _ _ h4M,
        Nat.div_eq_of_lt hj', Nat.zero_add]
    have hmod : gridVertex (4 * M) i j % (4 * M) = j := by
      dsimp only [gridVertex]
      rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hj']
    have heq : gridVertex (2 * (2 * M)) i j = gridVertex (4 * M) i j := by
      dsimp only [gridVertex]; ring
    rw [heq] at h1 h2 h3 h4 ⊢
    rw [hdiv] at h1 h2; rw [hmod] at h3 h4
    exact ⟨i, j, rfl, h1, h2, h3, h4, hc⟩
  · rintro ⟨i, j, rfl, h1, h2, h3, h4, hc⟩
    have hj' : j < 4 * M := by omega
    have hdiv : gridVertex (4 * M) i j / (4 * M) = i := by
      dsimp only [gridVertex]
      rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_div_left _ _ h4M,
        Nat.div_eq_of_lt hj', Nat.zero_add]
    have hmod : gridVertex (4 * M) i j % (4 * M) = j := by
      dsimp only [gridVertex]
      rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hj']
    refine ⟨⟨i, j, by dsimp only [gridVertex]; ring, by omega, by omega, hc⟩, ?_, ?_, ?_, ?_⟩
    · rw [hdiv]; exact h1
    · rw [hdiv]; exact h2
    · rw [hmod]; exact h3
    · rw [hmod]; exact h4

/-- Block index `(r, c) : Fin M × Fin M` of any vertex `u ∈ elemWallVerts (2 * M) (2 * M)`. -/
private def blockOfVert (M : ℕ) (hM : 1 ≤ M) (u : ℕ) : Fin M × Fin M :=
  let i := u / (4 * M)
  let j := u % (4 * M)
  (⟨min (i / 2) (M - 1), by omega⟩, ⟨min (j / 4) (M - 1), by omega⟩)

private lemma mem_wallBlockVerts_blockOfVert {M : ℕ} (hM : 1 ≤ M) {u : ℕ}
    (hu : u ∈ elemWallVerts (2 * M) (2 * M)) :
    u ∈ wallBlockVerts M (blockOfVert M hM u).1 (blockOfVert M hM u).2 := by
  obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu
  have h4M : 0 < 4 * M := by omega
  have hj' : j < 4 * M := by omega
  have heq : gridVertex (2 * (2 * M)) i j = gridVertex (4 * M) i j := by dsimp [gridVertex]; ring
  rw [heq, mem_wallBlockVerts_iff hM]
  have hdiv : gridVertex (4 * M) i j / (4 * M) = i := by
    dsimp only [gridVertex]
    rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_div_left _ _ h4M,
      Nat.div_eq_of_lt hj', Nat.zero_add]
  have hmod : gridVertex (4 * M) i j % (4 * M) = j := by
    dsimp only [gridVertex]
    rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj']
  refine ⟨i, j, rfl, ?_, ?_, ?_, ?_, hc⟩
  · dsimp only [blockOfVert]; rw [hdiv]; omega
  · dsimp only [blockOfVert]; rw [hdiv]; omega
  · dsimp only [blockOfVert]; rw [hmod]; omega
  · dsimp only [blockOfVert]; rw [hmod]; omega

private lemma blockOfVert_eq_of_mem {M : ℕ} (hM : 1 ≤ M) {r c : Fin M} {u : ℕ}
    (hu : u ∈ wallBlockVerts M r c) : blockOfVert M hM u = (r, c) := by
  obtain ⟨i, j, rfl, h1, h2, h3, h4, _⟩ := (mem_wallBlockVerts_iff hM).mp hu
  have h4M : 0 < 4 * M := by omega
  have hj' : j < 4 * M := by omega
  have hdiv : gridVertex (4 * M) i j / (4 * M) = i := by
    dsimp only [gridVertex]
    rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_div_left _ _ h4M,
      Nat.div_eq_of_lt hj', Nat.zero_add]
  have hmod : gridVertex (4 * M) i j % (4 * M) = j := by
    dsimp only [gridVertex]
    rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj']
  apply Prod.ext <;> apply Fin.ext <;> dsimp only [blockOfVert]
  · rw [hdiv]; omega
  · rw [hmod]; omega

/-- Lexicographic order on `Fin M × Fin M`. -/
private def blockLt {M : ℕ} (p₁ p₂ : Fin M × Fin M) : Prop :=
  p₁.1.1 < p₂.1.1 ∨ (p₁.1.1 = p₂.1.1 ∧ p₁.2.1 < p₂.2.1)

/-- Horizontal walk in `elemWallAdj (2 * M) (2 * M)` along row `i` between non-corner columns `j₁`
and `j₂` (staying in row `i` and columns between `min j₁ j₂` and `max j₁ j₂`). -/
private lemma elemWall_horiz_walk {M : ℕ} (_hM : 2 ≤ M) {i j₁ j₂ : ℕ}
    (hi : i < 2 * M) (hj₁ : j₁ < 4 * M) (hj₂ : j₂ < 4 * M)
    (hnc : ∀ j, min j₁ j₂ ≤ j → j ≤ max j₁ j₂ → isElemWallCorner (2 * M) (2 * M) i j = false) :
    ∃ w : (elemWallAdj (2 * M) (2 * M)).Walk
      (gridVertex (2 * (2 * M)) i j₁) (gridVertex (2 * (2 * M)) i j₂),
      ∀ x ∈ w.support, ∃ j, min j₁ j₂ ≤ j ∧ j ≤ max j₁ j₂ ∧ x = gridVertex (2 * (2 * M)) i j := by
  suffices h : ∀ d j₁ j₂, j₁ < 4 * M → j₂ < 4 * M → Int.natAbs ((j₁ : ℤ) - j₂) = d →
      (∀ j, min j₁ j₂ ≤ j → j ≤ max j₁ j₂ → isElemWallCorner (2 * M) (2 * M) i j = false) →
      ∃ w : (elemWallAdj (2 * M) (2 * M)).Walk
        (gridVertex (2 * (2 * M)) i j₁) (gridVertex (2 * (2 * M)) i j₂),
        ∀ x ∈ w.support, ∃ j, min j₁ j₂ ≤ j ∧ j ≤ max j₁ j₂ ∧ x = gridVertex (2 * (2 * M)) i j from
    h _ j₁ j₂ hj₁ hj₂ rfl hnc
  intro d
  induction d with
  | zero =>
    intro a b _ _ hd _
    have hab : a = b := by omega
    subst hab
    exact ⟨.nil, fun x hx => by simp at hx; exact ⟨a, by omega, by omega, hx⟩⟩
  | succ d ih =>
    intro a b ha hb hd hnc'
    by_cases hlt : a < b
    · have hadj : (elemWallAdj (2 * M) (2 * M)).Adj
          (gridVertex (2 * (2 * M)) i a) (gridVertex (2 * (2 * M)) i (a + 1)) :=
        ⟨i, a, i, a + 1, rfl, rfl, hi, by omega, hi, by omega,
          hnc' a (by omega) (by omega), hnc' (a + 1) (by omega) (by omega),
          Or.inl ⟨rfl, Or.inl rfl⟩⟩
      obtain ⟨w, hw⟩ := ih (a + 1) b (by omega) hb (by omega) fun j h1 h2 =>
        hnc' j (by omega) (by omega)
      refine ⟨.cons hadj w, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨a, by omega, by omega, rfl⟩
      · obtain ⟨j, h1, h2, rfl⟩ := hw x hx'
        exact ⟨j, by omega, by omega, rfl⟩
    · have hgt : b < a := by omega
      have hadj : (elemWallAdj (2 * M) (2 * M)).Adj
          (gridVertex (2 * (2 * M)) i a) (gridVertex (2 * (2 * M)) i (a - 1)) :=
        ⟨i, a, i, a - 1, rfl, rfl, hi, by omega, hi, by omega,
          hnc' a (by omega) (by omega), hnc' (a - 1) (by omega) (by omega),
          Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
      obtain ⟨w, hw⟩ := ih (a - 1) b (by omega) hb (by omega) fun j h1 h2 =>
        hnc' j (by omega) (by omega)
      refine ⟨.cons hadj w, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨a, by omega, by omega, rfl⟩
      · obtain ⟨j, h1, h2, rfl⟩ := hw x hx'
        exact ⟨j, by omega, by omega, rfl⟩

/-- Vertical zigzag walk in the left border (`j ∈ {0, 1}`) from `(i₁, j₁)` to `(i₂, j₂)` staying
within rows `[min i₁ i₂, max i₁ i₂]` and `j ∈ {0, 1}`. -/
private lemma elemWall_leftCol_walk {M : ℕ} (hM : 2 ≤ M) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ < 2 * M) (hi₂ : i₂ < 2 * M) (hj₁ : j₁ ≤ 1) (hj₂ : j₂ ≤ 1) :
    ∃ w : (elemWallAdj (2 * M) (2 * M)).Walk
      (gridVertex (2 * (2 * M)) i₁ j₁) (gridVertex (2 * (2 * M)) i₂ j₂),
      ∀ x ∈ w.support, ∃ i j, min i₁ i₂ ≤ i ∧ i ≤ max i₁ i₂ ∧ j ≤ 1 ∧
        x = gridVertex (2 * (2 * M)) i j := by
  have hnc_left : ∀ i j, i < 2 * M → j ≤ 1 → isElemWallCorner (2 * M) (2 * M) i j = false := by
    intro i j _ _; rw [isElemWallCorner_eq_false_iff]
    have hpar : (2 * M) % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte]; omega
  suffices h : ∀ d i₁ i₂ j₁ j₂, i₁ < 2 * M → i₂ < 2 * M → j₁ ≤ 1 → j₂ ≤ 1 →
      Int.natAbs ((i₁ : ℤ) - i₂) = d →
      ∃ w : (elemWallAdj (2 * M) (2 * M)).Walk
        (gridVertex (2 * (2 * M)) i₁ j₁) (gridVertex (2 * (2 * M)) i₂ j₂),
        ∀ x ∈ w.support, ∃ i j, min i₁ i₂ ≤ i ∧ i ≤ max i₁ i₂ ∧ j ≤ 1 ∧
          x = gridVertex (2 * (2 * M)) i j from
    h _ i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ rfl
  intro d
  induction d with
  | zero =>
    intro a b ja jb ha _ hja hjb hd
    have hab : a = b := by omega
    subst hab
    obtain ⟨w, hw⟩ := elemWall_horiz_walk hM ha (by omega : ja < 4 * M) (by omega : jb < 4 * M)
      (fun j _ h2 => hnc_left a j ha (by omega))
    refine ⟨w, fun x hx => ?_⟩
    obtain ⟨j, _, h2, rfl⟩ := hw x hx
    exact ⟨a, j, by omega, by omega, by omega, rfl⟩
  | succ d ih =>
    intro a b ja jb ha hb hja hjb hd
    by_cases hlt : a < b
    · let jp := a % 2
      have hjp : jp ≤ 1 := by omega
      obtain ⟨wh, hwh⟩ := elemWall_horiz_walk hM ha (by omega : ja < 4 * M) (by omega : jp < 4 * M)
        (fun j _ h2 => hnc_left a j ha (by omega))
      have hv : (elemWallAdj (2 * M) (2 * M)).Adj
          (gridVertex (2 * (2 * M)) a jp) (gridVertex (2 * (2 * M)) (a + 1) jp) :=
        ⟨a, jp, a + 1, jp, rfl, rfl, ha, by omega, by omega, by omega,
          hnc_left a jp ha hjp, hnc_left (a + 1) jp (by omega) hjp,
          Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩⟩
      obtain ⟨wr, hwr⟩ := ih (a + 1) b jp jb (by omega) hb hjp hjb (by omega)
      refine ⟨wh.append (.cons hv wr), fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · obtain ⟨j, _, h2', rfl⟩ := hwh x h1
        exact ⟨a, j, by omega, by omega, by omega, rfl⟩
      · have hx' : x ∈ wr.support := by
          simpa [SimpleGraph.Walk.support_cons] using h2
        obtain ⟨i, j, hi1, hi2, hj', rfl⟩ := hwr x hx'
        exact ⟨i, j, by omega, by omega, hj', rfl⟩
    · have hgt : b < a := by omega
      let jp := (a - 1) % 2
      have hjp : jp ≤ 1 := by omega
      obtain ⟨wh, hwh⟩ := elemWall_horiz_walk hM ha (by omega : ja < 4 * M) (by omega : jp < 4 * M)
        (fun j _ h2 => hnc_left a j ha (by omega))
      have hv : (elemWallAdj (2 * M) (2 * M)).Adj
          (gridVertex (2 * (2 * M)) a jp) (gridVertex (2 * (2 * M)) (a - 1) jp) :=
        ⟨a, jp, a - 1, jp, rfl, rfl, ha, by omega, by omega, by omega,
          hnc_left a jp ha hjp, hnc_left (a - 1) jp (by omega) hjp,
          Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩⟩
      obtain ⟨wr, hwr⟩ := ih (a - 1) b jp jb (by omega) hb hjp hjb (by omega)
      refine ⟨wh.append (.cons hv wr), fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · obtain ⟨j, _, h2', rfl⟩ := hwh x h1
        exact ⟨a, j, by omega, by omega, by omega, rfl⟩
      · have hx' : x ∈ wr.support := by
          simpa [SimpleGraph.Walk.support_cons] using h2
        obtain ⟨i, j, hi1, hi2, hj', rfl⟩ := hwr x hx'
        exact ⟨i, j, by omega, by omega, hj', rfl⟩

/-- Vertical zigzag walk in the right border (`j ∈ {4M - 2, 4M - 1}`, excluding the two deleted
corners `(0, 4M - 1)` and `(2M - 1, 4M - 1)`) from `(i₁, 4M - 2)` to `(i₂, 4M - 2)`. -/
private lemma elemWall_rightCol_walk {M : ℕ} (hM : 2 ≤ M) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < 2 * M) (hi₂ : i₂ < 2 * M) :
    ∃ w : (elemWallAdj (2 * M) (2 * M)).Walk
      (gridVertex (2 * (2 * M)) i₁ (4 * M - 2)) (gridVertex (2 * (2 * M)) i₂ (4 * M - 2)),
      ∀ x ∈ w.support, ∃ i j, min i₁ i₂ ≤ i ∧ i ≤ max i₁ i₂ ∧ 4 * M - 2 ≤ j ∧ j < 4 * M ∧
        x = gridVertex (2 * (2 * M)) i j := by
  have hnc_r : ∀ i j, i < 2 * M → 4 * M - 2 ≤ j → j < 4 * M →
      (j = 4 * M - 1 → 0 < i ∧ i + 1 < 2 * M) → isElemWallCorner (2 * M) (2 * M) i j = false := by
    intro i j _ _ _ hok
    rw [isElemWallCorner_eq_false_iff]
    have hpar : (2 * M) % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have := hok (by omega); omega
    · have := hok (by omega); omega
  suffices h : ∀ d i₁ i₂, i₁ < 2 * M → i₂ < 2 * M → Int.natAbs ((i₁ : ℤ) - i₂) = d →
      ∃ w : (elemWallAdj (2 * M) (2 * M)).Walk
        (gridVertex (2 * (2 * M)) i₁ (4 * M - 2)) (gridVertex (2 * (2 * M)) i₂ (4 * M - 2)),
        ∀ x ∈ w.support, ∃ i j, min i₁ i₂ ≤ i ∧ i ≤ max i₁ i₂ ∧ 4 * M - 2 ≤ j ∧ j < 4 * M ∧
          x = gridVertex (2 * (2 * M)) i j from
    h _ i₁ i₂ hi₁ hi₂ rfl
  intro d
  induction d with
  | zero =>
    intro a b _ _ hd
    have hab : a = b := by omega
    subst hab
    exact ⟨.nil, fun x hx => by simp at hx; exact ⟨a, 4 * M - 2, by omega, by omega, by omega, by omega, hx⟩⟩
  | succ d ih =>
    intro a b ha hb hd
    by_cases hlt : a < b
    · by_cases hpar : a % 2 = 0
      · -- Even row `a`: direct vertical edge `(a, 4M - 2) — (a + 1, 4M - 2)`!
        have hv : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) a (4 * M - 2)) (gridVertex (2 * (2 * M)) (a + 1) (4 * M - 2)) :=
          ⟨a, 4 * M - 2, a + 1, 4 * M - 2, rfl, rfl, ha, by omega, by omega, by omega,
            hnc_r a (4 * M - 2) ha (by omega) (by omega) (by omega),
            hnc_r (a + 1) (4 * M - 2) (by omega) (by omega) (by omega) (by omega),
            Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩⟩
        obtain ⟨wr, hwr⟩ := ih (a + 1) b (by omega) hb (by omega)
        refine ⟨.cons hv wr, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨a, 4 * M - 2, by omega, by omega, by omega, by omega, rfl⟩
        · obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := hwr x hx'
          exact ⟨i, j, by omega, by omega, hj1, hj2, rfl⟩
      · -- Odd row `a` with `a < b < 2M`: since `a` is odd and `2M` is even, `0 < a` and `a + 1 < 2M`
        have hstep1 : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) a (4 * M - 2)) (gridVertex (2 * (2 * M)) a (4 * M - 1)) :=
          ⟨a, 4 * M - 2, a, 4 * M - 1, rfl, rfl, ha, by omega, ha, by omega,
            hnc_r a (4 * M - 2) ha (by omega) (by omega) (by omega),
            hnc_r a (4 * M - 1) ha (by omega) (by omega) (by omega),
            Or.inl ⟨rfl, Or.inl (by omega)⟩⟩
        have hstep2 : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) a (4 * M - 1)) (gridVertex (2 * (2 * M)) (a + 1) (4 * M - 1)) :=
          ⟨a, 4 * M - 1, a + 1, 4 * M - 1, rfl, rfl, ha, by omega, by omega, by omega,
            hnc_r a (4 * M - 1) ha (by omega) (by omega) (by omega),
            hnc_r (a + 1) (4 * M - 1) (by omega) (by omega) (by omega) (by omega),
            Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩⟩
        have hstep3 : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) (a + 1) (4 * M - 1)) (gridVertex (2 * (2 * M)) (a + 1) (4 * M - 2)) :=
          ⟨a + 1, 4 * M - 1, a + 1, 4 * M - 2, rfl, rfl, by omega, by omega, by omega, by omega,
            hnc_r (a + 1) (4 * M - 1) (by omega) (by omega) (by omega) (by omega),
            hnc_r (a + 1) (4 * M - 2) (by omega) (by omega) (by omega) (by omega),
            Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
        obtain ⟨wr, hwr⟩ := ih (a + 1) b (by omega) hb (by omega)
        refine ⟨.cons hstep1 (.cons hstep2 (.cons hstep3 wr)), fun x hx => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx'
        · exact ⟨a, 4 * M - 2, by omega, by omega, by omega, by omega, rfl⟩
        · exact ⟨a, 4 * M - 1, by omega, by omega, by omega, by omega, rfl⟩
        · exact ⟨a + 1, 4 * M - 1, by omega, by omega, by omega, by omega, rfl⟩
        · obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := hwr x hx'
          exact ⟨i, j, by omega, by omega, hj1, hj2, rfl⟩
    · have hgt : b < a := by omega
      by_cases hpar : (a - 1) % 2 = 0
      · have hv : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) a (4 * M - 2)) (gridVertex (2 * (2 * M)) (a - 1) (4 * M - 2)) :=
          ⟨a, 4 * M - 2, a - 1, 4 * M - 2, rfl, rfl, ha, by omega, by omega, by omega,
            hnc_r a (4 * M - 2) ha (by omega) (by omega) (by omega),
            hnc_r (a - 1) (4 * M - 2) (by omega) (by omega) (by omega) (by omega),
            Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩⟩
        obtain ⟨wr, hwr⟩ := ih (a - 1) b (by omega) hb (by omega)
        refine ⟨.cons hv wr, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨a, 4 * M - 2, by omega, by omega, by omega, by omega, rfl⟩
        · obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := hwr x hx'
          exact ⟨i, j, by omega, by omega, hj1, hj2, rfl⟩
      · -- `(a - 1)` is odd, so `a` is even (`2 ≤ a < 2M`, `a + 1 < 2M`, `0 < a - 1`, `a - 1 + 1 < 2M`).
        have hstep1 : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) a (4 * M - 2)) (gridVertex (2 * (2 * M)) a (4 * M - 1)) :=
          ⟨a, 4 * M - 2, a, 4 * M - 1, rfl, rfl, ha, by omega, ha, by omega,
            hnc_r a (4 * M - 2) ha (by omega) (by omega) (by omega),
            hnc_r a (4 * M - 1) ha (by omega) (by omega) (by omega),
            Or.inl ⟨rfl, Or.inl (by omega)⟩⟩
        have hstep2 : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) a (4 * M - 1)) (gridVertex (2 * (2 * M)) (a - 1) (4 * M - 1)) :=
          ⟨a, 4 * M - 1, a - 1, 4 * M - 1, rfl, rfl, ha, by omega, by omega, by omega,
            hnc_r a (4 * M - 1) ha (by omega) (by omega) (by omega),
            hnc_r (a - 1) (4 * M - 1) (by omega) (by omega) (by omega) (by omega),
            Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩⟩
        have hstep3 : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) (a - 1) (4 * M - 1)) (gridVertex (2 * (2 * M)) (a - 1) (4 * M - 2)) :=
          ⟨a - 1, 4 * M - 1, a - 1, 4 * M - 2, rfl, rfl, by omega, by omega, by omega, by omega,
            hnc_r (a - 1) (4 * M - 1) (by omega) (by omega) (by omega) (by omega),
            hnc_r (a - 1) (4 * M - 2) (by omega) (by omega) (by omega) (by omega),
            Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
        obtain ⟨wr, hwr⟩ := ih (a - 1) b (by omega) hb (by omega)
        refine ⟨.cons hstep1 (.cons hstep2 (.cons hstep3 wr)), fun x hx => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx'
        · exact ⟨a, 4 * M - 2, by omega, by omega, by omega, by omega, rfl⟩
        · exact ⟨a, 4 * M - 1, by omega, by omega, by omega, by omega, rfl⟩
        · exact ⟨a - 1, 4 * M - 1, by omega, by omega, by omega, by omega, rfl⟩
        · obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := hwr x hx'
          exact ⟨i, j, by omega, by omega, hj1, hj2, rfl⟩

private lemma walk_cast_ends_support {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (ha ▸ hb ▸ w : G.Walk a' b').support = w.support := by
  subst ha; subst hb; rfl

private lemma walk_cast_ends_isPath {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) (hw : w.IsPath) :
    (ha ▸ hb ▸ w : G.Walk a' b').IsPath := by
  subst ha; subst hb; exact hw

private lemma mem_path_inner_of_ne_ends' {P : Path} (hne : P.verts ≠ []) {x : ℕ}
    (hx : x ∈ P.verts) (hf : x ≠ P.first) (hl : x ≠ P.last) : x ∈ P.inner := by
  obtain ⟨a, l, h1⟩ := List.exists_cons_of_ne_nil hne
  have hfa : P.first = a := by simp [Path.first, h1]
  have hy_tail : x ∈ l := by
    rw [h1, List.mem_cons] at hx
    exact hx.resolve_left (hfa ▸ hf)
  have htail_ne : l ≠ [] := fun hnil => by rw [hnil] at hy_tail; cases hy_tail
  have hgetLastD : ∀ (xs : List ℕ) (hxs : xs ≠ []), xs.getLastD 0 = xs.getLast hxs := by
    intro xs
    induction xs with
    | nil => intro h; exact (h rfl).elim
    | cons u us ih =>
      intro _
      cases us with
      | nil => rfl
      | cons v vs => exact ih (List.cons_ne_nil v vs)
  have hl_last : l.getLast htail_ne = P.last := by
    unfold Path.last
    rw [h1, hgetLastD (a :: l) (List.cons_ne_nil a l), List.getLast_cons htail_ne]
  have hsplit : l.dropLast ++ [l.getLast htail_ne] = l := List.dropLast_append_getLast htail_ne
  rw [← hsplit, hl_last, List.mem_append, List.mem_singleton] at hy_tail
  have hdl : x ∈ l.dropLast := hy_tail.resolve_right hl
  unfold Path.inner
  rw [h1, List.tail_cons]
  exact hdl

/-- Build an exact walk in `W.compassGraph` along the vertex list of a valid path `P` whose
vertices lie in `W.compassVerts`. -/
private lemma compass_walk_of_path {G : Graph} {h r : ℕ} (W : Wall G h r)
    (vs es : List ℕ) (hne : vs ≠ []) (hnd : vs.Nodup) (hlen : es.length + 1 = vs.length)
    (hsub : ∀ x ∈ vs, x ∈ W.compassVerts)
    (hedge : ∀ i : Fin es.length, ∃ hm : es[i] < G.m,
      Joins (G.edge ⟨es[i], hm⟩) (vs.getD i.1 0) (vs.getD (i.1 + 1) 0)) :
    ∃ w : W.compassGraph.adj.Walk (vs.headD 0) (vs.getLastD 0), w.support = vs := by
  induction vs generalizing es with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      exact ⟨.nil, rfl⟩
    | cons b l' =>
      cases es with
      | nil => simp at hlen
      | cons e es' =>
        have hnd_tail : (b :: l').Nodup := (List.nodup_cons.mp hnd).2
        have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        obtain ⟨he_lt, he_joins⟩ := hedge ⟨0, by simp⟩
        have he_joins' : Joins (G.edge ⟨e, he_lt⟩) a b := by simpa using he_joins
        have ha_c : a ∈ W.compassVerts := hsub a (List.mem_cons_self ..)
        have hb_c : b ∈ W.compassVerts := hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hadj_ab : W.compassGraph.adj.Adj a b := by
          refine ⟨hab_ne, G.edge ⟨e, he_lt⟩, ?_, he_joins'⟩
          rw [W.compassGraph_edge_mem_iff]
          refine ⟨⟨e, he_lt⟩, rfl, ?_, ?_⟩
          · rcases he_joins' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.symm ▸ ha_c; exact h1.symm ▸ hb_c]
          · rcases he_joins' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2.symm ▸ hb_c; exact h2.symm ▸ ha_c]
        have hlen' : es'.length + 1 = (b :: l').length := by
          simp only [List.length_cons] at hlen ⊢; omega
        obtain ⟨w', hw'⟩ := ih es' (List.cons_ne_nil b l') hnd_tail hlen'
          (fun x hx => hsub x (List.mem_cons_of_mem a hx))
          (fun i => by
            obtain ⟨hlt', hj'⟩ := hedge ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
            exact ⟨hlt', by simpa using hj'⟩)
        let hcons_w : W.compassGraph.adj.Walk ((a :: b :: l').headD 0) ((b :: l').getLastD 0) :=
          SimpleGraph.Walk.cons hadj_ab w'
        have hlast_eq : (a :: b :: l').getLastD 0 = (b :: l').getLastD 0 := rfl
        refine ⟨hlast_eq.symm ▸ hcons_w, ?_⟩
        have hsp_cast := walk_cast_ends_support (rfl : (a :: b :: l').headD 0 = (a :: b :: l').headD 0)
          hlast_eq.symm hcons_w
        have hsp_cons : hcons_w.support = a :: w'.support := rfl
        exact hsp_cast.trans (hsp_cons.trans (by rw [hw']))

/-- Every edge of `W.subdiv` gives a walk in `W.compassGraph` between its branch-vertex images
supported on `(W.subdiv.edgePath s(u, v)).verts`. -/
private lemma wall_subdiv_edge_walk {G : Graph} {h r : ℕ} (_hh : 2 ≤ h) (_hr : 2 ≤ r)
    (W : Wall G h r) {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) :
    ∃ w : W.compassGraph.adj.Walk (W.subdiv.vertMap u) (W.subdiv.vertMap v),
      ∀ x ∈ w.support, x ∈ (W.subdiv.edgePath s(u, v)).verts := by
  set P := W.subdiv.edgePath s(u, v)
  obtain ⟨hP, hends⟩ := W.subdiv.edgePath_valid u hu v hv hadj
  obtain ⟨w0, hw_sp⟩ := compass_walk_of_path W P.verts P.edges hP.1 hP.2.1 hP.2.2.1
    (fun x hx => W.verts_subset_compassVerts (Or.inr ⟨u, hu, v, hv, hadj, hx⟩))
    (fun i => let ⟨hlt, _, hj⟩ := hP.2.2.2.2 i; ⟨hlt, hj⟩)
  let w : W.compassGraph.adj.Walk P.first P.last := w0
  rcases hends with ⟨hf, hl⟩ | ⟨hf, hl⟩
  · refine ⟨hf ▸ hl ▸ w, fun x hx => ?_⟩
    rw [walk_cast_ends_support hf hl w] at hx
    exact hw_sp ▸ hx
  · refine ⟨hl ▸ hf ▸ w.reverse, fun x hx => ?_⟩
    rw [walk_cast_ends_support hl hf w.reverse, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hx
    exact hw_sp ▸ hx

/-- Lifting any walk in `elemWallAdj h r` to a walk in `W.compassGraph` staying inside the
subdivision paths of the edges traversed by the elementary walk. -/
private lemma wall_lift_elem_walk {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {u v : ℕ} (w : (elemWallAdj h r).Walk u v) :
    ∃ wG : W.compassGraph.adj.Walk (W.subdiv.vertMap u) (W.subdiv.vertMap v),
      ∀ x ∈ wG.support,
        (∃ a ∈ w.support, x = W.subdiv.vertMap a) ∨
        (∃ a b, s(a, b) ∈ w.edges ∧ (elemWallAdj h r).Adj a b ∧
          x ∈ (W.subdiv.edgePath s(a, b)).verts) := by
  have hadj_mem : ∀ {a b : ℕ}, (elemWallAdj h r).Adj a b →
      a ∈ elemWallVerts h r ∧ b ∈ elemWallVerts h r := by
    rintro a b ⟨i₁, j₁, i₂, j₂, rfl, rfl, h1, h2, h3, h4, hc1, hc2, _⟩
    exact ⟨gridVertex_mem_elemWallVerts h1 h2 hc1, gridVertex_mem_elemWallVerts h3 h4 hc2⟩
  induction w with
  | @nil a =>
    exact ⟨.nil, fun x hx => by simp at hx; exact Or.inl ⟨a, by simp, hx⟩⟩
  | @cons a b c hab rest ih =>
    obtain ⟨ha, hb⟩ := hadj_mem hab
    obtain ⟨w1, hw1⟩ := wall_subdiv_edge_walk hh hr W ha hb hab
    obtain ⟨w2, hw2⟩ := ih
    refine ⟨w1.append w2, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact Or.inr ⟨a, b, by simp [SimpleGraph.Walk.edges_cons], hab, hw1 x h1⟩
    · rcases hw2 x (List.mem_of_mem_tail h2) with ⟨d, hd, rfl⟩ | ⟨d, e, hde, hade, hxm⟩
      · exact Or.inl ⟨d, List.mem_cons_of_mem a hd, rfl⟩
      · exact Or.inr ⟨d, e, by simp [SimpleGraph.Walk.edges_cons, hde], hade, hxm⟩

/-- Prefix of an edge-path `P` from `W.subdiv.vertMap u` to any internal vertex `x ∈ P.inner`,
staying inside `{W.subdiv.vertMap u} ∪ P.inner`. -/
private lemma wall_inner_reach_endpoint {G : Graph} {h r : ℕ} (_hh : 2 ≤ h) (_hr : 2 ≤ r)
    (W : Wall G h r) {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) {x : ℕ} (hx : x ∈ (W.subdiv.edgePath s(u, v)).inner) :
    ∃ w : W.compassGraph.adj.Walk (W.subdiv.vertMap u) x,
      ∀ y ∈ w.support, y = W.subdiv.vertMap u ∨ y ∈ (W.subdiv.edgePath s(u, v)).inner := by
  set P := W.subdiv.edgePath s(u, v)
  obtain ⟨hP, hends⟩ := W.subdiv.edgePath_valid u hu v hv hadj
  obtain ⟨wP0, hwP_sp⟩ := compass_walk_of_path W P.verts P.edges hP.1 hP.2.1 hP.2.2.1
    (fun z hz => W.verts_subset_compassVerts (Or.inr ⟨u, hu, v, hv, hadj, hz⟩))
    (fun i => let ⟨hlt, _, hj⟩ := hP.2.2.2.2 i; ⟨hlt, hj⟩)
  let wP : W.compassGraph.adj.Walk P.first P.last := wP0
  have hwP_sp' : wP.support = P.verts := hwP_sp
  have hx_in_P : x ∈ P.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
  have hndP : P.verts.Nodup := hP.2.1
  have htake : ∀ (wDir : W.compassGraph.adj.Walk (W.subdiv.vertMap u) (W.subdiv.vertMap v)),
      wDir.IsPath → (∀ y, y ∈ wDir.support ↔ y ∈ P.verts) →
      ∃ w : W.compassGraph.adj.Walk (W.subdiv.vertMap u) x,
        ∀ y ∈ w.support, y = W.subdiv.vertMap u ∨ y ∈ P.inner := by
    intro wDir hwDir_path hwDir_iff
    have hx_supp : x ∈ wDir.support := (hwDir_iff x).mpr hx_in_P
    refine ⟨wDir.takeUntil x hx_supp, fun y hy => ?_⟩
    by_cases hyu : y = W.subdiv.vertMap u
    · exact Or.inl hyu
    · right
      have hy_supp : y ∈ wDir.support := SimpleGraph.Walk.support_takeUntil_subset_support wDir hx_supp hy
      have hyP : y ∈ P.verts := (hwDir_iff y).mp hy_supp
      have hne_v : y ≠ W.subdiv.vertMap v := by
        intro hyv
        subst hyv
        have hxv : x ≠ W.subdiv.vertMap v := fun hxv =>
          W.subdiv.inner_disjoint_verts u hu v hv hadj v hv (hxv ▸ hx)
        have hsp := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec wDir hx_supp)
        have hnd := hsp.symm ▸ hwDir_path.support_nodup
        rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        have hv_drop : W.subdiv.vertMap v ∈ (wDir.dropUntil x hx_supp).support.tail := by
          cases hd : (wDir.dropUntil x hx_supp).support with
          | nil => exact absurd hd (SimpleGraph.Walk.support_ne_nil _)
          | cons a l =>
            have ha : a = x := by
              have hh := SimpleGraph.Walk.head_support (wDir.dropUntil x hx_supp)
              have h' : (a :: l).head (List.cons_ne_nil a l) = x := by simpa [hd] using hh
              exact h'
            have hmem_end : W.subdiv.vertMap v ∈ a :: l :=
              hd ▸ SimpleGraph.Walk.end_mem_support (wDir.dropUntil x hx_supp)
            rw [List.mem_cons] at hmem_end
            rw [List.tail_cons]
            exact hmem_end.resolve_left (ha.symm ▸ hxv.symm)
        exact hnd.2.2 _ hy _ hv_drop rfl
      rcases hends with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · exact mem_path_inner_of_ne_ends' hP.1 hyP (hf.symm ▸ hyu) (hl.symm ▸ hne_v)
      · exact mem_path_inner_of_ne_ends' hP.1 hyP (hf.symm ▸ hne_v) (hl.symm ▸ hyu)
  rcases hends with ⟨hf, hl⟩ | ⟨hf, hl⟩
  · refine htake (hf ▸ hl ▸ wP)
      (walk_cast_ends_isPath hf hl wP (by rw [SimpleGraph.Walk.isPath_def, hwP_sp']; exact hndP))
      (fun y => by rw [walk_cast_ends_support hf hl wP, hwP_sp'])
  · refine htake (hl ▸ hf ▸ wP.reverse)
      (walk_cast_ends_isPath hl hf wP.reverse (by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_reverse, hwP_sp']
        exact List.nodup_reverse.mpr hndP))
      (fun y => by rw [walk_cast_ends_support hl hf wP.reverse, SimpleGraph.Walk.support_reverse,
        List.mem_reverse, hwP_sp'])

public section

/-- Given a `(2M) × (2M)` wall `W` (`4 ≤ M`) in a valid graph `G`, a `4`-linked bag `B` of
`W.compassSociety`, and a `PlaneGraph` `Γ` realizing the torso `(B, setTorso W.compassGraph B)`
with outer face `W.cornerList`, there exists an `M × M` `GridPartition` of `Γ` covering all of
`Γ.verts` in which every vertex of `W.perimeterVerts ∩ B` lies in an outer-cycle cell
(`r = 0 ∨ r = M - 1 ∨ c = 0 ∨ c = M - 1`). -/
theorem gridPartition_of_wall_linkedBag {G : Graph} (hG : G.IsValid) {M : ℕ} (hM : 4 ≤ M)
    (W : Wall G (2 * M) (2 * M)) {B : Finset ℕ}
    (hB : IsLinkedBag W.compassGraph W.cornerList.toFinset B 4)
    (Γ : PlaneGraph) (hΓV : Γ.verts = B) (hΓA : Γ.adj = setTorso W.compassGraph B)
    (hΓO : ∀ v, Γ.OnOuterFace v ↔ v ∈ W.cornerList) :
    ∃ GP : GridPartition Γ M M,
      (∀ v ∈ Γ.verts, ∃ r c : Fin M, v ∈ GP.cell r c) ∧
      (∀ v ∈ W.perimeterVerts, v ∈ B →
        ∃ r c : Fin M, (r.1 = 0 ∨ r.1 = M - 1 ∨ c.1 = 0 ∨ c.1 = M - 1) ∧ v ∈ GP.cell r c) ∧
      (∀ w ∈ W.perimeterVerts, w ∉ B →
        ∃ r c : Fin M, (r.1 = 0 ∨ r.1 = M - 1 ∨ c.1 = 0 ∨ c.1 = M - 1) ∧
          ∃ b ∈ GP.cell r c, b ∈ omittedCompNbrs W.compassGraph B w) := by
  have h2M : 2 ≤ 2 * M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hKvalid : W.compassGraph.IsValid := W.compassGraph_isValid hG
  -- Define the raw wall block `Q r c : Finset ℕ` covering `blockVerts M r c`, intra-block edge
  -- paths, and internal vertices of inter-block edge paths whose smaller block is `(r, c)`.
  let Q (r c : Fin M) : Finset ℕ :=
    (Finset.range G.n).filter fun x =>
      (∃ u ∈ wallBlockVerts M r c, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ wallBlockVerts M r c, ∃ v ∈ wallBlockVerts M r c,
        (elemWallAdj (2 * M) (2 * M)).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts) ∨
      (∃ u ∈ wallBlockVerts M r c, ∃ r' c' : Fin M, ∃ v ∈ wallBlockVerts M r' c',
        blockLt (r, c) (r', c') ∧ (elemWallAdj (2 * M) (2 * M)).Adj u v ∧
        x ∈ (W.subdiv.edgePath s(u, v)).inner)
  have hQ_sub_range : ∀ r c, Q r c ⊆ Finset.range W.compassGraph.n := fun r c x hx =>
    (Finset.mem_filter.mp hx).1
  have hQ_sub_W : ∀ r c, ∀ x ∈ Q r c, x ∈ W.verts := by
    intro r c x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hm⟩ |
      ⟨u, hu, r', c', v, hv, _, hadj, hm⟩
    · exact Or.inl ⟨u, (Finset.mem_filter.mp hu).1, rfl⟩
    · exact Or.inr ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, hadj, hm⟩
    · exact Or.inr ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, hadj,
        List.mem_of_mem_tail (List.mem_of_mem_dropLast hm)⟩
  -- Every vertex of `elemWallVerts` has its image in `Q (blockOfVert u)`.
  have hvert_in_Q : ∀ r c, ∀ u ∈ wallBlockVerts M r c, W.subdiv.vertMap u ∈ Q r c := fun r c u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt u (Finset.mem_filter.mp hu).1),
      Or.inl ⟨u, hu, rfl⟩⟩
  -- Pairwise disjointness of `Q r c`.
  have hQ_disj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (Q r₁ c₁) (Q r₂ c₂) := by
    intro r₁ c₁ r₂ c₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    -- Classify every `x ∈ Q r c` as either a branch vertex `vertMap u` (`u ∈ wallBlockVerts M r c`)
    -- or an internal vertex of a unique edge `s(u, v)` with `min (block u) (block v) = (r, c)`.
    have hclass : ∀ r c, x ∈ Q r c →
        (∃ u ∈ wallBlockVerts M r c, x = W.subdiv.vertMap u) ∨
        (∃ u v, u ∈ elemWallVerts (2 * M) (2 * M) ∧ v ∈ elemWallVerts (2 * M) (2 * M) ∧
          (elemWallAdj (2 * M) (2 * M)).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner ∧
          ((blockOfVert M hM1 u = (r, c) ∧ blockOfVert M hM1 v = (r, c)) ∨
           (blockOfVert M hM1 u = (r, c) ∧ blockLt (r, c) (blockOfVert M hM1 v)))) := by
      intro r c hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hm⟩ |
        ⟨u, hu, r', c', v, hv, hlt, hadj, hm⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · by_cases hxu : x = W.subdiv.vertMap u
        · exact Or.inl ⟨u, hu, hxu⟩
        · by_cases hxv : x = W.subdiv.vertMap v
          · exact Or.inl ⟨v, hv, hxv⟩
          · have hP := W.subdiv.edgePath_valid u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
            have hne_f : x ≠ (W.subdiv.edgePath s(u, v)).first := by
              rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
            have hne_l : x ≠ (W.subdiv.edgePath s(u, v)).last := by
              rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
            have hinn : x ∈ (W.subdiv.edgePath s(u, v)).inner :=
              mem_path_inner_of_ne_ends' hP.1.1 hm hne_f hne_l
            exact Or.inr ⟨u, v, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hadj, hinn,
              Or.inl ⟨blockOfVert_eq_of_mem hM1 hu, blockOfVert_eq_of_mem hM1 hv⟩⟩
      · exact Or.inr ⟨u, v, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hadj, hm,
          Or.inr ⟨blockOfVert_eq_of_mem hM1 hu, by rw [blockOfVert_eq_of_mem hM1 hv]; exact hlt⟩⟩
    rcases hclass r₁ c₁ hx₁ with ⟨u₁, hu₁, rfl⟩ | ⟨u₁, v₁, hu₁, hv₁, ha₁, hi₁, hb₁⟩ <;>
      rcases hclass r₂ c₂ hx₂ with ⟨u₂, hu₂, heq⟩ | ⟨u₂, v₂, hu₂, hv₂, ha₂, hi₂, hb₂⟩
    · have hu_eq := W.subdiv.vertMap_inj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1 heq
      subst hu_eq
      exact hne ((blockOfVert_eq_of_mem hM1 hu₁).symm.trans (blockOfVert_eq_of_mem hM1 hu₂))
    · exact W.subdiv.inner_disjoint_verts u₂ hu₂ v₂ hv₂ ha₂ u₁ (Finset.mem_filter.mp hu₁).1 hi₂
    · exact W.subdiv.inner_disjoint_verts u₁ hu₁ v₁ hv₁ ha₁ u₂ (Finset.mem_filter.mp hu₂).1 (heq ▸ hi₁)
    · have hsym : s(u₁, v₁) = s(u₂, v₂) := by
        by_contra hne_s
        exact W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ ha₁ u₂ hu₂ v₂ hv₂ ha₂ hne_s x hi₁
          (List.mem_of_mem_tail (List.mem_of_mem_dropLast hi₂))
      have hlt_asym : ∀ p q : Fin M × Fin M, blockLt p q → ¬ blockLt q p := by
        rintro p q (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;> omega
      have hlt_irrefl : ∀ p : Fin M × Fin M, ¬ blockLt p p := by
        rintro p (h | ⟨_, h⟩) <;> omega
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hb₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hb₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact hne (h1a.symm.trans h2a)
        · exact hne (h1a.symm.trans h2a)
        · exact hne (h1a.symm.trans h2a)
        · exact hne (h1a.symm.trans h2a)
      · rcases hb₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hb₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact hne (h1a.symm.trans h2b)
        · rw [h1a] at h2b; rw [h1b] at h2a; rw [h2a] at h2b; exact hlt_irrefl _ h2b
        · rw [h2a] at h1b; rw [h2b] at h1a; rw [h1a] at h1b; exact hlt_irrefl _ h1b
        · rw [h1a] at h2b; rw [h2a] at h1b; exact hlt_asym _ _ h1b h2b
  -- Every `W.perimeterVerts` vertex lies in `Q r c` for an outer-cycle `(r, c)`.
  have hper_outer : ∀ x ∈ W.perimeterVerts,
      ∃ r c : Fin M, (r.1 = 0 ∨ r.1 = M - 1 ∨ c.1 = 0 ∨ c.1 = M - 1) ∧ x ∈ Q r c := by
    have hout_block : ∀ u ∈ elemWallOuterBoundary (2 * M) (2 * M),
        let p := blockOfVert M hM1 u
        p.1.1 = 0 ∨ p.1.1 = M - 1 ∨ p.2.1 = 0 ∨ p.2.1 = M - 1 := by
      intro u hu
      obtain ⟨i, j, rfl, hi, hj, _, hside⟩ := (mem_elemWallOuterBoundary_iff h2M h2M).mp hu
      have h4M : 0 < 4 * M := by omega
      have heq : gridVertex (2 * (2 * M)) i j = gridVertex (4 * M) i j := by dsimp [gridVertex]; ring
      have hdiv : gridVertex (4 * M) i j / (4 * M) = i := by
        dsimp only [gridVertex]
        rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_div_left _ _ h4M,
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : gridVertex (4 * M) i j % (4 * M) = j := by
        dsimp only [gridVertex]
        rw [show i * (4 * M) + j = j + (4 * M) * i by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      dsimp only [blockOfVert]; rw [heq, hdiv, hmod]
      rcases hside with rfl | h | h | h <;> omega
    intro x hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hm⟩
    · have huV := elemWallOuterBoundary_subset_verts h2M h2M hu
      let p := blockOfVert M hM1 u
      exact ⟨p.1, p.2, hout_block u hu, hvert_in_Q p.1 p.2 u (mem_wallBlockVerts_blockOfVert hM1 huV)⟩
    · have huV := elemWallOuterBoundary_subset_verts h2M h2M hu
      have hvV := elemWallOuterBoundary_subset_verts h2M h2M hv
      by_cases hxu : x = W.subdiv.vertMap u
      · subst hxu
        let p := blockOfVert M hM1 u
        exact ⟨p.1, p.2, hout_block u hu, hvert_in_Q p.1 p.2 u (mem_wallBlockVerts_blockOfVert hM1 huV)⟩
      · by_cases hxv : x = W.subdiv.vertMap v
        · subst hxv
          let p := blockOfVert M hM1 v
          exact ⟨p.1, p.2, hout_block v hv, hvert_in_Q p.1 p.2 v (mem_wallBlockVerts_blockOfVert hM1 hvV)⟩
        · let pu := blockOfVert M hM1 u
          let pv := blockOfVert M hM1 v
          have huB := mem_wallBlockVerts_blockOfVert hM1 huV
          have hvB := mem_wallBlockVerts_blockOfVert hM1 hvV
          have hx_lt : x < G.n := W.verts_lt (Or.inr ⟨u, huV, v, hvV, hadj, hm⟩)
          by_cases hpeq : pu = pv
          · refine ⟨pu.1, pu.2, hout_block u hu, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, ?_⟩⟩
            exact Or.inr (Or.inl ⟨u, huB, v, hpeq ▸ hvB, hadj, hm⟩)
          · have hP := W.subdiv.edgePath_valid u huV v hvV hadj
            have hne_f : x ≠ (W.subdiv.edgePath s(u, v)).first := by
              rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
            have hne_l : x ≠ (W.subdiv.edgePath s(u, v)).last := by
              rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
            have hinn : x ∈ (W.subdiv.edgePath s(u, v)).inner :=
              mem_path_inner_of_ne_ends' hP.1.1 hm hne_f hne_l
            have htrich : blockLt pu pv ∨ blockLt pv pu := by
              rcases lt_trichotomy pu.1.1 pv.1.1 with h1 | h1 | h1
              · exact Or.inl (Or.inl h1)
              · rcases lt_trichotomy pu.2.1 pv.2.1 with h2 | h2 | h2
                · exact Or.inl (Or.inr ⟨h1, h2⟩)
                · exact (hpeq (Prod.ext (Fin.ext h1) (Fin.ext h2))).elim
                · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
              · exact Or.inr (Or.inl h1)
            rcases htrich with hlt | hlt
            · exact ⟨pu.1, pu.2, hout_block u hu,
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt,
                  Or.inr (Or.inr ⟨u, huB, pv.1, pv.2, v, hvB, hlt, hadj, hinn⟩)⟩⟩
            · exact ⟨pv.1, pv.2, hout_block v hv,
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt,
                  Or.inr (Or.inr ⟨v, hvB, pu.1, pu.2, u, huB, hlt, hadj.symm,
                    by rwa [Sym2.eq_swap]⟩)⟩⟩
  -- Every `Q r c` is connected in `W.compassGraph`.
  have hQ_conn : ∀ r c : Fin M, W.compassGraph.IsConnectedSet (Q r c : Set ℕ) := by
    intro r c
    -- First show `wallBlockVerts M r c` is connected in `elemWallAdj (2 * M) (2 * M)` via anchor
    -- `a0 = (2 * r.1, 4 * c.1)` (always non-corner!).
    have ha0_nc : isElemWallCorner (2 * M) (2 * M) (2 * r.1) (4 * c.1) = false := by
      rw [isElemWallCorner_eq_false_iff]; have hpar : (2 * M) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte]; omega
    let a0 : ℕ := gridVertex (2 * (2 * M)) (2 * r.1) (4 * c.1)
    have ha0_mem : a0 ∈ wallBlockVerts M r c := by
      rw [mem_wallBlockVerts_iff hM1]
      exact ⟨2 * r.1, 4 * c.1, by dsimp [a0, gridVertex]; ring, by omega, by omega, by omega, by omega, ha0_nc⟩
    have ha0_Q : W.subdiv.vertMap a0 ∈ Q r c := hvert_in_Q r c a0 ha0_mem
    -- Every `u ∈ wallBlockVerts M r c` reaches `a0` by a walk inside `wallBlockVerts M r c`.
    have hreach_a0_elem : ∀ u ∈ wallBlockVerts M r c,
        ∃ w : (elemWallAdj (2 * M) (2 * M)).Walk u a0, ∀ z ∈ w.support, z ∈ wallBlockVerts M r c := by
      intro u hu
      obtain ⟨i, j, rfl, hi1, hi2, hj1, hj2, hnc_ij⟩ := (mem_wallBlockVerts_iff hM1).mp hu
      have heq_g : gridVertex (4 * M) i j = gridVertex (2 * (2 * M)) i j := by dsimp [gridVertex]; ring
      rw [heq_g]
      have hnc_row : ∀ j', 4 * c.1 ≤ j' → j' ≤ j → isElemWallCorner (2 * M) (2 * M) i j' = false := by
        intro j' h1 h2
        rw [isElemWallCorner_eq_false_iff] at hnc_ij ⊢
        have hpar : (2 * M) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at hnc_ij ⊢
        omega
      obtain ⟨wh, hwh⟩ := elemWall_horiz_walk hM2 (show i < 2 * M by omega) (by omega : j < 4 * M)
        (by omega : 4 * c.1 < 4 * M) (fun j' h1 h2 => hnc_row j' (by omega) (by omega))
      by_cases hi_eq : i = 2 * r.1
      · subst hi_eq
        refine ⟨wh, fun z hz => ?_⟩
        obtain ⟨j', h1, h2, rfl⟩ := hwh z hz
        rw [mem_wallBlockVerts_iff hM1]
        exact ⟨2 * r.1, j', by dsimp [gridVertex]; ring, by omega, by omega, by omega, by omega,
          hnc_row j' (by omega) (by omega)⟩
      · have hi_odd : i = 2 * r.1 + 1 := by omega
        subst hi_odd
        have hnc_odd0 : isElemWallCorner (2 * M) (2 * M) (2 * r.1 + 1) (4 * c.1) = false :=
          hnc_row (4 * c.1) le_rfl hj1
        have hv_step : (elemWallAdj (2 * M) (2 * M)).Adj
            (gridVertex (2 * (2 * M)) (2 * r.1 + 1) (4 * c.1)) a0 :=
          ⟨2 * r.1 + 1, 4 * c.1, 2 * r.1, 4 * c.1, rfl, rfl, by omega, by omega, by omega, by omega,
            hnc_odd0, ha0_nc, Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩⟩
        refine ⟨wh.concat hv_step, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz' | rfl
        · obtain ⟨j', h1, h2, rfl⟩ := hwh z hz'
          rw [mem_wallBlockVerts_iff hM1]
          exact ⟨2 * r.1 + 1, j', by dsimp [gridVertex]; ring, by omega, by omega, by omega, by omega,
            hnc_row j' (by omega) (by omega)⟩
        · exact ha0_mem
    -- Lift `hreach_a0_elem` to `W.compassGraph.adj.induce (Q r c)`!
    have hreach_vertMap : ∀ u (hu : u ∈ wallBlockVerts M r c),
        (W.compassGraph.adj.induce (Q r c : Set ℕ)).Reachable
          ⟨W.subdiv.vertMap u, hvert_in_Q r c u hu⟩ ⟨W.subdiv.vertMap a0, ha0_Q⟩ := by
      intro u hu
      obtain ⟨w, hw⟩ := hreach_a0_elem u hu
      obtain ⟨wG, hwG⟩ := wall_lift_elem_walk h2M h2M W w
      have hsupp_in : ∀ x ∈ wG.support, x ∈ Q r c := fun x hx => by
        rcases hwG x hx with ⟨a, ha, rfl⟩ | ⟨a, b, hab_e, hab_adj, hxm⟩
        · exact hvert_in_Q r c a (hw a ha)
        · have ha_sp : a ∈ w.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges w hab_e
          have hb_sp : b ∈ w.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges w hab_e
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (W.verts_lt (Or.inr ⟨a, (Finset.mem_filter.mp (hw a ha_sp)).1, b,
              (Finset.mem_filter.mp (hw b hb_sp)).1, hab_adj, hxm⟩)),
            Or.inr (Or.inl ⟨a, hw a ha_sp, b, hw b hb_sp, hab_adj, hxm⟩)⟩
      -- Induce `wG` onto `(Q r c : Set ℕ)`.
      have hind : ∀ {s t : ℕ} (wg : W.compassGraph.adj.Walk s t) (hs : s ∈ Q r c) (ht : t ∈ Q r c),
          (∀ x ∈ wg.support, x ∈ Q r c) →
          (W.compassGraph.adj.induce (Q r c : Set ℕ)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
        intro s t wg
        induction wg with
        | nil => intro hs ht _; exact SimpleGraph.Reachable.refl _
        | @cons p q z hpq rest ihw =>
          intro hp hz hsp
          have hq : q ∈ Q r c := hsp q (List.mem_cons_of_mem p rest.start_mem_support)
          exact SimpleGraph.Adj.reachable (show (W.compassGraph.adj.induce (Q r c : Set ℕ)).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq)
            |>.trans (ihw hq hz fun x hx => hsp x (List.mem_cons_of_mem p hx))
      exact hind wG (hvert_in_Q r c u hu) ha0_Q hsupp_in
    -- Every `x ∈ Q r c` reaches `vertMap a0` inside `Q r c`.
    have hreach_all : ∀ x (hx : x ∈ Q r c),
        (W.compassGraph.adj.induce (Q r c : Set ℕ)).Reachable ⟨x, hx⟩ ⟨W.subdiv.vertMap a0, ha0_Q⟩ := by
      intro x hx
      have hind : ∀ {s t : ℕ} (wg : W.compassGraph.adj.Walk s t) (hs : s ∈ Q r c) (ht : t ∈ Q r c),
          (∀ y ∈ wg.support, y ∈ Q r c) →
          (W.compassGraph.adj.induce (Q r c : Set ℕ)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
        intro s t wg
        induction wg with
        | nil => intro hs ht _; exact SimpleGraph.Reachable.refl _
        | @cons p q z hpq rest ihw =>
          intro hp hz hsp
          have hq : q ∈ Q r c := hsp q (List.mem_cons_of_mem p rest.start_mem_support)
          exact SimpleGraph.Adj.reachable (show (W.compassGraph.adj.induce (Q r c : Set ℕ)).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq)
            |>.trans (ihw hq hz fun y hy => hsp y (List.mem_cons_of_mem p hy))
      rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hm⟩ |
        ⟨u, hu, r', c', v, hv, hlt, hadj, hm⟩
      · exact hreach_vertMap u hu
      · by_cases hxu : x = W.subdiv.vertMap u
        · subst hxu; exact hreach_vertMap u hu
        · by_cases hxv : x = W.subdiv.vertMap v
          · subst hxv; exact hreach_vertMap v hv
          · have hP := W.subdiv.edgePath_valid u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
            have hne_f : x ≠ (W.subdiv.edgePath s(u, v)).first := by
              rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
            have hne_l : x ≠ (W.subdiv.edgePath s(u, v)).last := by
              rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
            have hinn : x ∈ (W.subdiv.edgePath s(u, v)).inner :=
              mem_path_inner_of_ne_ends' hP.1.1 hm hne_f hne_l
            obtain ⟨w, hw⟩ := wall_inner_reach_endpoint h2M h2M W
              (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hadj hinn
            have hw_in : ∀ y ∈ w.support, y ∈ Q r c := fun y hy => by
              rcases hw y hy with rfl | hyi
              · exact hvert_in_Q r c u hu
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W.verts_lt
                  (Or.inr ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, hadj,
                    List.mem_of_mem_tail (List.mem_of_mem_dropLast hyi)⟩)),
                  Or.inr (Or.inl ⟨u, hu, v, hv, hadj,
                    List.mem_of_mem_tail (List.mem_of_mem_dropLast hyi)⟩)⟩
            exact (hind w (hvert_in_Q r c u hu) hx hw_in).symm.trans (hreach_vertMap u hu)
      · obtain ⟨w, hw⟩ := wall_inner_reach_endpoint h2M h2M W
          (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hadj hm
        have hw_in : ∀ y ∈ w.support, y ∈ Q r c := fun y hy => by
          rcases hw y hy with rfl | hyi
          · exact hvert_in_Q r c u hu
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W.verts_lt
              (Or.inr ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, hadj,
                List.mem_of_mem_tail (List.mem_of_mem_dropLast hyi)⟩)),
              Or.inr (Or.inr ⟨u, hu, r', c', v, hv, hlt, hadj, hyi⟩)⟩
        exact (hind w (hvert_in_Q r c u hu) hx hw_in).symm.trans (hreach_vertMap u hu)
    have : Nonempty (Q r c : Set ℕ) := ⟨⟨W.subdiv.vertMap a0, ha0_Q⟩⟩
    exact { preconnected := fun x y => (hreach_all x.1 x.2).trans (hreach_all y.1 y.2).symm }
  -- Every `Q r c ∩ B` is nonempty!
  have hQB_ne : ∀ r c : Fin M, (Q r c ∩ B).Nonempty := by
    intro r c
    have hcorners_B : ∀ k : Fin 4, W.corner k ∈ B := fun k => by
      apply hB.1
      rw [List.mem_toFinset]
      fin_cases k <;> simp [Wall.cornerList]
    have hpar2M : (2 * M) % 2 = 0 := by omega
    -- Corner blocks directly contain one of the 4 corners of `W` (which lie in `B`).
    by_cases h00 : r.1 = 0 ∧ c.1 = 0
    · refine ⟨W.corner 0, Finset.mem_inter.mpr ⟨?_, hcorners_B 0⟩⟩
      have h0_mem : elemWallCorner (2 * M) (2 * M) 0 ∈ wallBlockVerts M r c := by
        rw [mem_wallBlockVerts_iff hM1]
        exact ⟨0, 0, by dsimp [elemWallCorner, gridVertex]; ring, by omega, by omega, by omega, by omega,
          by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
      exact hvert_in_Q r c _ h0_mem
    · by_cases h01 : r.1 = 0 ∧ c.1 = M - 1
      · refine ⟨W.corner 1, Finset.mem_inter.mpr ⟨?_, hcorners_B 1⟩⟩
        have h1_mem : elemWallCorner (2 * M) (2 * M) 1 ∈ wallBlockVerts M r c := by
          rw [mem_wallBlockVerts_iff hM1]
          exact ⟨0, 4 * M - 2, by dsimp [elemWallCorner, gridVertex]; omega,
            by omega, by omega, by omega, by omega,
            by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
        exact hvert_in_Q r c _ h1_mem
      · by_cases h11 : r.1 = M - 1 ∧ c.1 = M - 1
        · refine ⟨W.corner 2, Finset.mem_inter.mpr ⟨?_, hcorners_B 2⟩⟩
          have h2_mem : elemWallCorner (2 * M) (2 * M) 2 ∈ wallBlockVerts M r c := by
            rw [mem_wallBlockVerts_iff hM1]
            exact ⟨2 * M - 1, 4 * M - 2,
              by dsimp [elemWallCorner, gridVertex]; simp only [hpar2M, ↓reduceIte]; rw [show 2 * (2 * M) = 4 * M by ring],
              by omega, by omega, by omega, by omega,
              by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
          exact hvert_in_Q r c _ h2_mem
        · by_cases h10 : r.1 = M - 1 ∧ c.1 = 0
          · refine ⟨W.corner 3, Finset.mem_inter.mpr ⟨?_, hcorners_B 3⟩⟩
            have h3_mem : elemWallCorner (2 * M) (2 * M) 3 ∈ wallBlockVerts M r c := by
              rw [mem_wallBlockVerts_iff hM1]
              exact ⟨2 * M - 1, 0,
                by dsimp [elemWallCorner, gridVertex]; simp only [hpar2M, ↓reduceIte, Nat.add_zero]; rw [show 2 * (2 * M) = 4 * M by ring],
                by omega, by omega, by omega, by omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
            exact hvert_in_Q r c _ h3_mem
          · -- Non-corner block `(r, c)`: construct 4 pairwise vertex-disjoint walks in
            -- `elemWallAdj (2 * M) (2 * M)` from `wallBlockVerts M r c` to the 4 corners!
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hQ_notB : ∀ x ∈ Q r c, x ∉ B := fun x hx hxB => by
              have : x ∈ Q r c ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
              rw [hempty] at this; cases this
            -- Helper: given a walk `w` in `W.compassGraph` from `s ∈ Q r c` to `t ∈ B`, find its
            -- first vertex in `B`; that vertex lies in `omittedCompNbrs W.compassGraph B s` AND
            -- in `w.support`.
            have hfirst_B : ∀ {s t : ℕ} (w : W.compassGraph.adj.Walk s t),
                s ∈ Q r c → t ∈ B →
                ∃ b ∈ w.support, b ∈ omittedCompNbrs W.compassGraph B s := by
              intro s t w hs ht
              have hs_lt : s < W.compassGraph.n := Finset.mem_range.mp (hQ_sub_range r c hs)
              have hs_notB : s ∉ B := hQ_notB s hs
              have hrec : ∀ {a b : ℕ} (wa : W.compassGraph.adj.Walk a b),
                  b ∈ B →
                  (ha_lt : a < W.compassGraph.n) → (ha_notB : a ∉ B) →
                  (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ B}).Reachable
                    ⟨s, hs_lt, hs_notB⟩ ⟨a, ha_lt, ha_notB⟩ →
                  ∃ u ∈ wa.support, u ∈ omittedCompNbrs W.compassGraph B s := by
                intro a b wa
                induction wa with
                | nil => intro hb _ ha_notB _; exact (ha_notB hb).elim
                | @cons x y z hxy rest ihw =>
                  intro hz hx_lt hx_notB hreach
                  have hy_lt : y < W.compassGraph.n := (hKvalid.adj_lt hxy).2
                  by_cases hyB : y ∈ B
                  · refine ⟨y, List.mem_cons_of_mem x rest.start_mem_support, ?_⟩
                    exact (mem_omittedCompNbrs_iff ⟨hs_lt, hs_notB⟩).mpr
                      ⟨hyB, x, ⟨hx_lt, hx_notB⟩, hreach, hxy⟩
                  · have hstep : (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ B}).Adj
                        ⟨x, hx_lt, hx_notB⟩ ⟨y, hy_lt, hyB⟩ := hxy
                    obtain ⟨u, hu_sp, hu_n⟩ := ihw hz hy_lt hyB (hreach.trans hstep.reachable)
                    exact ⟨u, List.mem_cons_of_mem x hu_sp, hu_n⟩
              exact hrec w ht hs_lt hs_notB (SimpleGraph.Reachable.refl _)
            -- All vertices of `Q r c` lie in the SAME omitted component of `W.compassGraph - B`,
            -- so they share the exact same `omittedCompNbrs`!
            obtain ⟨⟨w₀, hw₀⟩⟩ := (hQ_conn r c).nonempty
            have hnbrs_eq : ∀ s ∈ Q r c,
                omittedCompNbrs W.compassGraph B s = omittedCompNbrs W.compassGraph B w₀ := by
              intro s hs
              obtain ⟨pw⟩ := (hQ_conn r c).preconnected ⟨s, hs⟩ ⟨w₀, hw₀⟩
              have hreach_off : (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ B}).Reachable
                  ⟨s, Finset.mem_range.mp (hQ_sub_range r c hs), hQ_notB s hs⟩
                  ⟨w₀, Finset.mem_range.mp (hQ_sub_range r c hw₀), hQ_notB w₀ hw₀⟩ := by
                have hwalk_off : ∀ {a b : (Q r c : Set ℕ)}
                    (p : (W.compassGraph.adj.induce (Q r c : Set ℕ)).Walk a b),
                    (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ B}).Reachable
                      ⟨a.1, Finset.mem_range.mp (hQ_sub_range r c a.2), hQ_notB a.1 a.2⟩
                      ⟨b.1, Finset.mem_range.mp (hQ_sub_range r c b.2), hQ_notB b.1 b.2⟩ := by
                  intro a b p
                  induction p with
                  | nil => exact SimpleGraph.Reachable.refl _
                  | @cons x y z hxy rest ihp =>
                    exact SimpleGraph.Adj.reachable
                      (show (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ B}).Adj
                        ⟨x.1, Finset.mem_range.mp (hQ_sub_range r c x.2), hQ_notB x.1 x.2⟩
                        ⟨y.1, Finset.mem_range.mp (hQ_sub_range r c y.2), hQ_notB y.1 y.2⟩ from hxy) |>.trans ihp
                exact hwalk_off pw
              ext u
              rw [mem_omittedCompNbrs_iff ⟨Finset.mem_range.mp (hQ_sub_range r c hs), hQ_notB s hs⟩,
                mem_omittedCompNbrs_iff ⟨Finset.mem_range.mp (hQ_sub_range r c hw₀), hQ_notB w₀ hw₀⟩]
              constructor
              · rintro ⟨huB, x, hx, hr, hadj⟩
                exact ⟨huB, x, hx, hreach_off.symm.trans hr, hadj⟩
              · rintro ⟨huB, x, hx, hr, hadj⟩
                exact ⟨huB, x, hx, hreach_off.trans hr, hadj⟩
            -- Build 4 elementary-wall walks `ew 0, ew 1, ew 2, ew 3` from `wallBlockVerts M r c`
            -- to `elemWallCorner (2 * M) (2 * M) 0, 1, 2, 3` with pairwise disjoint vertex supports!
            have h4elem : ∃ (s : Fin 4 → ℕ) (w : ∀ k : Fin 4,
                (elemWallAdj (2 * M) (2 * M)).Walk (s k) (elemWallCorner (2 * M) (2 * M) k)),
                (∀ k, s k ∈ wallBlockVerts M r c) ∧
                (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ u ∈ (w k₁).support, u ∉ (w k₂).support) := by
              -- Choose the 4 horizontal anchor columns `jL, jR` inside `[4c, 4c+3]`:
              -- if `c = 0`: `jL = 1, jR = 3`; if `c = M - 1`: `jL = 4M - 4, jR = 4M - 2`;
              -- else: `jL = 4c, jR = 4c + 3`.
              let jL : ℕ := if c.1 = 0 then 1 else 4 * c.1
              let jR : ℕ := if c.1 = M - 1 then 4 * M - 2 else 4 * c.1 + 3
              have hjL_in : 4 * c.1 ≤ jL ∧ jL ≤ 4 * c.1 + 3 := by dsimp [jL]; split_ifs <;> omega
              have hjR_in : 4 * c.1 ≤ jR ∧ jR ≤ 4 * c.1 + 3 := by dsimp [jR]; split_ifs <;> omega
              have hjLR_lt : jL < jR := by dsimp [jL, jR]; split_ifs <;> omega
              have hjL_ok : jL ≤ 1 ∨ 4 ≤ jL := by dsimp [jL]; split_ifs <;> omega
              have hjR_ok : jR = 4 * M - 2 ∨ jR ≤ 4 * M - 5 := by dsimp [jR]; split_ifs <;> omega
              have hnc_top : ∀ j, j ≤ jL → isElemWallCorner (2 * M) (2 * M) (2 * r.1) j = false := by
                intro j _; rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega
              have hnc_topR : ∀ j, jR ≤ j → j ≤ 4 * M - 2 →
                  isElemWallCorner (2 * M) (2 * M) (2 * r.1) j = false := by
                intro j _ _; rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega
              have hnc_botL : ∀ j, j ≤ jL → isElemWallCorner (2 * M) (2 * M) (2 * r.1 + 1) j = false := by
                intro j _; rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega
              have hnc_botR : ∀ j, jR ≤ j → j ≤ 4 * M - 2 →
                  isElemWallCorner (2 * M) (2 * M) (2 * r.1 + 1) j = false := by
                intro j _ _; rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega
              -- Walk 0: `(2r, jL) → (2r, 1) → (0, 0)`.
              obtain ⟨w0h, hw0h⟩ := elemWall_horiz_walk hM2 (show 2 * r.1 < 2 * M by omega)
                (by omega : jL < 4 * M) (by omega : 1 < 4 * M)
                (fun j _ h2 => hnc_top j (by dsimp [jL] at h2 ⊢; split_ifs at h2 ⊢ <;> omega))
              obtain ⟨w0v, hw0v⟩ := elemWall_leftCol_walk hM2 (show 2 * r.1 < 2 * M by omega)
                (by omega : 0 < 2 * M) (by omega : 1 ≤ 1) (by omega : 0 ≤ 1)
              let w0 := w0h.append w0v
              -- Walk 1: `(2r, jR) → (2r, 4M - 2) → (0, 4M - 2)`.
              obtain ⟨w1h, hw1h⟩ := elemWall_horiz_walk hM2 (show 2 * r.1 < 2 * M by omega)
                (by omega : jR < 4 * M) (by omega : 4 * M - 2 < 4 * M)
                (fun j h1 h2 => hnc_topR j (by omega) (by omega))
              obtain ⟨w1v, hw1v⟩ := elemWall_rightCol_walk hM2 (show 2 * r.1 < 2 * M by omega)
                (by omega : 0 < 2 * M)
              let w1 := w1h.append w1v
              -- Walk 2: `(2r + 1, jR) → (2r + 1, 4M - 2) → (2M - 1, 4M - 2)`.
              obtain ⟨w2h, hw2h⟩ := elemWall_horiz_walk hM2 (show 2 * r.1 + 1 < 2 * M by omega)
                (by omega : jR < 4 * M) (by omega : 4 * M - 2 < 4 * M)
                (fun j h1 h2 => hnc_botR j (by omega) (by omega))
              obtain ⟨w2v, hw2v⟩ := elemWall_rightCol_walk hM2 (show 2 * r.1 + 1 < 2 * M by omega)
                (by omega : 2 * M - 1 < 2 * M)
              let w2 := w2h.append w2v
              -- Walk 3: `(2r + 1, jL) → (2r + 1, 1) → (2M - 1, 0)`.
              obtain ⟨w3h, hw3h⟩ := elemWall_horiz_walk hM2 (show 2 * r.1 + 1 < 2 * M by omega)
                (by omega : jL < 4 * M) (by omega : 1 < 4 * M)
                (fun j _ h2 => hnc_botL j (by dsimp [jL] at h2 ⊢; split_ifs at h2 ⊢ <;> omega))
              obtain ⟨w3v, hw3v⟩ := elemWall_leftCol_walk hM2 (show 2 * r.1 + 1 < 2 * M by omega)
                (by omega : 2 * M - 1 < 2 * M) (by omega : 1 ≤ 1) (by omega : 0 ≤ 1)
              let w3 := w3h.append w3v
              -- Coordinate bounds on each of `w0, w1, w2, w3`:
              have hw0_b : ∀ u ∈ w0.support, ∃ i j, u = gridVertex (2 * (2 * M)) i j ∧
                  i ≤ 2 * r.1 ∧ j ≤ jL ∧ j < 4 * M := by
                intro u hu
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
                rcases hu with h1 | h2
                · obtain ⟨j, _, hj2, rfl⟩ := hw0h u h1
                  exact ⟨2 * r.1, j, rfl, le_rfl, by dsimp [jL] at hj2 ⊢; split_ifs at hj2 ⊢ <;> omega, by omega⟩
                · obtain ⟨i, j, _, hi2, hj1, rfl⟩ := hw0v u (List.mem_of_mem_tail h2)
                  exact ⟨i, j, rfl, by omega, by dsimp [jL]; split_ifs <;> omega, by omega⟩
              have hw1_b : ∀ u ∈ w1.support, ∃ i j, u = gridVertex (2 * (2 * M)) i j ∧
                  i ≤ 2 * r.1 ∧ jR ≤ j ∧ j < 4 * M := by
                intro u hu
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
                rcases hu with h1 | h2
                · obtain ⟨j, hj1, hj2, rfl⟩ := hw1h u h1
                  exact ⟨2 * r.1, j, rfl, le_rfl, by dsimp [jR] at hj1 ⊢; split_ifs at hj1 ⊢ <;> omega, by omega⟩
                · obtain ⟨i, j, _, hi2, hj1, hj2, rfl⟩ := hw1v u (List.mem_of_mem_tail h2)
                  exact ⟨i, j, rfl, by omega, by dsimp [jR]; split_ifs <;> omega, hj2⟩
              have hw2_b : ∀ u ∈ w2.support, ∃ i j, u = gridVertex (2 * (2 * M)) i j ∧
                  2 * r.1 + 1 ≤ i ∧ jR ≤ j ∧ j < 4 * M := by
                intro u hu
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
                rcases hu with h1 | h2
                · obtain ⟨j, hj1, hj2, rfl⟩ := hw2h u h1
                  exact ⟨2 * r.1 + 1, j, rfl, le_rfl, by dsimp [jR] at hj1 ⊢; split_ifs at hj1 ⊢ <;> omega, by omega⟩
                · obtain ⟨i, j, hi1, _, hj1, hj2, rfl⟩ := hw2v u (List.mem_of_mem_tail h2)
                  exact ⟨i, j, rfl, by omega, by dsimp [jR]; split_ifs <;> omega, hj2⟩
              have hw3_b : ∀ u ∈ w3.support, ∃ i j, u = gridVertex (2 * (2 * M)) i j ∧
                  2 * r.1 + 1 ≤ i ∧ j ≤ jL ∧ j < 4 * M := by
                intro u hu
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
                rcases hu with h1 | h2
                · obtain ⟨j, _, hj2, rfl⟩ := hw3h u h1
                  exact ⟨2 * r.1 + 1, j, rfl, le_rfl, by dsimp [jL] at hj2 ⊢; split_ifs at hj2 ⊢ <;> omega, by omega⟩
                · obtain ⟨i, j, hi1, _, hj1, rfl⟩ := hw3v u (List.mem_of_mem_tail h2)
                  exact ⟨i, j, rfl, by omega, by dsimp [jL]; split_ifs <;> omega, by omega⟩
              let s : Fin 4 → ℕ
                | ⟨0, _⟩ => gridVertex (2 * (2 * M)) (2 * r.1) jL
                | ⟨1, _⟩ => gridVertex (2 * (2 * M)) (2 * r.1) jR
                | ⟨2, _⟩ => gridVertex (2 * (2 * M)) (2 * r.1 + 1) jR
                | ⟨3, _⟩ => gridVertex (2 * (2 * M)) (2 * r.1 + 1) jL
              have hc2_eq : gridVertex (2 * (2 * M)) (2 * M - 1) (4 * M - 2) =
                  elemWallCorner (2 * M) (2 * M) 2 := by
                dsimp [elemWallCorner]; simp [hpar2M]; congr 1; omega
              have hc3_eq : gridVertex (2 * (2 * M)) (2 * M - 1) 0 =
                  elemWallCorner (2 * M) (2 * M) 3 := by
                dsimp [elemWallCorner]; simp [hpar2M]
              have hc1_eq : gridVertex (2 * (2 * M)) 0 (4 * M - 2) =
                  elemWallCorner (2 * M) (2 * M) 1 := by
                dsimp [elemWallCorner]; congr 1; omega
              let ws : ∀ k : Fin 4, (elemWallAdj (2 * M) (2 * M)).Walk (s k) (elemWallCorner (2 * M) (2 * M) k)
                | ⟨0, _⟩ => w0
                | ⟨1, _⟩ => hc1_eq ▸ w1
                | ⟨2, _⟩ => hc2_eq ▸ w2
                | ⟨3, _⟩ => hc3_eq ▸ w3
              refine ⟨s, ws, ?_, ?_⟩
              · intro k; fin_cases k
                · rw [mem_wallBlockVerts_iff hM1]
                  exact ⟨2 * r.1, jL, by dsimp [s, gridVertex]; ring, by omega, by omega,
                    hjL_in.1, hjL_in.2, hnc_top jL le_rfl⟩
                · rw [mem_wallBlockVerts_iff hM1]
                  exact ⟨2 * r.1, jR, by dsimp [s, gridVertex]; ring, by omega, by omega,
                    hjR_in.1, hjR_in.2, hnc_topR jR le_rfl (by dsimp [jR]; split_ifs <;> omega)⟩
                · rw [mem_wallBlockVerts_iff hM1]
                  exact ⟨2 * r.1 + 1, jR, by dsimp [s, gridVertex]; ring, by omega, by omega,
                    hjR_in.1, hjR_in.2, hnc_botR jR le_rfl (by dsimp [jR]; split_ifs <;> omega)⟩
                · rw [mem_wallBlockVerts_iff hM1]
                  exact ⟨2 * r.1 + 1, jL, by dsimp [s, gridVertex]; ring, by omega, by omega,
                    hjL_in.1, hjL_in.2, hnc_botL jL le_rfl⟩
              · have hsupp_cast : ∀ {a b c' : ℕ} (h : b = c') (wk : (elemWallAdj (2 * M) (2 * M)).Walk a b)
                    {u : ℕ}, u ∈ (h ▸ wk).support → u ∈ wk.support := by
                  intro _ _ _ h wk _ hu; subst h; exact hu
                have hbounds : ∀ (k : Fin 4) (u : ℕ), u ∈ (ws k).support →
                    ∃ i j, u = gridVertex (2 * (2 * M)) i j ∧ j < 4 * M ∧
                      (if k.1 ≤ 1 then i ≤ 2 * r.1 else 2 * r.1 + 1 ≤ i) ∧
                      (if k.1 = 0 ∨ k.1 = 3 then j ≤ jL else jR ≤ j) := by
                  intro k u hu
                  fin_cases k
                  · obtain ⟨i, j, h1, h2, h3, h4⟩ := hw0_b u hu
                    exact ⟨i, j, h1, h4, by simpa using h2, by simpa using h3⟩
                  · obtain ⟨i, j, h1, h2, h3, h4⟩ := hw1_b u (hsupp_cast hc1_eq w1 hu)
                    exact ⟨i, j, h1, h4, by simpa using h2, by simpa using h3⟩
                  · obtain ⟨i, j, h1, h2, h3, h4⟩ := hw2_b u (hsupp_cast hc2_eq w2 hu)
                    exact ⟨i, j, h1, h4, by simpa using h2, by simpa using h3⟩
                  · obtain ⟨i, j, h1, h2, h3, h4⟩ := hw3_b u (hsupp_cast hc3_eq w3 hu)
                    exact ⟨i, j, h1, h4, by simpa using h2, by simpa using h3⟩
                intro k₁ k₂ hne u hu1 hu2
                obtain ⟨i₁, j₁, heq1, hj1_lt, hi1, hj1⟩ := hbounds k₁ u hu1
                obtain ⟨i₂, j₂, heq2, hj2_lt, hi2, hj2⟩ := hbounds k₂ u hu2
                have ⟨hi_eq, hj_eq⟩ := gridVertex_inj (by omega) (by omega) (heq1.symm.trans heq2)
                fin_cases k₁ <;> fin_cases k₂ <;> simp at hi1 hi2 hj1 hj2 hne <;> omega
            -- Lift the 4 disjoint elementary walks to 4 disjoint walks in `W.compassGraph`, getting
            -- 4 distinct vertices in `omittedCompNbrs W.compassGraph B w₀`, contradicting `< 4`!
            obtain ⟨s, ew, hs_mem, hew_disj⟩ := h4elem
            have hlifted : ∀ k : Fin 4,
                ∃ b ∈ omittedCompNbrs W.compassGraph B w₀,
                  (∃ a ∈ (ew k).support, b = W.subdiv.vertMap a) ∨
                  (∃ a d, s(a, d) ∈ (ew k).edges ∧ (elemWallAdj (2 * M) (2 * M)).Adj a d ∧
                    b ∈ (W.subdiv.edgePath s(a, d)).verts) := by
              intro k
              obtain ⟨wG, hwG⟩ := wall_lift_elem_walk h2M h2M W (ew k)
              obtain ⟨b, hb_sp, hb_n⟩ := hfirst_B wG (hvert_in_Q r c (s k) (hs_mem k)) (hcorners_B k)
              rw [hnbrs_eq (W.subdiv.vertMap (s k)) (hvert_in_Q r c (s k) (hs_mem k))] at hb_n
              exact ⟨b, hb_n, hwG b hb_sp⟩
            choose bf hbf_mem hbf_src using hlifted
            have hbf_inj : Function.Injective bf := by
              intro k₁ k₂ heq
              by_contra hne
              have hclass_w : ∀ k, (∃ a ∈ (ew k).support, bf k = W.subdiv.vertMap a) ∨
                  (∃ a d, s(a, d) ∈ (ew k).edges ∧ (elemWallAdj (2 * M) (2 * M)).Adj a d ∧
                    bf k ∈ (W.subdiv.edgePath s(a, d)).inner) := by
                intro k
                rcases hbf_src k with h1 | ⟨a, d, hade, hadj, hmem⟩
                · exact Or.inl h1
                · by_cases ha_eq : bf k = W.subdiv.vertMap a
                  · exact Or.inl ⟨a, SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hade, ha_eq⟩
                  · by_cases hd_eq : bf k = W.subdiv.vertMap d
                    · exact Or.inl ⟨d, SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hade, hd_eq⟩
                    · have haV : a ∈ elemWallVerts (2 * M) (2 * M) := by
                        rcases hadj with ⟨i₁, j₁, _, _, rfl, _, h1, h2, _, _, hc1, _, _⟩
                        exact gridVertex_mem_elemWallVerts h1 h2 hc1
                      have hdV : d ∈ elemWallVerts (2 * M) (2 * M) := by
                        rcases hadj with ⟨_, _, i₂, j₂, _, rfl, _, _, h3, h4, _, hc2, _⟩
                        exact gridVertex_mem_elemWallVerts h3 h4 hc2
                      have hP := W.subdiv.edgePath_valid a haV d hdV hadj
                      have hne_f : bf k ≠ (W.subdiv.edgePath s(a, d)).first := by
                        rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
                      have hne_l : bf k ≠ (W.subdiv.edgePath s(a, d)).last := by
                        rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
                      have hinn : bf k ∈ (W.subdiv.edgePath s(a, d)).inner :=
                        mem_path_inner_of_ne_ends' hP.1.1 hmem hne_f hne_l
                      exact Or.inr ⟨a, d, hade, hadj, hinn⟩
              have hadj_V : ∀ {a d}, (elemWallAdj (2 * M) (2 * M)).Adj a d →
                  a ∈ elemWallVerts (2 * M) (2 * M) ∧ d ∈ elemWallVerts (2 * M) (2 * M) := by
                rintro a d ⟨i₁, j₁, i₂, j₂, rfl, rfl, h1, h2, h3, h4, hc1, hc2, _⟩
                exact ⟨gridVertex_mem_elemWallVerts h1 h2 hc1, gridVertex_mem_elemWallVerts h3 h4 hc2⟩
              have hwalk_V : ∀ {x y : ℕ} (wk : (elemWallAdj (2 * M) (2 * M)).Walk x y),
                  x ∈ elemWallVerts (2 * M) (2 * M) → ∀ z ∈ wk.support, z ∈ elemWallVerts (2 * M) (2 * M) := by
                intro x y wk
                induction wk with
                | nil => intro hx z hz; simp at hz; exact hz ▸ hx
                | @cons p q t hpq rest ih =>
                  intro hp z hz
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with rfl | hz'
                  · exact hp
                  · exact ih (hadj_V hpq).2 z hz'
              have hsupp_V : ∀ k, ∀ a ∈ (ew k).support, a ∈ elemWallVerts (2 * M) (2 * M) :=
                fun k a ha => hwalk_V (ew k) (Finset.mem_filter.mp (hs_mem k)).1 a ha
              rcases hclass_w k₁ with ⟨a₁, ha₁, heq₁⟩ | ⟨a₁, d₁, he₁, ha₁, hi₁⟩ <;>
                rcases hclass_w k₂ with ⟨a₂, ha₂, heq₂⟩ | ⟨a₂, d₂, he₂, ha₂, hi₂⟩
              · have := W.subdiv.vertMap_inj a₁ (hsupp_V k₁ a₁ ha₁) a₂ (hsupp_V k₂ a₂ ha₂)
                  (heq₁.symm.trans (heq.trans heq₂))
                exact hew_disj k₁ k₂ hne a₁ ha₁ (this ▸ ha₂)
              · exact W.subdiv.inner_disjoint_verts a₂ (hadj_V ha₂).1 d₂ (hadj_V ha₂).2 ha₂
                  a₁ (hsupp_V k₁ a₁ ha₁) (heq₁.symm ▸ heq ▸ hi₂)
              · exact W.subdiv.inner_disjoint_verts a₁ (hadj_V ha₁).1 d₁ (hadj_V ha₁).2 ha₁
                  a₂ (hsupp_V k₂ a₂ ha₂) (heq₂.symm ▸ heq.symm ▸ hi₁)
              · have hsym : s(a₁, d₁) = s(a₂, d₂) := by
                  by_contra hnes
                  exact W.subdiv.edgePath_disjoint a₁ (hadj_V ha₁).1 d₁ (hadj_V ha₁).2 ha₁
                    a₂ (hadj_V ha₂).1 d₂ (hadj_V ha₂).2 ha₂ hnes (bf k₁) hi₁
                    (heq ▸ List.mem_of_mem_tail (List.mem_of_mem_dropLast hi₂))
                have ha1_sp := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he₁
                rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hew_disj k₁ k₂ hne a₁ ha1_sp (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he₂)
                · exact hew_disj k₁ k₂ hne a₁ ha1_sp (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he₂)
            have hcard4 : 4 ≤ (omittedCompNbrs W.compassGraph B w₀).card := by
              have hsub : Finset.univ.image bf ⊆ omittedCompNbrs W.compassGraph B w₀ := by
                intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hbf_mem k
              calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
                _ = (Finset.univ.image bf).card := (Finset.card_image_of_injective _ hbf_inj).symm
                _ ≤ (omittedCompNbrs W.compassGraph B w₀).card := Finset.card_le_card hsub
            have hlt4 := hB.2.2.1 w₀ (Finset.mem_range.mp (hQ_sub_range r c hw₀)) (hQ_notB w₀ hw₀)
            omega
  -- Define initial cells `cell₀ r c := Q r c ∩ B`, verify all hypotheses of
  -- `gridPartition_absorb_remaining`, and flood-fill!
  let cell₀ : Fin M → Fin M → Finset ℕ := fun r c => Q r c ∩ B
  have hcell₀_sub : ∀ r c, cell₀ r c ⊆ Γ.verts := fun r c x hx =>
    hΓV ▸ (Finset.mem_inter.mp hx).2
  have hcell₀_disj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (cell₀ r₁ c₁) (cell₀ r₂ c₂) :=
    fun r₁ c₁ r₂ c₂ hne =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hQ_disj r₁ c₁ r₂ c₂ hne)
  have hcell₀_conn : ∀ r c, ∀ u ∈ cell₀ r c, ∀ v ∈ cell₀ r c,
      ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ cell₀ r c := by
    intro r c u hu v hv
    have hc := lemma_8_2_b_restrict hKvalid (hQ_sub_range r c) (hQ_conn r c) (hQB_ne r c)
    obtain ⟨w⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    have hcast_sp : ∀ {G₁ G₂ : SimpleGraph ℕ} (h : G₁ = G₂) {a b : ℕ} (wk : G₁.Walk a b),
        (h ▸ wk).support = wk.support := by
      intro G₁ G₂ h a b wk; subst h; rfl
    let wm : (setTorso W.compassGraph B).Walk u v :=
      w.map (SimpleGraph.Embedding.induce (cell₀ r c : Set ℕ)).toHom
    let w' : Γ.adj.Walk u v := hΓA.symm ▸ wm
    refine ⟨w', fun x hx => ?_⟩
    have hx' : x ∈ wm.support := by
      dsimp only [w'] at hx
      rwa [hcast_sp hΓA.symm wm] at hx
    have hmem_ind : ∀ {a b : (cell₀ r c : Set ℕ)}
        (wk : ((setTorso W.compassGraph B).induce (cell₀ r c : Set ℕ)).Walk a b),
        ∀ y ∈ (wk.map (SimpleGraph.Embedding.induce (cell₀ r c : Set ℕ)).toHom).support,
          y ∈ cell₀ r c := by
      intro a b wk
      induction wk with
      | @nil p => intro y hy; simp at hy; exact hy ▸ p.2
      | @cons p q t _ rest ih =>
        intro y hy
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact p.2
        · exact ih y hy'
    exact hmem_ind w x hx'
  have hcell₀_adj : ∀ p₁ p₂ : Fin M × Fin M, CellGridAdj p₁ p₂ →
      ∃ u ∈ cell₀ p₁.1 p₁.2, ∃ v ∈ cell₀ p₂.1 p₂.2, Γ.adj.Adj u v := by
    intro p₁ p₂ hga
    -- `Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2` is connected in `W.compassGraph` because adjacent blocks share a
    -- bridging elementary wall edge!
    have hbridge : ∃ a ∈ Q p₁.1 p₁.2, ∃ b ∈ Q p₂.1 p₂.2, W.compassGraph.adj.Adj a b := by
      have hsym_step : ∀ (q₁ q₂ : Fin M × Fin M),
          ((q₁.1.1 = q₂.1.1 ∧ q₁.2.1 + 1 = q₂.2.1) ∨ (q₁.1.1 + 1 = q₂.1.1 ∧ q₁.2.1 = q₂.2.1)) →
          ∃ a ∈ Q q₁.1 q₁.2, ∃ b ∈ Q q₂.1 q₂.2, W.compassGraph.adj.Adj a b := by
        intro q₁ q₂ hdir
        have hpar2M : (2 * M) % 2 = 0 := by omega
        -- Find an elementary wall edge `u ∈ wallBlockVerts M q₁.1 q₁.2`, `v ∈ wallBlockVerts M q₂.1 q₂.2`
        -- with `blockLt q₁ q₂`.
        have he_ex : ∃ u ∈ wallBlockVerts M q₁.1 q₁.2, ∃ v ∈ wallBlockVerts M q₂.1 q₂.2,
            (elemWallAdj (2 * M) (2 * M)).Adj u v := by
          rcases hdir with ⟨hr, hc⟩ | ⟨hr, hc⟩
          · refine ⟨gridVertex (2 * (2 * M)) (2 * q₁.1.1 + 1) (4 * q₁.2.1 + 3), ?_,
              gridVertex (2 * (2 * M)) (2 * q₁.1.1 + 1) (4 * q₁.2.1 + 4), ?_, ?_⟩
            · rw [mem_wallBlockVerts_iff hM1]
              exact ⟨2 * q₁.1.1 + 1, 4 * q₁.2.1 + 3, by dsimp [gridVertex]; ring,
                by omega, by omega, by omega, by omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
            · rw [mem_wallBlockVerts_iff hM1]
              exact ⟨2 * q₁.1.1 + 1, 4 * q₁.2.1 + 4, by dsimp [gridVertex]; ring,
                by omega, by omega, by omega, by omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
            · exact ⟨2 * q₁.1.1 + 1, 4 * q₁.2.1 + 3, 2 * q₁.1.1 + 1, 4 * q₁.2.1 + 4, rfl, rfl,
                by omega, by omega, by omega, by omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega,
                Or.inl ⟨rfl, Or.inl rfl⟩⟩
          · refine ⟨gridVertex (2 * (2 * M)) (2 * q₁.1.1 + 1) (4 * q₁.2.1 + 1), ?_,
              gridVertex (2 * (2 * M)) (2 * q₁.1.1 + 2) (4 * q₁.2.1 + 1), ?_, ?_⟩
            · rw [mem_wallBlockVerts_iff hM1]
              exact ⟨2 * q₁.1.1 + 1, 4 * q₁.2.1 + 1, by dsimp [gridVertex]; ring,
                by omega, by omega, by omega, by omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
            · rw [mem_wallBlockVerts_iff hM1]
              exact ⟨2 * q₁.1.1 + 2, 4 * q₁.2.1 + 1, by dsimp [gridVertex]; ring,
                by omega, by omega, by omega, by omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
            · exact ⟨2 * q₁.1.1 + 1, 4 * q₁.2.1 + 1, 2 * q₁.1.1 + 2, 4 * q₁.2.1 + 1, rfl, rfl,
                by omega, by omega, by omega, by omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega,
                by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega,
                Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩⟩
        obtain ⟨u, hu, v, hv, hadj⟩ := he_ex
        have hlt12 : blockLt q₁ q₂ := by
          rcases hdir with ⟨hr, hc⟩ | ⟨hr, hc⟩
          · exact Or.inr ⟨hr, by omega⟩
          · exact Or.inl (by omega)
        obtain ⟨w, hw⟩ := wall_subdiv_edge_walk h2M h2M W
          (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hadj
        -- Walk `w` starts in `Q q₁` and ends in `Q q₂`, with all vertices in `Q q₁ ∪ Q q₂`!
        have hw_sub : ∀ x ∈ w.support, x ∈ Q q₁.1 q₁.2 ∨ x ∈ Q q₂.1 q₂.2 := by
          intro x hx
          have hxm := hw x hx
          by_cases hxu : x = W.subdiv.vertMap u
          · exact Or.inl (hxu ▸ hvert_in_Q q₁.1 q₁.2 u hu)
          · by_cases hxv : x = W.subdiv.vertMap v
            · exact Or.inr (hxv ▸ hvert_in_Q q₂.1 q₂.2 v hv)
            · left
              have hP := W.subdiv.edgePath_valid u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
              have hne_f : x ≠ (W.subdiv.edgePath s(u, v)).first := by
                rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
              have hne_l : x ≠ (W.subdiv.edgePath s(u, v)).last := by
                rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
              have hinn : x ∈ (W.subdiv.edgePath s(u, v)).inner :=
                mem_path_inner_of_ne_ends' hP.1.1 hxm hne_f hne_l
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                (W.verts_lt (Or.inr ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, hadj, hxm⟩)),
                Or.inr (Or.inr ⟨u, hu, q₂.1, q₂.2, v, hv, hlt12, hadj, hinn⟩)⟩
        have hcross : ∀ {s t : ℕ} (wk : W.compassGraph.adj.Walk s t),
            s ∈ Q q₁.1 q₁.2 → t ∈ Q q₂.1 q₂.2 →
            (∀ x ∈ wk.support, x ∈ Q q₁.1 q₁.2 ∨ x ∈ Q q₂.1 q₂.2) →
            ∃ a ∈ Q q₁.1 q₁.2, ∃ b ∈ Q q₂.1 q₂.2, W.compassGraph.adj.Adj a b := by
          intro s t wk
          induction wk with
          | nil =>
            intro hs ht _
            have hne_q : q₁ ≠ q₂ := by
              intro h; rw [h] at hlt12; rcases hlt12 with h1 | ⟨_, h2⟩ <;> omega
            exact (Finset.disjoint_left.mp (hQ_disj q₁.1 q₁.2 q₂.1 q₂.2 hne_q) hs ht).elim
          | @cons x y z hxy rest ih =>
            intro hx hz hsp
            rcases hsp y (List.mem_cons_of_mem x rest.start_mem_support) with hy1 | hy2
            · exact ih hy1 hz (fun w' hw' => hsp w' (List.mem_cons_of_mem x hw'))
            · exact ⟨x, hx, y, hy2, hxy⟩
        exact hcross w (hvert_in_Q q₁.1 q₁.2 u hu) (hvert_in_Q q₂.1 q₂.2 v hv) hw_sub
      have hga' : (p₁.1.1 = p₂.1.1 ∧ (p₁.2.1 + 1 = p₂.2.1 ∨ p₂.2.1 + 1 = p₁.2.1)) ∨
          (p₁.2.1 = p₂.2.1 ∧ (p₁.1.1 + 1 = p₂.1.1 ∨ p₂.1.1 + 1 = p₁.1.1)) := by
        unfold CellGridAdj at hga; omega
      rcases hga' with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · exact hsym_step p₁ p₂ (Or.inl ⟨hr, hc⟩)
      · obtain ⟨a, ha, b, hb, hab⟩ := hsym_step p₂ p₁ (Or.inl ⟨hr.symm, hc⟩)
        exact ⟨b, hb, a, ha, hab.symm⟩
      · exact hsym_step p₁ p₂ (Or.inr ⟨hr, hc⟩)
      · obtain ⟨a, ha, b, hb, hab⟩ := hsym_step p₂ p₁ (Or.inr ⟨hr, hc.symm⟩)
        exact ⟨b, hb, a, ha, hab.symm⟩
    obtain ⟨a_b, ha_b, b_b, hb_b, hab_b⟩ := hbridge
    have hU_conn : W.compassGraph.IsConnectedSet ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ) := by
      have : Nonempty (((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ)) :=
        ⟨⟨a_b, Finset.mem_union_left _ ha_b⟩⟩
      refine { preconnected := fun x y => ?_ }
      have hto_a : ∀ z : ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ),
          (W.compassGraph.adj.induce ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ)).Reachable
            z ⟨a_b, Finset.mem_union_left _ ha_b⟩ := by
        intro z
        have hlift1 : ∀ {s t : (Q p₁.1 p₁.2 : Set ℕ)},
            (W.compassGraph.adj.induce (Q p₁.1 p₁.2 : Set ℕ)).Reachable s t →
            (W.compassGraph.adj.induce ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ)).Reachable
              ⟨s.1, Finset.mem_union_left _ s.2⟩ ⟨t.1, Finset.mem_union_left _ t.2⟩ := by
          intro s t ⟨p⟩
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v w h _ ih =>
            exact SimpleGraph.Adj.reachable
              (show (W.compassGraph.adj.induce ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ)).Adj
                ⟨u.1, Finset.mem_union_left _ u.2⟩ ⟨v.1, Finset.mem_union_left _ v.2⟩ from h) |>.trans ih
        have hlift2 : ∀ {s t : (Q p₂.1 p₂.2 : Set ℕ)},
            (W.compassGraph.adj.induce (Q p₂.1 p₂.2 : Set ℕ)).Reachable s t →
            (W.compassGraph.adj.induce ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ)).Reachable
              ⟨s.1, Finset.mem_union_right _ s.2⟩ ⟨t.1, Finset.mem_union_right _ t.2⟩ := by
          intro s t ⟨p⟩
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v w h _ ih =>
            exact SimpleGraph.Adj.reachable
              (show (W.compassGraph.adj.induce ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 : Finset ℕ) : Set ℕ)).Adj
                ⟨u.1, Finset.mem_union_right _ u.2⟩ ⟨v.1, Finset.mem_union_right _ v.2⟩ from h) |>.trans ih
        rcases Finset.mem_union.mp z.2 with hz1 | hz2
        · exact hlift1 ((hQ_conn p₁.1 p₁.2).preconnected ⟨z.1, hz1⟩ ⟨a_b, ha_b⟩)
        · exact (hlift2 ((hQ_conn p₂.1 p₂.2).preconnected ⟨z.1, hz2⟩ ⟨b_b, hb_b⟩)).trans
            (SimpleGraph.Adj.reachable (show (W.compassGraph.adj.induce _).Adj
              ⟨b_b, Finset.mem_union_right _ hb_b⟩ ⟨a_b, Finset.mem_union_left _ ha_b⟩ from hab_b.symm))
      exact (hto_a x).trans (hto_a y).symm
    obtain ⟨u₁, hu₁⟩ := hQB_ne p₁.1 p₁.2
    obtain ⟨u₂, hu₂⟩ := hQB_ne p₂.1 p₂.2
    have hU_sub : Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2 ⊆ Finset.range W.compassGraph.n :=
      Finset.union_subset (hQ_sub_range _ _) (hQ_sub_range _ _)
    have hU_ne : ((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2) ∩ B).Nonempty :=
      ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu₁).1,
        (Finset.mem_inter.mp hu₁).2⟩⟩
    have hcU := lemma_8_2_b_restrict hKvalid hU_sub hU_conn hU_ne
    obtain ⟨wk⟩ := hcU.preconnected
      ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu₁).1, (Finset.mem_inter.mp hu₁).2⟩⟩
      ⟨u₂, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hu₂).1, (Finset.mem_inter.mp hu₂).2⟩⟩
    have hne_p : p₁ ≠ p₂ := by
      intro heq; subst heq; unfold CellGridAdj at hga; simp at hga
    have hstep_cross : ∀ {x y : (((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2) ∩ B : Finset ℕ) : Set ℕ)}
        (p : ((setTorso W.compassGraph B).induce (((Q p₁.1 p₁.2 ∪ Q p₂.1 p₂.2) ∩ B : Finset ℕ) : Set ℕ)).Walk x y),
        x.1 ∈ cell₀ p₁.1 p₁.2 → y.1 ∈ cell₀ p₂.1 p₂.2 →
        ∃ u ∈ cell₀ p₁.1 p₁.2, ∃ v ∈ cell₀ p₂.1 p₂.2, Γ.adj.Adj u v := by
      intro x y p
      induction p with
      | nil => intro hx hy; exact (Finset.disjoint_left.mp (hcell₀_disj _ _ _ _ hne_p) hx hy).elim
      | @cons a b c hab rest ih =>
        intro ha hc
        have hbU := Finset.mem_inter.mp b.2
        rcases Finset.mem_union.mp hbU.1 with hb1 | hb2
        · exact ih (Finset.mem_inter.mpr ⟨hb1, hbU.2⟩) hc
        · exact ⟨a.1, ha, b.1, Finset.mem_inter.mpr ⟨hb2, hbU.2⟩, hΓA.symm ▸ hab⟩
    exact hstep_cross wk hu₁ hu₂
  -- Outer cell `(0, 0)` contains `W.corner 0`.
  have hcell₀_outer : ∃ v ∈ cell₀ ⟨0, hMpos⟩ ⟨0, hMpos⟩, Γ.OnOuterFace v := by
    have hpar2M : (2 * M) % 2 = 0 := by omega
    have h0_mem : elemWallCorner (2 * M) (2 * M) 0 ∈ wallBlockVerts M ⟨0, hMpos⟩ ⟨0, hMpos⟩ := by
      rw [mem_wallBlockVerts_iff hM1]
      exact ⟨0, 0, by dsimp [elemWallCorner, gridVertex]; ring, by dsimp; omega, by dsimp; omega,
        by dsimp; omega, by dsimp; omega,
        by rw [isElemWallCorner_eq_false_iff]; simp [hpar2M]; omega⟩
    have hc0_B : W.corner 0 ∈ B := hB.1 (List.mem_toFinset.mpr (by simp [Wall.cornerList]))
    refine ⟨W.corner 0, Finset.mem_inter.mpr ⟨hvert_in_Q ⟨0, hMpos⟩ ⟨0, hMpos⟩ _ h0_mem, hc0_B⟩,
      (hΓO _).mpr (by simp [Wall.cornerList])⟩
  -- Every vertex `v ∈ Γ.verts = B` reaches `cell₀ 0 0` in `Γ.adj` (via `IsLinkedBag` to
  -- `W.cornerList`, each corner lying in a `cell₀`!).
  have hcell₀_reach : ∀ v ∈ Γ.verts, ∃ r c : Fin M, ∃ u ∈ cell₀ r c, Γ.adj.Reachable v u := by
    intro v hv
    have hvB : v ∈ B := hΓV ▸ hv
    obtain ⟨P, _⟩ := hB.2.2.2 {v} (Finset.singleton_subset_iff.mpr hvB) (by simp)
    have hP0 := P ⟨0, by simp⟩
    have hstart : hP0.start = v := Finset.mem_singleton.mp hP0.start_mem
    have hfin : hP0.finish ∈ W.cornerList := List.mem_toFinset.mp hP0.finish_mem
    -- Walk `hP0.walk` in `W.compassGraph` from `v ∈ B` to `hP0.finish ∈ B`: shortcut onto `B`!
    have hshort : ∀ {a b : ℕ} (w : W.compassGraph.adj.Walk a b),
        a ∈ B → b ∈ B → (setTorso W.compassGraph B).Reachable a b := by
      suffices h : ∀ n a b (w : W.compassGraph.adj.Walk a b), w.length ≤ n →
          a ∈ B → b ∈ B → (setTorso W.compassGraph B).Reachable a b from
        fun {a b} w ha hb => h w.length a b w le_rfl ha hb
      intro n
      induction n with
      | zero =>
        intro a b w hlen _ _
        cases w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro a b w hlen ha hb
        cases w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hxy rest =>
          rename_i y
          by_cases hyB : y ∈ B
          · exact SimpleGraph.Adj.reachable
              (show (setTorso W.compassGraph B).Adj a y from
                ⟨W.compassGraph.adj.ne_of_adj hxy, ha, hyB, Or.inl hxy⟩)
              |>.trans (ih y b rest (by simp at hlen; omega) hyB hb)
          · -- Find first vertex of `rest` in `B`.
            have hhit : ∀ {s t : ℕ} (ws : W.compassGraph.adj.Walk s t),
                t ∈ B →
                (hs_lt : s < W.compassGraph.n) → (hs_nB : s ∉ B) →
                (W.compassGraph.adj.induce {w' | w' < W.compassGraph.n ∧ w' ∉ B}).Reachable
                  ⟨y, (hKvalid.adj_lt hxy).2, hyB⟩ ⟨s, hs_lt, hs_nB⟩ →
                ∃ (u_last w_in : ℕ) (hu_lt : u_last < W.compassGraph.n) (hu_nB : u_last ∉ B)
                  (wr : W.compassGraph.adj.Walk w_in t),
                  w_in ∈ B ∧ wr.length < ws.length + 1 ∧
                  (W.compassGraph.adj.induce {w' | w' < W.compassGraph.n ∧ w' ∉ B}).Reachable
                    ⟨y, (hKvalid.adj_lt hxy).2, hyB⟩ ⟨u_last, hu_lt, hu_nB⟩ ∧
                  W.compassGraph.adj.Adj u_last w_in := by
              intro s t ws
              induction ws with
              | nil => intro ht _ hs_nB _; exact (hs_nB ht).elim
              | @cons p q t' hpq r' ihr =>
                intro ht' hp_lt hp_nB hrp
                by_cases hqB : q ∈ B
                · exact ⟨p, q, hp_lt, hp_nB, r', hqB, by simp, hrp, hpq⟩
                · have hq_lt := (hKvalid.adj_lt hpq).2
                  obtain ⟨ul, wi, hul, hun, wr, hwi, hlen', hr', hadj'⟩ :=
                    ihr ht' hq_lt hqB (hrp.trans (SimpleGraph.Adj.reachable
                      (show (W.compassGraph.adj.induce {w' | w' < W.compassGraph.n ∧ w' ∉ B}).Adj
                        ⟨p, hp_lt, hp_nB⟩ ⟨q, hq_lt, hqB⟩ from hpq)))
                  exact ⟨ul, wi, hul, hun, wr, hwi, by simp at hlen' ⊢; omega, hr', hadj'⟩
            obtain ⟨ul, wi, hul, hun, wr, hwi, hlen', hr', hadj'⟩ :=
              hhit rest hb (hKvalid.adj_lt hxy).2 hyB (SimpleGraph.Reachable.refl _)
            have hrest_r := ih wi b wr (by simp at hlen; omega) hwi hb
            by_cases hawi : a = wi
            · exact hawi ▸ hrest_r
            · exact SimpleGraph.Adj.reachable
                (show (setTorso W.compassGraph B).Adj a wi from
                  ⟨hawi, ha, hwi, Or.inr
                    ⟨y, ⟨(hKvalid.adj_lt hxy).2, hyB⟩, ul, ⟨hul, hun⟩, hr', hxy.symm, hadj'⟩⟩)
                |>.trans hrest_r
    have hfin_per : hP0.finish ∈ W.perimeterVerts := by
      simp only [Wall.cornerList, List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with h | h | h | h <;> rw [h]
      all_goals exact Or.inl ⟨_, elemWallCorner_mem_outerBoundary h2M h2M _, rfl⟩
    obtain ⟨r, c, _, hfin_Q⟩ := hper_outer hP0.finish hfin_per
    refine ⟨r, c, hP0.finish, Finset.mem_inter.mpr ⟨hfin_Q, hB.1 hP0.finish_mem⟩, ?_⟩
    have hreach := hshort hP0.walk (hstart.symm ▸ hvB) (hB.1 hP0.finish_mem)
    rw [hstart] at hreach
    rw [hΓA]
    exact hreach
  obtain ⟨GP, hsub_GP, hcov_GP⟩ :=
    gridPartition_absorb_remaining hMpos hMpos cell₀ hcell₀_sub hQB_ne hcell₀_disj
      hcell₀_conn hcell₀_adj hcell₀_outer hcell₀_reach
  refine ⟨GP, hcov_GP, fun v hv_per hvB => ?_, fun w hw_per hw_notB => ?_⟩
  · obtain ⟨r, c, hring, hvQ⟩ := hper_outer v hv_per
    exact ⟨r, c, hring, hsub_GP r c (Finset.mem_inter.mpr ⟨hvQ, hvB⟩)⟩
  · obtain ⟨r, c, hring, hwQ⟩ := hper_outer w hw_per
    obtain ⟨b₀, hb₀⟩ := hQB_ne r c
    have hb₀Q := (Finset.mem_inter.mp hb₀).1
    have hb₀B := (Finset.mem_inter.mp hb₀).2
    obtain ⟨wk⟩ := (hQ_conn r c).preconnected ⟨w, hwQ⟩ ⟨b₀, hb₀Q⟩
    have hw_lt : w < W.compassGraph.n := Finset.mem_range.mp (hQ_sub_range r c hwQ)
    have hhit : ∀ {s t : (Q r c : Set ℕ)} (p : (W.compassGraph.adj.induce (Q r c : Set ℕ)).Walk s t),
        t.1 ∈ B → (hs_nB : s.1 ∉ B) →
        (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ B}).Reachable
          ⟨w, hw_lt, hw_notB⟩ ⟨s.1, Finset.mem_range.mp (hQ_sub_range r c s.2), hs_nB⟩ →
        ∃ b ∈ cell₀ r c, b ∈ omittedCompNbrs W.compassGraph B w := by
      intro s t p
      induction p with
      | nil => intro ht hs_nB _; exact (hs_nB ht).elim
      | @cons x y z hxy rest ih =>
        intro hz hx_nB hreach
        by_cases hyB : y.1 ∈ B
        · exact ⟨y.1, Finset.mem_inter.mpr ⟨y.2, hyB⟩,
            (mem_omittedCompNbrs_iff ⟨hw_lt, hw_notB⟩).mpr
              ⟨hyB, x.1, ⟨Finset.mem_range.mp (hQ_sub_range r c x.2), hx_nB⟩, hreach, hxy⟩⟩
        · exact ih hz hyB (hreach.trans (SimpleGraph.Adj.reachable
            (show (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ B}).Adj
              ⟨x.1, Finset.mem_range.mp (hQ_sub_range r c x.2), hx_nB⟩
              ⟨y.1, Finset.mem_range.mp (hQ_sub_range r c y.2), hyB⟩ from hxy)))
    obtain ⟨b, hb_cell₀, hb_nbr⟩ := hhit wk hb₀B hw_notB (SimpleGraph.Reachable.refl _)
    exact ⟨r, c, hring, b, hsub_GP r c hb_cell₀, hb_nbr⟩

end

end WallGridPartition

end MinorDecomp
