module

public import MinorDecomp.Statement.Surface
public import MinorDecomp.Statement.Graph
import MinorDecomp.Maps.Basic
public import MinorDecomp.Maps.Faces
public import MinorDecomp.Maps.KeepSurface
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Plane.EdgeOps
import MinorDecomp.Wram.FastArithHook

/-!
# Euler edge bound for simple minors of closed maps and the planar triangulation `T_n`

This file provides the two topological primitives needed for **the apex-grid exclusion step of Lemma
14.1** (Section 14 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear
Time* (version of November 27, 2026)):

1. **Euler's edge bound for simple minors of closed maps (`euler_edge_bound_of_map_minor`):**
   If a finite simple connected graph `Q` of order `Q.n ≥ 3` is a minor of a graph `I` embedded in
   a closed combinatorial map `M` of Euler characteristic `χ = M.eulerChar`, then
   `(Q.m : ℤ) ≤ 3 * Q.n - 3 * χ` (equivalently `Q.m ≤ 3 * Q.n - 6 + 3 * g` when `2 - χ ≤ g`).
   Proved directly on combinatorial maps via single-edge contractions (`Map.contractEdge`) and
   non-bridge deletions (`Map.deleteEdge`) from `MinorDecomp/Plane/EdgeOps.lean`, followed by
   face-length double counting (`3 F ≤ 2 E` for loopless parallel-free maps on `≥ 3` vertices).
2. **The planar triangulation `T_n` (`triangulationT`):**
   On vertices `0, …, n - 1`, `triangulationT n` joins pairs `(i, j)` with `1 ≤ |i - j| ≤ 3`.
   We prove `triangulationT_isSimple`, `triangulationT_m_eq` (`3n - 6` edges for `n ≥ 4`),
   `triangulationT_connected`, `triangulationT_ball2_card_le` (every radius-2 ball has at most 13
   vertices), and `triangulationT_planar` (`(triangulationT n).EmbedsIn 2 True` for `n ≥ 3`) by
   inserting each successive vertex into the triangular face on its three predecessors using
   `Map.addLeaf` and `Map.addEdge`.
-/

namespace MinorDecomp

@[expose] public section

/-- `H` embeds as a subgraph of the combinatorial map `M`: distinct vertices of `H` map to distinct
vertex orbits of `M`, distinct edges of `H` map to distinct edge orbits of `M`, and each edge flag
connects the vertex orbits of its endpoints. -/
def Graph.EmbedsInMap (H : Graph) (M : Map) : Prop :=
  ∃ (φ : ℕ → Fin M.F) (ψ : Fin H.m → Fin M.F),
    (∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v) ∧
    (∀ i j, M.SameEdge (ψ i) (ψ j) → i = j) ∧
    ∀ j, M.SameVertex (ψ j) (φ (H.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2)

/-- The triangulation `T_n` (the apex-grid exclusion step of Lemma 14.1): vertices `0, …, n - 1`
with edges `(i, j)` for `i < j ≤ i + 3`. -/
def triangulationT (n : ℕ) : Graph where
  n := n
  edges :=
    (List.range n).flatMap fun i =>
      (List.range n).filterMap fun j =>
        if i < j ∧ j ≤ i + 3 then some (i, j) else none

end

/-! ## Section 1: Euler edge bound for simple closed maps (`3 F ≤ 2 E`) -/

private lemma card_face_class_eq_two_mul_faceLength {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card { z : Fin M.F // M.SameFace x z } = 2 * M.faceLength x := by
  classical
  have hL : Nat.card { z : Fin M.F // M.SameFaceOrbit x z } = M.faceLength x :=
    hM.card_faceOrbit_eq_faceLength x
  have hL0 : Nat.card { z : Fin M.F // M.SameFaceOrbit (M.t0 x) z } = M.faceLength x := by
    rw [hM.card_faceOrbit_eq_faceLength (M.t0 x), hM.faceLength_eq_of_sameFace (M.sameFace_t0 x)]
  let e : { z : Fin M.F // M.SameFace x z } ≃
      { z : Fin M.F // M.SameFaceOrbit x z } ⊕ { z : Fin M.F // M.SameFaceOrbit (M.t0 x) z } :=
    { toFun := fun ⟨z, hz⟩ =>
        if h : M.SameFaceOrbit x z then Sum.inl ⟨z, h⟩
        else Sum.inr ⟨z, (hM.sameFace_iff_orbits.mp hz).resolve_left h⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨z, hz⟩ => ⟨z, Map.IsClosed.sameFace_of_sameFaceOrbit hz⟩
        | Sum.inr ⟨z, hz⟩ => ⟨z, (M.sameFace_t0 x).trans (Map.IsClosed.sameFace_of_sameFaceOrbit hz)⟩
      left_inv := fun ⟨z, hz⟩ => by
        dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        cases s with
        | inl a => dsimp only; simp [a.2]
        | inr b =>
          dsimp only
          have hnot : ¬ M.SameFaceOrbit x b.1 := fun h => hM.sameFaceOrbit_disjoint_t0 x b.1 ⟨h, b.2⟩
          simp [hnot] }
  rw [Nat.card_congr e, Nat.card_sum, hL, hL0, two_mul]

private lemma faceLength_ge_three_of_simple_map {M : Map} (hM : M.IsClosed)
    (hV3 : 3 ≤ Nat.card (Quot M.vStep))
    (hnl : ∀ x : Fin M.F, ¬ M.SameVertex x (M.t0 x))
    (hnp : ∀ x y : Fin M.F,
      ((M.SameVertex x y ∧ M.SameVertex (M.t0 x) (M.t0 y)) ∨
       (M.SameVertex x (M.t0 y) ∧ M.SameVertex (M.t0 x) y)) → M.SameEdge x y)
    (x : Fin M.F) :
    3 ≤ M.faceLength x := by
  have hpos := hM.faceLength_pos x
  by_contra hlt
  have hle2 : M.faceLength x = 1 ∨ M.faceLength x = 2 := by omega
  rcases hle2 with h1 | h2
  · have hper := M.faceStep_iterate_faceLength x
    rw [h1, Function.iterate_one] at hper
    change M.t1 (M.t0 x) = x at hper
    have ht0 : M.t0 x = M.t1 x := hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    exact hnl x (ht0 ▸ M.sameVertex_t1 x)
  · have hper := M.faceStep_iterate_faceLength x
    rw [h2, Function.iterate_succ_apply', Function.iterate_one] at hper
    set y := M.faceStep x with hy_def
    have hy_step : M.faceStep y = x := hper
    have hxy_sv1 : M.SameVertex y (M.t0 x) := by
      rw [hy_def]; exact (M.sameVertex_t1 (M.t0 x)).symm
    have hxy_sv2 : M.SameVertex (M.t0 y) x := by
      have ht1 : M.t1 (M.t0 y) = x := hy_step
      exact ht1 ▸ M.sameVertex_t1 (M.t0 y)
    have hse : M.SameEdge x y := hnp x y (Or.inr ⟨hxy_sv2.symm, hxy_sv1.symm⟩)
    rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
    · rw [h] at hxy_sv1; exact hnl x hxy_sv1
    · exact hM.t1_ne (M.t0 x) h
    · exact hnl x ((M.sameVertex_t2 x).trans (by rw [← h]; exact hxy_sv1))
    · have ht1_t0x : M.t1 (M.t0 x) = M.t2 (M.t0 x) := by
        rw [← hM.t0_t2]; exact h
      have ht1_x : M.t1 x = M.t2 x := by
        have hstep : M.t1 (M.t0 y) = x := hy_step
        rw [h, hM.t0_t0] at hstep
        exact hM.t1_injective (by rw [hM.t1_t1]; exact hstep.symm)
      have hclosed_e : ∀ a b : Fin M.F, M.step a b → M.SameEdge x a → M.SameEdge x b := by
        intro a b hab ha
        rcases hab with rfl | rfl | rfl
        · exact ha.trans (M.sameEdge_t0 a)
        · rcases (M.sameEdge_iff hM).mp ha with ha' | ha' | ha' | ha'
          · rw [ha', ht1_x]; exact M.sameEdge_t2 x
          · rw [ha', ht1_t0x]; exact (M.sameEdge_t0 x).trans (M.sameEdge_t2 _)
          · have : M.t1 (M.t2 x) = x := by rw [← ht1_x, hM.t1_t1]
            rw [ha', this]; exact M.sameEdge_refl x
          · have : M.t1 (M.t0 (M.t2 x)) = M.t0 x := by
              rw [hM.t0_t2, ← ht1_t0x, hM.t1_t1]
            rw [ha', this]; exact M.sameEdge_t0 x
        · exact ha.trans (M.sameEdge_t2 a)
      have hall_edge : ∀ z : Fin M.F, M.SameEdge x z := by
        intro z
        suffices ∀ a b : Fin M.F, Relation.EqvGen M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) from
          (this x z (hM.2.2.2.2 x z)).mp (M.sameEdge_refl x)
        intro a b hr
        induction hr with
        | rel u v huv =>
          have hvu : M.step v u := by
            rcases huv with rfl | rfl | rfl
            · exact Or.inl (hM.t0_t0 u).symm
            · exact Or.inr (Or.inl (hM.t1_t1 u).symm)
            · exact Or.inr (Or.inr (hM.t2_t2 u).symm)
          exact ⟨hclosed_e u v huv, hclosed_e v u hvu⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hV2 : Nat.card (Quot M.vStep) ≤ 2 := by
        let g : Bool → Quot M.vStep := fun b =>
          if b then Quot.mk M.vStep x else Quot.mk M.vStep (M.t0 x)
        have hsurj : Function.Surjective g := by
          intro q
          induction q using Quot.ind with | _ z =>
          rcases (M.sameEdge_iff hM).mp (hall_edge z) with hz | hz | hz | hz
          · exact ⟨true, by simp [g, hz]⟩
          · exact ⟨false, by simp [g, hz]⟩
          · exact ⟨true, by simp only [g, ↓reduceIte, hz]; exact M.sameVertex_t2 x⟩
          · exact ⟨false, by simp only [g, Bool.false_eq_true, ↓reduceIte, hz, hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x)⟩
        have hle := Nat.card_le_card_of_surjective g hsurj
        simpa using hle
      omega

/-- Euler's edge bound for a closed map with no loops, no parallel edges, and at least `3` vertices:
`E ≤ 3 V - 3 χ`. -/
private theorem euler_simple_map_edge_bound {M : Map} (hM : M.IsClosed)
    (hV3 : 3 ≤ Nat.card (Quot M.vStep))
    (hnl : ∀ x : Fin M.F, ¬ M.SameVertex x (M.t0 x))
    (hnp : ∀ x y : Fin M.F,
      ((M.SameVertex x y ∧ M.SameVertex (M.t0 x) (M.t0 y)) ∨
       (M.SameVertex x (M.t0 y) ∧ M.SameVertex (M.t0 x) y)) → M.SameEdge x y) :
    (Nat.card (Quot M.eStep) : ℤ) ≤ 3 * (Nat.card (Quot M.vStep) : ℤ) - 3 * M.eulerChar := by
  classical
  let _ : Fintype (Quot M.fStep) := Fintype.ofFinite _
  have hsum_F : ∑ f : Quot M.fStep, (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = f).card = M.F := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun z : Fin M.F => Quot.mk M.fStep z)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_fin] using h1.symm
  have heach_ge6 : ∀ f : Quot M.fStep,
      6 ≤ (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = f).card := by
    intro f
    induction f using Quot.ind with | _ x =>
    have hcard : (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = Quot.mk M.fStep x).card =
        Nat.card { z : Fin M.F // M.SameFace x z } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [hcard, card_face_class_eq_two_mul_faceLength hM x]
    have hge3 := faceLength_ge_three_of_simple_map hM hV3 hnl hnp x
    omega
  have h6F_le : 6 * Nat.card (Quot M.fStep) ≤ M.F := by
    calc 6 * Nat.card (Quot M.fStep)
        = ∑ _f : Quot M.fStep, 6 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
      _ ≤ ∑ f : Quot M.fStep, (Finset.univ.filter fun z : Fin M.F => Quot.mk M.fStep z = f).card :=
            Finset.sum_le_sum fun f _ => heach_ge6 f
      _ = M.F := hsum_F
  have hF4 := M.F_eq_four_mul_edges hM
  have h3F_le : 3 * Nat.card (Quot M.fStep) ≤ 2 * Nat.card (Quot M.eStep) := by omega
  unfold Map.eulerChar
  omega

/-! ## Section 2: Reducing a closed map embedding a connected simple graph `Q` -/

/-- Every vertex of a closed map with `≥ 2` edges and non-pendant edge `x` has a flag outside
the edge of `x`. -/
private lemma exists_edgeCompl_sameVertex_of_not_pendant {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hnp0 : M.t1 x ≠ M.t2 x) (hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x)) (u : Fin M.F) :
    ∃ z : Fin M.F, ¬ M.SameEdge x z ∧ M.SameVertex z u := by
  by_cases hse : M.SameEdge x u
  · by_contra hall
    push Not at hall
    have hsub : ∀ z : Fin M.F, M.SameVertex u z → M.SameEdge x z := fun z hz => by
      by_contra hne; exact hall z hne hz.symm
    by_cases hloop : M.SameVertex x (M.t0 x)
    · have hsame_u : ∀ z : Fin M.F, M.SameEdge x z → M.SameVertex u z := by
        have hux : M.SameVertex u x := by
          rcases (M.sameEdge_iff hM).mp hse with hu | hu | hu | hu
          · rw [hu]; exact M.sameVertex_refl x
          · rw [hu]; exact hloop.symm
          · rw [hu]; exact (M.sameVertex_t2 x).symm
          · rw [hu, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm.trans hloop.symm
        intro z hz
        rcases (M.sameEdge_iff hM).mp hz with hz' | hz' | hz' | hz'
        · rw [hz']; exact hux
        · rw [hz']; exact hux.trans hloop
        · rw [hz']; exact hux.trans (M.sameVertex_t2 x)
        · rw [hz', hM.t0_t2]; exact hux.trans (hloop.trans (M.sameVertex_t2 (M.t0 x)))
      have hclosed_e : ∀ a b : Fin M.F, M.step a b → M.SameEdge x a → M.SameEdge x b := by
        intro a b hab ha
        rcases hab with rfl | rfl | rfl
        · exact ha.trans (M.sameEdge_t0 a)
        · exact hsub (M.t1 a) ((hsame_u a ha).trans (M.sameVertex_t1 a))
        · exact ha.trans (M.sameEdge_t2 a)
      have hall_edge : ∀ z : Fin M.F, M.SameEdge x z := by
        intro z
        suffices ∀ a b : Fin M.F, Relation.EqvGen M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) from
          (this x z (hM.2.2.2.2 x z)).mp (M.sameEdge_refl x)
        intro a b hr
        induction hr with
        | rel a b hab =>
          have hba : M.step b a := by
            rcases hab with rfl | rfl | rfl
            · exact Or.inl (hM.t0_t0 a).symm
            · exact Or.inr (Or.inl (hM.t1_t1 a).symm)
            · exact Or.inr (Or.inr (hM.t2_t2 a).symm)
          exact ⟨hclosed_e a b hab, hclosed_e b a hba⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hE1 : Nat.card (Quot M.eStep) = 1 := by
        have : Subsingleton (Quot M.eStep) := ⟨fun a b => by
          induction a using Quot.ind with | _ p =>
          induction b using Quot.ind with | _ q =>
          exact (hall_edge p).symm.trans (hall_edge q)⟩
        have : Nonempty (Quot M.eStep) := ⟨Quot.mk M.eStep x⟩
        exact Nat.card_unique
      omega
    · rcases (M.sameEdge_iff hM).mp hse with hu | hu | hu | hu
      · have h1 := hsub (M.t1 x) (by rw [hu]; exact M.sameVertex_t1 x)
        rcases (M.sameEdge_iff hM).mp h1 with h | h | h | h
        · exact hM.t1_ne x h
        · exact hloop (by rw [← h]; exact M.sameVertex_t1 x)
        · exact hnp0 h
        · exact hloop ((M.sameVertex_t1 x).trans (by rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm))
      · have h1 := hsub (M.t1 (M.t0 x)) (by rw [hu]; exact M.sameVertex_t1 (M.t0 x))
        rcases (M.sameEdge_iff hM).mp h1 with h | h | h | h
        · have h' := M.sameVertex_t1 (M.t0 x); rw [h] at h'; exact hloop h'.symm
        · exact hM.t1_ne (M.t0 x) h
        · exact hloop ((M.sameVertex_t2 x).trans (by rw [← h]; exact (M.sameVertex_t1 (M.t0 x)).symm))
        · exact hnp1 h
      · have h1 := hsub (M.t1 x) (by rw [hu]; exact (M.sameVertex_t2 x).symm.trans (M.sameVertex_t1 x))
        rcases (M.sameEdge_iff hM).mp h1 with h | h | h | h
        · exact hM.t1_ne x h
        · exact hloop (by rw [← h]; exact M.sameVertex_t1 x)
        · exact hnp0 h
        · exact hloop ((M.sameVertex_t1 x).trans (by rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm))
      · have h1 := hsub (M.t1 (M.t0 x)) (by
          rw [hu, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm.trans (M.sameVertex_t1 (M.t0 x)))
        rcases (M.sameEdge_iff hM).mp h1 with h | h | h | h
        · have h' := M.sameVertex_t1 (M.t0 x); rw [h] at h'; exact hloop h'.symm
        · exact hM.t1_ne (M.t0 x) h
        · exact hloop ((M.sameVertex_t2 x).trans (by rw [← h]; exact (M.sameVertex_t1 (M.t0 x)).symm))
        · exact hnp1 h
  · exact ⟨u, hse, M.sameVertex_refl u⟩

/-- Deleting a non-pendant edge `x` whose endpoints remain connected via edges distinct from `x`
keeps `M.deleteEdge x` connected (hence closed and with `eulerChar ≥ M.eulerChar`). -/
private lemma deleteEdge_closed_and_eulerChar_ge {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hbypass : ∃ (k : ℕ) (f : Fin (k + 1) → Fin M.F),
      M.SameVertex (f 0) x ∧ M.SameVertex (f ⟨k, Nat.lt_succ_self k⟩) (M.t0 x) ∧
      ∀ i : Fin k, ∃ z : Fin M.F, ¬ M.SameEdge x z ∧
        M.SameVertex (f ⟨i.1, by omega⟩) z ∧ M.SameVertex (f ⟨i.1 + 1, by omega⟩) (M.t0 z)) :
    (M.deleteEdge x).IsClosed ∧ M.eulerChar ≤ (M.deleteEdge x).eulerChar := by
  by_cases hnf : ¬ M.SameFace x (M.t2 x)
  · have h := Map.deleteEdge_of_not_sameFace hM x hE2 hnf
    exact ⟨h.1, le_of_eq h.2.2.2.2.1.symm⟩
  · push Not at hnf
    by_cases hpend : M.t1 x = M.t2 x ∨ M.t1 (M.t0 x) = M.t0 (M.t2 x)
    · have h := Map.deleteEdge_of_pendant hM x hE2 hpend
      exact ⟨h.1, le_of_eq h.2.2.2.2.1.symm⟩
    · push Not at hpend
      -- Prove `M.deleteEdge x` is connected using `hbypass`.
      have hconn : ∀ a b : Fin (M.deleteEdge x).F, Relation.EqvGen (M.deleteEdge x).step a b := by
        let M' := M.deleteEdge x
        let e := M.deleteEdgeEquiv x
        have hsv_conn : ∀ a b : Fin M'.F, M.SameVertex (e a).1 (e b).1 → Relation.EqvGen M'.step a b := by
          intro a b h
          have hgen := Map.sameVertex_iff_eqvGen.mp ((Map.deleteEdge_sameVertex_iff hM x a b).mpr h)
          clear h
          induction hgen with
          | rel _ _ hv =>
            rcases hv with rfl | rfl
            · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
            · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        have hedge_conn : ∀ (z : Fin M.F) (hz : ¬ M.SameEdge x z),
            Relation.EqvGen M'.step (e.symm ⟨z, hz⟩) (e.symm ⟨M.t0 z, fun h => hz (h.trans (M.sameEdge_t0 z).symm)⟩) := by
          intro z hz
          have ht0 : M'.t0 (e.symm ⟨z, hz⟩) = e.symm ⟨M.t0 z, fun h => hz (h.trans (M.sameEdge_t0 z).symm)⟩ := by
            apply e.injective; ext
            rw [Map.deleteEdgeEquiv_t0, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact Relation.EqvGen.rel _ _ (Or.inl ht0.symm)
        have hxy_conn : ∀ a b : Fin M'.F,
            M.SameVertex (e a).1 x → M.SameVertex (e b).1 (M.t0 x) → Relation.EqvGen M'.step a b := by
          intro a b ha hb
          obtain ⟨k, f, hf0, hfk, hstep⟩ := hbypass
          have hchain : ∀ (j : ℕ) (hj : j ≤ k) (u : Fin M'.F),
              M.SameVertex (e u).1 (f ⟨j, by omega⟩) → Relation.EqvGen M'.step a u := by
            intro j
            induction j with
            | zero =>
              intro _ u hu
              exact hsv_conn a u (ha.trans (hf0.symm.trans hu.symm))
            | succ j ih =>
              intro hj u hu
              obtain ⟨z, hz, hfz, hfz'⟩ := hstep ⟨j, by omega⟩
              let uz : Fin M'.F := e.symm ⟨z, hz⟩
              let uz0 : Fin M'.F := e.symm ⟨M.t0 z, fun h => hz (h.trans (M.sameEdge_t0 z).symm)⟩
              have huz : M.SameVertex (e uz).1 (f ⟨j, by omega⟩) := by
                dsimp only [uz]; rw [Equiv.apply_symm_apply]; exact hfz.symm
              have huz0 : M.SameVertex (e uz0).1 (e u).1 := by
                dsimp only [uz0]; rw [Equiv.apply_symm_apply]; exact hfz'.symm.trans hu.symm
              exact Relation.EqvGen.trans _ _ _ (ih (by omega) uz huz)
                (Relation.EqvGen.trans _ _ _ (hedge_conn z hz) (hsv_conn uz0 u huz0))
          exact hchain k le_rfl b (hb.trans hfk.symm)
        have hex : ∀ u : Fin M.F, ∃ a : Fin M'.F, M.SameVertex (e a).1 u := fun u => by
          obtain ⟨z, hz, hzu⟩ := exists_edgeCompl_sameVertex_of_not_pendant hM x hE2 hpend.1 hpend.2 u
          exact ⟨e.symm ⟨z, hz⟩, by rw [Equiv.apply_symm_apply]; exact hzu⟩
        intro a b
        suffices ∀ u v : Fin M.F, Relation.EqvGen M.step u v →
            ∀ p q : Fin M'.F, M.SameVertex (e p).1 u → M.SameVertex (e q).1 v →
              Relation.EqvGen M'.step p q from
          this (e a).1 (e b).1 (hM.2.2.2.2 (e a).1 (e b).1) a b (M.sameVertex_refl _) (M.sameVertex_refl _)
        intro u v hr
        induction hr with
        | rel u v huv =>
          intro p q hp hq
          rcases huv with rfl | rfl | rfl
          · by_cases hse : M.SameEdge x u
            · rcases (M.sameEdge_iff hM).mp hse with hu | hu | hu | hu
              · rw [hu] at hp hq; exact hxy_conn p q hp hq
              · rw [hu, hM.t0_t0] at hq; rw [hu] at hp; exact Relation.EqvGen.symm _ _ (hxy_conn q p hq hp)
              · rw [hu] at hp hq
                exact hxy_conn p q (hp.trans (M.sameVertex_t2 x).symm)
                  (hq.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm))
              · rw [hu, hM.t0_t0] at hq; rw [hu] at hp
                exact Relation.EqvGen.symm _ _ (hxy_conn q p
                  (hq.trans (M.sameVertex_t2 x).symm)
                  (hp.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)))
            · let pu : Fin M'.F := e.symm ⟨u, hse⟩
              let pu0 : Fin M'.F := e.symm ⟨M.t0 u, fun h => hse (h.trans (M.sameEdge_t0 u).symm)⟩
              have h1 : M.SameVertex (e p).1 (e pu).1 := by
                dsimp only [pu]; rw [Equiv.apply_symm_apply]; exact hp
              have h2 : M.SameVertex (e pu0).1 (e q).1 := by
                dsimp only [pu0]; rw [Equiv.apply_symm_apply]; exact hq.symm
              exact Relation.EqvGen.trans _ _ _ (hsv_conn p pu h1)
                (Relation.EqvGen.trans _ _ _ (hedge_conn u hse) (hsv_conn pu0 q h2))
          · exact hsv_conn p q (hp.trans ((M.sameVertex_t1 u).trans hq.symm))
          · exact hsv_conn p q (hp.trans ((M.sameVertex_t2 u).trans hq.symm))
        | refl _ => intro p q hp hq; exact hsv_conn p q (hp.trans hq.symm)
        | symm _ _ _ ih => intro p q hp hq; exact Relation.EqvGen.symm _ _ (ih q p hq hp)
        | trans _ w _ _ _ ih1 ih2 =>
          intro p q hp hq
          obtain ⟨r, hrw⟩ := hex w
          exact Relation.EqvGen.trans _ _ _ (ih1 p r hp hrw) (ih2 r q hrw hq)
      rcases hM.sameFace_iff_orbits.mp hnf with horb | horb
      · have h := Map.deleteEdge_of_sameFaceOrbit hM x hE2 hpend.1 hpend.2 horb hconn
        exact ⟨h.1, by omega⟩
      · have h := Map.deleteEdge_of_sameFaceOrbit_t0 hM x hE2 hpend.1 hpend.2 horb hconn
        exact ⟨h.1, by omega⟩

/-- Euler's edge bound for any connected simple graph `Q` (`Q.n ≥ 3`) embedded in a closed map `M`:
`(Q.m : ℤ) ≤ 3 * Q.n - 3 * M.eulerChar`. -/
public theorem euler_edge_bound_of_embedsInMap {Q : Graph} (hQ_simple : Q.IsSimple)
    (hQ_n : 3 ≤ Q.n) (hQ_conn : Q.IsConnectedSet (Set.Iio Q.n))
    {M : Map} (hM : M.IsClosed) (hemb : Q.EmbedsInMap M) :
    (Q.m : ℤ) ≤ 3 * (Q.n : ℤ) - 3 * M.eulerChar := by
  classical
  suffices ∀ (E : ℕ) (M : Map), M.IsClosed → Nat.card (Quot M.eStep) = E →
      Q.EmbedsInMap M → (Q.m : ℤ) ≤ 3 * (Q.n : ℤ) - 3 * M.eulerChar from
    this (Nat.card (Quot M.eStep)) M hM rfl hemb
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro M hM hE hemb
    obtain ⟨φ, ψ, hφ_inj, hψ_inj, hψ_ends⟩ := hemb
    -- Check whether every edge of `M` is in the image of `ψ`.
    by_cases hall : ∀ x : Fin M.F, ∃ j : Fin Q.m, M.SameEdge x (ψ j)
    · -- Every edge of `M` is an edge of `Q`: `E(M) = Q.m`, `V(M) = Q.n`, no loops, no parallel edges!
      have hEm : Nat.card (Quot M.eStep) = Q.m := by
        let f : Fin Q.m → Quot M.eStep := fun j => Quot.mk M.eStep (ψ j)
        have hbij : Function.Bijective f := by
          refine ⟨fun i j hij => hψ_inj i j hij, fun q => ?_⟩
          induction q using Quot.ind with | _ x =>
          obtain ⟨j, hj⟩ := hall x
          exact ⟨j, hj.symm⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
      -- Every vertex of `M` is incident to some edge of `M` = some `ψ j`, hence lies in `φ(V(Q))`!
      have hVn : Nat.card (Quot M.vStep) = Q.n := by
        let f : Fin Q.n → Quot M.vStep := fun u => Quot.mk M.vStep (φ u.1)
        have hbij : Function.Bijective f := by
          refine ⟨fun a b hab => Fin.ext (hφ_inj a.1 a.2 b.1 b.2 hab), fun q => ?_⟩
          induction q using Quot.ind with | _ x =>
          obtain ⟨j, hj⟩ := hall x
          have hev := hQ_simple.1 _ (List.getElem_mem j.2)
          rcases (M.sameEdge_iff hM).mp hj.symm with h | h | h | h
          · exact ⟨⟨(Q.edge j).1, hev.1⟩, (h ▸ (hψ_ends j).1).symm⟩
          · exact ⟨⟨(Q.edge j).2, hev.2⟩, (h ▸ (hψ_ends j).2).symm⟩
          · exact ⟨⟨(Q.edge j).1, hev.1⟩, by rw [h]; exact (hψ_ends j).1.symm.trans (M.sameVertex_t2 (ψ j))⟩
          · exact ⟨⟨(Q.edge j).2, hev.2⟩, by rw [h, hM.t0_t2]; exact (hψ_ends j).2.symm.trans (M.sameVertex_t2 (M.t0 (ψ j)))⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
      have hnl : ∀ x : Fin M.F, ¬ M.SameVertex x (M.t0 x) := by
        intro x hloop
        obtain ⟨j, hj⟩ := hall x
        have hev := hQ_simple.1 _ (List.getElem_mem j.2)
        have hne := hQ_simple.2.1 _ (List.getElem_mem j.2)
        have hsv_j : M.SameVertex (ψ j) (M.t0 (ψ j)) := by
          rcases (M.sameEdge_iff hM).mp hj.symm with h | h | h | h
          · exact h ▸ hloop
          · have h1 := h ▸ hloop; rw [hM.t0_t0] at h1; exact h1.symm
          · have h1 : M.SameVertex (M.t2 (ψ j)) (M.t0 (M.t2 (ψ j))) := h ▸ hloop
            rw [hM.t0_t2] at h1
            exact (M.sameVertex_t2 (ψ j)).trans (h1.trans (M.sameVertex_t2 (M.t0 (ψ j))).symm)
          · have h1 : M.SameVertex (M.t0 (M.t2 (ψ j))) (M.t0 (M.t0 (M.t2 (ψ j)))) := h ▸ hloop
            rw [hM.t0_t0, hM.t0_t2] at h1
            exact (M.sameVertex_t2 (ψ j)).trans (h1.symm.trans (M.sameVertex_t2 (M.t0 (ψ j))).symm)
        exact hne (hφ_inj _ hev.1 _ hev.2 ((hψ_ends j).1.symm.trans (hsv_j.trans (hψ_ends j).2)))
      have hnp : ∀ x y : Fin M.F,
          ((M.SameVertex x y ∧ M.SameVertex (M.t0 x) (M.t0 y)) ∨
           (M.SameVertex x (M.t0 y) ∧ M.SameVertex (M.t0 x) y)) → M.SameEdge x y := by
        intro x y hpar
        obtain ⟨i, hi⟩ := hall x
        obtain ⟨j, hj⟩ := hall y
        have hevi := hQ_simple.1 _ (List.getElem_mem i.2)
        have hevj := hQ_simple.1 _ (List.getElem_mem j.2)
        have hends : ∀ (z : Fin M.F) (k : Fin Q.m), M.SameEdge z (ψ k) →
            (M.SameVertex z (φ (Q.edge k).1) ∧ M.SameVertex (M.t0 z) (φ (Q.edge k).2)) ∨
            (M.SameVertex z (φ (Q.edge k).2) ∧ M.SameVertex (M.t0 z) (φ (Q.edge k).1)) := by
          intro z k hk
          rcases (M.sameEdge_iff hM).mp hk.symm with rfl | rfl | rfl | rfl
          · exact Or.inl (hψ_ends k)
          · exact Or.inr ⟨(hψ_ends k).2, by rw [hM.t0_t0]; exact (hψ_ends k).1⟩
          · exact Or.inl ⟨(M.sameVertex_t2 _).symm.trans (hψ_ends k).1,
              by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm.trans (hψ_ends k).2⟩
          · exact Or.inr ⟨by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm.trans (hψ_ends k).2,
              by rw [hM.t0_t0]; exact (M.sameVertex_t2 _).symm.trans (hψ_ends k).1⟩
        have hsym_eq : s(Q.edges[i.1].1, Q.edges[i.1].2) = s(Q.edges[j.1].1, Q.edges[j.1].2) := by
          rcases hends x i hi with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
          rcases hends y j hj with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
          rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.1 (hx1.symm.trans (h1.trans hy1)))
              (hφ_inj _ hevi.2 _ hevj.2 (hx2.symm.trans (h2.trans hy2)))
          · exact (congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.2 (hx1.symm.trans (h1.trans hy2)))
              (hφ_inj _ hevi.2 _ hevj.1 (hx2.symm.trans (h2.trans hy1)))).trans Sym2.eq_swap
          · exact (congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.2 (hx1.symm.trans (h1.trans hy1)))
              (hφ_inj _ hevi.2 _ hevj.1 (hx2.symm.trans (h2.trans hy2)))).trans Sym2.eq_swap
          · exact congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.1 (hx1.symm.trans (h1.trans hy2)))
              (hφ_inj _ hevi.2 _ hevj.2 (hx2.symm.trans (h2.trans hy1)))
          · exact (congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.2 (hx2.symm.trans (h2.trans hy2)))
              (hφ_inj _ hevi.2 _ hevj.1 (hx1.symm.trans (h1.trans hy1)))).trans Sym2.eq_swap
          · exact congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.1 (hx2.symm.trans (h2.trans hy1)))
              (hφ_inj _ hevi.2 _ hevj.2 (hx1.symm.trans (h1.trans hy2)))
          · exact congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.1 (hx2.symm.trans (h2.trans hy2)))
              (hφ_inj _ hevi.2 _ hevj.2 (hx1.symm.trans (h1.trans hy1)))
          · exact (congrArg₂ (fun a b => s(a, b))
              (hφ_inj _ hevi.1 _ hevj.2 (hx2.symm.trans (h2.trans hy1)))
              (hφ_inj _ hevi.2 _ hevj.1 (hx1.symm.trans (h1.trans hy2)))).trans Sym2.eq_swap
        have hij : i = j := by
          have hnd := hQ_simple.2.2
          have hget : (Q.edges.map fun e => s(e.1, e.2))[i.1]'(by simp [Graph.m]; exact i.2) =
              (Q.edges.map fun e => s(e.1, e.2))[j.1]'(by simp [Graph.m]; exact j.2) := by
            simpa using hsym_eq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)
        subst hij
        exact hi.trans hj.symm
      have hbound := euler_simple_map_edge_bound hM (by omega) hnl hnp
      omega
    · -- There is an edge `x` of `M` NOT in `ψ(E(Q))`!
      push Not at hall
      obtain ⟨x, hx_notQ⟩ := hall
      -- First note `Q.m ≥ 1` (since `Q.n ≥ 3` and `Q` is connected), so `E ≥ 2`.
      have hQm_pos : 0 < Q.m := by
        obtain ⟨w⟩ := hQ_conn.preconnected ⟨0, show 0 < Q.n by omega⟩ ⟨1, show 1 < Q.n by omega⟩
        cases w with
        | cons h12 _ =>
          obtain ⟨_, e, he, _⟩ := h12
          exact List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
      have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by
        have hne : Quot.mk M.eStep x ≠ Quot.mk M.eStep (ψ ⟨0, hQm_pos⟩) := fun h => hx_notQ ⟨0, hQm_pos⟩ h
        let g : Bool → Quot M.eStep := fun b => if b then Quot.mk M.eStep x else Quot.mk M.eStep (ψ ⟨0, hQm_pos⟩)
        have hinj : Function.Injective g := by
          intro a b hab; cases a <;> cases b <;> simp [g] at hab ⊢
          · exact absurd hab.symm hne
          · exact absurd hab hne
        have hle := Nat.card_le_card_of_injective g hinj
        simpa using hle
      -- Split: is `x` a non-loop with at least one endpoint outside `φ(V(Q))`?
      by_cases hcont : ¬ M.SameVertex x (M.t0 x) ∧
          (¬ (∃ u < Q.n, M.SameVertex x (φ u)) ∨ ¬ (∃ v < Q.n, M.SameVertex (M.t0 x) (φ v)))
      · -- Contract `x`!
        obtain ⟨hnl, hout⟩ := hcont
        let M' := M.contractEdge x
        let e := M.contractEdgeEquiv x
        have hcont_res := Map.contractEdge_of_nonLoop hM x hE2 hnl
        have hE' : Nat.card (Quot M'.eStep) = E - 1 := by
          rw [← hE]; exact Map.card_eStep_contractEdge hM x hE2
        -- Build `φ'`, `ψ'` for `Q.EmbedsInMap M'`.
        have hψ_notx : ∀ j : Fin Q.m, ¬ M.SameEdge x (ψ j) := fun j => hx_notQ j
        let ψ' : Fin Q.m → Fin M'.F := fun j => e.symm ⟨ψ j, hψ_notx j⟩
        -- For every `u < Q.n`, `u` is incident to some edge of `Q` (since `Q` is connected, `Q.n ≥ 3`),
        -- hence has a flag in `EdgeCompl x` at vertex `φ u`!
        have hφ_compl : ∀ u : ℕ, u < Q.n → ∃ z : Fin M.F, ¬ M.SameEdge x z ∧ M.SameVertex z (φ u) := by
          intro u hu
          have hv : ∃ v < Q.n, v ≠ u := if h0 : u = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, by omega⟩
          obtain ⟨v, hv_lt, hvu⟩ := hv
          obtain ⟨w⟩ := hQ_conn.preconnected ⟨u, hu⟩ ⟨v, hv_lt⟩
          cases w with
          | nil => exact absurd rfl hvu
          | cons h12 _ =>
            obtain ⟨_, ed, hed, hj⟩ := h12
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed
            let j : Fin Q.m := ⟨idx, hidx⟩
            rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨ψ j, hψ_notx j, (hψ_ends j).1.trans (by rw [show (Q.edge j).1 = u from h1])⟩
            · exact ⟨M.t0 (ψ j), fun h => hψ_notx j (h.trans (M.sameEdge_t0 _).symm),
                (hψ_ends j).2.trans (by rw [show (Q.edge j).2 = u from h2])⟩
        let φ' : ℕ → Fin M'.F := fun u =>
          if hu : u < Q.n then e.symm ⟨(hφ_compl u hu).choose, (hφ_compl u hu).choose_spec.1⟩
          else ⟨0, hcont_res.1.1⟩
        have hφ'_sv : ∀ u (hu : u < Q.n), M.SameVertex (e (φ' u)).1 (φ u) := fun u hu => by
          simp only [φ', hu, ↓reduceDIte, Equiv.apply_symm_apply]
          exact (hφ_compl u hu).choose_spec.2
        have hemb' : Q.EmbedsInMap M' := by
          refine ⟨φ', ψ', ?_, ?_, ?_⟩
          · intro u hu v hv hsv
            rw [hcont_res.2.2.1] at hsv
            rcases hsv with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hφ_inj u hu v hv ((hφ'_sv u hu).symm.trans (h1.trans (hφ'_sv v hv)))
            · exfalso
              rcases hout with hnotx | hnot0
              · exact hnotx ⟨u, hu, h1.trans (hφ'_sv u hu)⟩
              · exact hnot0 ⟨v, hv, h2.trans (hφ'_sv v hv)⟩
            · exfalso
              rcases hout with hnotx | hnot0
              · exact hnotx ⟨v, hv, h2.trans (hφ'_sv v hv)⟩
              · exact hnot0 ⟨u, hu, h1.trans (hφ'_sv u hu)⟩
          · intro i j hse
            rw [Map.contractEdge_sameEdge_iff hM x] at hse
            dsimp only [ψ'] at hse
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hse
            exact hψ_inj i j hse
          · intro j
            have hev := hQ_simple.1 _ (List.getElem_mem j.2)
            constructor
            · rw [hcont_res.2.2.1]; left
              dsimp only [ψ']; rw [Equiv.apply_symm_apply]
              exact (hψ_ends j).1.trans (hφ'_sv _ hev.1).symm
            · rw [hcont_res.2.2.1]; left
              have ht0 : (e (M'.t0 (ψ' j))).1 = M.t0 (ψ j) := by
                rw [Map.contractEdgeEquiv_t0]; dsimp only [ψ']; rw [Equiv.apply_symm_apply]
              rw [ht0]
              exact (hψ_ends j).2.trans (hφ'_sv _ hev.2).symm
        have hle := ih (E - 1) (by omega) M' hcont_res.1 hE' hemb'
        rw [hcont_res.2.2.2.2.1] at hle
        exact hle
      · -- Either `x` is a loop OR both endpoints of `x` lie in `φ(V(Q))`: DELETE `x`!
        have hbypass : ∃ (k : ℕ) (f : Fin (k + 1) → Fin M.F),
            M.SameVertex (f 0) x ∧ M.SameVertex (f ⟨k, Nat.lt_succ_self k⟩) (M.t0 x) ∧
            ∀ i : Fin k, ∃ z : Fin M.F, ¬ M.SameEdge x z ∧
              M.SameVertex (f ⟨i.1, by omega⟩) z ∧ M.SameVertex (f ⟨i.1 + 1, by omega⟩) (M.t0 z) := by
          by_cases hloop : M.SameVertex x (M.t0 x)
          · exact ⟨0, fun _ => x, M.sameVertex_refl x, hloop, fun i => Fin.elim0 i⟩
          · push Not at hcont
            obtain ⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩ := hcont hloop
            obtain ⟨w⟩ := hQ_conn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
            -- Convert `w : (Q.adj.induce (Set.Iio Q.n)).Walk ⟨u, hu⟩ ⟨v, hv⟩` into a bypass chain!
            have hwalk_chain : ∀ {a b : Set.Iio Q.n}
                (p : (Q.adj.induce (Set.Iio Q.n)).Walk a b),
                ∃ (k : ℕ) (f : Fin (k + 1) → Fin M.F),
                  M.SameVertex (f 0) (φ a.1) ∧ M.SameVertex (f ⟨k, Nat.lt_succ_self k⟩) (φ b.1) ∧
                  ∀ i : Fin k, ∃ z : Fin M.F, ¬ M.SameEdge x z ∧
                    M.SameVertex (f ⟨i.1, by omega⟩) z ∧ M.SameVertex (f ⟨i.1 + 1, by omega⟩) (M.t0 z) := by
              intro a b p
              induction p with
              | @nil a0 => exact ⟨0, fun _ => φ a0.1, M.sameVertex_refl _, M.sameVertex_refl _, fun i => Fin.elim0 i⟩
              | @cons a1 a2 a3 h12 rest ihp =>
                obtain ⟨k, f, hf0, hfk, hst⟩ := ihp
                obtain ⟨_, ed, hed, hj⟩ := h12
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed
                let j : Fin Q.m := ⟨idx, hidx⟩
                obtain ⟨z0, hz0, hz0_1, hz0_2⟩ : ∃ z0 : Fin M.F, ¬ M.SameEdge x z0 ∧
                    M.SameVertex (φ a1.1) z0 ∧ M.SameVertex (φ a2.1) (M.t0 z0) := by
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · change (Q.edge j).1 = a1.1 at h1; change (Q.edge j).2 = a2.1 at h2
                    exact ⟨ψ j, hx_notQ j, (by rw [← h1]; exact (hψ_ends j).1.symm),
                      (by rw [← h2]; exact (hψ_ends j).2.symm)⟩
                  · change (Q.edge j).1 = a2.1 at h1; change (Q.edge j).2 = a1.1 at h2
                    exact ⟨M.t0 (ψ j), fun h => hx_notQ j (h.trans (M.sameEdge_t0 _).symm),
                      (by rw [← h2]; exact (hψ_ends j).2.symm),
                      (by rw [hM.t0_t0, ← h1]; exact (hψ_ends j).1.symm)⟩
                let f' : Fin (k + 2) → Fin M.F := fun idx =>
                  if h0 : idx.1 = 0 then φ a1.1 else f ⟨idx.1 - 1, by omega⟩
                refine ⟨k + 1, f', M.sameVertex_refl _, ?_, ?_⟩
                · simp only [f', show k + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]; exact hfk
                · intro i
                  by_cases hi0 : i.1 = 0
                  · refine ⟨z0, hz0, ?_, ?_⟩
                    · simp only [f', hi0, ↓reduceDIte]; exact hz0_1
                    · simp only [f', hi0, Nat.add_sub_cancel]
                      exact hf0.trans hz0_2
                  · obtain ⟨z, hz, h1, h2⟩ := hst ⟨i.1 - 1, by omega⟩
                    refine ⟨z, hz, ?_, ?_⟩
                    · simp only [f', hi0, ↓reduceDIte]; exact h1
                    · simp only [f', show i.1 + 1 ≠ 0 by omega, ↓reduceDIte,
                        show i.1 + 1 - 1 = i.1 - 1 + 1 by omega]; exact h2
            obtain ⟨k, f, hf0, hfk, hst⟩ := hwalk_chain w
            exact ⟨k, f, hf0.trans hux.symm, hfk.trans hvx.symm, hst⟩
        obtain ⟨hM'_closed, hχ_le⟩ := deleteEdge_closed_and_eulerChar_ge hM x hE2 hbypass
        let M' := M.deleteEdge x
        let e := M.deleteEdgeEquiv x
        have hE' : Nat.card (Quot M'.eStep) = E - 1 := by
          rw [← hE]; exact Map.card_eStep_deleteEdge hM x hE2
        have hψ_notx : ∀ j : Fin Q.m, ¬ M.SameEdge x (ψ j) := fun j => hx_notQ j
        let ψ' : Fin Q.m → Fin M'.F := fun j => e.symm ⟨ψ j, hψ_notx j⟩
        have hφ_compl : ∀ u : ℕ, u < Q.n → ∃ z : Fin M.F, ¬ M.SameEdge x z ∧ M.SameVertex z (φ u) := by
          intro u hu
          have hv : ∃ v < Q.n, v ≠ u := if h0 : u = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, by omega⟩
          obtain ⟨v, hv_lt, hvu⟩ := hv
          obtain ⟨w⟩ := hQ_conn.preconnected ⟨u, hu⟩ ⟨v, hv_lt⟩
          cases w with
          | nil => exact absurd rfl hvu
          | cons h12 _ =>
            obtain ⟨_, ed, hed, hj⟩ := h12
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed
            let j : Fin Q.m := ⟨idx, hidx⟩
            rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨ψ j, hψ_notx j, (hψ_ends j).1.trans (by rw [show (Q.edge j).1 = u from h1])⟩
            · exact ⟨M.t0 (ψ j), fun h => hψ_notx j (h.trans (M.sameEdge_t0 _).symm),
                (hψ_ends j).2.trans (by rw [show (Q.edge j).2 = u from h2])⟩
        let φ' : ℕ → Fin M'.F := fun u =>
          if hu : u < Q.n then e.symm ⟨(hφ_compl u hu).choose, (hφ_compl u hu).choose_spec.1⟩
          else ⟨0, hM'_closed.1⟩
        have hφ'_sv : ∀ u (hu : u < Q.n), M.SameVertex (e (φ' u)).1 (φ u) := fun u hu => by
          simp only [φ', hu, ↓reduceDIte, Equiv.apply_symm_apply]
          exact (hφ_compl u hu).choose_spec.2
        have hemb' : Q.EmbedsInMap M' := by
          refine ⟨φ', ψ', ?_, ?_, ?_⟩
          · intro u hu v hv hsv
            rw [Map.deleteEdge_sameVertex_iff hM x] at hsv
            exact hφ_inj u hu v hv ((hφ'_sv u hu).symm.trans (hsv.trans (hφ'_sv v hv)))
          · intro i j hse
            rw [Map.deleteEdge_sameEdge_iff hM x] at hse
            dsimp only [ψ'] at hse
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hse
            exact hψ_inj i j hse
          · intro j
            have hev := hQ_simple.1 _ (List.getElem_mem j.2)
            constructor
            · rw [Map.deleteEdge_sameVertex_iff hM x]
              dsimp only [ψ']; rw [Equiv.apply_symm_apply]
              exact (hψ_ends j).1.trans (hφ'_sv _ hev.1).symm
            · rw [Map.deleteEdge_sameVertex_iff hM x]
              have ht0 : (e (M'.t0 (ψ' j))).1 = M.t0 (ψ j) := by
                rw [Map.deleteEdgeEquiv_t0]; dsimp only [ψ']; rw [Equiv.apply_symm_apply]
              rw [ht0]
              exact (hψ_ends j).2.trans (hφ'_sv _ hev.2).symm
        have hle := ih (E - 1) (by omega) M' hM'_closed hE' hemb'
        dsimp only [M'] at hle
        omega

/-! ## Section 3: Contracting minor branches in a closed map -/

/-- Contracting connected minor branches inside a closed map `M` preserves `M.IsClosed` and
`M.eulerChar`: if `Q` is a simple connected graph (`Q.n ≥ 3`) that is a minor of `I`, and `I`
embeds in a closed map `M`, then `(Q.m : ℤ) ≤ 3 * Q.n - 3 * M.eulerChar`. -/
public theorem euler_edge_bound_of_map_minor {Q I : Graph} (hQ_simple : Q.IsSimple)
    (hQ_n : 3 ≤ Q.n) (hQ_conn : Q.IsConnectedSet (Set.Iio Q.n))
    {M : Map} (hM : M.IsClosed) (hemb : I.EmbedsInMap M) (hmin : Q.HasMinor I) :
    (Q.m : ℤ) ≤ 3 * (Q.n : ℤ) - 3 * M.eulerChar := by
  classical
  obtain ⟨mod, hmod⟩ := hmin
  -- Helper: a map-level minor model of `Q` inside a closed map `M`:
  -- each `u < Q.n` has a nonempty finite set of map vertex classes `B u`, pairwise disjoint,
  -- each `B u` connected by edges of `M`, and each `j : Fin Q.m` has an edge `ψ j` joining
  -- `B (Q.edge j).1` to `B (Q.edge j).2`.
  let _ : Fintype (Quot M.vStep) := Fintype.ofFinite _
  -- Induct on `totalExcess = ∑ u ∈ Finset.range Q.n, ((B u).card - 1)`!
  suffices ∀ (ex : ℕ) (M' : Map) (hM' : M'.IsClosed),
      (∃ (B : Fin Q.n → Finset (Quot M'.vStep)) (ψ : Fin Q.m → Fin M'.F),
        (∀ u, (B u).Nonempty) ∧
        (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
        (∀ u, ∀ a ∈ B u, ∀ b ∈ B u,
          Relation.ReflTransGen
            (fun p q => p ∈ B u ∧ q ∈ B u ∧
              ∃ x : Fin M'.F, Quot.mk M'.vStep x = p ∧ Quot.mk M'.vStep (M'.t0 x) = q) a b) ∧
        (∀ j : Fin Q.m, Quot.mk M'.vStep (ψ j) ∈ B ⟨(Q.edge j).1, (hQ_simple.1 _ (List.getElem_mem j.2)).1⟩ ∧
          Quot.mk M'.vStep (M'.t0 (ψ j)) ∈ B ⟨(Q.edge j).2, (hQ_simple.1 _ (List.getElem_mem j.2)).2⟩) ∧
        (∑ u : Fin Q.n, ((B u).card - 1)) = ex) →
      (Q.m : ℤ) ≤ 3 * (Q.n : ℤ) - 3 * M'.eulerChar by
    -- Build initial map-level minor model in `M` from `hemb` and `hmod`.
    obtain ⟨φI, ψI, hφI_inj, hψI_inj, hψI_ends⟩ := hemb
    let B0 : Fin Q.n → Finset (Quot M.vStep) := fun u =>
      (mod.branch.getD u.1 []).toFinset.image (fun v => Quot.mk M.vStep (φI v))
    have hB0_ne : ∀ u, (B0 u).Nonempty := fun u => by
      obtain ⟨⟨v, hv⟩⟩ := (hmod.2.2.2.1 u.1 u.2).nonempty
      exact ⟨Quot.mk M.vStep (φI v), Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)⟩
    have hB0_disj : ∀ u v, u ≠ v → Disjoint (B0 u) (B0 v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro q hqu hqv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqu
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hqv
      have ha' : a ∈ mod.branchSet u.1 := List.mem_toFinset.mp ha
      have hb' : b ∈ mod.branchSet v.1 := List.mem_toFinset.mp hb
      have hab : b = a := hφI_inj b (hmod.2.2.1 v.1 v.2 b hb') a (hmod.2.2.1 u.1 u.2 a ha') hba
      subst hab
      exact Set.disjoint_left.mp (hmod.2.2.2.2.1 u.1 u.2 v.1 v.2 (Fin.val_ne_of_ne huv)) ha' hb'
    have hB0_conn : ∀ u, ∀ a ∈ B0 u, ∀ b ∈ B0 u,
        Relation.ReflTransGen
          (fun p q => p ∈ B0 u ∧ q ∈ B0 u ∧
            ∃ x : Fin M.F, Quot.mk M.vStep x = p ∧ Quot.mk M.vStep (M.t0 x) = q) a b := by
      intro u a ha b hb
      obtain ⟨va, hva, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨vb, hvb, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨w⟩ := (hmod.2.2.2.1 u.1 u.2).preconnected ⟨va, List.mem_toFinset.mp hva⟩ ⟨vb, List.mem_toFinset.mp hvb⟩
      suffices ∀ {s t : mod.branchSet u.1} (_ : (I.adj.induce (mod.branchSet u.1)).Walk s t),
          Relation.ReflTransGen
            (fun p q => p ∈ B0 u ∧ q ∈ B0 u ∧
              ∃ x : Fin M.F, Quot.mk M.vStep x = p ∧ Quot.mk M.vStep (M.t0 x) = q)
            (Quot.mk M.vStep (φI s.1)) (Quot.mk M.vStep (φI t.1)) from this w
      intro s t w
      induction w with
      | nil => exact .refl
      | @cons p1 p2 _ h12 _ ih =>
        obtain ⟨_, ed, hed, hj⟩ := h12
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed
        let eI : Fin I.m := ⟨idx, hidx⟩
        obtain ⟨z, hz1, hz2⟩ : ∃ z : Fin M.F,
            Quot.mk M.vStep z = Quot.mk M.vStep (φI p1.1) ∧
            Quot.mk M.vStep (M.t0 z) = Quot.mk M.vStep (φI p2.1) := by
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨ψI eI, (hψI_ends eI).1.trans (by rw [show (I.edge eI).1 = p1.1 from h1]),
              (hψI_ends eI).2.trans (by rw [show (I.edge eI).2 = p2.1 from h2])⟩
          · exact ⟨M.t0 (ψI eI), (hψI_ends eI).2.trans (by rw [show (I.edge eI).2 = p1.1 from h2]),
              by rw [hM.t0_t0]; exact (hψI_ends eI).1.trans (by rw [show (I.edge eI).1 = p2.1 from h1])⟩
        have hstep : Quot.mk M.vStep (φI p1.1) ∈ B0 u ∧ Quot.mk M.vStep (φI p2.1) ∈ B0 u ∧
            ∃ z : Fin M.F, Quot.mk M.vStep z = Quot.mk M.vStep (φI p1.1) ∧
              Quot.mk M.vStep (M.t0 z) = Quot.mk M.vStep (φI p2.1) :=
          ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr p1.2),
           Finset.mem_image_of_mem _ (List.mem_toFinset.mpr p2.2), z, hz1, hz2⟩
        exact Relation.ReflTransGen.head hstep ih
    have hψ0_ex : ∀ j : Fin Q.m, ∃ z : Fin M.F,
        Quot.mk M.vStep z ∈ B0 ⟨(Q.edge j).1, (hQ_simple.1 _ (List.getElem_mem j.2)).1⟩ ∧
        Quot.mk M.vStep (M.t0 z) ∈ B0 ⟨(Q.edge j).2, (hQ_simple.1 _ (List.getElem_mem j.2)).2⟩ := by
      intro j
      obtain ⟨hgm, a, ha, b, hb, hj⟩ := hmod.2.2.2.2.2 j
      let eI : Fin I.m := ⟨mod.edge.getD j 0, hgm⟩
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨ψI eI, ?_, ?_⟩
        · have : Quot.mk M.vStep (ψI eI) = Quot.mk M.vStep (φI a) :=
            (hψI_ends eI).1.trans (by rw [show (I.edge eI).1 = a from h1])
          rw [this]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)
        · have : Quot.mk M.vStep (M.t0 (ψI eI)) = Quot.mk M.vStep (φI b) :=
            (hψI_ends eI).2.trans (by rw [show (I.edge eI).2 = b from h2])
          rw [this]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)
      · refine ⟨M.t0 (ψI eI), ?_, ?_⟩
        · have : Quot.mk M.vStep (M.t0 (ψI eI)) = Quot.mk M.vStep (φI a) :=
            (hψI_ends eI).2.trans (by rw [show (I.edge eI).2 = a from h2])
          rw [this]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)
        · have : Quot.mk M.vStep (M.t0 (M.t0 (ψI eI))) = Quot.mk M.vStep (φI b) := by
            rw [hM.t0_t0]; exact (hψI_ends eI).1.trans (by rw [show (I.edge eI).1 = b from h1])
          rw [this]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)
    exact this (∑ u : Fin Q.n, ((B0 u).card - 1)) M hM
      ⟨B0, fun j => (hψ0_ex j).choose, hB0_ne, hB0_disj, hB0_conn, fun j => (hψ0_ex j).choose_spec, rfl⟩
  -- Proof of the strong induction on `ex = ∑ ((B u).card - 1)`.
  intro ex
  induction ex using Nat.strong_induction_on with
  | ind ex ih =>
    intro M' hM' ⟨B, ψ, hB_ne, hB_disj, hB_conn, hψ_ends, hex⟩
    by_cases h0 : ex = 0
    · -- Every branch `B u` has cardinality `1`! Directly get `Q.EmbedsInMap M'`!
      have hcard1 : ∀ u : Fin Q.n, (B u).card = 1 := fun u => by
        have hpos : 1 ≤ (B u).card := Finset.one_le_card.mpr (hB_ne u)
        have hle : (B u).card - 1 ≤ ∑ v : Fin Q.n, ((B v).card - 1) :=
          Finset.single_le_sum (f := fun v : Fin Q.n => (B v).card - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      have hrep : ∀ u : Fin Q.n, ∃ f : Fin M'.F, B u = {Quot.mk M'.vStep f} := fun u => by
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hcard1 u)
        induction q using Quot.ind with | _ f => exact ⟨f, hq⟩
      let φ : ℕ → Fin M'.F := fun u => if hu : u < Q.n then (hrep ⟨u, hu⟩).choose else ⟨0, hM'.1⟩
      have hφ_eq : ∀ (u : Fin Q.n), B u = {Quot.mk M'.vStep (φ u.1)} := fun u => by
        simp only [φ, u.2, ↓reduceDIte]; exact (hrep u).choose_spec
      have hemb' : Q.EmbedsInMap M' := by
        refine ⟨φ, ψ, ?_, ?_, ?_⟩
        · intro u hu v hv hsv
          by_contra hne
          have hmem_u : Quot.mk M'.vStep (φ u) ∈ B ⟨u, hu⟩ := by rw [hφ_eq]; exact Finset.mem_singleton_self _
          have hmem_v : Quot.mk M'.vStep (φ u) ∈ B ⟨v, hv⟩ := by rw [hφ_eq]; exact Finset.mem_singleton.mpr hsv
          exact Finset.disjoint_left.mp (hB_disj ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h))) hmem_u hmem_v
        · intro i j hse
          have hevi := hQ_simple.1 _ (List.getElem_mem i.2)
          have hevj := hQ_simple.1 _ (List.getElem_mem j.2)
          have hi1 : M'.SameVertex (ψ i) (φ (Q.edge i).1) := by
            have := (hψ_ends i).1; rw [hφ_eq] at this; exact Finset.mem_singleton.mp this
          have hi2 : M'.SameVertex (M'.t0 (ψ i)) (φ (Q.edge i).2) := by
            have := (hψ_ends i).2; rw [hφ_eq] at this; exact Finset.mem_singleton.mp this
          have hj1 : M'.SameVertex (ψ j) (φ (Q.edge j).1) := by
            have := (hψ_ends j).1; rw [hφ_eq] at this; exact Finset.mem_singleton.mp this
          have hj2 : M'.SameVertex (M'.t0 (ψ j)) (φ (Q.edge j).2) := by
            have := (hψ_ends j).2; rw [hφ_eq] at this; exact Finset.mem_singleton.mp this
          have hφ_inj' : ∀ a < Q.n, ∀ b < Q.n, M'.SameVertex (φ a) (φ b) → a = b := fun a ha b hb h => by
            by_contra hne
            have h1 : Quot.mk M'.vStep (φ a) ∈ B ⟨a, ha⟩ := by rw [hφ_eq]; exact Finset.mem_singleton_self _
            have h2 : Quot.mk M'.vStep (φ a) ∈ B ⟨b, hb⟩ := by rw [hφ_eq]; exact Finset.mem_singleton.mpr h
            exact Finset.disjoint_left.mp (hB_disj ⟨a, ha⟩ ⟨b, hb⟩ (fun e => hne (congrArg Fin.val e))) h1 h2
          have hsym_eq : s(Q.edges[i.1].1, Q.edges[i.1].2) = s(Q.edges[j.1].1, Q.edges[j.1].2) := by
            rcases (M'.sameEdge_iff hM').mp hse with h | h | h | h
            · exact congrArg₂ (fun a b => s(a, b))
                (hφ_inj' _ hevi.1 _ hevj.1 (hi1.symm.trans (h ▸ hj1)))
                (hφ_inj' _ hevi.2 _ hevj.2 (hi2.symm.trans (h ▸ hj2)))
            · have h' : M'.t0 (ψ j) = ψ i := by rw [h, hM'.t0_t0]
              exact (congrArg₂ (fun a b => s(a, b))
                (hφ_inj' _ hevi.1 _ hevj.2 (hi1.symm.trans (h' ▸ hj2)))
                (hφ_inj' _ hevi.2 _ hevj.1 (hi2.symm.trans (h ▸ hj1)))).trans Sym2.eq_swap
            · exact congrArg₂ (fun a b => s(a, b))
                (hφ_inj' _ hevi.1 _ hevj.1 (hi1.symm.trans ((M'.sameVertex_t2 _).trans (h ▸ hj1))))
                (hφ_inj' _ hevi.2 _ hevj.2 (hi2.symm.trans ((M'.sameVertex_t2 _).trans (by rw [← hM'.t0_t2, ← h]; exact hj2))))
            · have h' : M'.t0 (ψ j) = M'.t2 (ψ i) := by rw [h, hM'.t0_t0]
              exact (congrArg₂ (fun a b => s(a, b))
                (hφ_inj' _ hevi.1 _ hevj.2 (hi1.symm.trans ((M'.sameVertex_t2 _).trans (h' ▸ hj2))))
                (hφ_inj' _ hevi.2 _ hevj.1 (hi2.symm.trans ((M'.sameVertex_t2 _).trans (by rw [← hM'.t0_t2, ← h]; exact hj1))))).trans Sym2.eq_swap
          have hnd := hQ_simple.2.2
          have hget : (Q.edges.map fun e => s(e.1, e.2))[i.1]'(by simp [Graph.m]; exact i.2) =
              (Q.edges.map fun e => s(e.1, e.2))[j.1]'(by simp [Graph.m]; exact j.2) := by
            simpa using hsym_eq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)
        · intro j
          have h1 := (hψ_ends j).1; rw [hφ_eq] at h1
          have h2 := (hψ_ends j).2; rw [hφ_eq] at h2
          exact ⟨Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2⟩
      exact euler_edge_bound_of_embedsInMap hQ_simple hQ_n hQ_conn hM' hemb'
    · -- Some branch `u₀` has `(B u₀).card ≥ 2`; pick a non-loop edge `x` inside `B u₀` and contract it!
      have hex_u : ∃ u₀ : Fin Q.n, 2 ≤ (B u₀).card := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ u : Fin Q.n, ((B u).card - 1) = 0 :=
          Finset.sum_eq_zero fun u _ => by have := hall u; omega
        omega
      obtain ⟨u₀, hu₀⟩ := hex_u
      obtain ⟨q1, hq1, q2, hq2, hqne⟩ := Finset.one_lt_card.mp (by omega : 1 < (B u₀).card)
      have hreach := hB_conn u₀ q1 hq1 q2 hq2
      -- Find a first step along `hreach` between two distinct vertices of `B u₀`.
      obtain ⟨x, hx1, hx2, hnl⟩ : ∃ x : Fin M'.F,
          Quot.mk M'.vStep x ∈ B u₀ ∧ Quot.mk M'.vStep (M'.t0 x) ∈ B u₀ ∧ ¬ M'.SameVertex x (M'.t0 x) := by
        suffices ∀ a b,
            Relation.ReflTransGen
              (fun p q => p ∈ B u₀ ∧ q ∈ B u₀ ∧
                ∃ x : Fin M'.F, Quot.mk M'.vStep x = p ∧ Quot.mk M'.vStep (M'.t0 x) = q) a b →
            a ≠ b →
            ∃ x : Fin M'.F, Quot.mk M'.vStep x ∈ B u₀ ∧ Quot.mk M'.vStep (M'.t0 x) ∈ B u₀ ∧
              ¬ M'.SameVertex x (M'.t0 x) from this q1 q2 hreach hqne
        intro a b hr
        induction hr with
        | refl => intro h; exact absurd rfl h
        | @tail c d _ hcd ihc =>
          intro had
          by_cases hcd_eq : c = d
          · exact ihc (hcd_eq ▸ had)
          · obtain ⟨hc, hd, x, hxc, hxd⟩ := hcd
            exact ⟨x, hxc ▸ hc, hxd ▸ hd, fun h => hcd_eq (hxc.symm.trans (h.trans hxd))⟩
      -- `M'` has at least 2 edges (since `x` is inside `B u₀`, while `Q` has an edge between distinct branches!).
      have hQm_pos : 0 < Q.m := by
        obtain ⟨w⟩ := hQ_conn.preconnected ⟨0, show 0 < Q.n by omega⟩ ⟨1, show 1 < Q.n by omega⟩
        cases w with
        | cons h12 _ =>
          obtain ⟨_, ed, hed, _⟩ := h12
          exact List.length_pos_iff_exists_mem.mpr ⟨ed, hed⟩
      have hψ_notx : ∀ j : Fin Q.m, ¬ M'.SameEdge x (ψ j) := by
        intro j hse
        have hev := hQ_simple.1 _ (List.getElem_mem j.2)
        have hne := hQ_simple.2.1 _ (List.getElem_mem j.2)
        have hdisj := hB_disj ⟨(Q.edge j).1, hev.1⟩ ⟨(Q.edge j).2, hev.2⟩ (fun h => hne (congrArg Fin.val h))
        -- Both endpoints of `ψ j` are in `B u₀`, contradicting disjointness of `B (edge.1)` and `B (edge.2)`!
        have hboth : Quot.mk M'.vStep (ψ j) ∈ B u₀ ∧ Quot.mk M'.vStep (M'.t0 (ψ j)) ∈ B u₀ := by
          rcases (M'.sameEdge_iff hM').mp hse with h | h | h | h
          · exact ⟨by rw [h]; exact hx1, by rw [h]; exact hx2⟩
          · exact ⟨by rw [h]; exact hx2, by rw [h, hM'.t0_t0]; exact hx1⟩
          · exact ⟨by rw [h, ← M'.sameVertex_t2 x]; exact hx1,
              by rw [h, hM'.t0_t2, ← M'.sameVertex_t2 (M'.t0 x)]; exact hx2⟩
          · exact ⟨by rw [h, hM'.t0_t2, ← M'.sameVertex_t2 (M'.t0 x)]; exact hx2,
              by rw [h, hM'.t0_t0, ← M'.sameVertex_t2 x]; exact hx1⟩
        -- Since `B u₀` meets `B (edge.1)` and `B (edge.2)`, `u₀` equals both endpoints — impossible!
        have heq1 : u₀ = ⟨(Q.edge j).1, hev.1⟩ := by
          by_contra h; exact Finset.disjoint_left.mp (hB_disj _ _ h) hboth.1 (hψ_ends j).1
        have heq2 : u₀ = ⟨(Q.edge j).2, hev.2⟩ := by
          by_contra h; exact Finset.disjoint_left.mp (hB_disj _ _ h) hboth.2 (hψ_ends j).2
        exact hne (congrArg Fin.val (heq1.symm.trans heq2))
      have hE2 : 2 ≤ Nat.card (Quot M'.eStep) := by
        have hne : Quot.mk M'.eStep x ≠ Quot.mk M'.eStep (ψ ⟨0, hQm_pos⟩) := fun h => hψ_notx ⟨0, hQm_pos⟩ h
        let g : Bool → Quot M'.eStep := fun b => if b then Quot.mk M'.eStep x else Quot.mk M'.eStep (ψ ⟨0, hQm_pos⟩)
        have hinj : Function.Injective g := by
          intro a b hab; cases a <;> cases b <;> simp [g] at hab ⊢
          · exact absurd hab.symm hne
          · exact absurd hab hne
        simpa using Nat.card_le_card_of_injective g hinj
      -- Contract `x` in `M'`!
      let M'' := M'.contractEdge x
      let e := M'.contractEdgeEquiv x
      have hcont := Map.contractEdge_of_nonLoop hM' x hE2 hnl
      -- Canonical surjection `π : Quot M'.vStep → Quot M''.vStep` merging `x` and `M'.t0 x`!
      have hex_z : ∀ v : Quot M'.vStep, ∃ f : Fin M''.F,
          Quot.mk M'.vStep (e f).1 = v ∨
          (v = Quot.mk M'.vStep x ∧ Quot.mk M'.vStep (e f).1 = Quot.mk M'.vStep (M'.t0 x)) ∨
          (v = Quot.mk M'.vStep (M'.t0 x) ∧ Quot.mk M'.vStep (e f).1 = Quot.mk M'.vStep x) := by
        intro v
        induction v using Quot.ind with | _ z =>
        by_cases hse : M'.SameEdge x z
        · have hfx_or : (∃ f : Fin M''.F, M'.SameVertex (e f).1 x) ∨
              (∃ f : Fin M''.F, M'.SameVertex (e f).1 (M'.t0 x)) := by
            by_cases h1 : M'.t1 x ≠ M'.t2 x
            · have hne : ¬ M'.SameEdge x (M'.t1 x) := by
                intro h
                rcases (M'.sameEdge_iff hM').mp h with h' | h' | h' | h'
                · exact hM'.t1_ne x h'
                · exact hnl (by rw [← h']; exact M'.sameVertex_t1 x)
                · exact h1 h'
                · exact hnl ((M'.sameVertex_t1 x).trans (by rw [h', hM'.t0_t2]; exact (M'.sameVertex_t2 (M'.t0 x)).symm))
              exact Or.inl ⟨e.symm ⟨M'.t1 x, hne⟩, by rw [Equiv.apply_symm_apply]; exact (M'.sameVertex_t1 x).symm⟩
            · push Not at h1
              have h2 : M'.t1 (M'.t0 x) ≠ M'.t0 (M'.t2 x) := Map.not_both_pendant hM' x hE2 h1
              have hne : ¬ M'.SameEdge x (M'.t1 (M'.t0 x)) := by
                intro h
                rcases (M'.sameEdge_iff hM').mp h with h' | h' | h' | h'
                · have h'' := M'.sameVertex_t1 (M'.t0 x); rw [h'] at h''; exact hnl h''.symm
                · exact hM'.t1_ne (M'.t0 x) h'
                · exact hnl ((M'.sameVertex_t2 x).trans (by rw [← h']; exact (M'.sameVertex_t1 (M'.t0 x)).symm))
                · exact h2 h'
              exact Or.inr ⟨e.symm ⟨M'.t1 (M'.t0 x), hne⟩, by rw [Equiv.apply_symm_apply]; exact (M'.sameVertex_t1 (M'.t0 x)).symm⟩
          have hz_eq : Quot.mk M'.vStep z = Quot.mk M'.vStep x ∨ Quot.mk M'.vStep z = Quot.mk M'.vStep (M'.t0 x) := by
            rcases (M'.sameEdge_iff hM').mp hse with h | h | h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
            · exact Or.inl (by rw [h]; exact (M'.sameVertex_t2 x).symm)
            · exact Or.inr (by rw [h, hM'.t0_t2]; exact (M'.sameVertex_t2 (M'.t0 x)).symm)
          rcases hfx_or with ⟨f, hf⟩ | ⟨f, hf⟩ <;> rcases hz_eq with hz | hz
          · exact ⟨f, Or.inl (hf.trans hz.symm)⟩
          · exact ⟨f, Or.inr (Or.inr ⟨hz, hf⟩)⟩
          · exact ⟨f, Or.inr (Or.inl ⟨hz, hf⟩)⟩
          · exact ⟨f, Or.inl (hf.trans hz.symm)⟩
        · exact ⟨e.symm ⟨z, hse⟩, Or.inl (by rw [Equiv.apply_symm_apply])⟩
      let π : Quot M'.vStep → Quot M''.vStep := fun v => Quot.mk M''.vStep (hex_z v).choose
      have hπ_flag : ∀ f : Fin M''.F, π (Quot.mk M'.vStep (e f).1) = Quot.mk M''.vStep f := by
        intro f
        dsimp only [π]
        rw [show Quot.mk M''.vStep (hex_z _).choose = Quot.mk M''.vStep f ↔ M''.SameVertex (hex_z _).choose f from Iff.rfl,
          hcont.2.2.1]
        rcases (hex_z (Quot.mk M'.vStep (e f).1)).choose_spec with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
      have hπ_eq_iff : ∀ p q : Quot M'.vStep,
          π p = π q ↔ p = q ∨ (p = Quot.mk M'.vStep x ∧ q = Quot.mk M'.vStep (M'.t0 x)) ∨
            (p = Quot.mk M'.vStep (M'.t0 x) ∧ q = Quot.mk M'.vStep x) := by
        intro p q
        dsimp only [π]
        change M''.SameVertex _ _ ↔ _
        rw [hcont.2.2.1]
        have hp := (hex_z p).choose_spec
        have hq := (hex_z q).choose_spec
        rcases hp with hp | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
        rcases hq with hq | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
        · constructor
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl (hp.symm.trans (h.trans hq))
            · exact Or.inr (Or.inl ⟨hp.symm.trans h1.symm, hq.symm.trans h2.symm⟩)
            · exact Or.inr (Or.inr ⟨hp.symm.trans h1.symm, hq.symm.trans h2.symm⟩)
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl (hp.trans hq.symm)
            · exact Or.inr (Or.inl ⟨hp.symm, hq.symm⟩)
            · exact Or.inr (Or.inr ⟨hp.symm, hq.symm⟩)
        · constructor
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨hp.symm.trans (h.trans hq2), hq1⟩)
            · exact Or.inl (hp.symm.trans (h1.symm.trans hq1.symm))
            · exact Or.inr (Or.inr ⟨hp.symm.trans h1.symm, hq1⟩)
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨hp.trans hq1 |>.symm, hq2.symm⟩)
            · exact Or.inr (Or.inl ⟨hp.symm, hq2.symm⟩)
            · exact Or.inl (hp.trans hq2.symm)
        · constructor
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inl ⟨hp.symm.trans (h.trans hq2), hq1⟩)
            · exact Or.inr (Or.inl ⟨hp.symm.trans h1.symm, hq1⟩)
            · exact Or.inl (hp.symm.trans (h1.symm.trans hq1.symm))
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨hp.trans hq1 |>.symm, hq2.symm⟩)
            · exact Or.inl (hp.trans hq2.symm)
            · exact Or.inr (Or.inr ⟨hp.symm, hq2.symm⟩)
        · constructor
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inl ⟨hp1, hq.symm.trans (h.symm.trans hp2)⟩)
            · exact Or.inr (Or.inl ⟨hp1, hq.symm.trans h2.symm⟩)
            · exact Or.inl (hp1.trans (h2.trans hq) |>.symm |>.symm)
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨hp2.symm, hq.trans hp1 |>.symm⟩)
            · exact Or.inl (hp2.trans hq.symm)
            · exact Or.inr (Or.inr ⟨hp2.symm, hq.symm⟩)
        · exact ⟨fun _ => Or.inl (hp1.trans hq1.symm), fun _ => Or.inl (hp2.trans hq2.symm)⟩
        · exact ⟨fun _ => Or.inr (Or.inl ⟨hp1, hq1⟩), fun _ => Or.inr (Or.inr ⟨hp2.symm, hq2.symm⟩)⟩
        · constructor
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨hp1, hq.symm.trans (h.symm.trans hp2)⟩)
            · exact Or.inl (hp1.trans (h2.trans hq))
            · exact Or.inr (Or.inr ⟨hp1, hq.symm.trans h2.symm⟩)
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨hp2.symm, hq.trans hp1 |>.symm⟩)
            · exact Or.inr (Or.inl ⟨hp2.symm, hq.symm⟩)
            · exact Or.inl (hp2.trans hq.symm)
        · exact ⟨fun _ => Or.inr (Or.inr ⟨hp1, hq1⟩), fun _ => Or.inr (Or.inl ⟨hp2.symm, hq2.symm⟩)⟩
        · exact ⟨fun _ => Or.inl (hp1.trans hq1.symm), fun _ => Or.inl (hp2.trans hq2.symm)⟩
      let B' : Fin Q.n → Finset (Quot M''.vStep) := fun u => (B u).image π
      let ψ' : Fin Q.m → Fin M''.F := fun j => e.symm ⟨ψ j, hψ_notx j⟩
      have hB'_ne : ∀ u, (B' u).Nonempty := fun u => (hB_ne u).image π
      have hB'_disj : ∀ u v, u ≠ v → Disjoint (B' u) (B' v) := by
        intro u v huv
        rw [Finset.disjoint_left]
        intro q hqu hqv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqu
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hqv
        rcases (hπ_eq_iff b a).mp hba with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.disjoint_left.mp (hB_disj u v huv) ha hb
        · -- `b = x ∈ B u₀` and `a = t0 x ∈ B u₀`, so `v = u₀` and `u = u₀`, contradicting `u ≠ v`!
          have hu : u = u₀ := by by_contra h; exact Finset.disjoint_left.mp (hB_disj u u₀ h) ha hx2
          have hv : v = u₀ := by by_contra h; exact Finset.disjoint_left.mp (hB_disj v u₀ h) hb hx1
          exact huv (hu.trans hv.symm)
        · have hu : u = u₀ := by by_contra h; exact Finset.disjoint_left.mp (hB_disj u u₀ h) ha hx1
          have hv : v = u₀ := by by_contra h; exact Finset.disjoint_left.mp (hB_disj v u₀ h) hb hx2
          exact huv (hu.trans hv.symm)
      have hB'_conn : ∀ u, ∀ a ∈ B' u, ∀ b ∈ B' u,
          Relation.ReflTransGen
            (fun p q => p ∈ B' u ∧ q ∈ B' u ∧
              ∃ z : Fin M''.F, Quot.mk M''.vStep z = p ∧ Quot.mk M''.vStep (M''.t0 z) = q) a b := by
        intro u a ha b hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
        have hr := hB_conn u p hp q hq
        clear hq
        induction hr with
        | refl => exact .refl
        | @tail c d _ hcd ihc =>
          obtain ⟨hc, hd, z, hzc, hzd⟩ := hcd
          by_cases hse : M'.SameEdge x z
          · -- `π c = π d` because `z` is the contracted edge `x`!
            have hcd_eq : π c = π d := by
              rw [hπ_eq_iff, ← hzc, ← hzd]
              rcases (M'.sameEdge_iff hM').mp hse with h | h | h | h
              · exact Or.inr (Or.inl ⟨by rw [h], by rw [h]⟩)
              · exact Or.inr (Or.inr ⟨by rw [h], by rw [h, hM'.t0_t0]⟩)
              · exact Or.inr (Or.inl ⟨by rw [h]; exact (M'.sameVertex_t2 x).symm,
                  by rw [h, hM'.t0_t2]; exact (M'.sameVertex_t2 (M'.t0 x)).symm⟩)
              · exact Or.inr (Or.inr ⟨by rw [h, hM'.t0_t2]; exact (M'.sameVertex_t2 (M'.t0 x)).symm,
                  by rw [h, hM'.t0_t0]; exact (M'.sameVertex_t2 x).symm⟩)
            rw [← hcd_eq]; exact ihc (Finset.mem_image_of_mem π hc)
          · let f : Fin M''.F := e.symm ⟨z, hse⟩
            have hf1 : Quot.mk M''.vStep f = π c := by
              rw [← hπ_flag f, Equiv.apply_symm_apply, hzc]
            have hf2 : Quot.mk M''.vStep (M''.t0 f) = π d := by
              rw [← hπ_flag (M''.t0 f), Map.contractEdgeEquiv_t0]
              dsimp only [f]; rw [Equiv.apply_symm_apply, hzd]
            exact (ihc (Finset.mem_image_of_mem π hc)).tail ⟨Finset.mem_image_of_mem π hc, Finset.mem_image_of_mem π hd, f, hf1, hf2⟩
      have hψ'_ends : ∀ j : Fin Q.m,
          Quot.mk M''.vStep (ψ' j) ∈ B' ⟨(Q.edge j).1, (hQ_simple.1 _ (List.getElem_mem j.2)).1⟩ ∧
          Quot.mk M''.vStep (M''.t0 (ψ' j)) ∈ B' ⟨(Q.edge j).2, (hQ_simple.1 _ (List.getElem_mem j.2)).2⟩ := by
        intro j
        constructor
        · rw [← hπ_flag (ψ' j)]; dsimp only [ψ']; rw [Equiv.apply_symm_apply]
          exact Finset.mem_image_of_mem π (hψ_ends j).1
        · rw [← hπ_flag (M''.t0 (ψ' j)), Map.contractEdgeEquiv_t0]; dsimp only [ψ']; rw [Equiv.apply_symm_apply]
          exact Finset.mem_image_of_mem π (hψ_ends j).2
      -- Strictly smaller excess: `(B' u).card ≤ (B u).card` for all `u`, and `(B' u₀).card < (B u₀).card`!
      have hcard_le : ∀ u, (B' u).card ≤ (B u).card := fun u => Finset.card_image_le
      have hcard_lt : (B' u₀).card < (B u₀).card := by
        have hsub : B' u₀ = ((B u₀).erase (Quot.mk M'.vStep (M'.t0 x))).image π := by
          ext q; simp only [B', Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨a, ha, rfl⟩
            by_cases hax : a = Quot.mk M'.vStep (M'.t0 x)
            · refine ⟨Quot.mk M'.vStep x, ⟨fun h => hnl h, hx1⟩, ?_⟩
              rw [hax, hπ_eq_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact ⟨a, ⟨hax, ha⟩, rfl⟩
          · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        rw [hsub]
        exact lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem hx2)
      have hex_lt : (∑ u : Fin Q.n, ((B' u).card - 1)) < ex := by
        rw [← hex]
        apply Finset.sum_lt_sum
        · intro u _; have := hcard_le u; omega
        · exact ⟨u₀, Finset.mem_univ u₀, by omega⟩
      have hle := ih _ hex_lt M'' hcont.1 ⟨B', ψ', hB'_ne, hB'_disj, hB'_conn, hψ'_ends, rfl⟩
      rw [hcont.2.2.2.2.1] at hle
      exact hle

/-! ## Section 4: Properties and planarity of the triangulation `T_n` -/

private lemma mem_triangulationT_edges_iff {n : ℕ} {e : ℕ × ℕ} :
    e ∈ (triangulationT n).edges ↔ e.1 < n ∧ e.2 < n ∧ e.1 < e.2 ∧ e.2 ≤ e.1 + 3 := by
  simp only [triangulationT, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, j, hj, hopt⟩
    split_ifs at hopt with h
    simp only [Option.some.injEq] at hopt
    subst hopt; exact ⟨hi, hj, h.1, h.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨e.1, h1, e.2, h2, by simp [h3, h4]⟩

public theorem triangulationT_isSimple (n : ℕ) : (triangulationT n).IsSimple := by
  refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
  · have h := mem_triangulationT_edges_iff.mp he; exact ⟨h.1, h.2.1⟩
  · have h := mem_triangulationT_edges_iff.mp he; omega
  · -- Pairwise distinct undirected edges: `(i, j)` with `i < j ≤ i + 3` appears at most once.
    have hnd_edges : (triangulationT n).edges.Nodup := by
      unfold triangulationT
      refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
      · have hflt : (List.range n).filterMap (fun j => if i < j ∧ j ≤ i + 3 then some (i, j) else none) =
            ((List.range n).filter (fun j => decide (i < j ∧ j ≤ i + 3))).map (fun j => (i, j)) := by
          induction List.range n with
          | nil => rfl
          | cons j js ih =>
            simp only [List.filterMap_cons, List.filter_cons, decide_eq_true_eq]
            split_ifs <;> simp [ih]
        rw [hflt]
        exact (List.nodup_range.filter _).map (fun _ _ h => congrArg Prod.snd h)
      · refine List.Pairwise.imp (fun {a b} hab => ?_) List.nodup_range
        intro e ha hb
        simp only [List.mem_filterMap, List.mem_range] at ha hb
        obtain ⟨_, _, ha'⟩ := ha; obtain ⟨_, _, hb'⟩ := hb
        split_ifs at ha' hb'
        simp only [Option.some.injEq] at ha' hb'
        exact hab (congrArg Prod.fst (ha'.trans hb'.symm))
    have hinj : ∀ e₁ ∈ (triangulationT n).edges, ∀ e₂ ∈ (triangulationT n).edges,
        s(e₁.1, e₁.2) = s(e₂.1, e₂.2) → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ heq
      have h1 := mem_triangulationT_edges_iff.mp h₁
      have h2 := mem_triangulationT_edges_iff.mp h₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨a, b⟩ | ⟨a, b⟩
      · exact Prod.ext a b
      · omega
    exact hnd_edges.map_on hinj

public theorem triangulationT_adj_iff {n u v : ℕ} :
    (triangulationT n).adj.Adj u v ↔
      u < n ∧ v < n ∧ u ≠ v ∧ ((u < v ∧ v ≤ u + 3) ∨ (v < u ∧ u ≤ v + 3)) := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    have h := mem_triangulationT_edges_iff.mp he
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h.1, h.2.1, hne, Or.inl ⟨h.2.2.1, h.2.2.2⟩⟩
    · exact ⟨h.2.1, h.1, hne, Or.inr ⟨h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨hu, hv, hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne, (u, v), mem_triangulationT_edges_iff.mpr ⟨hu, hv, h1, h2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), mem_triangulationT_edges_iff.mpr ⟨hv, hu, h1, h2⟩, Or.inr ⟨rfl, rfl⟩⟩

public theorem triangulationT_connected {n : ℕ} (hn : 1 ≤ n) :
    (triangulationT n).IsConnectedSet (Set.Iio n) := by
  have : Nonempty (Set.Iio n : Set ℕ) := ⟨⟨0, hn⟩⟩
  refine ⟨fun a b => ?_⟩
  have hto0 : ∀ (k : ℕ) (hk : k < n),
      ((triangulationT n).adj.induce (Set.Iio n)).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hstep : ((triangulationT n).adj.induce (Set.Iio n)).Adj ⟨k, show k < n by omega⟩ ⟨k + 1, hk⟩ := by
        change (triangulationT n).adj.Adj k (k + 1)
        exact triangulationT_adj_iff.mpr ⟨by omega, hk, by omega, Or.inl ⟨by omega, by omega⟩⟩
      exact (ih (by omega)).trans hstep.reachable
  exact (hto0 a.1 a.2).symm.trans (hto0 b.1 b.2)

public theorem triangulationT_m_eq {n : ℕ} (hn : 4 ≤ n) :
    (triangulationT n).m = 3 * n - 6 := by
  classical
  have hnd : (triangulationT n).edges.Nodup := by
    have h := (triangulationT_isSimple n).2.2
    exact List.Nodup.of_map _ h
  have hcard : (triangulationT n).m = ((triangulationT n).edges.toFinset).card := by
    change (triangulationT n).edges.length = _
    exact (List.toFinset_card_of_nodup hnd).symm
  rw [hcard]
  let E1 := (Finset.range (n - 1)).image fun i => (i, i + 1)
  let E2 := (Finset.range (n - 2)).image fun i => (i, i + 2)
  let E3 := (Finset.range (n - 3)).image fun i => (i, i + 3)
  have heq : (triangulationT n).edges.toFinset = E1 ∪ E2 ∪ E3 := by
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, mem_triangulationT_edges_iff, Finset.mem_union, E1, E2, E3,
      Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hab, hle⟩
      have hdiff : b = a + 1 ∨ b = a + 2 ∨ b = a + 3 := by omega
      rcases hdiff with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨a, by omega, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, by omega, rfl, rfl⟩)
      · exact Or.inr ⟨a, by omega, rfl, rfl⟩
    · rintro ((⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨i, hi, rfl, rfl⟩) <;> omega
  have hd12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have := congrArg Prod.fst hj; have := congrArg Prod.snd hj; omega
  have hd123 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h | h <;>
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      have := congrArg Prod.fst hi; have := congrArg Prod.snd hi; omega
  rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_range, Finset.card_range, Finset.card_range]
  omega

open Classical in
/-- Every radius-2 ball in `triangulationT n` contains at most `13` vertices (the apex-grid
exclusion step of Lemma 14.1). -/
public theorem triangulationT_ball2_card_le (n c : ℕ) :
    ((Finset.range n).filter fun x =>
      x = c ∨ (triangulationT n).adj.Adj c x ∨
        ∃ y, (triangulationT n).adj.Adj c y ∧ (triangulationT n).adj.Adj y x).card ≤ 13 := by
  have hsub : ((Finset.range n).filter fun x =>
      x = c ∨ (triangulationT n).adj.Adj c x ∨
        ∃ y, (triangulationT n).adj.Adj c y ∧ (triangulationT n).adj.Adj y x) ⊆
      Finset.Icc (c - 6) (c + 6) := by
    intro x hx
    obtain ⟨_, h⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_Icc]
    rcases h with rfl | h1 | ⟨y, h1, h2⟩
    · omega
    · rw [triangulationT_adj_iff] at h1; omega
    · rw [triangulationT_adj_iff] at h1 h2; omega
  calc _ ≤ (Finset.Icc (c - 6) (c + 6)).card := Finset.card_le_card hsub
    _ = c + 6 + 1 - (c - 6) := Nat.card_Icc _ _
    _ ≤ 13 := by omega

/-! ## Section 5: Planarity of `triangulationT n` (`EmbedsIn 2 True`) -/

/-- Helper: `M.addLeaf x` preserves old edge orbits and creates a brand-new edge at `M.newFlag0`
between `M.oldFlag x` and a brand-new vertex at `M.newFlag1`. -/
private lemma addLeaf_sameEdge_old_iff {M : Map} (hM : M.IsClosed) (x u v : Fin M.F) :
    (M.addLeaf x).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  have hM' := Map.addLeaf_isClosed hM x
  rw [Map.sameEdge_iff hM', Map.sameEdge_iff hM]
  simp only [Map.addLeaf, Map.extT0_old, Map.extT2_old, Map.oldFlag_inj]

private lemma addLeaf_not_sameEdge_new0 {M : Map} (hM : M.IsClosed) (x u : Fin M.F) :
    ¬ (M.addLeaf x).SameEdge (M.oldFlag u) M.newFlag0 := by
  intro h
  have hM' := Map.addLeaf_isClosed hM x
  rw [Map.sameEdge_iff hM'] at h
  rcases h with h | h | h | h
  · exact M.oldFlag_ne_newFlag0 u h.symm
  · change M.newFlag0 = M.extT0 (M.oldFlag u) at h; rw [Map.extT0_old] at h
    exact M.oldFlag_ne_newFlag0 (M.t0 u) h.symm
  · change M.newFlag0 = M.extT2 (M.oldFlag u) at h; rw [Map.extT2_old] at h
    exact M.oldFlag_ne_newFlag0 (M.t2 u) h.symm
  · change M.newFlag0 = M.extT0 (M.extT2 (M.oldFlag u)) at h; rw [Map.extT2_old, Map.extT0_old] at h
    exact M.oldFlag_ne_newFlag0 (M.t0 (M.t2 u)) h.symm

public lemma addLeaf_not_sameVertex_new1 {M : Map} (hM : M.IsClosed) (x u : Fin M.F) :
    ¬ (M.addLeaf x).SameVertex (M.oldFlag u) M.newFlag1 := by
  intro h
  let cls : Fin (M.addLeaf x).F → Bool := fun z => decide (z.1 = M.F + 1 ∨ z.1 = M.F + 3)
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = false := fun w => by
    simp only [cls, Map.oldFlag, decide_eq_false_iff_not]; omega
  have hcls_new0 : cls M.newFlag0 = false := by
    simp only [cls, Map.newFlag0, decide_eq_false_iff_not]; omega
  have hcls_new2 : cls M.newFlag2 = false := by
    simp only [cls, Map.newFlag2, decide_eq_false_iff_not]; omega
  have hcls_new1 : cls M.newFlag1 = true := by simp [cls, Map.newFlag1]
  have hcls_new3 : cls M.newFlag3 = true := by simp [cls, Map.newFlag3]
  have hinv : ∀ a b : Fin (M.addLeaf x).F, (M.addLeaf x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : w = x
        · subst h1
          have ht1 : (M.addLeaf w).t1 (M.oldFlag w) = M.newFlag0 := by simp [Map.addLeaf, Map.oldFlag]
          rw [ht1, hcls_old, hcls_new0]
        · by_cases h2 : w = M.t1 x
          · subst h2
            have ht1 : (M.addLeaf x).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
              simp [Map.addLeaf, Map.oldFlag, hM.t1_ne x]
            rw [ht1, hcls_old, hcls_new2]
          · have ht1 : (M.addLeaf x).t1 (M.oldFlag w) = M.oldFlag (M.t1 w) := by
              simp [Map.addLeaf, Map.oldFlag, h1, h2]
            rw [ht1, hcls_old, hcls_old]
      · have ht1 : (M.addLeaf x).t1 M.newFlag0 = M.oldFlag x := by simp [Map.addLeaf, Map.newFlag0]
        rw [ht1, hcls_new0, hcls_old]
      · have ht1 : (M.addLeaf x).t1 M.newFlag1 = M.newFlag3 := by simp [Map.addLeaf, Map.newFlag1]
        rw [ht1, hcls_new1, hcls_new3]
      · have ht1 : (M.addLeaf x).t1 M.newFlag2 = M.oldFlag (M.t1 x) := by simp [Map.addLeaf, Map.newFlag2]
        rw [ht1, hcls_new2, hcls_old]
      · have ht1 : (M.addLeaf x).t1 M.newFlag3 = M.newFlag1 := by simp [Map.addLeaf, Map.newFlag3]
        rw [ht1, hcls_new3, hcls_new1]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
        rw [Map.extT2_old, hcls_old, hcls_old]
      · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0, hcls_new0, hcls_new2]
      · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1, hcls_new1, hcls_new3]
      · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2, hcls_new2, hcls_new0]
      · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3, hcls_new3, hcls_new1]
  have heq := eqvGen_cls_eq cls hinv (Map.sameVertex_iff_eqvGen.mp h)
  rw [hcls_old, hcls_new1] at heq
  exact Bool.false_ne_true heq

private lemma addEdge_sameEdge_old_iff {M : Map} (hM : M.IsClosed) (x y u v : Fin M.F)
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  rw [Map.sameEdge_iff hM', Map.sameEdge_iff hM]
  simp only [Map.addEdge, Map.extT0_old, Map.extT2_old, Map.oldFlag_inj]

private lemma addEdge_not_sameEdge_new0 {M : Map} (hM : M.IsClosed) (x y u : Fin M.F)
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    ¬ (M.addEdge x y).SameEdge (M.oldFlag u) M.newFlag0 := by
  intro h
  have hM' := Map.addEdge_isClosed hM hxy hne
  rw [Map.sameEdge_iff hM'] at h
  rcases h with h | h | h | h
  · exact M.oldFlag_ne_newFlag0 u h.symm
  · change M.newFlag0 = M.extT0 (M.oldFlag u) at h; rw [Map.extT0_old] at h
    exact M.oldFlag_ne_newFlag0 (M.t0 u) h.symm
  · change M.newFlag0 = M.extT2 (M.oldFlag u) at h; rw [Map.extT2_old] at h
    exact M.oldFlag_ne_newFlag0 (M.t2 u) h.symm
  · change M.newFlag0 = M.extT0 (M.extT2 (M.oldFlag u)) at h; rw [Map.extT2_old, Map.extT0_old] at h
    exact M.oldFlag_ne_newFlag0 (M.t0 (M.t2 u)) h.symm

/-- `Map.addLeaf` step orbit along the original face of `x`. -/
public lemma addLeaf_faceStep_prefix {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    (∀ j ≤ M.faceLength x - 1, (M.addLeaf x).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x)) ∧
    (M.addLeaf x).faceStep^[M.faceLength x] (M.oldFlag x) = M.newFlag2 ∧
    (M.addLeaf x).faceStep^[M.faceLength x + 1] (M.oldFlag x) = M.newFlag1 ∧
    (M.addLeaf x).faceStep^[M.faceLength x + 2] (M.oldFlag x) = M.oldFlag x := by
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  have hpref : ∀ j ≤ L - 1, (M.addLeaf x).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      change (M.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[j] x))) = M.oldFlag (M.faceStep^[j + 1] x)
      rw [Map.extT0_old]
      have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := by
        intro h; exact hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := by
        intro h
        have h1 : M.faceStep^[j + 1] x = x := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hLpos).mp h1
        omega
      simp [Map.addLeaf, Map.oldFlag, (M.t0 (M.faceStep^[j] x)).2, hne1, hne2, Function.iterate_succ_apply', Map.faceStep]
  have hL0 : (M.addLeaf x).faceStep^[L] (M.oldFlag x) = M.newFlag2 := by
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1]
    rw [Function.iterate_succ_apply', hpref (L - 1) le_rfl]
    change (M.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[L - 1] x))) = M.newFlag2
    rw [Map.extT0_old]
    have ht0 : M.t0 (M.faceStep^[L - 1] x) = M.t1 x := by
      have hper : M.faceStep^[L - 1 + 1] x = x := by rw [← hL1]; exact M.faceStep_iterate_faceLength x
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    rw [ht0]; simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hM.t1_ne x]
  have hL1 : (M.addLeaf x).faceStep^[L + 1] (M.oldFlag x) = M.newFlag1 := by
    rw [Function.iterate_succ_apply', hL0]
    change (M.addLeaf x).t1 (M.extT0 M.newFlag2) = M.newFlag1
    rw [Map.extT0_new2]; simp [Map.addLeaf, Map.newFlag3]
  have hL2 : (M.addLeaf x).faceStep^[L + 2] (M.oldFlag x) = M.oldFlag x := by
    rw [Function.iterate_succ_apply', hL1]
    change (M.addLeaf x).t1 (M.extT0 M.newFlag1) = M.oldFlag x
    rw [Map.extT0_new1]; simp [Map.addLeaf, Map.newFlag0]
  exact ⟨hpref, hL0, hL1, hL2⟩

/-- Inductive invariant for embedding `triangulationT n` (`n ≥ 3`) into an orientable sphere map
with a triangular face `(n - 3, n - 2, n - 1)`. -/
private structure TriPlanarState (n : ℕ) where
  M : Map
  hClosed : M.IsClosed
  hEuler : M.eulerChar = 2
  hOri : M.IsOrientable
  φ : ℕ → Fin M.F
  ψ : Fin (triangulationT n).m → Fin M.F
  hφ_inj : ∀ u < n, ∀ v < n, M.SameVertex (φ u) (φ v) → u = v
  hψ_inj : ∀ i j, M.SameEdge (ψ i) (ψ j) → i = j
  hψ_ends : ∀ j, M.SameVertex (ψ j) (φ ((triangulationT n).edge j).1) ∧
    M.SameVertex (M.t0 (ψ j)) (φ ((triangulationT n).edge j).2)
  tri : Fin M.F
  hTri_len : M.faceLength tri = 3
  hTri0 : M.SameVertex tri (φ (n - 3))
  hTri1 : M.SameVertex (M.faceStep tri) (φ (n - 2))
  hTri2 : M.SameVertex (M.faceStep^[2] tri) (φ (n - 1))

/-- Base case `n = 3`: `T_3 = K_3` embedded in a sphere map with triangle face `(0, 1, 2)`. -/
private theorem triPlanarBase : Nonempty (TriPlanarState 3) := by
  let M0 := Map.sphere
  have hM0 : M0.IsClosed := Map.sphere_isClosed
  have hM0χ : M0.eulerChar = 2 := Map.eulerChar_sphere
  have hM0o : M0.IsOrientable := Map.isOrientable_sphere
  let f0 : Fin M0.F := ⟨0, by decide⟩
  have hL0 : M0.faceLength f0 = 2 := by
    have h2 : M0.faceStep^[2] f0 = f0 := by decide
    have h1 : M0.faceStep f0 ≠ f0 := by decide
    have hle := Function.IsPeriodicPt.minimalPeriod_le (by decide : 0 < 2) h2
    have hpos := hM0.faceLength_pos f0
    unfold Map.faceLength at *
    by_contra hne
    have h1' : Function.minimalPeriod M0.faceStep f0 = 1 := by omega
    have := M0.faceStep_iterate_faceLength f0
    unfold Map.faceLength at this
    rw [h1', Function.iterate_one] at this; exact h1 this
  -- Step 1: add leaf vertex `2` at `f0` (vertex `0`).
  let M1 := M0.addLeaf f0
  have hM1 : M1.IsClosed := Map.addLeaf_isClosed hM0 f0
  have hM1χ : M1.eulerChar = 2 := (Map.eulerChar_addLeaf hM0 f0).trans hM0χ
  have hM1o : M1.IsOrientable := (Map.isOrientable_addLeaf_iff hM0 f0).mpr hM0o
  have hL1 : M1.faceLength (M0.oldFlag f0) = 4 := by
    rw [Map.faceLength_addLeaf hM0 f0, hL0]
  have hP1 := addLeaf_faceStep_prefix hM0 f0
  rw [hL0] at hP1
  -- Orbit of `M0.oldFlag f0` in `M1`:
  -- `j = 0: oldFlag f0` (v0), `j = 1: oldFlag (faceStep f0)` (v1), `j = 2: newFlag2` (v0), `j = 3: newFlag1` (v2).
  let c1 : Fin M1.F := M0.oldFlag (M0.faceStep f0)
  let c2 : Fin M1.F := M0.newFlag1
  have hc1_eq : M1.faceStep^[1] (M0.oldFlag f0) = c1 := hP1.1 1 (by omega)
  have hc2_eq : M1.faceStep^[3] (M0.oldFlag f0) = c2 := hP1.2.2.1
  have hc1_to_c2 : M1.faceStep^[2] c1 = c2 := by
    rw [← hc1_eq, ← Function.iterate_add_apply]; exact hc2_eq
  have h12_orb : M1.SameFaceOrbit c1 c2 := ⟨2, hc1_to_c2⟩
  have h12_ne : c1 ≠ c2 := M0.oldFlag_ne_newFlag1 _
  have hL1_c1 : M1.faceLength c1 = 4 := by
    rw [hM1.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit ⟨1, hc1_eq⟩), hL1]
  -- Step 2: add edge `(c1, c2)` joining vertex `1` to vertex `2`.
  let M2 := M1.addEdge c1 c2
  have hM2 : M2.IsClosed := Map.addEdge_isClosed hM1 h12_orb h12_ne
  have hM2χ : M2.eulerChar = 2 := (Map.eulerChar_addEdge hM1 h12_orb h12_ne).trans hM1χ
  have hM2o : M2.IsOrientable := (Map.isOrientable_addEdge_iff hM1 h12_orb h12_ne).mpr hM1o
  have hP2 := Map.addEdge_faceStep_prefix hM1 h12_orb h12_ne (by rw [hL1_c1]; omega : 2 < M1.faceLength c1) hc1_to_c2
  have hL2_pair := Map.faceLength_addEdge hM1 h12_orb h12_ne (by rw [hL1_c1]; omega : 2 < M1.faceLength c1) hc1_to_c2
  let φ2 : ℕ → Fin M2.F := fun u =>
    match u with
    | 0 => M1.oldFlag (M0.oldFlag f0)
    | 1 => M1.oldFlag c1
    | _ => M1.oldFlag c2
  have hT3_edges : (triangulationT 3).edges = [(0, 1), (0, 2), (1, 2)] := by decide
  let ψ2 : Fin (triangulationT 3).m → Fin M2.F := fun j =>
    match j.1 with
    | 0 => M1.oldFlag (M0.oldFlag f0)       -- edge `(0, 1)`
    | 1 => M1.oldFlag M0.newFlag0           -- edge `(0, 2)`
    | _ => M1.newFlag0                      -- edge `(1, 2)`
  have htri_step0 : M2.faceStep (M1.oldFlag c2) = M1.oldFlag (M0.oldFlag f0) := by
    have h1 : M2.faceStep^[1] (M1.oldFlag c2) = M1.oldFlag (M1.faceStep^[2 + 1] c1) :=
      hP2.2.2.2.1 1 (by rw [hL1_c1])
    rw [Function.iterate_one] at h1
    have h2 : M1.faceStep^[2 + 1] c1 = M0.oldFlag f0 := by
      rw [← hc1_eq, ← Function.iterate_add_apply]
      exact hP1.2.2.2
    exact h1.trans (congrArg M1.oldFlag h2)
  have htri_step1 : M2.faceStep (M1.oldFlag (M0.oldFlag f0)) = M1.newFlag2 := by
    have h2 : M2.faceStep^[2] (M1.oldFlag c2) = M1.newFlag2 := by
      have h := hP2.2.2.2.2.1; rw [hL1_c1] at h; exact h
    rw [Function.iterate_succ_apply' M2.faceStep 1 (M1.oldFlag c2), Function.iterate_one, htri_step0] at h2
    exact h2
  have htri_step2 : M2.faceStep M1.newFlag2 = M1.oldFlag c2 := by
    have h3 : M2.faceStep^[3] (M1.oldFlag c2) = M1.oldFlag c2 := by
      have h := hP2.2.2.2.2.2; rw [hL1_c1] at h; exact h
    rw [Function.iterate_succ_apply' M2.faceStep 2 (M1.oldFlag c2),
        Function.iterate_succ_apply' M2.faceStep 1 (M1.oldFlag c2),
        Function.iterate_one, htri_step0, htri_step1] at h3
    exact h3
  have hM0_f0_t0 : M0.SameVertex (M0.t0 f0) (M0.faceStep f0) := M0.sameVertex_t1 (M0.t0 f0)
  have hM0_v0_ne_v1 : ¬ M0.SameVertex f0 (M0.faceStep f0) := by
    intro h
    have hdec : M0.SameVertex f0 (M0.faceStep f0) → False := by
      intro h'; have := Map.sameVertex_iff_eqvGen.mp h'
      let cls : Fin M0.F → Bool := fun z => decide (z.1 = 0 ∨ z.1 = 2)
      have hinv : ∀ a b : Fin M0.F, M0.vStep a b → cls a = cls b := by
        intro a b hab; rcases hab with rfl | rfl <;> fin_cases a <;> decide
      have heq := eqvGen_cls_eq cls hinv this
      revert heq; decide
    exact hdec h
  refine ⟨
    { M := M2, hClosed := hM2, hEuler := hM2χ, hOri := hM2o
      φ := φ2, ψ := ψ2
      hφ_inj := ?_, hψ_inj := ?_, hψ_ends := ?_
      tri := M1.oldFlag (M0.oldFlag f0)
      hTri_len := ?_, hTri0 := M2.sameVertex_refl _, hTri1 := ?_, hTri2 := ?_ }⟩
  · intro u hu v hv hsv
    have h01 : ¬ M1.SameVertex (M0.oldFlag f0) c1 := by
      rw [Map.sameVertex_addLeaf_old_iff hM0 f0]; exact hM0_v0_ne_v1
    have h02 : ¬ M1.SameVertex (M0.oldFlag f0) c2 := addLeaf_not_sameVertex_new1 hM0 f0 f0
    have h12 : ¬ M1.SameVertex c1 c2 := addLeaf_not_sameVertex_new1 hM0 f0 (M0.faceStep f0)
    match u, v with
    | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
    | 0, 1 => exact absurd ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mp hsv) h01
    | 1, 0 => exact absurd ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mp hsv).symm h01
    | 0, 2 => exact absurd ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mp hsv) h02
    | 2, 0 => exact absurd ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mp hsv).symm h02
    | 1, 2 => exact absurd ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mp hsv) h12
    | 2, 1 => exact absurd ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mp hsv).symm h12
    | u + 3, _ => omega
    | _, v + 3 => omega
  · intro i j hse
    have hm3 : (triangulationT 3).m = 3 := by simp [Graph.m, hT3_edges]
    have hi : i.1 < 3 := by omega
    have hj : j.1 < 3 := by omega
    have h01 : ¬ M2.SameEdge (M1.oldFlag (M0.oldFlag f0)) (M1.oldFlag M0.newFlag0) := by
      rw [addEdge_sameEdge_old_iff hM1 c1 c2 _ _ h12_orb h12_ne]
      exact addLeaf_not_sameEdge_new0 hM0 f0 f0
    have h02 : ¬ M2.SameEdge (M1.oldFlag (M0.oldFlag f0)) M1.newFlag0 :=
      addEdge_not_sameEdge_new0 hM1 c1 c2 _ h12_orb h12_ne
    have h12 : ¬ M2.SameEdge (M1.oldFlag M0.newFlag0) M1.newFlag0 :=
      addEdge_not_sameEdge_new0 hM1 c1 c2 _ h12_orb h12_ne
    apply Fin.ext
    rcases i with ⟨i, _⟩; rcases j with ⟨j, _⟩
    dsimp only [ψ2] at hse
    match i, j with
    | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
    | 0, 1 => exact absurd hse h01
    | 1, 0 => exact absurd hse.symm h01
    | 0, 2 => exact absurd hse h02
    | 2, 0 => exact absurd hse.symm h02
    | 1, 2 => exact absurd hse h12
    | 2, 1 => exact absurd hse.symm h12
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  · intro j
    have hm3 : (triangulationT 3).m = 3 := by simp [Graph.m, hT3_edges]
    have hedge_j : ∀ (k : Fin 3), (triangulationT 3).edge ⟨k.1, hm3.symm ▸ k.2⟩ =
        ([(0, 1), (0, 2), (1, 2)] : List (ℕ × ℕ))[k.1]'k.2 := fun k => by
      simp [Graph.edge, hT3_edges]
    rcases j with ⟨j, hj'⟩
    have hj3 : j < 3 := by omega
    match j with
    | 0 =>
      have he : (triangulationT 3).edge ⟨0, hj'⟩ = (0, 1) := hedge_j ⟨0, by decide⟩
      rw [he]; dsimp only [ψ2, φ2]
      refine ⟨M2.sameVertex_refl _, ?_⟩
      change M2.SameVertex (M1.extT0 (M1.oldFlag (M0.oldFlag f0))) (M1.oldFlag c1)
      rw [Map.extT0_old, show M1.t0 (M0.oldFlag f0) = M0.oldFlag (M0.t0 f0) from Map.extT0_old M0 f0,
        Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne, Map.sameVertex_addLeaf_old_iff hM0 f0]
      exact hM0_f0_t0
    | 1 =>
      have he : (triangulationT 3).edge ⟨1, hj'⟩ = (0, 2) := hedge_j ⟨1, by decide⟩
      rw [he]; dsimp only [ψ2, φ2]
      constructor
      · change M2.SameVertex (M1.oldFlag M0.newFlag0) (M1.oldFlag (M0.oldFlag f0))
        rw [Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne]
        exact (show M1.t1 M0.newFlag0 = M0.oldFlag f0 by simp [M1, Map.addLeaf, Map.newFlag0]) ▸ M1.sameVertex_t1 M0.newFlag0
      · change M2.SameVertex (M1.extT0 (M1.oldFlag M0.newFlag0)) (M1.oldFlag c2)
        rw [Map.extT0_old, show M1.t0 M0.newFlag0 = M0.newFlag1 from Map.extT0_new0 M0]
        exact M2.sameVertex_refl _
    | 2 =>
      have he : (triangulationT 3).edge ⟨2, hj'⟩ = (1, 2) := hedge_j ⟨2, by decide⟩
      rw [he]; dsimp only [ψ2, φ2]
      constructor
      · exact (Map.addEdge_t1_new0 M1 c1 c2) ▸ M2.sameVertex_t1 M1.newFlag0
      · change M2.SameVertex (M1.extT0 M1.newFlag0) (M1.oldFlag c2)
        rw [Map.extT0_new0]
        exact ((Map.addEdge_t1_new1 M1 c1 c2) ▸ M2.sameVertex_t1 M1.newFlag1).trans
          ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mpr (M1.sameVertex_t1 c2).symm)
    | _ + 3 => omega
  · exact (hM2.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit ⟨1, htri_step0⟩)).trans
      (by rw [hL2_pair.2, hL1_c1])
  · rw [htri_step1]
    exact ((Map.addEdge_t1_new2 M1 c1 c2) ▸ M2.sameVertex_t1 M1.newFlag2).trans
      ((Map.sameVertex_addEdge_old_iff hM1 h12_orb h12_ne).mpr (M1.sameVertex_t1 c1).symm)
  · rw [Function.iterate_succ_apply', Function.iterate_one, htri_step1, htri_step2]
    exact M2.sameVertex_refl _

private lemma stellarSubdivide_step1 {M0 : Map} (hM0 : M0.IsClosed) (c0 : Fin M0.F)
    (hL0 : M0.faceLength c0 = 3) :
    ∃ (M1 : Map) (emb1 : Fin M0.F → Fin M1.F) (e0 vNew : Fin M1.F),
      M1.IsClosed ∧ M1.eulerChar = M0.eulerChar ∧ (M1.IsOrientable ↔ M0.IsOrientable) ∧
      (∀ a b, M1.SameVertex (emb1 a) (emb1 b) ↔ M0.SameVertex a b) ∧
      (∀ a b, M1.SameEdge (emb1 a) (emb1 b) ↔ M0.SameEdge a b) ∧
      (∀ a, M1.t0 (emb1 a) = emb1 (M0.t0 a)) ∧
      (∀ a, ¬ M1.SameVertex (emb1 a) vNew) ∧
      (∀ a, ¬ M1.SameEdge (emb1 a) e0) ∧
      M1.SameVertex e0 (emb1 c0) ∧ M1.SameVertex (M1.t0 e0) vNew ∧
      M1.faceLength (emb1 (M0.faceStep c0)) = 5 ∧
      M1.faceStep (emb1 (M0.faceStep c0)) = emb1 (M0.faceStep^[2] c0) ∧
      M1.faceStep^[3] (emb1 (M0.faceStep c0)) = vNew ∧
      emb1 (M0.faceStep c0) ≠ vNew := by
  let M1 := M0.addLeaf c0
  have hM1 : M1.IsClosed := Map.addLeaf_isClosed hM0 c0
  have hL1 : M1.faceLength (M0.oldFlag c0) = 5 := by rw [Map.faceLength_addLeaf hM0 c0, hL0]
  have hP1 := addLeaf_faceStep_prefix hM0 c0
  rw [hL0] at hP1
  have hx1_eq : M1.faceStep^[1] (M0.oldFlag c0) = M0.oldFlag (M0.faceStep c0) := hP1.1 1 (by omega)
  have hx2_eq : M1.faceStep^[2] (M0.oldFlag c0) = M0.oldFlag (M0.faceStep^[2] c0) := hP1.1 2 (by omega)
  refine ⟨M1, M0.oldFlag, M0.newFlag0, M0.newFlag1, hM1,
    Map.eulerChar_addLeaf hM0 c0, Map.isOrientable_addLeaf_iff hM0 c0,
    fun a b => Map.sameVertex_addLeaf_old_iff hM0 c0,
    fun a b => addLeaf_sameEdge_old_iff hM0 c0 a b,
    fun a => Map.extT0_old M0 a,
    fun a => addLeaf_not_sameVertex_new1 hM0 c0 a,
    fun a => addLeaf_not_sameEdge_new0 hM0 c0 a,
    ?_, ?_, ?_, ?_, ?_, M0.oldFlag_ne_newFlag1 _⟩
  · exact (show M1.t1 M0.newFlag0 = M0.oldFlag c0 by simp [M1, Map.addLeaf, Map.newFlag0]) ▸
      M1.sameVertex_t1 M0.newFlag0
  · change M1.SameVertex (M0.extT0 M0.newFlag0) M0.newFlag1
    rw [Map.extT0_new0]; exact M1.sameVertex_refl _
  · rw [hM1.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit ⟨1, hx1_eq⟩), hL1]
  · rw [← hx1_eq, ← Function.iterate_succ_apply' M1.faceStep 1 (M0.oldFlag c0)]; exact hx2_eq
  · rw [← hx1_eq, ← Function.iterate_add_apply]; exact hP1.2.2.1

private lemma stellarSubdivide_step2 {M1 : Map} (hM1 : M1.IsClosed) (x1 y1 x2_0 : Fin M1.F)
    (hL1 : M1.faceLength x1 = 5) (hstep : M1.faceStep x1 = x2_0)
    (h3 : M1.faceStep^[3] x1 = y1) (hne : x1 ≠ y1) :
    ∃ (M2 : Map) (emb2 : Fin M1.F → Fin M2.F) (e1 y2 : Fin M2.F),
      M2.IsClosed ∧ M2.eulerChar = M1.eulerChar ∧ (M2.IsOrientable ↔ M1.IsOrientable) ∧
      (∀ a b, M2.SameVertex (emb2 a) (emb2 b) ↔ M1.SameVertex a b) ∧
      (∀ a b, M2.SameEdge (emb2 a) (emb2 b) ↔ M1.SameEdge a b) ∧
      (∀ a, M2.t0 (emb2 a) = emb2 (M1.t0 a)) ∧
      (∀ a, ¬ M2.SameEdge (emb2 a) e1) ∧
      M2.SameVertex e1 (emb2 x1) ∧ M2.SameVertex (M2.t0 e1) (emb2 y1) ∧
      M2.SameVertex y2 (emb2 y1) ∧
      M2.faceLength (emb2 x2_0) = 4 ∧
      M2.faceStep (emb2 x1) = emb2 x2_0 ∧
      M2.faceStep^[2] (emb2 x2_0) = y2 ∧
      M2.faceStep^[3] (emb2 x2_0) = emb2 x1 ∧
      emb2 x2_0 ≠ y2 := by
  have horb : M1.SameFaceOrbit x1 y1 := ⟨3, h3⟩
  let M2 := M1.addEdge x1 y1
  have hM2 : M2.IsClosed := Map.addEdge_isClosed hM1 horb hne
  have hP2 := Map.addEdge_faceStep_prefix hM1 horb hne (by rw [hL1]; omega) h3
  have hL2 := Map.faceLength_addEdge hM1 horb hne (by rw [hL1]; omega) h3
  have hx2_m2 : M2.faceStep^[1] (M1.oldFlag x1) = M1.oldFlag x2_0 := by
    have h := hP2.1 1 (by omega); rw [Function.iterate_one, Function.iterate_one, hstep] at h; exact h
  have hy2_sv : M2.SameVertex M1.newFlag1 (M1.oldFlag y1) :=
    ((Map.addEdge_t1_new1 M1 x1 y1) ▸ M2.sameVertex_t1 M1.newFlag1).trans
      ((Map.sameVertex_addEdge_old_iff hM1 horb hne).mpr (M1.sameVertex_t1 y1).symm)
  refine ⟨M2, M1.oldFlag, M1.newFlag0, M1.newFlag1, hM2,
    Map.eulerChar_addEdge hM1 horb hne, Map.isOrientable_addEdge_iff hM1 horb hne,
    fun a b => Map.sameVertex_addEdge_old_iff hM1 horb hne,
    fun a b => addEdge_sameEdge_old_iff hM1 x1 y1 a b horb hne,
    fun a => Map.extT0_old M1 a,
    fun a => addEdge_not_sameEdge_new0 hM1 x1 y1 a horb hne,
    (Map.addEdge_t1_new0 M1 x1 y1) ▸ M2.sameVertex_t1 M1.newFlag0,
    by change M2.SameVertex (M1.extT0 M1.newFlag0) _; rw [Map.extT0_new0]; exact hy2_sv,
    hy2_sv,
    ?_, ?_, ?_, ?_, M1.oldFlag_ne_newFlag1 _⟩
  · rw [hM2.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit ⟨1, hx2_m2⟩), hL2.1]
  · simpa only [Function.iterate_one] using hx2_m2
  · rw [← hx2_m2, ← Function.iterate_add_apply]; exact hP2.2.1
  · rw [← hx2_m2, ← Function.iterate_add_apply]; exact hP2.2.2.1

private lemma stellarSubdivide_step3 {M2 : Map} (hM2 : M2.IsClosed) (x1_2 x2 y2 : Fin M2.F)
    (hL2 : M2.faceLength x2 = 4) (h2 : M2.faceStep^[2] x2 = y2)
    (h3 : M2.faceStep^[3] x2 = x1_2) (hne : x2 ≠ y2) :
    ∃ (M3 : Map) (emb3 : Fin M2.F → Fin M3.F) (e2 : Fin M3.F),
      M3.IsClosed ∧ M3.eulerChar = M2.eulerChar ∧ (M3.IsOrientable ↔ M2.IsOrientable) ∧
      (∀ a b, M3.SameVertex (emb3 a) (emb3 b) ↔ M2.SameVertex a b) ∧
      (∀ a b, M3.SameEdge (emb3 a) (emb3 b) ↔ M2.SameEdge a b) ∧
      (∀ a, M3.t0 (emb3 a) = emb3 (M2.t0 a)) ∧
      (∀ a, ¬ M3.SameEdge (emb3 a) e2) ∧
      M3.SameVertex e2 (emb3 x2) ∧ M3.SameVertex (M3.t0 e2) (emb3 y2) ∧
      M3.faceLength (emb3 x1_2) = 3 ∧
      M3.SameVertex (M3.faceStep (emb3 x1_2)) (emb3 x2) ∧
      M3.SameVertex (M3.faceStep^[2] (emb3 x1_2)) (emb3 y2) := by
  have horb : M2.SameFaceOrbit x2 y2 := ⟨2, h2⟩
  let M3 := M2.addEdge x2 y2
  have hM3 : M3.IsClosed := Map.addEdge_isClosed hM2 horb hne
  have hP3 := Map.addEdge_faceStep_prefix hM2 horb hne (by rw [hL2]; omega) h2
  have hL3 := Map.faceLength_addEdge hM2 horb hne (by rw [hL2]; omega) h2
  have hstep0 : M3.faceStep (M2.oldFlag y2) = M2.oldFlag x1_2 := by
    have ha : M3.faceStep^[1] (M2.oldFlag y2) = M2.oldFlag (M2.faceStep^[2 + 1] x2) :=
      hP3.2.2.2.1 1 (by rw [hL2])
    rw [Function.iterate_one] at ha
    exact ha.trans (congrArg M2.oldFlag h3)
  have hstep1 : M3.faceStep (M2.oldFlag x1_2) = M2.newFlag2 := by
    have ha : M3.faceStep^[2] (M2.oldFlag y2) = M2.newFlag2 := by
      have h := hP3.2.2.2.2.1; rw [hL2] at h; exact h
    rw [Function.iterate_succ_apply' M3.faceStep 1 (M2.oldFlag y2), Function.iterate_one, hstep0] at ha
    exact ha
  have hstep2 : M3.faceStep M2.newFlag2 = M2.oldFlag y2 := by
    have ha : M3.faceStep^[3] (M2.oldFlag y2) = M2.oldFlag y2 := by
      have h := hP3.2.2.2.2.2; rw [hL2] at h; exact h
    rw [Function.iterate_succ_apply' M3.faceStep 2 (M2.oldFlag y2),
        Function.iterate_succ_apply' M3.faceStep 1 (M2.oldFlag y2),
        Function.iterate_one, hstep0, hstep1] at ha
    exact ha
  refine ⟨M3, M2.oldFlag, M2.newFlag0, hM3,
    Map.eulerChar_addEdge hM2 horb hne, Map.isOrientable_addEdge_iff hM2 horb hne,
    fun a b => Map.sameVertex_addEdge_old_iff hM2 horb hne,
    fun a b => addEdge_sameEdge_old_iff hM2 x2 y2 a b horb hne,
    fun a => Map.extT0_old M2 a,
    fun a => addEdge_not_sameEdge_new0 hM2 x2 y2 a horb hne,
    (Map.addEdge_t1_new0 M2 x2 y2) ▸ M3.sameVertex_t1 M2.newFlag0,
    by
      change M3.SameVertex (M2.extT0 M2.newFlag0) _
      rw [Map.extT0_new0]
      exact ((Map.addEdge_t1_new1 M2 x2 y2) ▸ M3.sameVertex_t1 M2.newFlag1).trans
        ((Map.sameVertex_addEdge_old_iff hM2 horb hne).mpr (M2.sameVertex_t1 y2).symm),
    (hM3.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit ⟨1, hstep0⟩)).trans
      (by rw [hL3.2, hL2]),
    by
      rw [hstep1]
      exact ((Map.addEdge_t1_new2 M2 x2 y2) ▸ M3.sameVertex_t1 M2.newFlag2).trans
        ((Map.sameVertex_addEdge_old_iff hM2 horb hne).mpr (M2.sameVertex_t1 x2).symm),
    by
      rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2]
      exact M3.sameVertex_refl _⟩

/-- Inductive step `n → n + 1` (`n ≥ 3`): insert vertex `n` into the triangular face
`(n - 3, n - 2, n - 1)` of `st : TriPlanarState n`, producing `TriPlanarState (n + 1)` with new
triangular face `(n - 2, n - 1, n)`. -/
private theorem triPlanarStep {n : ℕ} (hn : 3 ≤ n) (hst : Nonempty (TriPlanarState n)) :
    Nonempty (TriPlanarState (n + 1)) := by
  obtain ⟨st⟩ := hst
  let M0 := st.M
  let c0 := st.tri
  let c1 := M0.faceStep c0
  let c2 := M0.faceStep^[2] c0
  obtain ⟨M1, emb1, e0, vNew, hM1, hM1χ, hM1o, hemb1_sv, hemb1_se, hemb1_t0, hvNew_ne, he0_ne,
    he0_1, he0_2, hL1, hstep1, h3_1, hne1⟩ := stellarSubdivide_step1 st.hClosed c0 st.hTri_len
  obtain ⟨M2, emb2, e1, y2, hM2, hM2χ, hM2o, hemb2_sv, hemb2_se, hemb2_t0, he1_ne,
    he1_1, he1_2, hy2_sv, hL2, _, h2_2, h3_2, hne2⟩ :=
    stellarSubdivide_step2 hM1 (emb1 c1) vNew (emb1 c2) hL1 hstep1 h3_1 hne1
  obtain ⟨M3, emb3, e2, hM3, hM3χ, hM3o, hemb3_sv, hemb3_se, hemb3_t0, he2_ne,
    he2_1, he2_2, hL3, htri3_1, htri3_2⟩ :=
    stellarSubdivide_step3 hM2 (emb2 (emb1 c1)) (emb2 (emb1 c2)) y2 hL2 h2_2 h3_2 hne2
  let lift : Fin M0.F → Fin M3.F := fun z => emb3 (emb2 (emb1 z))
  have hlift_sv : ∀ a b : Fin M0.F, M3.SameVertex (lift a) (lift b) ↔ M0.SameVertex a b := fun a b =>
    (hemb3_sv _ _).trans ((hemb2_sv _ _).trans (hemb1_sv a b))
  have hlift_se : ∀ a b : Fin M0.F, M3.SameEdge (lift a) (lift b) ↔ M0.SameEdge a b := fun a b =>
    (hemb3_se _ _).trans ((hemb2_se _ _).trans (hemb1_se a b))
  have hlift_t0 : ∀ a : Fin M0.F, M3.t0 (lift a) = lift (M0.t0 a) := fun a => by
    dsimp only [lift]; rw [hemb3_t0, hemb2_t0, hemb1_t0]
  let φ3 : ℕ → Fin M3.F := fun u => if u < n then lift (st.φ u) else emb3 (emb2 vNew)
  have hedge_old : ∀ j : Fin (triangulationT (n + 1)).m,
      ((triangulationT (n + 1)).edge j).2 < n →
      ∃ k : Fin (triangulationT n).m, (triangulationT n).edge k = (triangulationT (n + 1)).edge j := by
    intro j h2'
    have hm := mem_triangulationT_edges_iff.mp (List.getElem_mem j.2)
    change ((triangulationT (n + 1)).edge j).1 < n + 1 ∧ ((triangulationT (n + 1)).edge j).2 < n + 1 ∧
      ((triangulationT (n + 1)).edge j).1 < ((triangulationT (n + 1)).edge j).2 ∧
      ((triangulationT (n + 1)).edge j).2 ≤ ((triangulationT (n + 1)).edge j).1 + 3 at hm
    have hmem : (triangulationT (n + 1)).edge j ∈ (triangulationT n).edges :=
      mem_triangulationT_edges_iff.mpr ⟨by omega, h2', hm.2.2.1, hm.2.2.2⟩
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, hidx⟩, heq⟩
  let ψ3 : Fin (triangulationT (n + 1)).m → Fin M3.F := fun j =>
    if h2' : ((triangulationT (n + 1)).edge j).2 < n then
      lift (st.ψ (hedge_old j h2').choose)
    else if ((triangulationT (n + 1)).edge j).1 = n - 3 then
      emb3 (emb2 e0)
    else if ((triangulationT (n + 1)).edge j).1 = n - 2 then
      emb3 e1
    else
      e2
  refine ⟨
    { M := M3, hClosed := hM3, hEuler := hM3χ.trans (hM2χ.trans (hM1χ.trans st.hEuler))
      hOri := hM3o.mpr (hM2o.mpr (hM1o.mpr st.hOri))
      φ := φ3, ψ := ψ3
      hφ_inj := ?_, hψ_inj := ?_, hψ_ends := ?_
      tri := lift c1
      hTri_len := hL3, hTri0 := ?_, hTri1 := ?_, hTri2 := ?_ }⟩
  · intro u hu v hv hsv
    by_cases hu' : u < n <;> by_cases hv' : v < n
    · simp only [φ3, hu', hv', ↓reduceIte] at hsv
      exact st.hφ_inj u hu' v hv' ((hlift_sv _ _).mp hsv)
    · exfalso; simp only [φ3, hu', hv', ↓reduceIte] at hsv
      exact hvNew_ne (st.φ u) ((hemb2_sv _ _).mp ((hemb3_sv _ _).mp hsv))
    · exfalso; simp only [φ3, hu', hv', ↓reduceIte] at hsv
      exact hvNew_ne (st.φ v) ((hemb2_sv _ _).mp ((hemb3_sv _ _).mp hsv.symm))
    · omega
  · have hdisj_old_e1 : ∀ a : Fin M0.F, ¬ M3.SameEdge (lift a) (emb3 (emb2 e0)) := fun a h =>
      he0_ne a ((hemb2_se _ _).mp ((hemb3_se _ _).mp h))
    have hdisj_old_e2 : ∀ a : Fin M1.F, ¬ M3.SameEdge (emb3 (emb2 a)) (emb3 e1) := fun a h =>
      he1_ne a ((hemb3_se _ _).mp h)
    have hdisj_old_e3 : ∀ a : Fin M2.F, ¬ M3.SameEdge (emb3 a) e2 := fun a => he2_ne a
    have heq_of_edge_eq : ∀ i j : Fin (triangulationT (n + 1)).m,
        (triangulationT (n + 1)).edge i = (triangulationT (n + 1)).edge j → i = j := by
      intro i j heq
      have hnd := (triangulationT_isSimple (n + 1)).2.2
      have hget : ((triangulationT (n + 1)).edges.map fun e => s(e.1, e.2))[i.1]'(by simp [Graph.m]; exact i.2) =
          ((triangulationT (n + 1)).edges.map fun e => s(e.1, e.2))[j.1]'(by simp [Graph.m]; exact j.2) := by
        rw [List.getElem_map, List.getElem_map]
        exact congrArg (fun p => s(p.1, p.2)) heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)
    intro i j hse
    have hi := mem_triangulationT_edges_iff.mp (List.getElem_mem i.2)
    have hj := mem_triangulationT_edges_iff.mp (List.getElem_mem j.2)
    change ((triangulationT (n + 1)).edge i).1 < n + 1 ∧ ((triangulationT (n + 1)).edge i).2 < n + 1 ∧
      ((triangulationT (n + 1)).edge i).1 < ((triangulationT (n + 1)).edge i).2 ∧
      ((triangulationT (n + 1)).edge i).2 ≤ ((triangulationT (n + 1)).edge i).1 + 3 at hi
    change ((triangulationT (n + 1)).edge j).1 < n + 1 ∧ ((triangulationT (n + 1)).edge j).2 < n + 1 ∧
      ((triangulationT (n + 1)).edge j).1 < ((triangulationT (n + 1)).edge j).2 ∧
      ((triangulationT (n + 1)).edge j).2 ≤ ((triangulationT (n + 1)).edge j).1 + 3 at hj
    dsimp only [ψ3] at hse
    split_ifs at hse with hi2 hj2 hi1 hj1 hi1' hj1' <;> try (
      first
      | exact absurd hse (hdisj_old_e1 _)
      | exact absurd hse.symm (hdisj_old_e1 _)
      | exact absurd hse (hdisj_old_e2 _)
      | exact absurd hse.symm (hdisj_old_e2 _)
      | exact absurd hse (hdisj_old_e3 _)
      | exact absurd hse.symm (hdisj_old_e3 _))
    · have hk := st.hψ_inj _ _ ((hlift_se _ _).mp hse)
      apply heq_of_edge_eq
      rw [← (hedge_old i hi2).choose_spec, ← (hedge_old j hj2).choose_spec, hk]
    · apply heq_of_edge_eq; exact Prod.ext (by omega) (by omega)
    · apply heq_of_edge_eq; exact Prod.ext (by omega) (by omega)
    · apply heq_of_edge_eq; exact Prod.ext (by omega) (by omega)
  · intro j
    have hj := mem_triangulationT_edges_iff.mp (List.getElem_mem j.2)
    change ((triangulationT (n + 1)).edge j).1 < n + 1 ∧ ((triangulationT (n + 1)).edge j).2 < n + 1 ∧
      ((triangulationT (n + 1)).edge j).1 < ((triangulationT (n + 1)).edge j).2 ∧
      ((triangulationT (n + 1)).edge j).2 ≤ ((triangulationT (n + 1)).edge j).1 + 3 at hj
    dsimp only [ψ3]
    split_ifs with hj2 hj1 hj1'
    · have heq := (hedge_old j hj2).choose_spec
      have h1' : ((triangulationT (n + 1)).edge j).1 < n := by omega
      simp only [φ3, h1', hj2, ↓reduceIte]
      rw [hlift_t0, hlift_sv, hlift_sv]
      have heq1 : ((triangulationT n).edge (hedge_old j hj2).choose).1 = ((triangulationT (n + 1)).edge j).1 :=
        congrArg Prod.fst heq
      have heq2 : ((triangulationT n).edge (hedge_old j hj2).choose).2 = ((triangulationT (n + 1)).edge j).2 :=
        congrArg Prod.snd heq
      rw [← heq1, ← heq2]
      exact st.hψ_ends _
    · rw [hj1]
      simp only [φ3, show n - 3 < n by omega, show ¬ ((triangulationT (n + 1)).edge j).2 < n by omega, ↓reduceIte]
      refine ⟨(hemb3_sv _ _).mpr ((hemb2_sv _ _).mpr (he0_1.trans ((hemb1_sv _ _).mpr st.hTri0))), ?_⟩
      rw [hemb3_t0, hemb2_t0]
      exact (hemb3_sv _ _).mpr ((hemb2_sv _ _).mpr he0_2)
    · rw [hj1']
      simp only [φ3, show n - 2 < n by omega, show ¬ ((triangulationT (n + 1)).edge j).2 < n by omega, ↓reduceIte]
      refine ⟨(hemb3_sv _ _).mpr (he1_1.trans ((hemb2_sv _ _).mpr ((hemb1_sv _ _).mpr st.hTri1))), ?_⟩
      rw [hemb3_t0]
      exact (hemb3_sv _ _).mpr he1_2
    · have h1_eq : ((triangulationT (n + 1)).edge j).1 = n - 1 := by omega
      rw [h1_eq]
      simp only [φ3, show n - 1 < n by omega, show ¬ ((triangulationT (n + 1)).edge j).2 < n by omega, ↓reduceIte]
      exact ⟨he2_1.trans ((hlift_sv _ _).mpr st.hTri2), he2_2.trans ((hemb3_sv _ _).mpr hy2_sv)⟩
  · rw [show n + 1 - 3 = n - 2 by omega]
    simp only [φ3, show n - 2 < n by omega, ↓reduceIte]
    exact (hlift_sv c1 (st.φ (n - 2))).mpr st.hTri1
  · rw [show n + 1 - 2 = n - 1 by omega]
    simp only [φ3, show n - 1 < n by omega, ↓reduceIte]
    exact htri3_1.trans ((hlift_sv c2 (st.φ (n - 1))).mpr st.hTri2)
  · simp only [φ3, show ¬ n + 1 - 1 < n by omega, ↓reduceIte]
    exact htri3_2.trans ((hemb3_sv _ _).mpr hy2_sv)

private theorem buildTriPlanarState : ∀ (n : ℕ), 3 ≤ n → Nonempty (TriPlanarState n)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => triPlanarBase
  | n + 4, _ => triPlanarStep (by omega) (buildTriPlanarState (n + 3) (by omega))

/-- For every `n ≥ 3`, `triangulationT n` embeds in the orientable sphere (`EmbedsIn 2 True`,
the apex-grid exclusion step of Lemma 14.1). -/
public theorem triangulationT_planar {n : ℕ} (hn : 3 ≤ n) :
    (triangulationT n).EmbedsIn 2 True := by
  obtain ⟨st⟩ := buildTriPlanarState n hn
  exact ⟨st.M, st.hClosed, st.hEuler, iff_true_intro st.hOri, st.φ, st.ψ, st.hφ_inj, st.hψ_inj, st.hψ_ends⟩

end MinorDecomp
