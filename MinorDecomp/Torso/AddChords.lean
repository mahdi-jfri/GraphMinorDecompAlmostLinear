module

public import MinorDecomp.Maps.BaseOps
public import MinorDecomp.Statement.Society
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Face lemmas for drawing chords inside cell faces

This file proves face lemmas for `Map.addEdge`, for the construction in the proof of **Lemma 6.1
(An almost embedded supergraph of the torso)** (Section 6) that draws non-vortex cell terminal
cliques inside cell faces:

> Draw every pair of boundary nodes of non-vortex cells along a boundary arc of its own cell. For
> two attachment vertices choose either arc, and for three choose the arc avoiding the third
> attachment vertex. Distinct such arcs have disjoint interiors. Insert all chords as unmarked edges
> of the map, and mark one copy of each pair, found by bucketing the endpoints.

## Main results

* `Map.addEdge_sameFace_untouched_iff`, `Map.addEdge_not_sameFace_split_untouched`,
  `Map.addEdge_faceStep_right`: face-preservation and right-face boundary-walk lemmas for
  `Map.addEdge`.
* `BaseMap.BaseAdj.symm`: the base adjacency of a valid `BaseMap` is symmetric.
-/

namespace MinorDecomp

public section

/-! ## Untouched faces and right-half walk for `Map.addEdge` -/

namespace Map

section AddEdgeExtra

variable {M : Map} {x y : Fin M.F}

private theorem addEdge_t1_other' (M : Map) (x y z : Fin M.F)
    (h1 : z ≠ x) (h2 : z ≠ M.t1 x) (h3 : z ≠ y) (h4 : z ≠ M.t1 y) :
    (M.addEdge x y).t1 (M.oldFlag z) = M.oldFlag (M.t1 z) := by
  simp [addEdge, oldFlag, z.2, h1, h2, h3, h4]

/-- Any flag `u` outside the face of `x` belongs to an untouched face in `M.addEdge x y`:
another old flag `v` lies in its new face iff `M.SameFace u v`. -/
theorem addEdge_sameFace_untouched_iff (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    {u : Fin M.F} (hu : ¬ M.SameFace x u) (v : Fin M.F) :
    (M.addEdge x y).SameFace (M.oldFlag u) (M.oldFlag v) ↔ M.SameFace u v := by
  have hM' := addEdge_isClosed hM hxy hne
  have hsfxy : M.SameFace x y := IsClosed.sameFace_of_sameFaceOrbit hxy
  have hnot_corner : ∀ w : Fin M.F, M.SameFace u w →
      w ≠ x ∧ w ≠ M.t1 x ∧ w ≠ y ∧ w ≠ M.t1 y := by
    intro w hwu
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hu (by rw [← h]; exact hwu.symm)
    · intro h; exact hu ((M.sameFace_t1 x).trans (by rw [← h]; exact hwu.symm))
    · intro h; exact hu (hsfxy.trans (by rw [← h]; exact hwu.symm))
    · intro h; exact hu ((hsfxy.trans (M.sameFace_t1 y)).trans (by rw [← h]; exact hwu.symm))
  constructor
  · intro hsf
    let inU (z : Fin (M.addEdge x y).F) : Prop :=
      ∃ w : Fin M.F, z = M.oldFlag w ∧ M.SameFace u w
    have hinU_t0 : ∀ z, inU z → inU ((M.addEdge x y).t0 z) := by
      rintro z ⟨w, rfl, hwu⟩
      exact ⟨M.t0 w, M.extT0_old w, hwu.trans (M.sameFace_t0 w)⟩
    have hinU_t1 : ∀ z, inU z → inU ((M.addEdge x y).t1 z) := by
      rintro z ⟨w, rfl, hwu⟩
      obtain ⟨h1, h2, h3, h4⟩ := hnot_corner w hwu
      exact ⟨M.t1 w, addEdge_t1_other' M x y w h1 h2 h3 h4, hwu.trans (M.sameFace_t1 w)⟩
    have hinU_eqv : ∀ a b, Relation.EqvGen (M.addEdge x y).fStep a b → (inU a ↔ inU b) := by
      intro a b hab
      induction hab with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel c d hcd =>
        rcases hcd with rfl | rfl
        · exact ⟨hinU_t0 c, fun h => by have := hinU_t0 _ h; rwa [hM'.t0_t0] at this⟩
        · exact ⟨hinU_t1 c, fun h => by have := hinU_t1 _ h; rwa [hM'.t1_t1] at this⟩
    have hvU : inU (M.oldFlag v) :=
      (hinU_eqv _ _ (sameFace_iff_eqvGen.mp hsf)).mp ⟨u, rfl, M.sameFace_refl u⟩
    rcases hvU with ⟨w, hw, hwu⟩
    have hvw : v = w := M.oldFlag_injective hw
    exact hvw ▸ hwu
  · intro huv
    have hwalk : ∀ w₁ w₂ : Fin M.F, Relation.EqvGen M.fStep w₁ w₂ → M.SameFace u w₁ →
        Relation.EqvGen (M.addEdge x y).fStep (M.oldFlag w₁) (M.oldFlag w₂) := by
      intro w₁ w₂ hw
      induction hw with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm c d hcd ih =>
        intro hdw; exact (ih (hdw.trans (Quot.eqvGen_sound hcd).symm)).symm
      | trans c d e hcd _ ih1 ih2 =>
        intro hcw; exact Relation.EqvGen.trans _ _ _ (ih1 hcw)
          (ih2 (hcw.trans (Quot.eqvGen_sound hcd)))
      | rel c d hcd =>
        intro hcw
        rcases hcd with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old c).symm)
        · obtain ⟨h1, h2, h3, h4⟩ := hnot_corner c hcw
          exact Relation.EqvGen.rel _ _ (Or.inr (addEdge_t1_other' M x y c h1 h2 h3 h4).symm)
    exact sameFace_iff_eqvGen.mpr (hwalk u v (sameFace_iff_eqvGen.mp huv) (M.sameFace_refl u))

/-- Neither of the two split faces of `x` and `y` in `M.addEdge x y` meets an untouched face `u`. -/
theorem addEdge_not_sameFace_split_untouched (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y)
    (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    ¬ (M.addEdge x y).SameFace (M.oldFlag x) (M.oldFlag u) ∧
    ¬ (M.addEdge x y).SameFace (M.oldFlag y) (M.oldFlag u) := by
  have hsfxy : M.SameFace x y := IsClosed.sameFace_of_sameFaceOrbit hxy
  refine ⟨fun h => hu ((addEdge_sameFace_untouched_iff hM hxy hne hu x).mp h.symm).symm,
          fun h => hu (hsfxy.trans ((addEdge_sameFace_untouched_iff hM hxy hne hu y).mp h.symm).symm)⟩

/-- Tracing the `faceStep` iterates around the right split face (starting at `M.oldFlag y`) in
`M.addEdge x y`. -/
theorem addEdge_faceStep_right (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    {k : ℕ} (hk : k < M.faceLength x) (hky : M.faceStep^[k] x = y) :
    (∀ j ≤ M.faceLength x - k - 1,
      (M.addEdge x y).faceStep^[j] (M.oldFlag y) = M.oldFlag (M.faceStep^[k + j] x)) ∧
    (M.addEdge x y).faceStep^[M.faceLength x - k] (M.oldFlag y) = M.newFlag2 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => hne (by simpa [hk0] using hky)
  have hstep_mid : ∀ m < M.faceLength x, m ≠ k - 1 → m ≠ M.faceLength x - 1 →
      (M.addEdge x y).faceStep (M.oldFlag (M.faceStep^[m] x)) = M.oldFlag (M.faceStep^[m + 1] x) := by
    intro m hm hmk hmL
    change (M.addEdge x y).t1 (M.extT0 (M.oldFlag (M.faceStep^[m] x))) = _
    rw [extT0_old]
    have hne1 : M.t0 (M.faceStep^[m] x) ≠ x := by
      intro heq
      exact hM.not_sameFaceOrbit_t0 x ⟨m, hM.t0_injective (by rw [heq, hM.t0_t0])⟩
    have hne2 : M.t0 (M.faceStep^[m] x) ≠ M.t1 x := by
      intro heq
      have h1 : M.faceStep^[m + 1] x = x := by
        rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [heq, hM.t1_t1]
      have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : m + 1 < M.faceLength x)
        (hM.faceLength_pos x)).mp h1
      omega
    have hne3 : M.t0 (M.faceStep^[m] x) ≠ y := by
      intro heq
      have h1 : M.faceStep^[m] x = M.t0 y := hM.t0_injective (by rw [heq, hM.t0_t0])
      have h2 : M.SameFaceOrbit (M.t0 x) (M.t0 y) :=
        hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact hxy)
      exact hM.sameFaceOrbit_disjoint_t0 x (M.t0 y) ⟨⟨m, h1⟩, h2⟩
    have hne4 : M.t0 (M.faceStep^[m] x) ≠ M.t1 y := by
      intro heq
      have h1 : M.faceStep^[m + 1] x = y := by
        rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = y; rw [heq, hM.t1_t1]
      rw [← hky] at h1
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : m + 1 < M.faceLength x) hk).mp h1
      omega
    rw [addEdge_t1_other' M x y _ hne1 hne2 hne3 hne4, Function.iterate_succ_apply']
    rfl
  have hpref2 : ∀ j ≤ M.faceLength x - k - 1,
      (M.addEdge x y).faceStep^[j] (M.oldFlag y) = M.oldFlag (M.faceStep^[k + j] x) := by
    intro j hj
    induction j with
    | zero => simp [hky]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have heq : k + (j + 1) = (k + j) + 1 := by omega
      rw [heq]
      exact hstep_mid (k + j) (by omega) (by omega) (by omega)
  refine ⟨hpref2, ?_⟩
  have hsplit : M.faceLength x - k = (M.faceLength x - k - 1) + 1 := by omega
  conv_lhs => rw [hsplit]
  rw [Function.iterate_succ_apply', hpref2 (M.faceLength x - k - 1) (le_refl _)]
  have hidx : k + (M.faceLength x - k - 1) = M.faceLength x - 1 := by omega
  rw [hidx]
  change (M.addEdge x y).t1 (M.extT0 (M.oldFlag (M.faceStep^[M.faceLength x - 1] x))) = M.newFlag2
  rw [extT0_old]
  have ht0 : M.t0 (M.faceStep^[M.faceLength x - 1] x) = M.t1 x := by
    set L := M.faceLength x
    have hLpos : 0 < L := hM.faceLength_pos x
    have hL1 : L - 1 + 1 = L := by omega
    have hper : M.faceStep^[L - 1 + 1] x = x := by rw [hL1]; exact M.faceStep_iterate_faceLength x
    rw [Function.iterate_succ_apply'] at hper
    exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
  rw [ht0]
  simp [addEdge, oldFlag, (M.t1 x).2, hM.t1_ne x]

end AddEdgeExtra

end Map

/-! ## Symmetry of `BaseAdj` -/

namespace BaseMap

/-- Symmetry of `BaseAdj` in a valid `BaseMap`. -/
lemma BaseAdj.symm {M : BaseMap} (hM : M.IsValid) {u v : ℕ} (h : M.BaseAdj u v) : M.BaseAdj v u := by
  rcases h with ⟨x, hr, hu, hv⟩
  exact ⟨M.t0 x, by rw [hM.real_t0, hr], hv, by rw [hM.isClosed.t0_t0, hu]⟩

section AddChord

variable {M : BaseMap} {x y : Fin M.F}

end AddChord

end BaseMap

end

end MinorDecomp
