module

public import MinorDecomp.Plane.CycleSides
public import MinorDecomp.Society.Depth
public import MinorDecomp.Crooked.CyclicOrder
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.List.GetD

/-!
# No alternating contacts on a face of a sphere map

This file proves that in a closed map `M` with `M.eulerChar = 2` (the sphere), two disjoint
connected subsets of vertices cannot alternate along the boundary walk of a face — even when that
boundary walk visits vertices more than once. It also proves the `NodeMap.AppearsAround` / `Crosses`
forms and the interval-partition forms needed for Lemma 8.6 (`MinorDecomp/Plane/Annulus.lean`).

## Main definitions

* `NodeMap.labVert M K`: the set of vertices of `M` whose label belongs to `K : Set ℕ`.

## Main results

* `Map.no_alternating_contacts`: in a closed sphere map `M`, disjoint subsets `K₁, K₂` connected
  in `M.graph` cannot appear at corners `i₁ < j₁ < i₂ < j₂ < M.faceLength x` along a face boundary
  walk `(τ₁τ₀)^k x`.
* `Map.no_alternating_contacts_cyclic`: cyclic-order (`CyclicBetween`) version of the same fact.
* `NodeMap.no_alternating_contacts_crosses`: the `NodeMap` form on `AppearsAround f ω`.
* `NodeMap.no_alternating_contacts_interval_vs_interval` and
  `NodeMap.no_alternating_contacts_interval_vs_connected`: interval-partition forms across two
  distinct faces `outer` and `inner` of a sphere `NodeMap`, proved by adding chords inside `outer`
  without touching `inner`.
-/

namespace MinorDecomp

/-! ## Helpers on `Map.addEdge` -/

namespace Map

/-- In `M.addEdge x y`, `oldFlag` preserves `SameEdge`. -/
private theorem addEdge_sameEdge_old_iff {M : Map} (x y : Fin M.F) (u v : Fin M.F) :
    (M.addEdge x y).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' := M.addEdge x y
  constructor
  · intro h
    have hinv : ∀ a b : Fin M'.F, M'.eStep a b →
        (if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none) =
        (if hb : b.1 < M.F then some (Quot.mk M.eStep ⟨b.1, hb⟩) else none) := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · have h0 : M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) := M.extT0_old w
          rw [h0]
          simp only [oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t0 w)
        · have h0 : M'.t0 M.newFlag0 = M.newFlag1 := M.extT0_new0
          rw [h0]; simp [newFlag0, newFlag1]
        · have h0 : M'.t0 M.newFlag1 = M.newFlag0 := M.extT0_new1
          rw [h0]; simp [newFlag0, newFlag1]
        · have h0 : M'.t0 M.newFlag2 = M.newFlag3 := M.extT0_new2
          rw [h0]; simp [newFlag2, newFlag3]
        · have h0 : M'.t0 M.newFlag3 = M.newFlag2 := M.extT0_new3
          rw [h0]; simp [newFlag2, newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · have h2 : M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) := M.extT2_old w
          rw [h2]
          simp only [oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t2 w)
        · have h2 : M'.t2 M.newFlag0 = M.newFlag2 := M.extT2_new0
          rw [h2]; simp [newFlag0, newFlag2]
        · have h2 : M'.t2 M.newFlag1 = M.newFlag3 := M.extT2_new1
          rw [h2]; simp [newFlag1, newFlag3]
        · have h2 : M'.t2 M.newFlag2 = M.newFlag0 := M.extT2_new2
          rw [h2]; simp [newFlag0, newFlag2]
        · have h2 : M'.t2 M.newFlag3 = M.newFlag1 := M.extT2_new3
          rw [h2]; simp [newFlag1, newFlag3]
    have heq := eqvGen_cls_eq (fun a : Fin M'.F =>
      if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none) hinv
      (sameEdge_iff_eqvGen.mp h)
    simp only [oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    exact Quot.eqvGen_sound (eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old a).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old a).symm))
      (sameEdge_iff_eqvGen.mp h))

private theorem addEdge_not_sameEdge_new0_old {M : Map} (x y u : Fin M.F) :
    ¬ (M.addEdge x y).SameEdge M.newFlag0 (M.oldFlag u) := by
  let M' := M.addEdge x y
  intro h
  have hinv : ∀ a b : Fin M'.F, M'.eStep a b →
      decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
        simp [oldFlag, w.2, (M.t0 w).2]
      · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [newFlag0, newFlag1]
      · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [newFlag0, newFlag1]
      · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [newFlag2, newFlag3]
      · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [newFlag2, newFlag3]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]
        simp [oldFlag, w.2, (M.t2 w).2]
      · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [newFlag0, newFlag2]
      · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [newFlag1, newFlag3]
      · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [newFlag0, newFlag2]
      · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [newFlag1, newFlag3]
  have heq := eqvGen_cls_eq (fun a : Fin M'.F => decide (a.1 < M.F)) hinv (sameEdge_iff_eqvGen.mp h)
  simp [newFlag0, oldFlag, u.2] at heq

/-- In `M.addEdge x y`, `oldFlag` induces an injective map `Quot M.vStep → Quot (M.addEdge x y).vStep`
that preserves adjacency in `Map.graph`. -/
private def addEdgeVertMap {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    Quot M.vStep → Quot (M.addEdge x y).vStep :=
  Quot.lift (fun z => Quot.mk (M.addEdge x y).vStep (M.oldFlag z)) fun _ _ hab =>
    (sameVertex_addEdge_old_iff hM hxy hne).mpr (Quot.sound hab)

private theorem addEdgeVertMap_injective {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    Function.Injective (addEdgeVertMap hM hxy hne) := by
  intro q₁ q₂ h
  induction q₁ using Quot.ind with
  | _ a =>
    induction q₂ using Quot.ind with
    | _ b => exact (sameVertex_addEdge_old_iff hM hxy hne).mp h

private theorem addEdgeVertMap_adj {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u v : Quot M.vStep}
    (huv : M.graph.Adj u v) :
    (M.addEdge x y).graph.Adj (addEdgeVertMap hM hxy hne u) (addEdgeVertMap hM hxy hne v) := by
  obtain ⟨hne_uv, z, hz1, hz2⟩ := hM.graph_adj_iff.mp huv
  have hM' := addEdge_isClosed hM hxy hne
  rw [hM'.graph_adj_iff]
  refine ⟨fun h => hne_uv (addEdgeVertMap_injective hM hxy hne h), M.oldFlag z, ?_, ?_⟩
  · subst hz1; rfl
  · subst hz2
    change Quot.mk (M.addEdge x y).vStep ((M.addEdge x y).t0 (M.oldFlag z)) =
      Quot.mk (M.addEdge x y).vStep (M.oldFlag (M.t0 z))
    rw [show (M.addEdge x y).t0 (M.oldFlag z) = M.oldFlag (M.t0 z) from M.extT0_old z]

private theorem addEdge_newFlag0_sameVertex {M : Map} (x y : Fin M.F) :
    (M.addEdge x y).SameVertex M.newFlag0 (M.oldFlag x) := by
  rw [← addEdge_t1_new0 M x y]
  exact (M.addEdge x y).sameVertex_t1 M.newFlag0

private theorem addEdge_newFlag1_sameVertex {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).SameVertex M.newFlag1 (M.oldFlag y) := by
  have h1 : (M.addEdge x y).SameVertex M.newFlag1 (M.oldFlag (M.t1 y)) := by
    rw [← addEdge_t1_new1 M x y]
    exact (M.addEdge x y).sameVertex_t1 M.newFlag1
  have h2 : (M.addEdge x y).SameVertex (M.oldFlag (M.t1 y)) (M.oldFlag y) :=
    (sameVertex_addEdge_old_iff hM hxy hne).mpr (M.sameVertex_t1 y).symm
  exact h1.trans h2

/-- The new edge added by `addEdge x y` joins `v(x)` and `v(y)` in `(M.addEdge x y).graph`
(whenever `v(x) ≠ v(y)`). -/
private theorem addEdge_new_walk {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    ∃ w : (M.addEdge x y).graph.Walk
        (addEdgeVertMap hM hxy hne (Quot.mk M.vStep x))
        (addEdgeVertMap hM hxy hne (Quot.mk M.vStep y)),
      ∀ z ∈ w.support,
        z = addEdgeVertMap hM hxy hne (Quot.mk M.vStep x) ∨
        z = addEdgeVertMap hM hxy hne (Quot.mk M.vStep y) := by
  by_cases hsv : M.SameVertex x y
  · have heq : addEdgeVertMap hM hxy hne (Quot.mk M.vStep x) =
        addEdgeVertMap hM hxy hne (Quot.mk M.vStep y) :=
      congrArg (addEdgeVertMap hM hxy hne) hsv
    refine ⟨SimpleGraph.Walk.nil.copy rfl heq, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hz
    left; simpa using hz
  · have hM' := addEdge_isClosed hM hxy hne
    have hadj : (M.addEdge x y).graph.Adj
        (addEdgeVertMap hM hxy hne (Quot.mk M.vStep x))
        (addEdgeVertMap hM hxy hne (Quot.mk M.vStep y)) := by
      rw [hM'.graph_adj_iff]
      refine ⟨fun h => hsv (addEdgeVertMap_injective hM hxy hne h), M.newFlag0,
        addEdge_newFlag0_sameVertex x y, ?_⟩
      change Quot.mk (M.addEdge x y).vStep ((M.addEdge x y).t0 M.newFlag0) =
        Quot.mk (M.addEdge x y).vStep (M.oldFlag y)
      rw [show (M.addEdge x y).t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]
      exact addEdge_newFlag1_sameVertex hM hxy hne
    refine ⟨SimpleGraph.Walk.cons hadj .nil, fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    exact hz

/-- A face distinct from the face of `x` stays distinct from the new face of `oldFlag y` after
`addEdge x y`. -/
private theorem addEdge_not_sameFace_untouched {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    ¬ (M.addEdge x y).SameFace (M.oldFlag y) (M.oldFlag u) := by
  have hM' := addEdge_isClosed hM hxy hne
  obtain ⟨k, hk, hky⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit hxy
  have hpref := addEdge_faceStep_prefix hM hxy hne hk hky
  have hLy : (M.addEdge x y).faceLength (M.oldFlag y) = M.faceLength x - k + 1 :=
    (faceLength_addEdge hM hxy hne hk hky).2
  intro hsf
  have horb_mem : ∀ z : Fin (M.addEdge x y).F,
      (M.addEdge x y).SameFaceOrbit (M.oldFlag y) z →
      z = M.newFlag2 ∨ ∃ w : Fin M.F, z = M.oldFlag w ∧ M.SameFace x w := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := hM'.exists_lt_faceLength_of_sameFaceOrbit hz
    rw [hLy] at hr
    by_cases hrend : r = M.faceLength x - k
    · left; rw [hrend]; exact hpref.2.2.2.2.1
    · right
      refine ⟨M.faceStep^[k + r] x, hpref.2.2.2.1 r (by omega), M.sameFace_faceStep_iterate x (k + r)⟩
  rcases hM'.sameFace_iff_orbits.mp hsf with horb | horb
  · rcases horb_mem (M.oldFlag u) horb with h | ⟨w, hw, hfw⟩
    · exact M.oldFlag_ne_newFlag2 u h
    · exact hu (M.oldFlag_injective hw ▸ hfw)
  · have horb' : (M.addEdge x y).SameFaceOrbit (M.oldFlag y) (M.oldFlag (M.t0 u)) := by
      have h0 := hM'.sameFaceOrbit_t0_iff.mp horb
      rwa [show (M.addEdge x y).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u] at h0
    rcases horb_mem (M.oldFlag (M.t0 u)) horb' with h | ⟨w, hw, hfw⟩
    · exact M.oldFlag_ne_newFlag2 (M.t0 u) h
    · exact hu ((M.oldFlag_injective hw ▸ hfw).trans (M.sameFace_t0 u).symm)

/-- Lifting a walk along a graph homomorphism preserves support membership. -/
private theorem walk_map_support {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    {u v : V} (w : G.Walk u v) :
    ∃ w' : H.Walk (f u) (f v), w'.support = w.support.map f := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab rest ih =>
    obtain ⟨w', hw'⟩ := ih
    exact ⟨SimpleGraph.Walk.cons (hf a b hab) w', by simp [hw']⟩

/-- Extracting directed flags from a walk in `M.graph`. -/
private theorem flags_of_path {M : Map} (hM : M.IsClosed) {u v : Quot M.vStep}
    (p : M.graph.Walk u v) :
    ∃ es : List (Fin M.F), ∃ hlen : es.length = p.length,
      ∀ (k : ℕ) (hk : k < es.length),
        Quot.mk M.vStep (es[k]'hk) = p.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        Quot.mk M.vStep (M.t0 (es[k]'hk)) = p.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  induction p with
  | nil => exact ⟨[], rfl, fun k hk => by simp at hk⟩
  | @cons a b c hab rest ih =>
    obtain ⟨_, z, hz1, hz2⟩ := hM.graph_adj_iff.mp hab
    obtain ⟨es, hlen, hget⟩ := ih
    refine ⟨z :: es, by simp [hlen], fun k hk => ?_⟩
    cases k with
    | zero =>
      refine ⟨hz1, ?_⟩
      cases rest with
      | nil => exact hz2
      | cons _ _ => exact hz2
    | succ k' =>
      have hk' : k' < es.length := by simpa using hk
      simpa using hget k' hk'

/-! ## Core theorem: no alternating contacts on a face of a sphere map -/

public section

/-- **No alternating contacts on a face of a sphere map**:
In a closed map `M` with `M.eulerChar = 2` (the sphere), let `x` be a flag and let `K₁, K₂` be
disjoint subsets of `Quot M.vStep` that are each connected in `M.graph`. Then the corners along
`(τ₁τ₀)^k x` (`0 ≤ k < M.faceLength x`) cannot alternate between `K₁` and `K₂`: there are no
`i₁ < j₁ < i₂ < j₂ < M.faceLength x` with `v(i₁), v(i₂) ∈ K₁` and `v(j₁), v(j₂) ∈ K₂`.
This holds even if the boundary walk visits some vertices more than once. -/
theorem no_alternating_contacts {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (x : Fin M.F) {K₁ K₂ : Set (Quot M.vStep)}
    (hdisj : Disjoint K₁ K₂)
    (hK₁ : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : M.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₁)
    (hK₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : M.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₂)
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : j₁ < i₂) (h3 : i₂ < j₂) (h4 : j₂ < M.faceLength x)
    (hi₁ : Quot.mk M.vStep (M.faceStep^[i₁] x) ∈ K₁)
    (hj₁ : Quot.mk M.vStep (M.faceStep^[j₁] x) ∈ K₂)
    (hi₂ : Quot.mk M.vStep (M.faceStep^[i₂] x) ∈ K₁)
    (hj₂ : Quot.mk M.vStep (M.faceStep^[j₂] x) ∈ K₂) : False := by
  classical
  let L := M.faceLength x
  let a₁ := M.faceStep^[i₁] x
  let b₁ := M.faceStep^[j₁] x
  let a₂ := M.faceStep^[i₂] x
  let b₂ := M.faceStep^[j₂] x
  have hLa₁ : M.faceLength a₁ = L :=
    hM.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate x i₁)
  have hstep_sub : ∀ t, i₁ ≤ t → M.faceStep^[t - i₁] a₁ = M.faceStep^[t] x := fun t ht => by
    dsimp only [a₁]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
  have ha₂_eq : M.faceStep^[i₂ - i₁] a₁ = a₂ := hstep_sub i₂ (by omega)
  have hb₁_eq : M.faceStep^[j₁ - i₁] a₁ = b₁ := hstep_sub j₁ (by omega)
  have hb₂_eq : M.faceStep^[j₂ - i₁] a₁ = b₂ := hstep_sub j₂ (by omega)
  have hk_lt : i₂ - i₁ < M.faceLength a₁ := by omega
  have hxy : M.SameFaceOrbit a₁ a₂ := ⟨i₂ - i₁, ha₂_eq⟩
  have hne : a₁ ≠ a₂ := by
    intro heq
    have h0 : M.faceStep^[i₂ - i₁] a₁ = M.faceStep^[0] a₁ := ha₂_eq.trans heq.symm
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk_lt (hM.faceLength_pos a₁)).mp h0
    omega
  let M' := M.addEdge a₁ a₂
  have hM' : M'.IsClosed := addEdge_isClosed hM hxy hne
  have hχ' : M'.eulerChar = 2 := by
    change (M.addEdge a₁ a₂).eulerChar = 2
    rw [eulerChar_addEdge hM hxy hne, hχ]
  let φ : Quot M.vStep → Quot M'.vStep := addEdgeVertMap hM hxy hne
  have hφ_inj : Function.Injective φ := addEdgeVertMap_injective hM hxy hne
  obtain ⟨w₁, hw₁_K⟩ := hK₁ (Quot.mk M.vStep a₂) hi₂ (Quot.mk M.vStep a₁) hi₁
  let p := w₁.toPath
  have hp_nodup : p.1.support.Nodup := p.2.support_nodup
  have hp_K₁ : ∀ z ∈ p.1.support, z ∈ K₁ := fun z hz =>
    hw₁_K z (SimpleGraph.Walk.support_toPath_subset_support w₁ hz)
  obtain ⟨es, hes_len, hes_get⟩ := flags_of_path hM p.1
  let C : List (Fin M'.F) := M.newFlag0 :: es.map M.oldFlag
  have hC_len : C.length = es.length + 1 := by simp [C]
  have hsupp_len : p.1.support.length = es.length + 1 := by
    rw [SimpleGraph.Walk.length_support, hes_len]
  have hsupp_0 : p.1.support[0]'(by omega) = Quot.mk M.vStep a₂ := by
    have := SimpleGraph.Walk.head_support p.1
    simp
  have hsupp_last : p.1.support[es.length]'(by omega) = Quot.mk M.vStep a₁ := by
    have hlast := SimpleGraph.Walk.getLast_support p.1
    rw [List.getLast_eq_getElem] at hlast
    convert hlast using 2
    omega
  have hC_vert : ∀ (i : ℕ) (hi : i < C.length),
      ∃ q ∈ p.1.support, Quot.mk M'.vStep (C[i]'hi) = φ q ∧
        (i = 0 → q = Quot.mk M.vStep a₁) ∧
        (∀ k (hk : k < es.length), i = k + 1 → q = p.1.support[k]'(by omega)) := by
    intro i hi
    cases i with
    | zero =>
      refine ⟨Quot.mk M.vStep a₁, SimpleGraph.Walk.end_mem_support p.1, ?_, fun _ => rfl,
        fun _ _ h => by omega⟩
      exact addEdge_newFlag0_sameVertex a₁ a₂
    | succ k =>
      have hk : k < es.length := by omega
      refine ⟨p.1.support[k]'(by omega), List.getElem_mem (by omega), ?_, fun h => by omega,
        fun k' _ heq => by cases Nat.succ.inj heq; rfl⟩
      have hget : C[k + 1]'hi = M.oldFlag (es[k]'hk) := by simp [C]
      rw [hget, ← (hes_get k hk).1]
      rfl
  have hC_cyc : M'.IsCycle C := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hmap_idx : ∀ idx : Fin C.length,
          Quot.mk M'.vStep C[idx] =
            φ (p.1.support[if idx.1 = 0 then es.length else idx.1 - 1]'(by split_ifs <;> omega)) := by
        rintro ⟨iv, hiv⟩
        obtain ⟨q, _, hq, h0, hs⟩ := hC_vert iv hiv
        rw [Fin.getElem_fin, hq]
        cases iv with
        | zero => simp [h0 rfl, hsupp_last]
        | succ k => simp [hs k (by omega) rfl]
      rw [SameVertex, hmap_idx i, hmap_idx j] at hsv
      have hsupp_eq := hφ_inj hsv
      have hidx_eq := (List.Nodup.getElem_inj_iff hp_nodup).mp hsupp_eq
      apply hij
      apply Fin.ext
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      dsimp only at hidx_eq ⊢
      split_ifs at hidx_eq <;> omega
    · intro i j hij hse
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      cases iv with
      | zero =>
        cases jv with
        | zero => exact hij rfl
        | succ k =>
          have hk : k < es.length := by omega
          have h0 : C[0]'hiv = M.newFlag0 := rfl
          have hk' : C[k + 1]'hjv = M.oldFlag (es[k]'hk) := by simp [C]
          rw [Fin.getElem_fin, Fin.getElem_fin, h0, hk'] at hse
          exact addEdge_not_sameEdge_new0_old a₁ a₂ (es[k]'hk) hse
      | succ k₁ =>
        cases jv with
        | zero =>
          have hk₁ : k₁ < es.length := by omega
          have h0 : C[0]'hjv = M.newFlag0 := rfl
          have hk₁' : C[k₁ + 1]'hiv = M.oldFlag (es[k₁]'hk₁) := by simp [C]
          rw [Fin.getElem_fin, Fin.getElem_fin, h0, hk₁'] at hse
          exact addEdge_not_sameEdge_new0_old a₁ a₂ (es[k₁]'hk₁) hse.symm
        | succ k₂ =>
          have hk₁ : k₁ < es.length := by omega
          have hk₂ : k₂ < es.length := by omega
          have hne_k : k₁ ≠ k₂ := fun h => hij (Fin.ext (by dsimp only; omega))
          have hk₁' : C[k₁ + 1]'hiv = M.oldFlag (es[k₁]'hk₁) := by simp [C]
          have hk₂' : C[k₂ + 1]'hjv = M.oldFlag (es[k₂]'hk₂) := by simp [C]
          rw [Fin.getElem_fin, Fin.getElem_fin, hk₁', hk₂'] at hse
          have hse_M : M.SameEdge (es[k₁]'hk₁) (es[k₂]'hk₂) :=
            (addEdge_sameEdge_old_iff a₁ a₂ _ _).mp hse
          have hend : Quot.mk M.vStep (es[k₁]'hk₁) = Quot.mk M.vStep (es[k₂]'hk₂) ∨
              Quot.mk M.vStep (es[k₁]'hk₁) = Quot.mk M.vStep (M.t0 (es[k₂]'hk₂)) := by
            rcases (M.sameEdge_iff hM).mp hse_M with h | h | h | h
            · left; rw [h]
            · right; rw [h, hM.t0_t0]
            · left; rw [h]; exact M.sameVertex_t2 _
            · right; rw [h, hM.t0_t0]; exact M.sameVertex_t2 _
          have hend' : Quot.mk M.vStep (M.t0 (es[k₁]'hk₁)) = Quot.mk M.vStep (es[k₂]'hk₂) ∨
              Quot.mk M.vStep (M.t0 (es[k₁]'hk₁)) = Quot.mk M.vStep (M.t0 (es[k₂]'hk₂)) := by
            rcases (M.sameEdge_iff hM).mp hse_M with h | h | h | h
            · right; rw [h]
            · left; rw [h]
            · right; rw [h, hM.t0_t2]; exact M.sameVertex_t2 _
            · left; rw [h, hM.t0_t2]; exact M.sameVertex_t2 _
          rw [(hes_get k₁ hk₁).1, (hes_get k₂ hk₂).1, (hes_get k₂ hk₂).2] at hend
          rw [(hes_get k₁ hk₁).2, (hes_get k₂ hk₂).1, (hes_get k₂ hk₂).2] at hend'
          rcases hend with h1 | h1 <;> rcases hend' with h2 | h2
          · have := (List.Nodup.getElem_inj_iff hp_nodup).mp h1; omega
          · have := (List.Nodup.getElem_inj_iff hp_nodup).mp h1; omega
          · have := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
            have := (List.Nodup.getElem_inj_iff hp_nodup).mp h2; omega
          · have := (List.Nodup.getElem_inj_iff hp_nodup).mp h2; omega
    · intro i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        have h0 : C[0]'hiv = M.newFlag0 := rfl
        rw [Fin.getElem_fin, h0]
        change M'.SameVertex (M'.t0 M.newFlag0) (C[1 % C.length]'_)
        rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]
        cases hes : es with
        | nil =>
          have hlen1 : C.length = 1 := by simp [C, hes]
          have hmod : 1 % C.length = 0 := by rw [hlen1]
          simp only [hmod, h0]
          have ha12 : M.SameVertex a₂ a₁ :=
            hsupp_0.symm.trans (by simp only [hes, List.length_nil] at hsupp_last; exact hsupp_last)
          exact (addEdge_newFlag1_sameVertex hM hxy hne).trans
            (((sameVertex_addEdge_old_iff hM hxy hne).mpr ha12).trans
              (addEdge_newFlag0_sameVertex a₁ a₂).symm)
        | cons e₀ rest =>
          have hlen_ge : 2 ≤ C.length := by simp [C, hes]
          have hmod : 1 % C.length = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have hC1 : C[1]'(by omega) = M.oldFlag e₀ := by simp [C, hes]
          rw [hC1]
          have he0_v : M.SameVertex a₂ e₀ := by
            have h := (hes_get 0 (by simp [hes])).1
            simp only [hes, List.getElem_cons_zero] at h
            exact hsupp_0.symm.trans h.symm
          exact (addEdge_newFlag1_sameVertex hM hxy hne).trans
            ((sameVertex_addEdge_old_iff hM hxy hne).mpr he0_v)
      | succ k =>
        have hk : k < es.length := by omega
        have hCk : C[k + 1]'hiv = M.oldFlag (es[k]'hk) := by simp [C]
        rw [Fin.getElem_fin, hCk]
        change M'.SameVertex (M'.t0 (M.oldFlag (es[k]'hk))) (C[(k + 1 + 1) % C.length]'_)
        rw [show M'.t0 (M.oldFlag (es[k]'hk)) = M.oldFlag (M.t0 (es[k]'hk)) from M.extT0_old _]
        by_cases hlast : k + 1 = es.length
        · have hmod : (k + 1 + 1) % C.length = 0 := by
            have : k + 1 + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod]
          have h0 : C[0]'(by omega) = M.newFlag0 := rfl
          rw [h0]
          have hveq : M.SameVertex (M.t0 (es[k]'hk)) a₁ := by
            rw [SameVertex, (hes_get k hk).2]
            convert hsupp_last using 2
          exact ((sameVertex_addEdge_old_iff hM hxy hne).mpr hveq).trans
            (addEdge_newFlag0_sameVertex a₁ a₂).symm
        · have hk1 : k + 1 < es.length := by omega
          have hmod : (k + 1 + 1) % C.length = k + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have hCnext : C[k + 2]'(by omega) = M.oldFlag (es[k + 1]'hk1) := by simp [C]
          rw [hCnext]
          have hveq : M.SameVertex (M.t0 (es[k]'hk)) (es[k + 1]'hk1) :=
            (hes_get k hk).2.trans (hes_get (k + 1) hk1).1.symm
          exact (sameVertex_addEdge_old_iff hM hxy hne).mpr hveq
  have hpref := addEdge_faceStep_prefix hM hxy hne hk_lt ha₂_eq
  have hb₁_face : M'.SameFace (M.oldFlag b₁) M.newFlag0 := by
    have h1 : M'.faceStep^[j₁ - i₁] (M.oldFlag a₁) = M.oldFlag b₁ := by
      rw [hpref.1 (j₁ - i₁) (by omega), hb₁_eq]
    have h2 : M'.faceStep^[i₂ - i₁] (M.oldFlag a₁) = M.newFlag1 := hpref.2.1
    have hf1 : M'.SameFace (M.oldFlag a₁) (M.oldFlag b₁) := by
      rw [← h1]; exact M'.sameFace_faceStep_iterate _ _
    have hf2 : M'.SameFace (M.oldFlag a₁) M.newFlag1 := by
      rw [← h2]; exact M'.sameFace_faceStep_iterate _ _
    have hf3 : M'.SameFace M.newFlag1 M.newFlag0 := by
      rw [← show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]
      exact M'.sameFace_t0 M.newFlag1
    exact hf1.symm.trans (hf2.trans hf3)
  have hb₂_face : M'.SameFace (M.oldFlag b₂) (M'.t2 M.newFlag0) := by
    have h1 : M'.faceStep^[j₂ - i₂] (M.oldFlag a₂) = M.oldFlag b₂ := by
      rw [hpref.2.2.2.1 (j₂ - i₂) (by omega)]
      have hadd : i₂ - i₁ + (j₂ - i₂) = j₂ - i₁ := by omega
      rw [hadd, hb₂_eq]
    have h2 : M'.faceStep^[M.faceLength a₁ - (i₂ - i₁)] (M.oldFlag a₂) = M.newFlag2 :=
      hpref.2.2.2.2.1
    have hf1 : M'.SameFace (M.oldFlag a₂) (M.oldFlag b₂) := by
      rw [← h1]; exact M'.sameFace_faceStep_iterate _ _
    have hf2 : M'.SameFace (M.oldFlag a₂) M.newFlag2 := by
      rw [← h2]; exact M'.sameFace_faceStep_iterate _ _
    rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]
    exact hf1.symm.trans hf2
  have hsep : ¬ M'.SameFaceSide C M.newFlag0 (M'.t2 M.newFlag0) :=
    (cycle_two_sides hM' hχ' hC_cyc).2.1 M.newFlag0 (by simp [C])
  have hdiff_side : ¬ M'.SameFaceSide C (M.oldFlag b₁) (M.oldFlag b₂) := by
    intro hsame
    apply hsep
    have hs1 : M'.SameFaceSide C M.newFlag0 (M.oldFlag b₁) :=
      (sameFace_iff_eqvGen.mp hb₁_face.symm).mono fun _ _ hr => Or.inl hr
    have hs2 : M'.SameFaceSide C (M.oldFlag b₂) (M'.t2 M.newFlag0) :=
      (sameFace_iff_eqvGen.mp hb₂_face).mono fun _ _ hr => Or.inl hr
    exact Relation.EqvGen.trans _ _ _ hs1 (Relation.EqvGen.trans _ _ _ hsame hs2)
  obtain ⟨w₂, hw₂_K⟩ := hK₂ (Quot.mk M.vStep b₁) hj₁ (Quot.mk M.vStep b₂) hj₂
  obtain ⟨w₂', hw₂'_supp⟩ := walk_map_support φ (fun _ _ h => addEdgeVertMap_adj hM hxy hne h) w₂
  have havoid : ∀ z ∈ w₂'.support, ∀ c ∈ C, Quot.mk M'.vStep c ≠ z := by
    intro z hz c hc heq
    rw [hw₂'_supp, List.mem_map] at hz
    rcases hz with ⟨q₂, hq₂, rfl⟩
    rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
    obtain ⟨q₁, hq₁, hcq₁, _, _⟩ := hC_vert idx hidx
    rw [hcq₁] at heq
    exact Set.disjoint_left.mp hdisj (hp_K₁ q₁ hq₁) (hφ_inj heq ▸ hw₂_K q₂ hq₂)
  exact hdiff_side (sameFaceSide_of_walk_avoiding_cycle hM' hC_cyc w₂' havoid rfl rfl)

/-- Cyclic-order version of `Map.no_alternating_contacts`: in a sphere map, no four corner indices
`i₁, i₂, j₁, j₂ < M.faceLength x` with `i₁ ≠ i₂`, `CyclicBetween i₁ i₂ j₁`, and
`CyclicBetween i₂ i₁ j₂` can alternate between disjoint connected sets `K₁` and `K₂`. -/
theorem no_alternating_contacts_cyclic {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (x : Fin M.F) {K₁ K₂ : Set (Quot M.vStep)}
    (hdisj : Disjoint K₁ K₂)
    (hK₁ : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : M.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₁)
    (hK₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : M.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₂)
    {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁_lt : i₁ < M.faceLength x) (hi₂_lt : i₂ < M.faceLength x)
    (hj₁_lt : j₁ < M.faceLength x) (hj₂_lt : j₂ < M.faceLength x)
    (hi_ne : i₁ ≠ i₂)
    (hc1 : CyclicBetween i₁ i₂ j₁) (hc2 : CyclicBetween i₂ i₁ j₂)
    (hi₁ : Quot.mk M.vStep (M.faceStep^[i₁] x) ∈ K₁)
    (hi₂ : Quot.mk M.vStep (M.faceStep^[i₂] x) ∈ K₁)
    (hj₁ : Quot.mk M.vStep (M.faceStep^[j₁] x) ∈ K₂)
    (hj₂ : Quot.mk M.vStep (M.faceStep^[j₂] x) ∈ K₂) : False := by
  unfold CyclicBetween at hc1 hc2
  by_cases h12 : i₁ < i₂
  · simp only [h12, ↓reduceIte, not_lt.mpr (le_of_lt h12)] at hc1 hc2
    rcases hc2 with h2j₂ | hj₂1
    · exact no_alternating_contacts hM hχ x hdisj hK₁ hK₂ hc1.1 hc1.2 h2j₂ hj₂_lt hi₁ hj₁ hi₂ hj₂
    · exact no_alternating_contacts hM hχ x hdisj.symm hK₂ hK₁ hj₂1 hc1.1 hc1.2 hi₂_lt hj₂ hi₁ hj₁ hi₂
  · have h21 : i₂ < i₁ := by omega
    simp only [h12, h21, ↓reduceIte] at hc1 hc2
    rcases hc1 with h1j₁ | hj₁2
    · exact no_alternating_contacts hM hχ x hdisj hK₁ hK₂ hc2.1 hc2.2 h1j₁ hj₁_lt hi₂ hj₂ hi₁ hj₁
    · exact no_alternating_contacts hM hχ x hdisj.symm hK₂ hK₁ hj₁2 hc2.1 hc2.2 hi₁_lt hj₁ hi₂ hj₂ hi₁

end

/-! ## Adding chords along a face without touching another face -/

/-- Adding chords inside face `x₀` along a strictly increasing list `ps` of corner indices
(strictly before another strictly increasing list `qs`) produces a closed sphere map `M'` with
an injective graph homomorphism `ι : Quot M.vStep → Quot M'.vStep` that leaves `inner` untouched,
connects all vertices of `ps` inside their own image, and keeps all corners of `qs` in strictly
increasing order on a face `x₀'` distinct from `inner'`. -/
private theorem addChords_along_face :
    ∀ (n : ℕ) (ps : List ℕ), ps.length = n →
      ∀ (M : Map), M.IsClosed → M.eulerChar = 2 →
      ∀ (x₀ inner : Fin M.F) (qs : List ℕ),
        ¬ M.SameFace x₀ inner →
        (ps ++ qs).Pairwise (· < ·) →
        (∀ r ∈ ps ++ qs, r < M.faceLength x₀) →
        ∃ (M' : Map) (x₀' inner' : Fin M'.F) (ι : Quot M.vStep → Quot M'.vStep) (qs' : List ℕ),
          M'.IsClosed ∧ M'.eulerChar = 2 ∧
          Function.Injective ι ∧
          (∀ u v, M.graph.Adj u v → M'.graph.Adj (ι u) (ι v)) ∧
          ¬ M'.SameFace x₀' inner' ∧
          M'.faceLength inner' = M.faceLength inner ∧
          (∀ k, Quot.mk M'.vStep (M'.faceStep^[k] inner') =
            ι (Quot.mk M.vStep (M.faceStep^[k] inner))) ∧
          (∀ p₁ ∈ ps, ∀ p₂ ∈ ps,
            ∃ w : M'.graph.Walk (ι (Quot.mk M.vStep (M.faceStep^[p₁] x₀)))
              (ι (Quot.mk M.vStep (M.faceStep^[p₂] x₀))),
              ∀ z ∈ w.support, ∃ p ∈ ps, z = ι (Quot.mk M.vStep (M.faceStep^[p] x₀))) ∧
          ∃ hqslen : qs'.length = qs.length,
            qs'.Pairwise (· < ·) ∧
            (∀ r ∈ qs', r < M'.faceLength x₀') ∧
            ∀ (i : ℕ) (hi : i < qs.length),
              Quot.mk M'.vStep (M'.faceStep^[qs'[i]'(hqslen.symm ▸ hi)] x₀') =
                ι (Quot.mk M.vStep (M.faceStep^[qs[i]'hi] x₀)) := by
  intro n
  induction n with
  | zero =>
    intro ps hlen M hM hχ x₀ inner qs hfaces hpw hlt
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨M, x₀, inner, id, qs, hM, hχ, Function.injective_id, fun _ _ h => h, hfaces, rfl,
      fun _ => rfl, fun _ hp => by simp at hp, rfl, by simpa using hpw, by simpa using hlt,
      fun _ _ => rfl⟩
  | succ m ih =>
    intro ps hlen M hM hχ x₀ inner qs hfaces hpw hlt
    rcases ps with _ | ⟨p₀, rest⟩
    · simp at hlen
    cases rest with
    | nil =>
      refine ⟨M, x₀, inner, id, qs, hM, hχ, Function.injective_id, fun _ _ h => h, hfaces, rfl,
        fun _ => rfl, ?_, rfl, (List.pairwise_cons.mp hpw).2,
        fun r hr => hlt r (List.mem_cons_of_mem p₀ hr), fun _ _ => rfl⟩
      intro p₁ hp₁ p₂ hp₂
      rcases List.mem_singleton.mp hp₁ with rfl
      rcases List.mem_singleton.mp hp₂ with rfl
      exact ⟨.nil, fun z hz => ⟨p₂, by simp, by simpa using hz⟩⟩
    | cons p₁ tail =>
      have hpw_cons := List.pairwise_cons.mp hpw
      have hp01 : p₀ < p₁ := hpw_cons.1 p₁ (by simp)
      have hpw_rest := List.pairwise_cons.mp hpw_cons.2
      have hp0_lt : p₀ < M.faceLength x₀ := hlt p₀ (by simp)
      have hp1_lt : p₁ < M.faceLength x₀ := hlt p₁ (by simp)
      let u := M.faceStep^[p₀] x₀
      let v := M.faceStep^[p₁] x₀
      have hLu : M.faceLength u = M.faceLength x₀ :=
        hM.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate x₀ p₀)
      have hv_eq : M.faceStep^[p₁ - p₀] u = v := by
        dsimp only [u, v]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]
      have hk_lt : p₁ - p₀ < M.faceLength u := by omega
      have hxy : M.SameFaceOrbit u v := ⟨p₁ - p₀, hv_eq⟩
      have hne : u ≠ v := by
        intro heq
        have h0 : M.faceStep^[p₁ - p₀] u = M.faceStep^[0] u := hv_eq.trans heq.symm
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk_lt (hM.faceLength_pos u)).mp h0
        omega
      let M₁ := M.addEdge u v
      have hM₁ : M₁.IsClosed := addEdge_isClosed hM hxy hne
      have hχ₁ : M₁.eulerChar = 2 := by
        change (M.addEdge u v).eulerChar = 2
        rw [eulerChar_addEdge hM hxy hne, hχ]
      let ι₁ : Quot M.vStep → Quot M₁.vStep := addEdgeVertMap hM hxy hne
      have hι₁_inj : Function.Injective ι₁ := addEdgeVertMap_injective hM hxy hne
      have hu_inner : ¬ M.SameFace u inner := fun h =>
        hfaces ((M.sameFace_faceStep_iterate x₀ p₀).trans h)
      have hfaces₁ : ¬ M₁.SameFace (M.oldFlag v) (M.oldFlag inner) :=
        addEdge_not_sameFace_untouched hM hxy hne hu_inner
      have hL_inner₁ : M₁.faceLength (M.oldFlag inner) = M.faceLength inner :=
        addEdge_faceLength_untouched hM hxy hu_inner
      have hstep_inner₁ : ∀ k, M₁.faceStep^[k] (M.oldFlag inner) = M.oldFlag (M.faceStep^[k] inner) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]
          exact addEdge_faceStep_untouched hM hxy
            (fun h => hu_inner (h.trans (M.sameFace_faceStep_iterate inner k).symm))
      have hL_v₁ : M₁.faceLength (M.oldFlag v) = M.faceLength x₀ - (p₁ - p₀) + 1 := by
        rw [(faceLength_addEdge hM hxy hne hk_lt hv_eq).2, hLu]
      have hpref := addEdge_faceStep_prefix hM hxy hne hk_lt hv_eq
      have hstep_v₁ : ∀ r, p₁ ≤ r → r < M.faceLength x₀ →
          M₁.faceStep^[r - p₁] (M.oldFlag v) = M.oldFlag (M.faceStep^[r] x₀) := by
        intro r hr1 hrL
        rw [hpref.2.2.2.1 (r - p₁) (by omega)]
        congr 1
        dsimp only [u]
        rw [← Function.iterate_add_apply]
        congr 1; omega
      let ps₁ : List ℕ := 0 :: tail.map (· - p₁)
      let qs₁ : List ℕ := qs.map (· - p₁)
      have hps₁_len : ps₁.length = m := by simp [ps₁] at hlen ⊢; omega
      have hpw₁ : (ps₁ ++ qs₁).Pairwise (· < ·) := by
        have happ : ps₁ ++ qs₁ = 0 :: (tail ++ qs).map (· - p₁) := by
          simp [ps₁, qs₁, List.map_append]
        rw [happ, List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro r' hr'
          rw [List.mem_map] at hr'
          rcases hr' with ⟨r, hr, rfl⟩
          have := hpw_rest.1 r hr; omega
        · rw [List.pairwise_map]
          exact hpw_rest.2.imp_of_mem fun {a b} ha hb hab => by
            have := hpw_rest.1 a ha; have := hpw_rest.1 b hb; omega
      have hlt₁ : ∀ r' ∈ ps₁ ++ qs₁, r' < M₁.faceLength (M.oldFlag v) := by
        intro r' hr'
        have happ : ps₁ ++ qs₁ = 0 :: (tail ++ qs).map (· - p₁) := by
          simp [ps₁, qs₁, List.map_append]
        rw [happ, List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · rw [hL_v₁]; omega
        · rw [List.mem_map] at hr'
          rcases hr' with ⟨r, hr, rfl⟩
          have hrL : r < M.faceLength x₀ := hlt r (by simp [hr])
          rw [hL_v₁]; omega
      -- Apply IH to `(ps₁, M₁, oldFlag v, oldFlag inner, qs₁)`.
      obtain ⟨M', x₀', inner', ι₂, qs', hM', hχ', hι₂_inj, hι₂_adj, hfaces', hL_inner',
        hstep_inner', hconn₁, hqs'_len, hqs'_pw, hqs'_lt, hqs'_get⟩ :=
        ih ps₁ hps₁_len M₁ hM₁ hχ₁ (M.oldFlag v) (M.oldFlag inner) qs₁ hfaces₁ hpw₁ hlt₁
      let ι : Quot M.vStep → Quot M'.vStep := ι₂ ∘ ι₁
      have hstep_tail : ∀ r ∈ p₁ :: tail,
          r - p₁ ∈ ps₁ ∧
          ι (Quot.mk M.vStep (M.faceStep^[r] x₀)) =
            ι₂ (Quot.mk M₁.vStep (M₁.faceStep^[r - p₁] (M.oldFlag v))) := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr_tail
        · refine ⟨by simp [ps₁], ?_⟩
          simp only [Nat.sub_self, Function.iterate_zero, id_eq]
          rfl
        · have hr1 : p₁ < r := hpw_rest.1 r (List.mem_append_left qs hr_tail)
          have hrL : r < M.faceLength x₀ := hlt r (by simp [hr_tail])
          refine ⟨List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨r, hr_tail, rfl⟩), ?_⟩
          rw [hstep_v₁ r (le_of_lt hr1) hrL]
          rfl
      have hps₁_back : ∀ r' ∈ ps₁, ∃ r ∈ p₁ :: tail,
          ι₂ (Quot.mk M₁.vStep (M₁.faceStep^[r'] (M.oldFlag v))) =
            ι (Quot.mk M.vStep (M.faceStep^[r] x₀)) := by
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'_m
        · exact ⟨p₁, by simp, rfl⟩
        · rw [List.mem_map] at hr'_m
          rcases hr'_m with ⟨r, hr_tail, rfl⟩
          exact ⟨r, List.mem_cons_of_mem p₁ hr_tail, (hstep_tail r (List.mem_cons_of_mem p₁ hr_tail)).2.symm⟩
      -- Walk between `p₀` and `p₁` in `M'`, lifted from the new edge in `M₁`.
      obtain ⟨w01_1, hw01_1⟩ := addEdge_new_walk hM hxy hne
      obtain ⟨w01, hw01_supp⟩ := walk_map_support ι₂ hι₂_adj w01_1
      have hw01_mem : ∀ z ∈ w01.support,
          ∃ p ∈ p₀ :: p₁ :: tail, z = ι (Quot.mk M.vStep (M.faceStep^[p] x₀)) := by
        intro z hz
        rw [hw01_supp, List.mem_map] at hz
        rcases hz with ⟨y₁, hy₁, rfl⟩
        rcases hw01_1 y₁ hy₁ with rfl | rfl
        · exact ⟨p₀, by simp, rfl⟩
        · exact ⟨p₁, by simp, rfl⟩
      -- Every pair in `p₁ :: tail` is connected in `M'` inside `{ι (v(p)) | p ∈ p₁ :: tail}`.
      have hconn_tail : ∀ r₁ ∈ p₁ :: tail, ∀ r₂ ∈ p₁ :: tail,
          ∃ w : M'.graph.Walk (ι (Quot.mk M.vStep (M.faceStep^[r₁] x₀)))
            (ι (Quot.mk M.vStep (M.faceStep^[r₂] x₀))),
            ∀ z ∈ w.support, ∃ p ∈ p₀ :: p₁ :: tail, z = ι (Quot.mk M.vStep (M.faceStep^[p] x₀)) := by
        intro r₁ hr₁ r₂ hr₂
        obtain ⟨hm₁, heq₁⟩ := hstep_tail r₁ hr₁
        obtain ⟨hm₂, heq₂⟩ := hstep_tail r₂ hr₂
        obtain ⟨w, hw⟩ := hconn₁ (r₁ - p₁) hm₁ (r₂ - p₁) hm₂
        refine ⟨w.copy heq₁.symm heq₂.symm, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_copy] at hz
        obtain ⟨r', hr', rfl⟩ := hw z hz
        obtain ⟨r, hr, hreq⟩ := hps₁_back r' hr'
        exact ⟨r, List.mem_cons_of_mem p₀ hr, hreq⟩
      refine ⟨M', x₀', inner', ι, qs', hM', hχ', hι₂_inj.comp hι₁_inj,
        fun a b hab => hι₂_adj _ _ (addEdgeVertMap_adj hM hxy hne hab),
        hfaces', hL_inner'.trans hL_inner₁, ?_, ?_,
        by rw [hqs'_len]; simp [qs₁], hqs'_pw, hqs'_lt, ?_⟩
      · intro k
        rw [hstep_inner' k, hstep_inner₁ k]; rfl
      · intro a₁ ha₁ a₂ ha₂
        rcases List.mem_cons.mp ha₁ with rfl | ha₁_t <;>
        rcases List.mem_cons.mp ha₂ with rfl | ha₂_t
        · exact ⟨.nil, fun z hz => ⟨a₂, by simp, by simpa using hz⟩⟩
        · obtain ⟨wt, hwt⟩ := hconn_tail p₁ (by simp) a₂ ha₂_t
          refine ⟨w01.append wt, fun z hz => ?_⟩
          rcases (SimpleGraph.Walk.mem_support_append_iff w01 wt).mp hz with hz1 | hz2
          · exact hw01_mem z hz1
          · exact hwt z hz2
        · obtain ⟨wt, hwt⟩ := hconn_tail a₁ ha₁_t p₁ (by simp)
          refine ⟨wt.append w01.reverse, fun z hz => ?_⟩
          rcases (SimpleGraph.Walk.mem_support_append_iff wt w01.reverse).mp hz with hz1 | hz2
          · exact hwt z hz1
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz2
            exact hw01_mem z hz2
        · exact hconn_tail a₁ ha₁_t a₂ ha₂_t
      · intro i hi
        have hi₁ : i < qs₁.length := by simpa [qs₁] using hi
        have hget := hqs'_get i hi₁
        have hqs₁_i : qs₁[i]'hi₁ = qs[i]'hi - p₁ := by simp [qs₁]
        have hqi_gt : p₁ < qs[i]'hi := hpw_rest.1 (qs[i]'hi) (List.mem_append_right tail (List.getElem_mem hi))
        have hqi_lt : qs[i]'hi < M.faceLength x₀ := hlt (qs[i]'hi) (by simp [List.getElem_mem hi])
        rw [hget, hqs₁_i, hstep_v₁ (qs[i]'hi) (le_of_lt hqi_gt) hqi_lt]
        rfl

/-- Adding chords inside face `x₀` along TWO consecutive strictly increasing lists `ps` and `qs`
connects `ps` internally and `qs` internally while leaving `inner` untouched. -/
private theorem addChords_two_intervals {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (x₀ inner : Fin M.F) (ps qs : List ℕ)
    (hfaces : ¬ M.SameFace x₀ inner)
    (hpw : (ps ++ qs).Pairwise (· < ·))
    (hlt : ∀ r ∈ ps ++ qs, r < M.faceLength x₀) :
    ∃ (M' : Map) (inner' : Fin M'.F) (ι : Quot M.vStep → Quot M'.vStep),
      M'.IsClosed ∧ M'.eulerChar = 2 ∧
      Function.Injective ι ∧
      (∀ u v, M.graph.Adj u v → M'.graph.Adj (ι u) (ι v)) ∧
      M'.faceLength inner' = M.faceLength inner ∧
      (∀ k, Quot.mk M'.vStep (M'.faceStep^[k] inner') =
        ι (Quot.mk M.vStep (M.faceStep^[k] inner))) ∧
      (∀ p₁ ∈ ps, ∀ p₂ ∈ ps,
        ∃ w : M'.graph.Walk (ι (Quot.mk M.vStep (M.faceStep^[p₁] x₀)))
          (ι (Quot.mk M.vStep (M.faceStep^[p₂] x₀))),
          ∀ z ∈ w.support, ∃ p ∈ ps, z = ι (Quot.mk M.vStep (M.faceStep^[p] x₀))) ∧
      (∀ q₁ ∈ qs, ∀ q₂ ∈ qs,
        ∃ w : M'.graph.Walk (ι (Quot.mk M.vStep (M.faceStep^[q₁] x₀)))
          (ι (Quot.mk M.vStep (M.faceStep^[q₂] x₀))),
          ∀ z ∈ w.support, ∃ q ∈ qs, z = ι (Quot.mk M.vStep (M.faceStep^[q] x₀))) := by
  obtain ⟨M₁, x₁, inner₁, ι₁, qs₁, hM₁, hχ₁, hι₁_inj, hι₁_adj, hfaces₁, hL₁, hstep₁,
    hconn_ps₁, hqs₁_len, hqs₁_pw, hqs₁_lt, hqs₁_get⟩ :=
    addChords_along_face ps.length ps rfl M hM hχ x₀ inner qs hfaces hpw hlt
  obtain ⟨M₂, _, inner₂, ι₂, _, hM₂, hχ₂, hι₂_inj, hι₂_adj, _, hL₂, hstep₂,
    hconn_qs₂, _, _, _, _⟩ :=
    addChords_along_face qs₁.length qs₁ rfl M₁ hM₁ hχ₁ x₁ inner₁ [] hfaces₁
      (by simpa using hqs₁_pw) (by simpa using hqs₁_lt)
  refine ⟨M₂, inner₂, ι₂ ∘ ι₁, hM₂, hχ₂, hι₂_inj.comp hι₁_inj,
    fun a b hab => hι₂_adj _ _ (hι₁_adj a b hab), hL₂.trans hL₁,
    fun k => by rw [hstep₂ k, hstep₁ k]; rfl, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂
    obtain ⟨w₁, hw₁⟩ := hconn_ps₁ p₁ hp₁ p₂ hp₂
    obtain ⟨w₂, hw₂_supp⟩ := walk_map_support ι₂ hι₂_adj w₁
    refine ⟨w₂, fun z hz => ?_⟩
    rw [hw₂_supp, List.mem_map] at hz
    rcases hz with ⟨y₁, hy₁, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hw₁ y₁ hy₁
    exact ⟨p, hp, rfl⟩
  · intro q₁ hq₁ q₂ hq₂
    rcases List.mem_iff_getElem.mp hq₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp hq₂ with ⟨i₂, hi₂, rfl⟩
    have hi₁' : i₁ < qs₁.length := hqs₁_len.symm ▸ hi₁
    have hi₂' : i₂ < qs₁.length := hqs₁_len.symm ▸ hi₂
    obtain ⟨w, hw⟩ := hconn_qs₂ (qs₁[i₁]'hi₁') (List.getElem_mem hi₁')
      (qs₁[i₂]'hi₂') (List.getElem_mem hi₂')
    have heq₁ : ι₂ (Quot.mk M₁.vStep (M₁.faceStep^[qs₁[i₁]'hi₁'] x₁)) =
        (ι₂ ∘ ι₁) (Quot.mk M.vStep (M.faceStep^[qs[i₁]'hi₁] x₀)) := by
      rw [hqs₁_get i₁ hi₁]; rfl
    have heq₂ : ι₂ (Quot.mk M₁.vStep (M₁.faceStep^[qs₁[i₂]'hi₂'] x₁)) =
        (ι₂ ∘ ι₁) (Quot.mk M.vStep (M.faceStep^[qs[i₂]'hi₂] x₀)) := by
      rw [hqs₁_get i₂ hi₂]; rfl
    refine ⟨w.copy heq₁ heq₂, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hz
    obtain ⟨r', hr', rfl⟩ := hw z hz
    rcases List.mem_iff_getElem.mp hr' with ⟨j, hj', rfl⟩
    have hj : j < qs.length := hqs₁_len ▸ hj'
    refine ⟨qs[j]'hj, List.getElem_mem hj, ?_⟩
    rw [hqs₁_get j hj]; rfl

end Map

/-! ## `NodeMap` forms and interval-partition forms -/

namespace NodeMap

@[expose] public section

/-- The set of vertices of a `NodeMap` `M` whose label belongs to `K : Set ℕ`. -/
def labVert (M : NodeMap) (K : Set ℕ) : Set (Quot M.vStep) :=
  {q | ∃ z : Fin M.F, Quot.mk M.vStep z = q ∧ ∃ v ∈ K, M.lab z = some v}

end

public section

/-- In a valid `NodeMap`, all flags at the same vertex carry the same label. -/
theorem IsValid.lab_eq_of_sameVertex {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (h : M.SameVertex x y) : M.lab x = M.lab y :=
  eqvGen_cls_eq M.lab (fun a b hab => by
    rcases hab with rfl | rfl
    · exact (hM.2.1 a).1.symm
    · exact (hM.2.1 a).2.symm) (Map.sameVertex_iff_eqvGen.mp h)

/-- In a valid `NodeMap`, disjoint label sets yield disjoint vertex sets `labVert`. -/
theorem IsValid.disjoint_labVert {M : NodeMap} (hM : M.IsValid) {K₁ K₂ : Set ℕ}
    (h : Disjoint K₁ K₂) : Disjoint (M.labVert K₁) (M.labVert K₂) := by
  rw [Set.disjoint_left]
  rintro q ⟨z₁, hq₁, v₁, hv₁, hl₁⟩ ⟨z₂, hq₂, v₂, hv₂, hl₂⟩
  have heq : some v₁ = some v₂ := hl₁.symm.trans ((hM.lab_eq_of_sameVertex (hq₁.trans hq₂.symm)).trans hl₂)
  exact Set.disjoint_left.mp h hv₁ (Option.some.inj heq ▸ hv₂)

/-- `Crosses` form of `Map.no_alternating_contacts`: in a valid sphere `NodeMap` with
`M.AppearsAround f ω` (`ω.Nodup`), disjoint connected subsets `K₁, K₂` cannot have distinct
contacts `a₁, a₂ ∈ ω` (in `K₁`) and `b₁, b₂ ∈ ω` (in `K₂`) satisfying `Crosses ω a₁ a₂ b₁ b₂`. -/
theorem no_alternating_contacts_crosses {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {f : Fin M.F} {ω : List ℕ} (hω : M.AppearsAround f ω)
    {K₁ K₂ : Set (Quot M.vStep)} (hdisj : Disjoint K₁ K₂)
    (hK₁ : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : M.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₁)
    (hK₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : M.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₂)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ ω) (ha₂ : a₂ ∈ ω) (hb₁ : b₁ ∈ ω) (hb₂ : b₂ ∈ ω)
    (ha_ne : a₁ ≠ a₂)
    (hKa₁ : ∀ z, M.lab z = some a₁ → Quot.mk M.vStep z ∈ K₁)
    (hKa₂ : ∀ z, M.lab z = some a₂ → Quot.mk M.vStep z ∈ K₁)
    (hKb₁ : ∀ z, M.lab z = some b₁ → Quot.mk M.vStep z ∈ K₂)
    (hKb₂ : ∀ z, M.lab z = some b₂ → Quot.mk M.vStep z ∈ K₂)
    (hcross : Crosses ω a₁ a₂ b₁ b₂) : False := by
  obtain ⟨x, _, pos, hmono, hlt, hlab⟩ := hω
  let ia₁ : Fin ω.length := ⟨ω.idxOf a₁, List.idxOf_lt_length_iff.mpr ha₁⟩
  let ia₂ : Fin ω.length := ⟨ω.idxOf a₂, List.idxOf_lt_length_iff.mpr ha₂⟩
  let ib₁ : Fin ω.length := ⟨ω.idxOf b₁, List.idxOf_lt_length_iff.mpr hb₁⟩
  let ib₂ : Fin ω.length := ⟨ω.idxOf b₂, List.idxOf_lt_length_iff.mpr hb₂⟩
  have hia_ne : pos ia₁ ≠ pos ia₂ := fun h =>
    ha_ne (by
      have hidx : ω.idxOf a₁ = ω.idxOf a₂ := congrArg Fin.val (hmono.injective h)
      have h1 : ω[ω.idxOf a₁]'ia₁.2 = a₁ := List.getElem_idxOf ia₁.2
      have h2 : ω[ω.idxOf a₂]'ia₂.2 = a₂ := List.getElem_idxOf ia₂.2
      rw [← h1, ← h2]; congr 1)
  have hlab_idx : ∀ (v : ℕ) (hv : v ∈ ω),
      M.lab (M.faceStep^[pos ⟨ω.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩] x) = some v := by
    intro v hv
    rw [hlab ⟨ω.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩]
    simp [List.getElem_idxOf]
  have hcb_pos : ∀ (i j k : Fin ω.length),
      CyclicBetween i.1 j.1 k.1 → CyclicBetween (pos i) (pos j) (pos k) := by
    intro i j k hc
    unfold CyclicBetween at hc ⊢
    by_cases hij : i.1 < j.1
    · have hij' : pos i < pos j := hmono hij
      simp only [hij, hij', ↓reduceIte] at hc ⊢
      exact ⟨hmono hc.1, hmono hc.2⟩
    · have hij' : ¬ pos i < pos j := fun h => hij (hmono.lt_iff_lt.mp h)
      simp only [hij, hij', ↓reduceIte] at hc ⊢
      exact hc.imp (fun h => hmono h) (fun h => hmono h)
  rcases hcross with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · exact Map.no_alternating_contacts_cyclic hM.1 hχ x hdisj hK₁ hK₂
      (hlt ia₁) (hlt ia₂) (hlt ib₁) (hlt ib₂) hia_ne
      (hcb_pos ia₁ ia₂ ib₁ hc1) (hcb_pos ia₂ ia₁ ib₂ hc2)
      (hKa₁ _ (hlab_idx a₁ ha₁)) (hKa₂ _ (hlab_idx a₂ ha₂))
      (hKb₁ _ (hlab_idx b₁ hb₁)) (hKb₂ _ (hlab_idx b₂ hb₂))
  · exact Map.no_alternating_contacts_cyclic hM.1 hχ x hdisj hK₁ hK₂
      (hlt ia₁) (hlt ia₂) (hlt ib₂) (hlt ib₁) hia_ne
      (hcb_pos ia₁ ia₂ ib₂ hc1) (hcb_pos ia₂ ia₁ ib₁ hc2)
      (hKa₁ _ (hlab_idx a₁ ha₁)) (hKa₂ _ (hlab_idx a₂ ha₂))
      (hKb₂ _ (hlab_idx b₂ hb₂)) (hKb₁ _ (hlab_idx b₁ hb₁))

/-- Helper: given an interval partition `IsIntervalPartition O A B` and subsets `A' ⊆ A`, `B' ⊆ B`,
adds chords inside `outer` connecting all vertices of `M.labVert A'` and all vertices of
`M.labVert B'` without touching `inner`. -/
private theorem addChords_of_intervalPartition {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {outer inner : Fin M.F} (hfaces : ¬ M.SameFace outer inner)
    {O : List ℕ} (hO : M.AppearsAround outer O) (hO_nd : O.Nodup)
    {A B : Finset ℕ} (hpart : IsIntervalPartition O A B)
    {A' B' : Set ℕ} (hA' : A' ⊆ (A : Set ℕ)) (hB' : B' ⊆ (B : Set ℕ)) :
    ∃ (M' : Map) (inner' : Fin M'.F) (ι : Quot M.vStep → Quot M'.vStep),
      M'.IsClosed ∧ M'.eulerChar = 2 ∧
      Function.Injective ι ∧
      (∀ u v, M.toMap.graph.Adj u v → M'.graph.Adj (ι u) (ι v)) ∧
      M'.faceLength inner' = M.faceLength inner ∧
      (∀ k, Quot.mk M'.vStep (M'.faceStep^[k] inner') =
        ι (Quot.mk M.vStep (M.faceStep^[k] inner))) ∧
      (∀ u ∈ M.labVert A', ∀ v ∈ M.labVert A',
        ∃ w : M'.graph.Walk (ι u) (ι v), ∀ z ∈ w.support, ∃ q ∈ M.labVert A', z = ι q) ∧
      (∀ u ∈ M.labVert B', ∀ v ∈ M.labVert B',
        ∃ w : M'.graph.Walk (ι u) (ι v), ∀ z ∈ w.support, ∃ q ∈ M.labVert B', z = ι q) := by
  classical
  rcases hpart with ⟨⟨iA, lenA, hlenA, hA_eq⟩, _, hAne, _, hAB_disj, hAB_union⟩
  let O' := O.rotate iA
  have hO'_len : O'.length = O.length := List.length_rotate O iA
  have hO'_nd : O'.Nodup := List.nodup_rotate.mpr hO_nd
  have hO' : M.AppearsAround outer O' := NodeMap.appearsAround_rotate hM.1 iA hO
  obtain ⟨x₀, hfx₀, pos, hmono, hlt, hlab⟩ := hO'
  have hfaces₀ : ¬ M.SameFace x₀ inner := fun h => hfaces (hfx₀.trans h)
  -- Membership characterization of the first `lenA` elements of `O'` (= `A`) vs the rest (= `B`).
  have hA_iff_idx : ∀ (i : Fin O'.length), O'[i] ∈ A ↔ i.1 < lenA := by
    intro i
    have hO_pos : 0 < O.length := by
      rcases hAne with ⟨a₀, ha₀⟩
      have ha₀O : a₀ ∈ O := List.mem_toFinset.mp (hAB_union ▸ Finset.mem_union_left B ha₀)
      exact List.length_pos_of_mem ha₀O
    have hiO : i.1 < O.length := hO'_len ▸ i.2
    have hget : O'[i] = O.getD ((iA + i.1) % O.length) 0 := by
      have hltm : (iA + i.1) % O.length < O.length := Nat.mod_lt _ hO_pos
      rw [List.getD_eq_getElem _ _ hltm]
      simp only [O', Fin.getElem_fin, List.getElem_rotate]
      congr 1; rw [Nat.add_comm]
    constructor
    · intro hmem
      have hmem' : O'[i] ∈ (A : Set ℕ) := hmem
      rw [hA_eq] at hmem'
      rcases hmem' with ⟨j, hj, hj_eq⟩
      have hltj : (iA + j) % O.length < O.length := Nat.mod_lt _ hO_pos
      have hlti : (iA + i.1) % O.length < O.length := Nat.mod_lt _ hO_pos
      rw [hget, List.getD_eq_getElem _ _ hlti, List.getD_eq_getElem _ _ hltj] at hj_eq
      have hmod_eq := (List.Nodup.getElem_inj_iff hO_nd).mp hj_eq
      -- Since `j < lenA ≤ O.length` and `i.1 < O.length`, `(iA + j) % L = (iA + i.1) % L` forces `j = i.1`!
      have heq_ji : j = i.1 := by
        have h1 : (iA + j) % O.length = (iA % O.length + j) % O.length :=
          (Nat.mod_add_mod iA O.length j).symm
        have h2 : (iA + i.1) % O.length = (iA % O.length + i.1) % O.length :=
          (Nat.mod_add_mod iA O.length i.1).symm
        rw [h1, h2] at hmod_eq
        set r := iA % O.length
        have hr : r < O.length := Nat.mod_lt _ hO_pos
        by_cases hA1 : r + j < O.length <;> by_cases hB1 : r + i.1 < O.length
        · rw [Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hB1] at hmod_eq; omega
        · have hsub : (r + i.1) % O.length = r + i.1 - O.length := by
            have hs : r + i.1 = (r + i.1 - O.length) + O.length := by omega
            conv_lhs => rw [hs]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt hA1, hsub] at hmod_eq; omega
        · have hsub : (r + j) % O.length = r + j - O.length := by
            have hs : r + j = (r + j - O.length) + O.length := by omega
            conv_lhs => rw [hs]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, Nat.mod_eq_of_lt hB1] at hmod_eq; omega
        · have hsub1 : (r + j) % O.length = r + j - O.length := by
            have hs : r + j = (r + j - O.length) + O.length := by omega
            conv_lhs => rw [hs]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsub2 : (r + i.1) % O.length = r + i.1 - O.length := by
            have hs : r + i.1 = (r + i.1 - O.length) + O.length := by omega
            conv_lhs => rw [hs]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub1, hsub2] at hmod_eq; omega
      omega
    · intro hi_lt
      have : O'[i] ∈ (A : Set ℕ) := by rw [hA_eq]; exact ⟨i.1, hi_lt, hget.symm⟩
      exact this
  let idxA : List (Fin O'.length) := (List.finRange O'.length).filter fun i => decide (i.1 < lenA ∧ O'[i] ∈ A')
  let idxB : List (Fin O'.length) := (List.finRange O'.length).filter fun i => decide (lenA ≤ i.1 ∧ O'[i] ∈ B')
  let ps : List ℕ := idxA.map pos
  let qs : List ℕ := idxB.map pos
  have hpw_idx : (idxA ++ idxB).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.filter _ (List.pairwise_lt_finRange O'.length)
    · exact List.Pairwise.filter _ (List.pairwise_lt_finRange O'.length)
    · intro i hi j hj
      simp only [idxA, idxB, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi hj
      exact Fin.mk_lt_mk.mpr (by omega)
  have hpw : (ps ++ qs).Pairwise (· < ·) := by
    have : ps ++ qs = (idxA ++ idxB).map pos := by simp [ps, qs, List.map_append]
    rw [this, List.pairwise_map]
    exact hpw_idx.imp fun h => hmono h
  have hlt_pq : ∀ r ∈ ps ++ qs, r < M.faceLength x₀ := by
    intro r hr
    have : ps ++ qs = (idxA ++ idxB).map pos := by simp [ps, qs, List.map_append]
    rw [this, List.mem_map] at hr
    rcases hr with ⟨i, _, rfl⟩
    exact hlt i
  obtain ⟨M', inner', ι, hM', hχ', hι_inj, hι_adj, hL_in, hstep_in, hconn_ps, hconn_qs⟩ :=
    Map.addChords_two_intervals hM.1 hχ x₀ inner ps qs hfaces₀ hpw hlt_pq
  -- Map between `M.labVert A'` and `ps`, and between `M.labVert B'` and `qs`.
  have hA'_to_ps : ∀ u ∈ M.labVert A', ∃ p ∈ ps, u = Quot.mk M.vStep (M.faceStep^[p] x₀) := by
    rintro u ⟨z, rfl, v, hvA', hlabz⟩
    have hvA : v ∈ A := hA' hvA'
    have hvO : v ∈ O := List.mem_toFinset.mp (hAB_union ▸ Finset.mem_union_left B hvA)
    have hvO' : v ∈ O' := List.mem_rotate.mpr hvO
    rcases List.mem_iff_getElem.mp hvO' with ⟨k, hk, rfl⟩
    have hk_lt : k < lenA := (hA_iff_idx ⟨k, hk⟩).mp hvA
    have hk_in : (⟨k, hk⟩ : Fin O'.length) ∈ idxA := by
      simp only [idxA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hk_lt, hvA'⟩
    refine ⟨pos ⟨k, hk⟩, List.mem_map.mpr ⟨⟨k, hk⟩, hk_in, rfl⟩, ?_⟩
    exact hM.2.2 z (M.faceStep^[pos ⟨k, hk⟩] x₀) (O'[k]'hk) hlabz (hlab ⟨k, hk⟩)
  have hps_to_A' : ∀ p ∈ ps, Quot.mk M.vStep (M.faceStep^[p] x₀) ∈ M.labVert A' := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩
    simp only [idxA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    exact ⟨M.faceStep^[pos i] x₀, rfl, O'[i], hi.2, hlab i⟩
  have hB'_to_qs : ∀ u ∈ M.labVert B', ∃ q ∈ qs, u = Quot.mk M.vStep (M.faceStep^[q] x₀) := by
    rintro u ⟨z, rfl, v, hvB', hlabz⟩
    have hvB : v ∈ B := hB' hvB'
    have hvO : v ∈ O := List.mem_toFinset.mp (hAB_union ▸ Finset.mem_union_right A hvB)
    have hvO' : v ∈ O' := List.mem_rotate.mpr hvO
    rcases List.mem_iff_getElem.mp hvO' with ⟨k, hk, rfl⟩
    have hk_ge : lenA ≤ k := by
      by_contra hlt_k
      have hA_mem : O'[k]'hk ∈ A := (hA_iff_idx ⟨k, hk⟩).mpr (by dsimp only; omega)
      exact Finset.disjoint_left.mp hAB_disj hA_mem hvB
    have hk_in : (⟨k, hk⟩ : Fin O'.length) ∈ idxB := by
      simp only [idxB, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hk_ge, hvB'⟩
    refine ⟨pos ⟨k, hk⟩, List.mem_map.mpr ⟨⟨k, hk⟩, hk_in, rfl⟩, ?_⟩
    exact hM.2.2 z (M.faceStep^[pos ⟨k, hk⟩] x₀) (O'[k]'hk) hlabz (hlab ⟨k, hk⟩)
  have hqs_to_B' : ∀ q ∈ qs, Quot.mk M.vStep (M.faceStep^[q] x₀) ∈ M.labVert B' := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨i, hi, rfl⟩
    simp only [idxB, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    exact ⟨M.faceStep^[pos i] x₀, rfl, O'[i], hi.2, hlab i⟩
  refine ⟨M', inner', ι, hM', hχ', hι_inj, hι_adj, hL_in, hstep_in, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨p₁, hp₁, rfl⟩ := hA'_to_ps u hu
    obtain ⟨p₂, hp₂, rfl⟩ := hA'_to_ps v hv
    obtain ⟨w, hw⟩ := hconn_ps p₁ hp₁ p₂ hp₂
    refine ⟨w, fun z hz => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hw z hz
    exact ⟨Quot.mk M.vStep (M.faceStep^[p] x₀), hps_to_A' p hp, rfl⟩
  · intro u hu v hv
    obtain ⟨q₁, hq₁, rfl⟩ := hB'_to_qs u hu
    obtain ⟨q₂, hq₂, rfl⟩ := hB'_to_qs v hv
    obtain ⟨w, hw⟩ := hconn_qs q₁ hq₁ q₂ hq₂
    refine ⟨w, fun z hz => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hw z hz
    exact ⟨Quot.mk M.vStep (M.faceStep^[q] x₀), hqs_to_B' q hq, rfl⟩

/-- **Interval-partition form of no alternating contacts (interval vs. interval)**:
In a valid sphere `NodeMap` `M` with two distinct faces `outer` and `inner`, let `O` appear around
`outer` (`O.Nodup`) with an interval partition `IsIntervalPartition O A B`, and let `I` appear
around `inner` (`I.Nodup`). Suppose `A' ⊆ A`, `B' ⊆ B`, and `K₁, K₂` are disjoint vertex sets such
that every vertex of `K₁` can reach `M.labVert A'` inside `K₁` (with `M.labVert A' ⊆ K₁`) and
every vertex of `K₂` can reach `M.labVert B'` inside `K₂` (with `M.labVert B' ⊆ K₂`). Then `K₁`
and `K₂` cannot alternate along `I`. -/
theorem no_alternating_contacts_interval_vs_interval {M : NodeMap} (hM : M.IsValid)
    (hχ : M.eulerChar = 2) {outer inner : Fin M.F} (hfaces : ¬ M.SameFace outer inner)
    {O I : List ℕ} (hO : M.AppearsAround outer O) (hO_nd : O.Nodup)
    (hI : M.AppearsAround inner I)
    {A B : Finset ℕ} (hpart : IsIntervalPartition O A B)
    {A' B' : Set ℕ} (hA' : A' ⊆ (A : Set ℕ)) (hB' : B' ⊆ (B : Set ℕ))
    {K₁ K₂ : Set (Quot M.vStep)} (hdisj : Disjoint K₁ K₂)
    (hA'_sub : M.labVert A' ⊆ K₁) (hB'_sub : M.labVert B' ⊆ K₂)
    (hK₁ : ∀ u ∈ K₁, ∃ a ∈ M.labVert A', ∃ w : M.toMap.graph.Walk u a, ∀ z ∈ w.support, z ∈ K₁)
    (hK₂ : ∀ u ∈ K₂, ∃ b ∈ M.labVert B', ∃ w : M.toMap.graph.Walk u b, ∀ z ∈ w.support, z ∈ K₂)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hb₁ : b₁ ∈ I) (hb₂ : b₂ ∈ I)
    (ha_ne : a₁ ≠ a₂)
    (hKa₁ : ∀ z, M.lab z = some a₁ → Quot.mk M.vStep z ∈ K₁)
    (hKa₂ : ∀ z, M.lab z = some a₂ → Quot.mk M.vStep z ∈ K₁)
    (hKb₁ : ∀ z, M.lab z = some b₁ → Quot.mk M.vStep z ∈ K₂)
    (hKb₂ : ∀ z, M.lab z = some b₂ → Quot.mk M.vStep z ∈ K₂)
    (hcross : Crosses I a₁ a₂ b₁ b₂) : False := by
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := hI
  have hfaces' : ¬ M.SameFace outer x := fun h => hfaces (h.trans hfx.symm)
  obtain ⟨M', x', ι, hM', hχ', hι_inj, hι_adj, hL', hstep', hconn_A', hconn_B'⟩ :=
    addChords_of_intervalPartition hM hχ hfaces' hO hO_nd hpart hA' hB'
  have hdisj' : Disjoint (ι '' K₁) (ι '' K₂) := Set.disjoint_image_of_injective hι_inj hdisj
  have hK₁' : ∀ u ∈ ι '' K₁, ∀ v ∈ ι '' K₁, ∃ w : M'.graph.Walk u v, ∀ z ∈ w.support, z ∈ ι '' K₁ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨au, hau, wu, hwu⟩ := hK₁ u hu
    obtain ⟨av, hav, wv, hwv⟩ := hK₁ v hv
    obtain ⟨wu', hwu'_s⟩ := Map.walk_map_support ι hι_adj wu
    obtain ⟨wv', hwv'_s⟩ := Map.walk_map_support ι hι_adj wv
    obtain ⟨wm, hwm⟩ := hconn_A' au hau av hav
    refine ⟨(wu'.append wm).append wv'.reverse, fun z hz => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff (wu'.append wm) wv'.reverse).mp hz with hz1 | hz2
    · rcases (SimpleGraph.Walk.mem_support_append_iff wu' wm).mp hz1 with hz1a | hz1b
      · rw [hwu'_s, List.mem_map] at hz1a
        rcases hz1a with ⟨y, hy, rfl⟩; exact ⟨y, hwu y hy, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := hwm z hz1b; exact ⟨q, hA'_sub hq, rfl⟩
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hwv'_s, List.mem_map] at hz2
      rcases hz2 with ⟨y, hy, rfl⟩; exact ⟨y, hwv y hy, rfl⟩
  have hK₂' : ∀ u ∈ ι '' K₂, ∀ v ∈ ι '' K₂, ∃ w : M'.graph.Walk u v, ∀ z ∈ w.support, z ∈ ι '' K₂ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨bu, hbu, wu, hwu⟩ := hK₂ u hu
    obtain ⟨bv, hbv, wv, hwv⟩ := hK₂ v hv
    obtain ⟨wu', hwu'_s⟩ := Map.walk_map_support ι hι_adj wu
    obtain ⟨wv', hwv'_s⟩ := Map.walk_map_support ι hι_adj wv
    obtain ⟨wm, hwm⟩ := hconn_B' bu hbu bv hbv
    refine ⟨(wu'.append wm).append wv'.reverse, fun z hz => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff (wu'.append wm) wv'.reverse).mp hz with hz1 | hz2
    · rcases (SimpleGraph.Walk.mem_support_append_iff wu' wm).mp hz1 with hz1a | hz1b
      · rw [hwu'_s, List.mem_map] at hz1a
        rcases hz1a with ⟨y, hy, rfl⟩; exact ⟨y, hwu y hy, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := hwm z hz1b; exact ⟨q, hB'_sub hq, rfl⟩
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hwv'_s, List.mem_map] at hz2
      rcases hz2 with ⟨y, hy, rfl⟩; exact ⟨y, hwv y hy, rfl⟩
  let ia₁ : Fin I.length := ⟨I.idxOf a₁, List.idxOf_lt_length_iff.mpr ha₁⟩
  let ia₂ : Fin I.length := ⟨I.idxOf a₂, List.idxOf_lt_length_iff.mpr ha₂⟩
  let ib₁ : Fin I.length := ⟨I.idxOf b₁, List.idxOf_lt_length_iff.mpr hb₁⟩
  let ib₂ : Fin I.length := ⟨I.idxOf b₂, List.idxOf_lt_length_iff.mpr hb₂⟩
  have hia_ne : pos ia₁ ≠ pos ia₂ := fun h =>
    ha_ne (by
      have hidx : I.idxOf a₁ = I.idxOf a₂ := congrArg Fin.val (hmono.injective h)
      have h1 : I[I.idxOf a₁]'ia₁.2 = a₁ := List.getElem_idxOf ia₁.2
      have h2 : I[I.idxOf a₂]'ia₂.2 = a₂ := List.getElem_idxOf ia₂.2
      rw [← h1, ← h2]; congr 1)
  have hlab_idx : ∀ (v : ℕ) (hv : v ∈ I),
      M.lab (M.faceStep^[pos ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩] x) = some v := by
    intro v hv
    rw [hlab ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩]
    simp [List.getElem_idxOf]
  have hcb_pos : ∀ (i j k : Fin I.length),
      CyclicBetween i.1 j.1 k.1 → CyclicBetween (pos i) (pos j) (pos k) := by
    intro i j k hc
    unfold CyclicBetween at hc ⊢
    by_cases hij : i.1 < j.1
    · have hij' : pos i < pos j := hmono hij
      simp only [hij, hij', ↓reduceIte] at hc ⊢
      exact ⟨hmono hc.1, hmono hc.2⟩
    · have hij' : ¬ pos i < pos j := fun h => hij (hmono.lt_iff_lt.mp h)
      simp only [hij, hij', ↓reduceIte] at hc ⊢
      exact hc.imp (fun h => hmono h) (fun h => hmono h)
  have hmem_K₁ : ∀ (v : ℕ) (hv : v ∈ I),
      (∀ z, M.lab z = some v → Quot.mk M.vStep z ∈ K₁) →
      Quot.mk M'.vStep (M'.faceStep^[pos ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩] x') ∈ ι '' K₁ := by
    intro v hv hKv
    rw [hstep']
    exact ⟨_, hKv _ (hlab_idx v hv), rfl⟩
  have hmem_K₂ : ∀ (v : ℕ) (hv : v ∈ I),
      (∀ z, M.lab z = some v → Quot.mk M.vStep z ∈ K₂) →
      Quot.mk M'.vStep (M'.faceStep^[pos ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩] x') ∈ ι '' K₂ := by
    intro v hv hKv
    rw [hstep']
    exact ⟨_, hKv _ (hlab_idx v hv), rfl⟩
  rcases hcross with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · exact Map.no_alternating_contacts_cyclic hM' hχ' x' hdisj' hK₁' hK₂'
      (hL'.symm ▸ hlt ia₁) (hL'.symm ▸ hlt ia₂) (hL'.symm ▸ hlt ib₁) (hL'.symm ▸ hlt ib₂) hia_ne
      (hcb_pos ia₁ ia₂ ib₁ hc1) (hcb_pos ia₂ ia₁ ib₂ hc2)
      (hmem_K₁ a₁ ha₁ hKa₁) (hmem_K₁ a₂ ha₂ hKa₂) (hmem_K₂ b₁ hb₁ hKb₁) (hmem_K₂ b₂ hb₂ hKb₂)
  · exact Map.no_alternating_contacts_cyclic hM' hχ' x' hdisj' hK₁' hK₂'
      (hL'.symm ▸ hlt ia₁) (hL'.symm ▸ hlt ia₂) (hL'.symm ▸ hlt ib₂) (hL'.symm ▸ hlt ib₁) hia_ne
      (hcb_pos ia₁ ia₂ ib₂ hc1) (hcb_pos ia₂ ia₁ ib₁ hc2)
      (hmem_K₁ a₁ ha₁ hKa₁) (hmem_K₁ a₂ ha₂ hKa₂) (hmem_K₂ b₂ hb₂ hKb₂) (hmem_K₂ b₁ hb₁ hKb₁)

/-- **Interval-partition form of no alternating contacts (interval vs. connected component)**:
Same setting as `no_alternating_contacts_interval_vs_interval`, except `K₂` is an arbitrary
connected vertex set in `M.toMap.graph` disjoint from `K₁`. -/
theorem no_alternating_contacts_interval_vs_connected {M : NodeMap} (hM : M.IsValid)
    (hχ : M.eulerChar = 2) {outer inner : Fin M.F} (hfaces : ¬ M.SameFace outer inner)
    {O I : List ℕ} (hO : M.AppearsAround outer O) (hO_nd : O.Nodup)
    (hI : M.AppearsAround inner I)
    {A B : Finset ℕ} (hpart : IsIntervalPartition O A B)
    {A' : Set ℕ} (hA' : A' ⊆ (A : Set ℕ))
    {K₁ K₂ : Set (Quot M.vStep)} (hdisj : Disjoint K₁ K₂)
    (hA'_sub : M.labVert A' ⊆ K₁)
    (hK₁ : ∀ u ∈ K₁, ∃ a ∈ M.labVert A', ∃ w : M.toMap.graph.Walk u a, ∀ z ∈ w.support, z ∈ K₁)
    (hK₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : M.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₂)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hb₁ : b₁ ∈ I) (hb₂ : b₂ ∈ I)
    (ha_ne : a₁ ≠ a₂)
    (hKa₁ : ∀ z, M.lab z = some a₁ → Quot.mk M.vStep z ∈ K₁)
    (hKa₂ : ∀ z, M.lab z = some a₂ → Quot.mk M.vStep z ∈ K₁)
    (hKb₁ : ∀ z, M.lab z = some b₁ → Quot.mk M.vStep z ∈ K₂)
    (hKb₂ : ∀ z, M.lab z = some b₂ → Quot.mk M.vStep z ∈ K₂)
    (hcross : Crosses I a₁ a₂ b₁ b₂) : False := by
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := hI
  have hfaces' : ¬ M.SameFace outer x := fun h => hfaces (h.trans hfx.symm)
  obtain ⟨M', x', ι, hM', hχ', hι_inj, hι_adj, hL', hstep', hconn_A', _⟩ :=
    addChords_of_intervalPartition hM hχ hfaces' hO hO_nd hpart hA' (Set.empty_subset (B : Set ℕ))
  have hdisj' : Disjoint (ι '' K₁) (ι '' K₂) := Set.disjoint_image_of_injective hι_inj hdisj
  have hK₁' : ∀ u ∈ ι '' K₁, ∀ v ∈ ι '' K₁, ∃ w : M'.graph.Walk u v, ∀ z ∈ w.support, z ∈ ι '' K₁ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨au, hau, wu, hwu⟩ := hK₁ u hu
    obtain ⟨av, hav, wv, hwv⟩ := hK₁ v hv
    obtain ⟨wu', hwu'_s⟩ := Map.walk_map_support ι hι_adj wu
    obtain ⟨wv', hwv'_s⟩ := Map.walk_map_support ι hι_adj wv
    obtain ⟨wm, hwm⟩ := hconn_A' au hau av hav
    refine ⟨(wu'.append wm).append wv'.reverse, fun z hz => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff (wu'.append wm) wv'.reverse).mp hz with hz1 | hz2
    · rcases (SimpleGraph.Walk.mem_support_append_iff wu' wm).mp hz1 with hz1a | hz1b
      · rw [hwu'_s, List.mem_map] at hz1a
        rcases hz1a with ⟨y, hy, rfl⟩; exact ⟨y, hwu y hy, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := hwm z hz1b; exact ⟨q, hA'_sub hq, rfl⟩
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hwv'_s, List.mem_map] at hz2
      rcases hz2 with ⟨y, hy, rfl⟩; exact ⟨y, hwv y hy, rfl⟩
  have hK₂' : ∀ u ∈ ι '' K₂, ∀ v ∈ ι '' K₂, ∃ w : M'.graph.Walk u v, ∀ z ∈ w.support, z ∈ ι '' K₂ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := hK₂ u hu v hv
    obtain ⟨w', hw'_s⟩ := Map.walk_map_support ι hι_adj w
    refine ⟨w', fun z hz => ?_⟩
    rw [hw'_s, List.mem_map] at hz
    rcases hz with ⟨y, hy, rfl⟩; exact ⟨y, hw y hy, rfl⟩
  let ia₁ : Fin I.length := ⟨I.idxOf a₁, List.idxOf_lt_length_iff.mpr ha₁⟩
  let ia₂ : Fin I.length := ⟨I.idxOf a₂, List.idxOf_lt_length_iff.mpr ha₂⟩
  let ib₁ : Fin I.length := ⟨I.idxOf b₁, List.idxOf_lt_length_iff.mpr hb₁⟩
  let ib₂ : Fin I.length := ⟨I.idxOf b₂, List.idxOf_lt_length_iff.mpr hb₂⟩
  have hia_ne : pos ia₁ ≠ pos ia₂ := fun h =>
    ha_ne (by
      have hidx : I.idxOf a₁ = I.idxOf a₂ := congrArg Fin.val (hmono.injective h)
      have h1 : I[I.idxOf a₁]'ia₁.2 = a₁ := List.getElem_idxOf ia₁.2
      have h2 : I[I.idxOf a₂]'ia₂.2 = a₂ := List.getElem_idxOf ia₂.2
      rw [← h1, ← h2]; congr 1)
  have hlab_idx : ∀ (v : ℕ) (hv : v ∈ I),
      M.lab (M.faceStep^[pos ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩] x) = some v := by
    intro v hv
    rw [hlab ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩]
    simp [List.getElem_idxOf]
  have hcb_pos : ∀ (i j k : Fin I.length),
      CyclicBetween i.1 j.1 k.1 → CyclicBetween (pos i) (pos j) (pos k) := by
    intro i j k hc
    unfold CyclicBetween at hc ⊢
    by_cases hij : i.1 < j.1
    · have hij' : pos i < pos j := hmono hij
      simp only [hij, hij', ↓reduceIte] at hc ⊢
      exact ⟨hmono hc.1, hmono hc.2⟩
    · have hij' : ¬ pos i < pos j := fun h => hij (hmono.lt_iff_lt.mp h)
      simp only [hij, hij', ↓reduceIte] at hc ⊢
      exact hc.imp (fun h => hmono h) (fun h => hmono h)
  have hmem_K₁ : ∀ (v : ℕ) (hv : v ∈ I),
      (∀ z, M.lab z = some v → Quot.mk M.vStep z ∈ K₁) →
      Quot.mk M'.vStep (M'.faceStep^[pos ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩] x') ∈ ι '' K₁ := by
    intro v hv hKv
    rw [hstep']
    exact ⟨_, hKv _ (hlab_idx v hv), rfl⟩
  have hmem_K₂ : ∀ (v : ℕ) (hv : v ∈ I),
      (∀ z, M.lab z = some v → Quot.mk M.vStep z ∈ K₂) →
      Quot.mk M'.vStep (M'.faceStep^[pos ⟨I.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩] x') ∈ ι '' K₂ := by
    intro v hv hKv
    rw [hstep']
    exact ⟨_, hKv _ (hlab_idx v hv), rfl⟩
  rcases hcross with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · exact Map.no_alternating_contacts_cyclic hM' hχ' x' hdisj' hK₁' hK₂'
      (hL'.symm ▸ hlt ia₁) (hL'.symm ▸ hlt ia₂) (hL'.symm ▸ hlt ib₁) (hL'.symm ▸ hlt ib₂) hia_ne
      (hcb_pos ia₁ ia₂ ib₁ hc1) (hcb_pos ia₂ ia₁ ib₂ hc2)
      (hmem_K₁ a₁ ha₁ hKa₁) (hmem_K₁ a₂ ha₂ hKa₂) (hmem_K₂ b₁ hb₁ hKb₁) (hmem_K₂ b₂ hb₂ hKb₂)
  · exact Map.no_alternating_contacts_cyclic hM' hχ' x' hdisj' hK₁' hK₂'
      (hL'.symm ▸ hlt ia₁) (hL'.symm ▸ hlt ia₂) (hL'.symm ▸ hlt ib₂) (hL'.symm ▸ hlt ib₁) hia_ne
      (hcb_pos ia₁ ia₂ ib₂ hc1) (hcb_pos ia₂ ia₁ ib₁ hc2)
      (hmem_K₁ a₁ ha₁ hKa₁) (hmem_K₁ a₂ ha₂ hKa₂) (hmem_K₂ b₂ hb₂ hKb₂) (hmem_K₂ b₁ hb₁ hKb₁)

end

end NodeMap

end MinorDecomp
