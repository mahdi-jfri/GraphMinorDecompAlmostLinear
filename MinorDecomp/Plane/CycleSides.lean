module

public import MinorDecomp.Plane.EdgeOps
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two sides of a cycle in a sphere map

This file proves the planar separation facts for closed maps with Euler characteristic `2`
(sphere maps), from Euler's formula via edge deletion and contraction
(`MinorDecomp/Plane/EdgeOps.lean`):

## Main definitions

* `Map.graph M`: the underlying simple graph of `M` on its vertices `Quot M.vStep`.
* `Map.stepAvoidEdge M x`: vertex steps and edge traversals avoiding edge `x`.
* `Map.IsBridge M x`: edge `x` is a bridge of `M` (`¬ Relation.EqvGen (M.stepAvoidEdge x) x (M.t0 x)`).
* `Map.IsCycle M C`: a nonempty list `C` of flags representing a simple cycle (including loops of
  length `1` and digons of length `2`) with pairwise distinct vertices and pairwise distinct edges.
* `Map.OnCycle M C z`: flag `z` lies on an edge of `C`.
* `Map.faceStepOff M S`: moving inside a face (`fStep`) or crossing an edge outside `S` (`t2`).
* `Map.SameFaceSide M C x y`: `x` and `y` belong to the same face class off `C`.

## Main results

For any closed map `M` with `M.eulerChar = 2`:

* `Map.sameFace_t2_imp_isBridge` and `Map.isBridge_iff_sameFace_t2`: an edge has the same face on
  both sides if and only if it is a bridge.
* `Map.cycle_not_isBridge`: no edge of a cycle is a bridge.
* `Map.cycle_two_sides`: every cycle `C` splits the faces into exactly two `faceStepOff`-classes
  (`Nat.card (Quot (M.faceStepOff (M.OnCycle C))) = 2`), with the two sides `c` and `M.t2 c` of
  every edge `c ∈ C` in different classes.
* `Map.sameFaceSide_of_walk_avoiding_cycle`: any walk in `M.graph` avoiding the vertices of `C`
  stays in the same face-side class.
-/

namespace MinorDecomp

namespace Map

/-! ## Underlying graph, bridges, cycles, and face sides -/

@[expose] public section

/-- The underlying simple graph of a map `M`, on vertex set `Quot M.vStep`. -/
def graph (M : Map) : SimpleGraph (Quot M.vStep) where
  Adj u v := u ≠ v ∧ ∃ z : Fin M.F,
    (Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
    (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)
  symm := ⟨fun _ _ ⟨hne, z, hz⟩ => ⟨hne.symm, z, hz.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Steps on flags that move within a vertex (`vStep`) or traverse an edge other than `x`. -/
def stepAvoidEdge (M : Map) (x a b : Fin M.F) : Prop :=
  M.vStep a b ∨ (b = M.t0 a ∧ ¬ M.SameEdge x a)

/-- Edge `x` is a bridge of `M`: its two ends are not connected when edge `x` is removed. -/
def IsBridge (M : Map) (x : Fin M.F) : Prop :=
  ¬ Relation.EqvGen (M.stepAvoidEdge x) x (M.t0 x)

/-- `C` is a cycle of the graph of `M` (allowing loops of length `1` and digons of length `2`):
`C` is nonempty, its starting vertices are pairwise distinct, its edges are pairwise distinct,
and the `τ₀`-end of `C[i]` is the vertex of `C[(i + 1) % C.length]`. -/
def IsCycle (M : Map) (C : List (Fin M.F)) : Prop :=
  0 < C.length ∧
  (∀ i j : Fin C.length, i ≠ j → ¬ M.SameVertex C[i] C[j]) ∧
  (∀ i j : Fin C.length, i ≠ j → ¬ M.SameEdge C[i] C[j]) ∧
  ∀ i : Fin C.length, M.SameVertex (M.t0 C[i]) (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)))

/-- Flag `z` belongs to an edge of the cycle `C`. -/
def OnCycle (M : Map) (C : List (Fin M.F)) (z : Fin M.F) : Prop :=
  ∃ c ∈ C, M.SameEdge c z

/-- Moving within a face (`fStep`) or across an edge outside `S` (`t2`). -/
def faceStepOff (M : Map) (S : Fin M.F → Prop) (x y : Fin M.F) : Prop :=
  M.fStep x y ∨ (y = M.t2 x ∧ ¬ S x)

/-- Flags `x` and `y` lie on the same side of `C` (joined by a sequence of faces, each consecutive
two sharing an edge not on `C`). -/
def SameFaceSide (M : Map) (C : List (Fin M.F)) (x y : Fin M.F) : Prop :=
  Relation.EqvGen (M.faceStepOff (M.OnCycle C)) x y

end

public section

/-- In a closed map, adjacency in `M.graph` is witnessed by a directed flag `z` from `u` to `v`. -/
theorem IsClosed.graph_adj_iff {M : Map} (hM : M.IsClosed) {u v : Quot M.vStep} :
    M.graph.Adj u v ↔ u ≠ v ∧ ∃ z : Fin M.F, Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v := by
  constructor
  · rintro ⟨hne, z, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne, z, h1, h2⟩
    · exact ⟨hne, M.t0 z, h2, by rw [hM.t0_t0]; exact h1⟩
  · rintro ⟨hne, z, h1, h2⟩
    exact ⟨hne, z, Or.inl ⟨h1, h2⟩⟩

theorem stepAvoidEdge_of_sameVertex {M : Map} {x a b : Fin M.F} (h : M.SameVertex a b) :
    Relation.EqvGen (M.stepAvoidEdge x) a b :=
  (sameVertex_iff_eqvGen.mp h).mono fun _ _ hv => Or.inl hv

theorem not_isBridge_of_sameVertex {M : Map} {x : Fin M.F} (h : M.SameVertex x (M.t0 x)) :
    ¬ M.IsBridge x :=
  fun hb => hb (stepAvoidEdge_of_sameVertex h)

end

/-! ## Bridges and edges with the same face on both sides -/

private theorem surjective_of_injective_of_nat_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Surjective f := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hfc : Fintype.card α = Fintype.card β := by simpa [Nat.card_eq_fintype_card] using hcard
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hfc⟩).2

/-- If `x` is not a bridge, neither end of `x` is pendant. -/
private theorem not_pendant_of_not_isBridge {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hnb : ¬ M.IsBridge x) :
    M.t1 x ≠ M.t2 x ∧ M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := by
  have hrel : Relation.EqvGen (M.stepAvoidEdge x) x (M.t0 x) := by
    by_contra h; exact hnb h
  have haux : ∀ y : Fin M.F, M.SameEdge x y → M.t1 y = M.t2 y →
      ¬ Relation.EqvGen (M.stepAvoidEdge x) y (M.t0 y) := by
    intro y hxy hpend hpath
    have hinv : ∀ a b : Fin M.F, M.stepAvoidEdge x a b →
        (decide (a = y ∨ a = M.t2 y) = decide (b = y ∨ b = M.t2 y)) := by
      intro a b hab
      rcases hab with hv | ⟨rfl, hne⟩
      · have hiff : (a = y ∨ a = M.t2 y) ↔ (b = y ∨ b = M.t2 y) := by
          constructor
          · rintro (rfl | rfl)
            · exact sameVertex_of_t1_eq_t2 hM hpend (Quot.sound hv)
            · exact sameVertex_of_t1_eq_t2 hM hpend ((M.sameVertex_t2 y).trans (Quot.sound hv))
          · rintro (rfl | rfl)
            · exact sameVertex_of_t1_eq_t2 hM hpend (Quot.sound hv).symm
            · exact sameVertex_of_t1_eq_t2 hM hpend ((M.sameVertex_t2 y).trans (Quot.sound hv).symm)
        simp [hiff]
      · have ha1 : a ≠ y := fun h => hne (h ▸ hxy)
        have ha2 : a ≠ M.t2 y := fun h => hne (h ▸ hxy.trans (M.sameEdge_t2 y))
        have hb1 : M.t0 a ≠ y := fun h => hne ((h ▸ hxy).trans (M.sameEdge_t0 a).symm)
        have hb2 : M.t0 a ≠ M.t2 y := fun h => hne ((h ▸ hxy.trans (M.sameEdge_t2 y)).trans (M.sameEdge_t0 a).symm)
        simp [ha1, ha2, hb1, hb2]
    have heq := eqvGen_cls_eq (fun w => decide (w = y ∨ w = M.t2 y)) hinv hpath
    have ht0_mem : M.t0 y = y ∨ M.t0 y = M.t2 y := by simpa using heq.symm
    rcases ht0_mem with h | h
    · exact hM.t0_ne y h
    · exact hM.t0_ne_t2 y h
  refine ⟨fun h1 => haux x (M.sameEdge_refl x) h1 hrel, fun h2 => ?_⟩
  have h2' : M.t1 (M.t0 x) = M.t2 (M.t0 x) := by rw [← hM.t0_t2]; exact h2
  have hrel' : Relation.EqvGen (M.stepAvoidEdge x) (M.t0 x) (M.t0 (M.t0 x)) := by
    rw [hM.t0_t0]; exact hrel.symm
  exact haux (M.t0 x) (M.sameEdge_t0 x) h2' hrel'

/-- If `x` is not a bridge and `2 ≤ E`, then `M.deleteEdge x` is connected. -/
private theorem deleteEdge_connected_of_not_isBridge {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnb : ¬ M.IsBridge x) :
    ∀ a b, Relation.EqvGen (M.deleteEdge x).step a b := by
  classical
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  have hrel : Relation.EqvGen (M.stepAvoidEdge x) x (M.t0 x) := by
    by_contra h; exact hnb h
  obtain ⟨hnp0, hnp1⟩ := not_pendant_of_not_isBridge hM hnb
  -- Since neither end is pendant and `2 ≤ E`, both `v(x)` and `v(t0 x)` meet `EdgeCompl x`!
  have hv_card := card_vStep_deleteEdge_of_not_pendant hM x hE2 hnp0 hnp1
  -- Get a flag in `EdgeCompl x` at each vertex:
  have hex_rep : ∀ w : Fin M.F, ∃ r : Fin M'.F, M.SameVertex w (e r).1 := by
    -- By surjectivity of `cls : Fin M'.F → Quot M.vStep`:
    let cls : Fin M'.F → Quot M.vStep := fun z => Quot.mk M.vStep (e z).1
    have hinv : ∀ a b, M'.vStep a b → cls a = cls b := fun a b hab =>
      (deleteEdge_sameVertex_iff hM x a b).mp (Quot.sound hab)
    have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M'.vStep a b := fun a b hab =>
      sameVertex_iff_eqvGen.mp ((deleteEdge_sameVertex_iff hM x a b).mpr hab)
    let f : Quot M'.vStep → Quot M.vStep := Quot.lift cls hinv
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ h
      induction q₁ using Quot.ind with
      | _ a =>
        induction q₂ using Quot.ind with
        | _ b => exact Quot.eqvGen_sound (hconn a b h)
    have hf_surj : Function.Surjective f :=
      surjective_of_injective_of_nat_card_eq hf_inj hv_card
    intro w
    obtain ⟨q, hq⟩ := hf_surj (Quot.mk M.vStep w)
    obtain ⟨r, rfl⟩ := Quot.exists_rep q
    exact ⟨r, hq.symm⟩
  obtain ⟨r₀, hr₀⟩ := hex_rep x
  obtain ⟨r₁, hr₁⟩ := hex_rep (M.t0 x)
  have hv_to_step : ∀ a b : Fin M'.F, M.SameVertex (e a).1 (e b).1 → Relation.EqvGen M'.step a b := by
    intro a b hab
    exact (sameVertex_iff_eqvGen.mp ((deleteEdge_sameVertex_iff hM x a b).mpr hab)).mono
      fun _ _ hr => by rcases hr with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  -- Map `Fin M.F → Fin M'.F` sending `x, t2 x ↦ r₀`, `t0 x, t0 (t2 x) ↦ r₁`, and `w ∈ R ↦ e.symm w`.
  let g : Fin M.F → Fin M'.F := fun w =>
    if hw : M.SameEdge x w then
      if w = x ∨ w = M.t2 x then r₀ else r₁
    else e.symm ⟨w, hw⟩
  have hg_R : ∀ z : Fin M'.F, g (e z).1 = z := fun z => by
    simp only [g, (e z).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hg_sameV : ∀ w : Fin M.F, M.SameVertex w (e (g w)).1 := by
    intro w
    by_cases hw : M.SameEdge x w
    · rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
      · rw [hw']; simp only [g, M.sameEdge_refl x, ↓reduceDIte, true_or, ↓reduceIte]; exact hr₀
      · rw [hw']
        simp only [g, M.sameEdge_t0 x, ↓reduceDIte, hM.t0_ne x, hM.t0_ne_t2 x, or_self, ↓reduceIte]
        exact hr₁
      · rw [hw']; simp only [g, M.sameEdge_t2 x, ↓reduceDIte, or_true, ↓reduceIte]
        exact (M.sameVertex_t2 x).symm.trans hr₀
      · rw [hw']
        have hse02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
        have hne1 : M.t0 (M.t2 x) ≠ x := hM.t0_t2_ne x
        have hne2 : M.t0 (M.t2 x) ≠ M.t2 x := hM.t0_ne (M.t2 x)
        simp only [g, hse02, ↓reduceDIte, hne1, hne2, or_self, ↓reduceIte]
        rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm.trans hr₁
    · simp only [g, hw, ↓reduceDIte, Equiv.apply_symm_apply]; exact M.sameVertex_refl w
  -- First lift `hrel : EqvGen (stepAvoidEdge x) x (M.t0 x)` to `EqvGen M'.step r₀ r₁`!
  have hr₀_r₁ : Relation.EqvGen M'.step r₀ r₁ := by
    have hgx : g x = r₀ := by simp only [g, M.sameEdge_refl x, ↓reduceDIte, true_or, ↓reduceIte]
    have hgt0 : g (M.t0 x) = r₁ := by
      simp only [g, M.sameEdge_t0 x, ↓reduceDIte, hM.t0_ne x, hM.t0_ne_t2 x, or_self, ↓reduceIte]
    rw [← hgx, ← hgt0]
    exact eqvGen_map_eqvGen g (fun u v huv => by
      rcases huv with hv | ⟨rfl, hu⟩
      · exact hv_to_step (g u) (g v) ((hg_sameV u).symm.trans ((Quot.sound hv).trans (hg_sameV v)))
      · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
        simp only [g, hu, hu0, ↓reduceDIte]
        have hEq : M'.t0 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t0 u, hu0⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
        exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)) hrel
  -- Now map EVERY `M.step` to `EqvGen M'.step` via `g`!
  intro a b
  rw [← hg_R a, ← hg_R b]
  exact eqvGen_map_eqvGen g (fun u v huv => by
    rcases huv with rfl | rfl | rfl
    · by_cases hu : M.SameEdge x u
      · rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
        · rw [hu']
          simp only [g, M.sameEdge_refl x, M.sameEdge_t0 x, ↓reduceDIte, true_or, ↓reduceIte,
            hM.t0_ne x, hM.t0_ne_t2 x, or_self]
          exact hr₀_r₁
        · rw [hu', hM.t0_t0]
          simp only [g, M.sameEdge_refl x, M.sameEdge_t0 x, ↓reduceDIte, true_or, ↓reduceIte,
            hM.t0_ne x, hM.t0_ne_t2 x, or_self]
          exact hr₀_r₁.symm
        · rw [hu']
          have hse02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
          simp only [g, M.sameEdge_t2 x, hse02, ↓reduceDIte, or_true, ↓reduceIte,
            hM.t0_t2_ne x, hM.t0_ne (M.t2 x), or_self]
          exact hr₀_r₁
        · rw [hu', hM.t0_t0]
          have hse02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
          simp only [g, M.sameEdge_t2 x, hse02, ↓reduceDIte, or_true, ↓reduceIte,
            hM.t0_t2_ne x, hM.t0_ne (M.t2 x), or_self]
          exact hr₀_r₁.symm
      · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
        simp only [g, hu, hu0, ↓reduceDIte]
        have hEq : M'.t0 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t0 u, hu0⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
        exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
    · exact hv_to_step (g u) (g (M.t1 u))
        ((hg_sameV u).symm.trans ((M.sameVertex_t1 u).trans (hg_sameV (M.t1 u))))
    · exact hv_to_step (g u) (g (M.t2 u))
        ((hg_sameV u).symm.trans ((M.sameVertex_t2 u).trans (hg_sameV (M.t2 u))))) (hM.connected (e a).1 (e b).1)

public section

/-- In a closed map with `eulerChar = 2` (the sphere), an edge with the same face on both sides
is a bridge. -/
theorem sameFace_t2_imp_isBridge {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (x : Fin M.F) (hsf : M.SameFace x (M.t2 x)) : M.IsBridge x := by
  have hE_pos : 0 < Nat.card (Quot M.eStep) := by
    have hF := M.F_eq_four_mul_edges hM
    have := hM.F_pos
    omega
  by_cases hE1 : Nat.card (Quot M.eStep) = 1
  · -- Single edge with `SameFace x (t2 x)` → `F = 1`, so `V = 2`, so `¬ SameVertex x (t0 x)`.
    have hall : ∀ z : Fin M.F, M.SameEdge x z := by
      have : Subsingleton (Quot M.eStep) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      intro z; exact Subsingleton.elim _ _
    have hF1 : Nat.card (Quot M.fStep) = 1 := by
      have hto : ∀ z : Fin M.F, M.SameFace x z := fun z => by
        rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz
        · rw [hz]; exact M.sameFace_refl x
        · rw [hz]; exact M.sameFace_t0 x
        · rw [hz]; exact hsf
        · rw [hz]; exact hsf.trans (M.sameFace_t0 _)
      exact card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
        (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
        (fun a b _ => sameFace_iff_eqvGen.mp ((hto a).symm.trans (hto b)))
    have hV2 : Nat.card (Quot M.vStep) = 2 := by
      unfold eulerChar at hχ; rw [hE1, hF1] at hχ; omega
    have hnl : ¬ M.SameVertex x (M.t0 x) := by
      intro hsv
      have hto : ∀ z : Fin M.F, M.SameVertex x z := fun z => by
        rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz
        · rw [hz]; exact M.sameVertex_refl x
        · rw [hz]; exact hsv
        · rw [hz]; exact M.sameVertex_t2 x
        · rw [hz, hM.t0_t2]; exact hsv.trans (M.sameVertex_t2 _)
      have hV1 : Nat.card (Quot M.vStep) = 1 :=
        card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
          (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
          (fun a b _ => sameVertex_iff_eqvGen.mp ((hto a).symm.trans (hto b)))
      omega
    -- With `E = 1`, `stepAvoidEdge x` has no `t0` steps, so it reduces to `vStep`.
    intro hpath
    apply hnl
    exact Quot.eqvGen_sound (hpath.mono fun a b hab => by
      rcases hab with hv | ⟨_, hne⟩
      · exact hv
      · exact absurd (hall a) hne)
  · have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by omega
    by_contra hnb
    obtain ⟨hnp0, hnp1⟩ := not_pendant_of_not_isBridge hM hnb
    have hconn := deleteEdge_connected_of_not_isBridge hM hE2 hnb
    rcases hM.sameFace_iff_orbits.mp hsf with horb | horb
    · obtain ⟨hclosed, _, _, _, hχ'⟩ := deleteEdge_of_sameFaceOrbit hM x hE2 hnp0 hnp1 horb hconn
      have hle := eulerChar_le_two hclosed
      omega
    · obtain ⟨hclosed, _, _, hχ'⟩ := deleteEdge_of_sameFaceOrbit_t0 hM x hE2 hnp0 hnp1 horb hconn
      have hle := eulerChar_le_two hclosed
      omega

/-- In a closed map with `eulerChar = 2` (the sphere), an edge is a bridge if and only if it has
the same face on both sides. -/
theorem isBridge_iff_sameFace_t2 {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (x : Fin M.F) : M.IsBridge x ↔ M.SameFace x (M.t2 x) := by
  refine ⟨?_, sameFace_t2_imp_isBridge hM hχ x⟩
  intro hb
  by_contra hnf
  have hE_pos : 0 < Nat.card (Quot M.eStep) := by
    have hF := M.F_eq_four_mul_edges hM; have := hM.F_pos; omega
  by_cases hE1 : Nat.card (Quot M.eStep) = 1
  · have hall : ∀ z : Fin M.F, M.SameEdge x z := by
      have : Subsingleton (Quot M.eStep) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      intro z; exact Subsingleton.elim _ _
    -- With `E = 1` and `¬ SameFace x (t2 x)`, `F = 2` (the two faces `{x, t0 x}` and `{t2 x, t0 (t2 x)}`).
    have hF2 : 2 ≤ Nat.card (Quot M.fStep) := by
      have hne : Quot.mk M.fStep x ≠ Quot.mk M.fStep (M.t2 x) := hnf
      have hsub : ¬ Subsingleton (Quot M.fStep) := fun hs => hne (Subsingleton.elim _ _)
      have hgt1 : ¬ Nat.card (Quot M.fStep) ≤ 1 := fun h => hsub (Finite.card_le_one_iff_subsingleton.mp h)
      omega
    have hV_pos : 1 ≤ Nat.card (Quot M.vStep) := by
      have : Nonempty (Quot M.vStep) := ⟨Quot.mk M.vStep x⟩
      exact Nat.card_pos
    have hV1 : Nat.card (Quot M.vStep) = 1 := by
      have hF_le : Nat.card (Quot M.fStep) ≤ 2 := by
        -- Every flag is in the face of `x` or `M.t2 x`.
        let cls : Fin M.F → Fin 2 := fun z =>
          if z = x ∨ z = M.t0 x then ⟨0, by omega⟩ else ⟨1, by omega⟩
        have hsurj : Function.Surjective (fun k : Fin 2 => if k.1 = 0 then Quot.mk M.fStep x else Quot.mk M.fStep (M.t2 x)) := by
          intro q
          obtain ⟨w, rfl⟩ := Quot.exists_rep q
          rcases (M.sameEdge_iff hM).mp (hall w) with hw | hw | hw | hw
          · exact ⟨⟨0, by omega⟩, by simp [hw]⟩
          · exact ⟨⟨0, by omega⟩, by simp [hw]; exact M.sameFace_t0 x⟩
          · exact ⟨⟨1, by omega⟩, by simp [hw]⟩
          · exact ⟨⟨1, by omega⟩, by simp [hw]; exact M.sameFace_t0 (M.t2 x)⟩
        have := Nat.card_le_card_of_surjective _ hsurj
        simpa using this
      unfold eulerChar at hχ; omega
    have : Subsingleton (Quot M.vStep) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hb (stepAvoidEdge_of_sameVertex (Subsingleton.elim _ _))
  · have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by omega
    obtain ⟨hM'_closed, hV', _, _, _, _⟩ := deleteEdge_of_not_sameFace hM x hE2 hnf
    let M' := M.deleteEdge x
    let e := M.deleteEdgeEquiv x
    -- Find flags `r₀, r₁` in `M'` at vertices `v(x)` and `v(t0 x)`.
    have hnp0 : M.t1 x ≠ M.t2 x := fun h => hnf (h ▸ M.sameFace_t1 x)
    have hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := fun h =>
      hnf ((M.sameFace_t0 x).trans ((h ▸ M.sameFace_t1 (M.t0 x)).trans (M.sameFace_t0 (M.t2 x)).symm))
    have hex_rep : ∀ w : Fin M.F, ∃ r : Fin M'.F, M.SameVertex w (e r).1 := by
      let cls : Fin M'.F → Quot M.vStep := fun z => Quot.mk M.vStep (e z).1
      have hinv : ∀ a b, M'.vStep a b → cls a = cls b := fun a b hab =>
        (deleteEdge_sameVertex_iff hM x a b).mp (Quot.sound hab)
      have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M'.vStep a b := fun a b hab =>
        sameVertex_iff_eqvGen.mp ((deleteEdge_sameVertex_iff hM x a b).mpr hab)
      let f : Quot M'.vStep → Quot M.vStep := Quot.lift cls hinv
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ h
        induction q₁ using Quot.ind with
        | _ a => induction q₂ using Quot.ind with | _ b => exact Quot.eqvGen_sound (hconn a b h)
      have hf_surj : Function.Surjective f :=
        surjective_of_injective_of_nat_card_eq hf_inj hV'
      intro w
      obtain ⟨q, hq⟩ := hf_surj (Quot.mk M.vStep w)
      obtain ⟨r, rfl⟩ := Quot.exists_rep q
      exact ⟨r, hq.symm⟩
    obtain ⟨r₀, hr₀⟩ := hex_rep x
    obtain ⟨r₁, hr₁⟩ := hex_rep (M.t0 x)
    -- Lift the `M'.step`-path from `r₀` to `r₁` to a `stepAvoidEdge x`-path!
    have hpath : Relation.EqvGen (M.stepAvoidEdge x) (e r₀).1 (e r₁).1 :=
      eqvGen_map_eqvGen (fun z => (e z).1) (fun u v huv => by
        rcases huv with rfl | rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨deleteEdgeEquiv_t0 M x u, (e u).2⟩)
        · exact stepAvoidEdge_of_sameVertex ((deleteEdge_sameVertex_iff hM x u (M'.t1 u)).mp (M'.sameVertex_t1 u))
        · exact stepAvoidEdge_of_sameVertex ((deleteEdge_sameVertex_iff hM x u (M'.t2 u)).mp (M'.sameVertex_t2 u)))
        (hM'_closed.connected r₀ r₁)
    exact hb (Relation.EqvGen.trans _ (e r₀).1 _ (stepAvoidEdge_of_sameVertex hr₀)
      (Relation.EqvGen.trans _ (e r₁).1 _ hpath (stepAvoidEdge_of_sameVertex hr₁.symm)))

end

/-! ## Cycle helpers and two sides of a cycle -/

public section

/-- Any two flags on a cycle `C` are connected by `stepAvoidEdge x` whenever `x` is not on `C`. -/
theorem cycle_vertices_connected_avoiding {M : Map} {C : List (Fin M.F)} (hC : M.IsCycle C)
    {x : Fin M.F} (hx : ¬ M.OnCycle C x) (i j : Fin C.length) :
    Relation.EqvGen (M.stepAvoidEdge x) C[i] C[j] := by
  have hstep : ∀ k (hk : k < C.length),
      Relation.EqvGen (M.stepAvoidEdge x) (C[k]'hk) (C[(k + 1) % C.length]'(Nat.mod_lt _ hC.1)) := by
    intro k hk
    have hne : ¬ M.SameEdge x C[k] := fun hs => hx ⟨C[k], List.getElem_mem hk, hs.symm⟩
    exact Relation.EqvGen.trans _ (M.t0 C[k]) _
      (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hne⟩))
      (stepAvoidEdge_of_sameVertex (hC.2.2.2 ⟨k, hk⟩))
  have hto0 : ∀ k (hk : k < C.length),
      Relation.EqvGen (M.stepAvoidEdge x) (C[0]'hC.1) (C[k]'hk) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hk
      have hs := hstep k (by omega)
      simp only [hmod] at hs
      exact Relation.EqvGen.trans _ (C[k]'(by omega)) _ (ih (by omega)) hs
  exact Relation.EqvGen.trans _ (C[0]'hC.1) _ (hto0 i.1 i.2).symm (hto0 j.1 j.2)

/-- No edge of a cycle is a bridge. -/
theorem cycle_not_isBridge {M : Map} {C : List (Fin M.F)} (hC : M.IsCycle C)
    {c : Fin M.F} (hc : c ∈ C) : ¬ M.IsBridge c := by
  rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
  have hlen := hC.1
  by_cases h1 : C.length = 1
  · have hmod : (idx + 1) % C.length = idx := by rw [h1]; omega
    have hsv := hC.2.2.2 ⟨idx, hidx⟩
    simp only [hmod] at hsv
    exact not_isBridge_of_sameVertex hsv.symm
  · -- Walk the remaining `C.length - 1` edges of the cycle from `(idx + 1) % L` back to `idx`.
    have hwalk : ∀ d (hd : d < C.length),
        Relation.EqvGen (M.stepAvoidEdge C[idx])
          (C[(idx + 1) % C.length]'(Nat.mod_lt _ hlen))
          (C[(idx + 1 + d) % C.length]'(Nat.mod_lt _ hlen)) := by
      intro d
      induction d with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ d ih =>
        intro hd
        let pos := (idx + 1 + d) % C.length
        have hpos : pos < C.length := Nat.mod_lt _ hlen
        have hpos_ne : (⟨pos, hpos⟩ : Fin C.length) ≠ ⟨idx, hidx⟩ := by
          intro heq
          have hval : pos = idx := congrArg Fin.val heq
          have hmod1 : (idx + 1 + d) % C.length = idx := hval
          have : (1 + d) % C.length = 0 := by
            by_cases hlt : idx + 1 + d < C.length
            · rw [Nat.mod_eq_of_lt hlt] at hmod1; omega
            · have h2 : idx + 1 + d < 2 * C.length := by omega
              have hsub : (idx + 1 + d) % C.length = idx + 1 + d - C.length := by
                have hsplit : idx + 1 + d = (idx + 1 + d - C.length) + C.length := by omega
                conv_lhs => rw [hsplit]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at hmod1; omega
          have hlt2 : 1 + d < C.length := by omega
          rw [Nat.mod_eq_of_lt hlt2] at this; omega
        have hne : ¬ M.SameEdge C[idx] (C[pos]'hpos) := hC.2.2.1 ⟨idx, hidx⟩ ⟨pos, hpos⟩ hpos_ne.symm
        have hstep : Relation.EqvGen (M.stepAvoidEdge C[idx]) (C[pos]'hpos)
            (C[(pos + 1) % C.length]'(Nat.mod_lt _ hlen)) :=
          Relation.EqvGen.trans _ (M.t0 (C[pos]'hpos)) _
            (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hne⟩))
            (stepAvoidEdge_of_sameVertex (hC.2.2.2 ⟨pos, hpos⟩))
        have hmod_next : (pos + 1) % C.length = (idx + 1 + (d + 1)) % C.length := by
          dsimp only [pos]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        refine Relation.EqvGen.trans _ (C[pos]'hpos) _ (ih (by omega)) ?_
        simpa only [hmod_next] using hstep
    have hfull := hwalk (C.length - 1) (by omega)
    have hmod_end : (idx + 1 + (C.length - 1)) % C.length = idx := by
      have : idx + 1 + (C.length - 1) = idx + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    simp only [hmod_end] at hfull
    intro hb
    exact hb (Relation.EqvGen.trans _ (C[(idx + 1) % C.length]'(Nat.mod_lt _ hlen)) _
      hfull.symm (stepAvoidEdge_of_sameVertex (hC.2.2.2 ⟨idx, hidx⟩).symm))

end

/-- Main induction for **Two sides of a cycle**: proved by strong induction on the number of edges,
deleting edges off `C` with distinct faces on their two sides and contracting edges off `C` with
the same face on both sides (which are bridges, so their two ends cannot both lie on `C`). -/
private theorem cycle_two_sides_aux :
    ∀ E (M : Map) (C : List (Fin M.F)),
      M.IsClosed → M.eulerChar = 2 → Nat.card (Quot M.eStep) = E → M.IsCycle C →
      Nat.card (Quot (M.faceStepOff (M.OnCycle C))) = 2 ∧
      (∀ c ∈ C, ¬ M.SameFaceSide C c (M.t2 c)) ∧
      (∀ c ∈ C, ∀ z : Fin M.F, M.SameFaceSide C z c ∨ M.SameFaceSide C z (M.t2 c)) := by
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro M C hM hχ hE hC
    by_cases hall : ∀ z : Fin M.F, M.OnCycle C z
    · -- Base case: every edge of `M` lies on `C` → `V = E = C.length`, so `F = 2`!
      have hE_eq : Nat.card (Quot M.eStep) = C.length := by
        -- Classifier `Quot M.eStep ≃ Fin C.length`:
        have hex : ∀ z : Fin M.F, ∃ i : Fin C.length, M.SameEdge C[i] z := by
          intro z
          obtain ⟨c, hc, hse⟩ := hall z
          rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, hse⟩
        choose eCls heCls using hex
        have hsurj : Function.Surjective eCls := fun i =>
          ⟨C[i], by
            by_contra hne
            exact hC.2.2.1 (eCls C[i]) i hne (heCls C[i])⟩
        have hinv : ∀ a b, M.eStep a b → eCls a = eCls b := fun a b hab => by
          by_contra hne
          exact hC.2.2.1 (eCls a) (eCls b) hne ((heCls a).trans ((Quot.sound hab).trans (heCls b).symm))
        have hconn : ∀ a b, eCls a = eCls b → Relation.EqvGen M.eStep a b := fun a b hab =>
          sameEdge_iff_eqvGen.mp ((heCls a).symm.trans (hab ▸ heCls b))
        exact card_quot_fin_eq eCls hsurj hinv hconn
      have hV_eq : Nat.card (Quot M.vStep) = C.length := by
        have hex : ∀ z : Fin M.F, ∃ i : Fin C.length, M.SameVertex C[i] z := by
          intro z
          obtain ⟨c, hc, hse⟩ := hall z
          rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
          rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
          · exact ⟨⟨i, hi⟩, M.sameVertex_refl _⟩
          · exact ⟨⟨(i + 1) % C.length, Nat.mod_lt _ hC.1⟩, (hC.2.2.2 ⟨i, hi⟩).symm⟩
          · exact ⟨⟨i, hi⟩, M.sameVertex_t2 _⟩
          · exact ⟨⟨(i + 1) % C.length, Nat.mod_lt _ hC.1⟩,
              (hC.2.2.2 ⟨i, hi⟩).symm.trans (by rw [hM.t0_t2]; exact M.sameVertex_t2 _)⟩
        choose vCls hvCls using hex
        have hsurj : Function.Surjective vCls := fun i =>
          ⟨C[i], by
            by_contra hne
            exact hC.2.1 (vCls C[i]) i hne (hvCls C[i])⟩
        have hinv : ∀ a b, M.vStep a b → vCls a = vCls b := fun a b hab => by
          by_contra hne
          exact hC.2.1 (vCls a) (vCls b) hne ((hvCls a).trans ((Quot.sound hab).trans (hvCls b).symm))
        have hconn : ∀ a b, vCls a = vCls b → Relation.EqvGen M.vStep a b := fun a b hab =>
          sameVertex_iff_eqvGen.mp ((hvCls a).symm.trans (hab ▸ hvCls b))
        exact card_quot_fin_eq vCls hsurj hinv hconn
      have hF2 : Nat.card (Quot M.fStep) = 2 := by
        unfold eulerChar at hχ; rw [hV_eq, hE_eq] at hχ; omega
      -- Since `∀ z, OnCycle C z`, `faceStepOff (OnCycle C)` is equivalent to `fStep`!
      have hside_iff : ∀ a b, M.SameFaceSide C a b ↔ M.SameFace a b := by
        intro a b
        rw [SameFaceSide, sameFace_iff_eqvGen]
        constructor
        · intro h; exact h.mono fun u v huv => by
            rcases huv with hf | ⟨_, hnot⟩
            · exact hf
            · exact absurd (hall u) hnot
        · intro h; exact h.mono fun u v huv => Or.inl huv
      have hcard : Nat.card (Quot (M.faceStepOff (M.OnCycle C))) = 2 := by
        rw [← hF2]
        exact card_quot_eq_of_cls (Quot.mk M.fStep) Quot.exists_rep
          (fun a b hab => (hside_iff a b).mp (Relation.EqvGen.rel _ _ hab))
          (fun a b hab => (hside_iff a b).mpr hab)
      have hsep : ∀ c ∈ C, ¬ M.SameFaceSide C c (M.t2 c) := by
        intro c hc hside
        have hsf : M.SameFace c (M.t2 c) := (hside_iff c (M.t2 c)).mp hside
        exact cycle_not_isBridge hC hc (sameFace_t2_imp_isBridge hM hχ c hsf)
      have hcov : ∀ c ∈ C, ∀ z : Fin M.F, M.SameFaceSide C z c ∨ M.SameFaceSide C z (M.t2 c) := by
        intro c hc z
        rw [hside_iff, hside_iff]
        -- Only 2 faces total, and `f(c) ≠ f(t2 c)`.
        have hne : Quot.mk M.fStep c ≠ Quot.mk M.fStep (M.t2 c) := fun h => hsep c hc ((hside_iff _ _).mpr h)
        let f : Fin 2 → Quot M.fStep := fun k => if k.1 = 0 then Quot.mk M.fStep c else Quot.mk M.fStep (M.t2 c)
        have hf_inj : Function.Injective f := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab hne
          · exact absurd hab.symm hne
          · rfl
        have hf_surj : Function.Surjective f :=
          surjective_of_injective_of_nat_card_eq hf_inj (by rw [Nat.card_fin, hF2])
        obtain ⟨k, hk⟩ := hf_surj (Quot.mk M.fStep z)
        fin_cases k
        · exact Or.inl hk.symm
        · exact Or.inr hk.symm
      exact ⟨hcard, hsep, hcov⟩
    · -- Inductive step: there is an edge `x` NOT on `C`!
      push Not at hall
      obtain ⟨x, hx⟩ := hall
      have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by
        have hne : Quot.mk M.eStep x ≠ Quot.mk M.eStep (C[0]'hC.1) := fun h =>
          hx ⟨C[0]'hC.1, List.getElem_mem hC.1, h.symm⟩
        have hsub : ¬ Subsingleton (Quot M.eStep) := fun hs => hne (Subsingleton.elim _ _)
        have hle1 : ¬ Nat.card (Quot M.eStep) ≤ 1 := fun h => hsub (Finite.card_le_one_iff_subsingleton.mp h)
        omega
      by_cases hsf : M.SameFace x (M.t2 x)
      · -- Subcase A: `M.SameFace x (M.t2 x)` → `x` is a bridge → CONTRACT `x`!
        have hb : M.IsBridge x := sameFace_t2_imp_isBridge hM hχ x hsf
        have hnl : ¬ M.SameVertex x (M.t0 x) := fun hsv => hb (stepAvoidEdge_of_sameVertex hsv)
        obtain ⟨hM'_closed, _, hV'_iff, _, hχ', _⟩ := contractEdge_of_nonLoop hM x hE2 hnl
        have hE' := card_eStep_contractEdge hM x hE2
        let M' := M.contractEdge x
        let e := M.contractEdgeEquiv x
        -- Transport `C` to `C'` in `M'`:
        have hC_R : ∀ c ∈ C, ¬ M.SameEdge x c := fun c hc hs => hx ⟨c, hc, hs.symm⟩
        let C' : List (Fin M'.F) := C.attach.map fun ⟨c, hc⟩ => e.symm ⟨c, hC_R c hc⟩
        have hC'_len : C'.length = C.length := by simp [C']
        have hC'_get : ∀ (i : ℕ) (hi : i < C'.length),
            ((M.contractEdgeEquiv x) (C'[i]'hi)).1 = C[i]'(hC'_len ▸ hi) := by
          intro i hi
          simp only [C', List.getElem_map, List.getElem_attach, e, Equiv.apply_symm_apply]
        -- Key: `x` and `M.t0 x` cannot BOTH lie on `C` (since `x` is a bridge and `C` avoids `x`)!
        have hnot_both_on_C : ¬ (∃ i : Fin C.length, M.SameVertex x C[i]) ∨
            ¬ (∃ j : Fin C.length, M.SameVertex (M.t0 x) C[j]) := by
          by_contra hboth
          push Not at hboth
          obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hboth
          have hpath := cycle_vertices_connected_avoiding hC hx i j
          exact hb (Relation.EqvGen.trans _ C[i] _ (stepAvoidEdge_of_sameVertex hi)
            (Relation.EqvGen.trans _ C[j] _ hpath (stepAvoidEdge_of_sameVertex hj.symm)))
        have hC'_cyc : M'.IsCycle C' := by
          refine ⟨by rw [hC'_len]; exact hC.1, ?_, ?_, ?_⟩
          · intro i j hij hsv
            have hi' : i.1 < C.length := hC'_len ▸ i.2
            have hj' : j.1 < C.length := hC'_len ▸ j.2
            have hij' : (⟨i.1, hi'⟩ : Fin C.length) ≠ ⟨j.1, hj'⟩ :=
              fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
            rw [hV'_iff, Fin.getElem_fin, Fin.getElem_fin, hC'_get i.1 i.2, hC'_get j.1 j.2] at hsv
            rcases hsv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hC.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij' h
            · rcases hnot_both_on_C with hn1 | hn2
              · exact hn1 ⟨⟨i.1, hi'⟩, h1⟩
              · exact hn2 ⟨⟨j.1, hj'⟩, h2⟩
            · rcases hnot_both_on_C with hn1 | hn2
              · exact hn1 ⟨⟨j.1, hj'⟩, h2⟩
              · exact hn2 ⟨⟨i.1, hi'⟩, h1⟩
          · intro i j hij hse
            have hi' : i.1 < C.length := hC'_len ▸ i.2
            have hj' : j.1 < C.length := hC'_len ▸ j.2
            have hij' : (⟨i.1, hi'⟩ : Fin C.length) ≠ ⟨j.1, hj'⟩ :=
              fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
            rw [contractEdge_sameEdge_iff hM x, Fin.getElem_fin, Fin.getElem_fin,
              hC'_get i.1 i.2, hC'_get j.1 j.2] at hse
            exact hC.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij' hse
          · intro i
            have hi' : i.1 < C.length := hC'_len ▸ i.2
            rw [hV'_iff, contractEdgeEquiv_t0, Fin.getElem_fin,
              hC'_get i.1 i.2, hC'_get ((i.1 + 1) % C'.length) (Nat.mod_lt _ (Fin.pos i))]
            left
            simpa only [hC'_len, Fin.getElem_fin] using hC.2.2.2 ⟨i.1, hi'⟩
        -- Apply IH to `(M', C')`!
        obtain ⟨hcard', hsep', hcov'⟩ := ih (E - 1) (by omega) M' C' hM'_closed
          (by dsimp only [M']; omega) (by dsimp only [M']; omega) hC'_cyc
        -- Relate `OnCycle C'` and `SameFaceSide C'` to `OnCycle C` and `SameFaceSide C`!
        have hon_iff : ∀ z : Fin M'.F, M'.OnCycle C' z ↔ M.OnCycle C (e z).1 := by
          intro z
          constructor
          · rintro ⟨c', hc', hse⟩
            rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
            rw [contractEdge_sameEdge_iff hM x, hC'_get i hi] at hse
            exact ⟨C[i]'(hC'_len ▸ hi), List.getElem_mem _, hse⟩
          · rintro ⟨c, hc, hse⟩
            rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
            have hi' : i < C'.length := hC'_len.symm ▸ hi
            refine ⟨C'[i]'hi', List.getElem_mem hi', ?_⟩
            rw [contractEdge_sameEdge_iff hM x, hC'_get i hi']
            exact hse
        have hside_iff : ∀ a b : Fin M'.F, M'.SameFaceSide C' a b ↔ M.SameFaceSide C (e a).1 (e b).1 := by
          intro a b
          constructor
          · intro h
            exact eqvGen_map_eqvGen (fun z => (e z).1) (fun u v huv => by
              rcases huv with hf | ⟨rfl, hnot⟩
              · have hsf_uv : M.SameFace (e u).1 (e v).1 := (contractEdge_sameFace_iff hM x u v).mp (Quot.sound hf)
                exact (sameFace_iff_eqvGen.mp hsf_uv).mono fun _ _ hr => Or.inl hr
              · rw [contractEdgeEquiv_t2]
                exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_iff u).mpr h)⟩)) h
          · intro h
            -- Map `Fin M.F → Fin M'.F` sending every flag of `e_x` to some flag `r₀` in `f(x) ∩ R`!
            -- Since `2 ≤ E`, `M'.F > 0`; pick `r₀` in `f(x) ∩ R` using `card_fStep_contractEdge`!
            have hex_f : ∃ r₀ : Fin M'.F, M.SameFace x (e r₀).1 := by
              have hF' : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) :=
                (contractEdge_of_nonLoop hM x hE2 hnl).2.2.2.1
              let cls : Fin M'.F → Quot M.fStep := fun z => Quot.mk M.fStep (e z).1
              have hinv : ∀ u v, M'.fStep u v → cls u = cls v := fun u v huv =>
                (contractEdge_sameFace_iff hM x u v).mp (Quot.sound huv)
              have hconn : ∀ u v, cls u = cls v → Relation.EqvGen M'.fStep u v := fun u v hab =>
                sameFace_iff_eqvGen.mp ((contractEdge_sameFace_iff hM x u v).mpr hab)
              let f : Quot M'.fStep → Quot M.fStep := Quot.lift cls hinv
              have hf_inj : Function.Injective f := fun q₁ q₂ hq => by
                induction q₁ using Quot.ind with
                | _ u => induction q₂ using Quot.ind with | _ v => exact Quot.eqvGen_sound (hconn u v hq)
              obtain ⟨q, hq⟩ := (surjective_of_injective_of_nat_card_eq hf_inj hF') (Quot.mk M.fStep x)
              obtain ⟨r₀, rfl⟩ := Quot.exists_rep q
              exact ⟨r₀, hq.symm⟩
            obtain ⟨r₀, hr₀⟩ := hex_f
            classical
            let g : Fin M.F → Fin M'.F := fun w =>
              if hw : M.SameEdge x w then r₀ else e.symm ⟨w, hw⟩
            have hg_R : ∀ z : Fin M'.F, g (e z).1 = z := fun z => by
              simp only [g, (e z).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            have hg_sameF : ∀ w : Fin M.F, M.SameFace w (e (g w)).1 := by
              intro w
              by_cases hw : M.SameEdge x w
              · simp only [g, hw, ↓reduceDIte]
                rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
                · rw [hw']; exact hr₀
                · rw [hw']; exact (M.sameFace_t0 x).symm.trans hr₀
                · rw [hw']; exact hsf.symm.trans hr₀
                · rw [hw']; exact (M.sameFace_t0 (M.t2 x)).symm.trans (hsf.symm.trans hr₀)
              · simp only [g, hw, ↓reduceDIte, Equiv.apply_symm_apply]; exact M.sameFace_refl w
            rw [← hg_R a, ← hg_R b]
            exact eqvGen_map_eqvGen g (fun u v huv => by
              rcases huv with hf | ⟨rfl, hnot⟩
              · have hsf' : M'.SameFace (g u) (g v) :=
                  (contractEdge_sameFace_iff hM x (g u) (g v)).mpr
                    ((hg_sameF u).symm.trans ((Quot.sound hf).trans (hg_sameF v)))
                exact (sameFace_iff_eqvGen.mp hsf').mono fun _ _ hr => Or.inl hr
              · by_cases hu : M.SameEdge x u
                · have hu2 : M.SameEdge x (M.t2 u) := hu.trans (M.sameEdge_t2 u)
                  simp only [g, hu, hu2, ↓reduceDIte]; exact Relation.EqvGen.refl _
                · have hu2 : ¬ M.SameEdge x (M.t2 u) := fun hs => hu (hs.trans (M.sameEdge_t2 u).symm)
                  simp only [g, hu, hu2, ↓reduceDIte]
                  have hEq : M'.t2 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t2 u, hu2⟩ := by
                    apply e.injective; apply Subtype.ext; rw [contractEdgeEquiv_t2]; simp [e]
                  have hnot' : ¬ M'.OnCycle C' (e.symm ⟨u, hu⟩) := fun hon => by
                    rw [hon_iff] at hon; simp only [e, Equiv.apply_symm_apply] at hon; exact hnot hon
                  exact Relation.EqvGen.rel _ _ (Or.inr ⟨hEq.symm, hnot'⟩)) h
        -- Lift the 3 conclusions from `(M', C')` back to `(M, C)`!
        have hex_side : ∀ z : Fin M.F, ∃ z' : Fin M'.F, M.SameFaceSide C z (e z').1 := by
          intro z
          by_cases hz : M.SameEdge x z
          · have hF' : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) :=
              (contractEdge_of_nonLoop hM x hE2 hnl).2.2.2.1
            let cls : Fin M'.F → Quot M.fStep := fun w => Quot.mk M.fStep (e w).1
            have hinv : ∀ u v, M'.fStep u v → cls u = cls v := fun u v huv =>
              (contractEdge_sameFace_iff hM x u v).mp (Quot.sound huv)
            have hconn : ∀ u v, cls u = cls v → Relation.EqvGen M'.fStep u v := fun u v hab =>
              sameFace_iff_eqvGen.mp ((contractEdge_sameFace_iff hM x u v).mpr hab)
            let f : Quot M'.fStep → Quot M.fStep := Quot.lift cls hinv
            have hf_inj : Function.Injective f := fun q₁ q₂ hq => by
              induction q₁ using Quot.ind with
              | _ u => induction q₂ using Quot.ind with | _ v => exact Quot.eqvGen_sound (hconn u v hq)
            obtain ⟨q, hq⟩ := (surjective_of_injective_of_nat_card_eq hf_inj hF') (Quot.mk M.fStep z)
            obtain ⟨r₀, rfl⟩ := Quot.exists_rep q
            exact ⟨r₀, (sameFace_iff_eqvGen.mp hq.symm).mono fun _ _ hr => Or.inl hr⟩
          · exact ⟨e.symm ⟨z, hz⟩, by simp only [e, Equiv.apply_symm_apply]; exact Relation.EqvGen.refl _⟩
        have hcard : Nat.card (Quot (M.faceStepOff (M.OnCycle C))) = 2 := by
          rw [← hcard']
          let cls : Fin M'.F → Quot (M.faceStepOff (M.OnCycle C)) := fun z => Quot.mk _ (e z).1
          have hsurj : Function.Surjective cls := by
            intro q; obtain ⟨w, rfl⟩ := Quot.exists_rep q
            obtain ⟨r, hr⟩ := hex_side w
            exact ⟨r, Quot.eqvGen_sound hr.symm⟩
          have hinv : ∀ u v, M'.faceStepOff (M'.OnCycle C') u v → cls u = cls v := fun u v huv =>
            Quot.eqvGen_sound ((hside_iff u v).mp (Relation.EqvGen.rel _ _ huv))
          have hconn : ∀ u v, cls u = cls v → M'.SameFaceSide C' u v := fun u v huv =>
            (hside_iff u v).mpr (Quot.eqvGen_exact huv)
          exact (card_quot_eq_of_cls cls hsurj hinv hconn).symm
        have hsep : ∀ c ∈ C, ¬ M.SameFaceSide C c (M.t2 c) := by
          intro c hc hside
          rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
          have hi' : i < C'.length := hC'_len.symm ▸ hi
          apply hsep' (C'[i]'hi') (List.getElem_mem hi')
          rw [hside_iff, show (e (M'.t2 (C'[i]'hi'))).1 = M.t2 ((e (C'[i]'hi')).1) from contractEdgeEquiv_t2 M x _,
            show (e (C'[i]'hi')).1 = C[i] from hC'_get i hi']
          exact hside
        have hcov : ∀ c ∈ C, ∀ z : Fin M.F, M.SameFaceSide C z c ∨ M.SameFaceSide C z (M.t2 c) := by
          intro c hc z
          rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
          have hi' : i < C'.length := hC'_len.symm ▸ hi
          obtain ⟨z', hz'⟩ := hex_side z
          rcases hcov' (C'[i]'hi') (List.getElem_mem hi') z' with h1 | h2
          · left
            rw [hside_iff, show (e (C'[i]'hi')).1 = C[i] from hC'_get i hi'] at h1
            exact Relation.EqvGen.trans _ (e z').1 _ hz' h1
          · right
            rw [hside_iff, show (e (M'.t2 (C'[i]'hi'))).1 = M.t2 ((e (C'[i]'hi')).1) from contractEdgeEquiv_t2 M x _,
              show (e (C'[i]'hi')).1 = C[i] from hC'_get i hi'] at h2
            exact Relation.EqvGen.trans _ (e z').1 _ hz' h2
        exact ⟨hcard, hsep, hcov⟩
      · -- Subcase B: `¬ M.SameFace x (M.t2 x)` → DELETE `x`!
        obtain ⟨hM'_closed, _, hF'_iff, _, hχ', _⟩ := deleteEdge_of_not_sameFace hM x hE2 hsf
        have hE' := card_eStep_deleteEdge hM x hE2
        let M' := M.deleteEdge x
        let e := M.deleteEdgeEquiv x
        have hC_R : ∀ c ∈ C, ¬ M.SameEdge x c := fun c hc hs => hx ⟨c, hc, hs.symm⟩
        let C' : List (Fin M'.F) := C.attach.map fun ⟨c, hc⟩ => e.symm ⟨c, hC_R c hc⟩
        have hC'_len : C'.length = C.length := by simp [C']
        have hC'_get : ∀ (i : ℕ) (hi : i < C'.length),
            ((M.deleteEdgeEquiv x) (C'[i]'hi)).1 = C[i]'(hC'_len ▸ hi) := by
          intro i hi
          simp only [C', List.getElem_map, List.getElem_attach, e, Equiv.apply_symm_apply]
        have hC'_cyc : M'.IsCycle C' := by
          refine ⟨by rw [hC'_len]; exact hC.1, ?_, ?_, ?_⟩
          · intro i j hij hsv
            have hi' : i.1 < C.length := hC'_len ▸ i.2
            have hj' : j.1 < C.length := hC'_len ▸ j.2
            have hij' : (⟨i.1, hi'⟩ : Fin C.length) ≠ ⟨j.1, hj'⟩ :=
              fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
            rw [deleteEdge_sameVertex_iff hM x, Fin.getElem_fin, Fin.getElem_fin,
              hC'_get i.1 i.2, hC'_get j.1 j.2] at hsv
            exact hC.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij' hsv
          · intro i j hij hse
            have hi' : i.1 < C.length := hC'_len ▸ i.2
            have hj' : j.1 < C.length := hC'_len ▸ j.2
            have hij' : (⟨i.1, hi'⟩ : Fin C.length) ≠ ⟨j.1, hj'⟩ :=
              fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
            rw [deleteEdge_sameEdge_iff hM x, Fin.getElem_fin, Fin.getElem_fin,
              hC'_get i.1 i.2, hC'_get j.1 j.2] at hse
            exact hC.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij' hse
          · intro i
            have hi' : i.1 < C.length := hC'_len ▸ i.2
            rw [deleteEdge_sameVertex_iff hM x, deleteEdgeEquiv_t0, Fin.getElem_fin,
              hC'_get i.1 i.2, hC'_get ((i.1 + 1) % C'.length) (Nat.mod_lt _ (Fin.pos i))]
            simpa only [hC'_len, Fin.getElem_fin] using hC.2.2.2 ⟨i.1, hi'⟩
        obtain ⟨hcard', hsep', hcov'⟩ := ih (E - 1) (by omega) M' C' hM'_closed
          (by dsimp only [M']; omega) (by dsimp only [M']; omega) hC'_cyc
        have hon_iff : ∀ z : Fin M'.F, M'.OnCycle C' z ↔ M.OnCycle C (e z).1 := by
          intro z
          constructor
          · rintro ⟨c', hc', hse⟩
            rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
            rw [deleteEdge_sameEdge_iff hM x, hC'_get i hi] at hse
            exact ⟨C[i]'(hC'_len ▸ hi), List.getElem_mem _, hse⟩
          · rintro ⟨c, hc, hse⟩
            rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
            have hi' : i < C'.length := hC'_len.symm ▸ hi
            refine ⟨C'[i]'hi', List.getElem_mem hi', ?_⟩
            rw [deleteEdge_sameEdge_iff hM x, hC'_get i hi']
            exact hse
        -- Note `x` and `M.t2 x` are ALREADY in the same `M.faceStepOff (M.OnCycle C)`-class since `¬ OnCycle C x`!
        have hx_t2_side : M.SameFaceSide C x (M.t2 x) :=
          Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hx⟩)
        -- Find a flag `r₀` in `M'` that lies in `f(x) ∪ f(t2 x)`!
        have hex_r0 : ∃ r₀ : Fin M'.F, M.SameFace x (e r₀).1 ∨ M.SameFace (M.t2 x) (e r₀).1 := by
          -- At least one of `f(x)` and `f(t2 x)` is not a monogon (since `2 ≤ E`).
          by_cases h1 : M.t1 x = M.t0 x
          · have h2 : ¬ M.SameEdge x (M.t1 (M.t2 x)) := by
              have hdual_np := not_both_pendant (M := M.dual) (dual_isClosed_iff.mpr hM) x
                (by
                  have ha := M.F_eq_four_mul_edges hM
                  have hb := M.dual.F_eq_four_mul_edges (dual_isClosed_iff.mpr hM)
                  change M.F = 4 * Nat.card (Quot M.dual.eStep) at hb; omega) h1
              change M.t1 (M.t2 x) ≠ M.t2 (M.t0 x) at hdual_np
              rw [← hM.t0_t2] at hdual_np
              intro hs; rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
              · exact hsf ((M.sameFace_t1 (M.t2 x)).trans (by rw [h])).symm
              · exact hsf ((M.sameFace_t0 x).trans ((M.sameFace_t1 (M.t2 x)).trans (by rw [h])).symm)
              · exact hM.t1_ne (M.t2 x) h
              · exact hdual_np h
            exact ⟨e.symm ⟨M.t1 (M.t2 x), h2⟩, Or.inr (by simp only [e, Equiv.apply_symm_apply]; exact M.sameFace_t1 _)⟩
          · have h0 : ¬ M.SameEdge x (M.t1 x) := by
              intro hs; rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
              · exact hM.t1_ne x h
              · exact h1 h
              · exact hsf (by rw [← h]; exact M.sameFace_t1 x)
              · exact hsf ((by rw [← h]; exact M.sameFace_t1 x : M.SameFace x (M.t0 (M.t2 x))).trans (M.sameFace_t0 _).symm)
            exact ⟨e.symm ⟨M.t1 x, h0⟩, Or.inl (by simp only [e, Equiv.apply_symm_apply]; exact M.sameFace_t1 x)⟩
        obtain ⟨r₀, hr₀⟩ := hex_r0
        have hside_iff : ∀ a b : Fin M'.F, M'.SameFaceSide C' a b ↔ M.SameFaceSide C (e a).1 (e b).1 := by
          intro a b
          constructor
          · intro h
            exact eqvGen_map_eqvGen (fun z => (e z).1) (fun u v huv => by
              rcases huv with hf | ⟨rfl, hnot⟩
              · rcases (hF'_iff u v).mp (Quot.sound hf) with hsf' | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact (sameFace_iff_eqvGen.mp hsf').mono fun _ _ hr => Or.inl hr
                · exact Relation.EqvGen.trans _ x _
                    ((sameFace_iff_eqvGen.mp h1.symm).mono fun _ _ hr => Or.inl hr)
                    (Relation.EqvGen.trans _ (M.t2 x) _ hx_t2_side
                      ((sameFace_iff_eqvGen.mp h2).mono fun _ _ hr => Or.inl hr))
                · exact Relation.EqvGen.trans _ (M.t2 x) _
                    ((sameFace_iff_eqvGen.mp h1.symm).mono fun _ _ hr => Or.inl hr)
                    (Relation.EqvGen.trans _ x _ hx_t2_side.symm
                      ((sameFace_iff_eqvGen.mp h2).mono fun _ _ hr => Or.inl hr))
              · rw [deleteEdgeEquiv_t2]
                exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_iff u).mpr h)⟩)) h
          · intro h
            classical
            let g : Fin M.F → Fin M'.F := fun w =>
              if hw : M.SameEdge x w then r₀ else e.symm ⟨w, hw⟩
            have hg_R : ∀ z : Fin M'.F, g (e z).1 = z := fun z => by
              simp only [g, (e z).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            have hg_f_rel : ∀ u v : Fin M.F, M.SameFace u v → M'.SameFace (g u) (g v) := by
              intro u v huv
              rw [hF'_iff]
              by_cases hu : M.SameEdge x u <;> by_cases hv : M.SameEdge x v
              · simp only [g, hu, hv, ↓reduceDIte]; exact Or.inl (M.sameFace_refl _)
              · simp only [g, hu, hv, ↓reduceDIte]
                have hv' : ((M.deleteEdgeEquiv x) (e.symm ⟨v, hv⟩)).1 = v := by simp [e]
                rw [hv']
                have hfv : M.SameFace x v ∨ M.SameFace (M.t2 x) v := by
                  rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
                  · exact Or.inl (hu' ▸ huv)
                  · exact Or.inl ((M.sameFace_t0 x).trans (hu' ▸ huv))
                  · exact Or.inr (hu' ▸ huv)
                  · exact Or.inr ((M.sameFace_t0 (M.t2 x)).trans (hu' ▸ huv))
                rcases hr₀ with hr1 | hr2 <;> rcases hfv with hv1 | hv2
                · exact Or.inl (hr1.symm.trans hv1)
                · exact Or.inr (Or.inl ⟨hr1, hv2⟩)
                · exact Or.inr (Or.inr ⟨hr2, hv1⟩)
                · exact Or.inl (hr2.symm.trans hv2)
              · simp only [g, hu, hv, ↓reduceDIte]
                have hu' : ((M.deleteEdgeEquiv x) (e.symm ⟨u, hu⟩)).1 = u := by simp [e]
                rw [hu']
                have hfu : M.SameFace x u ∨ M.SameFace (M.t2 x) u := by
                  rcases (M.sameEdge_iff hM).mp hv with hv' | hv' | hv' | hv'
                  · exact Or.inl ((hv' ▸ huv).symm)
                  · exact Or.inl ((M.sameFace_t0 x).trans (hv' ▸ huv).symm)
                  · exact Or.inr ((hv' ▸ huv).symm)
                  · exact Or.inr ((M.sameFace_t0 (M.t2 x)).trans (hv' ▸ huv).symm)
                rcases hr₀ with hr1 | hr2 <;> rcases hfu with hu1 | hu2
                · exact Or.inl (hu1.symm.trans hr1)
                · exact Or.inr (Or.inr ⟨hu2, hr1⟩)
                · exact Or.inr (Or.inl ⟨hu1, hr2⟩)
                · exact Or.inl (hu2.symm.trans hr2)
              · simp only [g, hu, hv, ↓reduceDIte]
                have hu' : ((M.deleteEdgeEquiv x) (e.symm ⟨u, hu⟩)).1 = u := by simp [e]
                have hv' : ((M.deleteEdgeEquiv x) (e.symm ⟨v, hv⟩)).1 = v := by simp [e]
                rw [hu', hv']; exact Or.inl huv
            rw [← hg_R a, ← hg_R b]
            exact eqvGen_map_eqvGen g (fun u v huv => by
              rcases huv with hf | ⟨rfl, hnot⟩
              · exact (sameFace_iff_eqvGen.mp (hg_f_rel u v (Quot.sound hf))).mono fun _ _ hr => Or.inl hr
              · by_cases hu : M.SameEdge x u
                · have hu2 : M.SameEdge x (M.t2 u) := hu.trans (M.sameEdge_t2 u)
                  simp only [g, hu, hu2, ↓reduceDIte]; exact Relation.EqvGen.refl _
                · have hu2 : ¬ M.SameEdge x (M.t2 u) := fun hs => hu (hs.trans (M.sameEdge_t2 u).symm)
                  simp only [g, hu, hu2, ↓reduceDIte]
                  have hEq : M'.t2 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t2 u, hu2⟩ := by
                    apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t2]; simp [e]
                  have hnot' : ¬ M'.OnCycle C' (e.symm ⟨u, hu⟩) := fun hon => by
                    rw [hon_iff] at hon; simp only [e, Equiv.apply_symm_apply] at hon; exact hnot hon
                  exact Relation.EqvGen.rel _ _ (Or.inr ⟨hEq.symm, hnot'⟩)) h
        have hex_side : ∀ z : Fin M.F, ∃ z' : Fin M'.F, M.SameFaceSide C z (e z').1 := by
          intro z
          by_cases hz : M.SameEdge x z
          · refine ⟨r₀, ?_⟩
            have hz_x : M.SameFaceSide C z x := by
              rcases (M.sameEdge_iff hM).mp hz with hz' | hz' | hz' | hz'
              · rw [hz']; exact Relation.EqvGen.refl _
              · rw [hz']; exact (sameFace_iff_eqvGen.mp (M.sameFace_t0 x).symm).mono fun _ _ hr => Or.inl hr
              · rw [hz']; exact hx_t2_side.symm
              · rw [hz']
                exact Relation.EqvGen.trans _ (M.t2 x) _
                  ((sameFace_iff_eqvGen.mp (M.sameFace_t0 (M.t2 x)).symm).mono fun _ _ hr => Or.inl hr)
                  hx_t2_side.symm
            rcases hr₀ with hr1 | hr2
            · exact Relation.EqvGen.trans _ x _ hz_x
                ((sameFace_iff_eqvGen.mp hr1).mono fun _ _ hr => Or.inl hr)
            · exact Relation.EqvGen.trans _ x _ hz_x
                (Relation.EqvGen.trans _ (M.t2 x) _ hx_t2_side
                  ((sameFace_iff_eqvGen.mp hr2).mono fun _ _ hr => Or.inl hr))
          · exact ⟨e.symm ⟨z, hz⟩, by simp only [e, Equiv.apply_symm_apply]; exact Relation.EqvGen.refl _⟩
        have hcard : Nat.card (Quot (M.faceStepOff (M.OnCycle C))) = 2 := by
          rw [← hcard']
          let cls : Fin M'.F → Quot (M.faceStepOff (M.OnCycle C)) := fun z => Quot.mk _ (e z).1
          have hsurj : Function.Surjective cls := by
            intro q; obtain ⟨w, rfl⟩ := Quot.exists_rep q
            obtain ⟨r, hr⟩ := hex_side w
            exact ⟨r, Quot.eqvGen_sound hr.symm⟩
          have hinv : ∀ u v, M'.faceStepOff (M'.OnCycle C') u v → cls u = cls v := fun u v huv =>
            Quot.eqvGen_sound ((hside_iff u v).mp (Relation.EqvGen.rel _ _ huv))
          have hconn : ∀ u v, cls u = cls v → M'.SameFaceSide C' u v := fun u v huv =>
            (hside_iff u v).mpr (Quot.eqvGen_exact huv)
          exact (card_quot_eq_of_cls cls hsurj hinv hconn).symm
        have hsep : ∀ c ∈ C, ¬ M.SameFaceSide C c (M.t2 c) := by
          intro c hc hside
          rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
          have hi' : i < C'.length := hC'_len.symm ▸ hi
          apply hsep' (C'[i]'hi') (List.getElem_mem hi')
          rw [hside_iff, show (e (M'.t2 (C'[i]'hi'))).1 = M.t2 ((e (C'[i]'hi')).1) from deleteEdgeEquiv_t2 M x _,
            show (e (C'[i]'hi')).1 = C[i] from hC'_get i hi']
          exact hside
        have hcov : ∀ c ∈ C, ∀ z : Fin M.F, M.SameFaceSide C z c ∨ M.SameFaceSide C z (M.t2 c) := by
          intro c hc z
          rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
          have hi' : i < C'.length := hC'_len.symm ▸ hi
          obtain ⟨z', hz'⟩ := hex_side z
          rcases hcov' (C'[i]'hi') (List.getElem_mem hi') z' with h1 | h2
          · left
            rw [hside_iff, show (e (C'[i]'hi')).1 = C[i] from hC'_get i hi'] at h1
            exact Relation.EqvGen.trans _ (e z').1 _ hz' h1
          · right
            rw [hside_iff, show (e (M'.t2 (C'[i]'hi'))).1 = M.t2 ((e (C'[i]'hi')).1) from deleteEdgeEquiv_t2 M x _,
              show (e (C'[i]'hi')).1 = C[i] from hC'_get i hi'] at h2
            exact Relation.EqvGen.trans _ (e z').1 _ hz' h2
        exact ⟨hcard, hsep, hcov⟩

public section

/-- **Two sides of a cycle**: in a closed map `M` with `M.eulerChar = 2` (the sphere), every cycle
`C` splits the faces into exactly two `faceStepOff`-classes, with the two sides `c` and `M.t2 c` of
each edge `c ∈ C` in different classes. -/
theorem cycle_two_sides {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) :
    Nat.card (Quot (M.faceStepOff (M.OnCycle C))) = 2 ∧
    (∀ c ∈ C, ¬ M.SameFaceSide C c (M.t2 c)) ∧
    (∀ c ∈ C, ∀ z : Fin M.F, M.SameFaceSide C z c ∨ M.SameFaceSide C z (M.t2 c)) :=
  cycle_two_sides_aux (Nat.card (Quot M.eStep)) M C hM hχ rfl hC

/-- For any vertex not on a cycle `C`, every edge incident to that vertex lies off `C`, so all
flags at that vertex lie in the same `SameFaceSide C`-class. -/
theorem sameFaceSide_of_sameVertex_not_on_cycle {M : Map} (hM : M.IsClosed)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {a b : Fin M.F}
    (ha : ∀ c ∈ C, ¬ M.SameVertex c a) (hab : M.SameVertex a b) :
    M.SameFaceSide C a b := by
  have hnot_on : ∀ z : Fin M.F, M.SameVertex a z → ¬ M.OnCycle C z := by
    rintro z haz ⟨c, hc, hse⟩
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
    · exact ha C[i] (List.getElem_mem hi) haz.symm
    · exact ha (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1)) (List.getElem_mem _)
        ((hC.2.2.2 ⟨i, hi⟩).symm.trans haz.symm)
    · exact ha C[i] (List.getElem_mem hi) ((M.sameVertex_t2 _).trans haz.symm)
    · have ht02 : M.SameVertex (M.t0 C[i]) (M.t0 (M.t2 C[i])) := by
        rw [hM.t0_t2]; exact M.sameVertex_t2 _
      exact ha (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1)) (List.getElem_mem _)
        ((hC.2.2.2 ⟨i, hi⟩).symm.trans (ht02.trans haz.symm))
  -- Induct on `Relation.EqvGen M.vStep a b`: every `t1` is `fStep` and every `t2` is off `C`!
  have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.vStep u v → M.SameVertex a u → M.SameFaceSide C u v := by
    intro u v hw
    induction hw with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm c d hcd ih => intro hd; exact (ih (hd.trans (Quot.eqvGen_sound hcd).symm)).symm
    | trans c d g hcd _ ih1 ih2 =>
      intro hc
      exact Relation.EqvGen.trans _ _ _ (ih1 hc) (ih2 (hc.trans (Quot.eqvGen_sound hcd)))
    | rel c d hcd =>
      intro hc
      rcases hcd with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on c hc⟩)
  exact hwalk a b (sameVertex_iff_eqvGen.mp hab) (M.sameVertex_refl a)

/-- **Vertex separation by a cycle**: any walk in `M.graph` whose vertices all avoid the vertices
of `C` stays in the same `SameFaceSide C`-class. -/
theorem sameFaceSide_of_walk_avoiding_cycle {M : Map} (hM : M.IsClosed)
    {C : List (Fin M.F)} (hC : M.IsCycle C)
    {u v : Quot M.vStep} (w : M.graph.Walk u v)
    (havoid : ∀ x ∈ w.support, ∀ c ∈ C, Quot.mk M.vStep c ≠ x)
    {fu fv : Fin M.F} (hfu : Quot.mk M.vStep fu = u) (hfv : Quot.mk M.vStep fv = v) :
    M.SameFaceSide C fu fv := by
  induction w generalizing fu with
  | nil =>
    exact sameFaceSide_of_sameVertex_not_on_cycle hM hC
      (fun c hc h => havoid _ (SimpleGraph.Walk.start_mem_support _) c hc (h.trans hfu))
      (hfu.trans hfv.symm)
  | @cons a b c hab rest ih =>
    obtain ⟨_, z, hz1, hz2⟩ := (hM.graph_adj_iff).mp hab
    have ha_av : ∀ c' ∈ C, ¬ M.SameVertex c' fu := fun c' hc' h =>
      havoid a (SimpleGraph.Walk.start_mem_support _) c' hc' (h.trans hfu)
    have h1 : M.SameFaceSide C fu z :=
      sameFaceSide_of_sameVertex_not_on_cycle hM hC ha_av (hfu.trans hz1.symm)
    have h2 : M.SameFaceSide C z (M.t0 z) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    have h3 : M.SameFaceSide C (M.t0 z) fv :=
      ih (fun x hx => havoid x (List.mem_cons_of_mem a hx)) hz2 hfv
    exact Relation.EqvGen.trans _ z _ h1 (Relation.EqvGen.trans _ (M.t0 z) _ h2 h3)

end

end Map

end MinorDecomp
