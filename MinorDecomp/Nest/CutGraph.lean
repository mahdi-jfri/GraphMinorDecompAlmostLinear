module

public import MinorDecomp.Nest.MapSlit
public import MinorDecomp.Nest.SurfaceWord
public import MinorDecomp.Maps.Surfaces
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import MinorDecomp.Wram.FastArithHook

/-!
# Cut-graphs on closed maps and polygonal boundary decompositions

This file builds the combinatorial cut-graph infrastructure for **Lemma 10.9**
(`lem:surface-constants`, "Cylindrical grids with prescribed pairings", Section 10):

1. **Slit counts & Euler characteristic (`slit_eulerChar`)** and **interior connectivity
   (`slit_inl_connected`)**: for any closed map `M` and edge-invariant `K : Fin M.F → Bool`
   (`hKt0`, `hKt2`) such that `S = M.slit hM K hKt0 hKt2` is closed with all `inr` flags in a single
   face:
   - `Nat.card (Quot S.eStep) = Nat.card (Quot M.eStep) + kEdgeCount M K`
   - `Nat.card (Quot S.fStep) = Nat.card (Quot M.fStep) + 1`
   - `Nat.card (Quot S.vStep) + kVertCount M K = Nat.card (Quot M.vStep) + 2 * kEdgeCount M K`
   - `S.eulerChar = M.eulerChar + (kEdgeCount M K : ℤ) - (kVertCount M K : ℤ) + 1`.
2. **`CutData M U`**: a closed map `M`, an edge-invariant cut-graph `K` whose slit `M.slit K` is a
   closed sphere map (`eulerChar = 2`), and a partition of the outer face cycle into nonempty arcs
   indexed by a paired word `U`.
3. **Initial cut-graph (`exists_initial_cutData`)**: for every closed map `M` with `M.eulerChar ≤ 1`,
   taking `K = E \ T*` for a dual spanning tree `T*` produces a `CutData M U` (with length-1 arcs).
4. **Zero-map-change moves & canonical invariants**: `CutData.rot`, `CutData.rev`,
   `CutData.rename`, `CutData.zip`, and `CutData.canonical_invariants`.
-/

namespace MinorDecomp

public section

/-! ## 1. Counting edges, faces, and vertices in `M.slit K` -/

/-- Number of edges of `M` belonging to `K`. -/
@[expose] noncomputable def kEdgeCount (M : Map) (K : Fin M.F → Bool) : ℕ :=
  Nat.card { e : Quot M.eStep // ∃ z : Fin M.F, Quot.mk M.eStep z = e ∧ K z = true }

/-- Number of vertices of `M` incident to at least one flag of `K`. -/
@[expose] noncomputable def kVertCount (M : Map) (K : Fin M.F → Bool) : ℕ :=
  Nat.card { v : Quot M.vStep // ∃ z : Fin M.F, Quot.mk M.vStep z = v ∧ K z = true }

private lemma eqvGen_cls_eq' {α β : Type*} {r : α → α → Prop} (f : α → β)
    (hf : ∀ a b, r a b → f a = f b) {a b : α} (h : Relation.EqvGen r a b) : f a = f b := by
  induction h with
  | refl _ => rfl
  | rel _ _ hab => exact hf _ _ hab
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma eqvGen_map' {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α}
    (h : Relation.EqvGen r a b) : Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ (hf _ _ hab)
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma getElem_eq_of_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma sameFace_faceStep_iter (M : Map) (x : Fin M.F) (k : ℕ) :
    M.SameFace x (M.faceStep^[k] x) := by
  induction k with
  | zero => exact M.sameFace_refl x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((M.sameFace_t0 _).trans (M.sameFace_t1 _))

private lemma sameVertex_vertexStep_iter (M : Map) (x : Fin M.F) (k : ℕ) :
    M.SameVertex x (M.vertexStep^[k] x) := by
  induction k with
  | zero => exact M.sameVertex_refl x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))

/-- One-sector vertex characterization: if `walkOut x = M.t2 x`, then the only `K`-flags at the
vertex of `x` are `x` and `M.t2 x`. -/
private lemma kFlags_one_sector {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt2 : ∀ z, K (M.t2 z) = K z) (x : { z : Fin M.F // K z = true })
    (hx : (walkOut M hM K hKt2 x).1 = M.t2 x.1) :
    ∀ z : Fin M.F, M.SameVertex x.1 z → K z = true → z = x.1 ∨ z = M.t2 x.1 := by
  intro z hsv hKz
  let k := walkOutSteps M hM K x
  have hk : 1 ≤ k := walkOutSteps_pos hM K x
  have hloop : M.vertexStep^[k] x.1 = x.1 := by
    have hk' : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hk', Function.iterate_succ_apply']
    change M.t2 (walkOut M hM K hKt2 x).1 = x.1
    rw [hx, hM.t2_t2]
  have hmul : ∀ q, M.vertexStep^[k * q] x.1 = x.1 := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hloop, ih]
  have horb : ∀ m, K (M.vertexStep^[m] x.1) = true → M.vertexStep^[m] x.1 = x.1 := by
    intro m hm
    have hmod : M.vertexStep^[m] x.1 = M.vertexStep^[m % k] x.1 := by
      have hq := Nat.div_add_mod m k
      conv_lhs => rw [← hq, Nat.add_comm, Function.iterate_add_apply, hmul]
    rw [hmod] at hm ⊢
    have hlt : m % k < k := Nat.mod_lt m hk
    by_cases h0 : m % k = 0
    · rw [h0]; rfl
    · exfalso
      have hmin := walkOutSteps_min hM K x (j := m % k) (by omega) hlt
      rw [hmin] at hm; cases hm
  rcases hM.sameVertex_iff_orbits.mp hsv with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inl (horb m hKz)
  · obtain ⟨m', hm'⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive x.1 m
    have h1 : M.t1 (M.vertexStep^[m] (M.t1 x.1)) = (M.t1 ∘ M.t2)^[m] x.1 := by
      change M.t1 ((M.t2 ∘ M.t1)^[m] (M.t1 x.1)) = (M.t1 ∘ M.t2)^[m] x.1
      rw [DihedralPair.left_iterate_comp M.t1 M.t2 m (M.t1 x.1), hM.t1_t1]
    have h2 : M.vertexStep^[m' + 1] x.1 = M.t2 (M.vertexStep^[m] (M.t1 x.1)) := by
      rw [Function.iterate_succ_apply']
      change M.t2 (M.t1 ((M.t2 ∘ M.t1)^[m'] x.1)) = M.t2 (M.vertexStep^[m] (M.t1 x.1))
      rw [hm', ← h1, hM.t1_t1]
    exact Or.inr (hM.t2_injective (by rw [← h2, horb (m' + 1) (by rw [h2, hKt2]; exact hKz), hM.t2_t2]))

/-- Two-sector vertex characterization: if `walkOut x = M.t2 y` and `walkOut y = M.t2 x`, then the
only `K`-flags at the vertex of `x` are `x, M.t2 x, y, M.t2 y`. -/
theorem kFlags_two_sector {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt2 : ∀ z, K (M.t2 z) = K z) (x y : { z : Fin M.F // K z = true })
    (hxy : (walkOut M hM K hKt2 x).1 = M.t2 y.1)
    (hyx : (walkOut M hM K hKt2 y).1 = M.t2 x.1) :
    ∀ z : Fin M.F, M.SameVertex x.1 z → K z = true →
      z = x.1 ∨ z = M.t2 x.1 ∨ z = y.1 ∨ z = M.t2 y.1 := by
  intro z hsv hKz
  let k1 := walkOutSteps M hM K x
  let k2 := walkOutSteps M hM K y
  have hk1 : 1 ≤ k1 := walkOutSteps_pos hM K x
  have hk2 : 1 ≤ k2 := walkOutSteps_pos hM K y
  have hv1 : M.vertexStep^[k1] x.1 = y.1 := by
    have hk1' : (k1 - 1) + 1 = k1 := by omega
    conv_lhs => rw [← hk1', Function.iterate_succ_apply']
    change M.t2 (walkOut M hM K hKt2 x).1 = y.1
    rw [hxy, hM.t2_t2]
  have hv2 : M.vertexStep^[k2] y.1 = x.1 := by
    have hk2' : (k2 - 1) + 1 = k2 := by omega
    conv_lhs => rw [← hk2', Function.iterate_succ_apply']
    change M.t2 (walkOut M hM K hKt2 y).1 = x.1
    rw [hyx, hM.t2_t2]
  have hloop : M.vertexStep^[k1 + k2] x.1 = x.1 := by
    rw [Nat.add_comm, Function.iterate_add_apply, hv1, hv2]
  have hmul : ∀ q, M.vertexStep^[(k1 + k2) * q] x.1 = x.1 := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hloop, ih]
  have horb : ∀ m, K (M.vertexStep^[m] x.1) = true →
      M.vertexStep^[m] x.1 = x.1 ∨ M.vertexStep^[m] x.1 = y.1 := by
    intro m hm
    have hmod : M.vertexStep^[m] x.1 = M.vertexStep^[m % (k1 + k2)] x.1 := by
      have hq := Nat.div_add_mod m (k1 + k2)
      conv_lhs => rw [← hq, Nat.add_comm, Function.iterate_add_apply, hmul]
    rw [hmod] at hm ⊢
    set r := m % (k1 + k2)
    have hlt : r < k1 + k2 := Nat.mod_lt m (by omega)
    by_cases h0 : r = 0
    · left; rw [h0]; rfl
    · by_cases hlt1 : r < k1
      · exfalso; have hmin := walkOutSteps_min hM K x (j := r) (by omega) hlt1; rw [hmin] at hm; cases hm
      · by_cases heq1 : r = k1
        · right; rw [heq1]; exact hv1
        · exfalso
          have hmin := walkOutSteps_min hM K y (j := r - k1) (by omega) (by omega)
          have hrew : M.vertexStep^[r - k1] y.1 = M.vertexStep^[r] x.1 := by
            rw [← hv1, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          rw [hrew, hm] at hmin; cases hmin
  rcases hM.sameVertex_iff_orbits.mp hsv with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases horb m hKz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨m', hm'⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive x.1 m
    have h1 : M.t1 (M.vertexStep^[m] (M.t1 x.1)) = (M.t1 ∘ M.t2)^[m] x.1 := by
      change M.t1 ((M.t2 ∘ M.t1)^[m] (M.t1 x.1)) = (M.t1 ∘ M.t2)^[m] x.1
      rw [DihedralPair.left_iterate_comp M.t1 M.t2 m (M.t1 x.1), hM.t1_t1]
    have h2 : M.vertexStep^[m' + 1] x.1 = M.t2 (M.vertexStep^[m] (M.t1 x.1)) := by
      rw [Function.iterate_succ_apply']
      change M.t2 (M.t1 ((M.t2 ∘ M.t1)^[m'] x.1)) = M.t2 (M.vertexStep^[m] (M.t1 x.1))
      rw [hm', ← h1, hM.t1_t1]
    rcases horb (m' + 1) (by rw [h2, hKt2]; exact hKz) with h | h
    · exact Or.inr (Or.inl (hM.t2_injective (by rw [← h2, h, hM.t2_t2])))
    · exact Or.inr (Or.inr (Or.inr (hM.t2_injective (by rw [← h2, h, hM.t2_t2]))))

section SlitCounts

variable {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
  (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z)
include hM hKt0 hKt2

/-- If `K` is `t0`- and `t2`-invariant, then `K` is constant on `M.SameEdge`-classes. -/
theorem k_eq_of_sameEdge {x y : Fin M.F} (h : M.SameEdge x y) : K x = K y := by
  rcases (M.sameEdge_iff hM).mp h with rfl | rfl | rfl | rfl
  · rfl
  · exact (hKt0 x).symm
  · exact (hKt2 x).symm
  · rw [hKt0, hKt2]

/-- The number of `K`-flags is `4 * kEdgeCount M K`. -/
theorem card_kFlags_eq_four_mul :
    Nat.card { z : Fin M.F // K z = true } = 4 * kEdgeCount M K := by
  classical
  let E_K := { e : Quot M.eStep // ∃ z : Fin M.F, Quot.mk M.eStep z = e ∧ K z = true }
  let rep : E_K → Fin M.F := fun e => e.2.choose
  have hrep_q : ∀ e : E_K, Quot.mk M.eStep (rep e) = e.1 := fun e => e.2.choose_spec.1
  have hrep_K : ∀ e : E_K, K (rep e) = true := fun e => e.2.choose_spec.2
  let f : Fin 4 × E_K → { z : Fin M.F // K z = true } := fun ⟨i, e⟩ =>
    let r := rep e
    match i.1 with
    | 0 => ⟨r, hrep_K e⟩
    | 1 => ⟨M.t0 r, by rw [hKt0]; exact hrep_K e⟩
    | 2 => ⟨M.t2 r, by rw [hKt2]; exact hrep_K e⟩
    | _ => ⟨M.t0 (M.t2 r), by rw [hKt0, hKt2]; exact hrep_K e⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ heq
      have hval : (f (i₁, e₁)).1 = (f (i₂, e₂)).1 := congrArg Subtype.val heq
      have hse1 : M.SameEdge (rep e₁) (f (i₁, e₁)).1 := by
        fin_cases i₁
        · exact M.sameEdge_refl _
        · exact M.sameEdge_t0 _
        · exact M.sameEdge_t2 _
        · exact (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)
      have hse2 : M.SameEdge (rep e₂) (f (i₂, e₂)).1 := by
        fin_cases i₂
        · exact M.sameEdge_refl _
        · exact M.sameEdge_t0 _
        · exact M.sameEdge_t2 _
        · exact (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)
      have he_eq : e₁ = e₂ := Subtype.ext (by
        rw [← hrep_q e₁, ← hrep_q e₂]
        exact hse1.trans (hval ▸ hse2.symm))
      subst he_eq
      refine Prod.ext ?_ rfl
      set r := rep e₁
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [f] at hval <;> try rfl
      all_goals exfalso
      · exact hM.t0_ne r hval.symm
      · exact hM.t2_ne r hval.symm
      · exact hM.t0_ne_t2 r (hM.t0_injective (by rw [hM.t0_t0]; exact hval))
      · exact hM.t0_ne r hval
      · exact hM.t0_ne_t2 r hval
      · exact hM.t2_ne r (hM.t0_injective hval).symm
      · exact hM.t2_ne r hval
      · exact hM.t0_ne_t2 r hval.symm
      · exact hM.t0_ne (M.t2 r) hval.symm
      · exact hM.t0_ne_t2 r (hM.t0_injective (by rw [hM.t0_t0]; exact hval.symm))
      · exact hM.t2_ne r (hM.t0_injective hval)
      · exact hM.t0_ne (M.t2 r) hval
    · rintro ⟨z, hz⟩
      let e : E_K := ⟨Quot.mk M.eStep z, ⟨z, rfl, hz⟩⟩
      have hse : M.SameEdge (rep e) z := (hrep_q e).trans rfl
      rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
      · exact ⟨(⟨0, by omega⟩, e), Subtype.ext (by simp [f, h])⟩
      · exact ⟨(⟨1, by omega⟩, e), Subtype.ext (by simp [f, h])⟩
      · exact ⟨(⟨2, by omega⟩, e), Subtype.ext (by simp [f, h])⟩
      · exact ⟨(⟨3, by omega⟩, e), Subtype.ext (by simp [f, h])⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_prod, Nat.card_fin] at hcard
  exact hcard.symm

/-- Edge count of `M.slit K` when `M.slit K` is closed. -/
theorem slit_card_eStep (hS : (M.slit hM K hKt0 hKt2).IsClosed) :
    Nat.card (Quot (M.slit hM K hKt0 hKt2).eStep) =
      Nat.card (Quot M.eStep) + kEdgeCount M K := by
  have h1 := (M.slit hM K hKt0 hKt2).F_eq_four_mul_edges hS
  have h2 := M.F_eq_four_mul_edges hM
  have h3 := card_kFlags_eq_four_mul hM K hKt0 hKt2
  have hsum : (M.slit hM K hKt0 hKt2).F = M.F + Nat.card { z : Fin M.F // K z = true } := by
    change Nat.card (SlitFlags M K) = _
    rw [card_sum_eq, Nat.card_fin]
  omega

/-- Face count of `M.slit K` when all `inr` flags form a single face (and `K` is nonempty). -/
theorem slit_card_fStep
    (x₀ : { z : Fin M.F // K z = true })
    (h1face : ∀ y : { z : Fin M.F // K z = true },
      (M.slit hM K hKt0 hKt2).SameFace
        (slitInr M hM K hKt0 hKt2 x₀) (slitInr M hM K hKt0 hKt2 y)) :
    Nat.card (Quot (M.slit hM K hKt0 hKt2).fStep) = Nat.card (Quot M.fStep) + 1 := by
  classical
  let S := M.slit hM K hKt0 hKt2
  let f : Quot M.fStep ⊕ Unit → Quot S.fStep := fun s =>
    match s with
    | Sum.inl q =>
      Quot.lift (fun x => Quot.mk S.fStep (slitInl M hM K hKt0 hKt2 x)) (fun a b hab => by
        exact (slit_sameFace_inl_iff hM K hKt0 hKt2 a b).mpr (Quot.sound hab)) q
    | Sum.inr () => Quot.mk S.fStep (slitInr M hM K hKt0 hKt2 x₀)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | ⟨⟩) (q₂ | ⟨⟩) heq
      · induction q₁ using Quot.ind with
        | _ a =>
          induction q₂ using Quot.ind with
          | _ b =>
            exact congrArg Sum.inl ((slit_sameFace_inl_iff hM K hKt0 hKt2 a b).mp heq)
      · exfalso
        induction q₁ using Quot.ind with
        | _ a =>
          exact slit_not_sameFace_inl_inr hM K hKt0 hKt2 a x₀ heq
      · exfalso
        induction q₂ using Quot.ind with
        | _ b =>
          exact slit_not_sameFace_inl_inr hM K hKt0 hKt2 b x₀ heq.symm
      · rfl
    · intro q
      induction q using Quot.ind with
      | _ z =>
        rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact ⟨Sum.inl (Quot.mk M.fStep x), rfl⟩
        · exact ⟨Sum.inr (), h1face y⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [card_sum_eq, show Nat.card Unit = 1 from Nat.card_unique] at hcard
  exact hcard.symm

/-- Projection of `M.slit K` vertices to `M` vertices: `S.SameVertex` implies `M.SameVertex` on the
underlying flags. -/
theorem slit_sameVertex_proj {a b : Fin (M.slit hM K hKt0 hKt2).F}
    (hsv : (M.slit hM K hKt0 hKt2).SameVertex a b) :
    let proj : Fin (M.slit hM K hKt0 hKt2).F → Fin M.F := fun z =>
      match slitEquiv M K z with | Sum.inl x => x | Sum.inr x => x.1
    M.SameVertex (proj a) (proj b) := by
  let S := M.slit hM K hKt0 hKt2
  let proj : Fin S.F → Fin M.F := fun z =>
    match slitEquiv M K z with | Sum.inl x => x | Sum.inr x => x.1
  refine eqvGen_cls_eq' (fun z => Quot.mk M.vStep (proj z)) ?_ (Map.sameVertex_iff_eqvGen.mp hsv)
  rintro z _ (rfl | rfl)
  · rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [slit_t1_inl]; simp only [proj, slitInl, Equiv.apply_symm_apply]; exact M.sameVertex_t1 x
    · rw [slit_t1_inr]; simp only [proj, slitInr, Equiv.apply_symm_apply]
      have hwo : M.SameVertex x.1 (walkOut M hM K hKt2 x).1 := by
        change M.SameVertex x.1 (M.t1 (M.vertexStep^[walkOutSteps M hM K x - 1] x.1))
        exact (sameVertex_vertexStep_iter M x.1 _).trans (M.sameVertex_t1 _)
      exact hwo
  · rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · cases hx : K x
      · rw [slit_t2_inl_neg hM K hKt0 hKt2 hx]
        simp only [proj, slitInl, Equiv.apply_symm_apply]; exact M.sameVertex_t2 x
      · rw [slit_t2_inl_pos hM K hKt0 hKt2 hx]
        simp only [proj, slitInl, slitInr, Equiv.apply_symm_apply]
    · rw [slit_t2_inr]
      simp only [proj, slitInl, slitInr, Equiv.apply_symm_apply]

/-- Every `inl` flag `x` whose vertex in `M` meets `K` is `S.SameVertex` to some `inr` flag. -/
theorem slit_sameVertex_inl_to_inr {x y : Fin M.F} (hsv : M.SameVertex x y) (hy : K y = true) :
    ∃ w : { z : Fin M.F // K z = true },
      (M.slit hM K hKt0 hKt2).SameVertex
        (slitInl M hM K hKt0 hKt2 x) (slitInr M hM K hKt0 hKt2 w) := by
  let S := M.slit hM K hKt0 hKt2
  have hwalk : ∀ n : ℕ, ∀ u : Fin M.F, K (M.vertexStep^[n] u) = true →
      ∃ w : { z : Fin M.F // K z = true },
        S.SameVertex (slitInl M hM K hKt0 hKt2 u) (slitInr M hM K hKt0 hKt2 w) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simp only [Function.iterate_zero, id_eq] at hu
      exact ⟨⟨u, hu⟩, by rw [← slit_t2_inl_pos hM K hKt0 hKt2 hu]; exact S.sameVertex_t2 _⟩
    | succ n ih =>
      intro u hu
      have h1 : S.SameVertex (slitInl M hM K hKt0 hKt2 u)
          (slitInl M hM K hKt0 hKt2 (M.t1 u)) := by
        rw [← slit_t1_inl hM K hKt0 hKt2]; exact S.sameVertex_t1 _
      cases ht1 : K (M.t1 u)
      · have h2 : S.SameVertex (slitInl M hM K hKt0 hKt2 (M.t1 u))
            (slitInl M hM K hKt0 hKt2 (M.vertexStep u)) := by
          change S.SameVertex _ (slitInl M hM K hKt0 hKt2 (M.t2 (M.t1 u)))
          rw [← slit_t2_inl_neg hM K hKt0 hKt2 ht1]; exact S.sameVertex_t2 _
        rw [Function.iterate_succ_apply] at hu
        obtain ⟨w, hw⟩ := ih (M.vertexStep u) hu
        exact ⟨w, (h1.trans h2).trans hw⟩
      · refine ⟨⟨M.t1 u, ht1⟩, ?_⟩
        rw [← slit_t2_inl_pos hM K hKt0 hKt2 ht1]
        exact h1.trans (S.sameVertex_t2 _)
  rcases hM.sameVertex_iff_orbits.mp hsv with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hwalk k x hy
  · obtain ⟨m, hm⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive x k
    have h1 : M.t1 (M.vertexStep^[k] (M.t1 x)) = (M.t1 ∘ M.t2)^[k] x := by
      change M.t1 ((M.t2 ∘ M.t1)^[k] (M.t1 x)) = (M.t1 ∘ M.t2)^[k] x
      rw [DihedralPair.left_iterate_comp M.t1 M.t2 k (M.t1 x), hM.t1_t1]
    have h2 : M.vertexStep^[m] x = M.t1 (M.vertexStep^[k] (M.t1 x)) := hm.trans h1.symm
    refine hwalk (m + 1) x ?_
    rw [Function.iterate_succ_apply']
    change K (M.t2 (M.t1 (M.vertexStep^[m] x))) = true
    rw [h2, hM.t1_t1, hKt2]
    exact hy

/-- Two `inl` flags at a vertex of `M` disjoint from `K` share a vertex in `M.slit K` iff they
share a vertex in `M`. -/
theorem slit_sameVertex_inl_of_avoid {x y : Fin M.F}
    (havoid : ∀ z, M.SameVertex x z → K z = false) :
    (M.slit hM K hKt0 hKt2).SameVertex
      (slitInl M hM K hKt0 hKt2 x) (slitInl M hM K hKt0 hKt2 y) ↔ M.SameVertex x y := by
  let S := M.slit hM K hKt0 hKt2
  constructor
  · intro hsv
    have := slit_sameVertex_proj hM K hKt0 hKt2 hsv
    simpa [slitInl] using this
  · intro hsv
    have heqv := Map.sameVertex_iff_eqvGen.mp hsv
    suffices ∀ a b, Relation.EqvGen M.vStep a b → M.SameVertex x a →
        S.SameVertex (slitInl M hM K hKt0 hKt2 a) (slitInl M hM K hKt0 hKt2 b) by
      exact this x y heqv (M.sameVertex_refl x)
    intro a b h
    induction h with
    | refl _ => intro _; exact S.sameVertex_refl _
    | symm u v huv ih =>
      intro hxv
      have hxu : M.SameVertex x u := hxv.trans (Map.sameVertex_iff_eqvGen.mpr huv).symm
      exact (ih hxu).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hxu
      have hxv : M.SameVertex x v := hxu.trans (Map.sameVertex_iff_eqvGen.mpr huv)
      exact (ih1 hxu).trans (ih2 hxv)
    | rel u v huv =>
      intro hxu
      rcases huv with rfl | rfl
      · rw [← slit_t1_inl hM K hKt0 hKt2]; exact S.sameVertex_t1 _
      · have hku : K u = false := havoid u hxu
        rw [← slit_t2_inl_neg hM K hKt0 hKt2 hku]; exact S.sameVertex_t2 _

/-- Vertex count of `M.slit K`:
`V(M.slit K) + kVertCount M K = V(M) + 2 * kEdgeCount M K`. -/
theorem slit_card_vStep :
    Nat.card (Quot (M.slit hM K hKt0 hKt2).vStep) + kVertCount M K =
      Nat.card (Quot M.vStep) + 2 * kEdgeCount M K := by
  classical
  let S := M.slit hM K hKt0 hKt2
  let P_inr : Quot S.vStep → Prop := fun q =>
    ∃ x : { z : Fin M.F // K z = true }, Quot.mk S.vStep (slitInr M hM K hKt0 hKt2 x) = q
  let V_bd := { q : Quot S.vStep // P_inr q }
  let V_int := { q : Quot S.vStep // ¬ P_inr q }
  have hsplit_S : Nat.card (Quot S.vStep) = Nat.card V_bd + Nat.card V_int := by
    have h := Nat.card_congr (Equiv.sumCompl P_inr)
    rw [card_sum_eq] at h
    exact h.symm
  -- 1. `2 * Nat.card V_bd = Nat.card {z // K z = true} = 4 * kEdgeCount M K`.
  have hbd : 2 * Nat.card V_bd = 4 * kEdgeCount M K := by
    rw [← card_kFlags_eq_four_mul hM K hKt0 hKt2]
    let rep : V_bd → { z : Fin M.F // K z = true } := fun q => q.2.choose
    have hrep : ∀ q : V_bd, Quot.mk S.vStep (slitInr M hM K hKt0 hKt2 (rep q)) = q.1 :=
      fun q => q.2.choose_spec
    let g : Bool × V_bd → { z : Fin M.F // K z = true } := fun ⟨b, q⟩ =>
      if b then rep q else walkOut M hM K hKt2 (rep q)
    have hbij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ heq
        have hsv : S.SameVertex (slitInr M hM K hKt0 hKt2 (rep q₁))
            (slitInr M hM K hKt0 hKt2 (rep q₂)) := by
          have hs1 : S.SameVertex (slitInr M hM K hKt0 hKt2 (rep q₁))
              (slitInr M hM K hKt0 hKt2 (g (b₁, q₁))) := by
            cases b₁
            · simp only [g, Bool.false_eq_true, ↓reduceIte]
              rw [← slit_t1_inr hM K hKt0 hKt2]; exact S.sameVertex_t1 _
            · simp only [g, ↓reduceIte]; exact S.sameVertex_refl _
          have hs2 : S.SameVertex (slitInr M hM K hKt0 hKt2 (rep q₂))
              (slitInr M hM K hKt0 hKt2 (g (b₂, q₂))) := by
            cases b₂
            · simp only [g, Bool.false_eq_true, ↓reduceIte]
              rw [← slit_t1_inr hM K hKt0 hKt2]; exact S.sameVertex_t1 _
            · simp only [g, ↓reduceIte]; exact S.sameVertex_refl _
          exact hs1.trans (heq ▸ hs2.symm)
        have hq : q₁ = q₂ := Subtype.ext (by rw [← hrep q₁, ← hrep q₂]; exact hsv)
        subst hq
        refine Prod.ext ?_ rfl
        cases b₁ <;> cases b₂ <;> simp only [g, ↓reduceIte, Bool.false_eq_true] at heq ⊢
        · exact absurd heq (walkOut_ne hM K hKt2 _)
        · exact absurd heq.symm (walkOut_ne hM K hKt2 _)
      · intro x
        let q : V_bd := ⟨Quot.mk S.vStep (slitInr M hM K hKt0 hKt2 x), ⟨x, rfl⟩⟩
        have hsv : S.SameVertex (slitInr M hM K hKt0 hKt2 (rep q))
            (slitInr M hM K hKt0 hKt2 x) := hrep q
        rcases (slit_sameVertex_inr_iff hM K hKt0 hKt2 (rep q) x).mp hsv with hx | hx
        · exact ⟨(true, q), hx.symm⟩
        · exact ⟨(false, q), hx.symm⟩
    have hc := Nat.card_congr (Equiv.ofBijective g hbij)
    rw [Nat.card_prod, (show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool])] at hc
    exact hc
  -- 2. `V_int` is in bijection with vertices of `M` avoiding `K`.
  let P_K : Quot M.vStep → Prop := fun v => ∃ z : Fin M.F, Quot.mk M.vStep z = v ∧ K z = true
  have hsplit_M : Nat.card (Quot M.vStep) = kVertCount M K + Nat.card { v : Quot M.vStep // ¬ P_K v } := by
    have h := Nat.card_congr (Equiv.sumCompl P_K)
    rw [card_sum_eq] at h
    exact h.symm
  have hint : Nat.card V_int = Nat.card { v : Quot M.vStep // ¬ P_K v } := by
    let f : { v : Quot M.vStep // ¬ P_K v } → V_int := fun v =>
      let r := (Quot.exists_rep v.1).choose
      ⟨Quot.mk S.vStep (slitInl M hM K hKt0 hKt2 r), by
        rintro ⟨w, hw⟩
        have hsv := slit_sameVertex_proj hM K hKt0 hKt2 hw
        simp only [slitInl, slitInr, Equiv.apply_symm_apply] at hsv
        exact v.2 ⟨w.1, hsv.trans (Quot.exists_rep v.1).choose_spec, w.2⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro v₁ v₂ heq
        have hsv : S.SameVertex (slitInl M hM K hKt0 hKt2 (Quot.exists_rep v₁.1).choose)
            (slitInl M hM K hKt0 hKt2 (Quot.exists_rep v₂.1).choose) := congrArg Subtype.val heq
        have hproj := slit_sameVertex_proj hM K hKt0 hKt2 hsv
        simp only [slitInl, Equiv.apply_symm_apply] at hproj
        exact Subtype.ext (by
          rw [← (Quot.exists_rep v₁.1).choose_spec, ← (Quot.exists_rep v₂.1).choose_spec]
          exact hproj)
      · rintro ⟨q, hq⟩
        induction q using Quot.ind with
        | _ z =>
          rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨w, rfl⟩
          · have hnotK : ¬ P_K (Quot.mk M.vStep x) := by
              rintro ⟨y, hy, hKy⟩
              obtain ⟨w, hw⟩ := slit_sameVertex_inl_to_inr hM K hKt0 hKt2 hy.symm hKy
              exact hq ⟨w, hw.symm⟩
            refine ⟨⟨Quot.mk M.vStep x, hnotK⟩, Subtype.ext ?_⟩
            have havoid : ∀ u, M.SameVertex (Quot.exists_rep (Quot.mk M.vStep x)).choose u →
                K u = false := fun u hu => by
              cases hKu : K u
              · rfl
              · exfalso
                exact hnotK ⟨u, hu.symm.trans (Quot.exists_rep (Quot.mk M.vStep x)).choose_spec, hKu⟩
            exact (slit_sameVertex_inl_of_avoid hM K hKt0 hKt2 havoid).mpr
              (Quot.exists_rep (Quot.mk M.vStep x)).choose_spec
          · exact absurd ⟨w, rfl⟩ hq
    exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm
  change Nat.card (Quot S.vStep) = Nat.card V_bd + Nat.card V_int at hsplit_S
  change Nat.card (Quot S.vStep) + kVertCount M K = Nat.card (Quot M.vStep) + 2 * kEdgeCount M K
  omega

/-- Euler characteristic formula for `M.slit K` when `M.slit K` is closed and all `inr` flags lie
in one face. -/
theorem slit_eulerChar (hS : (M.slit hM K hKt0 hKt2).IsClosed)
    (x₀ : { z : Fin M.F // K z = true })
    (h1face : ∀ y : { z : Fin M.F // K z = true },
      (M.slit hM K hKt0 hKt2).SameFace
        (slitInr M hM K hKt0 hKt2 x₀) (slitInr M hM K hKt0 hKt2 y)) :
    (M.slit hM K hKt0 hKt2).eulerChar =
      M.eulerChar + (kEdgeCount M K : ℤ) - (kVertCount M K : ℤ) + 1 := by
  have hV := slit_card_vStep hM K hKt0 hKt2
  have hE := slit_card_eStep hM K hKt0 hKt2 hS
  have hF := slit_card_fStep hM K hKt0 hKt2 x₀ h1face
  unfold Map.eulerChar
  omega

/-- Interior step relation on `Fin M.F`: `M.t0`, `M.t1`, and `M.t2` across non-`K` edges. -/
@[expose] def inlStep (M : Map) (K : Fin M.F → Bool) (a b : Fin M.F) : Prop :=
  b = M.t0 a ∨ b = M.t1 a ∨ (K a = false ∧ b = M.t2 a)

/-- Whenever `M.slit K` is closed, any two flags of `M` are connected by `inlStep M K`. -/
theorem slit_inl_connected (hS : (M.slit hM K hKt0 hKt2).IsClosed) (a b : Fin M.F) :
    Relation.EqvGen (inlStep M K) a b := by
  let S := M.slit hM K hKt0 hKt2
  have hwo : ∀ x : { z : Fin M.F // K z = true },
      Relation.EqvGen (inlStep M K) x.1 (walkOut M hM K hKt2 x).1 := by
    intro x
    let k := walkOutSteps M hM K x
    have hk : 1 ≤ k := walkOutSteps_pos hM K x
    have hiter : ∀ j < k, Relation.EqvGen (inlStep M K) x.1 (M.vertexStep^[j] x.1) := by
      intro j
      induction j with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have ht1 : Relation.EqvGen (inlStep M K) (M.vertexStep^[j] x.1)
            (M.t1 (M.vertexStep^[j] x.1)) :=
          Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
        have hnotK : K (M.t1 (M.vertexStep^[j] x.1)) = false := by
          have hmin := walkOutSteps_min hM K x (j := j + 1) (by omega) hj
          rw [Function.iterate_succ_apply'] at hmin
          change K (M.t2 (M.t1 (M.vertexStep^[j] x.1))) = false at hmin
          rwa [hKt2] at hmin
        have ht2 : Relation.EqvGen (inlStep M K) (M.t1 (M.vertexStep^[j] x.1))
            (M.vertexStep^[j + 1] x.1) := by
          rw [Function.iterate_succ_apply']
          change Relation.EqvGen (inlStep M K) _ (M.t2 (M.t1 (M.vertexStep^[j] x.1)))
          exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hnotK, rfl⟩))
        exact Relation.EqvGen.trans _ _ _ hprev (Relation.EqvGen.trans _ _ _ ht1 ht2)
    have hlast := hiter (k - 1) (by omega)
    exact Relation.EqvGen.trans _ _ _ hlast (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
  let proj : Fin S.F → Fin M.F := fun z =>
    match slitEquiv M K z with | Sum.inl x => x | Sum.inr x => x.1
  have hstep : ∀ u v : Fin S.F, S.step u v → Relation.EqvGen (inlStep M K) (proj u) (proj v) := by
    rintro u _ (rfl | rfl | rfl)
    · rcases slit_cases hM K hKt0 hKt2 u with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [slit_t0_inl]; simp only [proj, slitInl, Equiv.apply_symm_apply]
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rw [slit_t0_inr]; simp only [proj, slitInr, Equiv.apply_symm_apply]
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · rcases slit_cases hM K hKt0 hKt2 u with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [slit_t1_inl]; simp only [proj, slitInl, Equiv.apply_symm_apply]
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · rw [slit_t1_inr]; simp only [proj, slitInr, Equiv.apply_symm_apply]
        exact hwo x
    · rcases slit_cases hM K hKt0 hKt2 u with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · cases hx : K x
        · rw [slit_t2_inl_neg hM K hKt0 hKt2 hx]; simp only [proj, slitInl, Equiv.apply_symm_apply]
          exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hx, rfl⟩))
        · rw [slit_t2_inl_pos hM K hKt0 hKt2 hx]; simp only [proj, slitInl, slitInr, Equiv.apply_symm_apply]
          exact Relation.EqvGen.refl _
      · rw [slit_t2_inr]; simp only [proj, slitInl, slitInr, Equiv.apply_symm_apply]
        exact Relation.EqvGen.refl _
  have hconn := hS.2.2.2.2 (slitInl M hM K hKt0 hKt2 a) (slitInl M hM K hKt0 hKt2 b)
  have hproj_eqv : ∀ u v : Fin S.F, Relation.EqvGen S.step u v →
      Relation.EqvGen (inlStep M K) (proj u) (proj v) := by
    intro u v h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | rel _ _ hab => exact hstep _ _ hab
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  simpa [proj, slitInl] using hproj_eqv _ _ hconn

/-- If `inlStep M K` connects all flags of `M`, then `M.slit K` is a closed map. -/
theorem slit_isClosed_of_inl_connected
    (hconn : ∀ a b : Fin M.F, Relation.EqvGen (inlStep M K) a b) :
    (M.slit hM K hKt0 hKt2).IsClosed := by
  let S := M.slit hM K hKt0 hKt2
  have hax := slit_axioms hM K hKt0 hKt2
  refine ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2, ?_⟩
  have hinl : ∀ a b : Fin M.F,
      Relation.EqvGen S.step (slitInl M hM K hKt0 hKt2 a) (slitInl M hM K hKt0 hKt2 b) := by
    intro a b
    refine eqvGen_map' (slitInl M hM K hKt0 hKt2) (fun u v huv => ?_) (hconn a b)
    rcases huv with rfl | rfl | ⟨hKu, rfl⟩
    · exact Or.inl (slit_t0_inl hM K hKt0 hKt2 u).symm
    · exact Or.inr (Or.inl (slit_t1_inl hM K hKt0 hKt2 u).symm)
    · exact Or.inr (Or.inr (slit_t2_inl_neg hM K hKt0 hKt2 hKu).symm)
  have hto_inl : ∀ z : Fin S.F, ∃ x : Fin M.F,
      Relation.EqvGen S.step z (slitInl M hM K hKt0 hKt2 x) := by
    intro z
    rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨x, Relation.EqvGen.refl _⟩
    · exact ⟨x.1, Relation.EqvGen.rel _ _ (Or.inr (Or.inr (slit_t2_inr hM K hKt0 hKt2 x).symm))⟩
  intro u v
  obtain ⟨a, ha⟩ := hto_inl u
  obtain ⟨b, hb⟩ := hto_inl v
  exact Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.trans _ _ _ (hinl a b) hb.symm)

end SlitCounts

/-! ## 2. `CutData`: a closed map slit into a sphere map reading a paired word -/

/-- A cut-graph decomposition of a closed map `M` matching a paired word `U`:
- `K : Fin M.F → Bool` is an edge-invariant cut-graph whose slit `S = M.slit K` is a closed sphere
  map (`S.IsClosed`, `S.eulerChar = 2`),
- `arcs` partitions the single `S.faceStep`-cycle of `inr` flags into `U.length` nonempty arcs,
- paired entries `U[i].1 = U[j].1` (`i < j`) have `arcs[j] = arcs[i].map M.t2` when
  `U[i].2 = U[j].2` and `arcs[j] = (arcs[i].map (M.t0 ∘ M.t2)).reverse` when `U[i].2 ≠ U[j].2`. -/
structure CutData (M : Map) (U : List PLetter) where
  hM : M.IsClosed
  K : Fin M.F → Bool
  hKt0 : ∀ z, K (M.t0 z) = K z
  hKt2 : ∀ z, K (M.t2 z) = K z
  hS_closed : (M.slit hM K hKt0 hKt2).IsClosed
  hS_chi : (M.slit hM K hKt0 hKt2).eulerChar = 2
  arcs : List (List (Fin M.F))
  harcs_len : arcs.length = U.length
  harcs_ne : ∀ A ∈ arcs, A ≠ []
  hcycle_K : ∀ z ∈ arcs.flatten, K z = true
  hcycle_nd : arcs.flatten.Nodup
  hcycle_step : ∀ (i : Fin arcs.flatten.length),
    let S := M.slit hM K hKt0 hKt2
    let z := arcs.flatten[i.1]'i.2
    let z' := arcs.flatten[(i.1 + 1) % arcs.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
    S.faceStep (slitInr M hM K hKt0 hKt2 ⟨z, hcycle_K z (List.getElem_mem i.2)⟩) =
      slitInr M hM K hKt0 hKt2 ⟨z', hcycle_K z' (List.getElem_mem _)⟩
  hcycle_cover : ∀ z : Fin M.F, K z = true →
    (z ∈ arcs.flatten ∧ M.t0 z ∉ arcs.flatten) ∨ (z ∉ arcs.flatten ∧ M.t0 z ∈ arcs.flatten)
  hpair : ∀ (i j : Fin U.length), i < j → (U[i.1]'i.2).1 = (U[j.1]'j.2).1 →
    ((U[i.1]'i.2).2 = (U[j.1]'j.2).2 →
      arcs[j.1]'(harcs_len.symm ▸ j.2) = (arcs[i.1]'(harcs_len.symm ▸ i.2)).map M.t2) ∧
    ((U[i.1]'i.2).2 ≠ (U[j.1]'j.2).2 →
      arcs[j.1]'(harcs_len.symm ▸ j.2) =
        ((arcs[i.1]'(harcs_len.symm ▸ i.2)).map (fun z => M.t0 (M.t2 z))).reverse)

namespace CutData

variable {M : Map} {U : List PLetter}

/-- The slit sphere map `M.slit K` of a `CutData`. -/
@[expose] noncomputable abbrev slitMap (C : CutData M U) : Map :=
  M.slit C.hM C.K C.hKt0 C.hKt2

/-- The full boundary cycle `C.arcs.flatten`. -/
@[expose] abbrev bCycle (C : CutData M U) : List (Fin M.F) := C.arcs.flatten

theorem bCycle_ne_nil (C : CutData M U) (hU : U ≠ []) : C.bCycle ≠ [] := by
  have hlen : 0 < C.arcs.length := by rw [C.harcs_len]; exact List.length_pos_of_ne_nil hU
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen) with ⟨A, rest, hA⟩
  have hAne : A ≠ [] := C.harcs_ne A (by rw [hA]; simp)
  intro hnil
  unfold bCycle at hnil
  rw [hA, List.flatten_cons] at hnil
  exact hAne (List.append_eq_nil_iff.mp hnil).1

/-- Along `C.bCycle`, stepping via `S.faceStep` advances by 1 modulo `C.bCycle.length`. -/
theorem walkOut_bCycle_step (C : CutData M U) (i : Fin C.bCycle.length) :
    (walkOut M C.hM C.K C.hKt2
      ⟨M.t0 (C.bCycle[i.1]'i.2), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem i.2)⟩).1 =
    C.bCycle[(i.1 + 1) % C.bCycle.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
  have h := C.hcycle_step i
  change (C.slitMap).t1 ((C.slitMap).t0 _) = _ at h
  rw [slit_t0_inr, slit_t1_inr] at h
  exact congrArg Subtype.val ((slitInr_inj C.hM C.K C.hKt0 C.hKt2).mp h)

/-- Iterating `S.faceStep` along `C.bCycle` advances the index modulo `C.bCycle.length`. -/
theorem faceStep_iter_bCycle (C : CutData M U) (i : Fin C.bCycle.length) (k : ℕ) :
    (C.slitMap).faceStep^[k]
      (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[i.1]'i.2, C.hcycle_K _ (List.getElem_mem i.2)⟩) =
    slitInr M C.hM C.K C.hKt0 C.hKt2
      ⟨C.bCycle[(i.1 + k) % C.bCycle.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)),
       C.hcycle_K _ (List.getElem_mem _)⟩ := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    congr 1; apply Subtype.ext
    exact getElem_eq_of_eq _ _ (Nat.mod_eq_of_lt i.2).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    let j : Fin C.bCycle.length :=
      ⟨(i.1 + k) % C.bCycle.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
    have h := C.hcycle_step j
    have hmod : (j.1 + 1) % C.bCycle.length = (i.1 + (k + 1)) % C.bCycle.length := by
      dsimp only [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    refine h.trans ?_
    congr 1; apply Subtype.ext
    exact getElem_eq_of_eq _ _ hmod

/-- All `inr` flags of `C.slitMap` lie in a single face (whenever `U ≠ []`). -/
theorem single_inr_face (C : CutData M U) (x y : { z : Fin M.F // C.K z = true }) :
    C.slitMap.SameFace
      (slitInr M C.hM C.K C.hKt0 C.hKt2 x) (slitInr M C.hM C.K C.hKt0 C.hKt2 y) := by
  have hmem : ∀ w : { z : Fin M.F // C.K z = true },
      ∃ i : Fin C.bCycle.length,
        C.slitMap.SameFace (slitInr M C.hM C.K C.hKt0 C.hKt2 w)
          (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[i.1]'i.2, C.hcycle_K _ (List.getElem_mem i.2)⟩) := by
    intro w
    rcases C.hcycle_cover w.1 w.2 with ⟨hw, _⟩ | ⟨_, htw⟩
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
      refine ⟨⟨i, hi⟩, ?_⟩
      have hsub : w = ⟨C.bCycle[i]'hi, C.hcycle_K _ (List.getElem_mem hi)⟩ := Subtype.ext hget.symm
      rw [hsub]; exact C.slitMap.sameFace_refl _
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp htw
      refine ⟨⟨i, hi⟩, ?_⟩
      have hsub : (⟨M.t0 w.1, by rw [C.hKt0]; exact w.2⟩ : {z // C.K z = true}) =
          ⟨C.bCycle[i]'hi, C.hcycle_K _ (List.getElem_mem hi)⟩ := Subtype.ext hget.symm
      change C.slitMap.SameFace _ (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[i]'hi, _⟩)
      rw [← hsub, ← slit_t0_inr C.hM C.K C.hKt0 C.hKt2 w]
      exact C.slitMap.sameFace_t0 _
  obtain ⟨ix, hix⟩ := hmem x
  obtain ⟨iy, hiy⟩ := hmem y
  have hcyc : C.slitMap.SameFace
      (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[ix.1]'ix.2, C.hcycle_K _ (List.getElem_mem ix.2)⟩)
      (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[iy.1]'iy.2, C.hcycle_K _ (List.getElem_mem iy.2)⟩) := by
    let d := (iy.1 + C.bCycle.length - ix.1) % C.bCycle.length
    have hmod : (ix.1 + d) % C.bCycle.length = iy.1 := by
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : ix.1 + (iy.1 + C.bCycle.length - ix.1) = iy.1 + C.bCycle.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt iy.2]
    have hiter := C.faceStep_iter_bCycle ix d
    have hsf := sameFace_faceStep_iter C.slitMap
      (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[ix.1]'ix.2, C.hcycle_K _ (List.getElem_mem ix.2)⟩) d
    rw [hiter] at hsf
    have hsub : (⟨C.bCycle[(ix.1 + d) % C.bCycle.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ix.2)),
        C.hcycle_K _ (List.getElem_mem _)⟩ : {z // C.K z = true}) =
        ⟨C.bCycle[iy.1]'iy.2, C.hcycle_K _ (List.getElem_mem iy.2)⟩ :=
      Subtype.ext (getElem_eq_of_eq _ _ hmod)
    rw [hsub] at hsf
    exact hsf
  exact hix.trans (hcyc.trans hiy.symm)

/-- The Euler characteristic of `M` in terms of `kEdgeCount` and `kVertCount`:
`M.eulerChar = 1 + kVertCount M C.K - kEdgeCount M C.K` (when `U ≠ []`). -/
theorem map_eulerChar_eq (C : CutData M U) (hU : U ≠ []) :
    M.eulerChar = 1 + (kVertCount M C.K : ℤ) - (kEdgeCount M C.K : ℤ) := by
  have hne := C.bCycle_ne_nil hU
  have hpos : 0 < C.bCycle.length := List.length_pos_of_ne_nil hne
  let x₀ : { z : Fin M.F // C.K z = true } :=
    ⟨C.bCycle[0], C.hcycle_K _ (List.getElem_mem hpos)⟩
  have hchi := slit_eulerChar C.hM C.K C.hKt0 C.hKt2 C.hS_closed x₀ (C.single_inr_face x₀)
  have h2 : (C.slitMap).eulerChar = 2 := C.hS_chi
  change (M.slit C.hM C.K C.hKt0 C.hKt2).eulerChar = 2 at h2
  omega

/-- Length of `C.bCycle` equals `2 * kEdgeCount M C.K`. -/
theorem bCycle_length_eq (C : CutData M U) : C.bCycle.length = 2 * kEdgeCount M C.K := by
  classical
  have h4 := card_kFlags_eq_four_mul C.hM C.K C.hKt0 C.hKt2
  let f : Bool × Fin C.bCycle.length → { z : Fin M.F // C.K z = true } := fun ⟨b, i⟩ =>
    if b then ⟨C.bCycle[i], C.hcycle_K _ (List.getElem_mem i.2)⟩
    else ⟨M.t0 C.bCycle[i], by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem i.2)⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
      have hval := congrArg Subtype.val heq
      cases b₁ <;> cases b₂ <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at hval
      · have h1 := C.hM.t0_injective hval
        exact Prod.ext rfl (Fin.ext ((List.nodup_iff_injective_getElem.mp C.hcycle_nd) h1 |> congrArg Fin.val))
      · exfalso
        have hmem1 : C.bCycle[i₂] ∈ C.bCycle := List.getElem_mem i₂.2
        have hmem2 : M.t0 C.bCycle[i₂] ∈ C.bCycle := by
          rw [← hval, C.hM.t0_t0]; exact List.getElem_mem i₁.2
        rcases C.hcycle_cover C.bCycle[i₂] (C.hcycle_K _ hmem1) with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact hno hmem2
        · exact hno hmem1
      · exfalso
        have hmem1 : C.bCycle[i₁] ∈ C.bCycle := List.getElem_mem i₁.2
        have hmem2 : M.t0 C.bCycle[i₁] ∈ C.bCycle := by
          rw [hval, C.hM.t0_t0]; exact List.getElem_mem i₂.2
        rcases C.hcycle_cover C.bCycle[i₁] (C.hcycle_K _ hmem1) with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact hno hmem2
        · exact hno hmem1
      · exact Prod.ext rfl (Fin.ext ((List.nodup_iff_injective_getElem.mp C.hcycle_nd) hval |> congrArg Fin.val))
    · rintro ⟨z, hz⟩
      rcases C.hcycle_cover z hz with ⟨hm, _⟩ | ⟨_, hm⟩
      · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
        exact ⟨(true, ⟨i, hi⟩), Subtype.ext hget⟩
      · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
        exact ⟨(false, ⟨i, hi⟩), Subtype.ext (by simp [f, hget, C.hM.t0_t0])⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_prod, (show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]), Nat.card_fin] at hc
  omega

/-- Symmetric version of `hpair` (for arbitrary `i ≠ j`). -/
theorem pair_arcs_eq (C : CutData M U) {i j : Fin U.length} (hne : i ≠ j)
    (hlab : U[i].1 = U[j].1) :
    (U[i].2 = U[j].2 →
      C.arcs[j.1]'(C.harcs_len.symm ▸ j.2) = (C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)).map M.t2) ∧
    (U[i].2 ≠ U[j].2 →
      C.arcs[j.1]'(C.harcs_len.symm ▸ j.2) =
        ((C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)).map (fun z => M.t0 (M.t2 z))).reverse) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact C.hpair i j hlt hlab
  · have h := C.hpair j i hgt hlab.symm
    constructor
    · intro hsign
      have h1 := h.1 hsign.symm
      rw [h1, List.map_map]
      have hid : (M.t2 ∘ M.t2) = id := funext C.hM.t2_t2
      rw [hid, List.map_id]
    · intro hsign
      have h1 := h.2 hsign.symm
      rw [h1, List.map_reverse, List.map_map, List.reverse_reverse]
      have hid : ((fun z => M.t0 (M.t2 z)) ∘ (fun z => M.t0 (M.t2 z))) = id := funext fun z => by
        simp only [Function.comp_apply, id_eq]
        rw [C.hM.t0_t2, C.hM.t0_t0, C.hM.t2_t2]
      rw [hid, List.map_id]

/-! ## 3. Zero-map-change moves: `rot`, `rev`, `rename`, `zip` -/

/-- Helper: flattening a rotated list of lists equals rotating the flattened list. -/
private lemma flatten_rotate {α : Type*} (L : List (List α)) (k : ℕ) :
    (L.rotate k).flatten = L.flatten.rotate ((L.take (k % L.length)).flatten.length) := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · have hnil : L = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simp
  · have hrot : L.rotate k = L.drop (k % L.length) ++ L.take (k % L.length) :=
      List.rotate_eq_drop_append_take_mod
    have hfl : L.flatten = (L.take (k % L.length)).flatten ++ (L.drop (k % L.length)).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [hrot, List.flatten_append, hfl, List.rotate_append_length_eq]

/-- Helper: `hcycle_step` transfers across any cyclic rotation of `bCycle`. -/
private lemma bCycle_step_rotate (C : CutData M U) (s : ℕ)
    (i : Fin (C.bCycle.rotate s).length) :
    let bc := C.bCycle.rotate s
    let z := bc[i.1]'i.2
    let z' := bc[(i.1 + 1) % bc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
    C.slitMap.faceStep (slitInr M C.hM C.K C.hKt0 C.hKt2
      ⟨z, C.hcycle_K z ((List.mem_rotate).mp (List.getElem_mem i.2))⟩) =
    slitInr M C.hM C.K C.hKt0 C.hKt2
      ⟨z', C.hcycle_K z' ((List.mem_rotate).mp (List.getElem_mem _))⟩ := by
  have hlen : (C.bCycle.rotate s).length = C.bCycle.length := List.length_rotate _ _
  have hpos : 0 < C.bCycle.length := by rw [← hlen]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hget1 : (C.bCycle.rotate s)[i.1]'i.2 = C.bCycle[(i.1 + s) % C.bCycle.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate (l := C.bCycle) (n := s) (k := i.1) (h := i.2)
  have hget2 : (C.bCycle.rotate s)[(i.1 + 1) % (C.bCycle.rotate s).length]'(Nat.mod_lt _ (by omega)) =
      C.bCycle[(((i.1 + 1) % C.bCycle.length) + s) % C.bCycle.length]'(Nat.mod_lt _ hpos) := by
    have h := List.getElem_rotate (l := C.bCycle) (n := s)
      (k := (i.1 + 1) % (C.bCycle.rotate s).length) (h := Nat.mod_lt _ (by omega))
    exact h.trans (getElem_eq_of_eq _ _ (by simp [hlen]))
  have hmod : (((i.1 + s) % C.bCycle.length) + 1) % C.bCycle.length =
      (((i.1 + 1) % C.bCycle.length) + s) % C.bCycle.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((i.1 + 1) % _), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have hstep := C.hcycle_step ⟨(i.1 + s) % C.bCycle.length, Nat.mod_lt _ hpos⟩
  have heq1 : (⟨(C.bCycle.rotate s)[i.1]'i.2, C.hcycle_K _ ((List.mem_rotate).mp (List.getElem_mem i.2))⟩ :
      {z // C.K z = true}) =
      ⟨C.bCycle[(i.1 + s) % C.bCycle.length]'(Nat.mod_lt _ hpos), C.hcycle_K _ (List.getElem_mem _)⟩ :=
    Subtype.ext hget1
  have heq2 : (⟨(C.bCycle.rotate s)[(i.1 + 1) % (C.bCycle.rotate s).length]'(Nat.mod_lt _ (by omega)),
        C.hcycle_K _ ((List.mem_rotate).mp (List.getElem_mem _))⟩ : {z // C.K z = true}) =
      ⟨C.bCycle[(((i.1 + s) % C.bCycle.length) + 1) % C.bCycle.length]'(Nat.mod_lt _ hpos),
        C.hcycle_K _ (List.getElem_mem _)⟩ :=
    Subtype.ext (hget2.trans (getElem_eq_of_eq _ _ hmod.symm))
  change C.slitMap.faceStep (slitInr M C.hM C.K C.hKt0 C.hKt2 _) = slitInr M C.hM C.K C.hKt0 C.hKt2 _
  rw [heq1, heq2]
  exact hstep

/-- Realize `WStepNoZip.rot`: rotate the arc list by `k` (no change to `M` or `K`). -/
def rot (C : CutData M U) (k : ℕ) : CutData M (U.rotate k) where
  hM := C.hM
  K := C.K
  hKt0 := C.hKt0
  hKt2 := C.hKt2
  hS_closed := C.hS_closed
  hS_chi := C.hS_chi
  arcs := C.arcs.rotate k
  harcs_len := by rw [List.length_rotate, List.length_rotate, C.harcs_len]
  harcs_ne := fun A hA => C.harcs_ne A (List.mem_rotate.mp hA)
  hcycle_K := fun z hz => by
    rw [flatten_rotate] at hz
    exact C.hcycle_K z (List.mem_rotate.mp hz)
  hcycle_nd := by
    rw [flatten_rotate]
    exact List.nodup_rotate.mpr C.hcycle_nd
  hcycle_step := fun i => by
    let s := (C.arcs.take (k % C.arcs.length)).flatten.length
    have hfl : (C.arcs.rotate k).flatten = C.bCycle.rotate s := flatten_rotate C.arcs k
    have hi' : i.1 < (C.bCycle.rotate s).length := by rw [← hfl]; exact i.2
    have h := bCycle_step_rotate C s ⟨i.1, hi'⟩
    have hl_eq : (C.arcs.rotate k).flatten.length = (C.bCycle.rotate s).length := congrArg List.length hfl
    have heq1 : (slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨(C.arcs.rotate k).flatten[i.1]'i.2,
           C.hcycle_K _ (List.mem_rotate.mp (by rw [← hfl]; exact List.getElem_mem i.2))⟩) =
        slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨(C.bCycle.rotate s)[i.1]'hi',
           C.hcycle_K _ (List.mem_rotate.mp (List.getElem_mem hi'))⟩ := by
      congr 1; apply Subtype.ext; simp [hfl]
    have heq2 : (slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨(C.arcs.rotate k).flatten[(i.1 + 1) % (C.arcs.rotate k).flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)),
           C.hcycle_K _ (List.mem_rotate.mp (by rw [← hfl]; exact List.getElem_mem _))⟩) =
        slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨(C.bCycle.rotate s)[(i.1 + 1) % (C.bCycle.rotate s).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi')),
           C.hcycle_K _ (List.mem_rotate.mp (List.getElem_mem _))⟩ := by
      congr 1; apply Subtype.ext; simp [hfl]
    exact (congrArg C.slitMap.faceStep heq1).trans (h.trans heq2.symm)
  hcycle_cover := fun z hz => by
    simp only [flatten_rotate, List.mem_rotate]
    exact C.hcycle_cover z hz
  hpair := fun i j hlt hlab => by
    have hlenU : (U.rotate k).length = U.length := List.length_rotate _ _
    have h1 : i.1 < U.length := hlenU ▸ i.2
    have h2 : j.1 < U.length := hlenU ▸ j.2
    have hpos : 0 < U.length := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    let i' : Fin U.length := ⟨(i.1 + k) % U.length, Nat.mod_lt _ hpos⟩
    let j' : Fin U.length := ⟨(j.1 + k) % U.length, Nat.mod_lt _ hpos⟩
    have hiU : (U.rotate k)[i.1]'i.2 = U[i'.1]'i'.2 := List.getElem_rotate (h := i.2)
    have hjU : (U.rotate k)[j.1]'j.2 = U[j'.1]'j'.2 := List.getElem_rotate (h := j.2)
    have hne' : i' ≠ j' := by
      intro heq
      have hval : (i.1 + k) % U.length = (j.1 + k) % U.length := congrArg Fin.val heq
      have hlt_ij : i.1 < j.1 := hlt
      have hq1 := Nat.div_add_mod (i.1 + k) U.length
      have hq2 := Nat.div_add_mod (j.1 + k) U.length
      have hdiff : j.1 - i.1 = U.length * ((j.1 + k) / U.length - (i.1 + k) / U.length) := by
        rw [Nat.mul_sub]; omega
      have hd : (j.1 - i.1) % U.length = 0 := by rw [hdiff, Nat.mul_mod_right]
      have hlt_d : 0 < j.1 - i.1 ∧ j.1 - i.1 < U.length := by omega
      rw [Nat.mod_eq_of_lt hlt_d.2] at hd
      omega
    have hlab' : (U[i'.1]'i'.2).1 = (U[j'.1]'j'.2).1 := by
      rw [← hiU, ← hjU]; exact hlab
    have hp := C.pair_arcs_eq hne' hlab'
    have hiCr : i.1 < (C.arcs.rotate k).length := by rw [List.length_rotate C.arcs k, C.harcs_len]; exact h1
    have hjCr : j.1 < (C.arcs.rotate k).length := by rw [List.length_rotate C.arcs k, C.harcs_len]; exact h2
    have hgi : (C.arcs.rotate k)[i.1]'hiCr = C.arcs[i'.1]'(C.harcs_len.symm ▸ i'.2) := by
      have h := List.getElem_rotate (l := C.arcs) (n := k) (k := i.1) (h := hiCr)
      exact h.trans (getElem_eq_of_eq _ _ (by simp [i', C.harcs_len]))
    have hgj : (C.arcs.rotate k)[j.1]'hjCr = C.arcs[j'.1]'(C.harcs_len.symm ▸ j'.2) := by
      have h := List.getElem_rotate (l := C.arcs) (n := k) (k := j.1) (h := hjCr)
      exact h.trans (getElem_eq_of_eq _ _ (by simp [j', C.harcs_len]))
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [hgi, hgj]; exact hp.1 (by change (U[i'.1]'i'.2).2 = (U[j'.1]'j'.2).2; rw [← hiU, ← hjU]; exact hs)
    · rw [hgi, hgj]; exact hp.2 (by change (U[i'.1]'i'.2).2 ≠ (U[j'.1]'j'.2).2; rw [← hiU, ← hjU]; exact hs)

/-- Helper: flattening `(arcs.map (fun A => (A.map M.t0).reverse)).reverse` equals
`(arcs.flatten.map M.t0).reverse`. -/
private lemma flatten_rev_arcs (M : Map) (L : List (List (Fin M.F))) :
    (L.map fun A => (A.map M.t0).reverse).reverse.flatten = (L.flatten.map M.t0).reverse := by
  induction L with
  | nil => simp
  | cons A rest ih =>
    simp [List.reverse_cons, List.flatten_append, ih, List.map_append, List.reverse_append]

/-- Realize `WStepNoZip.rev`: reverse the boundary cycle and apply `M.t0` to every flag (no change
to `M` or `K`). -/
def rev (C : CutData M U) : CutData M (wInv U) where
  hM := C.hM
  K := C.K
  hKt0 := C.hKt0
  hKt2 := C.hKt2
  hS_closed := C.hS_closed
  hS_chi := C.hS_chi
  arcs := (C.arcs.map fun A => (A.map M.t0).reverse).reverse
  harcs_len := by simp [wInv, C.harcs_len]
  harcs_ne := fun A hA => by
    simp only [List.mem_reverse, List.mem_map] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hBne := C.harcs_ne B hB
    intro hnil
    exact hBne (List.map_eq_nil_iff.mp (List.reverse_eq_nil_iff.mp hnil))
  hcycle_K := fun z hz => by
    rw [flatten_rev_arcs, List.mem_reverse, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [C.hKt0]; exact C.hcycle_K w hw
  hcycle_nd := by
    rw [flatten_rev_arcs, List.nodup_reverse]
    exact C.hcycle_nd.map C.hM.t0_injective
  hcycle_step := fun i => by
    have hfl : ((C.arcs.map fun A => (A.map M.t0).reverse).reverse).flatten =
        (C.bCycle.map M.t0).reverse := flatten_rev_arcs M C.arcs
    have hlen : ((C.bCycle.map M.t0).reverse).length = C.bCycle.length := by
      rw [List.length_reverse, List.length_map]
    have hi_lt : i.1 < C.bCycle.length := by rw [← hlen, ← hfl]; exact i.2
    have hpos : 0 < C.bCycle.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
    let p : Fin C.bCycle.length := ⟨(C.bCycle.length - 1 - (i.1 + 1) % C.bCycle.length), by omega⟩
    have hp_next : (p.1 + 1) % C.bCycle.length = C.bCycle.length - 1 - i.1 := by
      dsimp only [p]
      by_cases hlast : i.1 + 1 = C.bCycle.length
      · rw [hlast, Nat.mod_self, Nat.sub_zero]
        have : C.bCycle.length - 1 + 1 = C.bCycle.length := by omega
        rw [this, Nat.mod_self]; omega
      · have hlt : i.1 + 1 < C.bCycle.length := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : C.bCycle.length - 1 - (i.1 + 1) + 1 = C.bCycle.length - 1 - i.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hwo_p : (walkOut M C.hM C.K C.hKt2
        ⟨M.t0 C.bCycle[p.1], by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem p.2)⟩).1 =
        C.bCycle[C.bCycle.length - 1 - i.1]'(by omega) :=
      (C.walkOut_bCycle_step p).trans (by congr 1)
    have hget1 : (((C.arcs.map fun A => (A.map M.t0).reverse).reverse).flatten)[i.1]'i.2 =
        M.t0 (C.bCycle[C.bCycle.length - 1 - i.1]'(by omega)) := by
      simp only [hfl, List.getElem_reverse, List.getElem_map, List.length_map]
    have hget2 : (((C.arcs.map fun A => (A.map M.t0).reverse).reverse).flatten)[(i.1 + 1) % _]'
        (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) =
        M.t0 (C.bCycle[p.1]'p.2) := by
      simp only [hfl, List.getElem_reverse, List.getElem_map, List.length_map, List.length_reverse, p]
    have hm1 : C.K ((((C.arcs.map fun A => (A.map M.t0).reverse).reverse).flatten)[i.1]'i.2) = true := by
      rw [hget1, C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)
    have hm2 : C.K ((((C.arcs.map fun A => (A.map M.t0).reverse).reverse).flatten)[(i.1 + 1) % _]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))) = true := by
      rw [hget2, C.hKt0]; exact C.hcycle_K _ (List.getElem_mem p.2)
    have heq1 : slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨(((C.arcs.map fun A => (A.map M.t0).reverse).reverse).flatten)[i.1]'i.2, hm1⟩ =
        slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨M.t0 (C.bCycle[C.bCycle.length - 1 - i.1]'(by omega)),
           by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ :=
      congrArg _ (Subtype.ext hget1)
    have heq2 : slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨(((C.arcs.map fun A => (A.map M.t0).reverse).reverse).flatten)[(i.1 + 1) % _]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)), hm2⟩ =
        slitInr M C.hM C.K C.hKt0 C.hKt2
          ⟨M.t0 (C.bCycle[p.1]'p.2), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem p.2)⟩ :=
      congrArg _ (Subtype.ext hget2)
    refine (congrArg C.slitMap.faceStep heq1).trans (Eq.trans ?_ heq2.symm)
    change (C.slitMap).t1 ((C.slitMap).t0 _) = _
    rw [slit_t0_inr, slit_t1_inr]
    congr 1
    apply Subtype.ext
    have hinv := congrArg Subtype.val (walkOut_involutive C.hM C.K C.hKt2
      ⟨M.t0 (C.bCycle[p.1]'p.2), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem p.2)⟩)
    have harg : (⟨M.t0 (M.t0 (C.bCycle[C.bCycle.length - 1 - i.1]'(by omega))),
        by rw [C.hKt0, C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ : {z // C.K z = true}) =
        walkOut M C.hM C.K C.hKt2
          ⟨M.t0 (C.bCycle[p.1]'p.2), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem p.2)⟩ := by
      apply Subtype.ext
      change M.t0 (M.t0 _) = _
      rw [C.hM.t0_t0]
      exact hwo_p.symm
    rw [harg]
    exact hinv
  hcycle_cover := fun z hz => by
    simp only [flatten_rev_arcs, List.mem_reverse, List.mem_map]
    rcases C.hcycle_cover z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨?_, ⟨z, h1, rfl⟩⟩
      rintro ⟨w, hw, htw⟩
      have : w = M.t0 z := C.hM.t0_injective (by rw [htw, C.hM.t0_t0])
      exact h2 (this ▸ hw)
    · left
      refine ⟨⟨M.t0 z, h2, C.hM.t0_t0 z⟩, ?_⟩
      rintro ⟨w, hw, htw⟩
      exact h1 (C.hM.t0_injective htw ▸ hw)
  hpair := fun i j hlt hlab => by
    have hlenW : (wInv U).length = U.length := wInv_length U
    have hi_lt : i.1 < U.length := hlenW ▸ i.2
    have hj_lt : j.1 < U.length := hlenW ▸ j.2
    let i' : Fin U.length := ⟨U.length - 1 - i.1, by omega⟩
    let j' : Fin U.length := ⟨U.length - 1 - j.1, by omega⟩
    have hiW : (wInv U)[i.1]'i.2 = pInv (U[i'.1]'i'.2) := by
      simp only [wInv, List.getElem_reverse, List.getElem_map, List.length_map, i']
    have hjW : (wInv U)[j.1]'j.2 = pInv (U[j'.1]'j'.2) := by
      simp only [wInv, List.getElem_reverse, List.getElem_map, List.length_map, j']
    have hne' : i' ≠ j' := fun h => by
      have := congrArg Fin.val h; dsimp only [i', j'] at this; omega
    rw [hiW, hjW] at hlab ⊢
    simp only [pInv] at hlab ⊢
    have hp := C.pair_arcs_eq hne' hlab
    have hgi : ((C.arcs.map fun A => (A.map M.t0).reverse).reverse)[i.1]'(by simp [C.harcs_len, hi_lt]) =
        ((C.arcs[i'.1]'(C.harcs_len.symm ▸ i'.2)).map M.t0).reverse := by
      simp [i', C.harcs_len]
    have hgj : ((C.arcs.map fun A => (A.map M.t0).reverse).reverse)[j.1]'(by simp [C.harcs_len, hj_lt]) =
        ((C.arcs[j'.1]'(C.harcs_len.symm ▸ j'.2)).map M.t0).reverse := by
      simp [j', C.harcs_len]
    simp only [hgi, hgj]
    constructor
    · intro hsign
      have hsign' : (U[i'.1]'i'.2).2 = (U[j'.1]'j'.2).2 := by
        cases h1 : (U[i'.1]'i'.2).2 <;> cases h2 : (U[j'.1]'j'.2).2 <;> simp_all
      rw [hp.1 hsign', List.map_reverse, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro z _; simp only [Function.comp_apply]; exact C.hM.t0_t2 z
    · intro hsign
      have hsign' : (U[i'.1]'i'.2).2 ≠ (U[j'.1]'j'.2).2 := fun h => hsign (congrArg (!·) h)
      rw [hp.2 hsign']
      simp only [List.map_reverse, List.reverse_reverse, List.map_map]
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply]
      rw [C.hM.t0_t0, C.hM.t0_t2, C.hM.t0_t0]

/-- Realize `WStepNoZip.rename`: relabeling/sign-flipping changes nothing in `M`, `K`, or `arcs`. -/
def rename (C : CutData M U) (f : ℕ → ℕ) (σ : ℕ → Bool)
    (hf : ∀ x ∈ U, ∀ y ∈ U, f x.1 = f y.1 → x.1 = y.1) :
    CutData M (U.map fun x => (f x.1, xor x.2 (σ x.1))) where
  hM := C.hM
  K := C.K
  hKt0 := C.hKt0
  hKt2 := C.hKt2
  hS_closed := C.hS_closed
  hS_chi := C.hS_chi
  arcs := C.arcs
  harcs_len := by simp [C.harcs_len]
  harcs_ne := C.harcs_ne
  hcycle_K := C.hcycle_K
  hcycle_nd := C.hcycle_nd
  hcycle_step := C.hcycle_step
  hcycle_cover := C.hcycle_cover
  hpair := fun i j hlt hlab => by
    have hi_lt : i.1 < U.length := by simpa using i.2
    have hj_lt : j.1 < U.length := by simpa using j.2
    simp only [List.getElem_map] at hlab ⊢
    have hlab' : (U[i.1]'hi_lt).1 = (U[j.1]'hj_lt).1 := hf _ (List.getElem_mem hi_lt) _ (List.getElem_mem hj_lt) hlab
    have hp := C.hpair ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hlt hlab'
    rw [hlab']
    constructor
    · intro hsign
      have hsign' : (U[i.1]'hi_lt).2 = (U[j.1]'hj_lt).2 := by
        cases h1 : (U[i.1]'hi_lt).2 <;> cases h2 : (U[j.1]'hj_lt).2 <;> cases h3 : σ (U[j.1]'hj_lt).1 <;> simp_all
      exact hp.1 hsign'
    · intro hsign
      have hsign' : (U[i.1]'hi_lt).2 ≠ (U[j.1]'hj_lt).2 := fun h => hsign (by rw [h])
      exact hp.2 hsign'

/-- Realize `WStep.zip`: remove the adjacent opposite-sign pair `(a, b) :: (a, !b)` from `K` (no
change to `M`). -/
noncomputable def zip {R : List PLetter} {a : ℕ} {b : Bool}
    (C : CutData M ((a, b) :: (a, !b) :: R)) (hR : R ≠ []) (_ha : countLab R a = 0) :
    CutData M R := by
  classical
  have hlen_ge2 : 2 ≤ C.arcs.length := by rw [C.harcs_len]; simp
  let A₀ := C.arcs[0]'(by omega)
  let A₁ := C.arcs[1]'(by omega)
  let rest := C.arcs.drop 2
  have harcs_eq : C.arcs = A₀ :: A₁ :: rest := by
    match h : C.arcs with
    | [] => simp [h] at hlen_ge2
    | [_] => simp [h] at hlen_ge2
    | x :: y :: zs => simp [A₀, A₁, rest, h]
  have hA1_eq : A₁ = (A₀.map (fun z => M.t0 (M.t2 z))).reverse := by
    have hp := C.hpair ⟨0, by simp⟩ ⟨1, by simp⟩ (show (⟨0, by simp⟩ : Fin _) < ⟨1, by simp⟩ from by simp) rfl
    exact hp.2 (fun h => by cases b <;> cases h)
  have hrest_len : rest.length = R.length := by
    have h := C.harcs_len; rw [harcs_eq] at h; simpa using h
  have hrest_ne : ∀ B ∈ rest, B ≠ [] := fun B hB =>
    C.harcs_ne B (by rw [harcs_eq]; simp [hB])
  have hrest_fl_ne : rest.flatten ≠ [] := by
    have hpos : 0 < rest.length := by rw [hrest_len]; exact List.length_pos_of_ne_nil hR
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨B, Bs, hB⟩
    have hBne := hrest_ne B (by rw [hB]; simp)
    intro hnil; rw [hB, List.flatten_cons] at hnil
    exact hBne (List.append_eq_nil_iff.mp hnil).1
  have hA0_ne : A₀ ≠ [] := C.harcs_ne A₀ (by rw [harcs_eq]; simp)
  have hrest_pos : 0 < rest.flatten.length := List.length_pos_of_ne_nil hrest_fl_ne
  have hA0_pos : 0 < A₀.length := List.length_pos_of_ne_nil hA0_ne
  have hA1_len : A₁.length = A₀.length := by rw [hA1_eq]; simp
  let inA0 : Fin M.F → Bool := fun z => decide (∃ u ∈ A₀, M.SameEdge u z)
  let K' : Fin M.F → Bool := fun z => C.K z && !inA0 z
  have hK't0 : ∀ z, K' (M.t0 z) = K' z := fun z => by
    have hiff : (∃ u ∈ A₀, M.SameEdge u (M.t0 z)) ↔ (∃ u ∈ A₀, M.SameEdge u z) :=
      ⟨fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (M.sameEdge_t0 z).symm⟩,
       fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (M.sameEdge_t0 z)⟩⟩
    simp only [K', C.hKt0, inA0, hiff]
  have hK't2 : ∀ z, K' (M.t2 z) = K' z := fun z => by
    have hiff : (∃ u ∈ A₀, M.SameEdge u (M.t2 z)) ↔ (∃ u ∈ A₀, M.SameEdge u z) :=
      ⟨fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (M.sameEdge_t2 z).symm⟩,
       fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (M.sameEdge_t2 z)⟩⟩
    simp only [K', C.hKt2, inA0, hiff]
  have hbc_eq : C.arcs.flatten = A₀ ++ A₁ ++ rest.flatten := by
    rw [harcs_eq]; simp [List.append_assoc]
  have hbc_len : C.arcs.flatten.length = A₀.length + A₁.length + rest.flatten.length := by
    rw [hbc_eq, List.length_append, List.length_append]
  have hbc_len' : C.bCycle.length = A₀.length + A₁.length + rest.flatten.length := hbc_len
  have hnd_all : (A₀ ++ A₁ ++ rest.flatten).Nodup := hbc_eq ▸ C.hcycle_nd
  have hrest_nd : rest.flatten.Nodup := (List.nodup_append.mp hnd_all).2.1
  have hndA0 : A₀.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hdisj01 : ∀ x ∈ A₀, x ∉ A₁ := fun x hx h1 =>
    (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 x hx x h1 rfl
  have hrest_not_inA0 : ∀ z ∈ rest.flatten, inA0 z = false := by
    intro z hz
    simp only [inA0, decide_eq_false_iff_not]
    rintro ⟨u, hu, hse⟩
    have hu_bc : u ∈ C.arcs.flatten := by rw [hbc_eq]; simp [hu]
    have hz_bc : z ∈ C.arcs.flatten := by rw [hbc_eq]; simp [hz]
    have hdisj_A0 : z ∉ A₀ := fun h => (List.nodup_append.mp hnd_all).2.2 z (List.mem_append_left A₁ h) z hz rfl
    have hdisj_A1 : z ∉ A₁ := fun h => (List.nodup_append.mp hnd_all).2.2 z (List.mem_append_right A₀ h) z hz rfl
    rcases (M.sameEdge_iff C.hM).mp hse with rfl | rfl | rfl | rfl
    · exact hdisj_A0 hu
    · rcases C.hcycle_cover u (C.hcycle_K u hu_bc) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno hz_bc
      · exact hno hu_bc
    · have hmemA1 : M.t0 (M.t2 u) ∈ C.arcs.flatten := by
        rw [hbc_eq, hA1_eq]; simp; right; left; exact ⟨u, hu, rfl⟩
      rcases C.hcycle_cover (M.t2 u) (C.hcycle_K _ hz_bc) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno hmemA1
      · exact hno hz_bc
    · exact hdisj_A1 (by rw [hA1_eq, List.mem_reverse, List.mem_map]; exact ⟨u, hu, rfl⟩)
  have hK'_cover : ∀ z : Fin M.F, K' z = true →
      (z ∈ rest.flatten ∧ M.t0 z ∉ rest.flatten) ∨ (z ∉ rest.flatten ∧ M.t0 z ∈ rest.flatten) := by
    intro z hz
    simp only [K', Bool.and_eq_true, Bool.not_eq_true'] at hz
    have hnotA0 : ∀ w, w ∈ A₀ ∨ w ∈ A₁ → w ≠ z ∧ w ≠ M.t0 z := by
      intro w hw
      have hwin : inA0 w = true := by
        simp only [inA0, decide_eq_true_eq]
        rcases hw with h | h
        · exact ⟨w, h, M.sameEdge_refl w⟩
        · rw [hA1_eq, List.mem_reverse, List.mem_map] at h
          obtain ⟨u, hu, rfl⟩ := h
          exact ⟨u, hu, (M.sameEdge_t2 u).trans (M.sameEdge_t0 _)⟩
      refine ⟨(fun h => by rw [h, hz.2] at hwin; cases hwin),
              (fun h => by
                have h2 : inA0 (M.t0 z) = false := by
                  have := hK't0 z; simp [K', hz.1, hz.2, C.hKt0] at this; exact this
                rw [h, h2] at hwin; cases hwin)⟩
    rcases C.hcycle_cover z hz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [hbc_eq, List.mem_append, List.mem_append] at h1
      refine ⟨?_, fun h => h2 (by rw [hbc_eq]; simp [h])⟩
      rcases h1 with (h | h) | h
      · exact absurd rfl (hnotA0 z (Or.inl h)).1
      · exact absurd rfl (hnotA0 z (Or.inr h)).1
      · exact h
    · right
      rw [hbc_eq, List.mem_append, List.mem_append] at h2
      refine ⟨fun h => h1 (by rw [hbc_eq]; simp [h]), ?_⟩
      rcases h2 with (h | h) | h
      · exact absurd rfl (hnotA0 (M.t0 z) (Or.inl h)).2
      · exact absurd rfl (hnotA0 (M.t0 z) (Or.inr h)).2
      · exact h
  have hK'_rest : ∀ z ∈ rest.flatten, K' z = true := fun z hz => by
    simp only [K', Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨C.hcycle_K z (by rw [hbc_eq]; simp [hz]), hrest_not_inA0 z hz⟩
  have hK'_imp_K : ∀ z, K' z = true → C.K z = true := fun z h => by simp [K'] at h; exact h.1
  have hwo_eq_of_hit : ∀ x : { z : Fin M.F // K' z = true },
      K' (walkOut M C.hM C.K C.hKt2 ⟨x.1, hK'_imp_K x.1 x.2⟩).1 = true →
      (walkOut M C.hM K' hK't2 x).1 = (walkOut M C.hM C.K C.hKt2 ⟨x.1, hK'_imp_K x.1 x.2⟩).1 := by
    intro x hhit'
    let k := walkOutSteps M C.hM C.K ⟨x.1, hK'_imp_K x.1 x.2⟩
    have hk_pos : 1 ≤ k := walkOutSteps_pos C.hM C.K _
    have hk_hit : K' (M.vertexStep^[k] x.1) = true := by
      have h1 : M.vertexStep^[k] x.1 = M.t2 (walkOut M C.hM C.K C.hKt2 ⟨x.1, hK'_imp_K x.1 x.2⟩).1 := by
        have hk' : (k - 1) + 1 = k := by omega
        conv_lhs => rw [← hk', Function.iterate_succ_apply']
        rfl
      rw [h1, hK't2]; exact hhit'
    have hkeq : walkOutSteps M C.hM K' x = k := by
      apply le_antisymm
      · exact Nat.find_min' _ ⟨hk_pos, hk_hit⟩
      · by_contra hlt; push Not at hlt
        have hmin := walkOutSteps_min C.hM C.K ⟨x.1, hK'_imp_K x.1 x.2⟩ (walkOutSteps_pos C.hM K' x) hlt
        rw [hK'_imp_K _ (walkOutSteps_hit C.hM K' x)] at hmin; cases hmin
    change M.t1 (M.vertexStep^[walkOutSteps M C.hM K' x - 1] x.1) = M.t1 (M.vertexStep^[k - 1] x.1)
    rw [hkeq]
  have hget_A0 : ∀ (r : ℕ) (hr : r < A₀.length), C.arcs.flatten[r]'(by omega) = A₀[r]'hr := fun r hr => by
    simp only [hbc_eq, List.append_assoc, List.getElem_append_left hr]
  have hget_A1 : ∀ (r : ℕ) (hr : r < A₀.length),
      C.arcs.flatten[A₀.length + r]'(by omega) = M.t0 (M.t2 (A₀[A₀.length - 1 - r]'(by omega))) := fun r hr => by
    have h1 : C.arcs.flatten = A₀ ++ (A₁ ++ rest.flatten) := by rw [hbc_eq, List.append_assoc]
    simp only [h1, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem_append_left (show r < A₁.length by omega)]
    simp only [hA1_eq, List.getElem_reverse, List.getElem_map, List.length_map, List.length_reverse]
  have hget_rest : ∀ (r : ℕ) (hr : r < rest.flatten.length),
      C.arcs.flatten[A₀.length + A₁.length + r]'(by omega) = rest.flatten[r]'hr := fun r hr => by
    have hge : (A₀ ++ A₁).length ≤ A₀.length + A₁.length + r := by simp
    simp only [hbc_eq, List.getElem_append_right hge]
    exact getElem_eq_of_eq _ _ (by simp)
  -- `walkOut_K'` at the last element of `rest.flatten` jumps over `A₀ ++ A₁` to `rest.flatten[0]`.
  let z_last := rest.flatten[rest.flatten.length - 1]'(by omega)
  let z_first := rest.flatten[0]'hrest_pos
  have hwo_last : (walkOut M C.hM K' hK't2
      ⟨M.t0 z_last, by rw [hK't0]; exact hK'_rest _ (List.getElem_mem _)⟩).1 = z_first := by
    have hstep1 : (walkOut M C.hM C.K C.hKt2
        ⟨M.t0 z_last, by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp [z_last])⟩).1 = A₀[0]'hA0_pos := by
      have h := C.walkOut_bCycle_step ⟨C.bCycle.length - 1, by omega⟩
      have hl : C.arcs.flatten[C.bCycle.length - 1]'(by omega) = z_last := by
        have h1 := hget_rest (rest.flatten.length - 1) (by omega)
        exact (getElem_eq_of_eq _ _ (by omega)).trans h1
      have hm : (C.bCycle.length - 1 + 1) % C.bCycle.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have harg : (⟨M.t0 z_last, by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp [z_last])⟩ : {z // C.K z = true}) =
          ⟨M.t0 (C.bCycle[C.bCycle.length - 1]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ :=
        Subtype.ext (congrArg M.t0 hl.symm)
      rw [harg, h]
      exact (getElem_eq_of_eq _ _ hm).trans (hget_A0 0 hA0_pos)
    have hstep2 : (walkOut M C.hM C.K C.hKt2
        ⟨M.t2 (A₀[0]'hA0_pos), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩).1 = z_first := by
      have h := C.walkOut_bCycle_step ⟨A₀.length + A₁.length - 1, by omega⟩
      have hl : C.arcs.flatten[A₀.length + A₁.length - 1]'(by omega) = M.t0 (M.t2 (A₀[0]'hA0_pos)) := by
        have h1 := hget_A1 (A₀.length - 1) (by omega)
        refine (getElem_eq_of_eq _ _ (by omega)).trans (h1.trans ?_)
        congr 2; exact getElem_eq_of_eq _ _ (by omega)
      have hm : (A₀.length + A₁.length - 1 + 1) % C.bCycle.length = A₀.length + A₁.length := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
      have harg : (⟨M.t2 (A₀[0]'hA0_pos), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩ : {z // C.K z = true}) =
          ⟨M.t0 (C.bCycle[A₀.length + A₁.length - 1]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ := by
        apply Subtype.ext; change M.t2 _ = M.t0 (C.arcs.flatten[_]'_); rw [hl, C.hM.t0_t0]
      rw [harg, h]
      exact (getElem_eq_of_eq _ _ hm).trans (by simpa using hget_rest 0 hrest_pos)
    let px1 : {z // C.K z = true} := ⟨M.t0 z_last, by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp [z_last])⟩
    let px2 : {z // C.K z = true} := ⟨M.t2 (A₀[0]'hA0_pos), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
    let k1 := walkOutSteps M C.hM C.K px1
    let k2 := walkOutSteps M C.hM C.K px2
    have hk1 : 1 ≤ k1 := walkOutSteps_pos C.hM C.K px1
    have hk2 : 1 ≤ k2 := walkOutSteps_pos C.hM C.K px2
    have hv1 : M.vertexStep^[k1] (M.t0 z_last) = M.t2 (A₀[0]'hA0_pos) := by
      have hk1' : (k1 - 1) + 1 = k1 := by omega
      conv_lhs => rw [← hk1', Function.iterate_succ_apply']
      exact congrArg M.t2 hstep1
    have hv2 : M.vertexStep^[k2] (M.t2 (A₀[0]'hA0_pos)) = M.t2 z_first := by
      have hk2' : (k2 - 1) + 1 = k2 := by omega
      conv_lhs => rw [← hk2', Function.iterate_succ_apply']
      exact congrArg M.t2 hstep2
    have hsum_v : M.vertexStep^[k1 + k2] (M.t0 z_last) = M.t2 z_first := by
      rw [Nat.add_comm, Function.iterate_add_apply, hv1, hv2]
    have hk'_eq : walkOutSteps M C.hM K' ⟨M.t0 z_last, by rw [hK't0]; exact hK'_rest _ (List.getElem_mem _)⟩ = k1 + k2 := by
      apply le_antisymm
      · refine Nat.find_min' _ ⟨by omega, ?_⟩
        rw [hsum_v, hK't2]; exact hK'_rest _ (List.getElem_mem _)
      · by_contra hlt; push Not at hlt
        let j := walkOutSteps M C.hM K' ⟨M.t0 z_last, by rw [hK't0]; exact hK'_rest _ (List.getElem_mem _)⟩
        have hj_pos : 1 ≤ j := walkOutSteps_pos C.hM K' _
        have hj_hit : K' (M.vertexStep^[j] (M.t0 z_last)) = true := walkOutSteps_hit C.hM K' _
        by_cases hj1 : j < k1
        · have hm := walkOutSteps_min C.hM C.K px1 hj_pos hj1; rw [hK'_imp_K _ hj_hit] at hm; cases hm
        · by_cases hjeq : j = k1
          · rw [hjeq, hv1, hK't2] at hj_hit
            have hin : inA0 (A₀[0]'hA0_pos) = true := by
              simp only [inA0, decide_eq_true_eq]; exact ⟨A₀[0]'hA0_pos, List.getElem_mem hA0_pos, M.sameEdge_refl _⟩
            simp [K', hin] at hj_hit
          · have hm := walkOutSteps_min C.hM C.K px2 (j := j - k1) (by omega) (by omega)
            have hrew : M.vertexStep^[j - k1] px2.1 = M.vertexStep^[j] (M.t0 z_last) := by
              change M.vertexStep^[j - k1] (M.t2 (A₀[0]'hA0_pos)) = _
              rw [← hv1, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
            rw [hrew, hK'_imp_K _ hj_hit] at hm; cases hm
    change M.t1 (M.vertexStep^[walkOutSteps M C.hM K' _ - 1] (M.t0 z_last)) = z_first
    rw [hk'_eq]
    have hsucc : M.vertexStep^[k1 + k2] (M.t0 z_last) = M.t2 (M.t1 (M.vertexStep^[k1 + k2 - 1] (M.t0 z_last))) := by
      have h' : (k1 + k2 - 1) + 1 = k1 + k2 := by omega
      conv_lhs => rw [← h', Function.iterate_succ_apply']
      rfl
    exact C.hM.t2_injective (hsucc.symm.trans hsum_v)
  have hS'_closed : (M.slit C.hM K' hK't0 hK't2).IsClosed := by
    refine slit_isClosed_of_inl_connected C.hM K' hK't0 hK't2 fun u v => ?_
    refine eqvGen_map' id (fun x y hxy => ?_) (slit_inl_connected C.hM C.K C.hKt0 C.hKt2 C.hS_closed u v)
    rcases hxy with rfl | rfl | ⟨hKx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by simp [K', hKx], rfl⟩)
  have hstep' : ∀ i : Fin rest.flatten.length,
      let S' := M.slit C.hM K' hK't0 hK't2
      let z := rest.flatten[i.1]'i.2
      let z' := rest.flatten[(i.1 + 1) % rest.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
      S'.faceStep (slitInr M C.hM K' hK't0 hK't2 ⟨z, hK'_rest z (List.getElem_mem i.2)⟩) =
        slitInr M C.hM K' hK't0 hK't2 ⟨z', hK'_rest z' (List.getElem_mem _)⟩ := by
    intro i
    change (M.slit C.hM K' hK't0 hK't2).t1 ((M.slit C.hM K' hK't0 hK't2).t0 _) = _
    rw [slit_t0_inr, slit_t1_inr]; congr 1; apply Subtype.ext
    by_cases hlast : i.1 + 1 = rest.flatten.length
    · have hi_eq : i.1 = rest.flatten.length - 1 := by omega
      have hmod : (i.1 + 1) % rest.flatten.length = 0 := by rw [hlast, Nat.mod_self]
      have hz1 : rest.flatten[i.1]'i.2 = z_last := getElem_eq_of_eq _ _ hi_eq
      have hz2 : rest.flatten[(i.1 + 1) % rest.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) = z_first :=
        getElem_eq_of_eq _ _ hmod
      have harg : (⟨M.t0 (rest.flatten[i.1]'i.2), by rw [hK't0]; exact hK'_rest _ (List.getElem_mem i.2)⟩ : {z // K' z = true}) =
          ⟨M.t0 z_last, by rw [hK't0]; exact hK'_rest _ (List.getElem_mem _)⟩ :=
        Subtype.ext (congrArg M.t0 hz1)
      rw [harg]; exact hwo_last.trans hz2.symm
    · have hlt : i.1 + 1 < rest.flatten.length := by omega
      have hmod : (i.1 + 1) % rest.flatten.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
      let idx : Fin C.arcs.flatten.length := ⟨A₀.length + A₁.length + i.1, by omega⟩
      have hwoK : (walkOut M C.hM C.K C.hKt2
          ⟨M.t0 (rest.flatten[i.1]'i.2), by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩).1 =
          rest.flatten[i.1 + 1]'hlt := by
        have h := C.walkOut_bCycle_step idx
        have harg : (⟨M.t0 (rest.flatten[i.1]'i.2), by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩ : {z // C.K z = true}) =
            ⟨M.t0 (C.bCycle[idx.1]'idx.2), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem idx.2)⟩ :=
          Subtype.ext (congrArg M.t0 (hget_rest i.1 i.2).symm)
        rw [harg, h]
        have hm : (idx.1 + 1) % C.arcs.flatten.length = A₀.length + A₁.length + (i.1 + 1) := by
          dsimp only [idx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact (getElem_eq_of_eq _ _ hm).trans (hget_rest (i.1 + 1) hlt)
      have hhit' : K' (walkOut M C.hM C.K C.hKt2
          ⟨M.t0 (rest.flatten[i.1]'i.2), by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩).1 = true := by
        rw [hwoK]; exact hK'_rest _ (List.getElem_mem hlt)
      refine ((hwo_eq_of_hit ⟨M.t0 (rest.flatten[i.1]'i.2), by rw [hK't0]; exact hK'_rest _ (List.getElem_mem i.2)⟩ hhit').trans hwoK).trans ?_
      exact getElem_eq_of_eq _ _ hmod.symm
  -- Compute `S'.eulerChar = 2` using `kFlags_one_sector` and `kFlags_two_sector`!
  have h1face' : ∀ x y : { z : Fin M.F // K' z = true },
      (M.slit C.hM K' hK't0 hK't2).SameFace
        (slitInr M C.hM K' hK't0 hK't2 x) (slitInr M C.hM K' hK't0 hK't2 y) := by
    let S' := M.slit C.hM K' hK't0 hK't2
    have hiter' : ∀ (i : Fin rest.flatten.length) (m : ℕ),
        S'.faceStep^[m] (slitInr M C.hM K' hK't0 hK't2 ⟨rest.flatten[i.1]'i.2, hK'_rest _ (List.getElem_mem i.2)⟩) =
        slitInr M C.hM K' hK't0 hK't2
          ⟨rest.flatten[(i.1 + m) % rest.flatten.length]'(Nat.mod_lt _ hrest_pos), hK'_rest _ (List.getElem_mem _)⟩ := by
      intro i m; induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.add_zero]
        congr 1; apply Subtype.ext; exact getElem_eq_of_eq _ _ (Nat.mod_eq_of_lt i.2).symm
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        let j : Fin rest.flatten.length := ⟨(i.1 + m) % rest.flatten.length, Nat.mod_lt _ hrest_pos⟩
        refine (hstep' j).trans ?_
        congr 1; apply Subtype.ext
        exact getElem_eq_of_eq _ _ (by dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
    have hmem : ∀ w : { z : Fin M.F // K' z = true },
        ∃ i : Fin rest.flatten.length,
          S'.SameFace (slitInr M C.hM K' hK't0 hK't2 w)
            (slitInr M C.hM K' hK't0 hK't2 ⟨rest.flatten[i.1]'i.2, hK'_rest _ (List.getElem_mem i.2)⟩) := by
      intro w
      rcases hK'_cover w.1 w.2 with ⟨hw, _⟩ | ⟨_, htw⟩
      · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
        refine ⟨⟨i, hi⟩, ?_⟩
        have hsub : w = ⟨rest.flatten[i]'hi, hK'_rest _ (List.getElem_mem hi)⟩ := Subtype.ext hget.symm
        rw [hsub]; exact S'.sameFace_refl _
      · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp htw
        refine ⟨⟨i, hi⟩, ?_⟩
        have hsub : (⟨M.t0 w.1, by rw [hK't0]; exact w.2⟩ : {z // K' z = true}) =
            ⟨rest.flatten[i]'hi, hK'_rest _ (List.getElem_mem hi)⟩ := Subtype.ext hget.symm
        change S'.SameFace _ (slitInr M C.hM K' hK't0 hK't2 ⟨rest.flatten[i]'hi, _⟩)
        rw [← hsub, ← slit_t0_inr C.hM K' hK't0 hK't2 w]; exact S'.sameFace_t0 _
    intro x y
    obtain ⟨ix, hix⟩ := hmem x
    obtain ⟨iy, hiy⟩ := hmem y
    let d := (iy.1 + rest.flatten.length - ix.1) % rest.flatten.length
    have hmod : (ix.1 + d) % rest.flatten.length = iy.1 := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : ix.1 + (iy.1 + rest.flatten.length - ix.1) = iy.1 + rest.flatten.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt iy.2]
    have hsf := sameFace_faceStep_iter S'
      (slitInr M C.hM K' hK't0 hK't2 ⟨rest.flatten[ix.1]'ix.2, hK'_rest _ (List.getElem_mem ix.2)⟩) d
    rw [hiter' ix d] at hsf
    have hsub : (⟨rest.flatten[(ix.1 + d) % rest.flatten.length]'(Nat.mod_lt _ hrest_pos),
        hK'_rest _ (List.getElem_mem _)⟩ : {z // K' z = true}) =
        ⟨rest.flatten[iy.1]'iy.2, hK'_rest _ (List.getElem_mem iy.2)⟩ :=
      Subtype.ext (getElem_eq_of_eq _ _ hmod)
    rw [hsub] at hsf
    exact hix.trans (hsf.trans hiy.symm)
  have hS'_chi : (M.slit C.hM K' hK't0 hK't2).eulerChar = 2 := by
    let x₀' : { z : Fin M.F // K' z = true } := ⟨rest.flatten[0]'hrest_pos, hK'_rest _ (List.getElem_mem _)⟩
    have hchi' := slit_eulerChar C.hM K' hK't0 hK't2 hS'_closed x₀' (h1face' x₀')
    have hle2 := Map.eulerChar_le_two hS'_closed
    have hchiM := C.map_eulerChar_eq (by simp)
    have hrest_len_eq : rest.flatten.length = 2 * kEdgeCount M K' := by
      have h4 := card_kFlags_eq_four_mul C.hM K' hK't0 hK't2
      let f : Bool × Fin rest.flatten.length → { z : Fin M.F // K' z = true } := fun ⟨b, i⟩ =>
        if b then ⟨rest.flatten[i.1]'i.2, hK'_rest _ (List.getElem_mem i.2)⟩
        else ⟨M.t0 (rest.flatten[i.1]'i.2), by rw [hK't0]; exact hK'_rest _ (List.getElem_mem i.2)⟩
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
          have hval := congrArg Subtype.val heq
          cases b₁ <;> cases b₂ <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at hval
          · have h1 := C.hM.t0_injective hval
            exact Prod.ext rfl (Fin.ext ((List.nodup_iff_injective_getElem.mp hrest_nd) h1 |> congrArg Fin.val))
          · exfalso
            have hm1 : rest.flatten[i₂.1]'i₂.2 ∈ rest.flatten := List.getElem_mem i₂.2
            have hm2 : M.t0 (rest.flatten[i₂.1]'i₂.2) ∈ rest.flatten := by rw [← hval, C.hM.t0_t0]; exact List.getElem_mem i₁.2
            rcases hK'_cover _ (hK'_rest _ hm1) with ⟨_, hno⟩ | ⟨hno, _⟩
            · exact hno hm2
            · exact hno hm1
          · exfalso
            have hm1 : rest.flatten[i₁.1]'i₁.2 ∈ rest.flatten := List.getElem_mem i₁.2
            have hm2 : M.t0 (rest.flatten[i₁.1]'i₁.2) ∈ rest.flatten := by rw [hval, C.hM.t0_t0]; exact List.getElem_mem i₂.2
            rcases hK'_cover _ (hK'_rest _ hm1) with ⟨_, hno⟩ | ⟨hno, _⟩
            · exact hno hm2
            · exact hno hm1
          · exact Prod.ext rfl (Fin.ext ((List.nodup_iff_injective_getElem.mp hrest_nd) hval |> congrArg Fin.val))
        · rintro ⟨z, hz⟩
          rcases hK'_cover z hz with ⟨hm, _⟩ | ⟨_, hm⟩
          · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
            exact ⟨(true, ⟨i, hi⟩), Subtype.ext hget⟩
          · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
            exact ⟨(false, ⟨i, hi⟩), Subtype.ext (by simp [f, hget, C.hM.t0_t0])⟩
      have hc := Nat.card_congr (Equiv.ofBijective f hbij)
      rw [Nat.card_prod, (show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]), Nat.card_fin] at hc
      omega
    have hE_diff : kEdgeCount M C.K = kEdgeCount M K' + A₀.length := by
      have h1 := C.bCycle_length_eq; omega
    -- Local helper: for `r + 1 < A₀.length`, `kFlags_two_sector` applies at `M.t0 A₀[r]` and `M.t2 A₀[r+1]`!
    have hint_kflags : ∀ (r : ℕ) (hr : r + 1 < A₀.length) (z : Fin M.F),
        M.SameVertex (M.t0 (A₀[r]'(by omega))) z → C.K z = true →
        z = M.t0 (A₀[r]'(by omega)) ∨ z = M.t2 (M.t0 (A₀[r]'(by omega))) ∨
        z = M.t2 (A₀[r + 1]'hr) ∨ z = A₀[r + 1]'hr := by
      intro r hr z hsv hKz
      let px : {w // C.K w = true} := ⟨M.t0 (A₀[r]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
      let py : {w // C.K w = true} := ⟨M.t2 (A₀[r + 1]'hr), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
      have hxy : (walkOut M C.hM C.K C.hKt2 px).1 = M.t2 py.1 := by
        have h := C.walkOut_bCycle_step ⟨r, by omega⟩
        dsimp only at h
        have harg : px = ⟨M.t0 (C.bCycle[r]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ :=
          Subtype.ext (congrArg M.t0 (hget_A0 r (by omega)).symm)
        rw [harg, h, C.hM.t2_t2]
        exact (getElem_eq_of_eq _ _ (Nat.mod_eq_of_lt (by omega))).trans (hget_A0 (r + 1) hr)
      have hyx : (walkOut M C.hM C.K C.hKt2 py).1 = M.t2 px.1 := by
        let idx1 : Fin C.bCycle.length := ⟨A₀.length + (A₀.length - 2 - r), by omega⟩
        have h := C.walkOut_bCycle_step idx1
        have h1 : C.arcs.flatten[idx1.1]'idx1.2 = M.t0 (M.t2 (A₀[r + 1]'hr)) :=
          (hget_A1 (A₀.length - 2 - r) (by omega)).trans (by congr 2; exact getElem_eq_of_eq _ _ (by omega))
        have h2 : C.arcs.flatten[(idx1.1 + 1) % C.bCycle.length]'(Nat.mod_lt _ (by omega)) = M.t0 (M.t2 (A₀[r]'(by omega))) :=
          (getElem_eq_of_eq _ _ (by dsimp only [idx1]; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans
            ((hget_A1 (A₀.length - 1 - r) (by omega)).trans (by congr 2; exact getElem_eq_of_eq _ _ (by omega)))
        have harg : py = ⟨M.t0 (C.bCycle[idx1.1]'idx1.2), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem idx1.2)⟩ := by
          apply Subtype.ext; change M.t2 _ = M.t0 (C.arcs.flatten[idx1.1]'idx1.2); rw [h1, C.hM.t0_t0]
        rw [harg, h, h2, C.hM.t0_t2]
      have h4 := kFlags_two_sector C.hM C.K C.hKt2 px py hxy hyx z hsv hKz
      simpa only [px, py, C.hM.t2_t2] using h4
    have htip_kflags : ∀ (z : Fin M.F),
        M.SameVertex (M.t0 (A₀[A₀.length - 1]'(by omega))) z → C.K z = true →
        z = M.t0 (A₀[A₀.length - 1]'(by omega)) ∨ z = M.t2 (M.t0 (A₀[A₀.length - 1]'(by omega))) := by
      intro z hsv hKz
      let px : {w // C.K w = true} := ⟨M.t0 (A₀[A₀.length - 1]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
      have hxx : (walkOut M C.hM C.K C.hKt2 px).1 = M.t2 px.1 := by
        have h := C.walkOut_bCycle_step ⟨A₀.length - 1, by omega⟩
        dsimp only at h
        have harg : px = ⟨M.t0 (C.bCycle[A₀.length - 1]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ :=
          Subtype.ext (congrArg M.t0 (hget_A0 (A₀.length - 1) (by omega)).symm)
        rw [harg, h]
        have hm : (A₀.length - 1 + 1) % C.bCycle.length = A₀.length + 0 := by
          rw [Nat.sub_add_cancel hA0_pos, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        exact (getElem_eq_of_eq _ _ hm).trans ((hget_A1 0 hA0_pos).trans (by
          rw [C.hM.t0_t2]
          change M.t2 (M.t0 (A₀[A₀.length - 1 - 0]'(by omega))) = M.t2 (M.t0 (C.arcs.flatten[A₀.length - 1]'(by omega)))
          rw [hget_A0 (A₀.length - 1) (by omega)]; rfl))
      exact kFlags_one_sector C.hM C.K C.hKt2 px hxx z hsv hKz
    have hno_edge_coll : ∀ p q : Fin A₀.length, p ≠ q → ¬ M.SameEdge (A₀[p.1]'p.2) (A₀[q.1]'q.2) := by
      intro p q hpq hse
      rcases (M.sameEdge_iff C.hM).mp hse with h | h | h | h
      · exact hpq (Fin.ext ((List.nodup_iff_injective_getElem.mp hndA0) h.symm |> congrArg Fin.val))
      · rcases C.hcycle_cover (A₀[p.1]'p.2) (C.hcycle_K _ (by rw [hbc_eq]; simp)) with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact hno (h ▸ (by rw [hbc_eq]; simp : A₀[q.1]'q.2 ∈ C.arcs.flatten))
        · exact hno (by rw [hbc_eq]; simp)
      · have hm1 : M.t0 (M.t2 (A₀[p.1]'p.2)) ∈ C.arcs.flatten := by
          rw [hbc_eq, hA1_eq]; simp; right; left; exact ⟨A₀[p.1]'p.2, List.getElem_mem p.2, rfl⟩
        rcases C.hcycle_cover (A₀[q.1]'q.2) (C.hcycle_K _ (by rw [hbc_eq]; simp)) with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact hno (by rw [h]; exact hm1)
        · exact hno (by rw [hbc_eq]; simp)
      · exact hdisj01 (A₀[q.1]'q.2) (List.getElem_mem q.2) (by
          rw [hA1_eq, List.mem_reverse, List.mem_map]; exact ⟨A₀[p.1]'p.2, List.getElem_mem p.2, h.symm⟩)
    have hV_excl : ∀ (r : Fin A₀.length) (z : Fin M.F),
        M.SameVertex (M.t0 (A₀[r.1]'r.2)) z → C.K z = true → inA0 z = true := by
      intro r z hsv hKz
      by_cases hrlast : r.1 + 1 = A₀.length
      · have heq_r : A₀[r.1]'r.2 = A₀[A₀.length - 1]'(by omega) := getElem_eq_of_eq _ _ (by omega)
        rw [heq_r] at hsv
        rcases htip_kflags z hsv hKz with rfl | rfl
        · simp only [inA0, decide_eq_true_eq]; exact ⟨_, List.getElem_mem _, M.sameEdge_t0 _⟩
        · simp only [inA0, decide_eq_true_eq]; exact ⟨_, List.getElem_mem _, (M.sameEdge_t0 _).trans (M.sameEdge_t2 _)⟩
      · have hr_lt : r.1 + 1 < A₀.length := by omega
        rcases hint_kflags r.1 hr_lt z hsv hKz with rfl | rfl | rfl | rfl
        · simp only [inA0, decide_eq_true_eq]; exact ⟨_, List.getElem_mem r.2, M.sameEdge_t0 _⟩
        · simp only [inA0, decide_eq_true_eq]; exact ⟨_, List.getElem_mem r.2, (M.sameEdge_t0 _).trans (M.sameEdge_t2 _)⟩
        · simp only [inA0, decide_eq_true_eq]; exact ⟨_, List.getElem_mem hr_lt, M.sameEdge_t2 _⟩
        · simp only [inA0, decide_eq_true_eq]; exact ⟨_, List.getElem_mem hr_lt, M.sameEdge_refl _⟩
    have hV_inj : Function.Injective (fun r : Fin A₀.length => Quot.mk M.vStep (M.t0 (A₀[r.1]'r.2))) := by
      intro r₁ r₂ heq
      by_contra hne
      have hsym : ∀ i j : Fin A₀.length, i < j → ¬ M.SameVertex (M.t0 (A₀[i.1]'i.2)) (M.t0 (A₀[j.1]'j.2)) := by
        intro i j hij hsv
        have hi_lt : i.1 + 1 < A₀.length := by omega
        have hKz : C.K (M.t0 (A₀[j.1]'j.2)) = true := by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)
        rcases hint_kflags i.1 hi_lt (M.t0 (A₀[j.1]'j.2)) hsv hKz with h | h | h | h
        · exact hno_edge_coll j i (ne_of_gt hij) ((M.sameEdge_t0 _).trans (h ▸ (M.sameEdge_t0 _).symm))
        · exact hno_edge_coll j i (ne_of_gt hij) ((M.sameEdge_t0 _).trans (h ▸ ((M.sameEdge_t0 _).trans (M.sameEdge_t2 _)).symm))
        · by_cases hj1 : j.1 = i.1 + 1
          · have hEq : A₀[j.1]'j.2 = A₀[i.1 + 1]'hi_lt := getElem_eq_of_eq _ _ hj1
            rw [hEq] at h; exact C.hM.t0_ne_t2 _ h
          · exact hno_edge_coll j ⟨i.1 + 1, hi_lt⟩ (fun he => hj1 (congrArg Fin.val he))
              ((M.sameEdge_t0 _).trans (h ▸ (M.sameEdge_t2 _).symm))
        · by_cases hj1 : j.1 = i.1 + 1
          · have hEq : A₀[j.1]'j.2 = A₀[i.1 + 1]'hi_lt := getElem_eq_of_eq _ _ hj1
            rw [hEq] at h; exact C.hM.t0_ne _ h
          · exact hno_edge_coll j ⟨i.1 + 1, hi_lt⟩ (fun he => hj1 (congrArg Fin.val he))
              ((M.sameEdge_t0 _).trans (h ▸ M.sameEdge_refl _))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsym r₁ r₂ hlt heq
      · exact hsym r₂ r₁ hgt heq.symm
    have hV_le : kVertCount M K' + A₀.length ≤ kVertCount M C.K := by
      let V_K' := { v : Quot M.vStep // ∃ z, Quot.mk M.vStep z = v ∧ K' z = true }
      let V_K := { v : Quot M.vStep // ∃ z, Quot.mk M.vStep z = v ∧ C.K z = true }
      let f : V_K' ⊕ Fin A₀.length → V_K := fun s =>
        match s with
        | Sum.inl ⟨v, hv⟩ => ⟨v, hv.elim fun z hz => ⟨z, hz.1, hK'_imp_K z hz.2⟩⟩
        | Sum.inr r => ⟨Quot.mk M.vStep (M.t0 (A₀[r.1]'r.2)), M.t0 (A₀[r.1]'r.2), rfl,
            by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
      have hinj : Function.Injective f := by
        rintro (⟨v₁, hv₁⟩ | r₁) (⟨v₂, hv₂⟩ | r₂) heq
        · have hv : v₁ = v₂ := congrArg Subtype.val heq
          exact congrArg Sum.inl (Subtype.ext hv)
        · exfalso
          obtain ⟨z₁, hz₁, hKz₁⟩ := hv₁
          have hval : v₁ = Quot.mk M.vStep (M.t0 (A₀[r₂.1]'r₂.2)) := congrArg Subtype.val heq
          have hin := hV_excl r₂ z₁ (hval.symm.trans hz₁.symm) (hK'_imp_K z₁ hKz₁)
          simp [K', hin] at hKz₁
        · exfalso
          obtain ⟨z₂, hz₂, hKz₂⟩ := hv₂
          have hval : Quot.mk M.vStep (M.t0 (A₀[r₁.1]'r₁.2)) = v₂ := congrArg Subtype.val heq
          have hin := hV_excl r₁ z₂ (hval.trans hz₂.symm) (hK'_imp_K z₂ hKz₂)
          simp [K', hin] at hKz₂
        · exact congrArg Sum.inr (hV_inj (congrArg Subtype.val heq))
      have hcard := Nat.card_le_card_of_injective f hinj
      rw [card_sum_eq, Nat.card_fin] at hcard
      exact hcard
    omega
  exact
    { hM := C.hM
      K := K'
      hKt0 := hK't0
      hKt2 := hK't2
      hS_closed := hS'_closed
      hS_chi := hS'_chi
      arcs := rest
      harcs_len := hrest_len
      harcs_ne := hrest_ne
      hcycle_K := hK'_rest
      hcycle_nd := hrest_nd
      hcycle_step := hstep'
      hcycle_cover := hK'_cover
      hpair := fun i j hlt hlab => by
        have hi2 : i.1 + 2 < ((a, b) :: (a, !b) :: R).length := by simp
        have hj2 : j.1 + 2 < ((a, b) :: (a, !b) :: R).length := by simp
        have hp := C.hpair ⟨i.1 + 2, hi2⟩ ⟨j.1 + 2, hj2⟩ (Nat.add_lt_add_right hlt 2) (by simpa using hlab)
        have hgi : rest[i.1]'(hrest_len.symm ▸ i.2) = C.arcs[i.1 + 2]'(by rw [C.harcs_len]; exact hi2) := by
          simp [harcs_eq]
        have hgj : rest[j.1]'(hrest_len.symm ▸ j.2) = C.arcs[j.1 + 2]'(by rw [C.harcs_len]; exact hj2) := by
          simp [harcs_eq]
        exact ⟨fun hs => by rw [hgi, hgj]; exact hp.1 hs, fun hs => by rw [hgi, hgj]; exact hp.2 hs⟩ }

/-! ## 4. Canonical invariants: reading `(M.eulerChar, M.IsOrientable)` from canonical normal forms -/

/-- If `U` has NO same-sign pair (every paired label appears with opposite signs), then `M` is
orientable! Proof: `C.slitMap` has `eulerChar = 2`, hence has a 2-coloring `c`; restricting `c` to
`slitInl` gives a 2-coloring of `M` because every `K`-edge has `c (slitInr x) = c (slitInr (M.t0 (M.t2 x))) = true`,
forcing `c (slitInl (M.t2 x)) ≠ c (slitInl x)`. -/
theorem isOrientable_of_all_opp_sign (C : CutData M U) (hU : IsPaired U)
    (hno : ¬ ∃ P Q S a b, U = P ++ (a, b) :: Q ++ (a, b) :: S) :
    M.IsOrientable := by
  have horiS : C.slitMap.IsOrientable := Map.isOrientable_of_eulerChar_eq_two C.hS_closed C.hS_chi
  obtain ⟨c, hc⟩ := horiS
  -- All flags in `C.bCycle` have the same `c`-color on `slitInr` (since `faceStep` preserves `c`).
  have hface_c : ∀ z : Fin C.slitMap.F, c (C.slitMap.faceStep z) = c z := fun z => by
    change c (C.slitMap.t1 (C.slitMap.t0 z)) = c z
    have h1 := (hc (C.slitMap.t0 z)).2.1
    have h2 := (hc z).1
    cases hA : c (C.slitMap.t1 (C.slitMap.t0 z)) <;> cases hB : c (C.slitMap.t0 z) <;> cases hC : c z <;> simp_all
  have hiter_c : ∀ k (z : Fin C.slitMap.F), c (C.slitMap.faceStep^[k] z) = c z := by
    intro k z; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hface_c, ih]
  have hbc_c : ∀ x y : Fin M.F, (hx : x ∈ C.bCycle) → (hy : y ∈ C.bCycle) →
      c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨x, C.hcycle_K x hx⟩) =
      c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨y, C.hcycle_K y hy⟩) := by
    intro x y hx hy
    obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
    let d := (iy + C.bCycle.length - ix) % C.bCycle.length
    have hmod : (ix + d) % C.bCycle.length = iy := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : ix + (iy + C.bCycle.length - ix) = iy + C.bCycle.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
    have hiter := C.faceStep_iter_bCycle ⟨ix, hix⟩ d
    have h1 := hiter_c d (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[ix]'hix, C.hcycle_K _ (List.getElem_mem hix)⟩)
    rw [hiter] at h1
    have hsub : (⟨C.bCycle[(ix + d) % C.bCycle.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hix)),
        C.hcycle_K _ (List.getElem_mem _)⟩ : {z // C.K z = true}) =
        ⟨C.bCycle[iy]'hiy, C.hcycle_K _ (List.getElem_mem hiy)⟩ :=
      Subtype.ext (getElem_eq_of_eq _ _ hmod)
    rw [hsub] at h1
    exact h1.symm
  -- Restrict `c` to `slitInl`.
  refine ⟨fun x => c (slitInl M C.hM C.K C.hKt0 C.hKt2 x), fun x => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 x)) ≠ c (slitInl M C.hM C.K C.hKt0 C.hKt2 x)
    rw [← slit_t0_inl C.hM C.K C.hKt0 C.hKt2 x]; exact (hc _).1
  · change c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t1 x)) ≠ c (slitInl M C.hM C.K C.hKt0 C.hKt2 x)
    rw [← slit_t1_inl C.hM C.K C.hKt0 C.hKt2 x]; exact (hc _).2.1
  · cases hKx : C.K x
    · change c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 x)) ≠ c (slitInl M C.hM C.K C.hKt0 C.hKt2 x)
      rw [← slit_t2_inl_neg C.hM C.K C.hKt0 C.hKt2 hKx]; exact (hc _).2.2
    · have hpair_opp : ∀ w ∈ C.bCycle, M.t0 (M.t2 w) ∈ C.bCycle := by
        intro w hw
        obtain ⟨A, hA, hwA⟩ := List.mem_flatten.mp hw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
        have hiU : i < U.length := by rw [← C.harcs_len]; exact hi
        let lab := (U[i]'hiU).1
        have hcnt : countLab U lab = 2 := by
          rcases hU lab with h0 | h2
          · exfalso; exact countLab_eq_zero_iff.mp h0 (U[i]'hiU) (List.getElem_mem hiU) rfl
          · exact h2
        obtain ⟨P, Q, S, b₁, b₂, hsp, hPQS⟩ := split_paired_label hcnt
        have hne_b : b₁ ≠ b₂ := fun h => hno ⟨P, Q, S, lab, b₁, h ▸ hsp⟩
        let i1 := P.length
        let i2 := P.length + 1 + Q.length
        have hlen_sp : U.length = P.length + 1 + Q.length + 1 + S.length := by
          have := congrArg List.length hsp; simp at this; omega
        have hget1 : U[i1]'(by omega) = (lab, b₁) := by
          have h1 : U = P ++ (lab, b₁) :: (Q ++ (lab, b₂) :: S) := by simpa [List.append_assoc] using hsp
          simp only [h1, i1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        have hget2 : U[i2]'(by omega) = (lab, b₂) := by
          have h1 : U = (P ++ (lab, b₁) :: Q) ++ (lab, b₂) :: S := by simpa [List.append_assoc] using hsp
          have hlen1 : (P ++ (lab, b₁) :: Q).length = P.length + 1 + Q.length := by simp; omega
          simp only [h1, i2, List.getElem_append_right (le_of_eq hlen1)]
          exact (getElem_eq_of_eq _ (by simp) (by omega)).trans (List.getElem_cons_zero _ _ _)
        have hcases : i = i1 ∨ i = i2 := by
          by_contra hneither; push Not at hneither
          have hmem : U[i]'hiU ∈ P ++ Q ++ S := by
            by_cases hlt1 : i < P.length
            · have hg : U[i]'hiU = P[i]'hlt1 := by
                have h1 : U = P ++ ((lab, b₁) :: Q ++ (lab, b₂) :: S) := by simpa [List.append_assoc] using hsp
                simp only [h1, List.getElem_append_left hlt1]
              rw [hg]; simp
            · by_cases hlt2 : i < P.length + 1 + Q.length
              · have h1' : U = (P ++ [(lab, b₁)]) ++ (Q ++ (lab, b₂) :: S) := by simpa [List.append_assoc] using hsp
                have hg : U[i]'hiU = Q[i - (P.length + 1)]'(by omega) := by
                  have hge : (P ++ [(lab, b₁)]).length ≤ i := by simp; omega
                  have hltQ : i - (P ++ [(lab, b₁)]).length < Q.length := by simp; omega
                  simp only [h1', List.getElem_append_right hge, List.getElem_append_left hltQ]
                  exact getElem_eq_of_eq _ _ (by simp)
                rw [hg]; simp
              · have h1' : U = (P ++ (lab, b₁) :: Q ++ [(lab, b₂)]) ++ S := by simpa [List.append_assoc] using hsp
                have hg : U[i]'hiU = S[i - (P.length + 1 + Q.length + 1)]'(by omega) := by
                  have hge : (P ++ (lab, b₁) :: Q ++ [(lab, b₂)]).length ≤ i := by simp; omega
                  simp only [h1', List.getElem_append_right hge]
                  exact getElem_eq_of_eq _ _ (by simp; omega)
                rw [hg]; simp
          exact countLab_eq_zero_iff.mp hPQS (U[i]'hiU) hmem rfl
        let j : Fin U.length := if i = i1 then ⟨i2, by omega⟩ else ⟨i1, by omega⟩
        have hij : (⟨i, hiU⟩ : Fin U.length) ≠ j := by
          dsimp only [j]; split_ifs with h
          · intro heq; have hval : i = i2 := congrArg Fin.val heq; omega
          · intro heq; exact h (congrArg Fin.val heq)
        have hlab_j : (U[i]'hiU).1 = (U[j.1]'j.2).1 := by
          dsimp only [j]; split_ifs
          · change lab = (U[i2]'(by omega)).1; rw [hget2]
          · change lab = (U[i1]'(by omega)).1; rw [hget1]
        have hsign_j : (U[i]'hiU).2 ≠ (U[j.1]'j.2).2 := by
          rcases hcases with h1 | h2
          · have hjval : j.1 = i2 := by simp [j, h1]
            have hu1 : U[i]'hiU = (lab, b₁) := (getElem_eq_of_eq hiU (by omega) h1).trans hget1
            have hu2 : U[j.1]'j.2 = (lab, b₂) := (getElem_eq_of_eq j.2 (by omega) hjval).trans hget2
            rw [hu1, hu2]; exact hne_b
          · have hne12 : ¬ (i = i1) := by omega
            have hjval : j.1 = i1 := by simp [j, hne12]
            have hu2 : U[i]'hiU = (lab, b₂) := (getElem_eq_of_eq hiU (by omega) h2).trans hget2
            have hu1 : U[j.1]'j.2 = (lab, b₁) := (getElem_eq_of_eq j.2 (by omega) hjval).trans hget1
            rw [hu2, hu1]; exact hne_b.symm
        have hp := (C.pair_arcs_eq hij hlab_j).2 hsign_j
        refine List.mem_flatten.mpr ⟨C.arcs[j.1]'(C.harcs_len.symm ▸ j.2), List.getElem_mem _, ?_⟩
        rw [hp, List.mem_reverse, List.mem_map]
        exact ⟨w, hwA, rfl⟩
      -- Now derive `c (slitInl (M.t2 x)) ≠ c (slitInl x)`!
      have hcolor_eq : ∀ w ∈ C.bCycle,
          c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w)) ≠
          c (slitInl M C.hM C.K C.hKt0 C.hKt2 w) := by
        intro w hw
        have hw' := hpair_opp w hw
        have h1 := hbc_c w (M.t0 (M.t2 w)) hw hw'
        have hKw : C.K w = true := C.hcycle_K w hw
        have hKw' : C.K (M.t0 (M.t2 w)) = true := C.hcycle_K _ hw'
        have hc_inl_w : c (slitInl M C.hM C.K C.hKt0 C.hKt2 w) ≠
            c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨w, hKw⟩) := by
          rw [← slit_t2_inl_pos C.hM C.K C.hKt0 C.hKt2 hKw]; exact (hc _).2.2.symm
        have hc_inl_w' : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (M.t2 w))) ≠
            c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨M.t0 (M.t2 w), hKw'⟩) := by
          rw [← slit_t2_inl_pos C.hM C.K C.hKt0 C.hKt2 hKw']; exact (hc _).2.2.symm
        have hc_t0 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (M.t2 w))) ≠
            c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w)) := by
          rw [← slit_t0_inl C.hM C.K C.hKt0 C.hKt2 (M.t2 w)]; exact (hc _).1
        cases hA : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w)) <;>
        cases hB : c (slitInl M C.hM C.K C.hKt0 C.hKt2 w) <;>
        cases hC : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (M.t2 w))) <;>
        cases hD : c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨w, hKw⟩) <;>
        cases hE : c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨M.t0 (M.t2 w), hKw'⟩) <;> simp_all
      rcases C.hcycle_cover x hKx with ⟨hx, _⟩ | ⟨_, htx⟩
      · exact hcolor_eq x hx
      · have h1 := hcolor_eq (M.t0 x) htx
        rw [← C.hM.t0_t2] at h1
        have ha : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (M.t2 x))) ≠
            c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 x)) := by
          rw [← slit_t0_inl C.hM C.K C.hKt0 C.hKt2]; exact (hc _).1
        have hb : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 x)) ≠
            c (slitInl M C.hM C.K C.hKt0 C.hKt2 x) := by
          rw [← slit_t0_inl C.hM C.K C.hKt0 C.hKt2]; exact (hc _).1
        have hbool : ∀ a b c d : Bool, c ≠ d → c ≠ a → d ≠ b → a ≠ b := by decide
        exact hbool _ _ _ _ h1 ha hb

/-- If `U` has a same-sign pair, then `M` is NOT orientable! -/
theorem not_isOrientable_of_same_sign (C : CutData M U)
    {i j : Fin U.length} (hlt : i < j) (hlab : (U[i.1]'i.2).1 = (U[j.1]'j.2).1)
    (hsign : (U[i.1]'i.2).2 = (U[j.1]'j.2).2) :
    ¬ M.IsOrientable := by
  intro ⟨cM, hcM⟩
  have horiS : C.slitMap.IsOrientable := Map.isOrientable_of_eulerChar_eq_two C.hS_closed C.hS_chi
  obtain ⟨cS, hcS⟩ := horiS
  let diff : Fin M.F → Bool := fun x => xor (cM x) (cS (slitInl M C.hM C.K C.hKt0 C.hKt2 x))
  have hconst : ∀ a b : Fin M.F, diff a = diff b := fun a b => by
    refine eqvGen_cls_eq' diff (fun u v huv => ?_)
      (slit_inl_connected C.hM C.K C.hKt0 C.hKt2 C.hS_closed a b)
    rcases huv with rfl | rfl | ⟨hKu, rfl⟩
    · have h1 := (hcM u).1
      have h2 := (hcS (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).1
      rw [slit_t0_inl] at h2
      dsimp only [diff]
      cases hA : cM u <;> cases hB : cM (M.t0 u) <;> cases hC : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 u) <;>
      cases hD : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 u)) <;> simp_all
    · have h1 := (hcM u).2.1
      have h2 := (hcS (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).2.1
      rw [slit_t1_inl] at h2
      dsimp only [diff]
      cases hA : cM u <;> cases hB : cM (M.t1 u) <;> cases hC : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 u) <;>
      cases hD : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t1 u)) <;> simp_all
    · have h1 := (hcM u).2.2
      have h2 := (hcS (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).2.2
      rw [slit_t2_inl_neg C.hM C.K C.hKt0 C.hKt2 hKu] at h2
      dsimp only [diff]
      cases hA : cM u <;> cases hB : cM (M.t2 u) <;> cases hC : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 u) <;>
      cases hD : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 u)) <;> simp_all
  let Ai := C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)
  have hAi_ne : Ai ≠ [] := C.harcs_ne Ai (List.getElem_mem _)
  obtain ⟨w, hw_rest, hAi_cons⟩ := List.exists_cons_of_ne_nil hAi_ne
  have hw_Ai : w ∈ Ai := by rw [hAi_cons]; simp
  have hw_bc : w ∈ C.bCycle := List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, hw_Ai⟩
  have htw_bc : M.t2 w ∈ C.bCycle := by
    refine List.mem_flatten.mpr ⟨C.arcs[j.1]'(C.harcs_len.symm ▸ j.2), List.getElem_mem _, ?_⟩
    rw [(C.hpair i j hlt hlab).1 hsign]
    exact List.mem_map.mpr ⟨w, hw_Ai, rfl⟩
  have hface_c : ∀ z : Fin C.slitMap.F, cS (C.slitMap.faceStep z) = cS z := fun z => by
    change cS (C.slitMap.t1 (C.slitMap.t0 z)) = cS z
    have h1 := (hcS (C.slitMap.t0 z)).2.1
    have h2 := (hcS z).1
    cases hA : cS (C.slitMap.t1 (C.slitMap.t0 z)) <;> cases hB : cS (C.slitMap.t0 z) <;> cases hC : cS z <;> simp_all
  have hiter_c : ∀ k (z : Fin C.slitMap.F), cS (C.slitMap.faceStep^[k] z) = cS z := by
    intro k z; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hface_c, ih]
  obtain ⟨ix, hix, hgx⟩ := List.mem_iff_getElem.mp hw_bc
  obtain ⟨iy, hiy, hgy⟩ := List.mem_iff_getElem.mp htw_bc
  let d := (iy + C.bCycle.length - ix) % C.bCycle.length
  have hmod : (ix + d) % C.bCycle.length = iy := by
    dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : ix + (iy + C.bCycle.length - ix) = iy + C.bCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
  have hiter := C.faceStep_iter_bCycle ⟨ix, hix⟩ d
  have h1 := hiter_c d (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[ix]'hix, C.hcycle_K _ (List.getElem_mem hix)⟩)
  rw [hiter] at h1
  have hsub1 : (⟨C.bCycle[ix]'hix, C.hcycle_K _ (List.getElem_mem hix)⟩ : {z // C.K z = true}) =
      ⟨w, C.hcycle_K w hw_bc⟩ := Subtype.ext hgx
  have hsub2 : (⟨C.bCycle[(ix + d) % C.bCycle.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hix)),
      C.hcycle_K _ (List.getElem_mem _)⟩ : {z // C.K z = true}) =
      ⟨M.t2 w, C.hcycle_K _ htw_bc⟩ := Subtype.ext ((getElem_eq_of_eq _ _ hmod).trans hgy)
  rw [hsub1, hsub2] at h1
  have hsame_inr : cS (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨w, C.hcycle_K w hw_bc⟩) =
      cS (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨M.t2 w, C.hcycle_K _ htw_bc⟩) := h1.symm
  have h2a := (hcS (slitInl M C.hM C.K C.hKt0 C.hKt2 w)).2.2
  rw [slit_t2_inl_pos C.hM C.K C.hKt0 C.hKt2 (C.hcycle_K w hw_bc)] at h2a
  have h2b := (hcS (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w))).2.2
  rw [slit_t2_inl_pos C.hM C.K C.hKt0 C.hKt2 (C.hcycle_K _ htw_bc)] at h2b
  have hsame_inl : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 w) =
      cS (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w)) := by
    cases hA : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 w) <;>
    cases hB : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w)) <;>
    cases hC : cS (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨w, C.hcycle_K w hw_bc⟩) <;>
    cases hD : cS (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨M.t2 w, C.hcycle_K _ htw_bc⟩) <;> simp_all
  have hdiff := hconst w (M.t2 w)
  have hflip := (hcM w).2.2
  dsimp only [diff] at hdiff
  rw [hsame_inl] at hdiff
  cases hA : cM w <;> cases hB : cM (M.t2 w) <;>
  cases hC : cS (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w)) <;> simp_all

/-- Helper: in any `CutData M U`, consecutive boundary flags in `C.bCycle` meet at the same `M`-vertex:
`M.SameVertex (M.t0 C.bCycle[i]) C.bCycle[(i + 1) % L]`. -/
theorem bCycle_step_sameVertex (C : CutData M U) (i : Fin C.bCycle.length) :
    M.SameVertex (M.t0 (C.bCycle[i.1]'i.2))
      (C.bCycle[(i.1 + 1) % C.bCycle.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))) := by
  have h := C.walkOut_bCycle_step i
  rw [← h]
  change M.SameVertex (M.t0 (C.bCycle[i.1]'i.2)) (M.t1 (M.vertexStep^[_] (M.t0 (C.bCycle[i.1]'i.2))))
  exact (sameVertex_vertexStep_iter M _ _).trans (M.sameVertex_t1 _)

/-- Helper: the start vertex of arc `i` and end vertex of arc `(i - 1)` agree in `M`. -/
theorem arc_corner_sameVertex (C : CutData M U) (hU : U ≠ []) (i : Fin U.length) :
    let prev : Fin U.length := ⟨(i.1 + U.length - 1) % U.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hU)⟩
    let A_prev := C.arcs[prev.1]'(C.harcs_len.symm ▸ prev.2)
    let A_cur := C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)
    have h1 : 0 < A_prev.length := List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
    have h2 : 0 < A_cur.length := List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
    M.SameVertex (M.t0 A_prev[A_prev.length - 1]) A_cur[0] := by
  intro prev A_prev A_cur h1 h2
  have hlenU : 0 < U.length := List.length_pos_of_ne_nil hU
  -- Index of `A_cur[0]` in `C.bCycle` is `pos := (C.arcs.take i.1).flatten.length`.
  -- Index of `A_prev[last]` in `C.bCycle` is `(pos + L - 1) % L`.
  let L := C.bCycle.length
  have hL : 0 < L := List.length_pos_of_ne_nil (C.bCycle_ne_nil hU)
  let pos := (C.arcs.take i.1).flatten.length
  have hsplit_i : C.arcs = C.arcs.take i.1 ++ A_cur :: C.arcs.drop (i.1 + 1) := by
    have h := List.take_append_drop i.1 C.arcs
    have hd : C.arcs.drop i.1 = A_cur :: C.arcs.drop (i.1 + 1) :=
      List.drop_eq_getElem_cons (C.harcs_len.symm ▸ i.2)
    rw [← hd]; exact h.symm
  have hbc_i : C.bCycle = (C.arcs.take i.1).flatten ++ A_cur ++ (C.arcs.drop (i.1 + 1)).flatten := by
    unfold bCycle; conv_lhs => rw [hsplit_i]
    simp [List.append_assoc]
  have hpos_lt : pos < L := by
    have := congrArg List.length hbc_i; simp only [List.length_append] at this; omega
  have hget_cur : C.bCycle[pos]'hpos_lt = A_cur[0]'h2 := by
    simp only [hbc_i, pos, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_append_left h2]
  by_cases hi0 : i.1 = 0
  · -- `prev = U.length - 1`, `pos = 0`, `A_prev[last] = C.bCycle[L - 1]`.
    have hprev_eq : prev.1 = U.length - 1 := by dsimp only [prev]; rw [hi0]; simp [Nat.mod_eq_of_lt (show U.length - 1 < U.length by omega)]
    have hsplit_last : C.arcs = C.arcs.take (U.length - 1) ++ [A_prev] := by
      have h := List.take_append_drop (U.length - 1) C.arcs
      have hd : C.arcs.drop (U.length - 1) = [A_prev] := by
        rw [List.drop_eq_getElem_cons (by rw [C.harcs_len]; omega)]
        have hnil : C.arcs.drop (U.length - 1 + 1) = [] := by
          rw [List.drop_eq_nil_iff, C.harcs_len]; omega
        rw [hnil]; congr 1; simp [A_prev, hprev_eq]
      rw [← hd]; exact h.symm
    have hbc_last : C.bCycle = (C.arcs.take (U.length - 1)).flatten ++ A_prev := by
      unfold bCycle; conv_lhs => rw [hsplit_last]; simp
    have hget_prev : C.bCycle[L - 1]'(by omega) = A_prev[A_prev.length - 1] := by
      have hl := congrArg List.length hbc_last
      simp only [List.length_append] at hl
      simp only [hbc_last, List.getElem_append_right (show (C.arcs.take (U.length - 1)).flatten.length ≤ L - 1 by omega)]
      congr 1; omega
    have hstep := C.bCycle_step_sameVertex ⟨L - 1, by omega⟩
    dsimp only at hstep
    have hmod : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel hL, Nat.mod_self]
    have hpos0 : pos = 0 := by simp [pos, hi0]
    have hget_next : C.bCycle[(L - 1 + 1) % C.bCycle.length]'(Nat.mod_lt _ (by omega)) = A_cur[0]'h2 :=
      (getElem_eq_of_eq _ hpos_lt (hmod.trans hpos0.symm)).trans hget_cur
    rw [hget_prev, hget_next] at hstep
    exact hstep
  · -- `prev = i - 1`, `A_prev[last] = C.bCycle[pos - 1]`.
    have hprev_eq : prev.1 = i.1 - 1 := by
      dsimp only [prev]
      have : i.1 + U.length - 1 = U.length + (i.1 - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have htake : C.arcs.take i.1 = C.arcs.take (i.1 - 1) ++ [A_prev] := by
      have h := List.take_succ_eq_append_getElem (l := C.arcs) (i := i.1 - 1) (by rw [C.harcs_len]; omega)
      have h1 : i.1 - 1 + 1 = i.1 := by omega
      rw [h1] at h
      simpa [A_prev, hprev_eq] using h
    have hfl_take : (C.arcs.take i.1).flatten = (C.arcs.take (i.1 - 1)).flatten ++ A_prev := by
      rw [htake, List.flatten_append, List.flatten_singleton]
    have hpos_ge : 1 ≤ pos := by
      have hl := congrArg List.length hfl_take; simp only [List.length_append] at hl; omega
    have hget_prev : C.bCycle[pos - 1]'(by omega) = A_prev[A_prev.length - 1] := by
      have hl := congrArg List.length hfl_take; simp only [List.length_append] at hl
      simp only [hbc_i, List.append_assoc, List.getElem_append_left (show pos - 1 < (C.arcs.take i.1).flatten.length by omega)]
      simp only [hfl_take, List.getElem_append_right (show (C.arcs.take (i.1 - 1)).flatten.length ≤ pos - 1 by omega)]
      congr 1; omega
    have hstep := C.bCycle_step_sameVertex ⟨pos - 1, by omega⟩
    dsimp only at hstep
    have hmod : (pos - 1 + 1) % L = pos := by
      rw [Nat.sub_add_cancel hpos_ge, Nat.mod_eq_of_lt hpos_lt]
    have hget_next : C.bCycle[(pos - 1 + 1) % C.bCycle.length]'(Nat.mod_lt _ (by omega)) = A_cur[0]'h2 :=
      (getElem_eq_of_eq _ hpos_lt hmod).trans hget_cur
    rw [hget_prev, hget_next] at hstep
    exact hstep

/-- Helper: element `r` of `C.arcs[k]` appears at flat index `(C.arcs.take k).flatten.length + r` in
`C.bCycle`. -/
private lemma cutData_bCycle_arc_getElem (C : CutData M U) (k : Fin U.length)
    (r : ℕ) (hr : r < (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length) :
    ∃ hlt : (C.arcs.take k.1).flatten.length + r < C.bCycle.length,
      C.bCycle[(C.arcs.take k.1).flatten.length + r]'hlt =
      (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[r]'hr := by
  let Ak := C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)
  have hsp : C.arcs = C.arcs.take k.1 ++ Ak :: C.arcs.drop (k.1 + 1) := by
    have h := List.take_append_drop k.1 C.arcs
    rw [List.drop_eq_getElem_cons (C.harcs_len.symm ▸ k.2)] at h
    exact h.symm
  have hbc : C.bCycle = (C.arcs.take k.1).flatten ++ Ak ++ (C.arcs.drop (k.1 + 1)).flatten := by
    unfold bCycle; conv_lhs => rw [hsp]
    simp [List.flatten_append, List.append_assoc]
  have hlt : (C.arcs.take k.1).flatten.length + r < C.bCycle.length := by
    have hL := congrArg List.length hbc
    simp only [List.length_append] at hL; dsimp only [Ak] at hL; omega
  refine ⟨hlt, ?_⟩
  simp only [hbc, List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  exact List.getElem_append_left hr

/-- Helper: distinct `(arc index, offset)` pairs map to distinct flags in `C.bCycle`. -/
private lemma cutData_arc_getElem_inj (C : CutData M U) (k₁ k₂ : Fin U.length)
    (p₁ : Fin (C.arcs[k₁.1]'(C.harcs_len.symm ▸ k₁.2)).length)
    (p₂ : Fin (C.arcs[k₂.1]'(C.harcs_len.symm ▸ k₂.2)).length)
    (heq : (C.arcs[k₁.1]'(C.harcs_len.symm ▸ k₁.2))[p₁.1]'p₁.2 =
           (C.arcs[k₂.1]'(C.harcs_len.symm ▸ k₂.2))[p₂.1]'p₂.2) :
    k₁ = k₂ ∧ p₁.1 = p₂.1 := by
  obtain ⟨hlt1, hg1⟩ := cutData_bCycle_arc_getElem C k₁ p₁.1 p₁.2
  obtain ⟨hlt2, hg2⟩ := cutData_bCycle_arc_getElem C k₂ p₂.1 p₂.2
  have hbc_eq : C.bCycle[(C.arcs.take k₁.1).flatten.length + p₁.1]'hlt1 =
      C.bCycle[(C.arcs.take k₂.1).flatten.length + p₂.1]'hlt2 := hg1.trans (heq.trans hg2.symm)
  have hidx_eq : (C.arcs.take k₁.1).flatten.length + p₁.1 = (C.arcs.take k₂.1).flatten.length + p₂.1 := by
    have hinj := List.nodup_iff_injective_getElem.mp C.hcycle_nd
    exact congrArg Fin.val (@hinj ⟨_, hlt1⟩ ⟨_, hlt2⟩ hbc_eq)
  have hk_eq : k₁ = k₂ := by
    by_contra hne_k
    have hlt_imp : ∀ (a b : Fin U.length) (pa : Fin (C.arcs[a.1]'(C.harcs_len.symm ▸ a.2)).length)
        (pb : Fin (C.arcs[b.1]'(C.harcs_len.symm ▸ b.2)).length),
        a < b → (C.arcs.take a.1).flatten.length + pa.1 < (C.arcs.take b.1).flatten.length + pb.1 := by
      intro a b pa pb hab
      have hpref : C.arcs.take a.1 ++ [C.arcs[a.1]'(C.harcs_len.symm ▸ a.2)] = C.arcs.take (a.1 + 1) :=
        (List.take_succ_eq_append_getElem (C.harcs_len.symm ▸ a.2)).symm
      have hsub : (C.arcs.take (a.1 + 1)).flatten.length ≤ (C.arcs.take b.1).flatten.length := by
        have htk := List.take_append_drop (a.1 + 1) (C.arcs.take b.1)
        rw [List.take_take, Nat.min_eq_left (show a.1 + 1 ≤ b.1 by omega)] at htk
        have := congrArg (fun L => L.flatten.length) htk
        simp only [List.flatten_append, List.length_append] at this; omega
      rw [← hpref, List.flatten_append, List.flatten_singleton, List.length_append] at hsub
      omega
    rcases lt_or_gt_of_ne hne_k with hlt | hgt
    · have := hlt_imp k₁ k₂ p₁ p₂ hlt; omega
    · have := hlt_imp k₂ k₁ p₂ p₁ hgt; omega
  subst hk_eq
  exact ⟨rfl, by omega⟩

/-- Helper: `countLab U a` equals the number of indices `m : Fin U.length` with `U[m].1 = a`. -/
private lemma countLab_eq_finset_card (U : List PLetter) (a : ℕ) :
    countLab U a = (Finset.univ.filter (fun m : Fin U.length => U[m].1 = a)).card := by
  classical
  unfold countLab
  rw [List.countP_eq_length_filter]
  have hmap : U = (List.finRange U.length).map (fun m : Fin U.length => U[m]) :=
    (List.map_getElem_finRange U).symm
  conv_lhs => rw [hmap]
  rw [List.filter_map, List.length_map]
  simp only [Function.comp_def]
  have hnd : ((List.finRange U.length).filter (fun m : Fin U.length => (U[m].1 == a))).Nodup :=
    (List.nodup_finRange U.length).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext m; simp

/-- First-occurrence indices of a paired word `U`. -/
private abbrev FirstOcc (U : List PLetter) :=
  { i : Fin U.length // ∀ j : Fin U.length, j < i → U[j].1 ≠ U[i].1 }

/-- For a paired word `U`, every first occurrence `i : FirstOcc U` has a partner `j > i` with the
same label. -/
private lemma paired_exists_partner {U : List PLetter} (hU : IsPaired U) (i : FirstOcc U) :
    ∃ j : Fin U.length, i.1 < j ∧ U[j].1 = U[i.1].1 := by
  let lab := (U[i.1.1]'i.1.2).1
  have hcnt : countLab U lab = 2 := by
    rcases hU lab with h0 | h2
    · exfalso; exact countLab_eq_zero_iff.mp h0 (U[i.1.1]'i.1.2) (List.getElem_mem i.1.2) rfl
    · exact h2
  obtain ⟨P, Q, S, b₁, b₂, hsp, hPQS⟩ := split_paired_label hcnt
  have hlen_sp : U.length = P.length + 1 + Q.length + 1 + S.length := by
    have := congrArg List.length hsp; simp at this; omega
  let i1 : Fin U.length := ⟨P.length, by omega⟩
  let i2 : Fin U.length := ⟨P.length + 1 + Q.length, by omega⟩
  have hget1 : U[i1.1]'i1.2 = (lab, b₁) := by
    have h1 : U = P ++ (lab, b₁) :: (Q ++ (lab, b₂) :: S) := by simpa [List.append_assoc] using hsp
    simp only [h1, i1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  have hget2 : U[i2.1]'i2.2 = (lab, b₂) := by
    have h1 : U = (P ++ (lab, b₁) :: Q) ++ (lab, b₂) :: S := by simpa [List.append_assoc] using hsp
    have hlen1 : (P ++ (lab, b₁) :: Q).length = P.length + 1 + Q.length := by simp; omega
    simp only [h1, i2, List.getElem_append_right (le_of_eq hlen1)]
    exact (getElem_eq_of_eq _ (by simp) (by omega)).trans (List.getElem_cons_zero _ _ _)
  have hi_eq : i.1 = i1 := by
    by_contra hne1
    have hgt1 : i1 < i.1 := by
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exfalso
        have hltP : i.1.1 < P.length := hlt
        have hg : U[i.1.1]'i.1.2 = P[i.1.1]'hltP := by
          have h1 : U = P ++ ((lab, b₁) :: Q ++ (lab, b₂) :: S) := by simpa [List.append_assoc] using hsp
          simp only [h1, List.getElem_append_left hltP]
        have hmemP : U[i.1.1]'i.1.2 ∈ P ++ Q ++ S := by rw [hg]; simp
        exact countLab_eq_zero_iff.mp hPQS (U[i.1.1]'i.1.2) hmemP rfl
      · exact hgt
    exact i.2 i1 hgt1 (by change (U[i1.1]'i1.2).1 = lab; rw [hget1])
  refine ⟨i2, ?_, ?_⟩
  · have hval : i.1.1 = i1.1 := congrArg Fin.val hi_eq
    change i.1.1 < i2.1; dsimp only [i1, i2] at hval ⊢; omega
  · change (U[i2.1]'i2.2).1 = lab; rw [hget2]

/-- Bijection `Bool × FirstOcc U → Fin U.length` sending `(true, i)` to `i` and `(false, i)` to
its partner. -/
private lemma paired_first_bij {U : List PLetter} (hU : IsPaired U) :
    let partner : FirstOcc U → Fin U.length := fun i => (paired_exists_partner hU i).choose
    Function.Bijective (fun p : Bool × FirstOcc U => if p.1 then p.2.1 else partner p.2) := by
  classical
  intro partner
  have hpartner_lt : ∀ i : FirstOcc U, i.1 < partner i := fun i => (paired_exists_partner hU i).choose_spec.1
  have hpartner_lab : ∀ i : FirstOcc U, U[partner i].1 = U[i.1].1 := fun i => (paired_exists_partner hU i).choose_spec.2
  refine ⟨?_, ?_⟩
  · rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    have hlab : U[i₁.1].1 = U[i₂.1].1 := by
      cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
      · rw [← hpartner_lab i₁, ← hpartner_lab i₂]; exact congrArg (fun k : Fin U.length => U[k].1) heq
      · rw [← hpartner_lab i₁]; exact congrArg (fun k : Fin U.length => U[k].1) heq
      · rw [← hpartner_lab i₂]; exact congrArg (fun k : Fin U.length => U[k].1) heq
      · exact congrArg (fun k : Fin U.length => U[k].1) heq
    have hi_eq : i₁ = i₂ := by
      apply Subtype.ext
      by_contra hne_i
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · exact i₂.2 i₁.1 hlt hlab
      · exact i₁.2 i₂.1 hgt hlab.symm
    subst hi_eq
    refine Prod.ext ?_ rfl
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at heq ⊢
    · exact absurd heq (ne_of_gt (hpartner_lt i₁))
    · exact absurd heq (ne_of_lt (hpartner_lt i₁))
  · intro k
    by_cases hf : ∀ j : Fin U.length, j < k → U[j].1 ≠ U[k].1
    · exact ⟨(true, ⟨k, hf⟩), rfl⟩
    · push Not at hf
      obtain ⟨j, hjk, hjlab⟩ := hf
      have hcnt : countLab U U[k].1 = 2 := by
        rcases hU U[k].1 with h0 | h2
        · exfalso; exact countLab_eq_zero_iff.mp h0 U[k] (List.getElem_mem k.2) rfl
        · exact h2
      have hno3 : ∀ a b c : Fin U.length, a ≠ b → a ≠ c → b ≠ c →
          U[a].1 = U[k].1 → U[b].1 = U[k].1 → U[c].1 = U[k].1 → False := by
        intro a b c hab hac hbc ha hb hc
        have h3 : ({a, b, c} : Finset (Fin U.length)).card ≤
            (Finset.univ.filter (fun m : Fin U.length => U[m].1 = U[k].1)).card := by
          refine Finset.card_le_card fun m hm => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hm with rfl | rfl | rfl <;> assumption
        have hc3 : ({a, b, c} : Finset (Fin U.length)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbc]
          · simp [hab, hac]
        rw [← countLab_eq_finset_card] at h3
        omega
      have hjf : ∀ j' : Fin U.length, j' < j → U[j'].1 ≠ U[j].1 := fun j' hj'j hj'lab =>
        hno3 j' j k (ne_of_lt hj'j) (ne_of_lt (lt_trans hj'j hjk)) (ne_of_lt hjk)
          (hj'lab.trans hjlab) hjlab rfl
      let i : FirstOcc U := ⟨j, hjf⟩
      have hpk : partner i = k := by
        by_contra hne_p
        exact hno3 j (partner i) k (ne_of_lt (hpartner_lt i)) (ne_of_lt hjk) hne_p
          hjlab ((hpartner_lab i).trans hjlab) rfl
      exact ⟨(false, i), hpk⟩

/-- Helper: interior vertices of `C.arcs[i]` satisfy the two-sector condition. -/
private lemma canonical_int_2sector (C : CutData M U) (hU : IsPaired U) (i : FirstOcc U)
    (r : Fin ((C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length - 1)) :
    let Ai := C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)
    have hr0 : r.1 < Ai.length := by have h := r.2; dsimp only [Ai]; omega
    have hr1 : r.1 + 1 < Ai.length := by have h := r.2; dsimp only [Ai]; omega
    let x : { z : Fin M.F // C.K z = true } :=
      ⟨M.t0 (Ai[r.1]'hr0), by rw [C.hKt0]; exact C.hcycle_K _ (List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, List.getElem_mem hr0⟩)⟩
    let y : { z : Fin M.F // C.K z = true } :=
      ⟨M.t2 (Ai[r.1 + 1]'hr1), by rw [C.hKt2]; exact C.hcycle_K _ (List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, List.getElem_mem hr1⟩)⟩
    (walkOut M C.hM C.K C.hKt2 x).1 = M.t2 y.1 ∧
    (walkOut M C.hM C.K C.hKt2 y).1 = M.t2 x.1 := by
  intro Ai hr0 hr1 x y
  let j := (paired_exists_partner hU i).choose
  have hij : i.1 < j := (paired_exists_partner hU i).choose_spec.1
  have hlab : U[j].1 = U[i.1].1 := (paired_exists_partner hU i).choose_spec.2
  let Aj := C.arcs[j.1]'(C.harcs_len.symm ▸ j.2)
  obtain ⟨hlt_ir, hg_ir⟩ := cutData_bCycle_arc_getElem C i.1 r.1 hr0
  obtain ⟨hlt_ir1, hg_ir1⟩ := cutData_bCycle_arc_getElem C i.1 (r.1 + 1) hr1
  have hwo1 : (walkOut M C.hM C.K C.hKt2 x).1 = Ai[r.1 + 1]'hr1 := by
    have h := C.walkOut_bCycle_step ⟨(C.arcs.take i.1.1).flatten.length + r.1, hlt_ir⟩
    dsimp only at h
    have harg : x = ⟨M.t0 (C.bCycle[(C.arcs.take i.1.1).flatten.length + r.1]'hlt_ir),
        by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem hlt_ir)⟩ :=
      Subtype.ext (congrArg M.t0 hg_ir.symm)
    have hmod : ((C.arcs.take i.1.1).flatten.length + r.1 + 1) % C.bCycle.length =
        (C.arcs.take i.1.1).flatten.length + (r.1 + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [harg, h]
    exact (getElem_eq_of_eq _ hlt_ir1 hmod).trans hg_ir1
  refine ⟨by rw [hwo1, C.hM.t2_t2], ?_⟩
  have hp := C.hpair i.1 j hij hlab.symm
  by_cases hsign : U[i.1].2 = U[j].2
  · have hAj : Aj = Ai.map M.t2 := hp.1 hsign
    have hAj_len : Aj.length = Ai.length := by rw [hAj]; simp
    obtain ⟨hlt_jr, hg_jr⟩ := cutData_bCycle_arc_getElem C j r.1 (by dsimp only [Aj] at hAj_len; omega)
    obtain ⟨hlt_jr1, hg_jr1⟩ := cutData_bCycle_arc_getElem C j (r.1 + 1) (by dsimp only [Aj] at hAj_len; omega)
    have hjr_val : C.bCycle[(C.arcs.take j.1).flatten.length + r.1]'hlt_jr = M.t2 (Ai[r.1]'hr0) := by
      rw [hg_jr]; simp [Aj, hAj]
    have hjr1_val : C.bCycle[((C.arcs.take j.1).flatten.length + r.1 + 1) % C.bCycle.length]'(Nat.mod_lt _ (by omega)) =
        M.t2 (Ai[r.1 + 1]'hr1) := by
      have hmod : ((C.arcs.take j.1).flatten.length + r.1 + 1) % C.bCycle.length =
          (C.arcs.take j.1).flatten.length + (r.1 + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [getElem_eq_of_eq _ hlt_jr1 hmod, hg_jr1]; simp [Aj, hAj]
    have hwo2 := C.walkOut_bCycle_step ⟨(C.arcs.take j.1).flatten.length + r.1, hlt_jr⟩
    dsimp only at hwo2
    have harg2 : (⟨M.t0 (C.bCycle[(C.arcs.take j.1).flatten.length + r.1]'hlt_jr),
          by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem hlt_jr)⟩ : {z // C.K z = true}) =
        ⟨M.t0 (M.t2 (Ai[r.1]'hr0)), by rw [C.hKt0, C.hKt2]; exact C.hcycle_K _ (List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, List.getElem_mem hr0⟩)⟩ :=
      Subtype.ext (congrArg M.t0 hjr_val)
    rw [harg2, hjr1_val] at hwo2
    have hinv := congrArg Subtype.val (walkOut_involutive C.hM C.K C.hKt2
      ⟨M.t0 (M.t2 (Ai[r.1]'hr0)), by rw [C.hKt0, C.hKt2]; exact C.hcycle_K _ (List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, List.getElem_mem hr0⟩)⟩)
    have harg3 : y = walkOut M C.hM C.K C.hKt2
        ⟨M.t0 (M.t2 (Ai[r.1]'hr0)), by rw [C.hKt0, C.hKt2]; exact C.hcycle_K _ (List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, List.getElem_mem hr0⟩)⟩ :=
      Subtype.ext hwo2.symm
    rw [harg3]; exact hinv.trans (C.hM.t0_t2 _)
  · have hAj : Aj = (Ai.map (fun z => M.t0 (M.t2 z))).reverse := hp.2 hsign
    have hAj_len : Aj.length = Ai.length := by rw [hAj]; simp
    let r' := Ai.length - 2 - r.1
    obtain ⟨hlt_jr, hg_jr⟩ := cutData_bCycle_arc_getElem C j r' (by dsimp only [Aj] at hAj_len; omega)
    obtain ⟨hlt_jr1, hg_jr1⟩ := cutData_bCycle_arc_getElem C j (r' + 1) (by dsimp only [Aj] at hAj_len; omega)
    have hjr_val : C.bCycle[(C.arcs.take j.1).flatten.length + r']'hlt_jr = M.t0 (M.t2 (Ai[r.1 + 1]'hr1)) := by
      rw [hg_jr]; simp only [Aj, hAj, List.getElem_reverse, List.getElem_map, List.length_map]
      congr 2; exact getElem_eq_of_eq _ hr1 (by omega)
    have hjr1_val : C.bCycle[((C.arcs.take j.1).flatten.length + r' + 1) % C.bCycle.length]'(Nat.mod_lt _ (by omega)) =
        M.t0 (M.t2 (Ai[r.1]'hr0)) := by
      have hmod : ((C.arcs.take j.1).flatten.length + r' + 1) % C.bCycle.length =
          (C.arcs.take j.1).flatten.length + (r' + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [getElem_eq_of_eq _ hlt_jr1 hmod, hg_jr1]
      simp only [Aj, hAj, List.getElem_reverse, List.getElem_map, List.length_map]
      congr 2; exact getElem_eq_of_eq _ hr0 (by omega)
    have hwo2 := C.walkOut_bCycle_step ⟨(C.arcs.take j.1).flatten.length + r', hlt_jr⟩
    dsimp only at hwo2
    have harg2 : y = ⟨M.t0 (C.bCycle[(C.arcs.take j.1).flatten.length + r']'hlt_jr),
        by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem hlt_jr)⟩ := by
      apply Subtype.ext; change M.t2 _ = M.t0 _; rw [hjr_val, C.hM.t0_t0]
    rw [harg2, hwo2, hjr1_val, C.hM.t0_t2]

/-- Helper: two distinct flags in first-occurrence arcs never share an edge of `M`. -/
private lemma canonical_first_no_coll (C : CutData M U) (hU : IsPaired U)
    (i₁ i₂ : FirstOcc U)
    (r₁ : Fin (C.arcs[i₁.1.1]'(C.harcs_len.symm ▸ i₁.1.2)).length)
    (r₂ : Fin (C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2)).length)
    (hse : M.SameEdge ((C.arcs[i₁.1.1]'(C.harcs_len.symm ▸ i₁.1.2))[r₁.1]'r₁.2)
                      ((C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₂.1]'r₂.2)) :
    i₁ = i₂ ∧ r₁.1 = r₂.1 := by
  let z₁ := (C.arcs[i₁.1.1]'(C.harcs_len.symm ▸ i₁.1.2))[r₁.1]'r₁.2
  let z₂ := (C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₂.1]'r₂.2
  let j₁ := (paired_exists_partner hU i₁).choose
  have hij₁ : i₁.1 < j₁ := (paired_exists_partner hU i₁).choose_spec.1
  have hlab₁ : U[j₁].1 = U[i₁.1].1 := (paired_exists_partner hU i₁).choose_spec.2
  have hz1_bc : z₁ ∈ C.bCycle := List.mem_flatten.mpr ⟨_, List.getElem_mem _, List.getElem_mem r₁.2⟩
  have hz2_bc : z₂ ∈ C.bCycle := List.mem_flatten.mpr ⟨_, List.getElem_mem _, List.getElem_mem r₂.2⟩
  rcases (M.sameEdge_iff C.hM).mp hse with h | h | h | h
  · have ⟨hk, hr⟩ := cutData_arc_getElem_inj C i₁.1 i₂.1 r₁ r₂ h.symm
    exact ⟨Subtype.ext hk, hr⟩
  · exfalso
    rcases C.hcycle_cover z₁ (C.hcycle_K z₁ hz1_bc) with ⟨_, hno⟩ | ⟨hno, _⟩
    · exact hno (h ▸ hz2_bc)
    · exact hno hz1_bc
  · exfalso
    have hp := C.hpair i₁.1 j₁ hij₁ hlab₁.symm
    by_cases hs : U[i₁.1].2 = U[j₁].2
    · have hAj := hp.1 hs
      have hmem : z₂ ∈ C.arcs[j₁.1]'(C.harcs_len.symm ▸ j₁.2) := by
        rw [hAj, List.mem_map]; exact ⟨z₁, List.getElem_mem r₁.2, h.symm⟩
      obtain ⟨idx, hidx, hg⟩ := List.mem_iff_getElem.mp hmem
      have ⟨hk, _⟩ := cutData_arc_getElem_inj C j₁ i₂.1 ⟨idx, hidx⟩ r₂ hg
      exact i₂.2 i₁.1 (hk ▸ hij₁) (hk ▸ hlab₁.symm)
    · have hAj := hp.2 hs
      have htz2_bc : M.t0 z₂ ∈ C.bCycle := by
        refine List.mem_flatten.mpr ⟨C.arcs[j₁.1]'(C.harcs_len.symm ▸ j₁.2), List.getElem_mem _, ?_⟩
        rw [hAj, List.mem_reverse, List.mem_map]
        exact ⟨z₁, List.getElem_mem r₁.2, congrArg M.t0 h.symm⟩
      rcases C.hcycle_cover z₂ (C.hcycle_K z₂ hz2_bc) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno htz2_bc
      · exact hno hz2_bc
  · exfalso
    have hp := C.hpair i₁.1 j₁ hij₁ hlab₁.symm
    by_cases hs : U[i₁.1].2 = U[j₁].2
    · have hAj := hp.1 hs
      have htz2_bc : M.t0 z₂ ∈ C.bCycle := by
        refine List.mem_flatten.mpr ⟨C.arcs[j₁.1]'(C.harcs_len.symm ▸ j₁.2), List.getElem_mem _, ?_⟩
        rw [hAj, List.mem_map]
        exact ⟨z₁, List.getElem_mem r₁.2, by rw [← C.hM.t0_t0 (M.t2 z₁)]; exact congrArg M.t0 h.symm⟩
      rcases C.hcycle_cover z₂ (C.hcycle_K z₂ hz2_bc) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno htz2_bc
      · exact hno hz2_bc
    · have hAj := hp.2 hs
      have hmem : z₂ ∈ C.arcs[j₁.1]'(C.harcs_len.symm ▸ j₁.2) := by
        rw [hAj, List.mem_reverse, List.mem_map]; exact ⟨z₁, List.getElem_mem r₁.2, h.symm⟩
      obtain ⟨idx, hidx, hg⟩ := List.mem_iff_getElem.mp hmem
      have ⟨hk, _⟩ := cutData_arc_getElem_inj C j₁ i₂.1 ⟨idx, hidx⟩ r₂ hg
      exact i₂.2 i₁.1 (hk ▸ hij₁) (hk ▸ hlab₁.symm)

/-- Counting formula for `kVertCount M C.K` when all corners of `C.arcs` map to a single vertex of `M`:
`kVertCount M C.K + U.length / 2 = 1 + kEdgeCount M C.K`. -/
theorem canonical_vertCount_eq (C : CutData M U) (hU : IsPaired U) (hne : U ≠ [])
    (h1corner : ∀ i j : Fin U.length,
      let Ai := C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)
      let Aj := C.arcs[j.1]'(C.harcs_len.symm ▸ j.2)
      M.SameVertex
        (Ai[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))))
        (Aj[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))))) :
    kVertCount M C.K + U.length / 2 = 1 + kEdgeCount M C.K := by
  classical
  have hU_pos : 0 < U.length := List.length_pos_of_ne_nil hne
  let v₀ : Quot M.vStep :=
    Quot.mk M.vStep ((C.arcs[0]'(C.harcs_len.symm ▸ hU_pos))[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))))
  let partner : FirstOcc U → Fin U.length := fun i => (paired_exists_partner hU i).choose
  have hpartner_lt : ∀ i : FirstOcc U, i.1 < partner i := fun i => (paired_exists_partner hU i).choose_spec.1
  have hpartner_lab : ∀ i : FirstOcc U, U[partner i].1 = U[i.1].1 := fun i => (paired_exists_partner hU i).choose_spec.2
  have hidx_bij := paired_first_bij hU
  have hcard_Ifirst : 2 * Nat.card (FirstOcc U) = U.length := by
    have hc := Nat.card_congr (Equiv.ofBijective _ hidx_bij)
    rw [Nat.card_prod, (show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]), Nat.card_fin] at hc
    exact hc
  let V_K := { v : Quot M.vStep // ∃ z, Quot.mk M.vStep z = v ∧ C.K z = true }
  let IntIdx := Σ i : FirstOcc U, Fin ((C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length - 1)
  let Φ : Unit ⊕ IntIdx → V_K := fun s =>
    match s with
    | Sum.inl () =>
      ⟨v₀, (C.arcs[0]'(C.harcs_len.symm ▸ hU_pos))[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))),
        rfl, C.hcycle_K _ (List.mem_flatten.mpr ⟨_, List.getElem_mem _, List.getElem_mem _⟩)⟩
    | Sum.inr ⟨i, r⟩ =>
      let Ai := C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)
      have hr0 : r.1 < Ai.length := by have h := r.2; dsimp only [Ai]; omega
      ⟨Quot.mk M.vStep (M.t0 (Ai[r.1]'hr0)), M.t0 (Ai[r.1]'hr0), rfl,
        by rw [C.hKt0]; exact C.hcycle_K _ (List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, List.getElem_mem hr0⟩)⟩
  have hne_v0 : ∀ (i : FirstOcc U) (r : Fin ((C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length - 1)),
      (Φ (Sum.inr ⟨i, r⟩)).1 ≠ v₀ := by
    intro i r heq
    let Ai := C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)
    have hr0 : r.1 < Ai.length := by have h := r.2; dsimp only [Ai]; omega
    have hr1 : r.1 + 1 < Ai.length := by have h := r.2; dsimp only [Ai]; omega
    have hAi0_pos : 0 < Ai.length := List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
    have hsv : M.SameVertex (M.t0 (Ai[r.1]'hr0)) (Ai[0]'hAi0_pos) :=
      heq.trans (h1corner ⟨0, hU_pos⟩ i.1)
    have h2s := canonical_int_2sector C hU i r
    have h4 := kFlags_two_sector C.hM C.K C.hKt2 _ _ h2s.1 h2s.2 (Ai[0]'hAi0_pos) hsv
      (C.hcycle_K _ (List.mem_flatten.mpr ⟨Ai, List.getElem_mem _, List.getElem_mem hAi0_pos⟩))
    rcases h4 with h | h | h | h
    · have ⟨_, hr_eq⟩ := canonical_first_no_coll C hU i i ⟨0, hAi0_pos⟩ ⟨r.1, hr0⟩ (h ▸ (M.sameEdge_t0 _).symm)
      have hAi_eq : Ai[0]'hAi0_pos = Ai[r.1]'hr0 := getElem_eq_of_eq hAi0_pos hr0 hr_eq
      exact C.hM.t0_ne _ (hAi_eq.symm.trans h).symm
    · have ⟨_, hr_eq⟩ := canonical_first_no_coll C hU i i ⟨0, hAi0_pos⟩ ⟨r.1, hr0⟩
        (h ▸ ((M.sameEdge_t0 _).trans (M.sameEdge_t2 _)).symm)
      have hAi_eq : Ai[0]'hAi0_pos = Ai[r.1]'hr0 := getElem_eq_of_eq hAi0_pos hr0 hr_eq
      have h' : M.t0 (Ai[r.1]'hr0) = M.t2 (Ai[r.1]'hr0) := by
        have h1 : Ai[r.1]'hr0 = M.t2 (M.t0 (Ai[r.1]'hr0)) := hAi_eq.symm.trans h
        exact C.hM.t2_injective (by rw [C.hM.t2_t2]; exact h1.symm)
      exact C.hM.t0_ne_t2 _ h'
    · have ⟨_, hr_eq⟩ := canonical_first_no_coll C hU i i ⟨0, hAi0_pos⟩ ⟨r.1 + 1, hr1⟩ (h ▸ (M.sameEdge_t2 _).symm)
      dsimp only at hr_eq; omega
    · have h' : Ai[0]'hAi0_pos = Ai[r.1 + 1]'hr1 := by simpa [C.hM.t2_t2] using h
      have ⟨_, hr_eq⟩ := canonical_first_no_coll C hU i i ⟨0, hAi0_pos⟩ ⟨r.1 + 1, hr1⟩
        (h' ▸ M.sameEdge_refl _)
      dsimp only at hr_eq; omega
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟩ | ⟨i₁, r₁⟩) (⟨⟩ | ⟨i₂, r₂⟩) heq
      · rfl
      · exact absurd (congrArg Subtype.val heq).symm (hne_v0 i₂ r₂)
      · exact absurd (congrArg Subtype.val heq) (hne_v0 i₁ r₁)
      · congr 1
        have hr1_0 : r₁.1 < (C.arcs[i₁.1.1]'(C.harcs_len.symm ▸ i₁.1.2)).length := by have := r₁.2; omega
        have hr1_1 : r₁.1 + 1 < (C.arcs[i₁.1.1]'(C.harcs_len.symm ▸ i₁.1.2)).length := by have := r₁.2; omega
        have hr2_0 : r₂.1 < (C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2)).length := by have := r₂.2; omega
        have hsv : M.SameVertex (M.t0 ((C.arcs[i₁.1.1]'(C.harcs_len.symm ▸ i₁.1.2))[r₁.1]'hr1_0))
            (M.t0 ((C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₂.1]'hr2_0)) := congrArg Subtype.val heq
        have h2s := canonical_int_2sector C hU i₁ r₁
        have h4 := kFlags_two_sector C.hM C.K C.hKt2 _ _ h2s.1 h2s.2 _ hsv
          (by rw [C.hKt0]; exact C.hcycle_K _ (List.mem_flatten.mpr ⟨_, List.getElem_mem _, List.getElem_mem hr2_0⟩))
        rcases h4 with h | h | h | h
        · have ⟨hi, hr⟩ := canonical_first_no_coll C hU i₂ i₁ ⟨r₂.1, hr2_0⟩ ⟨r₁.1, hr1_0⟩
            ((M.sameEdge_t0 _).trans (h ▸ (M.sameEdge_t0 _).symm))
          subst hi; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr.symm))
        · have ⟨hi, hr⟩ := canonical_first_no_coll C hU i₂ i₁ ⟨r₂.1, hr2_0⟩ ⟨r₁.1, hr1_0⟩
            ((M.sameEdge_t0 _).trans (h ▸ ((M.sameEdge_t0 _).trans (M.sameEdge_t2 _)).symm))
          subst hi; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr.symm))
        · have ⟨hi, hr⟩ := canonical_first_no_coll C hU i₂ i₁ ⟨r₂.1, hr2_0⟩ ⟨r₁.1 + 1, hr1_1⟩
            ((M.sameEdge_t0 _).trans (h ▸ (M.sameEdge_t2 _).symm))
          subst hi; exfalso
          have hEq : (C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₂.1]'hr2_0 =
              (C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₁.1 + 1]'hr1_1 := getElem_eq_of_eq hr2_0 hr1_1 hr
          rw [hEq] at h; exact C.hM.t0_ne_t2 _ h
        · have h' : M.t0 ((C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₂.1]'hr2_0) =
              (C.arcs[i₁.1.1]'(C.harcs_len.symm ▸ i₁.1.2))[r₁.1 + 1]'hr1_1 := by simpa [C.hM.t2_t2] using h
          have ⟨hi, hr⟩ := canonical_first_no_coll C hU i₂ i₁ ⟨r₂.1, hr2_0⟩ ⟨r₁.1 + 1, hr1_1⟩
            ((M.sameEdge_t0 _).trans (h' ▸ M.sameEdge_refl _))
          subst hi; exfalso
          have hEq : (C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₂.1]'hr2_0 =
              (C.arcs[i₂.1.1]'(C.harcs_len.symm ▸ i₂.1.2))[r₁.1 + 1]'hr1_1 := getElem_eq_of_eq hr2_0 hr1_1 hr
          rw [hEq] at h'; exact C.hM.t0_ne _ h'
    · -- Surjectivity: every `M.t0 (arcs[k][p])` with `p + 1 < len` maps to `Φ (inr _)`, and
      -- endpoints map to `v₀`! And `arcs[k][p]` with `p ≥ 1` has `SameVertex` with `M.t0 (arcs[k][p-1])`!
      have hsurj_int : ∀ (k : Fin U.length) (p : ℕ) (hp1 : p + 1 < (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length),
          ∃ s : Unit ⊕ IntIdx, (Φ s).1 = Quot.mk M.vStep (M.t0 ((C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[p]'(by omega))) := by
        intro k p hp1
        obtain ⟨⟨bk, ik⟩, hbk⟩ := hidx_bij.2 k
        cases bk
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbk
          have hp := C.hpair ik.1 (partner ik) (hpartner_lt ik) (hpartner_lab ik).symm
          by_cases hs : U[ik.1].2 = U[partner ik].2
          · have hAj : C.arcs[k.1]'(C.harcs_len.symm ▸ k.2) = (C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2)).map M.t2 := by
              rw [← hbk]; exact hp.1 hs
            have hlen_eq : (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length = (C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2)).length := by
              rw [hAj]; simp
            refine ⟨Sum.inr ⟨ik, ⟨p, by omega⟩⟩, ?_⟩
            change M.SameVertex (M.t0 ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2))[p]'(by omega))) _
            have heq_w : (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[p]'(by omega) =
                M.t2 ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2))[p]'(by omega)) := by
              simp only [hAj, List.getElem_map]
            rw [heq_w, C.hM.t0_t2]; exact M.sameVertex_t2 _
          · have hAj : C.arcs[k.1]'(C.harcs_len.symm ▸ k.2) =
                ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2)).map (fun z => M.t0 (M.t2 z))).reverse := by
              rw [← hbk]; exact hp.2 hs
            have hlen_eq : (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length = (C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2)).length := by
              rw [hAj]; simp
            let q := (C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2)).length - 2 - p
            have hq_lt : q < (C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2)).length - 1 := by omega
            refine ⟨Sum.inr ⟨ik, ⟨q, hq_lt⟩⟩, ?_⟩
            change M.SameVertex (M.t0 ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2))[q]'(by omega))) _
            have heq_tw : M.t0 ((C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[p]'(by omega)) =
                M.t2 ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2))[q + 1]'(by omega)) := by
              simp only [hAj, List.getElem_reverse, List.getElem_map, List.length_map, C.hM.t0_t0]
              congr 1; exact getElem_eq_of_eq _ (by omega) (by omega)
            have h2s := canonical_int_2sector C hU ik ⟨q, hq_lt⟩
            have hstep : M.SameVertex (M.t0 ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2))[q]'(by omega)))
                ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2))[q + 1]'(by omega)) := by
              have hwo := h2s.1; rw [C.hM.t2_t2] at hwo; rw [← hwo]
              exact (sameVertex_vertexStep_iter M _ _).trans (M.sameVertex_t1 _)
            rw [heq_tw]; exact hstep.trans (M.sameVertex_t2 _)
        · simp only [↓reduceIte] at hbk
          refine ⟨Sum.inr ⟨ik, ⟨p, by rw [hbk]; omega⟩⟩, ?_⟩
          change Quot.mk M.vStep (M.t0 ((C.arcs[ik.1.1]'(C.harcs_len.symm ▸ ik.1.2))[p]'(by rw [hbk]; omega))) = _
          subst hbk; rfl
      have hstep_arc : ∀ (k : Fin U.length) (p : ℕ) (hp1 : p + 1 < (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length),
          M.SameVertex (M.t0 ((C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[p]'(by omega)))
            ((C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[p + 1]'hp1) := by
        intro k p hp1
        obtain ⟨hlt1, hg1⟩ := cutData_bCycle_arc_getElem C k p (by omega)
        obtain ⟨hlt2, hg2⟩ := cutData_bCycle_arc_getElem C k (p + 1) hp1
        have h1 := C.bCycle_step_sameVertex ⟨(C.arcs.take k.1).flatten.length + p, hlt1⟩
        dsimp only at h1
        have hmod : ((C.arcs.take k.1).flatten.length + p + 1) % C.bCycle.length =
            (C.arcs.take k.1).flatten.length + (p + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hg2' : C.bCycle[((C.arcs.take k.1).flatten.length + p + 1) % C.bCycle.length]'(Nat.mod_lt _ (by omega)) =
            (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[p + 1]'hp1 :=
          (getElem_eq_of_eq _ hlt2 hmod).trans hg2
        rw [hg1, hg2'] at h1; exact h1
      rintro ⟨v, z, rfl, hKz⟩
      rcases C.hcycle_cover z hKz with ⟨hz, _⟩ | ⟨_, htz⟩
      · obtain ⟨A, hA, hzA⟩ := List.mem_flatten.mp hz
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hzA
        let k' : Fin U.length := ⟨k, C.harcs_len.symm ▸ hk⟩
        have hk_len : (C.arcs[k'.1]'(C.harcs_len.symm ▸ k'.2)).length = C.arcs[k].length := rfl
        by_cases hp0 : p = 0
        · refine ⟨Sum.inl (), Subtype.ext ?_⟩
          change M.SameVertex _ (C.arcs[k][p]'hp)
          have h1 := h1corner ⟨0, hU_pos⟩ k'
          have hpw : C.arcs[k][p]'hp = C.arcs[k][0]'(by omega) := getElem_eq_of_eq hp (by omega) hp0
          rw [hpw]; exact h1
        · obtain ⟨s, hs⟩ := hsurj_int k' (p - 1) (by omega)
          refine ⟨s, Subtype.ext (hs.trans ?_)⟩
          have hst := hstep_arc k' (p - 1) (by omega)
          exact hst.trans (by rw [getElem_eq_of_eq (by omega) hp (by omega)])
      · obtain ⟨A, hA, htzA⟩ := List.mem_flatten.mp htz
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
        obtain ⟨p, hp, hg⟩ := List.mem_iff_getElem.mp htzA
        let k' : Fin U.length := ⟨k, C.harcs_len.symm ▸ hk⟩
        have hk_len : (C.arcs[k'.1]'(C.harcs_len.symm ▸ k'.2)).length = C.arcs[k].length := rfl
        have hz_eq : z = M.t0 (C.arcs[k][p]'hp) := by rw [hg, C.hM.t0_t0]
        by_cases hplast : p + 1 = C.arcs[k].length
        · let nxt : Fin U.length := ⟨(k + 1) % U.length, Nat.mod_lt _ hU_pos⟩
          have hprev_nxt : (nxt.1 + U.length - 1) % U.length = k := by
            dsimp only [nxt]
            have hkU : k < U.length := k'.2
            by_cases hklast : k + 1 = U.length
            · rw [hklast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have hmod1 : (k + 1) % U.length = k + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod1]
              have h1 : k + 1 + U.length - 1 = U.length + k := by omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hkU]
          have hcorn := C.arc_corner_sameVertex hne nxt
          have h1 := h1corner ⟨0, hU_pos⟩ nxt
          refine ⟨Sum.inl (), Subtype.ext ?_⟩
          change M.SameVertex _ z
          rw [hz_eq, getElem_eq_of_eq hp (by omega) (show p = C.arcs[k].length - 1 by omega)]
          have hcorn' : M.SameVertex (M.t0 (C.arcs[k][C.arcs[k].length - 1]'(by omega)))
              ((C.arcs[nxt.1]'(C.harcs_len.symm ▸ nxt.2))[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _)))) := by
            simpa [hprev_nxt] using hcorn
          exact h1.trans hcorn'.symm
        · obtain ⟨s, hs⟩ := hsurj_int k' p (by omega)
          refine ⟨s, Subtype.ext ?_⟩
          change (Φ s).1 = Quot.mk M.vStep z
          rw [hz_eq]; exact hs
  have hcard_VK : kVertCount M C.K = 1 + ∑ i : FirstOcc U, ((C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length - 1) := by
    have hc := Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)
    rw [card_sum_eq, (show Nat.card Unit = 1 from Nat.card_unique), Nat.card_eq_fintype_card (α := IntIdx), Fintype.card_sigma] at hc
    unfold kVertCount; change Nat.card V_K = _
    simpa [Fintype.card_fin] using hc.symm
  have hcard_EK : kEdgeCount M C.K = ∑ i : FirstOcc U, (C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length := by
    have hbc_sum : C.bCycle.length = ∑ k : Fin U.length, (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length := by
      unfold bCycle; rw [List.length_flatten]
      have hmap : C.arcs.map List.length = (List.finRange U.length).map (fun k : Fin U.length => (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length) := by
        apply List.ext_getElem (by simp [C.harcs_len])
        intro idx h1 h2; simp
      rw [hmap]
      have hfin : (Finset.univ : Finset (Fin U.length)) = (List.finRange U.length).toFinset := by ext x; simp
      rw [hfin, List.sum_toFinset _ (List.nodup_finRange U.length)]
    have hpair_sum : ∑ k : Fin U.length, (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)).length =
        2 * ∑ i : FirstOcc U, (C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length := by
      let e := Equiv.ofBijective _ hidx_bij
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have hpartner_len : ∀ i : FirstOcc U,
          (C.arcs[((paired_exists_partner hU i).choose).1]'(C.harcs_len.symm ▸ ((paired_exists_partner hU i).choose).2)).length =
          (C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length := by
        intro i
        have hp := C.hpair i.1 (partner i) (hpartner_lt i) (hpartner_lab i).symm
        by_cases hs : U[i.1].2 = U[partner i].2
        · rw [hp.1 hs]; simp
        · rw [hp.2 hs]; simp
      simp only [e, Equiv.ofBijective_apply, ↓reduceIte, Bool.false_eq_true, hpartner_len]
      omega
    have hbc2 := C.bCycle_length_eq
    omega
  have hsum_sub : (∑ i : FirstOcc U, ((C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length - 1)) + Fintype.card (FirstOcc U) =
      ∑ i : FirstOcc U, (C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length := by
    have hcard1 : Fintype.card (FirstOcc U) = ∑ _i : FirstOcc U, 1 := by simp
    rw [hcard1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 0 < (C.arcs[i.1.1]'(C.harcs_len.symm ▸ i.1.2)).length :=
      List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
    omega
  have hcard_ft : Fintype.card (FirstOcc U) = Nat.card (FirstOcc U) := (Nat.card_eq_fintype_card).symm
  omega

/-- **Canonical invariants for the sphere word `[(0, true), (0, false)]`**:
`M.eulerChar = 2` (impossible for any map with `M.eulerChar ≤ 1`!). -/
theorem canonical_sphere_eulerChar (C : CutData M [(0, true), (0, false)]) :
    M.eulerChar = 2 := by
  have hchiM := C.map_eulerChar_eq (by simp)
  have hle2 := Map.eulerChar_le_two C.hM
  classical
  have hlen2 : C.arcs.length = 2 := C.harcs_len
  let A₀ := C.arcs[0]'(by omega)
  let A₁ := C.arcs[1]'(by omega)
  have harcs_eq : C.arcs = [A₀, A₁] := by
    match h : C.arcs with
    | [x, y] => simp [A₀, A₁, h]
    | [] => simp [h] at hlen2
    | [_] => simp [h] at hlen2
    | _ :: _ :: _ :: _ => simp [h] at hlen2
  have hA1_eq : A₁ = (A₀.map (fun z => M.t0 (M.t2 z))).reverse :=
    (C.hpair ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) rfl).2 (by decide)
  have hA0_pos : 0 < A₀.length := List.length_pos_of_ne_nil (C.harcs_ne A₀ (by rw [harcs_eq]; simp))
  have hbc_eq : C.arcs.flatten = A₀ ++ A₁ := by rw [harcs_eq]; simp
  have hA1_len : A₁.length = A₀.length := by rw [hA1_eq]; simp
  have hbc_len : C.bCycle.length = A₀.length + A₁.length := by
    unfold bCycle; rw [hbc_eq]; simp [List.length_append]
  have hE : kEdgeCount M C.K = A₀.length := by
    have h1 := C.bCycle_length_eq; omega
  have hget_A0 : ∀ (r : ℕ) (hr : r < A₀.length), C.bCycle[r]'(by omega) = A₀[r]'hr := fun r hr => by
    unfold bCycle; simp only [hbc_eq, List.getElem_append_left hr]
  have hget_A1 : ∀ (r : ℕ) (hr : r < A₀.length),
      C.bCycle[A₀.length + r]'(by omega) = M.t0 (M.t2 (A₀[A₀.length - 1 - r]'(by omega))) := fun r hr => by
    unfold bCycle
    simp only [hbc_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp only [hA1_eq, List.getElem_reverse, List.getElem_map, List.length_map, List.length_reverse]
  have hwo_start : (walkOut M C.hM C.K C.hKt2
      ⟨M.t2 (A₀[0]'hA0_pos), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩).1 = A₀[0]'hA0_pos := by
    have h := C.walkOut_bCycle_step ⟨C.bCycle.length - 1, by omega⟩
    dsimp only at h
    have hglast : C.bCycle[C.bCycle.length - 1]'(by omega) = M.t0 (M.t2 (A₀[0]'hA0_pos)) := by
      refine (getElem_eq_of_eq _ _ (by omega)).trans ((hget_A1 (A₀.length - 1) (by omega)).trans ?_)
      congr 2; exact getElem_eq_of_eq _ _ (by omega)
    have harg : (⟨M.t2 (A₀[0]'hA0_pos), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩ : {z // C.K z = true}) =
        ⟨M.t0 (C.bCycle[C.bCycle.length - 1]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ := by
      apply Subtype.ext; change M.t2 _ = M.t0 _; rw [hglast, C.hM.t0_t0]
    have hm : (C.bCycle.length - 1 + 1) % C.bCycle.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [harg, h]
    exact (getElem_eq_of_eq _ _ hm).trans (hget_A0 0 hA0_pos)
  have hno_coll : ∀ p q : Fin A₀.length, p ≠ q → ¬ M.SameEdge (A₀[p.1]'p.2) (A₀[q.1]'q.2) := by
    intro p q hpq hse
    have hndA0 : A₀.Nodup := (List.nodup_append.mp (hbc_eq ▸ C.hcycle_nd)).1
    have hdisj : ∀ x ∈ A₀, x ∉ A₁ := fun x hx h1 => (List.nodup_append.mp (hbc_eq ▸ C.hcycle_nd)).2.2 x hx x h1 rfl
    rcases (M.sameEdge_iff C.hM).mp hse with h | h | h | h
    · exact hpq (Fin.ext ((List.nodup_iff_injective_getElem.mp hndA0) h.symm |> congrArg Fin.val))
    · rcases C.hcycle_cover (A₀[p.1]'p.2) (C.hcycle_K _ (by rw [hbc_eq]; simp)) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ (by rw [hbc_eq]; simp : A₀[q.1]'q.2 ∈ C.arcs.flatten))
      · exact hno (by rw [hbc_eq]; simp)
    · have hm1 : M.t0 (M.t2 (A₀[p.1]'p.2)) ∈ C.arcs.flatten := by
        rw [hbc_eq, hA1_eq]; simp; right; exact ⟨A₀[p.1]'p.2, List.getElem_mem p.2, rfl⟩
      rcases C.hcycle_cover (A₀[q.1]'q.2) (C.hcycle_K _ (by rw [hbc_eq]; simp)) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (by rw [h]; exact hm1)
      · exact hno (by rw [hbc_eq]; simp)
    · exact hdisj (A₀[q.1]'q.2) (List.getElem_mem q.2) (by
        rw [hA1_eq, List.mem_reverse, List.mem_map]; exact ⟨A₀[p.1]'p.2, List.getElem_mem p.2, h.symm⟩)
  let V_K := { v : Quot M.vStep // ∃ z, Quot.mk M.vStep z = v ∧ C.K z = true }
  let vf : Fin (A₀.length + 1) → Fin M.F := fun idx =>
    if h : idx.1 = 0 then A₀[0]'hA0_pos else M.t0 (A₀[idx.1 - 1]'(by omega))
  have hvf_K : ∀ idx, C.K (vf idx) = true := fun idx => by
    dsimp only [vf]; split_ifs
    · exact C.hcycle_K _ (by rw [hbc_eq]; simp)
    · rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)
  have hvf_inj : Function.Injective (fun idx : Fin (A₀.length + 1) =>
      (⟨Quot.mk M.vStep (vf idx), vf idx, rfl, hvf_K idx⟩ : V_K)) := by
    intro a b heq
    have hsv : M.SameVertex (vf a) (vf b) := congrArg Subtype.val heq
    by_contra hne
    have hlt_imp : ∀ x y : Fin (A₀.length + 1), x < y → ¬ M.SameVertex (vf x) (vf y) := by
      intro x y hxy h
      by_cases hx0 : x.1 = 0
      · have hy0 : y.1 ≠ 0 := by omega
        have hvx : vf x = A₀[0]'hA0_pos := by simp only [vf, dif_pos hx0]
        have hvy : vf y = M.t0 (A₀[y.1 - 1]'(by omega)) := by simp only [vf, dif_neg hy0]
        rw [hvx, hvy] at h
        have h2 := kFlags_one_sector C.hM C.K C.hKt2
          ⟨M.t2 (A₀[0]'hA0_pos), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
          (by rw [hwo_start, C.hM.t2_t2]) (M.t0 (A₀[y.1 - 1]'(by omega)))
          ((M.sameVertex_t2 _).symm.trans h)
          (by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp))
        rcases h2 with h3 | h3
        · change M.t0 (A₀[y.1 - 1]'(by omega)) = M.t2 (A₀[0]'hA0_pos) at h3
          by_cases hy1 : y.1 - 1 = 0
          · have hEq : A₀[y.1 - 1]'(by omega) = A₀[0]'hA0_pos := getElem_eq_of_eq _ _ hy1
            rw [hEq] at h3; exact C.hM.t0_ne_t2 _ h3
          · exact hno_coll ⟨y.1 - 1, by omega⟩ ⟨0, hA0_pos⟩ (fun h => hy1 (congrArg Fin.val h))
              ((M.sameEdge_t0 _).trans (by rw [h3]; exact (M.sameEdge_t2 _).symm))
        · change M.t0 (A₀[y.1 - 1]'(by omega)) = M.t2 (M.t2 (A₀[0]'hA0_pos)) at h3
          rw [C.hM.t2_t2] at h3
          by_cases hy1 : y.1 - 1 = 0
          · have hEq : A₀[y.1 - 1]'(by omega) = A₀[0]'hA0_pos := getElem_eq_of_eq _ _ hy1
            rw [hEq] at h3; exact C.hM.t0_ne _ h3
          · exact hno_coll ⟨y.1 - 1, by omega⟩ ⟨0, hA0_pos⟩ (fun h => hy1 (congrArg Fin.val h))
              ((M.sameEdge_t0 _).trans (by rw [h3]))
      · let r := x.1 - 1
        have hr_lt : r + 1 < A₀.length := by omega
        have hy0 : y.1 ≠ 0 := by omega
        have hvx : vf x = M.t0 (A₀[r]'(by omega)) := by simp only [vf, dite_eq_right_iff, r]; intro h0; exact absurd h0 hx0
        have hvy : vf y = M.t0 (A₀[y.1 - 1]'(by omega)) := by simp only [vf, dite_eq_right_iff]; intro h0; exact absurd h0 hy0
        rw [hvx, hvy] at h
        let px : {z // C.K z = true} := ⟨M.t0 (A₀[r]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
        let py : {z // C.K z = true} := ⟨M.t2 (A₀[r + 1]'hr_lt), by rw [C.hKt2]; exact C.hcycle_K _ (by rw [hbc_eq]; simp)⟩
        have hxy_wo : (walkOut M C.hM C.K C.hKt2 px).1 = M.t2 py.1 := by
          have hw := C.walkOut_bCycle_step ⟨r, by omega⟩
          dsimp only at hw
          have harg : px = ⟨M.t0 (C.bCycle[r]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ :=
            Subtype.ext (congrArg M.t0 (hget_A0 r (by omega)).symm)
          rw [harg, hw, C.hM.t2_t2]
          exact (getElem_eq_of_eq _ _ (Nat.mod_eq_of_lt (by omega))).trans (hget_A0 (r + 1) hr_lt)
        have hyx_wo : (walkOut M C.hM C.K C.hKt2 py).1 = M.t2 px.1 := by
          let idx := A₀.length + (A₀.length - 2 - r)
          have hw := C.walkOut_bCycle_step ⟨idx, by omega⟩
          dsimp only at hw
          have h1 : C.bCycle[idx]'(by omega) = M.t0 (M.t2 (A₀[r + 1]'hr_lt)) :=
            (hget_A1 (A₀.length - 2 - r) (by omega)).trans (by congr 2; exact getElem_eq_of_eq _ _ (by omega))
          have h2 : C.bCycle[(idx + 1) % C.bCycle.length]'(Nat.mod_lt _ (by omega)) = M.t0 (M.t2 (A₀[r]'(by omega))) :=
            (getElem_eq_of_eq _ _ (by dsimp only [idx]; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans
              ((hget_A1 (A₀.length - 1 - r) (by omega)).trans (by congr 2; exact getElem_eq_of_eq _ _ (by omega)))
          have harg : py = ⟨M.t0 (C.bCycle[idx]'(by omega)), by rw [C.hKt0]; exact C.hcycle_K _ (List.getElem_mem _)⟩ := by
            apply Subtype.ext; change M.t2 _ = M.t0 _; rw [h1, C.hM.t0_t0]
          rw [harg, hw, h2, C.hM.t0_t2]
        have h4 := kFlags_two_sector C.hM C.K C.hKt2 px py hxy_wo hyx_wo (M.t0 (A₀[y.1 - 1]'(by omega))) h
          (by rw [C.hKt0]; exact C.hcycle_K _ (by rw [hbc_eq]; simp))
        simp only [px, py, C.hM.t2_t2] at h4
        rcases h4 with h3 | h3 | h3 | h3
        · exact hno_coll ⟨y.1 - 1, by omega⟩ ⟨r, by omega⟩ (by intro he; have hv := congrArg Fin.val he; dsimp only at hv; omega)
            ((M.sameEdge_t0 _).trans (by rw [h3]; exact (M.sameEdge_t0 _).symm))
        · exact hno_coll ⟨y.1 - 1, by omega⟩ ⟨r, by omega⟩ (by intro he; have hv := congrArg Fin.val he; dsimp only at hv; omega)
            ((M.sameEdge_t0 _).trans (by rw [h3]; exact ((M.sameEdge_t0 _).trans (M.sameEdge_t2 _)).symm))
        · by_cases hyr : y.1 - 1 = r + 1
          · have hEq : A₀[y.1 - 1]'(by omega) = A₀[r + 1]'hr_lt := getElem_eq_of_eq _ _ hyr
            rw [hEq] at h3; exact C.hM.t0_ne_t2 _ h3
          · exact hno_coll ⟨y.1 - 1, by omega⟩ ⟨r + 1, hr_lt⟩ (fun he => hyr (congrArg Fin.val he))
              ((M.sameEdge_t0 _).trans (by rw [h3]; exact (M.sameEdge_t2 _).symm))
        · by_cases hyr : y.1 - 1 = r + 1
          · have hEq : A₀[y.1 - 1]'(by omega) = A₀[r + 1]'hr_lt := getElem_eq_of_eq _ _ hyr
            rw [hEq] at h3; exact C.hM.t0_ne _ h3
          · exact hno_coll ⟨y.1 - 1, by omega⟩ ⟨r + 1, hr_lt⟩ (fun he => hyr (congrArg Fin.val he))
              ((M.sameEdge_t0 _).trans (by rw [h3]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_imp a b hlt hsv
    · exact hlt_imp b a hgt hsv.symm
  have hcard : A₀.length + 1 ≤ kVertCount M C.K := by
    have hc := Nat.card_le_card_of_injective _ hvf_inj
    rw [Nat.card_fin] at hc; exact hc
  omega

private lemma rep_handle_length (h k : ℕ) :
    (surfaceWordToPairedAux (List.replicate h .handle) k).length = 4 * h := by
  induction h generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, surfaceWordToPairedAux, List.length_cons, ih]
    omega

private lemma canonicalHandles_length (h : ℕ) : (canonicalHandles h).length = 4 * h :=
  rep_handle_length h 0

private lemma rep_handle_countLab (h k a : ℕ) :
    countLab (surfaceWordToPairedAux (List.replicate h .handle) k) a =
      if k ≤ a ∧ a < k + 2 * h then 2 else 0 := by
  induction h generalizing k with
  | zero =>
    simp only [List.replicate_zero, surfaceWordToPairedAux, countLab, List.countP_nil]
    split_ifs <;> omega
  | succ n ih =>
    rw [List.replicate_succ, surfaceWordToPairedAux,
      countLab_cons, countLab_cons, countLab_cons, countLab_cons, ih (k + 2)]
    dsimp only; split_ifs <;> omega

private lemma canonicalHandles_isPaired (h : ℕ) : IsPaired (canonicalHandles h) := fun a => by
  unfold canonicalHandles surfaceWordToPaired
  rw [rep_handle_countLab]; split_ifs <;> [right; left] <;> rfl

private lemma rep_handle_getElem (h k q : ℕ) (hq : q < h) :
    (surfaceWordToPairedAux (List.replicate h .handle) k)[4 * q]'(by rw [rep_handle_length]; omega) = (k + 2 * q, true) ∧
    (surfaceWordToPairedAux (List.replicate h .handle) k)[4 * q + 1]'(by rw [rep_handle_length]; omega) = (k + 2 * q + 1, true) ∧
    (surfaceWordToPairedAux (List.replicate h .handle) k)[4 * q + 2]'(by rw [rep_handle_length]; omega) = (k + 2 * q, false) ∧
    (surfaceWordToPairedAux (List.replicate h .handle) k)[4 * q + 3]'(by rw [rep_handle_length]; omega) = (k + 2 * q + 1, false) := by
  induction h generalizing k q with
  | zero => omega
  | succ n ih =>
    cases q with
    | zero =>
      simp only [List.replicate_succ, surfaceWordToPairedAux]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ q' =>
      have h1 := ih (k + 2) q' (by omega)
      simp only [List.replicate_succ, surfaceWordToPairedAux]
      have ha : k + 2 + 2 * q' = k + 2 * (q' + 1) := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (getElem_eq_of_eq _ (by simp only [List.length_cons, rep_handle_length]; omega) (show 4 * (q' + 1) = 4 * q' + 4 by omega)).trans
          (by simpa [ha] using h1.1)
      · exact (getElem_eq_of_eq _ (by simp only [List.length_cons, rep_handle_length]; omega) (show 4 * (q' + 1) + 1 = (4 * q' + 1) + 4 by omega)).trans
          (by simpa [ha] using h1.2.1)
      · exact (getElem_eq_of_eq _ (by simp only [List.length_cons, rep_handle_length]; omega) (show 4 * (q' + 1) + 2 = (4 * q' + 2) + 4 by omega)).trans
          (by simpa [ha] using h1.2.2.1)
      · exact (getElem_eq_of_eq _ (by simp only [List.length_cons, rep_handle_length]; omega) (show 4 * (q' + 1) + 3 = (4 * q' + 3) + 4 by omega)).trans
          (by simpa [ha] using h1.2.2.2)

private lemma canonicalHandles_getElem (h q : ℕ) (hq : q < h) :
    (canonicalHandles h)[4 * q]'(by rw [canonicalHandles_length]; omega) = (2 * q, true) ∧
    (canonicalHandles h)[4 * q + 1]'(by rw [canonicalHandles_length]; omega) = (2 * q + 1, true) ∧
    (canonicalHandles h)[4 * q + 2]'(by rw [canonicalHandles_length]; omega) = (2 * q, false) ∧
    (canonicalHandles h)[4 * q + 3]'(by rw [canonicalHandles_length]; omega) = (2 * q + 1, false) := by
  simpa [canonicalHandles, surfaceWordToPaired] using rep_handle_getElem h 0 q hq

private lemma rep_crosscap_length (g k : ℕ) :
    (surfaceWordToPairedAux (List.replicate g .crosscap) k).length = 2 * g := by
  induction g generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, surfaceWordToPairedAux, List.length_cons, ih]
    omega

private lemma canonicalCrosscaps_length (g : ℕ) : (canonicalCrosscaps g).length = 2 * g :=
  rep_crosscap_length g 0

private lemma rep_crosscap_countLab (g k a : ℕ) :
    countLab (surfaceWordToPairedAux (List.replicate g .crosscap) k) a =
      if k ≤ a ∧ a < k + g then 2 else 0 := by
  induction g generalizing k with
  | zero =>
    simp only [List.replicate_zero, surfaceWordToPairedAux, countLab, List.countP_nil]
    split_ifs <;> omega
  | succ n ih =>
    rw [List.replicate_succ, surfaceWordToPairedAux, countLab_cons, countLab_cons, ih (k + 1)]
    dsimp only; split_ifs <;> omega

private lemma canonicalCrosscaps_isPaired (g : ℕ) : IsPaired (canonicalCrosscaps g) := fun a => by
  unfold canonicalCrosscaps surfaceWordToPaired
  rw [rep_crosscap_countLab]; split_ifs <;> [right; left] <;> rfl

private lemma rep_crosscap_getElem (g k q : ℕ) (hq : q < g) :
    (surfaceWordToPairedAux (List.replicate g .crosscap) k)[2 * q]'(by rw [rep_crosscap_length]; omega) = (k + q, true) ∧
    (surfaceWordToPairedAux (List.replicate g .crosscap) k)[2 * q + 1]'(by rw [rep_crosscap_length]; omega) = (k + q, true) := by
  induction g generalizing k q with
  | zero => omega
  | succ n ih =>
    cases q with
    | zero =>
      simp only [List.replicate_succ, surfaceWordToPairedAux]
      exact ⟨rfl, rfl⟩
    | succ q' =>
      have h1 := ih (k + 1) q' (by omega)
      simp only [List.replicate_succ, surfaceWordToPairedAux]
      have ha : k + 1 + q' = k + (q' + 1) := by omega
      refine ⟨?_, ?_⟩
      · exact (getElem_eq_of_eq _ (by simp only [List.length_cons, rep_crosscap_length]; omega) (show 2 * (q' + 1) = 2 * q' + 2 by omega)).trans
          (by simpa [ha] using h1.1)
      · exact (getElem_eq_of_eq _ (by simp only [List.length_cons, rep_crosscap_length]; omega) (show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega)).trans
          (by simpa [ha] using h1.2)

private lemma canonicalCrosscaps_getElem (g q : ℕ) (hq : q < g) :
    (canonicalCrosscaps g)[2 * q]'(by rw [canonicalCrosscaps_length]; omega) = (q, true) ∧
    (canonicalCrosscaps g)[2 * q + 1]'(by rw [canonicalCrosscaps_length]; omega) = (q, true) := by
  simpa [canonicalCrosscaps, surfaceWordToPaired] using rep_crosscap_getElem g 0 q hq

/-- **Canonical invariants for `canonicalHandles h` (`h ≥ 1`)**:
`M.eulerChar = 2 - 2 * h` and `M.IsOrientable`. -/
theorem canonical_handles_invariants {h : ℕ} (hh : 1 ≤ h) (C : CutData M (canonicalHandles h)) :
    M.eulerChar = 2 - 2 * (h : ℤ) ∧ M.IsOrientable := by
  have hU_len : (canonicalHandles h).length = 4 * h := canonicalHandles_length h
  have hU_ne : canonicalHandles h ≠ [] := by intro he; rw [he] at hU_len; simp at hU_len; omega
  have hpaired : IsPaired (canonicalHandles h) := canonicalHandles_isPaired h
  have hori : M.IsOrientable := by
    refine C.isOrientable_of_all_opp_sign hpaired ?_
    exact (wordIsOrientable_iff_no_same_sign hpaired).mp (by
      intro i j hij hlab
      have hget : ∀ k : Fin (canonicalHandles h).length,
          (canonicalHandles h)[k.1]'k.2 =
            match k.1 % 4 with
            | 0 => (2 * (k.1 / 4), true)
            | 1 => (2 * (k.1 / 4) + 1, true)
            | 2 => (2 * (k.1 / 4), false)
            | _ => (2 * (k.1 / 4) + 1, false) := by
        intro k
        have hq : k.1 / 4 < h := by have := k.2; omega
        have hg := canonicalHandles_getElem h (k.1 / 4) hq
        have hrem : k.1 % 4 = 0 ∨ k.1 % 4 = 1 ∨ k.1 % 4 = 2 ∨ k.1 % 4 = 3 := by omega
        rcases hrem with hr | hr | hr | hr
        · simp only [hr]; exact (getElem_eq_of_eq k.2 (by omega) (by omega)).trans hg.1
        · simp only [hr]; exact (getElem_eq_of_eq k.2 (by omega) (by omega)).trans hg.2.1
        · simp only [hr]; exact (getElem_eq_of_eq k.2 (by omega) (by omega)).trans hg.2.2.1
        · simp only [hr]; exact (getElem_eq_of_eq k.2 (by omega) (by omega)).trans hg.2.2.2
      have hgi := hget i; have hgj := hget j
      change ((canonicalHandles h)[i.1]'i.2).1 = ((canonicalHandles h)[j.1]'j.2).1 at hlab
      change ((canonicalHandles h)[i.1]'i.2).2 ≠ ((canonicalHandles h)[j.1]'j.2).2
      rw [hgi, hgj] at hlab ⊢
      have hi4 : i.1 % 4 = 0 ∨ i.1 % 4 = 1 ∨ i.1 % 4 = 2 ∨ i.1 % 4 = 3 := by omega
      have hj4 : j.1 % 4 = 0 ∨ j.1 % 4 = 1 ∨ j.1 % 4 = 2 ∨ j.1 % 4 = 3 := by omega
      have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rcases hi4 with h1 | h1 | h1 | h1 <;> rcases hj4 with h2 | h2 | h2 | h2 <;>
        simp [h1, h2] at hlab ⊢ <;> omega)
  have h1corner : ∀ i j : Fin (canonicalHandles h).length,
      let Ai := C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)
      let Aj := C.arcs[j.1]'(C.harcs_len.symm ▸ j.2)
      M.SameVertex
        (Ai[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))))
        (Aj[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _)))) := by
    let startF : Fin (canonicalHandles h).length → Fin M.F := fun k =>
      (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _)))
    let endF : Fin (canonicalHandles h).length → Fin M.F := fun k =>
      let Ak := C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)
      M.t0 (Ak[Ak.length - 1]'(by
        have hpos : 0 < Ak.length := List.length_pos_of_ne_nil (C.harcs_ne Ak (List.getElem_mem _))
        omega))
    have hcorn : ∀ k : Fin (canonicalHandles h).length,
        M.SameVertex (endF k) (startF ⟨(k.1 + 1) % (canonicalHandles h).length, Nat.mod_lt _ (by omega)⟩) := by
      intro k
      let nxt : Fin (canonicalHandles h).length := ⟨(k.1 + 1) % (canonicalHandles h).length, Nat.mod_lt _ (by omega)⟩
      have hprev : (nxt.1 + (canonicalHandles h).length - 1) % (canonicalHandles h).length = k.1 := by
        dsimp only [nxt]
        have hklt : k.1 < (canonicalHandles h).length := k.2
        by_cases hkl : k.1 + 1 = (canonicalHandles h).length
        · rw [hkl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hm1 : (k.1 + 1) % (canonicalHandles h).length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have h1 : k.1 + 1 + (canonicalHandles h).length - 1 = (canonicalHandles h).length + k.1 := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hklt]
      simpa [startF, endF, hprev] using C.arc_corner_sameVertex hU_ne nxt
    have hblock : ∀ q : ℕ, (hq : q < h) →
        M.SameVertex (startF ⟨4 * q, by omega⟩) (startF ⟨4 * q + 1, by omega⟩) ∧
        M.SameVertex (startF ⟨4 * q + 1, by omega⟩) (startF ⟨4 * q + 2, by omega⟩) ∧
        M.SameVertex (startF ⟨4 * q + 2, by omega⟩) (startF ⟨4 * q + 3, by omega⟩) ∧
        M.SameVertex (startF ⟨4 * q + 3, by omega⟩) (startF ⟨(4 * q + 4) % (canonicalHandles h).length, Nat.mod_lt _ (by omega)⟩) := by
      intro q hq
      have hg := canonicalHandles_getElem h q hq
      let i0 : Fin (canonicalHandles h).length := ⟨4 * q, by omega⟩
      let i1 : Fin (canonicalHandles h).length := ⟨4 * q + 1, by omega⟩
      let i2 : Fin (canonicalHandles h).length := ⟨4 * q + 2, by omega⟩
      let i3 : Fin (canonicalHandles h).length := ⟨4 * q + 3, by omega⟩
      have hp02 : C.arcs[i2.1]'(C.harcs_len.symm ▸ i2.2) =
          ((C.arcs[i0.1]'(C.harcs_len.symm ▸ i0.2)).map (fun z => M.t0 (M.t2 z))).reverse :=
        (C.hpair i0 i2 (by change 4 * q < 4 * q + 2; omega) (by simp [i0, i2, hg.1, hg.2.2.1])).2
          (by simp [i0, i2, hg.1, hg.2.2.1])
      have hp13 : C.arcs[i3.1]'(C.harcs_len.symm ▸ i3.2) =
          ((C.arcs[i1.1]'(C.harcs_len.symm ▸ i1.2)).map (fun z => M.t0 (M.t2 z))).reverse :=
        (C.hpair i1 i3 (by change 4 * q + 1 < 4 * q + 3; omega) (by simp [i1, i3, hg.2.1, hg.2.2.2])).2
          (by simp [i1, i3, hg.2.1, hg.2.2.2])
      have hopp_se : ∀ (a b : Fin (canonicalHandles h).length),
          C.arcs[b.1]'(C.harcs_len.symm ▸ b.2) =
            ((C.arcs[a.1]'(C.harcs_len.symm ▸ a.2)).map (fun z => M.t0 (M.t2 z))).reverse →
          M.SameVertex (startF a) (endF b) ∧ M.SameVertex (endF a) (startF b) := by
        intro a b hab
        have hpos : 0 < (C.arcs[a.1]'(C.harcs_len.symm ▸ a.2)).length :=
          List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
        have hposb : 0 < (C.arcs[b.1]'(C.harcs_len.symm ▸ b.2)).length :=
          List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
        constructor
        · change M.SameVertex _ (M.t0 ((C.arcs[b.1]'(C.harcs_len.symm ▸ b.2))[(C.arcs[b.1]'(C.harcs_len.symm ▸ b.2)).length - 1]'(by omega)))
          simp only [hab, List.getElem_reverse, List.getElem_map, List.length_reverse, List.length_map]
          have h0 : (C.arcs[a.1]'(C.harcs_len.symm ▸ a.2)).length - 1 - ((C.arcs[a.1]'(C.harcs_len.symm ▸ a.2)).length - 1) = 0 := by omega
          simp only [h0, C.hM.t0_t0]
          exact M.sameVertex_t2 _
        · change M.SameVertex (M.t0 _) ((C.arcs[b.1]'(C.harcs_len.symm ▸ b.2))[0]'hposb)
          simp only [hab, List.getElem_reverse, List.getElem_map, List.length_reverse, List.length_map, Nat.sub_zero]
          rw [C.hM.t0_t2]
          exact M.sameVertex_t2 _
      have h02 := hopp_se i0 i2 hp02
      have h13 := hopp_se i1 i3 hp13
      have hc0 : M.SameVertex (endF i0) (startF i1) := by
        have := hcorn i0; simpa [i0, i1, Nat.mod_eq_of_lt (show 4 * q + 1 < (canonicalHandles h).length by omega)] using this
      have hc1 : M.SameVertex (endF i1) (startF i2) := by
        have := hcorn i1; simpa [i1, i2, Nat.mod_eq_of_lt (show 4 * q + 2 < (canonicalHandles h).length by omega)] using this
      have hc2 : M.SameVertex (endF i2) (startF i3) := by
        have := hcorn i2; simpa [i2, i3, Nat.mod_eq_of_lt (show 4 * q + 3 < (canonicalHandles h).length by omega)] using this
      have hc3 : M.SameVertex (endF i3) (startF ⟨(4 * q + 4) % (canonicalHandles h).length, Nat.mod_lt _ (by omega)⟩) := by
        have := hcorn i3; simpa [i3, show 4 * q + 3 + 1 = 4 * q + 4 by omega] using this
      have hs12 : M.SameVertex (startF i1) (startF i2) := hc0.symm.trans h02.2
      have hs23 : M.SameVertex (startF i2) (startF i3) := hc1.symm.trans h13.2
      have hs03 : M.SameVertex (startF i0) (startF i3) := h02.1.trans hc2
      have hs01 : M.SameVertex (startF i0) (startF i1) := hs03.trans (hs23.symm.trans hs12.symm)
      have hs34 : M.SameVertex (startF i3) (startF ⟨(4 * q + 4) % (canonicalHandles h).length, Nat.mod_lt _ (by omega)⟩) :=
        hs23.symm.trans (hs12.symm.trans (h13.1.trans hc3))
      exact ⟨hs01, hs12, hs23, hs34⟩
    have hall : ∀ n : ℕ, (hn : n < (canonicalHandles h).length) →
        M.SameVertex (startF ⟨0, by omega⟩) (startF ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero => intro _; exact M.sameVertex_refl _
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hq : n / 4 < h := by omega
        have hb := hblock (n / 4) hq
        have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hrem with hr | hr | hr | hr
        · have heq1 : (⟨4 * (n / 4), by omega⟩ : Fin (canonicalHandles h).length) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨4 * (n / 4) + 1, by omega⟩ : Fin (canonicalHandles h).length) = ⟨n + 1, hn⟩ := Fin.ext (by dsimp; omega)
          exact hprev.trans (heq1 ▸ heq2 ▸ hb.1)
        · have heq1 : (⟨4 * (n / 4) + 1, by omega⟩ : Fin (canonicalHandles h).length) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨4 * (n / 4) + 2, by omega⟩ : Fin (canonicalHandles h).length) = ⟨n + 1, hn⟩ := Fin.ext (by dsimp; omega)
          exact hprev.trans (heq1 ▸ heq2 ▸ hb.2.1)
        · have heq1 : (⟨4 * (n / 4) + 2, by omega⟩ : Fin (canonicalHandles h).length) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨4 * (n / 4) + 3, by omega⟩ : Fin (canonicalHandles h).length) = ⟨n + 1, hn⟩ := Fin.ext (by dsimp; omega)
          exact hprev.trans (heq1 ▸ heq2 ▸ hb.2.2.1)
        · have heq1 : (⟨4 * (n / 4) + 3, by omega⟩ : Fin (canonicalHandles h).length) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨(4 * (n / 4) + 4) % (canonicalHandles h).length, Nat.mod_lt _ (by omega)⟩ : Fin (canonicalHandles h).length) = ⟨n + 1, hn⟩ :=
            Fin.ext (by dsimp; rw [show 4 * (n / 4) + 4 = n + 1 by omega, Nat.mod_eq_of_lt hn])
          exact hprev.trans (heq1 ▸ heq2 ▸ hb.2.2.2)
    intro i j
    exact (hall i.1 i.2).symm.trans (hall j.1 j.2)
  have hvc := C.canonical_vertCount_eq hpaired hU_ne h1corner
  have hchi := C.map_eulerChar_eq hU_ne
  refine ⟨?_, hori⟩
  rw [hU_len] at hvc
  omega

/-- **Canonical invariants for `canonicalCrosscaps g` (`g ≥ 1`)**:
`M.eulerChar = 2 - g` and `¬ M.IsOrientable`. -/
theorem canonical_crosscaps_invariants {g : ℕ} (hg : 1 ≤ g) (C : CutData M (canonicalCrosscaps g)) :
    M.eulerChar = 2 - (g : ℤ) ∧ ¬ M.IsOrientable := by
  have hU_len : (canonicalCrosscaps g).length = 2 * g := canonicalCrosscaps_length g
  have hU_ne : canonicalCrosscaps g ≠ [] := by intro he; rw [he] at hU_len; simp at hU_len; omega
  have hpaired : IsPaired (canonicalCrosscaps g) := canonicalCrosscaps_isPaired g
  have hnonori : ¬ M.IsOrientable := by
    have hg0 := canonicalCrosscaps_getElem g 0 (by omega)
    exact C.not_isOrientable_of_same_sign (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by change 0 < 1; omega)
      (by simp [hg0.1, hg0.2]) (by simp [hg0.1, hg0.2])
  have h1corner : ∀ i j : Fin (canonicalCrosscaps g).length,
      let Ai := C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)
      let Aj := C.arcs[j.1]'(C.harcs_len.symm ▸ j.2)
      M.SameVertex
        (Ai[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))))
        (Aj[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _)))) := by
    let startF : Fin (canonicalCrosscaps g).length → Fin M.F := fun k =>
      (C.arcs[k.1]'(C.harcs_len.symm ▸ k.2))[0]'(List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _)))
    let endF : Fin (canonicalCrosscaps g).length → Fin M.F := fun k =>
      let Ak := C.arcs[k.1]'(C.harcs_len.symm ▸ k.2)
      M.t0 (Ak[Ak.length - 1]'(by
        have hpos : 0 < Ak.length := List.length_pos_of_ne_nil (C.harcs_ne Ak (List.getElem_mem _))
        omega))
    have hcorn : ∀ k : Fin (canonicalCrosscaps g).length,
        M.SameVertex (endF k) (startF ⟨(k.1 + 1) % (canonicalCrosscaps g).length, Nat.mod_lt _ (by omega)⟩) := by
      intro k
      let nxt : Fin (canonicalCrosscaps g).length := ⟨(k.1 + 1) % (canonicalCrosscaps g).length, Nat.mod_lt _ (by omega)⟩
      have hprev : (nxt.1 + (canonicalCrosscaps g).length - 1) % (canonicalCrosscaps g).length = k.1 := by
        dsimp only [nxt]
        have hklt : k.1 < (canonicalCrosscaps g).length := k.2
        by_cases hkl : k.1 + 1 = (canonicalCrosscaps g).length
        · rw [hkl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hm1 : (k.1 + 1) % (canonicalCrosscaps g).length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have h1 : k.1 + 1 + (canonicalCrosscaps g).length - 1 = (canonicalCrosscaps g).length + k.1 := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hklt]
      simpa [startF, endF, hprev] using C.arc_corner_sameVertex hU_ne nxt
    have hblock : ∀ q : ℕ, (hq : q < g) →
        M.SameVertex (startF ⟨2 * q, by omega⟩) (startF ⟨2 * q + 1, by omega⟩) ∧
        M.SameVertex (startF ⟨2 * q + 1, by omega⟩) (startF ⟨(2 * q + 2) % (canonicalCrosscaps g).length, Nat.mod_lt _ (by omega)⟩) := by
      intro q hq
      have hqg := canonicalCrosscaps_getElem g q hq
      let i0 : Fin (canonicalCrosscaps g).length := ⟨2 * q, by omega⟩
      let i1 : Fin (canonicalCrosscaps g).length := ⟨2 * q + 1, by omega⟩
      have hp01 : C.arcs[i1.1]'(C.harcs_len.symm ▸ i1.2) = (C.arcs[i0.1]'(C.harcs_len.symm ▸ i0.2)).map M.t2 :=
        (C.hpair i0 i1 (by change 2 * q < 2 * q + 1; omega) (by simp [i0, i1, hqg.1, hqg.2])).1
          (by simp [i0, i1, hqg.1, hqg.2])
      have hpos1 : 0 < (C.arcs[i1.1]'(C.harcs_len.symm ▸ i1.2)).length :=
        List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
      have hs01 : M.SameVertex (startF i0) (startF i1) := by
        change M.SameVertex _ ((C.arcs[i1.1]'(C.harcs_len.symm ▸ i1.2))[0]'hpos1)
        simp only [hp01, List.getElem_map]
        exact M.sameVertex_t2 _
      have he01 : M.SameVertex (endF i0) (endF i1) := by
        change M.SameVertex (M.t0 _) (M.t0 ((C.arcs[i1.1]'(C.harcs_len.symm ▸ i1.2))[(C.arcs[i1.1]'(C.harcs_len.symm ▸ i1.2)).length - 1]'(by omega)))
        simp only [hp01, List.getElem_map, List.length_map, C.hM.t0_t2]
        exact M.sameVertex_t2 _
      have hc0 : M.SameVertex (endF i0) (startF i1) := by
        have := hcorn i0; simpa [i0, i1, Nat.mod_eq_of_lt (show 2 * q + 1 < (canonicalCrosscaps g).length by omega)] using this
      have hc1 : M.SameVertex (endF i1) (startF ⟨(2 * q + 2) % (canonicalCrosscaps g).length, Nat.mod_lt _ (by omega)⟩) := by
        have := hcorn i1; simpa [i1, show 2 * q + 1 + 1 = 2 * q + 2 by omega] using this
      exact ⟨hs01, hc0.symm.trans (he01.trans hc1)⟩
    have hall : ∀ n : ℕ, (hn : n < (canonicalCrosscaps g).length) →
        M.SameVertex (startF ⟨0, by omega⟩) (startF ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero => intro _; exact M.sameVertex_refl _
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hq : n / 2 < g := by omega
        have hb := hblock (n / 2) hq
        have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hrem with hr | hr
        · have heq1 : (⟨2 * (n / 2), by omega⟩ : Fin (canonicalCrosscaps g).length) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨2 * (n / 2) + 1, by omega⟩ : Fin (canonicalCrosscaps g).length) = ⟨n + 1, hn⟩ := Fin.ext (by dsimp; omega)
          exact hprev.trans (heq1 ▸ heq2 ▸ hb.1)
        · have heq1 : (⟨2 * (n / 2) + 1, by omega⟩ : Fin (canonicalCrosscaps g).length) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨(2 * (n / 2) + 2) % (canonicalCrosscaps g).length, Nat.mod_lt _ (by omega)⟩ : Fin (canonicalCrosscaps g).length) = ⟨n + 1, hn⟩ :=
            Fin.ext (by dsimp; rw [show 2 * (n / 2) + 2 = n + 1 by omega, Nat.mod_eq_of_lt hn])
          exact hprev.trans (heq1 ▸ heq2 ▸ hb.2)
    intro i j
    exact (hall i.1 i.2).symm.trans (hall j.1 j.2)
  have hvc := C.canonical_vertCount_eq hpaired hU_ne h1corner
  have hchi := C.map_eulerChar_eq hU_ne
  refine ⟨?_, hnonori⟩
  rw [hU_len] at hvc
  omega

end CutData

/-! ## 5. Initial cut-graph from a dual spanning tree (`exists_initial_cutData`) -/

private lemma faceStep_pos_period {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    0 < Function.minimalPeriod M.faceStep x := by
  have hinj : Function.Injective M.faceStep := hM.t1_injective.comp hM.t0_injective
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => M.faceStep^[n] x)
  have hlt : ∃ d > 0, M.faceStep^[d] x = x := by
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨b - a, by omega, hinj.iterate a ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]
      exact heq.symm
    · refine ⟨a - b, by omega, hinj.iterate b ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]
      exact heq
  obtain ⟨d, hd, hper⟩ := hlt
  exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨d, hd, hper⟩

/-- Partial dual face-tree state during BFS growth of a dual spanning tree. -/
private structure DualTreeState (M : Map) (hM : M.IsClosed) (k : ℕ) where
  R : Finset (Quot M.fStep)
  T : Fin M.F → Bool
  bc : List (Fin M.F)
  hRcard : R.card = k
  hTk : kEdgeCount M T + 1 = k
  hTt0 : ∀ z, T (M.t0 z) = T z
  hTt2 : ∀ z, T (M.t2 z) = T z
  hTinR : ∀ z, T z = true → Quot.mk M.fStep z ∈ R
  hconnR : ∀ a b : Fin M.F, Quot.mk M.fStep a ∈ R → Quot.mk M.fStep b ∈ R →
    Relation.EqvGen (inlStep M (fun z => !T z)) a b
  hbc_nd : bc.Nodup
  hbc_inR : ∀ z ∈ bc, Quot.mk M.fStep z ∈ R ∧ T z = false
  hbc_cov : ∀ z : Fin M.F, Quot.mk M.fStep z ∈ R → T z = false →
    (z ∈ bc ∧ M.t0 z ∉ bc) ∨ (z ∉ bc ∧ M.t0 z ∈ bc)
  hbc_step : ∀ i : Fin bc.length,
    (walkOut M hM (fun z => !T z) (fun w => by simp [hTt2])
      ⟨M.t0 (bc[i.1]'i.2), by simp [hTt0, (hbc_inR _ (List.getElem_mem i.2)).2]⟩).1 =
    bc[(i.1 + 1) % bc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))

/-- Base case (`k = 1`) of dual spanning tree growth: a single face `{f₀}` with its face cycle. -/
private lemma dualTreeState_base {M : Map} (hM : M.IsClosed) :
    Nonempty (DualTreeState M hM 1) := by
  classical
  let x₀ : Fin M.F := ⟨0, hM.F_pos⟩
  let f₀ : Quot M.fStep := Quot.mk M.fStep x₀
  let L := Function.minimalPeriod M.faceStep x₀
  have hL_pos : 0 < L := faceStep_pos_period hM x₀
  let bc : List (Fin M.F) := List.ofFn fun i : Fin L => M.faceStep^[i.1] x₀
  have hbc_len : bc.length = L := List.length_ofFn
  refine ⟨⟨{f₀}, fun _ => false, bc, Finset.card_singleton f₀, ?_, fun _ => rfl, fun _ => rfl,
    (fun _ h => by cases h), ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h0 : kEdgeCount M (fun _ => false) = 0 := by
      unfold kEdgeCount
      haveI : IsEmpty { e : Quot M.eStep // ∃ z : Fin M.F, Quot.mk M.eStep z = e ∧ false = true } :=
        ⟨fun ⟨_, _, _, h⟩ => by cases h⟩
      simp
    rw [h0]
  · intro a b ha hb
    rw [Finset.mem_singleton] at ha hb
    have hsf : M.SameFace a b := ha.trans hb.symm
    exact eqvGen_map' id (fun u v huv => by
      rcases huv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (Map.sameFace_iff_eqvGen.mp hsf)
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hiL : i < L := hbc_len ▸ hi
    have hjL : j < L := hbc_len ▸ hj
    simp only [bc, List.getElem_ofFn] at heq
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hiL hjL).mp heq)
  · intro z hz
    simp only [bc, List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact ⟨Finset.mem_singleton.mpr (sameFace_faceStep_iter M x₀ i.1).symm, rfl⟩
  · intro z hz _
    rw [Finset.mem_singleton] at hz
    have hsf : M.SameFace x₀ z := hz.symm
    rcases hM.sameFace_iff_orbits.mp hsf with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      refine ⟨?_, ?_⟩
      · simp only [bc, List.mem_ofFn]
        refine ⟨⟨m % L, Nat.mod_lt m hL_pos⟩, Function.iterate_mod_minimalPeriod_eq⟩
      · simp only [bc, List.mem_ofFn]; rintro ⟨j, hj⟩
        have h1 : M.SameFaceOrbit x₀ (M.t0 (M.faceStep^[m] x₀)) := ⟨j.1, hj⟩
        have h2 : M.SameFaceOrbit (M.faceStep^[m] x₀) x₀ := hM.sameFaceOrbit_symm ⟨m, rfl⟩
        rcases h2 with ⟨a, ha⟩; rcases h1 with ⟨b, hb⟩
        exact hM.not_sameFaceOrbit_t0 (M.faceStep^[m] x₀)
          ⟨b + a, by rw [Function.iterate_add_apply, ha, hb]⟩
    · right
      refine ⟨?_, ?_⟩
      · simp only [bc, List.mem_ofFn]; rintro ⟨j, hj⟩
        have h1 : M.SameFaceOrbit (M.t0 x₀) (M.faceStep^[m] (M.t0 x₀)) := ⟨m, rfl⟩
        have h2 : M.SameFaceOrbit x₀ (M.faceStep^[j.1] x₀) := ⟨j.1, rfl⟩
        rw [hj] at h2
        rcases hM.sameFaceOrbit_symm h1 with ⟨a, ha⟩
        rcases h2 with ⟨b, hb⟩
        exact hM.not_sameFaceOrbit_t0 x₀ ⟨a + b, by rw [Function.iterate_add_apply, hb, ha]⟩
      · simp only [bc, List.mem_ofFn]
        have h1 : M.t0 (M.faceStep^[m] (M.t0 x₀)) = (M.t0 ∘ M.t1)^[m] x₀ := by
          change M.t0 ((M.t1 ∘ M.t0)^[m] (M.t0 x₀)) = (M.t0 ∘ M.t1)^[m] x₀
          rw [DihedralPair.left_iterate_comp M.t0 M.t1 m (M.t0 x₀), hM.t0_t0]
        obtain ⟨m', hm'⟩ := DihedralPair.inv_in_orbit hM.t0_involutive hM.t1_involutive x₀ m
        have h2 : M.faceStep^[m'] x₀ = M.t0 (M.faceStep^[m] (M.t0 x₀)) := hm'.trans h1.symm
        refine ⟨⟨m' % L, Nat.mod_lt m' hL_pos⟩, ?_⟩
        rw [Function.iterate_mod_minimalPeriod_eq, h2]
  · intro i
    have h1 : walkOutSteps M hM (fun _ => true) ⟨M.t0 (bc[i.1]'i.2), rfl⟩ = 1 := by
      apply le_antisymm
      · exact Nat.find_min' _ ⟨le_rfl, rfl⟩
      · exact walkOutSteps_pos hM _ _
    change M.t1 (M.vertexStep^[walkOutSteps M hM (fun _ => true) _ - 1] (M.t0 (bc[i.1]'i.2))) = _
    rw [h1, Nat.sub_self, Function.iterate_zero, id_eq]
    simp only [bc, List.getElem_ofFn, hbc_len]
    change M.faceStep (M.faceStep^[i.1] x₀) = M.faceStep^[(i.1 + 1) % L] x₀
    rw [← Function.iterate_succ_apply' M.faceStep i.1 x₀, Function.iterate_mod_minimalPeriod_eq]

/-- Inductive step of dual spanning tree growth: merge one adjacent face outside `R` across a
boundary edge `x ∈ bc`. -/
private lemma dualTreeState_step {M : Map} (hM : M.IsClosed) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < Nat.card (Quot M.fStep)) (st : DualTreeState M hM k) :
    Nonempty (DualTreeState M hM (k + 1)) := by
  classical
  haveI : Fintype (Quot M.fStep) := Fintype.ofFinite _
  rcases st with ⟨R, T, bc, hRcard, hTk, hTt0, hTt2, hTinR, hconnR, hbc_nd, hbc_inR, hbc_cov, hbc_step⟩
  -- Find a boundary edge `x` crossing from `R` to a new face `f' ∉ R`!
  have hex_cross : ∃ x : Fin M.F, Quot.mk M.fStep x ∈ R ∧ Quot.mk M.fStep (M.t2 x) ∉ R := by
    have hex_out : ∃ f' : Quot M.fStep, f' ∉ R := by
      by_contra hall; push Not at hall
      have hR_univ : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hcard_u : R.card = Nat.card (Quot M.fStep) := by
        rw [hR_univ, Finset.card_univ, Nat.card_eq_fintype_card]
      omega
    obtain ⟨f', hf'⟩ := hex_out
    obtain ⟨y, rfl⟩ := Quot.exists_rep f'
    obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨x₀, rfl⟩ := Quot.exists_rep f₀
    have hsym : ∀ a b, M.step a b → M.step b a := by
      intro a b h
      rcases h with rfl | rfl | rfl
      · exact Or.inl (hM.t0_t0 a).symm
      · exact Or.inr (Or.inl (hM.t1_t1 a).symm)
      · exact Or.inr (Or.inr (hM.t2_t2 a).symm)
    have heqv_to_rtg : ∀ a b, Relation.EqvGen M.step a b → Relation.ReflTransGen M.step a b := by
      intro a b h
      induction h with
      | rel _ _ hr => exact Relation.ReflTransGen.single hr
      | refl _ => exact Relation.ReflTransGen.refl
      | symm _ _ _ ihs =>
        exact ihs.trans_induction_on (fun _ => Relation.ReflTransGen.refl)
          (fun hr => Relation.ReflTransGen.single (hsym _ _ hr))
          (fun _ _ ih1 ih2 => ih2.trans ih1)
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hrtg : Relation.ReflTransGen M.step x₀ y := heqv_to_rtg x₀ y (hM.2.2.2.2 x₀ y)
    have hfind' : ∀ a b : Fin M.F, Relation.ReflTransGen M.step a b →
        Quot.mk M.fStep a ∈ R → Quot.mk M.fStep b ∉ R →
        ∃ x : Fin M.F, Quot.mk M.fStep x ∈ R ∧ Quot.mk M.fStep (M.t2 x) ∉ R := by
      intro a b h
      induction h with
      | refl => intro h1 h2; exact absurd h1 h2
      | @tail u v _ hstep ihs =>
        intro ha hv
        by_cases hu : Quot.mk M.fStep u ∈ R
        · rcases hstep with h1 | h1 | h1
          · rw [h1] at hv; exact absurd (M.sameFace_t0 u ▸ hu) hv
          · rw [h1] at hv; exact absurd (M.sameFace_t1 u ▸ hu) hv
          · rw [h1] at hv; exact ⟨u, hu, hv⟩
        · exact ihs ha hu
    exact hfind' x₀ y hrtg hf₀ hf'
  obtain ⟨x_raw, hx_in, htx_out⟩ := hex_cross
  have hTx_raw : T x_raw = false := by
    cases h : T x_raw
    · rfl
    · exfalso; exact htx_out (hTinR (M.t2 x_raw) (by rw [hTt2, h]))
  have hex_x : ∃ x : Fin M.F, x ∈ bc ∧ Quot.mk M.fStep x ∈ R ∧ Quot.mk M.fStep (M.t2 x) ∉ R := by
    rcases hbc_cov x_raw hx_in hTx_raw with ⟨hm, _⟩ | ⟨_, htm⟩
    · exact ⟨x_raw, hm, hx_in, htx_out⟩
    · refine ⟨M.t0 x_raw, htm, M.sameFace_t0 x_raw ▸ hx_in, ?_⟩
      rw [← hM.t0_t2]
      intro hmem; exact htx_out (M.sameFace_t0 (M.t2 x_raw) ▸ hmem)
  obtain ⟨x, hx_bc, hx_in, htx_out⟩ := hex_x
  let R' : Finset (Quot M.fStep) := insert (Quot.mk M.fStep (M.t2 x)) R
  let T' : Fin M.F → Bool := fun z => T z || decide (M.SameEdge x z)
  have hT't0 : ∀ z, T' (M.t0 z) = T' z := fun z => by
    have hiff : M.SameEdge x (M.t0 z) ↔ M.SameEdge x z :=
      ⟨fun h => h.trans (M.sameEdge_t0 z).symm, fun h => h.trans (M.sameEdge_t0 z)⟩
    simp only [T', hTt0, hiff]
  have hT't2 : ∀ z, T' (M.t2 z) = T' z := fun z => by
    have hiff : M.SameEdge x (M.t2 z) ↔ M.SameEdge x z :=
      ⟨fun h => h.trans (M.sameEdge_t2 z).symm, fun h => h.trans (M.sameEdge_t2 z)⟩
    simp only [T', hTt2, hiff]
  have hTx_false : T x = false := (hbc_inR x hx_bc).2
  have hT'_in_R' : ∀ z, T' z = true → Quot.mk M.fStep z ∈ R' := by
    intro z hz
    simp only [T', Bool.or_eq_true, decide_eq_true_eq] at hz
    rcases hz with hTz | hse
    · exact Finset.mem_insert_of_mem (hTinR z hTz)
    · rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem hx_in
      · exact Finset.mem_insert_of_mem (M.sameFace_t0 x ▸ hx_in)
      · exact Finset.mem_insert_self _ R
      · exact (M.sameFace_t0 (M.t2 x)) ▸ Finset.mem_insert_self _ R
  have hT'card : kEdgeCount M T' = kEdgeCount M T + 1 := by
    let E_T := { e : Quot M.eStep // ∃ z, Quot.mk M.eStep z = e ∧ T z = true }
    let E_T' := { e : Quot M.eStep // ∃ z, Quot.mk M.eStep z = e ∧ T' z = true }
    let g : E_T ⊕ Unit → E_T' := fun s =>
      match s with
      | Sum.inl ⟨e, he⟩ => ⟨e, he.elim fun z hz => ⟨z, hz.1, by simp [T', hz.2]⟩⟩
      | Sum.inr () => ⟨Quot.mk M.eStep x, x, rfl, by simp [T', M.sameEdge_refl]⟩
    have hbij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro (⟨e₁, he₁⟩ | ⟨⟩) (⟨e₂, he₂⟩ | ⟨⟩) heq
        · have hv : e₁ = e₂ := congrArg Subtype.val heq
          exact congrArg Sum.inl (Subtype.ext hv)
        · exfalso
          obtain ⟨z₁, hz₁, hT1⟩ := he₁
          have hval : e₁ = Quot.mk M.eStep x := congrArg Subtype.val heq
          have hse : M.SameEdge x z₁ := hval.symm.trans hz₁.symm
          have := k_eq_of_sameEdge hM T hTt0 hTt2 hse
          rw [hTx_false, hT1] at this; cases this
        · exfalso
          obtain ⟨z₂, hz₂, hT2⟩ := he₂
          have hval : Quot.mk M.eStep x = e₂ := congrArg Subtype.val heq
          have hse : M.SameEdge x z₂ := hval.trans hz₂.symm
          have := k_eq_of_sameEdge hM T hTt0 hTt2 hse
          rw [hTx_false, hT2] at this; cases this
        · rfl
      · rintro ⟨e, z, rfl, hTz'⟩
        simp only [T', Bool.or_eq_true, decide_eq_true_eq] at hTz'
        rcases hTz' with hTz | hse
        · exact ⟨Sum.inl ⟨Quot.mk M.eStep z, z, rfl, hTz⟩, rfl⟩
        · exact ⟨Sum.inr (), Subtype.ext hse⟩
    have hc := Nat.card_congr (Equiv.ofBijective g hbij)
    rw [card_sum_eq, (show Nat.card Unit = 1 from Nat.card_unique)] at hc
    exact hc.symm
  obtain ⟨P, Q, hbc_sp⟩ := List.append_of_mem hx_bc
  let y₀ : Fin M.F := M.t0 (M.t2 x)
  let L' := Function.minimalPeriod M.faceStep y₀
  have hL'_pos : 0 < L' := faceStep_pos_period hM y₀
  let C'_tail : List (Fin M.F) := List.ofFn fun i : Fin (L' - 1) => M.faceStep^[i.1 + 1] y₀
  let bc' : List (Fin M.F) := P ++ C'_tail ++ Q
  have hC'_in_f' : ∀ w ∈ C'_tail, Quot.mk M.fStep w = Quot.mk M.fStep (M.t2 x) := by
    intro w hw
    simp only [C'_tail, List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    exact (sameFace_faceStep_iter M y₀ (i.1 + 1)).symm.trans (M.sameFace_t0 (M.t2 x)).symm
  have hC'_not_se : ∀ w ∈ C'_tail, ¬ M.SameEdge x w := by
    intro w hw hse
    have hwf := hC'_in_f' w hw
    simp only [C'_tail, List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
    · exact htx_out (hwf ▸ h ▸ hx_in)
    · exact htx_out (hwf ▸ h ▸ (M.sameFace_t0 x ▸ hx_in))
    · have h1 : M.faceStep^[i.1 + 1] y₀ = M.t0 y₀ := by
        dsimp only [y₀]; rw [hM.t0_t0]; exact h
      exact hM.not_sameFaceOrbit_t0 y₀ ⟨i.1 + 1, h1⟩
    · have h1 : M.faceStep^[i.1 + 1] y₀ = M.faceStep^[0] y₀ := h
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (show i.1 + 1 < L' by omega) hL'_pos).mp h1
      omega
  have hC'_T' : ∀ w ∈ C'_tail, T' w = false := by
    intro w hw
    have hTw : T w = false := by
      cases h : T w
      · rfl
      · exfalso; exact htx_out (hC'_in_f' w hw ▸ hTinR w h)
    simp [T', hTw, hC'_not_se w hw]
  have hPQ_not_se : ∀ w ∈ P ++ Q, ¬ M.SameEdge x w := by
    intro w hw hse
    have hw_bc : w ∈ bc := by rw [hbc_sp]; simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto
    have hne_x : w ≠ x := by
      intro hwx; subst hwx
      have hnd := hbc_nd; rw [hbc_sp] at hnd
      rcases List.mem_append.mp hw with hP | hQ
      · exact (List.nodup_append.mp hnd).2.2 w hP w List.mem_cons_self rfl
      · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hQ
    rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
    · exact hne_x h
    · rcases hbc_cov x hx_in hTx_false with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ hw_bc)
      · exact hno hx_bc
    · exact htx_out (h ▸ (hbc_inR w hw_bc).1)
    · exact htx_out (M.sameFace_t0 (M.t2 x) ▸ (h ▸ (hbc_inR w hw_bc).1))
  have hbc'_nd : bc'.Nodup := by
    have hnd_C : C'_tail.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      have ha' : a < L' - 1 := by simpa [C'_tail] using ha
      have hb' : b < L' - 1 := by simpa [C'_tail] using hb
      simp only [C'_tail, List.getElem_ofFn] at heq
      have hab : a + 1 = b + 1 :=
        (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (show a + 1 < L' by omega) (show b + 1 < L' by omega)).mp heq
      exact Fin.ext (by dsimp only; omega)
    have hnd_PQ : (P ++ Q).Nodup := by
      have h := hbc_nd; rw [hbc_sp] at h
      rw [List.nodup_append] at h ⊢
      exact ⟨h.1, (List.nodup_cons.mp h.2.1).2, fun a ha b hQ => h.2.2 a ha b (List.mem_cons_of_mem _ hQ)⟩
    have hdisj_CPQ : ∀ w ∈ C'_tail, w ∉ P ++ Q := by
      intro w hw hPQ
      have hw_bc : w ∈ bc := by rw [hbc_sp]; simp only [List.mem_append, List.mem_cons] at hPQ ⊢; tauto
      exact htx_out (hC'_in_f' w hw ▸ (hbc_inR w hw_bc).1)
    rw [show bc' = P ++ C'_tail ++ Q from rfl, List.nodup_append, List.nodup_append]
    refine ⟨⟨(List.nodup_append.mp hnd_PQ).1, hnd_C, fun a ha b hC heq => hdisj_CPQ b hC (heq ▸ List.mem_append_left Q ha)⟩,
      (List.nodup_append.mp hnd_PQ).2.1, ?_⟩
    intro a ha b hQ heq
    rcases List.mem_append.mp ha with hP | hC
    · exact (List.nodup_append.mp hnd_PQ).2.2 a hP b hQ heq
    · exact hdisj_CPQ a hC (heq ▸ List.mem_append_right P hQ)
  have hbc'_in : ∀ z ∈ bc', Quot.mk M.fStep z ∈ R' ∧ T' z = false := by
    intro z hz
    simp only [bc', List.mem_append] at hz
    rcases hz with (hP | hC) | hQ
    · have hzb : z ∈ bc := by rw [hbc_sp]; simp [hP]
      exact ⟨Finset.mem_insert_of_mem (hbc_inR z hzb).1,
        by simp [T', (hbc_inR z hzb).2, hPQ_not_se z (List.mem_append_left Q hP)]⟩
    · exact ⟨hC'_in_f' z hC ▸ Finset.mem_insert_self _ R, hC'_T' z hC⟩
    · have hzb : z ∈ bc := by rw [hbc_sp]; simp [hQ]
      exact ⟨Finset.mem_insert_of_mem (hbc_inR z hzb).1,
        by simp [T', (hbc_inR z hzb).2, hPQ_not_se z (List.mem_append_right P hQ)]⟩
  have hbc'_cov : ∀ z : Fin M.F, Quot.mk M.fStep z ∈ R' → T' z = false →
      (z ∈ bc' ∧ M.t0 z ∉ bc') ∨ (z ∉ bc' ∧ M.t0 z ∈ bc') := by
    intro z hzR' hT'z
    have hTz : T z = false := by cases h : T z <;> simp [T', h] at hT'z ⊢
    have hnot_se : ¬ M.SameEdge x z := by intro hse; simp [T', hse] at hT'z
    rcases Finset.mem_insert.mp hzR' with hzf' | hzR
    · have hsf : M.SameFace y₀ z := (M.sameFace_t0 (M.t2 x)).symm.trans hzf'.symm
      have hnot_PQ : ∀ w, Quot.mk M.fStep w = Quot.mk M.fStep (M.t2 x) → w ∉ P ∧ w ∉ Q := fun w hwf =>
        ⟨fun hP => htx_out (hwf ▸ (hbc_inR w (by rw [hbc_sp]; simp [hP])).1),
         fun hQ => htx_out (hwf ▸ (hbc_inR w (by rw [hbc_sp]; simp [hQ])).1)⟩
      rcases hM.sameFace_iff_orbits.mp hsf with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have hmod_ne0 : m % L' ≠ 0 := by
          intro h0
          have heq : M.faceStep^[m] y₀ = y₀ := by rw [← Function.iterate_mod_minimalPeriod_eq, h0]; rfl
          exact hnot_se (by rw [heq]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 (M.t2 x)))
        have hmemC : M.faceStep^[m] y₀ ∈ C'_tail := by
          simp only [C'_tail, List.mem_ofFn]
          have hlt : m % L' < L' := Nat.mod_lt m hL'_pos
          refine ⟨⟨m % L' - 1, by omega⟩, ?_⟩
          rw [Nat.sub_add_cancel (by omega)]
          exact Function.iterate_mod_minimalPeriod_eq
        refine ⟨by simp [bc', hmemC], ?_⟩
        intro htm
        simp only [bc', List.mem_append] at htm
        have htf' : Quot.mk M.fStep (M.t0 (M.faceStep^[m] y₀)) = Quot.mk M.fStep (M.t2 x) :=
          (M.sameFace_t0 _).symm.trans hzf'
        rcases htm with (hP | hC) | hQ
        · exact (hnot_PQ _ htf').1 hP
        · simp only [C'_tail, List.mem_ofFn] at hC
          obtain ⟨j, hj⟩ := hC
          have h1 : M.SameFaceOrbit y₀ (M.t0 (M.faceStep^[m] y₀)) := ⟨j.1 + 1, hj⟩
          rcases hM.sameFaceOrbit_symm ⟨m, rfl⟩ with ⟨a, ha⟩
          rcases h1 with ⟨b, hb⟩
          exact hM.not_sameFaceOrbit_t0 (M.faceStep^[m] y₀) ⟨b + a, by rw [Function.iterate_add_apply, ha, hb]⟩
        · exact (hnot_PQ _ htf').2 hQ
      · right
        have h1 : M.t0 (M.faceStep^[m] (M.t0 y₀)) = (M.t0 ∘ M.t1)^[m] y₀ := by
          change M.t0 ((M.t1 ∘ M.t0)^[m] (M.t0 y₀)) = (M.t0 ∘ M.t1)^[m] y₀
          rw [DihedralPair.left_iterate_comp M.t0 M.t1 m (M.t0 y₀), hM.t0_t0]
        obtain ⟨m', hm'⟩ := DihedralPair.inv_in_orbit hM.t0_involutive hM.t1_involutive y₀ m
        have h2 : M.faceStep^[m'] y₀ = M.t0 (M.faceStep^[m] (M.t0 y₀)) := hm'.trans h1.symm
        have hmod_ne0 : m' % L' ≠ 0 := by
          intro h0
          have heq : M.t0 (M.faceStep^[m] (M.t0 y₀)) = y₀ := by
            rw [← h2, ← Function.iterate_mod_minimalPeriod_eq, h0]; rfl
          have hse_y0 : M.SameEdge x y₀ := (M.sameEdge_t2 x).trans (M.sameEdge_t0 (M.t2 x))
          rw [← heq] at hse_y0
          exact hnot_se (hse_y0.trans (M.sameEdge_t0 _).symm)
        have hmemC : M.t0 (M.faceStep^[m] (M.t0 y₀)) ∈ C'_tail := by
          simp only [C'_tail, List.mem_ofFn]
          have hlt : m' % L' < L' := Nat.mod_lt m' hL'_pos
          refine ⟨⟨m' % L' - 1, by omega⟩, ?_⟩
          rw [Nat.sub_add_cancel (by omega), Function.iterate_mod_minimalPeriod_eq, h2]
        refine ⟨?_, by simp [bc', hmemC]⟩
        intro hm
        simp only [bc', List.mem_append] at hm
        rcases hm with (hP | hC) | hQ
        · exact (hnot_PQ _ hzf').1 hP
        · simp only [C'_tail, List.mem_ofFn] at hC
          obtain ⟨j, hj⟩ := hC
          have h1' : M.SameFaceOrbit (M.t0 y₀) (M.faceStep^[m] (M.t0 y₀)) := ⟨m, rfl⟩
          rcases hM.sameFaceOrbit_symm h1' with ⟨a, ha⟩
          exact hM.not_sameFaceOrbit_t0 y₀ ⟨a + (j.1 + 1), by rw [Function.iterate_add_apply, hj, ha]⟩
        · exact (hnot_PQ _ hzf').2 hQ
    · have hnot_C : z ∉ C'_tail ∧ M.t0 z ∉ C'_tail :=
        ⟨fun hC => htx_out (hC'_in_f' z hC ▸ hzR),
         fun hC => htx_out (hC'_in_f' _ hC ▸ (M.sameFace_t0 z ▸ hzR))⟩
      have hne_x : z ≠ x ∧ M.t0 z ≠ x :=
        ⟨fun h => hnot_se (h ▸ M.sameEdge_refl _),
         fun h => hnot_se (h ▸ (M.sameEdge_t0 z).symm)⟩
      rcases hbc_cov z hzR hTz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hbc_sp] at h1 h2; simp only [List.mem_append, List.mem_cons] at h1 h2
        simp only [bc', List.mem_append]; exact ⟨by tauto, by tauto⟩
      · right; rw [hbc_sp] at h1 h2; simp only [List.mem_append, List.mem_cons] at h1 h2
        simp only [bc', List.mem_append]; exact ⟨by tauto, by tauto⟩
  have hconnR' : ∀ a b : Fin M.F, Quot.mk M.fStep a ∈ R' → Quot.mk M.fStep b ∈ R' →
      Relation.EqvGen (inlStep M (fun z => !T' z)) a b := by
    have hmono : ∀ u v, inlStep M (fun z => !T z) u v → inlStep M (fun z => !T' z) u v := by
      rintro u v (rfl | rfl | ⟨hTu, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · simp only [Bool.not_eq_false'] at hTu
        exact Or.inr (Or.inr ⟨by simp [T', hTu], rfl⟩)
    have hface_conn : ∀ u v : Fin M.F, M.SameFace u v →
        Relation.EqvGen (inlStep M (fun z => !T' z)) u v := fun u v hsf =>
      eqvGen_map' id (fun p q hpq => by rcases hpq with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        (Map.sameFace_iff_eqvGen.mp hsf)
    have hbridge : Relation.EqvGen (inlStep M (fun z => !T' z)) x (M.t2 x) :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨by simp [T', M.sameEdge_refl], rfl⟩))
    have hto_x : ∀ u : Fin M.F, Quot.mk M.fStep u ∈ R' →
        Relation.EqvGen (inlStep M (fun z => !T' z)) u x := by
      intro u hu
      rcases Finset.mem_insert.mp hu with huf' | huR
      · exact Relation.EqvGen.trans _ _ _ (hface_conn u (M.t2 x) huf') (Relation.EqvGen.symm _ _ hbridge)
      · exact eqvGen_map' id hmono (hconnR u x huR hx_in)
    intro a b ha hb
    exact Relation.EqvGen.trans _ _ _ (hto_x a ha) (Relation.EqvGen.symm _ _ (hto_x b hb))
  -- Verify `walkOut` on `bc' = P ++ C'_tail ++ Q`!
  let K := fun z => !T z
  let K' := fun z => !T' z
  have hKt0' : ∀ z, K (M.t0 z) = K z := fun z => by simp [K, hTt0]
  have hKt2' : ∀ z, K (M.t2 z) = K z := fun z => by simp [K, hTt2]
  have hK't0' : ∀ z, K' (M.t0 z) = K' z := fun z => by simp [K', hT't0]
  have hK't2' : ∀ z, K' (M.t2 z) = K' z := fun z => by simp [K', hT't2]
  have hK'_imp_K : ∀ z, K' z = true → K z = true := fun z h => by
    simp only [K', T', Bool.not_eq_true', Bool.or_eq_false_iff] at h
    simp [K, h.1]
  have hwo_eq_of_hit : ∀ u : { z : Fin M.F // K' z = true },
      K' (walkOut M hM K hKt2' ⟨u.1, hK'_imp_K u.1 u.2⟩).1 = true →
      (walkOut M hM K' hK't2' u).1 = (walkOut M hM K hKt2' ⟨u.1, hK'_imp_K u.1 u.2⟩).1 := by
    intro u hhit'
    let s := walkOutSteps M hM K ⟨u.1, hK'_imp_K u.1 u.2⟩
    have hs_pos : 1 ≤ s := walkOutSteps_pos hM K _
    have hs_hit : K' (M.vertexStep^[s] u.1) = true := by
      have h1 : M.vertexStep^[s] u.1 = M.t2 (walkOut M hM K hKt2' ⟨u.1, hK'_imp_K u.1 u.2⟩).1 := by
        have hs' : (s - 1) + 1 = s := by omega
        conv_lhs => rw [← hs', Function.iterate_succ_apply']
        rfl
      rw [h1, hK't2']; exact hhit'
    have hseq : walkOutSteps M hM K' u = s := by
      apply le_antisymm
      · exact Nat.find_min' _ ⟨hs_pos, hs_hit⟩
      · by_contra hlt; push Not at hlt
        have hmin := walkOutSteps_min hM K ⟨u.1, hK'_imp_K u.1 u.2⟩ (walkOutSteps_pos hM K' u) hlt
        rw [hK'_imp_K _ (walkOutSteps_hit hM K' u)] at hmin; cases hmin
    change M.t1 (M.vertexStep^[walkOutSteps M hM K' u - 1] u.1) = M.t1 (M.vertexStep^[s - 1] u.1)
    rw [hseq]
  have hwo_1step : ∀ w : Fin M.F, (hw : K' (M.t0 w) = true) → K' (M.faceStep w) = true →
      (walkOut M hM K' hK't2' ⟨M.t0 w, hw⟩).1 = M.faceStep w := by
    intro w hw hfw
    have h1 : walkOutSteps M hM K' ⟨M.t0 w, hw⟩ = 1 := by
      apply le_antisymm
      · refine Nat.find_min' _ ⟨le_rfl, ?_⟩
        rw [Function.iterate_one]; change K' (M.t2 (M.t1 (M.t0 w))) = true
        rw [hK't2']; exact hfw
      · exact walkOutSteps_pos hM K' _
    change M.t1 (M.vertexStep^[walkOutSteps M hM K' ⟨M.t0 w, hw⟩ - 1] (M.t0 w)) = M.t1 (M.t0 w)
    rw [h1, Nat.sub_self, Function.iterate_zero, id_eq]
  have hbc_len : bc.length = P.length + 1 + Q.length := by rw [hbc_sp]; simp; omega
  have hbc'_len : bc'.length = P.length + (L' - 1) + Q.length := by
    rw [show bc' = P ++ C'_tail ++ Q from rfl, List.length_append, List.length_append]
    simp [C'_tail]
  have hg_P : ∀ idx (h : idx < P.length), bc'[idx]'(by omega) = P[idx]'h := fun idx h => by
    simp only [bc', List.append_assoc, List.getElem_append_left h]
  have hg_C : ∀ idx (h : idx < L' - 1), bc'[P.length + idx]'(by omega) = M.faceStep^[idx + 1] y₀ := fun idx h => by
    simp only [bc', List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left (show idx < C'_tail.length by simp [C'_tail]; exact h)]
    simp [C'_tail]
  have hg_Q : ∀ idx (h : idx < Q.length), bc'[P.length + (L' - 1) + idx]'(by omega) = Q[idx]'h := fun idx h => by
    have hge : (P ++ C'_tail).length ≤ P.length + (L' - 1) + idx := by simp [C'_tail]
    simp only [bc', List.getElem_append_right hge]
    exact getElem_eq_of_eq _ h (by simp [C'_tail])
  have hg_bc_P : ∀ idx (h : idx < P.length), bc[idx]'(by omega) = P[idx]'h := fun idx h => by
    simp only [hbc_sp, List.getElem_append_left h]
  have hg_x : bc[P.length]'(by omega) = x := by simp [hbc_sp]
  have hg_bc_Q : ∀ idx (h : idx < Q.length), bc[P.length + 1 + idx]'(by omega) = Q[idx]'h := fun idx h => by
    have hge : P.length ≤ P.length + 1 + idx := by omega
    simp only [hbc_sp, List.getElem_append_right hge]
    have h1 : P.length + 1 + idx - P.length = idx + 1 := by omega
    exact (getElem_eq_of_eq _ (by simp; omega) h1).trans (List.getElem_cons_succ _ _ _ _)
  let s_after := walkOutSteps M hM K ⟨M.t0 x, by simp [K, hTt0, hTx_false]⟩
  have hs_after_pos : 1 ≤ s_after := walkOutSteps_pos hM K _
  have hwo_x : (walkOut M hM K hKt2' ⟨M.t0 x, by simp [K, hTt0, hTx_false]⟩).1 =
      bc[(P.length + 1) % bc.length]'(Nat.mod_lt _ (by omega)) := by
    have h := hbc_step ⟨P.length, by omega⟩
    dsimp only at h
    have harg : (⟨M.t0 x, by simp [K, hTt0, hTx_false]⟩ : {z // K z = true}) =
        ⟨M.t0 (bc[P.length]'(by omega)), by simp [K, hTt0, (hbc_inR _ (List.getElem_mem _)).2]⟩ :=
      Subtype.ext (congrArg M.t0 hg_x.symm)
    rw [harg]; exact h
  have hv_x : M.vertexStep^[s_after] (M.t0 x) = M.t2 (bc[(P.length + 1) % bc.length]'(Nat.mod_lt _ (by omega))) := by
    have hs' : (s_after - 1) + 1 = s_after := by omega
    conv_lhs => rw [← hs', Function.iterate_succ_apply']
    change M.t2 (walkOut M hM K hKt2' ⟨M.t0 x, by simp [K, hTt0, hTx_false]⟩).1 = _
    exact congrArg M.t2 hwo_x
  have hbc_step' : ∀ i : Fin bc'.length,
      (walkOut M hM K' hK't2' ⟨M.t0 (bc'[i.1]'i.2), by rw [hK't0']; simp [K', (hbc'_in _ (List.getElem_mem i.2)).2]⟩).1 =
      bc'[(i.1 + 1) % bc'.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
    intro i
    let z := bc'[i.1]'i.2
    let z' := bc'[(i.1 + 1) % bc'.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
    have hK'_tz : K' (M.t0 z) = true := by rw [hK't0']; simp [K', (hbc'_in z (List.getElem_mem i.2)).2]
    change (walkOut M hM K' hK't2' ⟨M.t0 z, hK'_tz⟩).1 = z'
    by_cases hC_range : P.length ≤ i.1 ∧ i.1 < P.length + (L' - 1)
    · let r := i.1 - P.length
      have hr_lt : r < L' - 1 := by omega
      have hz_eq : z = M.faceStep^[r + 1] y₀ :=
        (getElem_eq_of_eq i.2 (by omega) (show i.1 = P.length + r by omega)).trans (hg_C r hr_lt)
      by_cases hrlast : r + 1 < L' - 1
      · have hz'_eq : z' = M.faceStep z := by
          have hmod : (i.1 + 1) % bc'.length = P.length + (r + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          refine (getElem_eq_of_eq _ (by omega) hmod).trans ((hg_C (r + 1) hrlast).trans ?_)
          rw [hz_eq, Function.iterate_succ_apply']
        rw [hz'_eq]
        exact hwo_1step z _ (by rw [← hz'_eq]; simp [K', (hbc'_in z' (List.getElem_mem _)).2])
      · have hface_z : M.faceStep z = y₀ := by
          rw [hz_eq, ← Function.iterate_succ_apply' M.faceStep (r + 1) y₀]
          have hL_eq : (r + 1).succ = L' := by omega
          rw [hL_eq]; exact Function.iterate_minimalPeriod
        have hstep1 : M.vertexStep (M.t0 z) = M.t0 x := by
          change M.t2 (M.faceStep z) = M.t0 x
          rw [hface_z, ← hM.t0_t2, hM.t2_t2]
        by_cases hPQ0 : P.length + Q.length = 0
        · have hbc1 : bc.length = 1 := by omega
          have hnxt_x : bc[(P.length + 1) % bc.length]'(Nat.mod_lt _ (by omega)) = x :=
            (getElem_eq_of_eq _ (by omega) (by rw [hbc1, Nat.mod_one]; omega)).trans hg_x
          have hv_x' : M.vertexStep^[s_after] (M.t0 x) = M.t2 x := by rw [hv_x, hnxt_x]
          have hz'_eq : z' = M.faceStep y₀ := by
            have hmod0 : (i.1 + 1) % bc'.length = P.length + 0 := by
              rw [show i.1 + 1 = bc'.length by omega, Nat.mod_self]; omega
            exact (getElem_eq_of_eq _ (by omega) hmod0).trans (hg_C 0 (by omega))
          have htot : M.vertexStep^[s_after + 2] (M.t0 z) = M.t2 z' := by
            have hsum : s_after + 2 = 1 + (s_after + 1) := by omega
            rw [hsum, Function.iterate_add_apply, Function.iterate_one, Function.iterate_add_apply,
                Function.iterate_one, hstep1, hv_x']
            change M.t2 (M.t1 (M.t2 x)) = M.t2 z'
            rw [hz'_eq]; congr 1
            change M.t1 (M.t2 x) = M.t1 (M.t0 (M.t0 (M.t2 x)))
            rw [hM.t0_t0]
          have hmin_eq : walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ = s_after + 2 := by
            apply le_antisymm
            · refine Nat.find_min' _ ⟨by omega, ?_⟩
              rw [htot, hK't2']; simp [K', (hbc'_in z' (List.getElem_mem _)).2]
            · by_contra hlt; push Not at hlt
              let j := walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩
              have hj1 : 1 ≤ j := walkOutSteps_pos hM K' _
              have hjhit : K' (M.vertexStep^[j] (M.t0 z)) = true := walkOutSteps_hit hM K' _
              by_cases hjeq1 : j = 1
              · rw [hjeq1, Function.iterate_one, hstep1] at hjhit
                simp [K', T', M.sameEdge_t0] at hjhit
              · by_cases hjeq2 : j = s_after + 1
                · rw [hjeq2, Function.iterate_add_apply, Function.iterate_one, hstep1, hv_x'] at hjhit
                  simp [K', T', M.sameEdge_t2] at hjhit
                · have hm := walkOutSteps_min hM K ⟨M.t0 x, by simp [K, hTt0, hTx_false]⟩ (j := j - 1) (by omega) (by omega)
                  have hrew : M.vertexStep^[j - 1] (M.t0 x) = M.vertexStep^[j] (M.t0 z) := by
                    rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
                  rw [hrew, hK'_imp_K _ hjhit] at hm; cases hm
          change M.t1 (M.vertexStep^[walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ - 1] (M.t0 z)) = z'
          rw [hmin_eq]
          have hsucc : M.vertexStep^[s_after + 2] (M.t0 z) =
              M.t2 (M.t1 (M.vertexStep^[s_after + 2 - 1] (M.t0 z))) := by
            have h' : (s_after + 2 - 1) + 1 = s_after + 2 := by omega
            conv_lhs => rw [← h', Function.iterate_succ_apply']
            rfl
          exact hM.t2_injective (hsucc.symm.trans htot)
        · have hz'_eq : z' = bc[(P.length + 1) % bc.length]'(Nat.mod_lt _ (by omega)) := by
            by_cases hQ0 : Q.length = 0
            · have hPpos : 0 < P.length := by omega
              have hm1 : (i.1 + 1) % bc'.length = 0 := by rw [show i.1 + 1 = bc'.length by omega, Nat.mod_self]
              have hm2 : (P.length + 1) % bc.length = 0 := by rw [show P.length + 1 = bc.length by omega, Nat.mod_self]
              exact ((getElem_eq_of_eq _ (by omega) hm1).trans (hg_P 0 hPpos)).trans
                ((hg_bc_P 0 hPpos).symm.trans (getElem_eq_of_eq (by omega) _ hm2.symm))
            · have hQpos : 0 < Q.length := by omega
              have hm1 : (i.1 + 1) % bc'.length = P.length + (L' - 1) + 0 := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (P.length + 1) % bc.length = P.length + 1 + 0 := by
                rw [Nat.mod_eq_of_lt (by omega)]
              exact ((getElem_eq_of_eq _ (by omega) hm1).trans (hg_Q 0 hQpos)).trans
                ((hg_bc_Q 0 hQpos).symm.trans (getElem_eq_of_eq (by omega) _ hm2.symm))
          have htot : M.vertexStep^[s_after + 1] (M.t0 z) = M.t2 z' := by
            rw [Function.iterate_add_apply, Function.iterate_one, hstep1, hv_x, hz'_eq]
          have hmin_eq : walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ = s_after + 1 := by
            apply le_antisymm
            · refine Nat.find_min' _ ⟨by omega, ?_⟩
              rw [htot, hK't2']; simp [K', (hbc'_in z' (List.getElem_mem _)).2]
            · by_contra hlt; push Not at hlt
              let j := walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩
              have hj1 : 1 ≤ j := walkOutSteps_pos hM K' _
              have hjhit : K' (M.vertexStep^[j] (M.t0 z)) = true := walkOutSteps_hit hM K' _
              by_cases hjeq1 : j = 1
              · rw [hjeq1, Function.iterate_one, hstep1] at hjhit
                simp [K', T', M.sameEdge_t0] at hjhit
              · have hm := walkOutSteps_min hM K ⟨M.t0 x, by simp [K, hTt0, hTx_false]⟩ (j := j - 1) (by omega) (by omega)
                have hrew : M.vertexStep^[j - 1] (M.t0 x) = M.vertexStep^[j] (M.t0 z) := by
                  rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
                rw [hrew, hK'_imp_K _ hjhit] at hm; cases hm
          change M.t1 (M.vertexStep^[walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ - 1] (M.t0 z)) = z'
          rw [hmin_eq]
          have hsucc : M.vertexStep^[s_after + 1] (M.t0 z) =
              M.t2 (M.t1 (M.vertexStep^[s_after + 1 - 1] (M.t0 z))) := by
            have h' : (s_after + 1 - 1) + 1 = s_after + 1 := by omega
            conv_lhs => rw [← h', Function.iterate_succ_apply']
            rfl
          exact hM.t2_injective (hsucc.symm.trans htot)
    · have hPQ_pos : 1 ≤ P.length + Q.length := by omega
      let idx_bc : Fin bc.length :=
        if hiP : i.1 < P.length then ⟨i.1, by omega⟩
        else ⟨i.1 - (L' - 1) + 1, by omega⟩
      have hz_bc : z = bc[idx_bc.1]'idx_bc.2 := by
        by_cases hiP : i.1 < P.length
        · have hidx : idx_bc.1 = i.1 := by simp [idx_bc, hiP]
          exact (hg_P i.1 hiP).trans ((hg_bc_P i.1 hiP).symm.trans (getElem_eq_of_eq _ idx_bc.2 hidx.symm))
        · have hge : P.length + (L' - 1) ≤ i.1 := by omega
          let q := i.1 - (P.length + (L' - 1))
          have hq : q < Q.length := by omega
          have hidx : idx_bc.1 = P.length + 1 + q := by simp [idx_bc, hiP, q]; omega
          exact ((getElem_eq_of_eq i.2 (by omega) (show i.1 = P.length + (L' - 1) + q by omega)).trans (hg_Q q hq)).trans
            ((hg_bc_Q q hq).symm.trans (getElem_eq_of_eq _ idx_bc.2 hidx.symm))
      by_cases hbefore_x : (idx_bc.1 + 1) % bc.length = P.length
      · have hwo_z : (walkOut M hM K hKt2' ⟨M.t0 z, by simp [K, hTt0, (hbc_inR z (hz_bc ▸ List.getElem_mem idx_bc.2)).2]⟩).1 = x := by
          have h := hbc_step idx_bc
          have harg : (⟨M.t0 z, by simp [K, hTt0, (hbc_inR z (hz_bc ▸ List.getElem_mem idx_bc.2)).2]⟩ : {w // K w = true}) =
              ⟨M.t0 (bc[idx_bc.1]'idx_bc.2), by simp [K, hTt0, (hbc_inR _ (List.getElem_mem idx_bc.2)).2]⟩ :=
            Subtype.ext (congrArg M.t0 hz_bc)
          rw [harg, h]
          exact (getElem_eq_of_eq _ (by omega) hbefore_x).trans hg_x
        let s1 := walkOutSteps M hM K ⟨M.t0 z, by simp [K, hTt0, (hbc_inR z (hz_bc ▸ List.getElem_mem idx_bc.2)).2]⟩
        have hs1_pos : 1 ≤ s1 := walkOutSteps_pos hM K _
        have hv1 : M.vertexStep^[s1] (M.t0 z) = M.t2 x := by
          have hs1' : (s1 - 1) + 1 = s1 := by omega
          conv_lhs => rw [← hs1', Function.iterate_succ_apply']
          change M.t2 (walkOut M hM K hKt2' _).1 = M.t2 x
          exact congrArg M.t2 hwo_z
        have hv1_next : M.vertexStep^[s1 + 1] (M.t0 z) = M.t2 (M.faceStep y₀) := by
          rw [Function.iterate_succ_apply', hv1]
          change M.t2 (M.t1 (M.t2 x)) = M.t2 (M.t1 (M.t0 (M.t0 (M.t2 x))))
          rw [hM.t0_t0]
        by_cases hL1 : 1 < L'
        · have hz'_eq : z' = M.faceStep y₀ := by
            have hmod : (i.1 + 1) % bc'.length = P.length + 0 := by
              dsimp only [idx_bc] at hbefore_x
              split_ifs at hbefore_x with hiP
              · dsimp only at hbefore_x
                have : i.1 + 1 = P.length := by rw [Nat.mod_eq_of_lt (by omega)] at hbefore_x; exact hbefore_x
                rw [this, Nat.mod_eq_of_lt (by omega)]; omega
              · dsimp only at hbefore_x
                have hP0 : P.length = 0 := by
                  by_cases hlast : i.1 - (L' - 1) + 1 + 1 = bc.length
                  · rw [hlast, Nat.mod_self] at hbefore_x; exact hbefore_x.symm
                  · rw [Nat.mod_eq_of_lt (by omega)] at hbefore_x; omega
                have hlast' : i.1 + 1 = bc'.length := by
                  by_cases hlast : i.1 - (L' - 1) + 1 + 1 = bc.length
                  · omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at hbefore_x; omega
                rw [hlast', Nat.mod_self, hP0]
            exact (getElem_eq_of_eq _ (by omega) hmod).trans (hg_C 0 (by omega))
          have hmin_eq : walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ = s1 + 1 := by
            apply le_antisymm
            · refine Nat.find_min' _ ⟨by omega, ?_⟩
              rw [hv1_next, ← hz'_eq, hK't2']; simp [K', (hbc'_in z' (List.getElem_mem _)).2]
            · by_contra hlt; push Not at hlt
              let j := walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩
              have hj1 : 1 ≤ j := walkOutSteps_pos hM K' _
              have hjhit : K' (M.vertexStep^[j] (M.t0 z)) = true := walkOutSteps_hit hM K' _
              by_cases hjs : j = s1
              · rw [hjs, hv1] at hjhit; simp [K', T', M.sameEdge_t2] at hjhit
              · have hm := walkOutSteps_min hM K ⟨M.t0 z, hK'_imp_K _ hK'_tz⟩ hj1 (by omega)
                rw [hK'_imp_K _ hjhit] at hm; cases hm
          change M.t1 (M.vertexStep^[walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ - 1] (M.t0 z)) = z'
          rw [hmin_eq]
          have hsucc : M.vertexStep^[s1 + 1] (M.t0 z) =
              M.t2 (M.t1 (M.vertexStep^[s1 + 1 - 1] (M.t0 z))) := by
            have h' : (s1 + 1 - 1) + 1 = s1 + 1 := by omega
            conv_lhs => rw [← h', Function.iterate_succ_apply']
            rfl
          exact hM.t2_injective (hsucc.symm.trans (hv1_next.trans (congrArg M.t2 hz'_eq.symm)))
        · have hL'1 : L' = 1 := by omega
          have hfy : M.faceStep y₀ = y₀ := by
            have := Function.iterate_minimalPeriod (f := M.faceStep) (x := y₀)
            simpa [L', hL'1] using this
          have hv1_t0x : M.vertexStep^[s1 + 1] (M.t0 z) = M.t0 x := by
            rw [hv1_next, hfy, ← hM.t0_t2, hM.t2_t2]
          have hz'_eq : z' = bc[(P.length + 1) % bc.length]'(Nat.mod_lt _ (by omega)) := by
            have hmod : (i.1 + 1) % bc'.length = P.length % bc'.length := by
              dsimp only [idx_bc] at hbefore_x
              split_ifs at hbefore_x with hiP
              · dsimp only at hbefore_x
                have h1 : i.1 + 1 = P.length := by rw [Nat.mod_eq_of_lt (by omega)] at hbefore_x; exact hbefore_x
                rw [h1]
              · dsimp only at hbefore_x
                have hP0 : P.length = 0 := by
                  by_cases hlast : i.1 - (L' - 1) + 1 + 1 = bc.length
                  · rw [hlast, Nat.mod_self] at hbefore_x; exact hbefore_x.symm
                  · rw [Nat.mod_eq_of_lt (by omega)] at hbefore_x; omega
                have hlast' : i.1 + 1 = bc'.length := by
                  by_cases hlast : i.1 - (L' - 1) + 1 + 1 = bc.length
                  · omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at hbefore_x; omega
                rw [hlast', Nat.mod_self, hP0, Nat.zero_mod]
            by_cases hQ0 : Q.length = 0
            · have hPpos : 0 < P.length := by omega
              have hm1 : (i.1 + 1) % bc'.length = 0 := by rw [hmod, show bc'.length = P.length by omega, Nat.mod_self]
              have hm2 : (P.length + 1) % bc.length = 0 := by rw [show bc.length = P.length + 1 by omega, Nat.mod_self]
              exact ((getElem_eq_of_eq _ (by omega) hm1).trans (hg_P 0 hPpos)).trans
                ((hg_bc_P 0 hPpos).symm.trans (getElem_eq_of_eq (by omega) _ hm2.symm))
            · have hQpos : 0 < Q.length := by omega
              have hm1 : (i.1 + 1) % bc'.length = P.length + (L' - 1) + 0 := by
                rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (P.length + 1) % bc.length = P.length + 1 + 0 := by
                rw [Nat.mod_eq_of_lt (by omega)]
              exact ((getElem_eq_of_eq _ (by omega) hm1).trans (hg_Q 0 hQpos)).trans
                ((hg_bc_Q 0 hQpos).symm.trans (getElem_eq_of_eq (by omega) _ hm2.symm))
          have htot : M.vertexStep^[s1 + 1 + s_after] (M.t0 z) = M.t2 z' := by
            rw [Nat.add_comm (s1 + 1), Function.iterate_add_apply, hv1_t0x, hv_x, hz'_eq]
          have hmin_eq : walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ = s1 + 1 + s_after := by
            apply le_antisymm
            · refine Nat.find_min' _ ⟨by omega, ?_⟩
              rw [htot, hK't2']; simp [K', (hbc'_in z' (List.getElem_mem _)).2]
            · by_contra hlt; push Not at hlt
              let j := walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩
              have hj1 : 1 ≤ j := walkOutSteps_pos hM K' _
              have hjhit : K' (M.vertexStep^[j] (M.t0 z)) = true := walkOutSteps_hit hM K' _
              by_cases hlt1 : j < s1
              · have hm := walkOutSteps_min hM K ⟨M.t0 z, hK'_imp_K _ hK'_tz⟩ hj1 hlt1
                rw [hK'_imp_K _ hjhit] at hm; cases hm
              · by_cases heq1 : j = s1
                · rw [heq1, hv1] at hjhit; simp [K', T', M.sameEdge_t2] at hjhit
                · by_cases heq2 : j = s1 + 1
                  · rw [heq2, hv1_t0x] at hjhit; simp [K', T', M.sameEdge_t0] at hjhit
                  · have hm := walkOutSteps_min hM K ⟨M.t0 x, by simp [K, hTt0, hTx_false]⟩ (j := j - (s1 + 1)) (by omega) (by omega)
                    have hrew : M.vertexStep^[j - (s1 + 1)] (M.t0 x) = M.vertexStep^[j] (M.t0 z) := by
                      rw [← hv1_t0x, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
                    rw [hrew, hK'_imp_K _ hjhit] at hm; cases hm
          change M.t1 (M.vertexStep^[walkOutSteps M hM K' ⟨M.t0 z, hK'_tz⟩ - 1] (M.t0 z)) = z'
          rw [hmin_eq]
          have hsucc : M.vertexStep^[s1 + 1 + s_after] (M.t0 z) =
              M.t2 (M.t1 (M.vertexStep^[s1 + 1 + s_after - 1] (M.t0 z))) := by
            have h' : (s1 + 1 + s_after - 1) + 1 = s1 + 1 + s_after := by omega
            conv_lhs => rw [← h', Function.iterate_succ_apply']
            rfl
          exact hM.t2_injective (hsucc.symm.trans htot)
      · have hz'_bc : z' = bc[(idx_bc.1 + 1) % bc.length]'(Nat.mod_lt _ (by omega)) := by
          by_cases hiP : i.1 < P.length
          · have hidx : idx_bc.1 = i.1 := by simp [idx_bc, hiP]
            have hi1 : i.1 + 1 < P.length := by
              rw [hidx, Nat.mod_eq_of_lt (by omega)] at hbefore_x; omega
            have hm1 : (i.1 + 1) % bc'.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (idx_bc.1 + 1) % bc.length = i.1 + 1 := by rw [hidx, Nat.mod_eq_of_lt (by omega)]
            exact ((getElem_eq_of_eq _ (by omega) hm1).trans (hg_P (i.1 + 1) hi1)).trans
              ((hg_bc_P (i.1 + 1) hi1).symm.trans (getElem_eq_of_eq (by omega) _ hm2.symm))
          · have hidx : idx_bc.1 = i.1 - (L' - 1) + 1 := by simp [idx_bc, hiP]
            by_cases hlast : i.1 + 1 = bc'.length
            · have hlast_bc : idx_bc.1 + 1 = bc.length := by omega
              rw [hlast_bc, Nat.mod_self] at hbefore_x
              have hPpos : 0 < P.length := by omega
              have hm1 : (i.1 + 1) % bc'.length = 0 := by rw [hlast, Nat.mod_self]
              have hm2 : (idx_bc.1 + 1) % bc.length = 0 := by rw [hlast_bc, Nat.mod_self]
              exact ((getElem_eq_of_eq _ (by omega) hm1).trans (hg_P 0 hPpos)).trans
                ((hg_bc_P 0 hPpos).symm.trans (getElem_eq_of_eq (by omega) _ hm2.symm))
            · let q := i.1 + 1 - (P.length + (L' - 1))
              have hq : q < Q.length := by omega
              have hm1 : (i.1 + 1) % bc'.length = P.length + (L' - 1) + q := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (idx_bc.1 + 1) % bc.length = P.length + 1 + q := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              exact ((getElem_eq_of_eq _ (by omega) hm1).trans (hg_Q q hq)).trans
                ((hg_bc_Q q hq).symm.trans (getElem_eq_of_eq (by omega) _ hm2.symm))
        have hwo_K : (walkOut M hM K hKt2' ⟨M.t0 z, by simp [K, hTt0, (hbc_inR z (hz_bc ▸ List.getElem_mem idx_bc.2)).2]⟩).1 = z' := by
          have h := hbc_step idx_bc
          have harg : (⟨M.t0 z, by simp [K, hTt0, (hbc_inR z (hz_bc ▸ List.getElem_mem idx_bc.2)).2]⟩ : {w // K w = true}) =
              ⟨M.t0 (bc[idx_bc.1]'idx_bc.2), by simp [K, hTt0, (hbc_inR _ (List.getElem_mem idx_bc.2)).2]⟩ :=
            Subtype.ext (congrArg M.t0 hz_bc)
          rw [harg, h]; exact hz'_bc.symm
        have hhit' : K' (walkOut M hM K hKt2' ⟨M.t0 z, by simp [K, hTt0, (hbc_inR z (hz_bc ▸ List.getElem_mem idx_bc.2)).2]⟩).1 = true := by
          rw [hwo_K]; simp [K', (hbc'_in z' (List.getElem_mem _)).2]
        exact (hwo_eq_of_hit ⟨M.t0 z, _⟩ hhit').trans hwo_K
  exact ⟨⟨R', T', bc', by rw [Finset.card_insert_of_notMem htx_out, hRcard],
    by omega, hT't0, hT't2, hT'_in_R', hconnR', hbc'_nd, hbc'_in, hbc'_cov, hbc_step'⟩⟩

/-- Existence of a full dual spanning tree covering all faces of a closed map `M`. -/
private lemma exists_dual_spanning_tree {M : Map} (hM : M.IsClosed) :
    Nonempty (DualTreeState M hM (Nat.card (Quot M.fStep))) := by
  have hgo : ∀ k, 1 ≤ k → k ≤ Nat.card (Quot M.fStep) → Nonempty (DualTreeState M hM k) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hkle
      by_cases hk0 : k = 0
      · subst hk0; exact dualTreeState_base hM
      · obtain ⟨st⟩ := ih (by omega) (by omega)
        exact dualTreeState_step hM (by omega) (by omega) st
  have hF_pos : 1 ≤ Nat.card (Quot M.fStep) := by
    have : Nonempty (Quot M.fStep) := ⟨Quot.mk M.fStep ⟨0, hM.F_pos⟩⟩
    exact Nat.card_pos
  exact hgo (Nat.card (Quot M.fStep)) hF_pos le_rfl

/-- For every closed map `M` with `M.eulerChar ≤ 1`, deleting a dual spanning tree `T*` produces a
paired nonempty word `U` and a `CutData M U` (with length-1 arcs). -/
theorem exists_initial_cutData {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar ≤ 1) :
    ∃ U : List PLetter, IsPaired U ∧ U ≠ [] ∧ Nonempty (CutData M U) := by
  classical
  haveI : Fintype (Quot M.fStep) := Fintype.ofFinite _
  obtain ⟨⟨R, T, bc, hRcard, hTk, hTt0, hTt2, _, hconnR, hbc_nd, hbc_inR, hbc_cov, hbc_step⟩⟩ :=
    exists_dual_spanning_tree hM
  have hR_univ : ∀ f : Quot M.fStep, f ∈ R := by
    have hcard_u : R.card = (Finset.univ : Finset (Quot M.fStep)).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hRcard
    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ R) (le_of_eq hcard_u.symm)
    intro f; rw [heq]; exact Finset.mem_univ f
  let K : Fin M.F → Bool := fun z => !T z
  have hKt0 : ∀ z, K (M.t0 z) = K z := fun z => by simp [K, hTt0]
  have hKt2 : ∀ z, K (M.t2 z) = K z := fun z => by simp [K, hTt2]
  have hS_closed : (M.slit hM K hKt0 hKt2).IsClosed :=
    slit_isClosed_of_inl_connected hM K hKt0 hKt2 fun a b => hconnR a b (hR_univ _) (hR_univ _)
  have hE_split : kEdgeCount M K + kEdgeCount M T = Nat.card (Quot M.eStep) := by
    let P_T : Quot M.eStep → Prop := fun e => ∃ z, Quot.mk M.eStep z = e ∧ T z = true
    have hsum := Nat.card_congr (Equiv.sumCompl P_T)
    rw [card_sum_eq] at hsum
    have hcompl : Nat.card { e : Quot M.eStep // ¬ P_T e } = kEdgeCount M K := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
      obtain ⟨z, rfl⟩ := Quot.exists_rep e
      constructor
      · intro hnot
        refine ⟨z, rfl, ?_⟩
        cases hTz : T z
        · simp [K, hTz]
        · exact absurd ⟨z, rfl, hTz⟩ hnot
      · rintro ⟨w, hse, hKw⟩ ⟨u, hse', hTu⟩
        have hEq := k_eq_of_sameEdge hM T hTt0 hTt2 (hse.trans hse'.symm)
        simp [K] at hKw; rw [hKw, hTu] at hEq; cases hEq
    change Nat.card { e // P_T e } + Nat.card { e // ¬ P_T e } = Nat.card (Quot M.eStep) at hsum
    rw [hcompl] at hsum
    change kEdgeCount M T + kEdgeCount M K = Nat.card (Quot M.eStep) at hsum
    omega
  have hV_pos : 1 ≤ Nat.card (Quot M.vStep) := by
    have : Nonempty (Quot M.vStep) := ⟨Quot.mk M.vStep ⟨0, hM.F_pos⟩⟩
    exact Nat.card_pos
  have hKE_pos : 1 ≤ kEdgeCount M K := by
    unfold Map.eulerChar at hχ
    omega
  have hbc_ne : bc ≠ [] := by
    intro hnil
    have h4 := card_kFlags_eq_four_mul hM K hKt0 hKt2
    have h0 : Nat.card { z : Fin M.F // K z = true } = 0 := by
      haveI : IsEmpty { z : Fin M.F // K z = true } := ⟨fun ⟨z, hz⟩ => by
        have hTz : T z = false := by simp [K] at hz; exact hz
        rcases hbc_cov z (hR_univ _) hTz with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [hnil] at h⟩
      simp
    omega
  have hbc_K : ∀ z ∈ bc, K z = true := fun z hz => by simp [K, (hbc_inR z hz).2]
  have hbc_step_S : ∀ i : Fin bc.length,
      (M.slit hM K hKt0 hKt2).faceStep
        (slitInr M hM K hKt0 hKt2 ⟨bc[i.1]'i.2, hbc_K _ (List.getElem_mem i.2)⟩) =
      slitInr M hM K hKt0 hKt2
        ⟨bc[(i.1 + 1) % bc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)),
         hbc_K _ (List.getElem_mem _)⟩ := by
    intro i
    change (M.slit hM K hKt0 hKt2).t1 ((M.slit hM K hKt0 hKt2).t0 _) = _
    rw [slit_t0_inr, slit_t1_inr]
    congr 1; exact Subtype.ext (hbc_step i)
  have hS_chi : (M.slit hM K hKt0 hKt2).eulerChar = 2 := by
    have hpos : 0 < bc.length := List.length_pos_of_ne_nil hbc_ne
    let x₀ : { z : Fin M.F // K z = true } := ⟨bc[0]'hpos, hbc_K _ (List.getElem_mem hpos)⟩
    have h1face : ∀ y : { z : Fin M.F // K z = true },
        (M.slit hM K hKt0 hKt2).SameFace
          (slitInr M hM K hKt0 hKt2 x₀) (slitInr M hM K hKt0 hKt2 y) := by
      let S := M.slit hM K hKt0 hKt2
      have hiter : ∀ m, S.faceStep^[m] (slitInr M hM K hKt0 hKt2 x₀) =
          slitInr M hM K hKt0 hKt2 ⟨bc[m % bc.length]'(Nat.mod_lt _ hpos), hbc_K _ (List.getElem_mem _)⟩ := by
        intro m; induction m with
        | zero => simp [x₀, Nat.zero_mod]
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih]
          have h := hbc_step_S ⟨m % bc.length, Nat.mod_lt _ hpos⟩
          dsimp only at h
          have hm : (m % bc.length + 1) % bc.length = (m + 1) % bc.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          refine h.trans ?_
          congr 1; exact Subtype.ext (getElem_eq_of_eq _ _ hm)
      intro y
      have hTy : T y.1 = false := by
        have hy : (!T y.1) = true := y.2
        simpa using hy
      rcases hbc_cov y.1 (hR_univ _) hTy with ⟨hm, _⟩ | ⟨_, hm⟩
      · obtain ⟨j, hj, hg⟩ := List.mem_iff_getElem.mp hm
        have hsf := sameFace_faceStep_iter S (slitInr M hM K hKt0 hKt2 x₀) j
        rw [hiter j] at hsf
        have hsub : (⟨bc[j % bc.length]'(Nat.mod_lt _ hpos), hbc_K _ (List.getElem_mem _)⟩ : {z // K z = true}) = y :=
          Subtype.ext ((getElem_eq_of_eq _ hj (Nat.mod_eq_of_lt hj)).trans hg)
        rw [hsub] at hsf; exact hsf
      · obtain ⟨j, hj, hg⟩ := List.mem_iff_getElem.mp hm
        have hsf := sameFace_faceStep_iter S (slitInr M hM K hKt0 hKt2 x₀) j
        rw [hiter j] at hsf
        have hsub : (⟨bc[j % bc.length]'(Nat.mod_lt _ hpos), hbc_K _ (List.getElem_mem _)⟩ : {z // K z = true}) =
            ⟨M.t0 y.1, by rw [hKt0]; exact y.2⟩ :=
          Subtype.ext ((getElem_eq_of_eq _ hj (Nat.mod_eq_of_lt hj)).trans hg)
        have hsf' : S.SameFace (slitInr M hM K hKt0 hKt2 x₀) (S.t0 (slitInr M hM K hKt0 hKt2 y)) := by
          rw [slit_t0_inr, ← hsub]; exact hsf
        exact hsf'.trans (S.sameFace_t0 _).symm
    have hchi_S := slit_eulerChar hM K hKt0 hKt2 hS_closed x₀ h1face
    have hle2 := Map.eulerChar_le_two hS_closed
    have hVK_le : kVertCount M K ≤ Nat.card (Quot M.vStep) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hchiM_def : M.eulerChar = (Nat.card (Quot M.vStep) : ℤ) - (Nat.card (Quot M.eStep) : ℤ) +
        (Nat.card (Quot M.fStep) : ℤ) := rfl
    omega
  let edgeId : Fin M.F → ℕ := fun z => ((mapEdgeEquiv M).symm (Quot.mk M.eStep z)).1
  have hedgeId_eq : ∀ u v : Fin M.F, edgeId u = edgeId v ↔ M.SameEdge u v := fun u v => by
    unfold edgeId
    constructor
    · intro h
      have hfin : (mapEdgeEquiv M).symm (Quot.mk M.eStep u) = (mapEdgeEquiv M).symm (Quot.mk M.eStep v) := Fin.ext h
      exact (mapEdgeEquiv M).symm.injective hfin
    · intro h; exact congrArg (fun q => ((mapEdgeEquiv M).symm q).1) h
  let signAt : Fin bc.length → Bool := fun i =>
    if h : ∃ j : Fin bc.length, j < i ∧ M.SameEdge (bc[j.1]'j.2) (bc[i.1]'i.2) then
      decide (bc[i.1]'i.2 = M.t2 (bc[h.choose.1]'h.choose.2))
    else true
  let U : List PLetter := List.ofFn fun i : Fin bc.length => (edgeId (bc[i.1]'i.2), signAt i)
  have hU_len : U.length = bc.length := List.length_ofFn
  have hcnt_eq : ∀ c : ℕ, countLab U c = (Finset.univ.filter (fun i : Fin bc.length => edgeId (bc[i.1]'i.2) = c)).card := by
    intro c
    unfold countLab; rw [List.countP_eq_length_filter]
    have hU_map : U = (List.finRange bc.length).map (fun i : Fin bc.length => (edgeId (bc[i.1]'i.2), signAt i)) := by
      simp [U, List.ofFn_eq_map]
    rw [hU_map, List.filter_map, List.length_map]
    simp only [Function.comp_def]
    have hnd := (List.nodup_finRange bc.length).filter (fun i : Fin bc.length => (edgeId (bc[i.1]'i.2) == c))
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp
  have hcount_bc : ∀ c : ℕ, countLab U c = 0 ∨ countLab U c = 2 := by
    intro c
    rw [hcnt_eq c]
    by_cases hex : ∃ i : Fin bc.length, edgeId (bc[i.1]'i.2) = c
    · right
      obtain ⟨i₁, hi₁⟩ := hex
      have hKt2_i1 : T (M.t2 (bc[i₁.1]'i₁.2)) = false := by rw [hTt2]; exact (hbc_inR _ (List.getElem_mem i₁.2)).2
      have hex2 : ∃ i₂ : Fin bc.length, bc[i₂.1]'i₂.2 = M.t2 (bc[i₁.1]'i₁.2) ∨ bc[i₂.1]'i₂.2 = M.t0 (M.t2 (bc[i₁.1]'i₁.2)) := by
        rcases hbc_cov (M.t2 (bc[i₁.1]'i₁.2)) (hR_univ _) hKt2_i1 with ⟨hm, _⟩ | ⟨_, hm⟩
        · obtain ⟨j, hj, hg⟩ := List.mem_iff_getElem.mp hm; exact ⟨⟨j, hj⟩, Or.inl hg⟩
        · obtain ⟨j, hj, hg⟩ := List.mem_iff_getElem.mp hm; exact ⟨⟨j, hj⟩, Or.inr hg⟩
      obtain ⟨i₂, hi₂⟩ := hex2
      have hne12 : i₁ ≠ i₂ := by
        intro heq; subst heq
        rcases hi₂ with h | h
        · exact hM.t2_ne _ h.symm
        · exact hM.t0_ne_t2 _ (hM.t0_injective (by rw [hM.t0_t0]; exact h))
      have hset : Finset.univ.filter (fun i : Fin bc.length => edgeId (bc[i.1]'i.2) = c) = {i₁, i₂} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi
          have hse : M.SameEdge (bc[i₁.1]'i₁.2) (bc[i.1]'i.2) := (hedgeId_eq _ _).mp (hi₁.trans hi.symm)
          rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
          · left; exact (List.nodup_iff_injective_getElem.mp hbc_nd) h
          · exfalso
            rcases hbc_cov (bc[i₁.1]'i₁.2) (hR_univ _) (hbc_inR _ (List.getElem_mem i₁.2)).2 with ⟨_, hno⟩ | ⟨hno, _⟩
            · exact hno (h ▸ List.getElem_mem i.2)
            · exact hno (List.getElem_mem i₁.2)
          · right
            rcases hi₂ with h2 | h2
            · exact (List.nodup_iff_injective_getElem.mp hbc_nd) (h.trans h2.symm)
            · exfalso
              rcases hbc_cov (M.t2 (bc[i₁.1]'i₁.2)) (hR_univ _) hKt2_i1 with ⟨_, hno⟩ | ⟨hno, _⟩
              · exact hno (h2 ▸ List.getElem_mem i₂.2)
              · exact hno (h ▸ List.getElem_mem i.2)
          · right
            rcases hi₂ with h2 | h2
            · exfalso
              rcases hbc_cov (M.t2 (bc[i₁.1]'i₁.2)) (hR_univ _) hKt2_i1 with ⟨_, hno⟩ | ⟨hno, _⟩
              · exact hno (h ▸ List.getElem_mem i.2)
              · exact hno (h2 ▸ List.getElem_mem i₂.2)
            · exact (List.nodup_iff_injective_getElem.mp hbc_nd) (h.trans h2.symm)
        · rintro (rfl | rfl)
          · exact hi₁
          · rw [← hi₁]; apply (hedgeId_eq _ _).mpr
            rcases hi₂ with h | h
            · rw [h]; exact (M.sameEdge_t2 _).symm
            · rw [h]; exact ((M.sameEdge_t2 _).trans (M.sameEdge_t0 _)).symm
      rw [hset, Finset.card_pair hne12]
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact fun h => hex ⟨i, h⟩
  have hfl_sing : (bc.map fun z => [z]).flatten = bc := by
    clear hbc_nd hbc_inR hbc_cov hbc_step hbc_ne hbc_K hbc_step_S hS_chi signAt U hU_len hcnt_eq hcount_bc
    induction bc with
    | nil => rfl
    | cons a l ih => simp [ih]
  refine ⟨U, hcount_bc, by intro he; rw [he] at hU_len; exact hbc_ne (List.eq_nil_of_length_eq_zero hU_len.symm), ⟨?_⟩⟩
  refine
    { hM := hM
      K := K
      hKt0 := hKt0
      hKt2 := hKt2
      hS_closed := hS_closed
      hS_chi := hS_chi
      arcs := bc.map (fun z => [z])
      harcs_len := by simp [hU_len]
      harcs_ne := fun A hA => by simp only [List.mem_map] at hA; obtain ⟨z, _, rfl⟩ := hA; simp
      hcycle_K := by rw [hfl_sing]; exact hbc_K
      hcycle_nd := by rw [hfl_sing]; exact hbc_nd
      hcycle_step := fun i => by
        have hlen : (bc.map fun z => [z]).flatten.length = bc.length := congrArg List.length hfl_sing
        have hi : i.1 < bc.length := hlen ▸ i.2
        have hstep := hbc_step_S ⟨i.1, hi⟩
        dsimp only at hstep
        have heq1 : (bc.map fun z => [z]).flatten[i.1]'i.2 = bc[i.1]'hi := by simp only [hfl_sing]
        have heq2 : (bc.map fun z => [z]).flatten[(i.1 + 1) % (bc.map fun z => [z]).flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) =
            bc[(i.1 + 1) % bc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) := by
          simp only [hfl_sing]
        change (M.slit hM K hKt0 hKt2).faceStep (slitInr M hM K hKt0 hKt2 ⟨_, _⟩) =
          slitInr M hM K hKt0 hKt2 ⟨_, _⟩
        have hs1 : (⟨(bc.map fun z => [z]).flatten[i.1]'i.2, by rw [heq1]; exact hbc_K _ (List.getElem_mem hi)⟩ : {z // K z = true}) =
            ⟨bc[i.1]'hi, hbc_K _ (List.getElem_mem hi)⟩ := Subtype.ext heq1
        have hs2 : (⟨(bc.map fun z => [z]).flatten[(i.1 + 1) % (bc.map fun z => [z]).flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)),
            by rw [heq2]; exact hbc_K _ (List.getElem_mem _)⟩ : {z // K z = true}) =
            ⟨bc[(i.1 + 1) % bc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)), hbc_K _ (List.getElem_mem _)⟩ := Subtype.ext heq2
        rw [hs1, hs2]; exact hstep
      hcycle_cover := fun z hz => by
        rw [hfl_sing]; exact hbc_cov z (hR_univ _) (by simp [K] at hz; exact hz)
      hpair := fun i j hlt hlab => by
        have hi : i.1 < bc.length := hU_len ▸ i.2
        have hj : j.1 < bc.length := hU_len ▸ j.2
        simp only [U, List.getElem_ofFn] at hlab ⊢
        have hse : M.SameEdge (bc[i.1]'hi) (bc[j.1]'hj) := (hedgeId_eq _ _).mp hlab
        have hno3 : ∀ a b c : Fin bc.length, a ≠ b → a ≠ c → b ≠ c →
            M.SameEdge (bc[a.1]'a.2) (bc[i.1]'hi) →
            M.SameEdge (bc[b.1]'b.2) (bc[i.1]'hi) →
            M.SameEdge (bc[c.1]'c.2) (bc[i.1]'hi) → False := by
          intro a b c hab hac hbc ha hb hc
          have h2 : countLab U (edgeId (bc[i.1]'hi)) = 2 := by
            rcases hcount_bc (edgeId (bc[i.1]'hi)) with h0 | h2
            · exfalso; exact countLab_eq_zero_iff.mp h0 U[i] (List.getElem_mem i.2) (by simp [U])
            · exact h2
          rw [hcnt_eq] at h2
          have hsub : ({a, b, c} : Finset (Fin bc.length)) ⊆
              Finset.univ.filter (fun m : Fin bc.length => edgeId (bc[m.1]'m.2) = edgeId (bc[i.1]'hi)) := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hm with rfl | rfl | rfl
            · exact (hedgeId_eq _ _).mpr ha
            · exact (hedgeId_eq _ _).mpr hb
            · exact (hedgeId_eq _ _).mpr hc
          have hc3 : ({a, b, c} : Finset (Fin bc.length)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hbc]
            · simp [hab, hac]
          have hle := Finset.card_le_card hsub
          omega
        have hi_first : ¬ ∃ k : Fin bc.length, k < ⟨i.1, hi⟩ ∧ M.SameEdge (bc[k.1]'k.2) (bc[i.1]'hi) := by
          rintro ⟨k, hki, hsek⟩
          exact hno3 k ⟨i.1, hi⟩ ⟨j.1, hj⟩ (ne_of_lt hki)
            (fun h => by have hval : k.1 = j.1 := congrArg Fin.val h; have h1 : k.1 < i.1 := hki; have h2 : i.1 < j.1 := hlt; omega)
            (fun h => by have hval : i.1 = j.1 := congrArg (Fin.val (n := bc.length)) h; have h2 : i.1 < j.1 := hlt; omega)
            hsek (M.sameEdge_refl _) hse.symm
        have hex_j : ∃ k : Fin bc.length, k < ⟨j.1, hj⟩ ∧ M.SameEdge (bc[k.1]'k.2) (bc[j.1]'hj) :=
          ⟨⟨i.1, hi⟩, hlt, hse⟩
        have hch_eq : hex_j.choose = ⟨i.1, hi⟩ := by
          by_contra hne
          have hse_c := hex_j.choose_spec.2
          have hlt_c := hex_j.choose_spec.1
          rcases lt_or_gt_of_ne hne with hlt1 | hgt1
          · exact hi_first ⟨hex_j.choose, hlt1, hse_c.trans hse.symm⟩
          · exact hno3 ⟨i.1, hi⟩ hex_j.choose ⟨j.1, hj⟩ (ne_of_lt hgt1)
              (fun h => by have hval : i.1 = j.1 := congrArg (Fin.val (n := bc.length)) h; have h2 : i.1 < j.1 := hlt; omega) (ne_of_lt hlt_c)
              (M.sameEdge_refl _) (hse_c.trans hse.symm) hse.symm
        have hsi : signAt ⟨i.1, hi⟩ = true := by simp [signAt, hi_first]
        have hsj : signAt ⟨j.1, hj⟩ = decide (bc[j.1]'hj = M.t2 (bc[i.1]'hi)) := by
          dsimp only [signAt]
          split_ifs with h
          · rw [show h.choose = ⟨i.1, hi⟩ from hch_eq]
          · exact absurd hex_j h
        have hcases : bc[j.1]'hj = M.t2 (bc[i.1]'hi) ∨ bc[j.1]'hj = M.t0 (M.t2 (bc[i.1]'hi)) := by
          rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
          · exfalso
            have hinj := List.nodup_iff_injective_getElem.mp hbc_nd
            have hfin : (⟨j.1, hj⟩ : Fin bc.length) = ⟨i.1, hi⟩ := @hinj ⟨j.1, hj⟩ ⟨i.1, hi⟩ h
            have hval : j.1 = i.1 := congrArg (Fin.val (n := bc.length)) hfin
            have h2 : i.1 < j.1 := hlt; omega
          · exfalso
            rcases hbc_cov (bc[i.1]'hi) (hR_univ _) (hbc_inR _ (List.getElem_mem hi)).2 with ⟨_, hno⟩ | ⟨hno, _⟩
            · exact hno (h ▸ List.getElem_mem hj)
            · exact hno (List.getElem_mem hi)
          · exact Or.inl h
          · exact Or.inr h
        simp only [List.getElem_map, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, hsi, hsj]
        constructor
        · intro heq
          have hdec : decide (bc[j.1]'hj = M.t2 (bc[i.1]'hi)) = true := heq.symm
          exact congrArg (fun x => [x]) (of_decide_eq_true hdec)
        · intro hne
          have hdec : decide (bc[j.1]'hj = M.t2 (bc[i.1]'hi)) = false := by
            cases h : decide (bc[j.1]'hj = M.t2 (bc[i.1]'hi)) <;> simp_all
          have hne2 : bc[j.1]'hj ≠ M.t2 (bc[i.1]'hi) := of_decide_eq_false hdec
          rcases hcases with h | h
          · exact absurd h hne2
          · exact congrArg (fun x => [x]) h }

end

end MinorDecomp
