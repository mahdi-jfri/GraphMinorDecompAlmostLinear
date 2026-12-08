module

public import MinorDecomp.Maps.Faces
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Combinatorial maps from signed rotation systems

The paper (Section 4, "Store the signed rotations of the embedded graph…") represents a graph
drawn on a surface by a signed rotation system: for each vertex a cyclic order of its incident
edge ends, and for each edge a sign (`true` for positive/untwisted, `false` for negative/twisted).

This file provides:

- `SignedRotation`: vertices `Fin n`, edges `Fin m`, vertex incidence `vert : Fin m × Bool → Fin n`,
  cyclic rotation permutation `rot : Equiv.Perm (Fin m × Bool)`, and edge signs `sign : Fin m → Bool`.
- `SignedRotation.toMap`: the flag map with `4 * m` flags (pairs of an edge end and a side).
- Proofs that when the rotation system is valid and the underlying graph is connected with at least
  one edge, `S.toMap` is closed (`toMap_isClosed`), has `S.n` vertices (`card_vStep_toMap`),
  `S.m` edges (`card_eStep_toMap`), the expected facial walks (`faceStep_toMap`), and is orientable
  if and only if its edge signs can be switched to all positive (`toMap_isOrientable_iff`).
-/

namespace MinorDecomp

public section

/-- Bijection between `Fin (4 * m)` and pairs `(d, s)` of an edge end `d : Fin m × Bool` and a
side `s : Bool`. -/
@[expose] def flagEquiv (m : ℕ) : Fin (4 * m) ≃ (Fin m × Bool) × Bool where
  toFun x := ((⟨x.1 / 4, by omega⟩, (x.1 % 4) / 2 == 1), (x.1 % 2) == 1)
  invFun p :=
    ⟨4 * p.1.1.1 + 2 * p.1.2.toNat + p.2.toNat, by
      have h1 := p.1.1.2
      cases p.1.2 <;> cases p.2 <;> simp <;> omega⟩
  left_inv x := by
    ext
    dsimp only
    have h4 : x.1 = 4 * (x.1 / 4) + x.1 % 4 := (Nat.div_add_mod x.1 4).symm
    have hlt : x.1 % 4 < 4 := Nat.mod_lt x.1 (by omega)
    have h2 : x.1 % 2 = (x.1 % 4) % 2 := by omega
    rw [h2]
    set r := x.1 % 4
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with hr | hr | hr | hr <;> simp [hr] <;> omega
  right_inv p := by
    rcases p with ⟨⟨⟨e, he⟩, b⟩, s⟩
    cases b <;> cases s <;> simp <;> omega

/-- A signed rotation system: `n` vertices, `m` edges, the vertex incident to each edge end
`(e, b)`, the cyclic order `rot` of edge ends around each vertex, and a sign (`true` = positive,
`false` = negative) on each edge. -/
structure SignedRotation where
  /-- Number of vertices. -/
  n : ℕ
  /-- Number of edges. -/
  m : ℕ
  /-- The vertex incident to each edge end `(e, b)`. -/
  vert : Fin m × Bool → Fin n
  /-- The next edge end in the cyclic order around the incident vertex. -/
  rot : Equiv.Perm (Fin m × Bool)
  /-- Edge sign: `true` for positive (untwisted), `false` for negative (twisted). -/
  sign : Fin m → Bool

namespace SignedRotation

/-- A signed rotation system is valid when `rot` preserves the incident vertex, every vertex has
at least one incident edge end, and `rot` acts transitively on the edge ends at each vertex. -/
@[expose] def IsValid (S : SignedRotation) : Prop :=
  (∀ d, S.vert (S.rot d) = S.vert d) ∧
  (∀ v : Fin S.n, ∃ d, S.vert d = v) ∧
  ∀ d₁ d₂, S.vert d₁ = S.vert d₂ → ∃ k : ℕ, S.rot^[k] d₁ = d₂

/-- The underlying simple graph of a signed rotation system on `Fin S.n`. -/
@[expose] def adj (S : SignedRotation) : SimpleGraph (Fin S.n) where
  Adj u v := u ≠ v ∧ ∃ e : Fin S.m,
    (S.vert (e, false) = u ∧ S.vert (e, true) = v) ∨
    (S.vert (e, false) = v ∧ S.vert (e, true) = u)
  symm := ⟨fun _ _ ⟨hne, e, he⟩ => ⟨hne.symm, e, he.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The underlying graph has at least one edge and is connected. -/
@[expose] def IsConnected (S : SignedRotation) : Prop :=
  0 < S.m ∧ S.adj.Connected

/-- The sign of edge `e` after switching vertex orientations according to `σ : Fin S.n → Bool`. -/
@[expose] def switchSign (S : SignedRotation) (σ : Fin S.n → Bool) (e : Fin S.m) : Bool :=
  if σ (S.vert (e, false)) == σ (S.vert (e, true)) then S.sign e else !S.sign e

/-- The signs can be switched to all positive by flipping orientations at a subset of vertices. -/
@[expose] def IsSwitchablePositive (S : SignedRotation) : Prop :=
  ∃ σ : Fin S.n → Bool, ∀ e : Fin S.m, S.switchSign σ e = true

/-- The combinatorial map of a signed rotation system: flags are pairs `(d, s)` of an edge end
`d = (e, b)` and a side `s : Bool`. -/
@[expose] def toMap (S : SignedRotation) : Map where
  F := 4 * S.m
  t0 x :=
    let p := flagEquiv S.m x
    (flagEquiv S.m).symm ((p.1.1, !p.1.2), xor p.2 (S.sign p.1.1))
  t1 x :=
    let p := flagEquiv S.m x
    (flagEquiv S.m).symm (if p.2 then S.rot p.1 else S.rot.symm p.1, !p.2)
  t2 x :=
    let p := flagEquiv S.m x
    (flagEquiv S.m).symm (p.1, !p.2)

/-- The equivalence `Fin S.toMap.F ≃ (Fin S.m × Bool) × Bool`, typed directly on `Fin S.toMap.F`. -/
@[expose] def toMapEquiv (S : SignedRotation) : Fin S.toMap.F ≃ (Fin S.m × Bool) × Bool :=
  flagEquiv S.m

theorem toMapEquiv_t0 (S : SignedRotation) (x : Fin S.toMap.F) :
    S.toMapEquiv (S.toMap.t0 x) =
      let p := S.toMapEquiv x
      ((p.1.1, !p.1.2), xor p.2 (S.sign p.1.1)) :=
  Equiv.apply_symm_apply (flagEquiv S.m) _

theorem toMapEquiv_t1 (S : SignedRotation) (x : Fin S.toMap.F) :
    S.toMapEquiv (S.toMap.t1 x) =
      let p := S.toMapEquiv x
      (if p.2 then S.rot p.1 else S.rot.symm p.1, !p.2) :=
  Equiv.apply_symm_apply (flagEquiv S.m) _

theorem toMapEquiv_t2 (S : SignedRotation) (x : Fin S.toMap.F) :
    S.toMapEquiv (S.toMap.t2 x) =
      let p := S.toMapEquiv x
      (p.1, !p.2) :=
  Equiv.apply_symm_apply (flagEquiv S.m) _

/-- Facial walk step of `S.toMap`: cross the edge (flipping side iff the edge sign is positive),
then apply `rot` or `rot⁻¹` according to the resulting side and flip side. -/
theorem toMapEquiv_faceStep (S : SignedRotation) (x : Fin S.toMap.F) :
    S.toMapEquiv (S.toMap.faceStep x) =
      let p := S.toMapEquiv x
      let s' := xor p.2 (S.sign p.1.1)
      (if s' then S.rot (p.1.1, !p.1.2) else S.rot.symm (p.1.1, !p.1.2), !s') := by
  unfold Map.faceStep
  rw [toMapEquiv_t1, toMapEquiv_t0]

private theorem vert_rot_symm {S : SignedRotation} (hV : S.IsValid) (d : Fin S.m × Bool) :
    S.vert (S.rot.symm d) = S.vert d := by
  have h := hV.1 (S.rot.symm d)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem vStep_rot (S : SignedRotation) (d : Fin S.m × Bool) :
    Relation.EqvGen S.toMap.vStep
      (S.toMapEquiv.symm (d, true)) (S.toMapEquiv.symm (S.rot d, true)) := by
  have h1 : S.toMap.vStep (S.toMapEquiv.symm (d, true)) (S.toMapEquiv.symm (S.rot d, false)) := by
    left
    apply S.toMapEquiv.injective
    rw [toMapEquiv_t1]
    simp
  have h2 : S.toMap.vStep (S.toMapEquiv.symm (S.rot d, false)) (S.toMapEquiv.symm (S.rot d, true)) := by
    right
    apply S.toMapEquiv.injective
    rw [toMapEquiv_t2]
    simp
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)

private theorem vStep_rot_iterate (S : SignedRotation) (k : ℕ) (d : Fin S.m × Bool) :
    Relation.EqvGen S.toMap.vStep
      (S.toMapEquiv.symm (d, true)) (S.toMapEquiv.symm (S.rot^[k] d, true)) := by
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.EqvGen.trans _ _ _ ih (vStep_rot S _)

private theorem vStep_side (S : SignedRotation) (d : Fin S.m × Bool) (s : Bool) :
    Relation.EqvGen S.toMap.vStep
      (S.toMapEquiv.symm (d, s)) (S.toMapEquiv.symm (d, true)) := by
  cases s
  · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
    apply S.toMapEquiv.injective
    rw [toMapEquiv_t2]; simp
  · exact Relation.EqvGen.refl _

/-- Two flags of `S.toMap` lie at the same vertex if and only if their edge ends have the same
`vert`. -/
theorem sameVertex_toMap_iff {S : SignedRotation} (hV : S.IsValid) {x y : Fin S.toMap.F} :
    S.toMap.SameVertex x y ↔ S.vert (S.toMapEquiv x).1 = S.vert (S.toMapEquiv y).1 := by
  rw [Map.sameVertex_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · rw [toMapEquiv_t1]
        dsimp only
        split_ifs
        · exact (hV.1 _).symm
        · exact (vert_rot_symm hV _).symm
      · rw [toMapEquiv_t2]
  · intro hv
    obtain ⟨k, hk⟩ := hV.2.2 (S.toMapEquiv x).1 (S.toMapEquiv y).1 hv
    have hx : x = S.toMapEquiv.symm ((S.toMapEquiv x).1, (S.toMapEquiv x).2) := by
      simp
    have hy : y = S.toMapEquiv.symm ((S.toMapEquiv y).1, (S.toMapEquiv y).2) := by
      simp
    rw [hx, hy]
    have h1 := vStep_side S (S.toMapEquiv x).1 (S.toMapEquiv x).2
    have h2 := vStep_rot_iterate S k (S.toMapEquiv x).1
    rw [hk] at h2
    have h3 := (vStep_side S (S.toMapEquiv y).1 (S.toMapEquiv y).2).symm
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3

/-- Two flags of `S.toMap` lie on the same edge if and only if they belong to the same `e : Fin S.m`. -/
theorem sameEdge_toMap_iff {S : SignedRotation} {x y : Fin S.toMap.F} :
    S.toMap.SameEdge x y ↔ (S.toMapEquiv x).1.1 = (S.toMapEquiv y).1.1 := by
  rw [Map.sameEdge_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · rw [toMapEquiv_t0]
      · rw [toMapEquiv_t2]
  · intro he
    have step_side : ∀ (e : Fin S.m) (b s : Bool),
        Relation.EqvGen S.toMap.eStep
          (S.toMapEquiv.symm ((e, b), s)) (S.toMapEquiv.symm ((e, b), false)) := by
      intro e b s
      cases s
      · exact Relation.EqvGen.refl _
      · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
        apply S.toMapEquiv.injective
        rw [toMapEquiv_t2]; simp
    have step_end : ∀ (e : Fin S.m) (b : Bool),
        Relation.EqvGen S.toMap.eStep
          (S.toMapEquiv.symm ((e, b), false)) (S.toMapEquiv.symm ((e, false), false)) := by
      intro e b
      cases b
      · exact Relation.EqvGen.refl _
      · have ht0 : S.toMap.eStep (S.toMapEquiv.symm ((e, true), false))
            (S.toMapEquiv.symm ((e, false), S.sign e)) := by
          left
          apply S.toMapEquiv.injective
          rw [toMapEquiv_t0]; simp
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ht0) (step_side e false (S.sign e))
    have to_base : ∀ z : Fin S.toMap.F,
        Relation.EqvGen S.toMap.eStep z (S.toMapEquiv.symm (((S.toMapEquiv z).1.1, false), false)) := by
      intro z
      have hz : z = S.toMapEquiv.symm (((S.toMapEquiv z).1.1, (S.toMapEquiv z).1.2), (S.toMapEquiv z).2) := by
        simp
      conv_lhs => rw [hz]
      exact Relation.EqvGen.trans _ _ _ (step_side _ _ _) (step_end _ _)
    have hx := to_base x
    have hy := to_base y
    rw [he] at hx
    exact Relation.EqvGen.trans _ _ _ hx hy.symm

/-- The number of vertices of `S.toMap` is `S.n`. -/
theorem card_vStep_toMap {S : SignedRotation} (hV : S.IsValid) :
    Nat.card (Quot S.toMap.vStep) = S.n := by
  refine card_quot_fin_eq (fun x => S.vert (S.toMapEquiv x).1) ?_ ?_ ?_
  · intro v
    obtain ⟨d, hd⟩ := hV.2.1 v
    exact ⟨S.toMapEquiv.symm (d, false), by simp [hd]⟩
  · intro x y hxy
    exact (sameVertex_toMap_iff hV).mp (Quot.sound hxy)
  · intro x y hxy
    exact Map.sameVertex_iff_eqvGen.mp ((sameVertex_toMap_iff hV).mpr hxy)

/-- The number of edges of `S.toMap` is `S.m`. -/
theorem card_eStep_toMap (S : SignedRotation) :
    Nat.card (Quot S.toMap.eStep) = S.m := by
  refine card_quot_fin_eq (fun x => (S.toMapEquiv x).1.1) ?_ ?_ ?_
  · intro e
    exact ⟨S.toMapEquiv.symm ((e, false), false), by simp⟩
  · intro x y hxy
    exact sameEdge_toMap_iff.mp (Quot.sound hxy)
  · intro x y hxy
    exact Map.sameEdge_iff_eqvGen.mp (sameEdge_toMap_iff.mpr hxy)

/-- When a signed rotation system is valid and its graph is connected with an edge, its map is
closed. -/
theorem toMap_isClosed {S : SignedRotation} (hV : S.IsValid) (hC : S.IsConnected) :
    S.toMap.IsClosed := by
  refine ⟨by have := hC.1; dsimp [toMap]; omega, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · apply S.toMapEquiv.injective
      rw [toMapEquiv_t0, toMapEquiv_t0]
      rcases S.toMapEquiv x with ⟨⟨e, b⟩, s⟩
      cases b <;> cases s <;> cases S.sign e <;> simp
    · apply S.toMapEquiv.injective
      rw [toMapEquiv_t1, toMapEquiv_t1]
      rcases S.toMapEquiv x with ⟨d, s⟩
      cases s <;> simp
    · apply S.toMapEquiv.injective
      rw [toMapEquiv_t2, toMapEquiv_t2]
      simp
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h' := congrArg (fun z => (S.toMapEquiv z).1.2) h
      rw [toMapEquiv_t0] at h'
      cases (S.toMapEquiv x).1.2 <;> simp at h'
    · intro h
      have h' := congrArg (fun z => (S.toMapEquiv z).2) h
      rw [toMapEquiv_t1] at h'
      cases (S.toMapEquiv x).2 <;> simp at h'
    · intro h
      have h' := congrArg (fun z => (S.toMapEquiv z).2) h
      rw [toMapEquiv_t2] at h'
      cases (S.toMapEquiv x).2 <;> simp at h'
  · intro x
    refine ⟨?_, ?_⟩
    · apply S.toMapEquiv.injective
      rw [toMapEquiv_t0, toMapEquiv_t2, toMapEquiv_t2, toMapEquiv_t0]
      rcases S.toMapEquiv x with ⟨⟨e, b⟩, s⟩
      cases b <;> cases s <;> cases S.sign e <;> simp
    · intro h
      have h' := congrArg (fun z => (S.toMapEquiv z).1.2) h
      rw [toMapEquiv_t0, toMapEquiv_t2] at h'
      cases (S.toMapEquiv x).1.2 <;> simp at h'
  · intro x y
    have hv_step : ∀ {u v : Fin S.toMap.F},
        S.vert (S.toMapEquiv u).1 = S.vert (S.toMapEquiv v).1 →
        Relation.EqvGen S.toMap.step u v := by
      intro u v huv
      have h := Map.sameVertex_iff_eqvGen.mp ((sameVertex_toMap_iff hV).mpr huv)
      exact h.mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
    have hadj_step : ∀ {a b : Fin S.n}, S.adj.Adj a b →
        ∀ u v : Fin S.toMap.F, S.vert (S.toMapEquiv u).1 = a → S.vert (S.toMapEquiv v).1 = b →
        Relation.EqvGen S.toMap.step u v := by
      rintro a b ⟨_, e, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ u v hu hv
      · let f0 := S.toMapEquiv.symm ((e, false), false)
        let f1 := S.toMap.t0 f0
        have hf0 : S.vert (S.toMapEquiv f0).1 = a := by simp [f0, he1]
        have hf1 : S.vert (S.toMapEquiv f1).1 = b := by
          dsimp only [f1]; rw [toMapEquiv_t0]; simp [f0, he2]
        exact Relation.EqvGen.trans _ f0 _ (hv_step (hu.trans hf0.symm))
          (Relation.EqvGen.trans _ f1 _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
            (hv_step (hf1.trans hv.symm)))
      · let f0 := S.toMapEquiv.symm ((e, true), false)
        let f1 := S.toMap.t0 f0
        have hf0 : S.vert (S.toMapEquiv f0).1 = a := by simp [f0, he2]
        have hf1 : S.vert (S.toMapEquiv f1).1 = b := by
          dsimp only [f1]; rw [toMapEquiv_t0]; simp [f0, he1]
        exact Relation.EqvGen.trans _ f0 _ (hv_step (hu.trans hf0.symm))
          (Relation.EqvGen.trans _ f1 _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
            (hv_step (hf1.trans hv.symm)))
    obtain ⟨w⟩ := hC.2 (S.vert (S.toMapEquiv x).1) (S.vert (S.toMapEquiv y).1)
    have hwalk : ∀ {a b : Fin S.n} (p : S.adj.Walk a b),
        ∀ u v : Fin S.toMap.F, S.vert (S.toMapEquiv u).1 = a → S.vert (S.toMapEquiv v).1 = b →
        Relation.EqvGen S.toMap.step u v := by
      intro a b p
      induction p with
      | nil => intro u v hu hv; exact hv_step (hu.trans hv.symm)
      | @cons a b c hab p ih =>
        intro u v hu hv
        obtain ⟨d, hd⟩ := hV.2.1 b
        let z := S.toMapEquiv.symm (d, false)
        have hz : S.vert (S.toMapEquiv z).1 = b := by simp [z, hd]
        exact Relation.EqvGen.trans _ z _ (hadj_step hab u z hu hz) (ih z v hz hv)
    exact hwalk w x y rfl rfl

/-- The map of a valid signed rotation system is orientable if and only if the edge signs can be
switched to all positive by flipping orientations at a subset of vertices. -/
theorem toMap_isOrientable_iff {S : SignedRotation} (hV : S.IsValid) :
    S.toMap.IsOrientable ↔ S.IsSwitchablePositive := by
  constructor
  · rintro ⟨c, hc⟩
    have hrep : ∀ v : Fin S.n, ∃ d, S.vert d = v := hV.2.1
    choose drep hdrep using hrep
    have hc_const : ∀ x y : Fin S.toMap.F,
        S.toMap.SameVertex x y →
        xor (c x) (S.toMapEquiv x).2 = xor (c y) (S.toMapEquiv y).2 := by
      intro x y hxy
      rw [Map.sameVertex_iff_eqvGen] at hxy
      induction hxy with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel u v huv =>
        rcases huv with rfl | rfl
        · have h1 := (hc u).2.1
          rw [toMapEquiv_t1]
          cases hcu : c u <;> cases hcu1 : c (S.toMap.t1 u) <;> cases hs : (S.toMapEquiv u).2 <;>
            simp_all
        · have h2 := (hc u).2.2
          rw [toMapEquiv_t2]
          cases hcu : c u <;> cases hcu2 : c (S.toMap.t2 u) <;> cases hs : (S.toMapEquiv u).2 <;>
            simp_all
    let σ : Fin S.n → Bool := fun v => c (S.toMapEquiv.symm (drep v, false))
    refine ⟨σ, fun e => ?_⟩
    let x0 := S.toMapEquiv.symm ((e, false), false)
    let x1 := S.toMap.t0 x0
    have hx1_eq : S.toMapEquiv x1 = ((e, true), S.sign e) := by
      dsimp only [x1]; rw [toMapEquiv_t0]; simp [x0]
    have h0 : xor (c x0) false = σ (S.vert (e, false)) := by
      have hsv : S.toMap.SameVertex x0 (S.toMapEquiv.symm (drep (S.vert (e, false)), false)) :=
        (sameVertex_toMap_iff hV).mpr (by simp [x0, hdrep])
      have h := hc_const _ _ hsv
      simpa [x0, σ] using h
    have h1 : xor (c x1) (S.sign e) = σ (S.vert (e, true)) := by
      have hsv : S.toMap.SameVertex x1 (S.toMapEquiv.symm (drep (S.vert (e, true)), false)) :=
        (sameVertex_toMap_iff hV).mpr (by rw [hx1_eq]; simp [hdrep])
      have h := hc_const _ _ hsv
      rw [hx1_eq] at h
      simpa [σ] using h
    have hne : c x1 ≠ c x0 := (hc x0).1
    dsimp only [switchSign]
    cases hcx0 : c x0 <;> cases hcx1 : c x1 <;> cases hse : S.sign e <;> simp_all
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => xor (S.toMapEquiv x).2 (σ (S.vert (S.toMapEquiv x).1)), fun x => ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [toMapEquiv_t0]
      dsimp only
      rcases h : S.toMapEquiv x with ⟨⟨e, b⟩, s⟩
      have he := hσ e
      dsimp only [switchSign] at he
      cases b <;> cases s <;> cases hsign : S.sign e <;>
        cases hσ0 : σ (S.vert (e, false)) <;> cases hσ1 : σ (S.vert (e, true)) <;>
        simp_all
    · rw [toMapEquiv_t1]
      dsimp only
      have hv : S.vert (if (S.toMapEquiv x).2 then S.rot (S.toMapEquiv x).1
          else S.rot.symm (S.toMapEquiv x).1) = S.vert (S.toMapEquiv x).1 := by
        split_ifs
        · exact hV.1 _
        · exact vert_rot_symm hV _
      rw [hv]
      cases (S.toMapEquiv x).2 <;> cases σ (S.vert (S.toMapEquiv x).1) <;> simp
    · rw [toMapEquiv_t2]
      dsimp only
      cases (S.toMapEquiv x).2 <;> cases σ (S.vert (S.toMapEquiv x).1) <;> simp

end SignedRotation

namespace Map

section Converse

variable {M : Map}

end Converse

end Map

end

end MinorDecomp
