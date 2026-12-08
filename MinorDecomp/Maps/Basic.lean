module

public import MinorDecomp.Statement.Surface
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Relation
import MinorDecomp.Wram.FastArithHook

/-!
# Basic properties of combinatorial maps

This file establishes the foundational toolkit for `Map` (`MinorDecomp/Statement/Surface.lean`):

- Basic lemmas for `Map.IsClosed` (involutions, fixed-point-freeness, commutativity, symmetry of
  step relations).
- `SameVertex`, `SameEdge` and `SameFace` are equivalence relations equal to `Relation.EqvGen` of
  their step relations.
- Quotient counting from explicit classifiers (`card_quot_eq_of_cls`, `card_quot_fin_eq`).
- Map isomorphisms (`Map.Iso`) and duality (`Map.dual`), preserving `IsClosed`, `eulerChar` and
  `IsOrientable`.
- Edge orbits in a closed map have size four (`Map.sameEdge_iff`, `Map.F_eq_four_mul_edges`).
- A general dihedral-pair theorem for two fixed-point-free involutions on a finite type, showing
  that each orbit splits into two disjoint orbits of their composition with equal period. This is
  used both for faces (`τ₀, τ₁`) and for vertices (`τ₁, τ₂`).
-/

namespace MinorDecomp

public section

/-! ## General quotient counting and relation mapping -/

/-- Mapping an equivalence closure along a function that preserves the underlying relation. -/
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ x y, r x y → s (f x) (f y)) {x y : α} (h : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) := by
  induction h with
  | rel _ _ huv => exact Relation.EqvGen.rel _ _ (hf _ _ huv)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Mapping an equivalence closure along a function that sends steps to paths in the target. -/
theorem eqvGen_map_eqvGen {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ x y, r x y → Relation.EqvGen s (f x) (f y)) {x y : α} (h : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) := by
  induction h with
  | rel _ _ huv => exact hf _ _ huv
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- An equivalence closure preserves any function invariant under the generating relation. -/
theorem eqvGen_cls_eq {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hinv : ∀ a b, r a b → cls a = cls b) {x y : α} (h : Relation.EqvGen r x y) :
    cls x = cls y := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel a b hab => exact hinv a b hab

/-- Two consecutive flips of a `Bool` return to the starting value. -/
theorem bool_ne2 {a b c : Bool} (h1 : b ≠ a) (h2 : c ≠ b) : c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Three consecutive flips of a `Bool` give a different value from the start. -/
theorem bool_ne3 {a b c d : Bool} (h1 : b ≠ a) (h2 : c ≠ b) (h3 : d ≠ c) : d ≠ a := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- If `cls : α → β` is surjective, invariant under `r`, and its fibers are connected by
`Relation.EqvGen r`, then `Quot r` is equivalent to `β`. -/
noncomputable def quotEquivOfCls {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hsurj : Function.Surjective cls) (hinv : ∀ x y, r x y → cls x = cls y)
    (hconn : ∀ x y, cls x = cls y → Relation.EqvGen r x y) : Quot r ≃ β :=
  Equiv.ofBijective (Quot.lift cls hinv)
    ⟨fun q₁ q₂ h => by
      induction q₁ using Quot.ind with
      | _ x =>
        induction q₂ using Quot.ind with
        | _ y => exact Quot.eqvGen_sound (hconn x y h),
     fun b => let ⟨x, hx⟩ := hsurj b; ⟨Quot.mk r x, hx⟩⟩

/-- Counting quotient classes via an explicit classifier `cls : α → β`. -/
theorem card_quot_eq_of_cls {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hsurj : Function.Surjective cls) (hinv : ∀ x y, r x y → cls x = cls y)
    (hconn : ∀ x y, cls x = cls y → Relation.EqvGen r x y) :
    Nat.card (Quot r) = Nat.card β :=
  Nat.card_congr (quotEquivOfCls cls hsurj hinv hconn)

/-- Counting quotient classes on `Fin F` via a classifier `cls : Fin F → Fin k`. -/
theorem card_quot_fin_eq {F k : ℕ} {r : Fin F → Fin F → Prop} (cls : Fin F → Fin k)
    (hsurj : Function.Surjective cls) (hinv : ∀ x y, r x y → cls x = cls y)
    (hconn : ∀ x y, cls x = cls y → Relation.EqvGen r x y) :
    Nat.card (Quot r) = k := by
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, Nat.card_fin]

/-- Cardinality of `Option α` for a finite type `α`. -/
theorem card_option_eq (α : Type*) [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  classical
  have := Fintype.ofFinite α
  simp [Nat.card_eq_fintype_card]

/-- Cardinality of `α ⊕ β` for finite types `α` and `β`. -/
theorem card_sum_eq (α β : Type*) [Finite α] [Finite β] :
    Nat.card (α ⊕ β) = Nat.card α + Nat.card β := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp [Nat.card_eq_fintype_card]

/-! ## Basic properties of closed maps -/

namespace Map

theorem IsClosed.F_pos {M : Map} (h : M.IsClosed) : 0 < M.F := h.1

theorem IsClosed.t0_t0 {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t0 (M.t0 x) = x :=
  (h.2.1 x).1

theorem IsClosed.t1_t1 {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t1 (M.t1 x) = x :=
  (h.2.1 x).2.1

theorem IsClosed.t2_t2 {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t2 (M.t2 x) = x :=
  (h.2.1 x).2.2

theorem IsClosed.t0_ne {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t0 x ≠ x :=
  (h.2.2.1 x).1

theorem IsClosed.t1_ne {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t1 x ≠ x :=
  (h.2.2.1 x).2.1

theorem IsClosed.t2_ne {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t2 x ≠ x :=
  (h.2.2.1 x).2.2

theorem IsClosed.t0_t2 {M : Map} (h : M.IsClosed) (x : Fin M.F) :
    M.t0 (M.t2 x) = M.t2 (M.t0 x) :=
  (h.2.2.2.1 x).1

theorem IsClosed.t0_ne_t2 {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t0 x ≠ M.t2 x :=
  (h.2.2.2.1 x).2

theorem IsClosed.t2_ne_t0 {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t2 x ≠ M.t0 x :=
  (h.t0_ne_t2 x).symm

theorem IsClosed.t0_involutive {M : Map} (h : M.IsClosed) : Function.Involutive M.t0 := h.t0_t0

theorem IsClosed.t1_involutive {M : Map} (h : M.IsClosed) : Function.Involutive M.t1 := h.t1_t1

theorem IsClosed.t2_involutive {M : Map} (h : M.IsClosed) : Function.Involutive M.t2 := h.t2_t2

theorem IsClosed.t0_bijective {M : Map} (h : M.IsClosed) : Function.Bijective M.t0 :=
  h.t0_involutive.bijective

theorem IsClosed.t1_bijective {M : Map} (h : M.IsClosed) : Function.Bijective M.t1 :=
  h.t1_involutive.bijective

theorem IsClosed.t0_injective {M : Map} (h : M.IsClosed) : Function.Injective M.t0 :=
  h.t0_involutive.injective

theorem IsClosed.t1_injective {M : Map} (h : M.IsClosed) : Function.Injective M.t1 :=
  h.t1_involutive.injective

theorem IsClosed.t2_injective {M : Map} (h : M.IsClosed) : Function.Injective M.t2 :=
  h.t2_involutive.injective

theorem IsClosed.t0_t2_ne {M : Map} (h : M.IsClosed) (x : Fin M.F) : M.t0 (M.t2 x) ≠ x := by
  intro hx
  apply h.t0_ne_t2 x
  exact h.t0_injective (by rw [h.t0_t0, hx])

theorem IsClosed.connected {M : Map} (h : M.IsClosed) (x y : Fin M.F) :
    Relation.EqvGen M.step x y :=
  h.2.2.2.2 x y

/-! ## Equivalence relations: vertices, edges, faces -/

theorem sameVertex_iff_eqvGen {M : Map} {x y : Fin M.F} :
    M.SameVertex x y ↔ Relation.EqvGen M.vStep x y :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem sameEdge_iff_eqvGen {M : Map} {x y : Fin M.F} :
    M.SameEdge x y ↔ Relation.EqvGen M.eStep x y :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem sameFace_iff_eqvGen {M : Map} {x y : Fin M.F} :
    M.SameFace x y ↔ Relation.EqvGen M.fStep x y :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem sameVertex_refl (M : Map) (x : Fin M.F) : M.SameVertex x x := rfl

theorem sameVertex_symm {M : Map} {x y : Fin M.F} (h : M.SameVertex x y) : M.SameVertex y x :=
  h.symm

theorem sameEdge_refl (M : Map) (x : Fin M.F) : M.SameEdge x x := rfl

theorem sameEdge_symm {M : Map} {x y : Fin M.F} (h : M.SameEdge x y) : M.SameEdge y x :=
  h.symm

theorem sameFace_refl (M : Map) (x : Fin M.F) : M.SameFace x x := rfl

theorem sameFace_symm {M : Map} {x y : Fin M.F} (h : M.SameFace x y) : M.SameFace y x :=
  h.symm

theorem sameFace_trans {M : Map} {x y z : Fin M.F}
    (h1 : M.SameFace x y) (h2 : M.SameFace y z) : M.SameFace x z :=
  h1.trans h2

theorem sameVertex_t1 (M : Map) (x : Fin M.F) : M.SameVertex x (M.t1 x) :=
  Quot.sound (Or.inl rfl)

theorem sameVertex_t2 (M : Map) (x : Fin M.F) : M.SameVertex x (M.t2 x) :=
  Quot.sound (Or.inr rfl)

theorem sameEdge_t0 (M : Map) (x : Fin M.F) : M.SameEdge x (M.t0 x) :=
  Quot.sound (Or.inl rfl)

theorem sameEdge_t2 (M : Map) (x : Fin M.F) : M.SameEdge x (M.t2 x) :=
  Quot.sound (Or.inr rfl)

theorem sameFace_t0 (M : Map) (x : Fin M.F) : M.SameFace x (M.t0 x) :=
  Quot.sound (Or.inl rfl)

theorem sameFace_t1 (M : Map) (x : Fin M.F) : M.SameFace x (M.t1 x) :=
  Quot.sound (Or.inr rfl)

theorem sameFace_faceStep (M : Map) (x : Fin M.F) : M.SameFace x (M.faceStep x) :=
  (M.sameFace_t0 x).trans (M.sameFace_t1 (M.t0 x))

theorem sameFace_faceStep_iterate (M : Map) (x : Fin M.F) (k : ℕ) :
    M.SameFace x (M.faceStep^[k] x) := by
  induction k with
  | zero => exact M.sameFace_refl x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (M.sameFace_faceStep _)

/-! ## Edge orbits in a closed map -/

/-- In a closed map, the edge of `x` consists of the four flags `x`, `τ₀ x`, `τ₂ x`, `τ₀ (τ₂ x)`. -/
theorem sameEdge_iff {M : Map} (hM : M.IsClosed) {x y : Fin M.F} :
    M.SameEdge x y ↔ y = x ∨ y = M.t0 x ∨ y = M.t2 x ∨ y = M.t0 (M.t2 x) := by
  constructor
  · intro h
    rw [sameEdge_iff_eqvGen] at h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | refl u => exact Or.inl rfl
    | symm u v _ ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hM.t0_t0 u).symm)
      · exact Or.inr (Or.inr (Or.inl (hM.t2_t2 u).symm))
      · exact Or.inr (Or.inr (Or.inr (by rw [hM.t0_t2, hM.t0_t0, hM.t2_t2])))
    | trans u v w _ _ ih1 ih2 =>
      rcases ih1 with rfl | rfl | rfl | rfl <;>
      rcases ih2 with rfl | rfl | rfl | rfl
      all_goals try simp only [hM.t0_t0, hM.t2_t2, hM.t0_t2]
      all_goals tauto
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact M.sameEdge_refl _
    · exact M.sameEdge_t0 _
    · exact M.sameEdge_t2 _
    · exact (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)

/-- In a closed map, every edge has four flags, so `M.F = 4 * E`. -/
theorem F_eq_four_mul_edges {M : Map} (hM : M.IsClosed) :
    M.F = 4 * Nat.card (Quot M.eStep) := by
  classical
  have hrep : ∀ e : Quot M.eStep, ∃ x : Fin M.F, Quot.mk M.eStep x = e :=
    fun e => Quot.exists_rep e
  choose rep hrep using hrep
  let φ : Quot M.eStep × Bool × Bool → Fin M.F := fun ⟨e, b0, b2⟩ =>
    let x := rep e
    match b0, b2 with
    | false, false => x
    | true, false => M.t0 x
    | false, true => M.t2 x
    | true, true => M.t0 (M.t2 x)
  have hφ_mk : ∀ p : Quot M.eStep × Bool × Bool, Quot.mk M.eStep (φ p) = p.1 := by
    rintro ⟨e, b0, b2⟩
    have hse : M.SameEdge (rep e) (φ (e, b0, b2)) := by
      rw [sameEdge_iff hM]
      cases b0 <;> cases b2 <;> simp [φ]
    exact hse.symm.trans (hrep e)
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e₁, b0₁, b2₁⟩ ⟨e₂, b0₂, b2₂⟩ heq
      have he : e₁ = e₂ := by
        have h1 := hφ_mk (e₁, b0₁, b2₁)
        have h2 := hφ_mk (e₂, b0₂, b2₂)
        rw [heq] at h1
        exact h1.symm.trans h2
      subst he
      dsimp only [φ] at heq
      cases b0₁ <;> cases b2₁ <;> cases b0₂ <;> cases b2₂ <;> simp_all only [Prod.mk.injEq, and_self]
      · exact absurd heq.symm (hM.t2_ne _)
      · exact absurd heq.symm (hM.t0_ne _)
      · exact absurd heq.symm (hM.t0_t2_ne _)
      · exact absurd heq (hM.t2_ne _)
      · exact absurd heq.symm (hM.t0_ne_t2 _)
      · have h2 : M.t2 (rep e₁) = M.t2 (M.t0 (rep e₁)) := by rw [← hM.t0_t2]; exact heq
        exact absurd (hM.t2_injective h2).symm (hM.t0_ne _)
      · exact absurd heq (hM.t0_ne _)
      · exact absurd heq (hM.t0_ne_t2 _)
      · exact absurd (hM.t0_injective heq).symm (hM.t2_ne _)
      · exact absurd heq (hM.t0_t2_ne _)
      · have h2 : M.t2 (M.t0 (rep e₁)) = M.t2 (rep e₁) := by rw [← hM.t0_t2]; exact heq
        exact absurd (hM.t2_injective h2) (hM.t0_ne _)
      · exact absurd (hM.t0_injective heq) (hM.t2_ne _)
    · intro y
      let e := Quot.mk M.eStep y
      have hse : M.SameEdge (rep e) y := (hrep e).trans rfl
      rw [sameEdge_iff hM] at hse
      rcases hse with h | h | h | h
      · exact ⟨(e, false, false), h.symm⟩
      · exact ⟨(e, true, false), h.symm⟩
      · exact ⟨(e, false, true), h.symm⟩
      · exact ⟨(e, true, true), h.symm⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_fin, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool] at hcard
  omega

/-! ## Map isomorphisms -/

/-- An isomorphism between two maps: a bijection of flags commuting with `τ₀`, `τ₁`, `τ₂`. -/
structure Iso (M₁ M₂ : Map) where
  /-- The bijection of flags. -/
  equiv : Fin M₁.F ≃ Fin M₂.F
  /-- Preserves `τ₀`. -/
  map_t0 : ∀ x, equiv (M₁.t0 x) = M₂.t0 (equiv x)
  /-- Preserves `τ₁`. -/
  map_t1 : ∀ x, equiv (M₁.t1 x) = M₂.t1 (equiv x)
  /-- Preserves `τ₂`. -/
  map_t2 : ∀ x, equiv (M₁.t2 x) = M₂.t2 (equiv x)

namespace Iso

/-- The inverse of a map isomorphism. -/
@[expose] def symm {M₁ M₂ : Map} (e : Iso M₁ M₂) : Iso M₂ M₁ where
  equiv := e.equiv.symm
  map_t0 y := e.equiv.injective (by rw [e.map_t0, e.equiv.apply_symm_apply, e.equiv.apply_symm_apply])
  map_t1 y := e.equiv.injective (by rw [e.map_t1, e.equiv.apply_symm_apply, e.equiv.apply_symm_apply])
  map_t2 y := e.equiv.injective (by rw [e.map_t2, e.equiv.apply_symm_apply, e.equiv.apply_symm_apply])

/-- Composition of map isomorphisms. -/
@[expose] def trans {M₁ M₂ M₃ : Map} (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) : Iso M₁ M₃ where
  equiv := e₁.equiv.trans e₂.equiv
  map_t0 x := by simp [e₁.map_t0, e₂.map_t0]
  map_t1 x := by simp [e₁.map_t1, e₂.map_t1]
  map_t2 x := by simp [e₁.map_t2, e₂.map_t2]

theorem map_step {M₁ M₂ : Map} (e : Iso M₁ M₂) {x y : Fin M₁.F} :
    M₁.step x y → M₂.step (e.equiv x) (e.equiv y) := by
  rintro (rfl | rfl | rfl)
  · exact Or.inl (e.map_t0 x)
  · exact Or.inr (Or.inl (e.map_t1 x))
  · exact Or.inr (Or.inr (e.map_t2 x))

theorem map_vStep {M₁ M₂ : Map} (e : Iso M₁ M₂) {x y : Fin M₁.F} :
    M₁.vStep x y → M₂.vStep (e.equiv x) (e.equiv y) := by
  rintro (rfl | rfl)
  · exact Or.inl (e.map_t1 x)
  · exact Or.inr (e.map_t2 x)

theorem map_eStep {M₁ M₂ : Map} (e : Iso M₁ M₂) {x y : Fin M₁.F} :
    M₁.eStep x y → M₂.eStep (e.equiv x) (e.equiv y) := by
  rintro (rfl | rfl)
  · exact Or.inl (e.map_t0 x)
  · exact Or.inr (e.map_t2 x)

theorem map_fStep {M₁ M₂ : Map} (e : Iso M₁ M₂) {x y : Fin M₁.F} :
    M₁.fStep x y → M₂.fStep (e.equiv x) (e.equiv y) := by
  rintro (rfl | rfl)
  · exact Or.inl (e.map_t0 x)
  · exact Or.inr (e.map_t1 x)

theorem isClosed_iff {M₁ M₂ : Map} (e : Iso M₁ M₂) : M₁.IsClosed ↔ M₂.IsClosed := by
  suffices ∀ {A B : Map} (f : Iso A B), A.IsClosed → B.IsClosed from
    ⟨this e, this e.symm⟩
  intro A B f hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ f.equiv ⟨0, hA.F_pos⟩)
  · intro y
    obtain ⟨x, rfl⟩ := f.equiv.surjective y
    refine ⟨?_, ?_, ?_⟩
    · rw [← f.map_t0, ← f.map_t0, hA.t0_t0]
    · rw [← f.map_t1, ← f.map_t1, hA.t1_t1]
    · rw [← f.map_t2, ← f.map_t2, hA.t2_t2]
  · intro y
    obtain ⟨x, rfl⟩ := f.equiv.surjective y
    refine ⟨?_, ?_, ?_⟩
    · rw [← f.map_t0]; exact f.equiv.injective.ne (hA.t0_ne x)
    · rw [← f.map_t1]; exact f.equiv.injective.ne (hA.t1_ne x)
    · rw [← f.map_t2]; exact f.equiv.injective.ne (hA.t2_ne x)
  · intro y
    obtain ⟨x, rfl⟩ := f.equiv.surjective y
    refine ⟨?_, ?_⟩
    · rw [← f.map_t2, ← f.map_t0, ← f.map_t0, ← f.map_t2, hA.t0_t2]
    · rw [← f.map_t0, ← f.map_t2]; exact f.equiv.injective.ne (hA.t0_ne_t2 x)
  · intro y₁ y₂
    obtain ⟨x₁, rfl⟩ := f.equiv.surjective y₁
    obtain ⟨x₂, rfl⟩ := f.equiv.surjective y₂
    exact eqvGen_map f.equiv (fun _ _ h => f.map_step h) (hA.connected x₁ x₂)

theorem sameVertex_iff {M₁ M₂ : Map} (e : Iso M₁ M₂) {x y : Fin M₁.F} :
    M₁.SameVertex x y ↔ M₂.SameVertex (e.equiv x) (e.equiv y) := by
  rw [sameVertex_iff_eqvGen, sameVertex_iff_eqvGen]
  constructor
  · exact eqvGen_map e.equiv (fun _ _ h' => e.map_vStep h')
  · intro h
    have h' := eqvGen_map e.equiv.symm (fun _ _ h' => e.symm.map_vStep h') h
    simpa only [Equiv.symm_apply_apply] using h'

theorem sameEdge_iff {M₁ M₂ : Map} (e : Iso M₁ M₂) {x y : Fin M₁.F} :
    M₁.SameEdge x y ↔ M₂.SameEdge (e.equiv x) (e.equiv y) := by
  rw [sameEdge_iff_eqvGen, sameEdge_iff_eqvGen]
  constructor
  · exact eqvGen_map e.equiv (fun _ _ h' => e.map_eStep h')
  · intro h
    have h' := eqvGen_map e.equiv.symm (fun _ _ h' => e.symm.map_eStep h') h
    simpa only [Equiv.symm_apply_apply] using h'

theorem sameFace_iff {M₁ M₂ : Map} (e : Iso M₁ M₂) {x y : Fin M₁.F} :
    M₁.SameFace x y ↔ M₂.SameFace (e.equiv x) (e.equiv y) := by
  rw [sameFace_iff_eqvGen, sameFace_iff_eqvGen]
  constructor
  · exact eqvGen_map e.equiv (fun _ _ h' => e.map_fStep h')
  · intro h
    have h' := eqvGen_map e.equiv.symm (fun _ _ h' => e.symm.map_fStep h') h
    simpa only [Equiv.symm_apply_apply] using h'

theorem eulerChar_eq {M₁ M₂ : Map} (e : Iso M₁ M₂) : M₁.eulerChar = M₂.eulerChar := by
  have hv : Nat.card (Quot M₁.vStep) = Nat.card (Quot M₂.vStep) :=
    card_quot_eq_of_cls (fun x => Quot.mk M₂.vStep (e.equiv x))
      (fun q => by
        induction q using Quot.ind with
        | _ y => exact ⟨e.equiv.symm y, by simp⟩)
      (fun _ _ h => Quot.sound (e.map_vStep h))
      (fun _ _ h => sameVertex_iff_eqvGen.mp (e.sameVertex_iff.mpr h))
  have he : Nat.card (Quot M₁.eStep) = Nat.card (Quot M₂.eStep) :=
    card_quot_eq_of_cls (fun x => Quot.mk M₂.eStep (e.equiv x))
      (fun q => by
        induction q using Quot.ind with
        | _ y => exact ⟨e.equiv.symm y, by simp⟩)
      (fun _ _ h => Quot.sound (e.map_eStep h))
      (fun _ _ h => sameEdge_iff_eqvGen.mp (e.sameEdge_iff.mpr h))
  have hf : Nat.card (Quot M₁.fStep) = Nat.card (Quot M₂.fStep) :=
    card_quot_eq_of_cls (fun x => Quot.mk M₂.fStep (e.equiv x))
      (fun q => by
        induction q using Quot.ind with
        | _ y => exact ⟨e.equiv.symm y, by simp⟩)
      (fun _ _ h => Quot.sound (e.map_fStep h))
      (fun _ _ h => sameFace_iff_eqvGen.mp (e.sameFace_iff.mpr h))
  unfold eulerChar
  rw [hv, he, hf]

theorem isOrientable_iff {M₁ M₂ : Map} (e : Iso M₁ M₂) : M₁.IsOrientable ↔ M₂.IsOrientable := by
  suffices ∀ {A B : Map} (f : Iso A B), A.IsOrientable → B.IsOrientable from
    ⟨this e, this e.symm⟩
  rintro A B f ⟨c, hc⟩
  refine ⟨fun y => c (f.equiv.symm y), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := f.equiv.surjective y
  dsimp only
  have h0 : f.equiv.symm (B.t0 (f.equiv x)) = A.t0 x := by rw [← f.map_t0, Equiv.symm_apply_apply]
  have h1 : f.equiv.symm (B.t1 (f.equiv x)) = A.t1 x := by rw [← f.map_t1, Equiv.symm_apply_apply]
  have h2 : f.equiv.symm (B.t2 (f.equiv x)) = A.t2 x := by rw [← f.map_t2, Equiv.symm_apply_apply]
  rw [h0, h1, h2, Equiv.symm_apply_apply]
  exact hc x

theorem map_faceStep {M₁ M₂ : Map} (e : Iso M₁ M₂) (x : Fin M₁.F) :
    e.equiv (M₁.faceStep x) = M₂.faceStep (e.equiv x) := by
  unfold faceStep
  rw [e.map_t1, e.map_t0]

theorem map_faceStep_iterate {M₁ M₂ : Map} (e : Iso M₁ M₂) (k : ℕ) (x : Fin M₁.F) :
    e.equiv (M₁.faceStep^[k] x) = M₂.faceStep^[k] (e.equiv x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, e.map_faceStep]

theorem faceLength_eq {M₁ M₂ : Map} (e : Iso M₁ M₂) (x : Fin M₁.F) :
    M₁.faceLength x = M₂.faceLength (e.equiv x) := by
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change M₁.faceStep^[n] x = x ↔ M₂.faceStep^[n] (e.equiv x) = e.equiv x
  rw [← e.map_faceStep_iterate, e.equiv.injective.eq_iff]

end Iso

/-! ## Dual map -/

/-- The dual map obtained by swapping `τ₀` and `τ₂`. Vertices and faces are exchanged. -/
@[expose] def dual (M : Map) : Map where
  F := M.F
  t0 := M.t2
  t1 := M.t1
  t2 := M.t0

theorem dual_isClosed_iff {M : Map} : M.dual.IsClosed ↔ M.IsClosed := by
  suffices ∀ {A : Map}, A.IsClosed → A.dual.IsClosed from
    ⟨fun h => this h, fun h => this h⟩
  intro A hA
  refine ⟨hA.F_pos, fun x => ⟨hA.t2_t2 x, hA.t1_t1 x, hA.t0_t0 x⟩,
    fun x => ⟨hA.t2_ne x, hA.t1_ne x, hA.t0_ne x⟩,
    fun x => ⟨(hA.t0_t2 x).symm, hA.t2_ne_t0 x⟩, fun x y => ?_⟩
  exact (hA.connected x y).mono (fun u v huv => by
    rcases huv with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl)

theorem dual_sameVertex_iff {M : Map} {x y : Fin M.F} :
    M.dual.SameVertex x y ↔ M.SameFace x y := by
  change Quot.mk M.dual.vStep x = Quot.mk M.dual.vStep y ↔ Quot.mk M.fStep x = Quot.mk M.fStep y
  constructor
  · intro h
    exact Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono (fun _ _ h' => h'.symm))
  · intro h
    exact Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono (fun _ _ h' => h'.symm))

theorem dual_sameFace_iff {M : Map} {x y : Fin M.F} :
    M.dual.SameFace x y ↔ M.SameVertex x y :=
  (dual_sameVertex_iff (M := M.dual)).symm

theorem dual_sameEdge_iff {M : Map} {x y : Fin M.F} :
    M.dual.SameEdge x y ↔ M.SameEdge x y := by
  change Quot.mk M.dual.eStep x = Quot.mk M.dual.eStep y ↔ Quot.mk M.eStep x = Quot.mk M.eStep y
  constructor
  · intro h
    exact Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono (fun _ _ h' => h'.symm))
  · intro h
    exact Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono (fun _ _ h' => h'.symm))

theorem dual_eulerChar (M : Map) : M.dual.eulerChar = M.eulerChar := by
  have hv : Nat.card (Quot M.dual.vStep) = Nat.card (Quot M.fStep) :=
    card_quot_eq_of_cls (Quot.mk M.fStep) Quot.exists_rep
      (fun _ _ h => Quot.sound h.symm)
      (fun _ _ h => sameVertex_iff_eqvGen.mp (dual_sameVertex_iff.mpr h))
  have he : Nat.card (Quot M.dual.eStep) = Nat.card (Quot M.eStep) :=
    card_quot_eq_of_cls (Quot.mk M.eStep) Quot.exists_rep
      (fun _ _ h => Quot.sound h.symm)
      (fun _ _ h => sameEdge_iff_eqvGen.mp (dual_sameEdge_iff.mpr h))
  have hf : Nat.card (Quot M.dual.fStep) = Nat.card (Quot M.vStep) :=
    card_quot_eq_of_cls (Quot.mk M.vStep) Quot.exists_rep
      (fun _ _ h => Quot.sound h.symm)
      (fun _ _ h => sameFace_iff_eqvGen.mp (dual_sameFace_iff.mpr h))
  unfold eulerChar
  rw [hv, he, hf]
  omega

theorem dual_isOrientable_iff {M : Map} : M.dual.IsOrientable ↔ M.IsOrientable := by
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, fun x => ⟨(hc x).2.2, (hc x).2.1, (hc x).1⟩⟩
  · rintro ⟨c, hc⟩; exact ⟨c, fun x => ⟨(hc x).2.2, (hc x).2.1, (hc x).1⟩⟩

end Map

/-! ## General dihedral pair of two fixed-point-free involutions -/

namespace DihedralPair

section
variable {α : Type*} {a b : α → α}

private theorem inv_comp_apply (ha : Function.Involutive a) (hb : Function.Involutive b) (x : α) :
    (a ∘ b) ((b ∘ a) x) = x := by
  simp [Function.comp_apply, ha x, hb (a x)]

theorem iterate_inv_comp (ha : Function.Involutive a) (hb : Function.Involutive b)
    (k : ℕ) (x : α) : (a ∘ b)^[k] ((b ∘ a)^[k] x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', inv_comp_apply ha hb, ih]

theorem iterate_comp_inv (ha : Function.Involutive a) (hb : Function.Involutive b)
    (k : ℕ) (x : α) : (b ∘ a)^[k] ((a ∘ b)^[k] x) = x :=
  iterate_inv_comp hb ha k x

theorem left_iterate_comp (a b : α → α) (k : ℕ) (x : α) :
    a ((b ∘ a)^[k] x) = (a ∘ b)^[k] (a x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem right_iterate_comp (hb : Function.Involutive b) (k : ℕ) (x : α) :
    b ((b ∘ a)^[k] x) = (a ∘ b)^[k] (b x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [Function.comp_apply, hb _]

theorem mem_periodicPts_comp [Finite α] (ha : Function.Involutive a) (hb : Function.Involutive b)
    (x : α) : x ∈ Function.periodicPts (b ∘ a) := by
  have hinj : Function.Injective (b ∘ a) := hb.injective.comp ha.injective
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (b ∘ a)^[n] x)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) ?_
    have h1 : (b ∘ a)^[i] ((b ∘ a)^[j - i] x) = (b ∘ a)^[i] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), heq]
    exact hinj.iterate i h1
  · refine Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hgt) ?_
    have h1 : (b ∘ a)^[j] ((b ∘ a)^[i - j] x) = (b ∘ a)^[j] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt), heq.symm]
    exact hinj.iterate j h1

theorem minimalPeriod_pos [Finite α] (ha : Function.Involutive a) (hb : Function.Involutive b)
    (x : α) : 0 < Function.minimalPeriod (b ∘ a) x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_comp ha hb x)

theorem orbit_symm [Finite α] (ha : Function.Involutive a) (hb : Function.Involutive b)
    {x y : α} (h : ∃ k, (b ∘ a)^[k] x = y) : ∃ k, (b ∘ a)^[k] y = x := by
  obtain ⟨k, rfl⟩ := h
  let L := Function.minimalPeriod (b ∘ a) x
  have hL : 0 < L := minimalPeriod_pos ha hb x
  let r := k % L
  have hr : r < L := Nat.mod_lt k hL
  refine ⟨L - r, ?_⟩
  rw [← Function.iterate_mod_minimalPeriod_eq (f := b ∘ a) (x := x) (n := k)]
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hr)]
  exact Function.iterate_minimalPeriod

theorem inv_in_orbit [Finite α] (ha : Function.Involutive a) (hb : Function.Involutive b)
    (x : α) (k : ℕ) : ∃ m, (b ∘ a)^[m] x = (a ∘ b)^[k] x :=
  orbit_symm ha hb ⟨k, iterate_comp_inv ha hb k x⟩

/-- Neither fixed-point-free involution `a` nor `b` can map a flag into its own `(b ∘ a)`-orbit. -/
theorem not_orbit_apply_left (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hfa : ∀ x, a x ≠ x) (hfb : ∀ x, b x ≠ x) (x : α) (k : ℕ) :
    (b ∘ a)^[k] x ≠ a x := by
  intro hk
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · apply hfa ((b ∘ a)^[m] x)
    rw [left_iterate_comp a b m x, ← hk, Function.iterate_add_apply, iterate_inv_comp ha hb]
  · apply hfb (a ((b ∘ a)^[m] x))
    have h1 : a ((b ∘ a)^[m] x) = (b ∘ a)^[m + 1] x := by
      rw [left_iterate_comp a b m x, ← hk]
      have h2 : 2 * m + 1 = m + (m + 1) := by omega
      rw [h2, Function.iterate_add_apply, iterate_inv_comp ha hb]
    rw [Function.iterate_succ_apply'] at h1
    exact h1.symm

theorem not_orbit_apply_right (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hfa : ∀ x, a x ≠ x) (hfb : ∀ x, b x ≠ x) (x : α) (k : ℕ) :
    (b ∘ a)^[k] x ≠ b x := by
  cases k with
  | zero => exact (hfb x).symm
  | succ k' =>
    intro hk
    rw [Function.iterate_succ_apply'] at hk
    have h1 : a ((b ∘ a)^[k'] x) = x := hb.injective hk
    have h2 : (b ∘ a)^[k'] x = a x := ha.injective (by rw [h1, ha x])
    exact not_orbit_apply_left ha hb hfa hfb x k' h2

theorem minimalPeriod_apply_left (ha : Function.Involutive a) (hb : Function.Involutive b) (x : α) :
    Function.minimalPeriod (b ∘ a) (a x) = Function.minimalPeriod (b ∘ a) x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (b ∘ a)^[n] (a x) = a x ↔ (b ∘ a)^[n] x = x
  constructor
  · intro h
    have h1 := congrArg a h
    rw [left_iterate_comp a b n (a x), ha x] at h1
    have h2 := congrArg (b ∘ a)^[n] h1
    rw [iterate_comp_inv ha hb] at h2
    exact h2.symm
  · intro h
    have h1 := congrArg a h
    rw [left_iterate_comp a b n x] at h1
    have h2 := congrArg (b ∘ a)^[n] h1
    rw [iterate_comp_inv ha hb] at h2
    exact h2.symm

/-- The `⟨a, b⟩`-equivalence class of `x` is the union of the `(b ∘ a)`-orbits of `x` and `a x`. -/
theorem eqvGen_iff_orbits [Finite α] (ha : Function.Involutive a) (hb : Function.Involutive b)
    (x y : α) :
    Relation.EqvGen (fun u v => v = a u ∨ v = b u) x y ↔
      (∃ k, (b ∘ a)^[k] x = y) ∨ (∃ k, (b ∘ a)^[k] (a x) = y) := by
  let r : α → α → Prop := fun u v => v = a u ∨ v = b u
  have hr_comp : ∀ u, Relation.EqvGen r u ((b ∘ a) u) := fun u =>
    Relation.EqvGen.trans _ (a u) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
      (Relation.EqvGen.rel _ _ (Or.inr rfl))
  have hr_iter : ∀ k u, Relation.EqvGen r u ((b ∘ a)^[k] u) := by
    intro k u
    induction k with
    | zero => exact Relation.EqvGen.refl u
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (hr_comp _)
  constructor
  · intro h
    induction h with
    | refl u => exact Or.inl ⟨0, rfl⟩
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, by simp only [Function.iterate_one, Function.comp_apply, ha u]⟩
    | symm u v _ ih =>
      rcases ih with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl (orbit_symm ha hb ⟨k, rfl⟩)
      · have h2 : a ((b ∘ a)^[k] (a u)) = (a ∘ b)^[k] u := by
          rw [left_iterate_comp a b, ha]
        exact Or.inr ⟨k, by rw [h2, iterate_comp_inv ha hb]⟩
    | trans u v w _ _ ih1 ih2 =>
      rcases ih1 with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩
      · rcases ih2 with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
        · exact Or.inl ⟨k₂ + k₁, by rw [Function.iterate_add_apply]⟩
        · have h1 : a ((b ∘ a)^[k₁] u) = (a ∘ b)^[k₁] (a u) := left_iterate_comp a b k₁ u
          obtain ⟨m, hm⟩ := inv_in_orbit ha hb (a u) k₁
          exact Or.inr ⟨k₂ + m, by rw [Function.iterate_add_apply, hm, ← h1]⟩
      · rcases ih2 with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
        · exact Or.inr ⟨k₂ + k₁, by rw [Function.iterate_add_apply]⟩
        · have h1 : a ((b ∘ a)^[k₁] (a u)) = (a ∘ b)^[k₁] u := by
            rw [left_iterate_comp a b, ha]
          obtain ⟨m, hm⟩ := inv_in_orbit ha hb u k₁
          exact Or.inl ⟨k₂ + m, by rw [Function.iterate_add_apply, hm, ← h1]⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact hr_iter k x
    · exact Relation.EqvGen.trans _ (a x) _ (Relation.EqvGen.rel _ _ (Or.inl rfl)) (hr_iter k (a x))

theorem minimalPeriod_eq_of_eqvGen [Finite α] (ha : Function.Involutive a)
    (hb : Function.Involutive b) {x y : α}
    (h : Relation.EqvGen (fun u v => v = a u ∨ v = b u) x y) :
    Function.minimalPeriod (b ∘ a) y = Function.minimalPeriod (b ∘ a) x := by
  rw [eqvGen_iff_orbits ha hb] at h
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Function.minimalPeriod_apply_iterate (mem_periodicPts_comp ha hb x) k
  · rw [Function.minimalPeriod_apply_iterate (mem_periodicPts_comp ha hb (a x)) k,
        minimalPeriod_apply_left ha hb]

theorem card_orbit_eq_minimalPeriod [Finite α] (ha : Function.Involutive a)
    (hb : Function.Involutive b) (x : α) :
    Nat.card {y : α // ∃ k, (b ∘ a)^[k] x = y} = Function.minimalPeriod (b ∘ a) x := by
  let L := Function.minimalPeriod (b ∘ a) x
  have hL : 0 < L := minimalPeriod_pos ha hb x
  let f : Fin L → {y : α // ∃ k, (b ∘ a)^[k] x = y} := fun i => ⟨(b ∘ a)^[i.1] x, ⟨i.1, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have heq : (b ∘ a)^[i.1] x = (b ∘ a)^[j.1] x := congrArg Subtype.val hij
      exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp heq)
    · rintro ⟨y, k, rfl⟩
      refine ⟨⟨k % L, Nat.mod_lt k hL⟩, Subtype.ext ?_⟩
      exact Function.iterate_mod_minimalPeriod_eq
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

end
end DihedralPair

end

end MinorDecomp
