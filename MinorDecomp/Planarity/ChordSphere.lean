module

public import MinorDecomp.Planarity.Spec
public import MinorDecomp.Maps.Rotation
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere Embeddings from Non-Crossing Chords on an Euler Tour

This file proves the combinatorial heart of the embedding phase of Brandes' planarity algorithm:

1. **`card_quot_succ_comp_invol`**: let `σ(i) = (i + 1) % N` be the full cycle on `Fin N` (`N > 0`)
   and let `τ : Fin N → Fin N` be an involution with `2 * k` non-fixed points that is
   **non-crossing** (`∀ a b, a < b → b < τ a → τ a < τ b → False`). Then `σ ∘ τ` has exactly
   `k + 1` orbits (`Nat.card (Quot fun x y => y = σ (τ x)) = k + 1`).
2. **`sphereEmbedding_of_eulerTour`**: if a valid connected `RotationSystem` `R` admits an
   augmented Euler tour `L` (a permutation of `List.range (2 * R.m')`) and a subset of `R.n' - 1`
   tree edges such that `R.nextDart (twin d) = nextInList L (twinBack d)` for every dart `d` and
   the `R.m' - (R.n' - 1)` non-tree chord pairs are non-crossing in `L`, then `R.IsSphereEmbedding`
   (its positive `SignedRotation.toMap` is closed with `eulerChar = 2`).
-/

namespace MinorDecomp.Planarity

/-! ## 1. Cycle count of `σ ∘ τ` for a non-crossing involution `τ` -/

section NonCrossing

/-- Cyclic successor on `Fin N` (`N > 0`). -/
@[expose] public def cycSucc {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩

/-- Non-crossing predicate for an involution `τ` on `Fin N`: no two chords `(a, τ a)` and `(b, τ b)`
alternate as `a < b < τ a < τ b`. -/
@[expose] public def NonCrossing {N : ℕ} (τ : Fin N → Fin N) : Prop :=
  ∀ a b : Fin N, a.1 < b.1 → b.1 < (τ a).1 → (τ a).1 < (τ b).1 → False

/-- Cyclic symmetry of `NonCrossing`: for any four positions `a, b, c, d` with `τ a = c`, `τ b = d`,
if `a, b, c, d` appear in cyclic order (meaning they are distinct and some cyclic rotation satisfies
`x₁ < x₂ < x₃ < x₄`), we get a contradiction from `NonCrossing τ`. -/
private theorem nonCrossing_no_interleave {N : ℕ} {τ : Fin N → Fin N}
    (hinv : Function.Involutive τ) (hnc : NonCrossing τ) {a b : Fin N}
    (h1 : (a.1 < b.1 ∧ b.1 < (τ a).1 ∧ (τ a).1 < (τ b).1) ∨
          (b.1 < (τ a).1 ∧ (τ a).1 < (τ b).1 ∧ (τ b).1 < a.1) ∨
          ((τ a).1 < (τ b).1 ∧ (τ b).1 < a.1 ∧ a.1 < b.1) ∨
          ((τ b).1 < a.1 ∧ a.1 < b.1 ∧ b.1 < (τ a).1)) : False := by
  rcases h1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hnc a b h1 h2 h3
  · exact hnc b (τ a) h1 h2 (by rw [hinv a]; exact h3)
  · exact hnc (τ a) (τ b) h1 (by rw [hinv a]; exact h2) (by rw [hinv a, hinv b]; exact h3)
  · exact hnc (τ b) a h1 (by rw [hinv b]; exact h2) (by rw [hinv b]; exact h3)

/-- If `τ` is a non-crossing involution on `Fin N` with `p < q = τ p`, then `τ` maps
`I₁ = (p, q)` into `(p, q)` and `I₂ = [0, p) ∪ (q, N)` into `[0, p) ∪ (q, N)`. -/
private theorem nonCrossing_split_mem {N : ℕ} {τ : Fin N → Fin N}
    (hinv : Function.Involutive τ) (hnc : NonCrossing τ) {p q : Fin N}
    (hpq : τ p = q) (hlt : p.1 < q.1) (x : Fin N) :
    (p.1 < x.1 ∧ x.1 < q.1 → p.1 < (τ x).1 ∧ (τ x).1 < q.1) ∧
    ((x.1 < p.1 ∨ q.1 < x.1) → (τ x).1 < p.1 ∨ q.1 < (τ x).1) := by
  have hqp : τ q = p := by rw [← hpq, hinv p]
  constructor
  · rintro ⟨h1, h2⟩
    have hne1 : τ x ≠ p := fun h => by
      have hx : x = q := by rw [← hinv x, h, hpq]
      rw [hx] at h2; wr_omega
    have hne2 : τ x ≠ q := fun h => by
      have hx : x = p := by rw [← hinv x, h, hqp]
      rw [hx] at h1; wr_omega
    by_contra hbad
    have hcases : (τ x).1 < p.1 ∨ q.1 < (τ x).1 := by
      have : (τ x).1 ≠ p.1 := fun h => hne1 (Fin.ext h)
      have : (τ x).1 ≠ q.1 := fun h => hne2 (Fin.ext h)
      wr_omega
    rcases hcases with hl | hr
    · exact nonCrossing_no_interleave hinv hnc (a := p) (b := x) (Or.inr (Or.inr (Or.inr ⟨hl, h1, hpq ▸ h2⟩)))
    · exact nonCrossing_no_interleave hinv hnc (a := p) (b := x) (Or.inl ⟨h1, hpq ▸ h2, hpq ▸ hr⟩)
  · intro hx
    have hne1 : τ x ≠ p := fun h => by
      have hxq : x = q := by rw [← hinv x, h, hpq]
      rw [hxq] at hx; wr_omega
    have hne2 : τ x ≠ q := fun h => by
      have hxp : x = p := by rw [← hinv x, h, hqp]
      rw [hxp] at hx; wr_omega
    by_contra hbad
    have hmid : p.1 < (τ x).1 ∧ (τ x).1 < q.1 := by
      have : (τ x).1 ≠ p.1 := fun h => hne1 (Fin.ext h)
      have : (τ x).1 ≠ q.1 := fun h => hne2 (Fin.ext h)
      wr_omega
    rcases hx with hl | hr
    · exact nonCrossing_no_interleave hinv hnc (a := p) (b := τ x)
        (Or.inr (Or.inr (Or.inr ⟨by rw [hinv x]; exact hl, hmid.1, hpq ▸ hmid.2⟩)))
    · exact nonCrossing_no_interleave hinv hnc (a := p) (b := τ x)
        (Or.inl ⟨hmid.1, hpq ▸ hmid.2, by rw [hpq, hinv x]; exact hr⟩)

/-- Helper: cyclic shift on `Fin N` (`(s + j) % N`) preserves `NonCrossing` on any subset
mapped in order! Specifically, for `I₂ = [q+1 .. N-1] ++ [0 .. p]` with `e₂ j = (q + 1 + j) % N`:
if `j₁ < j₂ < j₃ < j₄ < N₂`, then `e₂ j₁, e₂ j₂, e₂ j₃, e₂ j₄` appear in cyclic order in `Fin N`! -/
private theorem cycShift_four_cyclic {N q N₂ : ℕ} (hN : 0 < N) (hN₂ : N₂ ≤ N)
    {j₁ j₂ j₃ j₄ : ℕ} (h1 : j₁ < j₂) (h2 : j₂ < j₃) (h3 : j₃ < j₄) (h4 : j₄ < N₂) :
    let f := fun j => (q + 1 + j) % N
    (f j₁ < f j₂ ∧ f j₂ < f j₃ ∧ f j₃ < f j₄) ∨
    (f j₂ < f j₃ ∧ f j₃ < f j₄ ∧ f j₄ < f j₁) ∨
    (f j₃ < f j₄ ∧ f j₄ < f j₁ ∧ f j₁ < f j₂) ∨
    (f j₄ < f j₁ ∧ f j₁ < f j₂ ∧ f j₂ < f j₃) := by
  dsimp only
  wr_set s := (q + 1) % N
  have hs : s < N := Nat.mod_lt _ hN
  have hmod : ∀ j < N₂, (q + 1 + j) % N = if s + j < N then s + j else s + j - N := by
    intro j hj
    have h1 : (q + 1 + j) % N = (s + j) % N := by
      rw [Nat.add_mod (q + 1) j, Nat.add_mod s j, Nat.mod_eq_of_lt hs]
    rw [h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : s + j < 2 * N := by wr_omega
      have hsub : (s + j) % N = (s + j - N) % N := by
        have := Nat.add_mod_right (s + j - N) N
        rw [Nat.sub_add_cancel (by wr_omega)] at this; exact this
      rw [hsub, Nat.mod_eq_of_lt (by wr_omega)]
  rw [hmod j₁ (by wr_omega), hmod j₂ (by wr_omega), hmod j₃ (by wr_omega), hmod j₄ h4]
  split_ifs <;> wr_omega

/-- Splitting a quotient of a relation `r` along a partition `α ≃ β ⊕ γ` when `r` does not cross
between `β` and `γ`. -/
private theorem card_quot_sum_partition {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    {r : α → α → Prop} {r₁ : β → β → Prop} {r₂ : γ → γ → Prop}
    (e : β ⊕ γ ≃ α)
    (h1 : ∀ b₁ b₂, r (e (Sum.inl b₁)) (e (Sum.inl b₂)) ↔ r₁ b₁ b₂)
    (h2 : ∀ c₁ c₂, r (e (Sum.inr c₁)) (e (Sum.inr c₂)) ↔ r₂ c₁ c₂)
    (h12 : ∀ b c, ¬ r (e (Sum.inl b)) (e (Sum.inr c)))
    (h21 : ∀ c b, ¬ r (e (Sum.inr c)) (e (Sum.inl b))) :
    Nat.card (Quot r) = Nat.card (Quot r₁) + Nat.card (Quot r₂) := by
  let cls : α → Quot r₁ ⊕ Quot r₂ := fun a =>
    match e.symm a with
    | Sum.inl b => Sum.inl (Quot.mk r₁ b)
    | Sum.inr c => Sum.inr (Quot.mk r₂ c)
  have hsurj : Function.Surjective cls := by
    rintro (q | q)
    · obtain ⟨b, rfl⟩ := Quot.exists_rep q
      exact ⟨e (Sum.inl b), by simp [cls]⟩
    · obtain ⟨c, rfl⟩ := Quot.exists_rep q
      exact ⟨e (Sum.inr c), by simp [cls]⟩
  have hinv : ∀ x y, r x y → cls x = cls y := by
    intro x y hxy
    have hxy' : r (e (e.symm x)) (e (e.symm y)) := by simpa using hxy
    dsimp only [cls]
    cases hx : e.symm x with
    | inl b₁ =>
      cases hy : e.symm y with
      | inl b₂ =>
        rw [hx, hy] at hxy'
        exact congrArg Sum.inl (Quot.sound ((h1 b₁ b₂).mp hxy'))
      | inr c₂ =>
        rw [hx, hy] at hxy'; exact absurd hxy' (h12 b₁ c₂)
    | inr c₁ =>
      cases hy : e.symm y with
      | inl b₂ =>
        rw [hx, hy] at hxy'; exact absurd hxy' (h21 c₁ b₂)
      | inr c₂ =>
        rw [hx, hy] at hxy'
        exact congrArg Sum.inr (Quot.sound ((h2 c₁ c₂).mp hxy'))
  have hconn : ∀ x y, cls x = cls y → Relation.EqvGen r x y := by
    intro x y hcl
    dsimp only [cls] at hcl
    cases hx : e.symm x with
    | inl b₁ =>
      cases hy : e.symm y with
      | inl b₂ =>
        rw [hx, hy] at hcl
        have hq : Quot.mk r₁ b₁ = Quot.mk r₁ b₂ := Sum.inl.inj hcl
        have hrel : Relation.EqvGen r₁ b₁ b₂ := Quot.eqvGen_exact hq
        have hmap := eqvGen_map (fun b => e (Sum.inl b)) (fun u v huv => (h1 u v).mpr huv) hrel
        have hx' : e (Sum.inl b₁) = x := by rw [← hx, Equiv.apply_symm_apply]
        have hy' : e (Sum.inl b₂) = y := by rw [← hy, Equiv.apply_symm_apply]
        rwa [hx', hy'] at hmap
      | inr c₂ => rw [hx, hy] at hcl; cases hcl
    | inr c₁ =>
      cases hy : e.symm y with
      | inl b₂ => rw [hx, hy] at hcl; cases hcl
      | inr c₂ =>
        rw [hx, hy] at hcl
        have hq : Quot.mk r₂ c₁ = Quot.mk r₂ c₂ := Sum.inr.inj hcl
        have hrel : Relation.EqvGen r₂ c₁ c₂ := Quot.eqvGen_exact hq
        have hmap := eqvGen_map (fun c => e (Sum.inr c)) (fun u v huv => (h2 u v).mpr huv) hrel
        have hx' : e (Sum.inr c₁) = x := by rw [← hx, Equiv.apply_symm_apply]
        have hy' : e (Sum.inr c₂) = y := by rw [← hy, Equiv.apply_symm_apply]
        rwa [hx', hy'] at hmap
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_sum_eq]

/-- **Non-crossing involution cycle-count theorem**: for `N > 0`, `σ(i) = (i + 1) % N`, and any
non-crossing involution `τ` on `Fin N` with `2 * k` non-fixed points, `σ ∘ τ` has `k + 1` orbits. -/
public theorem card_quot_succ_comp_invol :
    ∀ k : ℕ, ∀ {N : ℕ} (hN : 0 < N) (τ : Fin N → Fin N),
      Function.Involutive τ →
      NonCrossing τ →
      Nat.card { x : Fin N // τ x ≠ x } = 2 * k →
      Nat.card (Quot (fun x y : Fin N => y = cycSucc hN (τ x))) = k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro N hN τ hinv hnc hcard
    by_cases hk0 : k = 0
    · subst hk0
      -- `τ = id`: every two elements of `Fin N` are in the same `cycSucc`-orbit!
      have hfix : ∀ x : Fin N, τ x = x := by
        intro x; by_contra hne
        have hpos : 0 < Nat.card { z : Fin N // τ z ≠ z } :=
          Nat.card_pos_iff.mpr ⟨⟨x, hne⟩, inferInstance⟩
        wr_omega
      let cls : Fin N → Fin 1 := fun _ => ⟨0, by wr_omega⟩
      have hsurj : Function.Surjective cls := fun y =>
        ⟨⟨0, hN⟩, Fin.ext (by have := y.2; wr_omega)⟩
      have hstep_n : ∀ (m : ℕ) (x : Fin N),
          Relation.EqvGen (fun a b : Fin N => b = cycSucc hN (τ a)) x
            ⟨(x.1 + m) % N, Nat.mod_lt _ hN⟩ := by
        intro m
        induction m with
        | zero =>
          intro x
          have hx : (⟨(x.1 + 0) % N, Nat.mod_lt _ hN⟩ : Fin N) = x :=
            Fin.ext (by simp [Nat.mod_eq_of_lt x.2])
          rw [hx]; exact Relation.EqvGen.refl _
        | succ m ihm =>
          intro x
          have h1 := ihm x
          have h2 : (⟨(x.1 + (m + 1)) % N, Nat.mod_lt _ hN⟩ : Fin N) =
              cycSucc hN (τ ⟨(x.1 + m) % N, Nat.mod_lt _ hN⟩) := by
            rw [hfix]
            apply Fin.ext; dsimp only [cycSucc]
            rw [Nat.mod_add_mod, Nat.add_assoc]
          exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ h2)
      have hconn : ∀ x y : Fin N, cls x = cls y →
          Relation.EqvGen (fun a b : Fin N => b = cycSucc hN (τ a)) x y := by
        intro x y _
        have hx0 := hstep_n x.1 ⟨0, hN⟩
        have hy0 := hstep_n y.1 ⟨0, hN⟩
        have hx : (⟨(0 + x.1) % N, Nat.mod_lt _ hN⟩ : Fin N) = x :=
          Fin.ext (by simp [Nat.mod_eq_of_lt x.2])
        have hy : (⟨(0 + y.1) % N, Nat.mod_lt _ hN⟩ : Fin N) = y :=
          Fin.ext (by simp [Nat.mod_eq_of_lt y.2])
        rw [hx] at hx0; rw [hy] at hy0
        exact Relation.EqvGen.trans _ ⟨0, hN⟩ _ hx0.symm hy0
      exact card_quot_fin_eq cls hsurj (fun _ _ _ => rfl) hconn
    · -- `k ≥ 1`: pick a chord `(p, q)` with `p < q = τ p`, split into `I₁ = (p, q]` and `I₂ = (q, p]`.
      have hnonempty : Nonempty { x : Fin N // τ x ≠ x } := by
        by_contra hne
        have h0 : Nat.card { x : Fin N // τ x ≠ x } = 0 := by
          have : IsEmpty { x : Fin N // τ x ≠ x } := not_nonempty_iff.mp hne
          exact Nat.card_eq_zero.mpr (Or.inl this)
        wr_omega
      obtain ⟨x₀, hx₀⟩ := hnonempty
      obtain ⟨p, q, hpq, hlt⟩ : ∃ p q : Fin N, τ p = q ∧ p.1 < q.1 := by
        by_cases h : x₀.1 < (τ x₀).1
        · exact ⟨x₀, τ x₀, rfl, h⟩
        · have hne : x₀.1 ≠ (τ x₀).1 := fun heq => hx₀ (Fin.ext heq.symm)
          exact ⟨τ x₀, x₀, hinv x₀, by wr_omega⟩
      have hqp : τ q = p := by rw [← hpq, hinv p]
      wr_set N₁ : ℕ := q.1 - p.1
      wr_set N₂ : ℕ := N - N₁
      have hN₁ : 0 < N₁ := by wr_omega
      have hN₂ : 0 < N₂ := by have := q.2; wr_omega
      have hsumN : N₁ + N₂ = N := by have := q.2; wr_omega
      -- Bijection `e : Fin N₁ ⊕ Fin N₂ ≃ Fin N`:
      -- `inl j ↦ p + 1 + j` (`∈ (p, q]`), `inr j ↦ (q + 1 + j) % N` (`∈ [0, p] ∪ (q, N)`).
      let toF : Fin N₁ ⊕ Fin N₂ → Fin N
        | Sum.inl j => ⟨p.1 + 1 + j.1, by have := j.2; have := q.2; wr_omega⟩
        | Sum.inr j => ⟨(q.1 + 1 + j.1) % N, Nat.mod_lt _ hN⟩
      let fromF : Fin N → Fin N₁ ⊕ Fin N₂ := fun x =>
        if h1 : p.1 < x.1 ∧ x.1 ≤ q.1 then
          Sum.inl ⟨x.1 - (p.1 + 1), by wr_omega⟩
        else if h2 : q.1 < x.1 then
          Sum.inr ⟨x.1 - (q.1 + 1), by have := x.2; wr_omega⟩
        else
          Sum.inr ⟨N - (q.1 + 1) + x.1, by have := q.2; wr_omega⟩
      have htoF_fromF : ∀ x : Fin N, toF (fromF x) = x := by
        intro x; dsimp only [fromF]
        split_ifs with h1 h2
        · apply Fin.ext; dsimp only [toF]; wr_omega
        · apply Fin.ext; dsimp only [toF]
          have hadd : q.1 + 1 + (x.1 - (q.1 + 1)) = x.1 := by wr_omega
          rw [hadd, Nat.mod_eq_of_lt x.2]
        · apply Fin.ext; dsimp only [toF]
          have hadd : q.1 + 1 + (N - (q.1 + 1) + x.1) = N + x.1 := by have := q.2; wr_omega
          rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt x.2]
      have hfromF_toF : ∀ s : Fin N₁ ⊕ Fin N₂, fromF (toF s) = s := by
        rintro (j | j)
        · dsimp only [toF, fromF]
          have h1 : p.1 < p.1 + 1 + j.1 ∧ p.1 + 1 + j.1 ≤ q.1 := by have := j.2; wr_omega
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          congr 1; apply Fin.ext; dsimp only; wr_omega
        · dsimp only [toF, fromF]
          by_cases hltN : q.1 + 1 + j.1 < N
          · have hmod : (q.1 + 1 + j.1) % N = q.1 + 1 + j.1 := Nat.mod_eq_of_lt hltN
            have h1 : ¬ (p.1 < (q.1 + 1 + j.1) % N ∧ (q.1 + 1 + j.1) % N ≤ q.1) := by wr_omega
            have h2 : q.1 < (q.1 + 1 + j.1) % N := by wr_omega
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
            congr 1; apply Fin.ext; dsimp only; wr_omega
          · have hmod : (q.1 + 1 + j.1) % N = q.1 + 1 + j.1 - N := by
              have hlt2 : q.1 + 1 + j.1 - N < N := by have := j.2; have := q.2; wr_omega
              have := Nat.add_mod_right (q.1 + 1 + j.1 - N) N
              rw [Nat.sub_add_cancel (by wr_omega)] at this
              rw [this, Nat.mod_eq_of_lt hlt2]
            have h1 : ¬ (p.1 < (q.1 + 1 + j.1) % N ∧ (q.1 + 1 + j.1) % N ≤ q.1) := by
              have := j.2; wr_omega
            have h2 : ¬ (q.1 < (q.1 + 1 + j.1) % N) := by have := j.2; wr_omega
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
            congr 1; apply Fin.ext; dsimp only; have := q.2; wr_omega
      let e : Fin N₁ ⊕ Fin N₂ ≃ Fin N := ⟨toF, fromF, hfromF_toF, htoF_fromF⟩
      -- Special endpoints: `j_q = ⟨N₁ - 1, _⟩` maps to `q`, `j_p = ⟨N₂ - 1, _⟩` maps to `p`.
      have he_jq : e (Sum.inl ⟨N₁ - 1, by wr_omega⟩) = q := Fin.ext (by dsimp [e, toF]; wr_omega)
      have he_jp : e (Sum.inr ⟨N₂ - 1, by wr_omega⟩) = p := by
        apply Fin.ext
        change (q.1 + 1 + (N₂ - 1)) % N = p.1
        have hadd : q.1 + 1 + (N₂ - 1) = N + p.1 := by have := q.2; wr_omega
        rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt p.2]
      -- Restricted involutions `τ₁` on `Fin N₁` (fixing `j_q`) and `τ₂` on `Fin N₂` (fixing `j_p`).
      let τ₁ : Fin N₁ → Fin N₁ := fun j =>
        if j.1 = N₁ - 1 then j
        else match e.symm (τ (e (Sum.inl j))) with
          | Sum.inl j' => j'
          | Sum.inr _ => j
      let τ₂ : Fin N₂ → Fin N₂ := fun j =>
        if j.1 = N₂ - 1 then j
        else match e.symm (τ (e (Sum.inr j))) with
          | Sum.inr j' => j'
          | Sum.inl _ => j
      have hτ₁_spec : ∀ j : Fin N₁, j.1 ≠ N₁ - 1 →
          e (Sum.inl (τ₁ j)) = τ (e (Sum.inl j)) ∧ (τ₁ j).1 ≠ N₁ - 1 := by
        intro j hne
        have hmem := (nonCrossing_split_mem hinv hnc hpq hlt (e (Sum.inl j))).1
          ⟨by dsimp [e, toF]; wr_omega, by dsimp [e, toF]; have := j.2; wr_omega⟩
        have hsym : ∃ j' : Fin N₁, e.symm (τ (e (Sum.inl j))) = Sum.inl j' ∧ j'.1 ≠ N₁ - 1 := by
          refine ⟨⟨(τ (e (Sum.inl j))).1 - (p.1 + 1), by dsimp only [N₁]; have := hmem.1; have := hmem.2; wr_omega⟩, ?_,
            by dsimp only [N₁]; have := hmem.1; have := hmem.2; wr_omega⟩
          change fromF (τ (e (Sum.inl j))) = _
          dsimp only [fromF]
          rw [dite_eq_left_of_eq_true (eq_true ⟨hmem.1, le_of_lt hmem.2⟩)]
        obtain ⟨j', hj', hj'_ne⟩ := hsym
        have hτj : τ₁ j = j' := by simp [τ₁, hne, hj']
        rw [hτj]
        refine ⟨?_, hj'_ne⟩
        have := congrArg e hj'
        simpa using this.symm
      have hτ₂_spec : ∀ j : Fin N₂, j.1 ≠ N₂ - 1 →
          e (Sum.inr (τ₂ j)) = τ (e (Sum.inr j)) ∧ (τ₂ j).1 ≠ N₂ - 1 := by
        intro j hne
        have hlt_or_gt : (e (Sum.inr j)).1 < p.1 ∨ q.1 < (e (Sum.inr j)).1 := by
          change (q.1 + 1 + j.1) % N < p.1 ∨ q.1 < (q.1 + 1 + j.1) % N
          by_cases h : q.1 + 1 + j.1 < N
          · right; rw [Nat.mod_eq_of_lt h]; wr_omega
          · left
            have hmod : (q.1 + 1 + j.1) % N = q.1 + 1 + j.1 - N := by
              have hlt2 : q.1 + 1 + j.1 - N < N := by have := j.2; have := q.2; wr_omega
              have := Nat.add_mod_right (q.1 + 1 + j.1 - N) N
              rw [Nat.sub_add_cancel (by wr_omega)] at this
              rw [this, Nat.mod_eq_of_lt hlt2]
            rw [hmod]; have := j.2; wr_omega
        have hmem := (nonCrossing_split_mem hinv hnc hpq hlt (e (Sum.inr j))).2 hlt_or_gt
        have hsym : ∃ j' : Fin N₂, e.symm (τ (e (Sum.inr j))) = Sum.inr j' ∧ j'.1 ≠ N₂ - 1 := by
          change ∃ j' : Fin N₂, fromF (τ (e (Sum.inr j))) = Sum.inr j' ∧ j'.1 ≠ N₂ - 1
          dsimp only [fromF]
          have h1 : ¬ (p.1 < (τ (e (Sum.inr j))).1 ∧ (τ (e (Sum.inr j))).1 ≤ q.1) := by wr_omega
          rw [dite_eq_right_of_eq_false (eq_false h1)]
          by_cases h2 : q.1 < (τ (e (Sum.inr j))).1
          · rw [dite_eq_left_of_eq_true (eq_true h2)]
            exact ⟨_, rfl, by dsimp only [N₂, N₁]; have := (τ (e (Sum.inr j))).2; wr_omega⟩
          · rw [dite_eq_right_of_eq_false (eq_false h2)]
            exact ⟨_, rfl, by dsimp only [N₂, N₁]; have := q.2; wr_omega⟩
        obtain ⟨j', hj', hj'_ne⟩ := hsym
        have hτj : τ₂ j = j' := by simp [τ₂, hne, hj']
        rw [hτj]
        refine ⟨?_, hj'_ne⟩
        have := congrArg e hj'
        simpa using this.symm
      -- Verify `τ₁`, `τ₂` are involutive and non-crossing!
      have hinv₁ : Function.Involutive τ₁ := by
        intro j
        by_cases h : j.1 = N₁ - 1
        · simp [τ₁, h]
        · obtain ⟨h1, hne1⟩ := hτ₁_spec j h
          obtain ⟨h2, _⟩ := hτ₁_spec (τ₁ j) hne1
          rw [h1, hinv] at h2
          exact Sum.inl.inj (e.injective h2)
      have hinv₂ : Function.Involutive τ₂ := by
        intro j
        by_cases h : j.1 = N₂ - 1
        · simp [τ₂, h]
        · obtain ⟨h1, hne1⟩ := hτ₂_spec j h
          obtain ⟨h2, _⟩ := hτ₂_spec (τ₂ j) hne1
          rw [h1, hinv] at h2
          exact Sum.inr.inj (e.injective h2)
      have hnc₁ : NonCrossing τ₁ := by
        intro a b h1 h2 h3
        have hne_a : a.1 ≠ N₁ - 1 := by wr_omega
        have hne_b : b.1 ≠ N₁ - 1 := by have := (τ₁ b).2; wr_omega
        obtain ⟨ha, _⟩ := hτ₁_spec a hne_a
        obtain ⟨hb, _⟩ := hτ₁_spec b hne_b
        have ha_val : (τ (e (Sum.inl a))).1 = p.1 + 1 + (τ₁ a).1 := by rw [← ha]; rfl
        have hb_val : (τ (e (Sum.inl b))).1 = p.1 + 1 + (τ₁ b).1 := by rw [← hb]; rfl
        exact hnc (e (Sum.inl a)) (e (Sum.inl b))
          (by dsimp [e, toF]; wr_omega) (by rw [ha_val]; dsimp [e, toF]; wr_omega) (by rw [ha_val, hb_val]; wr_omega)
      have hnc₂ : NonCrossing τ₂ := by
        intro a b h1 h2 h3
        have hne_a : a.1 ≠ N₂ - 1 := by wr_omega
        have hne_b : b.1 ≠ N₂ - 1 := by have := (τ₂ b).2; wr_omega
        obtain ⟨ha, _⟩ := hτ₂_spec a hne_a
        obtain ⟨hb, _⟩ := hτ₂_spec b hne_b
        have hcyc := cycShift_four_cyclic (N := N) (q := q.1) (N₂ := N₂) hN (by wr_omega) h1 h2 h3 (τ₂ b).2
        have hfa : (q.1 + 1 + a.1) % N = (e (Sum.inr a)).1 := rfl
        have hfb : (q.1 + 1 + b.1) % N = (e (Sum.inr b)).1 := rfl
        have hfta : (q.1 + 1 + (τ₂ a).1) % N = (τ (e (Sum.inr a))).1 := by rw [← ha]; rfl
        have hftb : (q.1 + 1 + (τ₂ b).1) % N = (τ (e (Sum.inr b))).1 := by rw [← hb]; rfl
        dsimp only at hcyc
        rw [hfa, hfb, hfta, hftb] at hcyc
        exact nonCrossing_no_interleave hinv hnc hcyc
      -- Verify `cycSucc hN (τ (e (inl j))) = e (inl (cycSucc hN₁ (τ₁ j)))` and same for `inr`!
      have hstep₁ : ∀ j : Fin N₁, cycSucc hN (τ (e (Sum.inl j))) = e (Sum.inl (cycSucc hN₁ (τ₁ j))) := by
        intro j
        by_cases h : j.1 = N₁ - 1
        · have hj : j = ⟨N₁ - 1, by wr_omega⟩ := Fin.ext h
          rw [hj, he_jq, hqp]
          have hτj : τ₁ ⟨N₁ - 1, by wr_omega⟩ = ⟨N₁ - 1, by wr_omega⟩ := by simp [τ₁]
          rw [hτj]
          apply Fin.ext
          change (p.1 + 1) % N = p.1 + 1 + (N₁ - 1 + 1) % N₁
          rw [show (N₁ - 1 + 1) % N₁ = 0 by rw [Nat.sub_add_cancel hN₁, Nat.mod_self]]
          rw [Nat.mod_eq_of_lt (by have := q.2; wr_omega)]
        · obtain ⟨h1, hne1⟩ := hτ₁_spec j h
          rw [← h1]
          apply Fin.ext
          change (p.1 + 1 + (τ₁ j).1 + 1) % N = p.1 + 1 + ((τ₁ j).1 + 1) % N₁
          have hlt1 : (τ₁ j).1 + 1 < N₁ := by have := (τ₁ j).2; wr_omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by have := q.2; wr_omega)]
          wr_omega
      have hstep₂ : ∀ j : Fin N₂, cycSucc hN (τ (e (Sum.inr j))) = e (Sum.inr (cycSucc hN₂ (τ₂ j))) := by
        intro j
        by_cases h : j.1 = N₂ - 1
        · have hj : j = ⟨N₂ - 1, by wr_omega⟩ := Fin.ext h
          rw [hj, he_jp, hpq]
          have hτj : τ₂ ⟨N₂ - 1, by wr_omega⟩ = ⟨N₂ - 1, by wr_omega⟩ := by simp [τ₂]
          rw [hτj]
          apply Fin.ext
          change (q.1 + 1) % N = (q.1 + 1 + (N₂ - 1 + 1) % N₂) % N
          rw [show (N₂ - 1 + 1) % N₂ = 0 by rw [Nat.sub_add_cancel hN₂, Nat.mod_self]]
        · obtain ⟨h1, hne1⟩ := hτ₂_spec j h
          rw [← h1]
          apply Fin.ext
          change ((q.1 + 1 + (τ₂ j).1) % N + 1) % N = (q.1 + 1 + ((τ₂ j).1 + 1) % N₂) % N
          have hlt2 : (τ₂ j).1 + 1 < N₂ := by have := (τ₂ j).2; wr_omega
          rw [Nat.mod_eq_of_lt hlt2, Nat.mod_add_mod, Nat.add_assoc]
      -- Count non-fixed points: `card {τ₁ ≠ id} + card {τ₂ ≠ id} + 2 = 2 * k`!
      have heven : ∀ {M : ℕ} (f : Fin M → Fin M), Function.Involutive f →
          ∃ m, Nat.card { x : Fin M // f x ≠ x } = 2 * m := by
        intro M f hfi
        classical
        let S : Finset (Fin M) := Finset.univ.filter fun x => f x ≠ x
        have hS_eq : Nat.card { x : Fin M // f x ≠ x } = S.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [hS_eq]
        -- Partition `S` into `{x ∈ S | x < f x}` and `{x ∈ S | f x < x}` via `f`!
        let Slt := S.filter fun x => x.1 < (f x).1
        let Sgt := S.filter fun x => (f x).1 < x.1
        have hunion : S = Slt ∪ Sgt := by
          ext x; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, S, Finset.mem_univ, true_and]
          constructor
          · intro hne
            have : x.1 ≠ (f x).1 := fun h => hne (Fin.ext h.symm)
            rcases Nat.lt_or_gt_of_ne this with h | h
            · exact Or.inl ⟨hne, h⟩
            · exact Or.inr ⟨hne, h⟩
          · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
        have hdisj : Disjoint Slt Sgt := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; wr_omega
        have hbij : Slt.card = Sgt.card := by
          refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
          · intro x hx
            simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨fun h => hx.1 (by rw [hfi x] at h; exact h.symm), by rw [hfi x]; exact hx.2⟩
          · intro a _ b _ hab; exact hfi.injective hab
          · intro y hy
            simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨f y, ⟨⟨fun h => hy.1 (by rw [hfi y] at h; exact h.symm), by rw [hfi y]; exact hy.2⟩, hfi y⟩⟩
        exact ⟨Slt.card, by rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]; wr_omega⟩
      obtain ⟨k₁, hk₁⟩ := heven τ₁ hinv₁
      obtain ⟨k₂, hk₂⟩ := heven τ₂ hinv₂
      have hcard_split : Nat.card { x : Fin N // τ x ≠ x } =
          Nat.card { j : Fin N₁ // τ₁ j ≠ j } + Nat.card { j : Fin N₂ // τ₂ j ≠ j } + 2 := by
        let g : ({ j : Fin N₁ // τ₁ j ≠ j } ⊕ { j : Fin N₂ // τ₂ j ≠ j }) ⊕ Fin 2 →
            { x : Fin N // τ x ≠ x }
          | Sum.inl (Sum.inl ⟨j, hj⟩) =>
            ⟨e (Sum.inl j), by
              have hne : j.1 ≠ N₁ - 1 := fun h => hj (by simp [τ₁, h])
              have h1 := (hτ₁_spec j hne).1
              intro heq; rw [heq] at h1; exact hj (Sum.inl.inj (e.injective h1))⟩
          | Sum.inl (Sum.inr ⟨j, hj⟩) =>
            ⟨e (Sum.inr j), by
              have hne : j.1 ≠ N₂ - 1 := fun h => hj (by simp [τ₂, h])
              have h1 := (hτ₂_spec j hne).1
              intro heq; rw [heq] at h1; exact hj (Sum.inr.inj (e.injective h1))⟩
          | Sum.inr ⟨0, _⟩ => ⟨q, fun h => by rw [hqp] at h; exact absurd (congrArg Fin.val h) (by wr_omega)⟩
          | Sum.inr ⟨_, _⟩ => ⟨p, fun h => by rw [hpq] at h; exact absurd (congrArg Fin.val h) (by wr_omega)⟩
        have hbij : Function.Bijective g := by
          refine ⟨?_, ?_⟩
          · intro a b hab
            have hval : (g a).1 = (g b).1 := congrArg Subtype.val hab
            rcases a with (⟨j₁, hj₁⟩ | ⟨j₁, hj₁⟩) | i₁ <;>
              rcases b with (⟨j₂, hj₂⟩ | ⟨j₂, hj₂⟩) | i₂
            · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Sum.inl.inj (e.injective hval)))
            · exfalso; exact nomatch (e.injective hval)
            · exfalso; fin_cases i₂
              · change e (Sum.inl j₁) = q at hval
                rw [← he_jq] at hval
                have := Sum.inl.inj (e.injective hval)
                exact hj₁ (by simp [τ₁, congrArg Fin.val this])
              · change e (Sum.inl j₁) = p at hval
                rw [← he_jp] at hval; exact nomatch (e.injective hval)
            · exfalso; exact nomatch (e.injective hval)
            · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Sum.inr.inj (e.injective hval)))
            · exfalso; fin_cases i₂
              · change e (Sum.inr j₁) = q at hval
                rw [← he_jq] at hval; exact nomatch (e.injective hval)
              · change e (Sum.inr j₁) = p at hval
                rw [← he_jp] at hval
                have := Sum.inr.inj (e.injective hval)
                exact hj₁ (by simp [τ₂, congrArg Fin.val this])
            · exfalso; fin_cases i₁
              · change q = e (Sum.inl j₂) at hval
                rw [← he_jq] at hval
                have := Sum.inl.inj (e.injective hval.symm)
                exact hj₂ (by simp [τ₁, congrArg Fin.val this])
              · change p = e (Sum.inl j₂) at hval
                rw [← he_jp] at hval; exact nomatch (e.injective hval)
            · exfalso; fin_cases i₁
              · change q = e (Sum.inr j₂) at hval
                rw [← he_jq] at hval; exact nomatch (e.injective hval)
              · change p = e (Sum.inr j₂) at hval
                rw [← he_jp] at hval
                have := Sum.inr.inj (e.injective hval.symm)
                exact hj₂ (by simp [τ₂, congrArg Fin.val this])
            · fin_cases i₁ <;> fin_cases i₂
              · rfl
              · change q = p at hval; exact absurd (congrArg Fin.val hval) (by wr_omega)
              · change p = q at hval; exact absurd (congrArg Fin.val hval) (by wr_omega)
              · rfl
          · rintro ⟨x, hx⟩
            cases hs : e.symm x with
            | inl j =>
              have hx_eq : e (Sum.inl j) = x := by rw [← hs, Equiv.apply_symm_apply]
              by_cases hj : j.1 = N₁ - 1
              · refine ⟨Sum.inr ⟨0, by wr_omega⟩, Subtype.ext ?_⟩
                change q = x
                rw [← hx_eq, ← he_jq]; congr 2; exact Fin.ext hj.symm
              · refine ⟨Sum.inl (Sum.inl ⟨j, fun h => ?_⟩), Subtype.ext (by simpa [g] using hx_eq)⟩
                have h1 := (hτ₁_spec j hj).1; rw [h, hx_eq] at h1; exact hx h1.symm
            | inr j =>
              have hx_eq : e (Sum.inr j) = x := by rw [← hs, Equiv.apply_symm_apply]
              by_cases hj : j.1 = N₂ - 1
              · refine ⟨Sum.inr ⟨1, by wr_omega⟩, Subtype.ext ?_⟩
                change p = x
                rw [← hx_eq, ← he_jp]; congr 2; exact Fin.ext hj.symm
              · refine ⟨Sum.inl (Sum.inr ⟨j, fun h => ?_⟩), Subtype.ext (by simpa [g] using hx_eq)⟩
                have h1 := (hτ₂_spec j hj).1; rw [h, hx_eq] at h1; exact hx h1.symm
        rw [← Nat.card_congr (Equiv.ofBijective g hbij), card_sum_eq, card_sum_eq, Nat.card_fin]
      have hksum : k₁ + k₂ + 1 = k := by wr_omega
      -- Split the quotient of `cycSucc hN ∘ τ` along `e` and apply the IH!
      have hpart := card_quot_sum_partition
        (r := fun x y : Fin N => y = cycSucc hN (τ x))
        (r₁ := fun x y : Fin N₁ => y = cycSucc hN₁ (τ₁ x))
        (r₂ := fun x y : Fin N₂ => y = cycSucc hN₂ (τ₂ x))
        e
        (fun b₁ b₂ => by rw [hstep₁]; simp)
        (fun c₁ c₂ => by rw [hstep₂]; simp)
        (fun b c h => by rw [hstep₁] at h; exact nomatch (e.injective h))
        (fun c b h => by rw [hstep₂] at h; exact nomatch (e.injective h))
      rw [hpart, ih k₁ (by wr_omega) hN₁ τ₁ hinv₁ hnc₁ hk₁, ih k₂ (by wr_omega) hN₂ τ₂ hinv₂ hnc₂ hk₂]
      wr_omega

end NonCrossing

/-! ## 2. Sphere embedding from an augmented Euler tour on a valid `RotationSystem` -/

section EulerBridge

/-- Auxiliary dart equivalence `Fin m' × Bool ≃ Fin (2 * m')`. -/
private def dartEquiv (m' : ℕ) : Fin m' × Bool ≃ Fin (2 * m') where
  toFun p := ⟨2 * p.1.1 + p.2.toNat, by
    have := p.1.2; cases p.2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> wr_omega⟩
  invFun d := (⟨d.1 / 2, by wr_omega⟩, d.1 % 2 == 1)
  left_inv := fun ⟨⟨e, he⟩, b⟩ => by
    cases b
    · apply Prod.ext
      · apply Fin.ext; dsimp; wr_omega
      · dsimp; simp
    · apply Prod.ext
      · apply Fin.ext; dsimp; wr_omega
      · dsimp; have : (2 * e + 1) % 2 = 1 := by wr_omega
        simp [this]
  right_inv := fun ⟨d, hd⟩ => by
    apply Fin.ext; dsimp only
    by_cases h : d % 2 = 1
    · simp only [h, beq_self_eq_true, Bool.toNat_true]; wr_omega
    · have h0 : d % 2 = 0 := by wr_omega
      simp [h0]; wr_omega

private theorem dartEquiv_twin (m' : ℕ) (p : Fin m' × Bool) :
    (dartEquiv m' (p.1, !p.2)).1 = twin (dartEquiv m' p).1 := by
  rcases p with ⟨⟨e, he⟩, b⟩
  cases b <;> simp [dartEquiv, twin]

/-- For any `d ∈ l`, `l.idxOf? d = some i` for some `i < l.length` with `l[i] = d`. -/
private theorem idxOf?_some_of_mem {l : List ℕ} {d : ℕ} (hmem : d ∈ l) :
    ∃ i, ∃ hi : i < l.length, l.idxOf? d = some i ∧ l[i]'hi = d := by
  have hne : l.idxOf? d ≠ none := by
    intro h
    have := List.idxOf?_eq_none_iff.mp h
    exact this hmem
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  have hspec := List.idxOf?_eq_some_iff.mp hi
  exact ⟨i, hspec.1, hi, hspec.2.1⟩

/-- Convert a valid `RotationSystem` `R` to a positive `SignedRotation` (`sign := fun _ => true`). -/
private noncomputable def toSignedRotation (R : RotationSystem) (hV : R.IsValid) : SignedRotation where
  n := R.n'
  m := R.m'
  vert p := ⟨R.origin (2 * p.1.1 + p.2.toNat), by
    have hd_lt : 2 * p.1.1 + p.2.toNat < 2 * R.m' := by
      have := p.1.2; cases p.2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> wr_omega
    have hmem_fl : 2 * p.1.1 + p.2.toNat ∈ R.rot.flatten :=
      hV.2.2.2.2.2.2.2.symm.subset (List.mem_range.mpr hd_lt)
    obtain ⟨l, hl, hd_l⟩ := List.mem_flatten.mp hmem_fl
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hl
    have hu' : u < R.n' := by rw [← hV.2.2.2.1]; exact hu
    have hget : R.rot.getD u [] = R.rot[u]'hu := List.getD_eq_getElem _ _ hu
    have horig := (hV.2.2.2.2.2.2.1 u hu' _ (hget.symm ▸ hd_l)).2
    wr_omega⟩
  rot :=
    let nextFin : Fin (2 * R.m') → Fin (2 * R.m') := fun d =>
      ⟨R.nextDart d.1, by
        have hmem_fl : d.1 ∈ R.rot.flatten := hV.2.2.2.2.2.2.2.symm.subset (List.mem_range.mpr d.2)
        obtain ⟨l, hl, hd_l⟩ := List.mem_flatten.mp hmem_fl
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hl
        have hu' : u < R.n' := by rw [← hV.2.2.2.1]; exact hu
        have hget : R.rot.getD u [] = R.rot[u]'hu := List.getD_eq_getElem _ _ hu
        have horig : R.origin d.1 = u := (hV.2.2.2.2.2.2.1 u hu' _ (hget.symm ▸ hd_l)).2
        dsimp only [RotationSystem.nextDart, nextInList]
        rw [horig]
        have hmem_u : d.1 ∈ R.rot.getD u [] := hget.symm ▸ hd_l
        obtain ⟨i, _, hi, _⟩ := idxOf?_some_of_mem hmem_u
        rw [hi]; dsimp only
        have hlen_pos : 0 < (R.rot.getD u []).length := hV.2.2.2.2.2.1 u hu'
        have hmod_lt : (i + 1) % (R.rot.getD u []).length < (R.rot.getD u []).length :=
          Nat.mod_lt _ hlen_pos
        rw [List.getD_eq_getElem _ _ hmod_lt]
        exact (hV.2.2.2.2.2.2.1 u hu' _ (List.getElem_mem hmod_lt)).1⟩
    have hbij : Function.Bijective nextFin := by
      refine (Finite.injective_iff_bijective).mp ?_
      intro d₁ d₂ hEq
      have hnd_fl : R.rot.flatten.Nodup := hV.2.2.2.2.2.2.2.nodup_iff.mpr List.nodup_range
      have hmem_orig : ∀ d : Fin (2 * R.m'),
          R.origin d.1 < R.n' ∧ d.1 ∈ R.rot.getD (R.origin d.1) [] ∧
          (R.rot.getD (R.origin d.1) []).Nodup := by
        intro d
        have hmem_fl : d.1 ∈ R.rot.flatten := hV.2.2.2.2.2.2.2.symm.subset (List.mem_range.mpr d.2)
        obtain ⟨l, hl, hd_l⟩ := List.mem_flatten.mp hmem_fl
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hl
        have hu' : u < R.n' := by rw [← hV.2.2.2.1]; exact hu
        have hget : R.rot.getD u [] = R.rot[u]'hu := List.getD_eq_getElem _ _ hu
        have horig : R.origin d.1 = u := (hV.2.2.2.2.2.2.1 u hu' _ (hget.symm ▸ hd_l)).2
        rw [horig]
        refine ⟨hu', hget.symm ▸ hd_l, ?_⟩
        rw [hget]
        exact (List.nodup_flatten.mp hnd_fl).1 _ (List.getElem_mem hu)
      have hnext_orig : ∀ d : Fin (2 * R.m'), R.origin (nextFin d).1 = R.origin d.1 := by
        intro d
        obtain ⟨hu', hmem, _⟩ := hmem_orig d
        dsimp only [nextFin, RotationSystem.nextDart, nextInList]
        obtain ⟨i, _, hi, _⟩ := idxOf?_some_of_mem hmem
        rw [hi]; dsimp only
        have hpos : 0 < (R.rot.getD (R.origin d.1) []).length := hV.2.2.2.2.2.1 _ hu'
        have hml : (i + 1) % (R.rot.getD (R.origin d.1) []).length < (R.rot.getD (R.origin d.1) []).length :=
          Nat.mod_lt _ hpos
        rw [List.getD_eq_getElem _ _ hml]
        exact (hV.2.2.2.2.2.2.1 _ hu' _ (List.getElem_mem hml)).2
      have horig_eq : R.origin d₁.1 = R.origin d₂.1 := by
        rw [← hnext_orig d₁, hEq, hnext_orig d₂]
      obtain ⟨hu', hmem1, hnd_u⟩ := hmem_orig d₁
      have hmem2 : d₂.1 ∈ R.rot.getD (R.origin d₁.1) [] := horig_eq ▸ (hmem_orig d₂).2.1
      wr_set l := R.rot.getD (R.origin d₁.1) []
      obtain ⟨i₁, hi₁_lt, hi₁, hget1⟩ := idxOf?_some_of_mem hmem1
      obtain ⟨i₂, hi₂_lt, hi₂, hget2⟩ := idxOf?_some_of_mem hmem2
      have hval : (nextFin d₁).1 = (nextFin d₂).1 := congrArg Fin.val hEq
      dsimp only [nextFin, RotationSystem.nextDart, nextInList] at hval
      rw [← horig_eq] at hval
      change (match l.idxOf? d₁.1 with | some i => l.getD ((i + 1) % l.length) d₁.1 | none => d₁.1) =
        (match l.idxOf? d₂.1 with | some i => l.getD ((i + 1) % l.length) d₂.1 | none => d₂.1) at hval
      rw [hi₁, hi₂] at hval
      dsimp only at hval
      have hpos : 0 < l.length := hV.2.2.2.2.2.1 _ hu'
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)] at hval
      have hmod_eq : (i₁ + 1) % l.length = (i₂ + 1) % l.length :=
        (List.Nodup.getElem_inj_iff hnd_u).mp hval
      have hi_eq : i₁ = i₂ := by
        by_cases h1 : i₁ + 1 < l.length <;> by_cases h2 : i₂ + 1 < l.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; wr_omega
        · have : i₂ + 1 = l.length := by wr_omega
          rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hmod_eq; wr_omega
        · have : i₁ + 1 = l.length := by wr_omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod_eq; wr_omega
        · wr_omega
      apply Fin.ext
      rw [← hget1, ← hget2]; congr 1
    ((dartEquiv R.m').trans (Equiv.ofBijective nextFin hbij)).trans (dartEquiv R.m').symm
  sign := fun _ => true

/-- Cyclic successor `nextInList l` on a `Nodup` list `l` traverses every element of `l` transitively. -/
private theorem nextInList_iterate_getElem {l : List ℕ} (hnd : l.Nodup) (hpos : 0 < l.length) :
    ∀ k (i : ℕ) (hi : i < l.length),
      (nextInList l)^[k] (l[i]'hi) = l[(i + k) % l.length]'(Nat.mod_lt _ hpos) := by
  intro k
  induction k with
  | zero =>
    intro i hi; simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply', ih i hi]
    wr_set j := (i + k) % l.length
    have hj : j < l.length := Nat.mod_lt _ hpos
    have hidx : l.idxOf? (l[j]'hj) = some j := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨hj, rfl, fun m hm => ?_⟩
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      wr_omega
    dsimp only [nextInList]
    rw [hidx]
    dsimp only
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
    congr 1
    dsimp only [j]
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The `SignedRotation` of a valid `RotationSystem` is valid. -/
private theorem toSignedRotation_isValid (R : RotationSystem) (hV : R.IsValid) :
    (toSignedRotation R hV).IsValid := by
  wr_set S := toSignedRotation R hV
  have hnd_fl : R.rot.flatten.Nodup := hV.2.2.2.2.2.2.2.nodup_iff.mpr List.nodup_range
  have hmem_orig : ∀ d : Fin (2 * R.m'),
      R.origin d.1 < R.n' ∧ d.1 ∈ R.rot.getD (R.origin d.1) [] ∧
      (R.rot.getD (R.origin d.1) []).Nodup := by
    intro d
    have hmem_fl : d.1 ∈ R.rot.flatten := hV.2.2.2.2.2.2.2.symm.subset (List.mem_range.mpr d.2)
    obtain ⟨l, hl, hd_l⟩ := List.mem_flatten.mp hmem_fl
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hl
    have hu' : u < R.n' := by rw [← hV.2.2.2.1]; exact hu
    have hget : R.rot.getD u [] = R.rot[u]'hu := List.getD_eq_getElem _ _ hu
    have horig : R.origin d.1 = u := (hV.2.2.2.2.2.2.1 u hu' _ (hget.symm ▸ hd_l)).2
    rw [horig]
    refine ⟨hu', hget.symm ▸ hd_l, ?_⟩
    rw [hget]
    exact (List.nodup_flatten.mp hnd_fl).1 _ (List.getElem_mem hu)
  have hrot_eq : ∀ p : Fin S.m × Bool,
      (dartEquiv S.m (S.rot p)).1 = R.nextDart (dartEquiv S.m p).1 := by
    intro p
    change ((dartEquiv R.m').symm _ |> dartEquiv R.m').1 = _
    rw [Equiv.apply_symm_apply]; rfl
  have hvert_eq : ∀ p : Fin S.m × Bool, (S.vert p).1 = R.origin (dartEquiv S.m p).1 :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p
    apply Fin.ext
    rw [hvert_eq, hvert_eq, hrot_eq p]
    obtain ⟨hu', hmem, _⟩ := hmem_orig (dartEquiv S.m p)
    dsimp only [RotationSystem.nextDart, nextInList]
    obtain ⟨i, _, hi, _⟩ := idxOf?_some_of_mem hmem
    rw [hi]; dsimp only
    have hpos : 0 < (R.rot.getD (R.origin (dartEquiv S.m p).1) []).length := hV.2.2.2.2.2.1 _ hu'
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
    exact (hV.2.2.2.2.2.2.1 _ hu' _ (List.getElem_mem (Nat.mod_lt _ hpos))).2
  · intro v
    have hpos : 0 < (R.rot.getD v.1 []).length := hV.2.2.2.2.2.1 v.1 v.2
    have hmem : (R.rot.getD v.1 [])[0]'hpos ∈ R.rot.getD v.1 [] := List.getElem_mem hpos
    obtain ⟨hd_lt, hd_orig⟩ := hV.2.2.2.2.2.2.1 v.1 v.2 _ hmem
    refine ⟨(dartEquiv S.m).symm ⟨_, hd_lt⟩, Fin.ext ?_⟩
    rw [hvert_eq, Equiv.apply_symm_apply]; exact hd_orig
  · intro p₁ p₂ hv
    have horig_eq : R.origin (dartEquiv S.m p₁).1 = R.origin (dartEquiv S.m p₂).1 := by
      have := congrArg Fin.val hv; rwa [hvert_eq, hvert_eq] at this
    obtain ⟨hu', hmem1, hnd_u⟩ := hmem_orig (dartEquiv S.m p₁)
    have hmem2 : (dartEquiv S.m p₂).1 ∈ R.rot.getD (R.origin (dartEquiv S.m p₁).1) [] :=
      horig_eq ▸ (hmem_orig (dartEquiv S.m p₂)).2.1
    wr_set l := R.rot.getD (R.origin (dartEquiv S.m p₁).1) []
    have hpos : 0 < l.length := hV.2.2.2.2.2.1 _ hu'
    obtain ⟨i₁, hi₁, hget1⟩ := List.mem_iff_getElem.mp hmem1
    obtain ⟨i₂, hi₂, hget2⟩ := List.mem_iff_getElem.mp hmem2
    have hiter : ∀ k, (dartEquiv S.m (S.rot^[k] p₁)).1 = (nextInList l)^[k] (dartEquiv S.m p₁).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hrot_eq]
        have hsame_v : S.vert (S.rot^[k] p₁) = S.vert p₁ := by
          clear ihk
          induction k with
          | zero => rfl
          | succ k ih2 =>
            rw [Function.iterate_succ_apply']
            have h1 : S.vert (S.rot (S.rot^[k] p₁)) = S.vert (S.rot^[k] p₁) := by
              apply Fin.ext
              rw [hvert_eq, hvert_eq, hrot_eq]
              obtain ⟨hu0, hm0, _⟩ := hmem_orig (dartEquiv S.m (S.rot^[k] p₁))
              dsimp only [RotationSystem.nextDart, nextInList]
              obtain ⟨i, _, hi, _⟩ := idxOf?_some_of_mem hm0
              rw [hi]; dsimp only
              have hp0 : 0 < (R.rot.getD (R.origin (dartEquiv S.m (S.rot^[k] p₁)).1) []).length :=
                hV.2.2.2.2.2.1 _ hu0
              rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hp0)]
              exact (hV.2.2.2.2.2.2.1 _ hu0 _ (List.getElem_mem (Nat.mod_lt _ hp0))).2
            exact h1.trans ih2
        have horig_k : R.origin (dartEquiv S.m (S.rot^[k] p₁)).1 = R.origin (dartEquiv S.m p₁).1 := by
          have := congrArg Fin.val hsame_v; rwa [hvert_eq, hvert_eq] at this
        dsimp only [RotationSystem.nextDart]
        rw [horig_k, ihk]
    refine ⟨(i₂ + l.length - i₁) % l.length, ?_⟩
    apply (dartEquiv S.m).injective
    apply Fin.ext
    rw [hiter, ← hget1, nextInList_iterate_getElem hnd_u hpos, ← hget2]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i₁ + (i₂ + l.length - i₁) = i₂ + l.length := by wr_omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi₂]

/-- `R.IsMapOf (toSignedRotation R hV).toMap` holds for every valid `RotationSystem` `R`. -/
private theorem isMapOf_toSignedRotation (R : RotationSystem) (hV : R.IsValid) :
    R.IsMapOf (toSignedRotation R hV).toMap := by
  wr_set S := toSignedRotation R hV
  have hSV : S.IsValid := toSignedRotation_isValid R hV
  let c : Fin S.toMap.F → Bool := fun x => !(S.toMapEquiv x).2
  let δ : Fin (2 * S.m) → Fin S.toMap.F := fun d =>
    S.toMapEquiv.symm ((dartEquiv S.m).symm d, false)
  have hrot_eq : ∀ p : Fin S.m × Bool,
      (dartEquiv S.m (S.rot p)).1 = R.nextDart (dartEquiv S.m p).1 := by
    intro p
    change ((dartEquiv R.m').symm _ |> dartEquiv R.m').1 = _
    rw [Equiv.apply_symm_apply]; rfl
  have hvert_eq : ∀ p : Fin S.m × Bool, (S.vert p).1 = R.origin (dartEquiv S.m p).1 :=
    fun _ => rfl
  have hdeq : ∀ d : Fin (2 * R.m'), (dartEquiv S.m ((dartEquiv S.m).symm d)).1 = d.1 :=
    fun d => congrArg Fin.val ((dartEquiv S.m).apply_symm_apply d)
  refine ⟨rfl, c, δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [c]
    refine ⟨?_, ?_, ?_⟩
    · rw [SignedRotation.toMapEquiv_t0]; dsimp only
      have : S.sign (S.toMapEquiv x).1.1 = true := rfl
      rw [this]; cases (S.toMapEquiv x).2 <;> simp
    · rw [SignedRotation.toMapEquiv_t1]; cases h : (S.toMapEquiv x).2 <;> simp [h]
    · rw [SignedRotation.toMapEquiv_t2]; cases h : (S.toMapEquiv x).2 <;> simp [h]
  · intro d₁ d₂ h
    have h1 := congrArg (fun x => (S.toMapEquiv x).1) h
    simp only [δ, Equiv.apply_symm_apply] at h1
    exact (dartEquiv S.m).symm.injective h1
  · intro d; simp [c, δ]
  · intro x hx
    refine ⟨dartEquiv S.m (S.toMapEquiv x).1, ?_⟩
    apply S.toMapEquiv.injective
    simp only [δ, Equiv.apply_symm_apply]
    have hfalse : (S.toMapEquiv x).2 = false := by
      dsimp only [c] at hx; cases h : (S.toMapEquiv x).2 <;> simp_all
    exact Prod.ext (Equiv.symm_apply_apply (dartEquiv S.m) _) hfalse.symm
  · intro d
    apply S.toMapEquiv.injective
    rw [SignedRotation.toMapEquiv_t0, SignedRotation.toMapEquiv_t2]
    simp only [δ, Equiv.apply_symm_apply]
    have hsign : S.sign ((dartEquiv S.m).symm d).1 = true := rfl
    rw [hsign]
    refine Prod.ext ?_ (by simp)
    apply (dartEquiv S.m).injective
    apply Fin.ext
    rw [dartEquiv_twin S.m, hdeq, hdeq]
  · intro d
    have hrot_val : (dartEquiv S.m (S.rot ((dartEquiv S.m).symm d))).1 = R.nextDart d.1 := by
      rw [hrot_eq, hdeq]
    have hlt : R.nextDart d.1 < 2 * R.m' := by
      rw [← hrot_val]; exact (dartEquiv S.m (S.rot ((dartEquiv S.m).symm d))).2
    refine ⟨hlt, ?_⟩
    apply S.toMapEquiv.injective
    rw [SignedRotation.toMapEquiv_t1, SignedRotation.toMapEquiv_t2]
    simp only [δ, Equiv.apply_symm_apply, Bool.not_false, ↓reduceIte, Bool.not_true]
    refine Prod.ext ?_ rfl
    apply (dartEquiv S.m).injective
    apply Fin.ext
    rw [hdeq]
    exact hrot_val
  · intro d₁ d₂
    rw [SignedRotation.sameVertex_toMap_iff hSV]
    simp only [δ, Equiv.apply_symm_apply]
    constructor
    · intro h
      have hv := congrArg Fin.val h
      rw [hvert_eq, hvert_eq, hdeq, hdeq] at hv
      exact hv
    · intro h
      apply Fin.ext
      rw [hvert_eq, hvert_eq, hdeq, hdeq]
      exact h

/-- Face orbits of `(toSignedRotation R hV).toMap` are in bijection with orbits of
`d ↦ R.nextDart (twin d)` on `Fin (2 * R.m')`. -/
private theorem card_fStep_toSignedRotation (R : RotationSystem) (hV : R.IsValid) :
    Nat.card (Quot (toSignedRotation R hV).toMap.fStep) =
      Nat.card (Quot fun d₁ d₂ : Fin (2 * R.m') => d₂.1 = R.nextDart (twin d₁.1)) := by
  wr_set S := toSignedRotation R hV
  let rD : Fin (2 * S.m) → Fin (2 * S.m) → Prop := fun d₁ d₂ => d₂.1 = R.nextDart (twin d₁.1)
  have hrot_eq : ∀ p : Fin S.m × Bool,
      (dartEquiv S.m (S.rot p)).1 = R.nextDart (dartEquiv S.m p).1 := by
    intro p
    change ((dartEquiv R.m').symm _ |> dartEquiv R.m').1 = _
    rw [Equiv.apply_symm_apply]; rfl
  let gFun : Fin S.toMap.F → Quot rD := fun x =>
    let p := S.toMapEquiv x
    if p.2 then Quot.mk rD (dartEquiv S.m (p.1.1, !p.1.2))
    else Quot.mk rD (dartEquiv S.m p.1)
  let toQ : Quot S.toMap.fStep → Quot rD :=
    Quot.lift gFun (by
      rintro x y (rfl | rfl)
      · dsimp only [gFun]
        rw [SignedRotation.toMapEquiv_t0]
        dsimp only
        have hsign : S.sign (S.toMapEquiv x).1.1 = true := rfl
        simp only [hsign]
        rcases h : (S.toMapEquiv x) with ⟨⟨e, b⟩, s⟩
        cases s <;> simp
      · dsimp only [gFun]
        rw [SignedRotation.toMapEquiv_t1]
        dsimp only
        rcases h : (S.toMapEquiv x) with ⟨p, s⟩
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          apply (Quot.sound (r := rD) ?_).symm
          dsimp only [rD]
          have htw : twin (dartEquiv S.m ((S.rot.symm p).1, !(S.rot.symm p).2)).1 =
              (dartEquiv S.m (S.rot.symm p)).1 := by
            rw [dartEquiv_twin S.m (S.rot.symm p)]; dsimp only [twin]; split_ifs <;> wr_omega
          rw [htw, ← hrot_eq (S.rot.symm p), Equiv.apply_symm_apply]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          apply Quot.sound (r := rD)
          dsimp only [rD]
          have htw : twin (dartEquiv S.m (p.1, !p.2)).1 = (dartEquiv S.m p).1 := by
            rw [dartEquiv_twin S.m p]; dsimp only [twin]; split_ifs <;> wr_omega
          rw [htw, hrot_eq p])
  let ofQ : Quot rD → Quot S.toMap.fStep :=
    Quot.lift (fun d => Quot.mk S.toMap.fStep (S.toMapEquiv.symm ((dartEquiv S.m).symm d, false))) (by
      intro d₁ d₂ h12
      let p₁ : Fin S.m × Bool := (dartEquiv S.m).symm d₁
      let p₂ : Fin S.m × Bool := (dartEquiv S.m).symm d₂
      have h1 : S.toMap.fStep (S.toMapEquiv.symm (p₁, false))
          (S.toMapEquiv.symm ((p₁.1, !p₁.2), true)) := by
        left
        apply S.toMapEquiv.injective
        rw [SignedRotation.toMapEquiv_t0]
        simp only [Equiv.apply_symm_apply]
        have hsign : S.sign p₁.1 = true := rfl
        rw [hsign]; simp
      have h2 : S.toMap.fStep (S.toMapEquiv.symm ((p₁.1, !p₁.2), true))
          (S.toMapEquiv.symm (p₂, false)) := by
        right
        apply S.toMapEquiv.injective
        rw [SignedRotation.toMapEquiv_t1]
        simp only [Equiv.apply_symm_apply, ↓reduceIte, Bool.not_true]
        refine Prod.ext ?_ rfl
        apply (dartEquiv S.m).injective
        apply Fin.ext
        rw [hrot_eq (p₁.1, !p₁.2), dartEquiv_twin S.m p₁]
        dsimp only [p₁, p₂]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h12
      exact (Quot.sound h1).trans (Quot.sound h2))
  refine Nat.card_congr ⟨toQ, ofQ, ?_, ?_⟩
  · intro q
    induction q using Quot.ind with
    | _ x =>
      change ofQ (gFun x) = Quot.mk S.toMap.fStep x
      dsimp only [gFun]
      rcases hx : S.toMapEquiv x with ⟨p, s⟩
      have hx_eq : x = S.toMapEquiv.symm (p, s) := by rw [← hx, Equiv.symm_apply_apply]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, ofQ, Equiv.symm_apply_apply]
        rw [hx_eq]
      · simp only [↓reduceIte, ofQ, Equiv.symm_apply_apply]
        rw [hx_eq]
        apply (Quot.sound (r := S.toMap.fStep) ?_).symm
        left
        apply S.toMapEquiv.injective
        rw [SignedRotation.toMapEquiv_t0]
        simp only [Equiv.apply_symm_apply]
        have hsign : S.sign p.1 = true := rfl
        rw [hsign]; simp
  · intro q
    induction q using Quot.ind with
    | _ d =>
      change gFun (S.toMapEquiv.symm ((dartEquiv S.m).symm d, false)) = Quot.mk rD d
      simp only [gFun, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (Quot.mk rD) ((dartEquiv S.m).apply_symm_apply d)

/-- **Euler-tour sphere-embedding theorem**: if a valid connected `RotationSystem` `R` admits a
circular permutation `L` of all `2 * R.m'` darts and a non-crossing involution `τ` on
`Fin (2 * R.m')` with `2 * k` non-fixed points (where `R.n' + k = R.m' + 1`, i.e., `k` non-tree
edges) such that `R.nextDart (twin L[i]) = L[(τ i + 1) % (2 * R.m')]`, then `R` is a spherical
embedding. -/
public theorem sphereEmbedding_of_eulerTour
    (R : RotationSystem) (hV : R.IsValid) (hpos : 0 < R.m')
    (hconn : ∀ u < R.n', ∀ v < R.n',
      Relation.ReflTransGen (fun a b => ∃ e < R.m',
        R.ends.getD e (0, 0) = (a, b) ∨ R.ends.getD e (0, 0) = (b, a)) u v)
    (L : List ℕ) (hL_perm : L.Perm (List.range (2 * R.m')))
    (τ : Fin (2 * R.m') → Fin (2 * R.m'))
    (hinv : Function.Involutive τ) (hnc : NonCrossing τ)
    (hstep : ∀ i : Fin (2 * R.m'),
      R.nextDart (twin (L[i.1]'(by rw [hL_perm.length_eq, List.length_range]; exact i.2))) =
        L[(cycSucc (by wr_omega : 0 < 2 * R.m') (τ i)).1]'(by
          rw [hL_perm.length_eq, List.length_range]; exact (cycSucc _ _).2))
    (k : ℕ) (hk : R.n' + k = R.m' + 1)
    (hnf : Nat.card { i : Fin (2 * R.m') // τ i ≠ i } = 2 * k) :
    R.IsSphereEmbedding := by
  wr_set S := toSignedRotation R hV
  have hSV : S.IsValid := toSignedRotation_isValid R hV
  have hL_len : L.length = 2 * R.m' := by rw [hL_perm.length_eq, List.length_range]
  have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr List.nodup_range
  -- Step 1: `S.IsConnected`.
  have hS_conn : S.IsConnected := by
    refine ⟨hpos, ?_⟩
    have hn_pos : 0 < R.n' := by
      have hmem : R.ends.getD 0 (0, 0) ∈ R.ends := by
        rw [List.getD_eq_getElem _ _ (by rw [hV.2.1]; exact hpos)]
        exact List.getElem_mem _
      exact lt_of_le_of_lt (Nat.zero_le _) (hV.2.2.2.2.1 _ hmem).1
    refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) ⟨⟨0, hn_pos⟩⟩
    have hreach := hconn u.1 u.2 v.1 v.2
    have hgen : ∀ a b, Relation.ReflTransGen (fun x y => ∃ e < R.m',
        R.ends.getD e (0, 0) = (x, y) ∨ R.ends.getD e (0, 0) = (y, x)) a b →
        ∀ (ha : a < R.n') (hb : b < R.n'), S.adj.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | refl => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @tail c d _ hcd ih =>
        intro ha hd
        obtain ⟨e, he, hcd_eq⟩ := hcd
        have he_mem : R.ends.getD e (0, 0) ∈ R.ends := by
          rw [List.getD_eq_getElem _ _ (by rw [hV.2.1]; exact he)]
          exact List.getElem_mem _
        have hend := hV.2.2.2.2.1 _ he_mem
        have hc : c < R.n' := by
          rcases hcd_eq with h1 | h1 <;> rw [h1] at hend <;> wr_omega
        have hne : c ≠ d := by
          rcases hcd_eq with h1 | h1 <;> rw [h1] at hend <;> wr_omega
        have hadj : S.adj.Adj ⟨c, hc⟩ ⟨d, hd⟩ := by
          refine ⟨fun h => hne (congrArg Fin.val h), ⟨e, he⟩, ?_⟩
          rcases hcd_eq with h1 | h1
          · left
            constructor <;> apply Fin.ext
            · change R.origin (2 * e + 0) = c
              dsimp only [RotationSystem.origin]
              have hdiv : (2 * e + 0) / 2 = e := by wr_omega
              have hmod : (2 * e + 0) % 2 = 0 := by wr_omega
              rw [hmod]; simp only [↓reduceIte]; rw [hdiv, h1]
            · change R.origin (2 * e + 1) = d
              dsimp only [RotationSystem.origin]
              have hdiv : (2 * e + 1) / 2 = e := by wr_omega
              have hmod : (2 * e + 1) % 2 = 1 := by wr_omega
              rw [hmod]; simp only [Nat.one_ne_zero, ↓reduceIte]; rw [hdiv, h1]
          · right
            constructor <;> apply Fin.ext
            · change R.origin (2 * e + 0) = d
              dsimp only [RotationSystem.origin]
              have hdiv : (2 * e + 0) / 2 = e := by wr_omega
              have hmod : (2 * e + 0) % 2 = 0 := by wr_omega
              rw [hmod]; simp only [↓reduceIte]; rw [hdiv, h1]
            · change R.origin (2 * e + 1) = c
              dsimp only [RotationSystem.origin]
              have hdiv : (2 * e + 1) / 2 = e := by wr_omega
              have hmod : (2 * e + 1) % 2 = 1 := by wr_omega
              rw [hmod]; simp only [Nat.one_ne_zero, ↓reduceIte]; rw [hdiv, h1]
        exact (ih ha hc).trans hadj.reachable
    exact hgen u.1 v.1 hreach u.2 v.2
  -- Step 2: `L` gives an equivalence `eL : Fin (2 * R.m') ≃ Fin (2 * R.m')` conjugating
  -- `cycSucc ∘ τ` to `nextDart ∘ twin`.
  let fL : Fin (2 * R.m') → Fin (2 * R.m') := fun i =>
    ⟨L[i.1]'(by wr_omega), List.mem_range.mp (hL_perm.subset (List.getElem_mem _))⟩
  have hfL_bij : Function.Bijective fL := by
    refine (Finite.injective_iff_bijective).mp fun i j hij => Fin.ext ?_
    exact (List.Nodup.getElem_inj_iff hL_nd).mp (congrArg Fin.val hij)
  let eL : Fin (2 * R.m') ≃ Fin (2 * R.m') := Equiv.ofBijective fL hfL_bij
  have hfaces_eq : Nat.card (Quot fun d₁ d₂ : Fin (2 * R.m') => d₂.1 = R.nextDart (twin d₁.1)) =
      Nat.card (Quot fun i j : Fin (2 * R.m') => j = cycSucc (by wr_omega : 0 < 2 * R.m') (τ i)) := by
    refine (Nat.card_congr ?_).symm
    refine ⟨Quot.lift (fun i => Quot.mk _ (eL i)) (fun i j hij => ?_),
      Quot.lift (fun d => Quot.mk _ (eL.symm d)) (fun d₁ d₂ h12 => ?_), ?_, ?_⟩
    · subst hij
      apply Quot.sound
      exact (hstep i).symm
    · apply Quot.sound
      apply eL.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have hst := hstep (eL.symm d₁)
      have hEq1 : (eL (eL.symm d₁)).1 = d₁.1 := congrArg Fin.val (Equiv.apply_symm_apply eL d₁)
      change L[(eL.symm d₁).1]'(by wr_omega) = d₁.1 at hEq1
      rw [hEq1] at hst
      exact h12.trans hst
    · intro q
      induction q using Quot.ind with
      | _ i =>
        change Quot.mk _ (eL.symm (eL i)) = Quot.mk _ i
        rw [Equiv.symm_apply_apply]
    · intro q
      induction q using Quot.ind with
      | _ d =>
        change Quot.mk _ (eL (eL.symm d)) = Quot.mk _ d
        rw [Equiv.apply_symm_apply]
  have hcard_f : Nat.card (Quot S.toMap.fStep) = k + 1 := by
    rw [card_fStep_toSignedRotation R hV, hfaces_eq]
    exact card_quot_succ_comp_invol k (by wr_omega) τ hinv hnc hnf
  -- Step 3: Assemble `R.IsSphereEmbedding`.
  refine ⟨hV, S.toMap, SignedRotation.toMap_isClosed hSV hS_conn, ?_,
    isMapOf_toSignedRotation R hV⟩
  dsimp only [Map.eulerChar]
  rw [SignedRotation.card_vStep_toMap hSV, SignedRotation.card_eStep_toMap S, hcard_f]
  change (R.n' : ℤ) - (R.m' : ℤ) + ((k + 1 : ℕ) : ℤ) = 2
  wr_omega

end EulerBridge

end MinorDecomp.Planarity
