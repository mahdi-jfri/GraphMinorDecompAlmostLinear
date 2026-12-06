module

public import MinorDecomp.Maps.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Equiv.Sum

/-!
# Orientable combinatorial maps as permutation pairs

An orientable closed combinatorial map on a finite set of darts `D` (`[Fintype D] [DecidableEq D]`)
is given by two permutations (`OriMap D`):
- `α : Equiv.Perm D`, a fixed-point-free involution pairing the two darts of each edge;
- `σ : Equiv.Perm D`, the cyclic rotation of darts around each vertex.

The face permutation is `φ := σ * α`. Vertices, edges, and faces are the cycles of `σ`, `α`, and
`φ` respectively (`numCycles`), and the dual map `M.dual` replaces `σ` by `σ * α` (swapping
vertices and faces since `(σ * α) * α = σ`).

Main results:
- Cycle counting under transpositions (`numCycles_mul_swap_same`, `numCycles_mul_swap_diff`) and
  under deleting a fixed point (`numCycles_restrict_fixed`).
- `OriMap.deleteEdge`: deleting a non-bridge edge (`¬ M.φ.SameCycle d (M.α d)`) when `2 < |D|`
  preserves connectivity and Euler characteristic (`V' = V`, `E' = E - 1`, `F' = F - 1`).
- `OriMap.contractEdge`: dual of `deleteEdge` for a non-loop edge (`¬ M.σ.SameCycle d (M.α d)`),
  preserving connectivity and Euler characteristic (`V' = V - 1`, `E' = E - 1`, `F' = F`).
- `OriMap.eulerChar_le_two`: every connected orientable map has `eulerChar ≤ 2`.
- `Map.toOriMap`: every closed orientable flag map `M : Map` (`MinorDecomp/Statement/Surface.lean`)
  with a 2-coloring `c` induces a connected `OriMap {x : Fin M.F // c x = true}` with the same
  vertex/edge/face counts, Euler characteristic, and vertex/edge/face equivalence relations.
-/

namespace MinorDecomp

/-! ## Cycle counting for finite permutations -/

section Cycles

variable {D : Type*} [Fintype D] [DecidableEq D]

@[expose] public section

/-- The relation of lying in the same cycle of `π`, as a `Setoid` quotient target. -/
def permStep (π : Equiv.Perm D) (x y : D) : Prop :=
  y = π x

/-- The number of cycles (orbits) of a permutation `π` on a finite type `D`. -/
noncomputable def numCycles (π : Equiv.Perm D) : ℕ :=
  Nat.card (Quot (permStep π))

end

public section

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_of_iterate {π : Equiv.Perm D} {x y : D} {k : ℕ} (h : π^[k] x = y) :
    π.SameCycle x y :=
  ⟨(k : ℤ), by rwa [zpow_natCast, Equiv.Perm.coe_pow]⟩

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_step (π : Equiv.Perm D) (x : D) : π.SameCycle x (π x) :=
  ⟨1, by simp⟩

omit [DecidableEq D] in
lemma sameCycle_nat {π : Equiv.Perm D} {x y : D} (h : π.SameCycle x y) :
    ∃ k : ℕ, π^[k] x = y := by
  rcases h with ⟨i, hi⟩
  rcases le_or_gt 0 i with hnonneg | hneg
  · refine ⟨i.toNat, ?_⟩
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    exact hi
  · set p := orderOf π
    have hp : 0 < p := orderOf_pos π
    set m := (-i).toNat
    have hm : (m : ℤ) = -i := Int.toNat_of_nonneg (by omega)
    have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
    refine ⟨p * m - m, ?_⟩
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast]
    have hexp : ((p * m - m : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) + i := by
      have : ((p * m - m : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) - (m : ℤ) := by
        rw [Int.ofNat_sub hle, Nat.cast_mul]
      omega
    rw [hexp, zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
    dsimp only [p]
    rw [pow_orderOf_eq_one, one_pow, one_mul]
    exact hi

omit [DecidableEq D] in
lemma sameCycle_iff_eqvGen {π : Equiv.Perm D} {x y : D} :
    π.SameCycle x y ↔ Relation.EqvGen (permStep π) x y := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := sameCycle_nat h
    clear h
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ rfl)
  · intro h
    induction h with
    | rel a b hab => subst hab; exact ⟨1, by simp⟩
    | refl a => exact Equiv.Perm.SameCycle.refl π a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

omit [DecidableEq D] in
lemma quot_permStep_eq_iff {π : Equiv.Perm D} {x y : D} :
    Quot.mk (permStep π) x = Quot.mk (permStep π) y ↔ π.SameCycle x y := by
  rw [Quot.eq, sameCycle_iff_eqvGen]

lemma numCycles_congr {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (e : D₁ ≃ D₂) (π₁ : Equiv.Perm D₁) (π₂ : Equiv.Perm D₂)
    (h : ∀ x, e (π₁ x) = π₂ (e x)) :
    numCycles π₁ = numCycles π₂ := by
  unfold numCycles
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quot.lift (fun x => Quot.mk (permStep π₂) (e x)) (fun a b hab => by
      subst hab; exact Quot.sound (h a)))
    ⟨?_, ?_⟩
  · intro q₁ q₂ heq
    induction q₁ using Quot.ind with
    | _ x =>
      induction q₂ using Quot.ind with
      | _ y =>
        change Quot.mk (permStep π₂) (e x) = Quot.mk (permStep π₂) (e y) at heq
        rw [quot_permStep_eq_iff] at heq ⊢
        obtain ⟨n, hn⟩ := sameCycle_nat heq
        have hiter : ∀ k z, (π₂^[k]) (e z) = e ((π₁^[k]) z) := by
          intro k z
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]
        rw [hiter] at hn
        exact sameCycle_of_iterate (e.injective hn)
  · intro q
    induction q using Quot.ind with
    | _ y => exact ⟨Quot.mk _ (e.symm y), by simp⟩

/-- Restrict a permutation `π` that fixes `x₀` to `{x : D // x ≠ x₀}`. -/
@[expose] def restrictFixed (π : Equiv.Perm D) {x₀ : D} (hfix : π x₀ = x₀) :
    Equiv.Perm {x : D // x ≠ x₀} where
  toFun a := ⟨π a.1, fun h => a.2 (π.injective (h.trans hfix.symm))⟩
  invFun a := ⟨π.symm a.1, fun h => a.2 (by
    have := congrArg π h
    simpa [hfix] using this)⟩
  left_inv a := Subtype.ext (π.symm_apply_apply a.1)
  right_inv a := Subtype.ext (π.apply_symm_apply a.1)

lemma restrictFixed_sameCycle_iff {π : Equiv.Perm D} {x₀ : D} (hfix : π x₀ = x₀)
    (a b : {x : D // x ≠ x₀}) :
    (restrictFixed π hfix).SameCycle a b ↔ π.SameCycle a.1 b.1 := by
  have hiter : ∀ k : ℕ, ((restrictFixed π hfix)^[k] a).1 = π^[k] a.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg π ih
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_nat h
    have := congrArg Subtype.val hk
    rw [hiter] at this
    exact sameCycle_of_iterate this
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_nat h
    exact sameCycle_of_iterate (Subtype.ext (by rw [hiter]; exact hk))

/-- Removing a fixed point reduces the cycle count by 1. -/
theorem numCycles_restrictFixed (π : Equiv.Perm D) {x₀ : D} (hfix : π x₀ = x₀) :
    numCycles (restrictFixed π hfix) + 1 = numCycles π := by
  classical
  unfold numCycles
  let f : Option (Quot (permStep (restrictFixed π hfix))) → Quot (permStep π)
    | none => Quot.mk (permStep π) x₀
    | some q => Quot.lift (fun a : {x : D // x ≠ x₀} => Quot.mk (permStep π) a.1)
        (fun a b hab => Quot.sound (by
          change b.1 = π a.1
          exact congrArg Subtype.val hab)) q
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ heq
      cases p₁ with
      | none =>
        cases p₂ with
        | none => rfl
        | some q₂ =>
          induction q₂ using Quot.ind with
          | _ b =>
            change Quot.mk (permStep π) x₀ = Quot.mk (permStep π) b.1 at heq
            rw [quot_permStep_eq_iff] at heq
            obtain ⟨k, hk⟩ := sameCycle_nat heq
            have hiter : ∀ n, π^[n] x₀ = x₀ := fun n => by
              induction n with
              | zero => rfl
              | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
            rw [hiter] at hk
            exact absurd hk.symm b.2
      | some q₁ =>
        cases p₂ with
        | none =>
          induction q₁ using Quot.ind with
          | _ a =>
            change Quot.mk (permStep π) a.1 = Quot.mk (permStep π) x₀ at heq
            rw [quot_permStep_eq_iff] at heq
            obtain ⟨k, hk⟩ := sameCycle_nat heq.symm
            have hiter : ∀ n, π^[n] x₀ = x₀ := fun n => by
              induction n with
              | zero => rfl
              | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
            rw [hiter] at hk
            exact absurd hk.symm a.2
        | some q₂ =>
          congr 1
          induction q₁ using Quot.ind with
          | _ a =>
            induction q₂ using Quot.ind with
            | _ b =>
              change Quot.mk (permStep π) a.1 = Quot.mk (permStep π) b.1 at heq
              rw [quot_permStep_eq_iff] at heq ⊢
              exact (restrictFixed_sameCycle_iff hfix a b).mpr heq
    · intro q
      induction q using Quot.ind with
      | _ x =>
        by_cases hx : x = x₀
        · subst hx; exact ⟨none, rfl⟩
        · exact ⟨some (Quot.mk _ ⟨x, hx⟩), rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [card_option_eq] at hcard
  exact hcard

/-- Splitting a cycle of `π` by right-multiplying by `Equiv.swap a b` (`a ≠ b` in the same cycle):
exact description of the resulting cycles and `numCycles (π * swap a b) = numCycles π + 1`. -/
theorem mul_swap_sameCycle_split {π : Equiv.Perm D} {a b : D}
    (hsame : π.SameCycle a b) (hne : a ≠ b) :
    let π' := π * Equiv.swap a b
    ¬ π'.SameCycle a b ∧
    (∀ x, π.SameCycle a x ↔ π'.SameCycle a x ∨ π'.SameCycle b x) ∧
    (∀ x y, ¬ π.SameCycle a x → (π'.SameCycle x y ↔ π.SameCycle x y)) ∧
    numCycles π' = numCycles π + 1 := by
  classical
  set π' : Equiv.Perm D := π * Equiv.swap a b
  have hπ'_a : π' a = π b := by simp [π']
  have hπ'_b : π' b = π a := by simp [π']
  have hπ'_other : ∀ x, x ≠ a → x ≠ b → π' x = π x := fun x ha hb => by
    simp [π', Equiv.swap_apply_of_ne_of_ne ha hb]
  -- Period `p` of `a` under `π`, and unique `k` with `0 < k < p` and `π^[k] a = b`.
  have hfin : ∃ k : ℕ, 0 < k ∧ π^[k] a = b := by
    obtain ⟨k, hk⟩ := sameCycle_nat hsame
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact absurd hk hne
    · exact ⟨k, hkpos, hk⟩
  let k := Nat.find hfin
  have hk_spec : 0 < k ∧ π^[k] a = b := Nat.find_spec hfin
  have hk_min : ∀ j, 0 < j → j < k → π^[j] a ≠ b := fun j hj1 hj2 => by
    have := Nat.find_min hfin hj2
    push Not at this
    exact this hj1
  have hfin_a : ∃ m : ℕ, 0 < m ∧ π^[m] b = a := by
    obtain ⟨m, hm⟩ := sameCycle_nat hsame.symm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact absurd hm hne.symm
    · exact ⟨m, hmpos, hm⟩
  let m := Nat.find hfin_a
  have hm_spec : 0 < m ∧ π^[m] b = a := Nat.find_spec hfin_a
  have hm_min : ∀ j, 0 < j → j < m → π^[j] b ≠ a := fun j hj1 hj2 => by
    have := Nat.find_min hfin_a hj2
    push Not at this
    exact this hj1
  -- Show `π^[j] a ≠ a` for `0 < j < k` (else smaller `k` reaches `b`) and `π^[j] b ≠ b` for `0 < j < m`.
  have hno_a_in_k : ∀ j, 0 < j → j ≤ k → π^[j] a ≠ a := by
    intro j hj1 hj2 hja
    rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
    · exact hne (hja.symm.trans hk_spec.2)
    · have : π^[k - j] a = b := by
        have h1 : π^[k - j] (π^[j] a) = π^[k] a := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2]
        rw [hja, hk_spec.2] at h1
        exact h1
      exact hk_min (k - j) (by omega) (by omega) this
  have hno_b_in_m : ∀ j, 0 < j → j ≤ m → π^[j] b ≠ b := by
    intro j hj1 hj2 hjb
    rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
    · exact hne.symm (hjb.symm.trans hm_spec.2)
    · have : π^[m - j] b = a := by
        have h1 : π^[m - j] (π^[j] b) = π^[m] b := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2]
        rw [hjb, hm_spec.2] at h1
        exact h1
      exact hm_min (m - j) (by omega) (by omega) this
  -- Trace `π'` on `b`'s orbit: `π'^[j] b = π^[j] a` for `1 ≤ j ≤ k`!
  have horb_b : ∀ j, 1 ≤ j → j ≤ k → π'^[j] b = π^[j] a := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa using hπ'_b
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hjpos (by omega)]
        exact hπ'_other _ (hno_a_in_k j hjpos (by omega)) (hk_min j hjpos (by omega))
  -- Trace `π'` on `a`'s orbit: `π'^[j] a = π^[j] b` for `1 ≤ j ≤ m`!
  have horb_a : ∀ j, 1 ≤ j → j ≤ m → π'^[j] a = π^[j] b := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa using hπ'_a
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hjpos (by omega)]
        exact hπ'_other _ (hm_min j hjpos (by omega)) (hno_b_in_m j hjpos (by omega))
  have hper_b : π'^[k] b = b := (horb_b k hk_spec.1 le_rfl).trans hk_spec.2
  have hper_a : π'^[m] a = a := (horb_a m hm_spec.1 le_rfl).trans hm_spec.2
  -- Therefore the `π'`-orbit of `a` is `{π^[j] b | 1 ≤ j ≤ m}` and of `b` is `{π^[j] a | 1 ≤ j ≤ k}`.
  have hcycle_a_iff : ∀ x, π'.SameCycle a x ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ π^[j] b = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := sameCycle_nat hx
      have hmod : π'^[n] a = π'^[n % m] a := by
        conv_lhs => rw [← Nat.div_add_mod n m, Nat.add_comm]
        rw [Function.iterate_add_apply]
        have hmul : ∀ q, π'^[m * q] a = a := fun q => by
          induction q with
          | zero => rfl
          | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, hper_a, ih]
        rw [hmul]
      rw [hmod]
      rcases Nat.eq_zero_or_pos (n % m) with h0 | hpos
      · rw [h0]; exact ⟨m, hm_spec.1, le_rfl, hm_spec.2⟩
      · exact ⟨n % m, hpos, (Nat.mod_lt n hm_spec.1).le, (horb_a _ hpos (Nat.mod_lt n hm_spec.1).le).symm⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      exact sameCycle_of_iterate (horb_a j hj1 hj2)
  have hcycle_b_iff : ∀ x, π'.SameCycle b x ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ π^[j] a = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := sameCycle_nat hx
      have hmod : π'^[n] b = π'^[n % k] b := by
        conv_lhs => rw [← Nat.div_add_mod n k, Nat.add_comm]
        rw [Function.iterate_add_apply]
        have hmul : ∀ q, π'^[k * q] b = b := fun q => by
          induction q with
          | zero => rfl
          | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, hper_b, ih]
        rw [hmul]
      rw [hmod]
      rcases Nat.eq_zero_or_pos (n % k) with h0 | hpos
      · rw [h0]; exact ⟨k, hk_spec.1, le_rfl, hk_spec.2⟩
      · exact ⟨n % k, hpos, (Nat.mod_lt n hk_spec.1).le, (horb_b _ hpos (Nat.mod_lt n hk_spec.1).le).symm⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      exact sameCycle_of_iterate (horb_b j hj1 hj2)
  have hnot_ab : ¬ π'.SameCycle a b := by
    rw [hcycle_a_iff]
    rintro ⟨j, hj1, hj2, hjb⟩
    exact hno_b_in_m j hj1 hj2 hjb
  have hsplit_a : ∀ x, π.SameCycle a x ↔ π'.SameCycle a x ∨ π'.SameCycle b x := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := sameCycle_nat hx
      have hper_pi : π^[k + m] a = a := by
        rw [Nat.add_comm, Function.iterate_add_apply, hk_spec.2, hm_spec.2]
      have hmod : π^[n] a = π^[n % (k + m)] a := by
        conv_lhs => rw [← Nat.div_add_mod n (k + m), Nat.add_comm]
        rw [Function.iterate_add_apply]
        have hmul : ∀ q, π^[(k + m) * q] a = a := fun q => by
          induction q with
          | zero => rfl
          | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper_pi, ih]
        rw [hmul]
      rw [hmod]
      set r := n % (k + m)
      have hr : r < k + m := Nat.mod_lt n (by omega)
      rcases Nat.eq_zero_or_pos r with h0 | hrpos
      · left; rw [h0]; exact Equiv.Perm.SameCycle.refl π' a
      · rcases le_or_gt r k with hrk | hrk
        · right; rw [hcycle_b_iff]; exact ⟨r, hrpos, hrk, rfl⟩
        · left; rw [hcycle_a_iff]
          refine ⟨r - k, by omega, by omega, ?_⟩
          rw [← hk_spec.2, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    · rintro (ha | hb)
      · rw [hcycle_a_iff] at ha
        rcases ha with ⟨j, _, _, rfl⟩
        exact hsame.trans (sameCycle_of_iterate rfl)
      · rw [hcycle_b_iff] at hb
        rcases hb with ⟨j, _, _, rfl⟩
        exact sameCycle_of_iterate rfl
  have hother : ∀ x y, ¬ π.SameCycle a x → (π'.SameCycle x y ↔ π.SameCycle x y) := by
    intro x y hnotx
    have hiter_eq : ∀ n : ℕ, π'^[n] x = π^[n] x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hna : π^[n] x ≠ a := fun h => hnotx (sameCycle_of_iterate h).symm
        have hnb : π^[n] x ≠ b := fun h => hnotx (hsame.trans (sameCycle_of_iterate h).symm)
        exact hπ'_other _ hna hnb
    constructor
    · intro h
      obtain ⟨n, hn⟩ := sameCycle_nat h
      rw [hiter_eq] at hn
      exact sameCycle_of_iterate hn
    · intro h
      obtain ⟨n, hn⟩ := sameCycle_nat h
      rw [← hiter_eq] at hn
      exact sameCycle_of_iterate hn
  -- Bijection `Option (Quot (permStep π)) ≃ Quot (permStep π')`:
  -- `none ↦ [b]_{π'}`, `some [a]_π ↦ [a]_{π'}`, `some [x]_π ↦ [x]_{π'}` for `¬ π.SameCycle a x`.
  have hcard : numCycles π' = numCycles π + 1 := by
    unfold numCycles
    let g : Quot (permStep π') → Option (Quot (permStep π)) :=
      Quot.lift (fun x => if π'.SameCycle b x then none else some (Quot.mk (permStep π) x))
        (fun x y hxy => by
          have hsc' : π'.SameCycle x y := by subst hxy; exact ⟨1, by simp⟩
          have hiff : π'.SameCycle b x ↔ π'.SameCycle b y :=
            ⟨fun h => h.trans hsc', fun h => h.trans hsc'.symm⟩
          by_cases hbx : π'.SameCycle b x
          · simp [hbx, hiff.mp hbx]
          · have hby : ¬ π'.SameCycle b y := mt hiff.mpr hbx
            simp only [hbx, hby, ↓reduceIte, Option.some.injEq, quot_permStep_eq_iff]
            by_cases hax : π.SameCycle a x
            · have hay : π.SameCycle a y := by
                have hx' : π'.SameCycle a x := (hsplit_a x |>.mp hax).resolve_right hbx
                exact (hsplit_a y).mpr (Or.inl (hx'.trans hsc'))
              exact hax.symm.trans hay
            · exact (hother x y hax).mp hsc')
    have hg_bij : Function.Bijective g := by
      constructor
      · intro q₁ q₂ heq
        induction q₁ using Quot.ind with
        | _ x =>
          induction q₂ using Quot.ind with
          | _ y =>
            change (if π'.SameCycle b x then none else some (Quot.mk (permStep π) x)) =
              (if π'.SameCycle b y then none else some (Quot.mk (permStep π) y)) at heq
            by_cases hbx : π'.SameCycle b x <;> by_cases hby : π'.SameCycle b y
            · rw [quot_permStep_eq_iff]; exact hbx.symm.trans hby
            · simp [hbx, hby] at heq
            · simp [hbx, hby] at heq
            · simp only [hbx, hby, ↓reduceIte, Option.some.injEq, quot_permStep_eq_iff] at heq
              rw [quot_permStep_eq_iff]
              by_cases hax : π.SameCycle a x
              · have hx' : π'.SameCycle a x := (hsplit_a x |>.mp hax).resolve_right hbx
                have hy' : π'.SameCycle a y := (hsplit_a y |>.mp (hax.trans heq)).resolve_right hby
                exact hx'.symm.trans hy'
              · exact (hother x y hax).mpr heq
      · intro o
        cases o with
        | none =>
          exact ⟨Quot.mk _ b, by
            change (if π'.SameCycle b b then none else _) = none
            simp [Equiv.Perm.SameCycle.refl]⟩
        | some q =>
          induction q using Quot.ind with
          | _ x =>
            by_cases hax : π.SameCycle a x
            · refine ⟨Quot.mk _ a, ?_⟩
              change (if π'.SameCycle b a then none else some (Quot.mk (permStep π) a)) = _
              have hba : ¬ π'.SameCycle b a := fun h => hnot_ab h.symm
              simp only [hba, ↓reduceIte, Option.some.injEq, quot_permStep_eq_iff]
              exact hax
            · refine ⟨Quot.mk _ x, ?_⟩
              change (if π'.SameCycle b x then none else some (Quot.mk (permStep π) x)) = _
              have hbx : ¬ π'.SameCycle b x := fun h => hax ((hsplit_a x).mpr (Or.inr h))
              simp [hbx]
    rw [Nat.card_congr (Equiv.ofBijective g hg_bij), card_option_eq]
  exact ⟨hnot_ab, hsplit_a, hother, hcard⟩

/-- Merging two distinct cycles of `π` by right-multiplying by `Equiv.swap a b`:
exact description of the resulting cycles and `numCycles (π * swap a b) + 1 = numCycles π`. -/
theorem mul_swap_sameCycle_merge {π : Equiv.Perm D} {a b : D}
    (hdiff : ¬ π.SameCycle a b) :
    let π' := π * Equiv.swap a b
    π'.SameCycle a b ∧
    (∀ x, π'.SameCycle a x ↔ π.SameCycle a x ∨ π.SameCycle b x) ∧
    (∀ x y, ¬ π.SameCycle a x → ¬ π.SameCycle b x → (π'.SameCycle x y ↔ π.SameCycle x y)) ∧
    numCycles π' + 1 = numCycles π := by
  have hne : a ≠ b := fun h => hdiff (h ▸ Equiv.Perm.SameCycle.refl π a)
  set π' := π * Equiv.swap a b
  have hπ_eq : π' * Equiv.swap a b = π := by
    simp [π', mul_assoc]
  -- First show `π'.SameCycle a b`: `π' a = π b`, and iterating `π'` around `b`'s `π`-cycle hits `b`.
  have hfin_b : ∃ m : ℕ, 0 < m ∧ π^[m] b = b :=
    ⟨orderOf π, orderOf_pos π, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  let m := Nat.find hfin_b
  have hm_spec : 0 < m ∧ π^[m] b = b := Nat.find_spec hfin_b
  have hm_min : ∀ j, 0 < j → j < m → π^[j] b ≠ b := fun j hj1 hj2 => by
    have := Nat.find_min hfin_b hj2; push Not at this; exact this hj1
  have horb : ∀ j, 1 ≤ j → j ≤ m → π'^[j] a = π^[j] b := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [π']
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hjpos (by omega)]
        have hna : π^[j] b ≠ a := fun h => hdiff (sameCycle_of_iterate h).symm
        have hnb : π^[j] b ≠ b := hm_min j hjpos (by omega)
        simp [π', Equiv.swap_apply_of_ne_of_ne hna hnb]
  have hsame' : π'.SameCycle a b :=
    sameCycle_of_iterate ((horb m hm_spec.1 le_rfl).trans hm_spec.2)
  have hres := mul_swap_sameCycle_split hsame' hne
  rw [hπ_eq] at hres
  refine ⟨hsame', hres.2.1, fun x y hax hbx => ?_, hres.2.2.2.symm⟩
  have hax' : ¬ π'.SameCycle a x := by rw [hres.2.1]; push Not; exact ⟨hax, hbx⟩
  exact (hres.2.2.1 x y hax').symm

end

end Cycles

/-! ## Orientable combinatorial maps (`OriMap`) -/

@[expose] public section

/-- An orientable combinatorial map on a finite dart type `D`: a fixed-point-free edge-pairing
involution `α` and a vertex-rotation permutation `σ`. -/
structure OriMap (D : Type*) where
  /-- Edge-pairing involution swapping the two darts of each edge. -/
  α : Equiv.Perm D
  /-- Vertex rotation permutation around each vertex. -/
  σ : Equiv.Perm D
  α_inv : ∀ x, α (α x) = x
  α_ne : ∀ x, α x ≠ x

namespace OriMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The face permutation `φ = σ * α` (so `φ x = σ (α x)`). -/
def φ (M : OriMap D) : Equiv.Perm D :=
  M.σ * M.α

/-- The dual orientable map: same edge involution `α`, vertex rotation `σ * α` (the old faces). -/
def dual (M : OriMap D) : OriMap D where
  α := M.α
  σ := M.φ
  α_inv := M.α_inv
  α_ne := M.α_ne

/-- Number of vertices (cycles of `σ`). -/
noncomputable def V (M : OriMap D) : ℕ :=
  numCycles M.σ

/-- Number of edges (cycles of `α`). -/
noncomputable def E (M : OriMap D) : ℕ :=
  numCycles M.α

/-- Number of faces (cycles of `φ = σ * α`). -/
noncomputable def F (M : OriMap D) : ℕ :=
  numCycles M.φ

/-- Euler characteristic `V - E + F`. -/
noncomputable def eulerChar (M : OriMap D) : ℤ :=
  (M.V : ℤ) - M.E + M.F

/-- One step in the dart graph of `M`: apply `σ` or `α`. -/
def step (M : OriMap D) (x y : D) : Prop :=
  y = M.σ x ∨ y = M.α x

/-- `M` is connected when `D` is nonempty and `⟨σ, α⟩` acts transitively on `D`. -/
def IsConnected (M : OriMap D) : Prop :=
  Nonempty D ∧ ∀ x y : D, Relation.EqvGen M.step x y

end OriMap

end

public section

namespace OriMap

variable {D : Type*}

lemma α_mul_α (M : OriMap D) : M.α * M.α = 1 := by
  ext x; exact M.α_inv x

lemma dual_φ (M : OriMap D) : M.dual.φ = M.σ := by
  unfold dual φ
  rw [mul_assoc, M.α_mul_α, mul_one]

lemma dual_dual (M : OriMap D) : M.dual.dual = M := by
  cases M with
  | mk α σ hinv hne =>
    dsimp [dual, φ]
    congr 1
    ext x
    simp [hinv]

lemma dual_V (M : OriMap D) : M.dual.V = M.F := rfl
lemma dual_E (M : OriMap D) : M.dual.E = M.E := rfl
lemma dual_F (M : OriMap D) : M.dual.F = M.V := by unfold F; rw [dual_φ]; rfl

lemma dual_eulerChar (M : OriMap D) : M.dual.eulerChar = M.eulerChar := by
  unfold eulerChar
  rw [dual_V, dual_E, dual_F]
  omega

lemma dual_isConnected_iff (M : OriMap D) : M.dual.IsConnected ↔ M.IsConnected := by
  have hdir : ∀ N : OriMap D, N.IsConnected → N.dual.IsConnected := by
    intro N ⟨hne, hconn⟩
    refine ⟨hne, fun x y => ?_⟩
    have hstep : ∀ a b, N.step a b → Relation.EqvGen N.dual.step a b := by
      intro a b hab
      rcases hab with rfl | rfl
      · -- `b = N.σ a = N.dual.σ (N.α a)`
        have h1 : N.dual.step a (N.α a) := Or.inr rfl
        have h2 : N.dual.step (N.α a) (N.σ a) := Or.inl (by
          change N.σ a = (N.σ * N.α) (N.α a)
          simp [N.α_inv])
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    exact eqvGen_map_eqvGen id hstep (hconn x y)
  exact ⟨fun h => M.dual_dual ▸ hdir M.dual h, hdir M⟩

/-- `2 * M.E = Fintype.card D` because `M.α` is a fixed-point-free involution. -/
lemma two_mul_E [Fintype D] [DecidableEq D] (M : OriMap D) : 2 * M.E = Fintype.card D := by
  classical
  have : Fintype (Quot (permStep M.α)) := Fintype.ofFinite _
  -- Each cycle of `M.α` has cardinality 2.
  have hfib : ∀ q : Quot (permStep M.α),
      (Finset.univ.filter fun x : D => Quot.mk (permStep M.α) x = q).card = 2 := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      have hset : (Finset.univ.filter fun y : D =>
          Quot.mk (permStep M.α) y = Quot.mk (permStep M.α) x) = {x, M.α x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, quot_permStep_eq_iff]
        constructor
        · intro h
          obtain ⟨k, hk⟩ := sameCycle_nat h.symm
          have hiter : ∀ n, M.α^[n] x = if n % 2 = 0 then x else M.α x := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Function.iterate_succ_apply', ih]
              split_ifs with h1 h2
              · omega
              · rfl
              · exact M.α_inv x
              · omega
          rw [hiter] at hk
          split_ifs at hk
          · exact Or.inl hk.symm
          · exact Or.inr hk.symm
        · rintro (rfl | rfl)
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact ⟨1, by simp [M.α_inv]⟩
      rw [hset, Finset.card_pair (M.α_ne x).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : D => Quot.mk (permStep M.α) x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  have hsum2 : ∑ q : Quot (permStep M.α),
      (Finset.univ.filter fun x : D => Quot.mk (permStep M.α) x = q).card =
      2 * Fintype.card (Quot (permStep M.α)) := by
    simp [hfib, Finset.sum_const, mul_comm]
  rw [hsum2, ← Nat.card_eq_fintype_card (α := Quot (permStep M.α))] at hsum
  exact hsum.symm

/-! ## Edge deletion (`deleteEdge`) and edge contraction (`contractEdge`) -/

section DeleteEdge

variable [DecidableEq D]

/-- The spliced permutation on `D` fixing `d` and `d' = M.α d`, obtained by removing `d` and `d'`
from their `M.σ`-cycles. -/
@[expose] def delSigmaFull (M : OriMap D) (d : D) : Equiv.Perm D :=
  let σ₁ := M.σ * Equiv.swap d (M.σ.symm d)
  σ₁ * Equiv.swap (M.α d) (σ₁.symm (M.α d))

/-- The modified involution on `D` fixing `d` and `M.α d`. -/
@[expose] def delAlphaFull (M : OriMap D) (d : D) : Equiv.Perm D :=
  M.α * Equiv.swap d (M.α d)

lemma delSigmaFull_fix_left (M : OriMap D) (d : D) :
    M.delSigmaFull d d = d := by
  unfold delSigmaFull
  set σ₁ := M.σ * Equiv.swap d (M.σ.symm d)
  have hσ₁d : σ₁ d = d := by simp [σ₁]
  have hσ₁_symm_d : σ₁.symm d = d := σ₁.injective (by simpa using hσ₁d.symm)
  have hne1 : d ≠ M.α d := (M.α_ne d).symm
  have hne2 : d ≠ σ₁.symm (M.α d) := fun h => hne1 (by
    have := congrArg σ₁ h; simpa [hσ₁d] using this)
  simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hσ₁d]

lemma delSigmaFull_fix_right (M : OriMap D) (d : D) :
    M.delSigmaFull d (M.α d) = M.α d := by
  unfold delSigmaFull
  set σ₁ := M.σ * Equiv.swap d (M.σ.symm d)
  simp

lemma delAlphaFull_fix_left (M : OriMap D) (d : D) :
    M.delAlphaFull d d = d := by
  simp [delAlphaFull, M.α_inv]

lemma delAlphaFull_fix_right (M : OriMap D) (d : D) :
    M.delAlphaFull d (M.α d) = M.α d := by
  simp [delAlphaFull]

lemma delAlphaFull_other (M : OriMap D) (d x : D) (hx1 : x ≠ d) (hx2 : x ≠ M.α d) :
    M.delAlphaFull d x = M.α x := by
  simp [delAlphaFull, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- The remaining darts after deleting edge `{d, M.α d}`. -/
abbrev DelDart (M : OriMap D) (d : D) :=
  {x : D // x ≠ d ∧ x ≠ M.α d}

/-- Restrict a permutation `π` fixing both `d` and `M.α d` to `DelDart M d`. -/
@[expose] def restrictPair (M : OriMap D) (d : D) (π : Equiv.Perm D)
    (h1 : π d = d) (h2 : π (M.α d) = M.α d) : Equiv.Perm (M.DelDart d) where
  toFun a := ⟨π a.1,
    fun heq => a.2.1 (π.injective (heq.trans h1.symm)),
    fun heq => a.2.2 (π.injective (heq.trans h2.symm))⟩
  invFun a := ⟨π.symm a.1,
    fun heq => a.2.1 (by have := congrArg π heq; simpa [h1] using this),
    fun heq => a.2.2 (by have := congrArg π heq; simpa [h2] using this)⟩
  left_inv a := Subtype.ext (π.symm_apply_apply a.1)
  right_inv a := Subtype.ext (π.apply_symm_apply a.1)

variable [Fintype D]

lemma numCycles_restrictPair (M : OriMap D) (d : D) (π : Equiv.Perm D)
    (h1 : π d = d) (h2 : π (M.α d) = M.α d) :
    numCycles (M.restrictPair d π h1 h2) + 2 = numCycles π := by
  let π₁ := restrictFixed π h1
  let d' : {x : D // x ≠ d} := ⟨M.α d, M.α_ne d⟩
  have h2' : π₁ d' = d' := Subtype.ext h2
  let e : M.DelDart d ≃ {y : {x : D // x ≠ d} // y ≠ d'} :=
    { toFun := fun a => ⟨⟨a.1, a.2.1⟩, fun h => a.2.2 (congrArg Subtype.val h)⟩
      invFun := fun b => ⟨b.1.1, b.1.2, fun h => b.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcongr : numCycles (M.restrictPair d π h1 h2) = numCycles (restrictFixed π₁ h2') :=
    numCycles_congr e _ _ (fun _ => rfl)
  have hstep1 := numCycles_restrictFixed π₁ h2'
  have hstep2 := numCycles_restrictFixed π h1
  dsimp only [π₁] at hstep1 hcongr
  omega

lemma restrictPair_sameCycle_iff (M : OriMap D) (d : D) (π : Equiv.Perm D)
    (h1 : π d = d) (h2 : π (M.α d) = M.α d) (a b : M.DelDart d) :
    (M.restrictPair d π h1 h2).SameCycle a b ↔ π.SameCycle a.1 b.1 := by
  have hiter : ∀ k : ℕ, ((M.restrictPair d π h1 h2)^[k] a).1 = π^[k] a.1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg π ih
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_nat h
    have := congrArg Subtype.val hk; rw [hiter] at this
    exact sameCycle_of_iterate this
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_nat h
    exact sameCycle_of_iterate (Subtype.ext (by rw [hiter]; exact hk))

/-- Delete edge `{d, M.α d}` from `M`, splicing `σ` across `d` and `M.α d`. -/
@[expose] def deleteEdge (M : OriMap D) (d : D) : OriMap (M.DelDart d) where
  α := M.restrictPair d (M.delAlphaFull d) (M.delAlphaFull_fix_left d) (M.delAlphaFull_fix_right d)
  σ := M.restrictPair d (M.delSigmaFull d) (M.delSigmaFull_fix_left d) (M.delSigmaFull_fix_right d)
  α_inv a := Subtype.ext (by
    change M.delAlphaFull d (M.delAlphaFull d a.1) = a.1
    rw [M.delAlphaFull_other d a.1 a.2.1 a.2.2]
    have h1 : M.α a.1 ≠ d := fun h => a.2.2 (by rw [← M.α_inv a.1, h])
    have h2 : M.α a.1 ≠ M.α d := fun h => a.2.1 (M.α.injective h)
    rw [M.delAlphaFull_other d (M.α a.1) h1 h2, M.α_inv])
  α_ne a := fun h => by
    have hv := congrArg Subtype.val h
    change M.delAlphaFull d a.1 = a.1 at hv
    rw [M.delAlphaFull_other d a.1 a.2.1 a.2.2] at hv
    exact M.α_ne a.1 hv

omit [Fintype D] in
lemma deleteEdge_φ_eq (M : OriMap D) (d : D) :
    (M.deleteEdge d).φ =
      M.restrictPair d (M.delSigmaFull d * M.delAlphaFull d)
        (by simp [M.delAlphaFull_fix_left, M.delSigmaFull_fix_left])
        (by simp [M.delAlphaFull_fix_right, M.delSigmaFull_fix_right]) := by
  ext a; rfl

/-- Key algebraic properties of deleting a non-bridge edge (`¬ M.φ.SameCycle d (M.α d)`) in a
connected orientable map with `2 < Fintype.card D`. -/
theorem deleteEdge_nonbridge_spec {M : OriMap D} (hconn : M.IsConnected) {d : D}
    (hnb : ¬ M.φ.SameCycle d (M.α d)) (hcard : 2 < Fintype.card D) :
    (M.deleteEdge d).IsConnected ∧
    (M.deleteEdge d).V = M.V ∧
    (M.deleteEdge d).E + 1 = M.E ∧
    (M.deleteEdge d).F + 1 = M.F ∧
    (M.deleteEdge d).eulerChar = M.eulerChar ∧
    (∀ a b : M.DelDart d, (M.deleteEdge d).σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1) ∧
    (∀ a b : M.DelDart d, (M.deleteEdge d).φ.SameCycle a b ↔
      M.φ.SameCycle a.1 b.1 ∨
      (M.φ.SameCycle d a.1 ∧ M.φ.SameCycle (M.α d) b.1) ∨
      (M.φ.SameCycle (M.α d) a.1 ∧ M.φ.SameCycle d b.1)) := by
  set d' := M.α d
  have hd_ne : d ≠ d' := (M.α_ne d).symm
  have hσd_ne : M.σ d ≠ d := fun h => hnb (by
    have h1 : M.φ d' = d := by change M.σ (M.α (M.α d)) = d; rw [M.α_inv, h]
    exact (h1 ▸ sameCycle_step M.φ d').symm)
  have hσd'_ne : M.σ d' ≠ d' := fun h => hnb (by
    have h1 : M.φ d = d' := by change M.σ (M.α d) = d'; exact h
    exact h1 ▸ sameCycle_step M.φ d)
  have hnot_2cyc : ¬ (M.σ d = d' ∧ M.σ d' = d) := by
    rintro ⟨h1, h2⟩
    have hiff : ∀ x y, Relation.EqvGen M.step x y → ((x = d ∨ x = d') ↔ (y = d ∨ y = d')) := by
      intro x y hxy
      induction hxy with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel a b hab =>
        rcases hab with rfl | rfl
        · constructor
          · rintro (rfl | rfl); exact Or.inr h1; exact Or.inl h2
          · rintro (h | h)
            · exact Or.inr (M.σ.injective (h.trans h2.symm))
            · exact Or.inl (M.σ.injective (h.trans h1.symm))
        · constructor
          · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_inv d)
          · rintro (h | h)
            · exact Or.inr (M.α.injective (h.trans (M.α_inv d).symm))
            · exact Or.inl (M.α.injective h)
    have hsub : (Finset.univ : Finset D) ⊆ {d, d'} := fun x _ => by
      have := (hiff d x (hconn.2 d x)).mp (Or.inl rfl)
      simpa using this
    have hle := Finset.card_le_card hsub
    have h2 : ({d, d'} : Finset D).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ] at hle
    omega
  -- Step 1: Analyze `σ₁ = M.σ * swap d (M.σ⁻¹ d)` and `σ₂ = M.delSigmaFull d`.
  set σ₁ : Equiv.Perm D := M.σ * Equiv.swap d (M.σ.symm d)
  have h1_ne : d ≠ M.σ.symm d := fun h => hσd_ne (by simpa using congrArg M.σ h)
  have h1_same : M.σ.SameCycle d (M.σ.symm d) := ⟨-1, by simp⟩
  have hsp1 := mul_swap_sameCycle_split h1_same h1_ne
  change ¬ σ₁.SameCycle d (M.σ.symm d) ∧ _ at hsp1
  have hσ₁d : σ₁ d = d := by simp [σ₁]
  have hσ₁_same_iff : ∀ x y, x ≠ d → y ≠ d → (σ₁.SameCycle x y ↔ M.σ.SameCycle x y) := by
    intro x y hxd hyd
    have hx_not_d : ¬ σ₁.SameCycle d x := fun h => by
      obtain ⟨k, hk⟩ := sameCycle_nat h
      have hfix : ∀ n, σ₁^[n] d = d := fun n => by
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hσ₁d]
      rw [hfix] at hk; exact hxd hk.symm
    have hy_not_d : ¬ σ₁.SameCycle d y := fun h => by
      obtain ⟨k, hk⟩ := sameCycle_nat h
      have hfix : ∀ n, σ₁^[n] d = d := fun n => by
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hσ₁d]
      rw [hfix] at hk; exact hyd hk.symm
    by_cases hdx : M.σ.SameCycle d x
    · have hx' : σ₁.SameCycle (M.σ.symm d) x := (hsp1.2.1 x |>.mp hdx).resolve_left hx_not_d
      constructor
      · intro hxy
        exact hdx.symm.trans ((hsp1.2.1 y).mpr (Or.inr (hx'.trans hxy)))
      · intro hxy
        have hy' : σ₁.SameCycle (M.σ.symm d) y :=
          (hsp1.2.1 y |>.mp (hdx.trans hxy)).resolve_left hy_not_d
        exact hx'.symm.trans hy'
    · exact hsp1.2.2.1 x y hdx
  -- Step 2: Analyze `σ₂ = σ₁ * swap d' (σ₁⁻¹ d') = M.delSigmaFull d`.
  have hσ₁d'_ne : σ₁ d' ≠ d' := by
    intro heq
    by_cases hd'_eq : d' = M.σ.symm d
    · have h1 : M.σ d' = d := by rw [hd'_eq]; simp
      have h2 : M.σ d = d' := by simpa [σ₁, hd'_eq] using heq
      exact hnot_2cyc ⟨h2, h1⟩
    · have : σ₁ d' = M.σ d' := by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hd_ne.symm hd'_eq]
      exact hσd'_ne (this.symm.trans heq)
  have h2_ne : d' ≠ σ₁.symm d' := fun h => hσ₁d'_ne (by simpa using congrArg σ₁ h)
  have h2_same : σ₁.SameCycle d' (σ₁.symm d') := ⟨-1, by simp⟩
  have hsp2 := mul_swap_sameCycle_split h2_same h2_ne
  have hσ₂_eq : σ₁ * Equiv.swap d' (σ₁.symm d') = M.delSigmaFull d := rfl
  rw [hσ₂_eq] at hsp2
  have hσ₂_same_iff : ∀ a b : M.DelDart d,
      (M.delSigmaFull d).SameCycle a.1 b.1 ↔ M.σ.SameCycle a.1 b.1 := by
    intro a b
    have hfix_d' : ∀ n, (M.delSigmaFull d)^[n] d' = d' := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, M.delSigmaFull_fix_right d]
    have ha_not : ¬ (M.delSigmaFull d).SameCycle d' a.1 := fun h => by
      obtain ⟨k, hk⟩ := sameCycle_nat h; rw [hfix_d'] at hk; exact a.2.2 hk.symm
    have hb_not : ¬ (M.delSigmaFull d).SameCycle d' b.1 := fun h => by
      obtain ⟨k, hk⟩ := sameCycle_nat h; rw [hfix_d'] at hk; exact b.2.2 hk.symm
    rw [← hσ₁_same_iff a.1 b.1 a.2.1 b.2.1]
    by_cases hda : σ₁.SameCycle d' a.1
    · have ha' : (M.delSigmaFull d).SameCycle (σ₁.symm d') a.1 :=
        (hsp2.2.1 a.1 |>.mp hda).resolve_left ha_not
      constructor
      · intro hab
        exact hda.symm.trans ((hsp2.2.1 b.1).mpr (Or.inr (ha'.trans hab)))
      · intro hab
        have hb' : (M.delSigmaFull d).SameCycle (σ₁.symm d') b.1 :=
          (hsp2.2.1 b.1 |>.mp (hda.trans hab)).resolve_left hb_not
        exact ha'.symm.trans hb'
    · exact hsp2.2.2.1 a.1 b.1 hda
  have hV_eq : (M.deleteEdge d).V = M.V := by
    change numCycles (M.restrictPair d (M.delSigmaFull d)
      (M.delSigmaFull_fix_left d) (M.delSigmaFull_fix_right d)) = numCycles M.σ
    have hr := M.numCycles_restrictPair d (M.delSigmaFull d)
      (M.delSigmaFull_fix_left d) (M.delSigmaFull_fix_right d)
    have h1 : numCycles σ₁ = numCycles M.σ + 1 := hsp1.2.2.2
    have h2 : numCycles (M.delSigmaFull d) = numCycles σ₁ + 1 := hsp2.2.2.2
    omega
  have hE_eq : (M.deleteEdge d).E + 1 = M.E := by
    have h1 := M.two_mul_E
    have h2 := (M.deleteEdge d).two_mul_E
    have hcard_del : Fintype.card (M.DelDart d) + 2 = Fintype.card D := by
      have hset : (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ d').card + 2 = Fintype.card D := by
        have hunion : Finset.univ = (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ d') ∪ {d, d'} := by
          ext x; simp; tauto
        have hdisj : Disjoint (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ d') {d, d'} := by
          rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> tauto
        have hc := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hd_ne, Finset.card_univ] at hc
        omega
      rwa [Fintype.card_subtype]
    omega
  -- Step 3: Analyze `φ_full := M.delSigmaFull d * M.delAlphaFull d` via 3 transpositions from `M.φ`!
  set φ_full := M.delSigmaFull d * M.delAlphaFull d
  have hswap_conj : ∀ (a b : D), Equiv.swap a b * M.α = M.α * Equiv.swap (M.α a) (M.α b) := by
    intro a b; ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : M.α x = a
    · have hx : x = M.α a := by rw [← h1, M.α_inv]
      rw [h1, hx, Equiv.swap_apply_left, Equiv.swap_apply_left, M.α_inv]
    · by_cases h2 : M.α x = b
      · have hx : x = M.α b := by rw [← h2, M.α_inv]
        rw [h2, hx, Equiv.swap_apply_right, Equiv.swap_apply_right, M.α_inv]
      · have hx1 : x ≠ M.α a := fun h => h1 (by rw [h, M.α_inv])
        have hx2 : x ≠ M.α b := fun h => h2 (by rw [h, M.α_inv])
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hφ_full_eq : φ_full =
      M.φ * Equiv.swap d' (M.φ.symm d) * Equiv.swap d (M.α (σ₁.symm d')) * Equiv.swap d d' := by
    have hα_symm : M.α (M.σ.symm d) = M.φ.symm d := by
      apply M.φ.injective
      simp [φ, M.α_inv]
    calc
      φ_full = M.σ * Equiv.swap d (M.σ.symm d) * Equiv.swap d' (σ₁.symm d') * (M.α * Equiv.swap d d') := rfl
      _ = M.σ * Equiv.swap d (M.σ.symm d) * (Equiv.swap d' (σ₁.symm d') * M.α) * Equiv.swap d d' := by
          simp [mul_assoc]
      _ = M.σ * (Equiv.swap d (M.σ.symm d) * M.α) * Equiv.swap (M.α d') (M.α (σ₁.symm d')) * Equiv.swap d d' := by
          rw [hswap_conj]; simp [mul_assoc]
      _ = (M.σ * M.α) * Equiv.swap (M.α d) (M.α (M.σ.symm d)) * Equiv.swap d (M.α (σ₁.symm d')) * Equiv.swap d d' := by
          rw [hswap_conj, M.α_inv]; simp [mul_assoc]
      _ = M.φ * Equiv.swap d' (M.φ.symm d) * Equiv.swap d (M.α (σ₁.symm d')) * Equiv.swap d d' := by
          rw [hα_symm]; rfl
  -- Compute `φ₁ := M.φ * swap d' (M.φ⁻¹ d)` (merges the two cycles of `d` and `d'`).
  set p := M.φ.symm d
  have hp_same : M.φ.SameCycle d p := ⟨-1, by simp [p]⟩
  have hdiff_d'p : ¬ M.φ.SameCycle d' p := fun h => hnb (hp_same.trans h.symm)
  set φ₁ := M.φ * Equiv.swap d' p
  have hmg1 := mul_swap_sameCycle_merge hdiff_d'p
  change φ₁.SameCycle d' p ∧ _ at hmg1
  -- Next compute `φ₂ := φ₁ * swap d q'` where `q' = M.α (σ₁⁻¹ d')`.
  set q' := M.α (σ₁.symm d')
  have hφ₁_d' : φ₁ d' = d := by simp [φ₁, p]
  have hφ₁_q' : φ₁ q' = d' := by
    by_cases hcase : M.σ.symm d' = d
    · have hσd_d' : M.σ d = d' := by rw [← hcase]; simp
      have hσ₁_symm : σ₁.symm d' = M.σ.symm d := by
        apply σ₁.injective; simp [σ₁, hσd_d']
      have hq'p : q' = p := by
        dsimp [q', p]; rw [hσ₁_symm]
        apply M.φ.injective; simp [φ, M.α_inv]
      rw [hq'p]
      simp only [φ₁, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
        φ, d', M.α_inv, hσd_d']
    · have hσ₁_symm : σ₁.symm d' = M.σ.symm d' := by
        apply σ₁.injective
        have hne_a : M.σ.symm d' ≠ d := hcase
        have hne_b : M.σ.symm d' ≠ M.σ.symm d := fun h => hd_ne (M.σ.symm.injective h).symm
        simp [σ₁, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
      have hq'eq : q' = M.φ.symm d' := by
        dsimp [q']; rw [hσ₁_symm]
        apply M.φ.injective; simp [φ, M.α_inv]
      have hq'ne1 : q' ≠ d' := by
        intro h; rw [hq'eq] at h
        have hφd' : M.φ d' = d' := M.φ.symm.injective (by simpa using h.symm)
        have hσd : M.σ d = d' := by
          change M.σ (M.α (M.α d)) = d' at hφd'
          rwa [M.α_inv] at hφd'
        exact hcase (M.σ.injective (by simp [hσd]))
      have hq'ne2 : q' ≠ p := fun h => hd_ne (by
        have := congrArg M.φ (hq'eq.symm.trans h)
        simpa [p] using this.symm)
      dsimp only [φ₁]
      rw [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hq'ne1 hq'ne2, hq'eq, Equiv.apply_symm_apply]
  have hφ₁_same_dq' : φ₁.SameCycle d q' :=
    (hφ₁_d' ▸ sameCycle_step φ₁ d').symm.trans (hφ₁_q' ▸ sameCycle_step φ₁ q').symm
  have hd_ne_q' : d ≠ q' := fun h => by
    have : σ₁.symm d' = d' := by
      have := congrArg M.α h
      simpa [q', M.α_inv] using this.symm
    exact h2_ne this.symm
  set φ₂ := φ₁ * Equiv.swap d q'
  have hsp_φ2 := mul_swap_sameCycle_split hφ₁_same_dq' hd_ne_q'
  change ¬ φ₂.SameCycle d q' ∧ _ at hsp_φ2
  have hφ₂_d : φ₂ d = d' := by simp [φ₂, hφ₁_q']
  have hφ₂_d' : φ₂ d' = d := by
    have hd'_ne_q' : d' ≠ q' := fun h => by
      have := congrArg φ₁ h
      rw [hφ₁_d', hφ₁_q'] at this
      exact hd_ne this
    simp [φ₂, Equiv.swap_apply_of_ne_of_ne hd_ne.symm hd'_ne_q', hφ₁_d']
  have hφ₂_same_dd' : φ₂.SameCycle d d' := hφ₂_d ▸ sameCycle_step φ₂ d
  have hsp_φ3 := mul_swap_sameCycle_split hφ₂_same_dd' hd_ne
  have hφ₃_eq : φ₂ * Equiv.swap d d' = φ_full := hφ_full_eq.symm
  rw [hφ₃_eq] at hsp_φ3
  have hF_eq : (M.deleteEdge d).F + 1 = M.F := by
    unfold F
    rw [deleteEdge_φ_eq]
    have hr := M.numCycles_restrictPair d φ_full
      (by simp [φ_full, M.delAlphaFull_fix_left, M.delSigmaFull_fix_left])
      (by simp [φ_full, M.delAlphaFull_fix_right, M.delSigmaFull_fix_right])
    have h1 : numCycles φ₁ + 1 = numCycles M.φ := hmg1.2.2.2
    have h2 : numCycles φ₂ = numCycles φ₁ + 1 := hsp_φ2.2.2.2
    have h3 : numCycles φ_full = numCycles φ₂ + 1 := hsp_φ3.2.2.2
    change numCycles (M.restrictPair d φ_full _ _) + 1 = numCycles M.φ
    omega
  have hχ_eq : (M.deleteEdge d).eulerChar = M.eulerChar := by
    unfold eulerChar; omega
  -- Characterize `φ_full.SameCycle` on `M.DelDart d`:
  -- In `φ₂`, `{d, d'}` is a 2-cycle (`φ₂ d = d'`, `φ₂ d' = d`), and `φ_full = φ₂ * swap d d'` fixes `d, d'`
  -- and leaves EVERY cycle outside `{d, d'}` identical to `φ₂`!
  -- And in `φ₁`, the cycle of `d` (which is the merged cycle of `d` and `d'` in `M.φ`) splits in `φ₂`
  -- into `{d, d'}` and `q'`'s cycle!
  have hφ_full_same : ∀ a b : M.DelDart d, φ_full.SameCycle a.1 b.1 ↔
      M.φ.SameCycle a.1 b.1 ∨
      (M.φ.SameCycle d a.1 ∧ M.φ.SameCycle d' b.1) ∨
      (M.φ.SameCycle d' a.1 ∧ M.φ.SameCycle d b.1) := by
    have h2cyc_dd' : ∀ x, φ₂.SameCycle d x ↔ x = d ∨ x = d' := by
      intro x
      constructor
      · intro hx
        obtain ⟨n, rfl⟩ := sameCycle_nat hx
        have hiter : ∀ k, φ₂^[k] d = if k % 2 = 0 then d else d' := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih]
            split_ifs with h1 h2
            · omega
            · exact hφ₂_d
            · exact hφ₂_d'
            · omega
        rw [hiter]; split_ifs <;> simp
      · rintro (rfl | rfl)
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact hφ₂_same_dd'
    intro a b
    have hnot_da : ¬ φ₂.SameCycle d a.1 := by rw [h2cyc_dd']; push Not; exact a.2
    have hnot_db : ¬ φ₂.SameCycle d b.1 := by rw [h2cyc_dd']; push Not; exact b.2
    rw [hsp_φ3.2.2.1 a.1 b.1 hnot_da]
    have hφ₁_d_iff : ∀ x, φ₁.SameCycle d x ↔ M.φ.SameCycle d x ∨ M.φ.SameCycle d' x := by
      intro x
      have hdd' : φ₁.SameCycle d d' := (hφ₁_d' ▸ sameCycle_step φ₁ d').symm
      rw [show φ₁.SameCycle d x ↔ φ₁.SameCycle d' x from
        ⟨fun h => hdd'.symm.trans h, fun h => hdd'.trans h⟩, hmg1.2.1 x]
      have : M.φ.SameCycle p x ↔ M.φ.SameCycle d x :=
        ⟨fun h => hp_same.trans h, fun h => hp_same.symm.trans h⟩
      rw [this, or_comm]
    by_cases ha_in : φ₁.SameCycle d a.1
    · have ha_q' : φ₂.SameCycle q' a.1 := (hsp_φ2.2.1 a.1 |>.mp ha_in).resolve_left hnot_da
      have ha_M : M.φ.SameCycle d a.1 ∨ M.φ.SameCycle d' a.1 := (hφ₁_d_iff a.1).mp ha_in
      constructor
      · intro hab
        have hb_in : φ₁.SameCycle d b.1 := (hsp_φ2.2.1 b.1).mpr (Or.inr (ha_q'.trans hab))
        have hb_M := (hφ₁_d_iff b.1).mp hb_in
        rcases ha_M with ha1 | ha2 <;> rcases hb_M with hb1 | hb2
        · exact Or.inl (ha1.symm.trans hb1)
        · exact Or.inr (Or.inl ⟨ha1, hb2⟩)
        · exact Or.inr (Or.inr ⟨ha2, hb1⟩)
        · exact Or.inl (ha2.symm.trans hb2)
      · intro hor
        have hb_M : M.φ.SameCycle d b.1 ∨ M.φ.SameCycle d' b.1 := by
          rcases hor with hab | ⟨_, hb2⟩ | ⟨_, hb1⟩
          · exact ha_M.imp (fun h => h.trans hab) (fun h => h.trans hab)
          · exact Or.inr hb2
          · exact Or.inl hb1
        have hb_in : φ₁.SameCycle d b.1 := (hφ₁_d_iff b.1).mpr hb_M
        have hb_q' : φ₂.SameCycle q' b.1 := (hsp_φ2.2.1 b.1 |>.mp hb_in).resolve_left hnot_db
        exact ha_q'.symm.trans hb_q'
    · have ha_not_M : ¬ M.φ.SameCycle d a.1 ∧ ¬ M.φ.SameCycle d' a.1 := by
        simpa [hφ₁_d_iff] using ha_in
      have ha_not_p : ¬ M.φ.SameCycle p a.1 := fun h => ha_not_M.1 (hp_same.trans h)
      rw [hsp_φ2.2.2.1 a.1 b.1 ha_in, hmg1.2.2.1 a.1 b.1 ha_not_M.2 ha_not_p]
      simp [ha_not_M.1, ha_not_M.2]
  -- Step 4: Connectivity of `M.deleteEdge d`!
  have hdel_conn : (M.deleteEdge d).IsConnected := by
    have hne : Nonempty (M.DelDart d) := by
      have : ∃ x : D, x ≠ d ∧ x ≠ d' := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset D) ⊆ {d, d'} := fun x _ => by
          by_cases hx : x = d
          · simp [hx]
          · simp [hall x hx]
        have := Finset.card_le_card hsub
        have h2 : ({d, d'} : Finset D).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ] at this
        omega
      obtain ⟨x, hx⟩ := this
      exact ⟨⟨x, hx⟩⟩
    refine ⟨hne, fun a b => ?_⟩
    have hσ_eqv : ∀ u v : M.DelDart d, M.σ.SameCycle u.1 v.1 →
        Relation.EqvGen (M.deleteEdge d).step u v := by
      intro u v huv
      have huv' : (M.deleteEdge d).σ.SameCycle u v :=
        (M.restrictPair_sameCycle_iff d (M.delSigmaFull d)
          (M.delSigmaFull_fix_left d) (M.delSigmaFull_fix_right d) u v).mpr
          ((hσ₂_same_iff u v).mpr huv)
      exact eqvGen_map_eqvGen (s := (M.deleteEdge d).step) id
        (fun _ _ h => Relation.EqvGen.rel _ _ (Or.inl h)) (sameCycle_iff_eqvGen.mp huv')
    have hφ_eqv : ∀ u v : M.DelDart d, (M.deleteEdge d).φ.SameCycle u v →
        Relation.EqvGen (M.deleteEdge d).step u v := by
      intro u v huv
      have hstep_φ : ∀ x y : M.DelDart d, permStep (M.deleteEdge d).φ x y →
          Relation.EqvGen (M.deleteEdge d).step x y := by
        intro x y hxy
        subst hxy
        exact Relation.EqvGen.trans _ ((M.deleteEdge d).α x) _
          (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl))
      exact eqvGen_map_eqvGen id hstep_φ (sameCycle_iff_eqvGen.mp huv)
    -- Map every `x : D` to a representative `rep x : M.DelDart d` in the same `M.σ`-cycle!
    have hrep_ex : ∀ x : D, ∃ r : M.DelDart d, M.σ.SameCycle x r.1 := by
      intro x
      by_cases hx : x ≠ d ∧ x ≠ d'
      · exact ⟨⟨x, hx⟩, Equiv.Perm.SameCycle.refl _ _⟩
      · -- `x ∈ {d, d'}`: since `M.σ x ≠ x` and `{d, d'}` is not a 2-cycle, either `M.σ x` or `M.σ (M.σ x)` is in `DelDart`!
        have hx' : x = d ∨ x = d' := by tauto
        rcases hx' with hxd | hxd'
        · subst x
          by_cases h1 : M.σ d = d'
          · have h2 : M.σ d' ≠ d := fun h => hnot_2cyc ⟨h1, h⟩
            exact ⟨⟨M.σ d', h2, hσd'_ne⟩, (h1 ▸ sameCycle_step M.σ d).trans (sameCycle_step M.σ d')⟩
          · exact ⟨⟨M.σ d, hσd_ne, h1⟩, sameCycle_step M.σ d⟩
        · subst x
          by_cases h1 : M.σ d' = d
          · have h2 : M.σ d ≠ d' := fun h => hnot_2cyc ⟨h, h1⟩
            exact ⟨⟨M.σ d, hσd_ne, h2⟩, (h1 ▸ sameCycle_step M.σ d').trans (sameCycle_step M.σ d)⟩
          · exact ⟨⟨M.σ d', h1, hσd'_ne⟩, sameCycle_step M.σ d'⟩
    choose rep hrep using hrep_ex
    have hrep_dd' : Relation.EqvGen (M.deleteEdge d).step (rep d) (rep d') := by
      by_cases h1 : M.σ d = d'
      · exact hσ_eqv _ _ ((hrep d).symm.trans ((h1 ▸ sameCycle_step M.σ d).trans (hrep d')))
      · by_cases h2 : M.σ d' = d
        · exact hσ_eqv _ _ ((hrep d).symm.trans ((h2 ▸ sameCycle_step M.σ d').symm.trans (hrep d')))
        · let u₁ : M.DelDart d := ⟨M.σ d, hσd_ne, h1⟩
          let u₂ : M.DelDart d := ⟨M.σ d', h2, hσd'_ne⟩
          have hu₁_σ : M.σ.SameCycle (rep d).1 u₁.1 := (hrep d).symm.trans (sameCycle_step M.σ d)
          have hu₂_σ : M.σ.SameCycle u₂.1 (rep d').1 :=
            (sameCycle_step M.σ d').symm.trans (hrep d')
          have hu₁_φ : M.φ.SameCycle d' u₁.1 := ⟨1, by change M.σ (M.α (M.α d)) = M.σ d; rw [M.α_inv]⟩
          have hu₂_φ : M.φ.SameCycle d u₂.1 := ⟨1, by change M.σ (M.α d) = M.σ d'; rfl⟩
          have hu₁₂ : (M.deleteEdge d).φ.SameCycle u₁ u₂ := by
            rw [deleteEdge_φ_eq, M.restrictPair_sameCycle_iff, hφ_full_same]
            exact Or.inr (Or.inr ⟨hu₁_φ, hu₂_φ⟩)
          exact Relation.EqvGen.trans _ u₁ _ (hσ_eqv _ _ hu₁_σ)
            (Relation.EqvGen.trans _ u₂ _ (hφ_eqv _ _ hu₁₂) (hσ_eqv _ _ hu₂_σ))
    have hstep_lift : ∀ x y : D, M.step x y →
        Relation.EqvGen (M.deleteEdge d).step (rep x) (rep y) := by
      intro x y hxy
      rcases hxy with rfl | rfl
      · exact hσ_eqv _ _ ((hrep x).symm.trans ((sameCycle_step M.σ x).trans (hrep (M.σ x))))
      · by_cases hx1 : x = d
        · subst hx1; exact hrep_dd'
        · by_cases hx2 : x = d'
          · subst hx2; rw [show M.α d' = d from M.α_inv d]; exact hrep_dd'.symm
          · let ux : M.DelDart d := ⟨x, hx1, hx2⟩
            have hux_α : (M.deleteEdge d).α ux = ⟨M.α x,
                fun h => hx2 (by rw [← M.α_inv x, h]), fun h => hx1 (M.α.injective h)⟩ := by
              apply Subtype.ext; exact M.delAlphaFull_other d x hx1 hx2
            have h1 := hσ_eqv (rep x) ux (hrep x).symm
            have h2 : Relation.EqvGen (M.deleteEdge d).step ux ((M.deleteEdge d).α ux) :=
              Relation.EqvGen.rel _ _ (Or.inr rfl)
            have h3 := hσ_eqv ((M.deleteEdge d).α ux) (rep (M.α x)) (by
              rw [hux_α]; exact hrep (M.α x))
            exact Relation.EqvGen.trans _ ux _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
    have hmain := eqvGen_map_eqvGen rep hstep_lift (hconn.2 a.1 b.1)
    exact Relation.EqvGen.trans _ (rep a.1) _ (hσ_eqv a (rep a.1) (hrep a.1))
      (Relation.EqvGen.trans _ (rep b.1) _ hmain (hσ_eqv (rep b.1) b (hrep b.1).symm))
  refine ⟨hdel_conn, hV_eq, hE_eq, hF_eq, hχ_eq, ?_, ?_⟩
  · intro a b
    change (M.restrictPair d (M.delSigmaFull d)
      (M.delSigmaFull_fix_left d) (M.delSigmaFull_fix_right d)).SameCycle a b ↔ _
    rw [M.restrictPair_sameCycle_iff, hσ₂_same_iff]
  · intro a b
    rw [deleteEdge_φ_eq, M.restrictPair_sameCycle_iff, hφ_full_same]

/-- Contract edge `{d, M.α d}`: dual of deleting `{d, M.α d}` in `M.dual`. -/
@[expose] def contractEdge (M : OriMap D) (d : D) : OriMap (M.DelDart d) :=
  (M.dual.deleteEdge d).dual

/-- Key algebraic properties of contracting a non-loop edge (`¬ M.σ.SameCycle d (M.α d)`) in a
connected orientable map with `2 < Fintype.card D`. -/
theorem contractEdge_nonloop_spec {M : OriMap D} (hconn : M.IsConnected) {d : D}
    (hnl : ¬ M.σ.SameCycle d (M.α d)) (hcard : 2 < Fintype.card D) :
    (M.contractEdge d).IsConnected ∧
    (M.contractEdge d).V + 1 = M.V ∧
    (M.contractEdge d).E + 1 = M.E ∧
    (M.contractEdge d).F = M.F ∧
    (M.contractEdge d).eulerChar = M.eulerChar ∧
    (∀ a b : M.DelDart d, (M.contractEdge d).σ.SameCycle a b ↔
      M.σ.SameCycle a.1 b.1 ∨
      (M.σ.SameCycle d a.1 ∧ M.σ.SameCycle (M.α d) b.1) ∨
      (M.σ.SameCycle (M.α d) a.1 ∧ M.σ.SameCycle d b.1)) ∧
    (∀ a b : M.DelDart d, (M.contractEdge d).φ.SameCycle a b ↔ M.φ.SameCycle a.1 b.1) := by
  have hnb : ¬ M.dual.φ.SameCycle d (M.dual.α d) := by
    rw [M.dual_φ]; exact hnl
  have hspec := deleteEdge_nonbridge_spec (M := M.dual) (M.dual_isConnected_iff.mpr hconn) hnb hcard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (dual_isConnected_iff _).mpr hspec.1
  · change (M.dual.deleteEdge d).dual.V + 1 = M.V
    rw [dual_V, ← M.dual_F]; exact hspec.2.2.2.1
  · change (M.dual.deleteEdge d).dual.E + 1 = M.E
    rw [dual_E, ← M.dual_E]; exact hspec.2.2.1
  · change (M.dual.deleteEdge d).dual.F = M.F
    rw [dual_F, ← M.dual_V]; exact hspec.2.1
  · change (M.dual.deleteEdge d).dual.eulerChar = M.eulerChar
    rw [dual_eulerChar, hspec.2.2.2.2.1, M.dual_eulerChar]
  · intro a b
    have h := hspec.2.2.2.2.2.2 a b
    change (M.dual.deleteEdge d).φ.SameCycle a b ↔ _
    rw [h, M.dual_φ]; rfl
  · intro a b
    have h := hspec.2.2.2.2.2.1 a b
    change (M.dual.deleteEdge d).dual.φ.SameCycle a b ↔ _
    rw [dual_φ, h]; rfl

end DeleteEdge

/-! ## Basic structural lemmas on `OriMap` -/

/-- If a connected orientable map has `F ≥ 2`, some edge is a non-bridge (`¬ M.φ.SameCycle d (M.α d)`). -/
theorem exists_nonbridge_of_one_lt_F [Fintype D] [DecidableEq D] {M : OriMap D}
    (hconn : M.IsConnected) (hF : 1 < M.F) :
    ∃ d : D, ¬ M.φ.SameCycle d (M.α d) := by
  by_contra hall
  push Not at hall
  -- Then both `M.α` and `M.σ` preserve `M.φ`-cycles!
  have hpres : ∀ x y : D, M.step x y → M.φ.SameCycle x y := by
    intro x y hxy
    rcases hxy with rfl | rfl
    · have h1 : M.φ.SameCycle x (M.α x) := hall x
      have h2 : M.φ.SameCycle (M.α x) (M.σ x) :=
        ⟨1, by change M.σ (M.α (M.α x)) = M.σ x; rw [M.α_inv]⟩
      exact h1.trans h2
    · exact hall x
  obtain ⟨d₀⟩ := hconn.1
  have hall_same : ∀ x : D, M.φ.SameCycle d₀ x := fun x => by
    have heqv := hconn.2 d₀ x
    induction heqv with
    | refl _ => exact Equiv.Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel a b hab => exact hpres a b hab
  have hF1 : M.F = 1 := by
    unfold F numCycles
    exact card_quot_eq_of_cls (fun _ : D => (0 : Fin 1))
      (fun k => ⟨d₀, Subsingleton.elim _ _⟩)
      (fun _ _ _ => rfl)
      (fun x y _ => sameCycle_iff_eqvGen.mp ((hall_same x).symm.trans (hall_same y)))
      |>.trans (Nat.card_fin 1)
  omega

/-- Dual of `exists_nonbridge_of_one_lt_F`: if `V ≥ 2`, some edge is a non-loop. -/
theorem exists_nonloop_of_one_lt_V [Fintype D] [DecidableEq D] {M : OriMap D}
    (hconn : M.IsConnected) (hV : 1 < M.V) :
    ∃ d : D, ¬ M.σ.SameCycle d (M.α d) := by
  have hF : 1 < M.dual.F := by rw [M.dual_F]; exact hV
  obtain ⟨d, hd⟩ := exists_nonbridge_of_one_lt_F (M.dual_isConnected_iff.mpr hconn) hF
  rw [M.dual_φ] at hd
  exact ⟨d, hd⟩

/-- Every connected orientable map has `V ≤ E + 1` (proved by contracting non-loop edges). -/
theorem V_le_E_add_one : ∀ {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (M : OriMap D), Fintype.card D = n → M.IsConnected → M.V ≤ M.E + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D _ _ M hn hconn
    by_cases hV1 : M.V ≤ 1
    · omega
    · have hVgt : 1 < M.V := by omega
      obtain ⟨d, hnl⟩ := exists_nonloop_of_one_lt_V hconn hVgt
      by_cases hle2 : Fintype.card D ≤ 2
      · have hV_le_D : M.V ≤ Fintype.card D := by
          unfold V numCycles
          have := Nat.card_le_card_of_surjective (Quot.mk (permStep M.σ)) Quot.mk_surjective
          simpa [Nat.card_eq_fintype_card] using this
        have hE2 := M.two_mul_E
        have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr hconn.1
        omega
      · have hspec := contractEdge_nonloop_spec hconn hnl (by omega)
        have hcard_lt : Fintype.card (M.DelDart d) < n := by
          have h1 := M.two_mul_E; have h2 := (M.contractEdge d).two_mul_E; omega
        have hih := ih _ hcard_lt (M.contractEdge d) rfl hspec.1
        omega

/-- Every connected orientable map has `eulerChar ≤ 2`. -/
theorem eulerChar_le_two : ∀ {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (M : OriMap D), Fintype.card D = n → M.IsConnected → M.eulerChar ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D _ _ M hn hconn
    by_cases hF1 : M.F ≤ 1
    · have hV := V_le_E_add_one M rfl hconn
      unfold eulerChar; omega
    · obtain ⟨d, hnb⟩ := exists_nonbridge_of_one_lt_F hconn (by omega)
      by_cases hle2 : Fintype.card D ≤ 2
      · have hE2 := M.two_mul_E
        have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr hconn.1
        have hE1 : M.E = 1 := by omega
        have hV := V_le_E_add_one M rfl hconn
        have hF_le_D : M.F ≤ Fintype.card D := by
          unfold F numCycles
          have := Nat.card_le_card_of_surjective (Quot.mk (permStep M.φ)) Quot.mk_surjective
          simpa [Nat.card_eq_fintype_card] using this
        -- Actually if `|D| = 2` (`E = 1`) and `F = 2`, then `M.φ = 1`, so `M.σ = M.α`, giving `V = 1`, `χ = 1 - 1 + 2 = 2`!
        have hF2 : M.F = 2 := by omega
        have hφ_id : ∀ x : D, M.φ x = x := by
          intro x
          by_contra hne
          -- Then `x` and `M.φ x` are distinct elements in the same `M.φ`-cycle, so `F = 1`, contradiction!
          have hF1' : M.F = 1 := by
            unfold F numCycles
            refine (card_quot_eq_of_cls (fun _ : D => (0 : Fin 1))
              (fun _ => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl) ?_).trans (Nat.card_fin 1)
            intro a b _
            have h2elts : ∀ z : D, z = x ∨ z = M.φ x := fun z => by
              have hsub : ({x, M.φ x} : Finset D) = Finset.univ :=
                Finset.eq_univ_of_card _ (by rw [Finset.card_pair (Ne.symm hne)]; omega)
              have hz : z ∈ ({x, M.φ x} : Finset D) := hsub ▸ Finset.mem_univ z
              simpa using hz
            have hsc : ∀ z : D, M.φ.SameCycle x z := fun z => by
              rcases h2elts z with rfl | rfl
              · exact Equiv.Perm.SameCycle.refl _ _
              · exact ⟨1, by simp⟩
            exact sameCycle_iff_eqvGen.mp ((hsc a).symm.trans (hsc b))
          omega
        have hV1 : M.V = 1 := by
          have hσα : M.σ = M.α := by
            ext x; have := hφ_id (M.α x); simpa [φ, M.α_inv] using this
          unfold V; rw [hσα]; exact hE1
        unfold eulerChar; omega
      · have hspec := deleteEdge_nonbridge_spec hconn hnb (by omega)
        have hcard_lt : Fintype.card (M.DelDart d) < n := by
          have h1 := M.two_mul_E; have h2 := (M.deleteEdge d).two_mul_E; omega
        rw [← hspec.2.2.2.2.1]
        exact ih _ hcard_lt (M.deleteEdge d) rfl hspec.1

/-- If `M` is connected with `eulerChar = 2` and `2 < |D|`, and deleting edge `{d, M.α d}`
(where neither `d` nor `M.α d` is fixed by `M.σ`) leaves a connected map, then `{d, M.α d}`
must be a non-bridge (`¬ M.φ.SameCycle d (M.α d)`). Otherwise deleting it would increase `F` by 1
and yield `eulerChar = 4 > 2`, contradicting `eulerChar_le_two`. -/
theorem deleteEdge_bridge_impossible [Fintype D] [DecidableEq D] {M : OriMap D}
    (hconn : M.IsConnected) (hχ : M.eulerChar = 2) {d : D}
    (hcard : 2 < Fintype.card D) (hσd_ne : M.σ d ≠ d) (hσd'_ne : M.σ (M.α d) ≠ M.α d)
    (hdel_conn : (M.deleteEdge d).IsConnected) :
    ¬ M.φ.SameCycle d (M.α d) := by
  intro hbr
  set d' := M.α d
  have hd_ne : d ≠ d' := (M.α_ne d).symm
  have hnot_2cyc : ¬ (M.σ d = d' ∧ M.σ d' = d) := by
    rintro ⟨h1, h2⟩
    have hiff : ∀ x y, Relation.EqvGen M.step x y → ((x = d ∨ x = d') ↔ (y = d ∨ y = d')) := by
      intro x y hxy
      induction hxy with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel a b hab =>
        rcases hab with rfl | rfl
        · constructor
          · rintro (rfl | rfl); exact Or.inr h1; exact Or.inl h2
          · rintro (h | h)
            · exact Or.inr (M.σ.injective (h.trans h2.symm))
            · exact Or.inl (M.σ.injective (h.trans h1.symm))
        · constructor
          · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_inv d)
          · rintro (h | h)
            · exact Or.inr (M.α.injective (h.trans (M.α_inv d).symm))
            · exact Or.inl (M.α.injective h)
    have hsub : (Finset.univ : Finset D) ⊆ {d, d'} := fun x _ => by
      have := (hiff d x (hconn.2 d x)).mp (Or.inl rfl)
      simpa using this
    have hle := Finset.card_le_card hsub
    have h2 : ({d, d'} : Finset D).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ] at hle
    omega
  set σ₁ : Equiv.Perm D := M.σ * Equiv.swap d (M.σ.symm d)
  have h1_ne : d ≠ M.σ.symm d := fun h => hσd_ne (by simpa using congrArg M.σ h)
  have hsp1 := mul_swap_sameCycle_split (⟨-1, by simp⟩ : M.σ.SameCycle d (M.σ.symm d)) h1_ne
  have hσ₁d'_ne : σ₁ d' ≠ d' := by
    intro heq
    by_cases hd'_eq : d' = M.σ.symm d
    · have h1 : M.σ d' = d := by rw [hd'_eq]; simp
      have h2 : M.σ d = d' := by simpa [σ₁, hd'_eq] using heq
      exact hnot_2cyc ⟨h2, h1⟩
    · have : σ₁ d' = M.σ d' := by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hd_ne.symm hd'_eq]
      exact hσd'_ne (this.symm.trans heq)
  have h2_ne : d' ≠ σ₁.symm d' := fun h => hσ₁d'_ne (by simpa using congrArg σ₁ h)
  have hsp2 := mul_swap_sameCycle_split (⟨-1, by simp⟩ : σ₁.SameCycle d' (σ₁.symm d')) h2_ne
  have hV_eq : (M.deleteEdge d).V = M.V := by
    change numCycles (M.restrictPair d (M.delSigmaFull d)
      (M.delSigmaFull_fix_left d) (M.delSigmaFull_fix_right d)) = numCycles M.σ
    have hr := M.numCycles_restrictPair d (M.delSigmaFull d)
      (M.delSigmaFull_fix_left d) (M.delSigmaFull_fix_right d)
    have h1 : numCycles σ₁ = numCycles M.σ + 1 := hsp1.2.2.2
    have h2 : numCycles (M.delSigmaFull d) = numCycles σ₁ + 1 := hsp2.2.2.2
    omega
  have hE_eq : (M.deleteEdge d).E + 1 = M.E := by
    have h1 := M.two_mul_E
    have h2 := (M.deleteEdge d).two_mul_E
    have hcard_del : Fintype.card (M.DelDart d) + 2 = Fintype.card D := by
      have hset : (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ d').card + 2 = Fintype.card D := by
        have hunion : Finset.univ = (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ d') ∪ {d, d'} := by
          ext x; simp; tauto
        have hdisj : Disjoint (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ d') {d, d'} := by
          rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> tauto
        have hc := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hd_ne, Finset.card_univ] at hc
        omega
      rwa [Fintype.card_subtype]
    omega
  set φ_full := M.delSigmaFull d * M.delAlphaFull d
  have hswap_conj : ∀ (a b : D), Equiv.swap a b * M.α = M.α * Equiv.swap (M.α a) (M.α b) := by
    intro a b; ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : M.α x = a
    · have hx : x = M.α a := by rw [← h1, M.α_inv]
      rw [h1, hx, Equiv.swap_apply_left, Equiv.swap_apply_left, M.α_inv]
    · by_cases h2 : M.α x = b
      · have hx : x = M.α b := by rw [← h2, M.α_inv]
        rw [h2, hx, Equiv.swap_apply_right, Equiv.swap_apply_right, M.α_inv]
      · have hx1 : x ≠ M.α a := fun h => h1 (by rw [h, M.α_inv])
        have hx2 : x ≠ M.α b := fun h => h2 (by rw [h, M.α_inv])
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  set p := M.φ.symm d
  set q' := M.α (σ₁.symm d')
  have hφ_full_eq : φ_full = M.φ * Equiv.swap d' p * Equiv.swap d q' * Equiv.swap d d' := by
    have hα_symm : M.α (M.σ.symm d) = p := by
      apply M.φ.injective; simp [φ, p, M.α_inv]
    calc
      φ_full = M.σ * Equiv.swap d (M.σ.symm d) * Equiv.swap d' (σ₁.symm d') * (M.α * Equiv.swap d d') := rfl
      _ = M.σ * Equiv.swap d (M.σ.symm d) * (Equiv.swap d' (σ₁.symm d') * M.α) * Equiv.swap d d' := by
          simp [mul_assoc]
      _ = M.σ * (Equiv.swap d (M.σ.symm d) * M.α) * Equiv.swap (M.α d') q' * Equiv.swap d d' := by
          rw [hswap_conj]; simp [mul_assoc, q']
      _ = (M.σ * M.α) * Equiv.swap d' (M.α (M.σ.symm d)) * Equiv.swap d q' * Equiv.swap d d' := by
          rw [hswap_conj, M.α_inv]; simp [mul_assoc, d']
      _ = M.φ * Equiv.swap d' p * Equiv.swap d q' * Equiv.swap d d' := by rw [hα_symm]; rfl
  have hd'_ne_p : d' ≠ p := fun h => hσd_ne (by
    have hφd' : M.φ d' = d := by simpa [p] using congrArg M.φ h
    change M.σ (M.α (M.α d)) = d at hφd'
    rwa [M.α_inv] at hφd')
  have hsame_d'p : M.φ.SameCycle d' p := hbr.symm.trans ⟨-1, by simp [p]⟩
  set φ₁ := M.φ * Equiv.swap d' p
  have hsp_φ1 := mul_swap_sameCycle_split hsame_d'p hd'_ne_p
  have hφ₁_d' : φ₁ d' = d := by simp [φ₁, p]
  have hφ₁_q' : φ₁ q' = d' := by
    by_cases hcase : M.σ.symm d' = d
    · have hσd_d' : M.σ d = d' := by rw [← hcase]; simp
      have hσ₁_symm : σ₁.symm d' = M.σ.symm d := by
        apply σ₁.injective; simp [σ₁, hσd_d']
      have hq'p : q' = p := by
        dsimp [q', p]; rw [hσ₁_symm]
        apply M.φ.injective; simp [φ, M.α_inv]
      rw [hq'p]
      simp only [φ₁, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
        φ, d', M.α_inv, hσd_d']
    · have hσ₁_symm : σ₁.symm d' = M.σ.symm d' := by
        apply σ₁.injective
        have hne_a : M.σ.symm d' ≠ d := hcase
        have hne_b : M.σ.symm d' ≠ M.σ.symm d := fun h => hd_ne (M.σ.symm.injective h).symm
        simp [σ₁, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
      have hq'eq : q' = M.φ.symm d' := by
        dsimp [q']; rw [hσ₁_symm]
        apply M.φ.injective; simp [φ, M.α_inv]
      have hq'ne1 : q' ≠ d' := by
        intro h; rw [hq'eq] at h
        have hφd' : M.φ d' = d' := M.φ.symm.injective (by simpa using h.symm)
        have hσd : M.σ d = d' := by
          change M.σ (M.α (M.α d)) = d' at hφd'
          rwa [M.α_inv] at hφd'
        exact hcase (M.σ.injective (by simp [hσd]))
      have hq'ne2 : q' ≠ p := fun h => hd_ne (by
        have := congrArg M.φ (hq'eq.symm.trans h)
        simpa [p] using this.symm)
      dsimp only [φ₁]
      rw [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hq'ne1 hq'ne2, hq'eq, Equiv.apply_symm_apply]
  have hφ₁_same_dq' : φ₁.SameCycle d q' :=
    (hφ₁_d' ▸ sameCycle_step φ₁ d').symm.trans (hφ₁_q' ▸ sameCycle_step φ₁ q').symm
  have hd_ne_q' : d ≠ q' := fun h => by
    have : σ₁.symm d' = d' := by
      have := congrArg M.α h
      simpa [q', M.α_inv] using this.symm
    exact h2_ne this.symm
  set φ₂ := φ₁ * Equiv.swap d q'
  have hsp_φ2 := mul_swap_sameCycle_split hφ₁_same_dq' hd_ne_q'
  have hφ₂_d : φ₂ d = d' := by simp [φ₂, hφ₁_q']
  have hφ₂_same_dd' : φ₂.SameCycle d d' := hφ₂_d ▸ sameCycle_step φ₂ d
  have hsp_φ3 := mul_swap_sameCycle_split hφ₂_same_dd' hd_ne
  have hF_eq : (M.deleteEdge d).F = M.F + 1 := by
    unfold F
    rw [deleteEdge_φ_eq]
    have hr := M.numCycles_restrictPair d φ_full
      (by simp [φ_full, M.delAlphaFull_fix_left, M.delSigmaFull_fix_left])
      (by simp [φ_full, M.delAlphaFull_fix_right, M.delSigmaFull_fix_right])
    have h1 : numCycles φ₁ = numCycles M.φ + 1 := hsp_φ1.2.2.2
    have h2 : numCycles φ₂ = numCycles φ₁ + 1 := hsp_φ2.2.2.2
    have h3 : numCycles φ_full = numCycles φ₂ + 1 := by
      rw [hφ_full_eq]; exact hsp_φ3.2.2.2
    change numCycles (M.restrictPair d φ_full _ _) = numCycles M.φ + 1
    omega
  have hχ_del : (M.deleteEdge d).eulerChar = 4 := by
    unfold eulerChar at hχ ⊢; omega
  have hle := eulerChar_le_two (M.deleteEdge d) rfl hdel_conn
  omega

/-! ## Restriction of permutations and `OriMap` to `α`-closed subsets -/

section RestrictSub

variable [Fintype D] [DecidableEq D]

/-- First positive iterate of `π` starting at `a ∈ S` that returns to `S`. -/
@[expose] noncomputable def nextStep (π : Equiv.Perm D) (S : Finset D) (a : {x : D // x ∈ S}) : ℕ :=
  Nat.find (show ∃ k : ℕ, 0 < k ∧ π^[k] a.1 ∈ S from
    ⟨orderOf π, orderOf_pos π, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; simp [a.2]⟩)

lemma nextStep_pos (π : Equiv.Perm D) (S : Finset D) (a : {x : D // x ∈ S}) :
    0 < nextStep π S a :=
  (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ π^[k] a.1 ∈ S from
    ⟨orderOf π, orderOf_pos π, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; simp [a.2]⟩)).1

lemma nextStep_mem (π : Equiv.Perm D) (S : Finset D) (a : {x : D // x ∈ S}) :
    π^[nextStep π S a] a.1 ∈ S :=
  (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ π^[k] a.1 ∈ S from
    ⟨orderOf π, orderOf_pos π, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; simp [a.2]⟩)).2

lemma nextStep_min (π : Equiv.Perm D) (S : Finset D) (a : {x : D // x ∈ S})
    {j : ℕ} (hj1 : 0 < j) (hj2 : j < nextStep π S a) :
    π^[j] a.1 ∉ S := by
  have := Nat.find_min (show ∃ k : ℕ, 0 < k ∧ π^[k] a.1 ∈ S from
    ⟨orderOf π, orderOf_pos π, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; simp [a.2]⟩) hj2
  push Not at this
  exact this hj1

lemma nextStep_eq_of_spec (π : Equiv.Perm D) (S : Finset D) (a : {x : D // x ∈ S})
    {k : ℕ} (hkpos : 0 < k) (hkmem : π^[k] a.1 ∈ S) (hmin : ∀ j, 0 < j → j < k → π^[j] a.1 ∉ S) :
    nextStep π S a = k := by
  have hle1 : nextStep π S a ≤ k := Nat.find_min' _ ⟨hkpos, hkmem⟩
  by_contra hne
  exact hmin (nextStep π S a) (nextStep_pos π S a) (by omega) (nextStep_mem π S a)

omit [Fintype D] [DecidableEq D] in
private lemma perm_symm_iterate_cancel (π : Equiv.Perm D) (x : D) :
    ∀ {k j : ℕ}, j ≤ k → (π.symm)^[j] (π^[k] x) = π^[k - j] x := by
  intro k j hjk
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hk : k - j = (k - (j + 1)) + 1 := by omega
    rw [hk, Function.iterate_succ_apply', Equiv.symm_apply_apply]

/-- Induce a permutation `π` on a subset `S : Finset D` by skipping elements outside `S`. -/
@[expose] noncomputable def restrictPerm (π : Equiv.Perm D) (S : Finset D) : Equiv.Perm {x : D // x ∈ S} where
  toFun a := ⟨π^[nextStep π S a] a.1, nextStep_mem π S a⟩
  invFun a := ⟨(π.symm)^[nextStep π.symm S a] a.1, nextStep_mem π.symm S a⟩
  left_inv a := by
    apply Subtype.ext
    set k := nextStep π S a
    let b : {x : D // x ∈ S} := ⟨π^[k] a.1, nextStep_mem π S a⟩
    have hstep : nextStep π.symm S b = k := by
      refine nextStep_eq_of_spec π.symm S b (nextStep_pos π S a) ?_ ?_
      · rw [show b.1 = π^[k] a.1 from rfl, perm_symm_iterate_cancel π a.1 le_rfl]
        simp [a.2]
      · intro j hj1 hj2
        rw [show b.1 = π^[k] a.1 from rfl, perm_symm_iterate_cancel π a.1 hj2.le]
        exact nextStep_min π S a (by omega) (by omega)
    change (π.symm)^[nextStep π.symm S b] b.1 = a.1
    rw [hstep, show b.1 = π^[k] a.1 from rfl, perm_symm_iterate_cancel π a.1 le_rfl]
    simp
  right_inv a := by
    apply Subtype.ext
    set k := nextStep π.symm S a
    let b : {x : D // x ∈ S} := ⟨(π.symm)^[k] a.1, nextStep_mem π.symm S a⟩
    have hstep : nextStep π S b = k := by
      refine nextStep_eq_of_spec π S b (nextStep_pos π.symm S a) ?_ ?_
      · have hcancel := perm_symm_iterate_cancel π.symm a.1 (k := k) (j := k) le_rfl
        simp only [Equiv.symm_symm, Nat.sub_self, Function.iterate_zero_apply] at hcancel
        change π^[k] ((π.symm)^[k] a.1) ∈ S
        rw [hcancel]
        exact a.2
      · intro j hj1 hj2
        have hcancel := perm_symm_iterate_cancel π.symm a.1 (k := k) (j := j) hj2.le
        simp only [Equiv.symm_symm] at hcancel
        change π^[j] ((π.symm)^[k] a.1) ∉ S
        rw [hcancel]
        exact nextStep_min π.symm S a (by omega) (by omega)
    change π^[nextStep π S b] b.1 = a.1
    rw [hstep]
    have hcancel := perm_symm_iterate_cancel π.symm a.1 (k := k) (j := k) le_rfl
    simpa [b] using hcancel

lemma restrictPerm_sameCycle_iff (π : Equiv.Perm D) (S : Finset D) (a b : {x : D // x ∈ S}) :
    (restrictPerm π S).SameCycle a b ↔ π.SameCycle a.1 b.1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := sameCycle_nat h
    have hex : ∀ m (u : {x : D // x ∈ S}), ∃ t : ℕ, ((restrictPerm π S)^[m] u).1 = π^[t] u.1 := by
      intro m u
      induction m with
      | zero => exact ⟨0, rfl⟩
      | succ m ih =>
        obtain ⟨t, ht⟩ := ih
        rw [Function.iterate_succ_apply']
        refine ⟨nextStep π S ((restrictPerm π S)^[m] u) + t, ?_⟩
        change π^[nextStep π S _] ((restrictPerm π S)^[m] u).1 = _
        rw [ht, ← Function.iterate_add_apply]
    obtain ⟨t, ht⟩ := hex n a
    rw [hn] at ht
    exact sameCycle_of_iterate ht.symm
  · intro h
    obtain ⟨n, hn⟩ := sameCycle_nat h
    clear h
    revert a
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a hn
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · have : a = b := Subtype.ext hn
        subst this; exact Equiv.Perm.SameCycle.refl _ _
      · set k := nextStep π S a
        have hkle : k ≤ n := Nat.find_min' _ ⟨hnpos, hn ▸ b.2⟩
        have hkpos : 0 < k := nextStep_pos π S a
        let a' := restrictPerm π S a
        have ha'_eq : π^[n - k] a'.1 = b.1 := by
          change π^[n - k] (π^[k] a.1) = b.1
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkle, hn]
        exact (sameCycle_step (restrictPerm π S) a).trans (ih (n - k) (by omega) a' ha'_eq)

/-- Removing a single element `x₀ ∈ S` from `restrictPerm π S` agrees pointwise with splicing `x₀`
out via `Equiv.swap`. -/
lemma restrictPerm_erase_apply (π : Equiv.Perm D) (S : Finset D) {x₀ : D} (hx₀ : x₀ ∈ S)
    (a : {x : D // x ∈ S.erase x₀}) :
    let aS : {x : D // x ∈ S} := ⟨a.1, Finset.mem_of_mem_erase a.2⟩
    let xS : {x : D // x ∈ S} := ⟨x₀, hx₀⟩
    (restrictPerm π (S.erase x₀) a).1 =
      (((restrictPerm π S) * Equiv.swap xS ((restrictPerm π S).symm xS)) aS).1 := by
  intro aS xS
  have ha_ne : a.1 ≠ x₀ := Finset.ne_of_mem_erase a.2
  set k₁ := nextStep π S aS
  set y := (restrictPerm π S aS).1
  by_cases hy : y = x₀
  · -- `restrictPerm π S aS = xS`, so `aS = (restrictPerm π S).symm xS`.
    have haS_eq : aS = (restrictPerm π S).symm xS := by
      apply (restrictPerm π S).injective
      simpa [y, xS] using Subtype.ext hy
    have hneq : aS ≠ xS := fun h => ha_ne (congrArg Subtype.val h)
    set k₂ := nextStep π S xS
    set z := (restrictPerm π S xS).1
    have hz_ne : z ≠ x₀ := by
      intro hz
      have hfix : restrictPerm π S xS = xS := Subtype.ext hz
      have : aS = xS := (restrictPerm π S).injective (by
        rw [hfix]; exact Subtype.ext hy)
      exact hneq this
    have hstep : nextStep π (S.erase x₀) a = k₁ + k₂ := by
      refine nextStep_eq_of_spec π (S.erase x₀) a (by have := nextStep_pos π S aS; omega) ?_ ?_
      · rw [Nat.add_comm, Function.iterate_add_apply]
        have h1 : π^[k₁] a.1 = x₀ := hy
        rw [h1]
        exact Finset.mem_erase.mpr ⟨hz_ne, nextStep_mem π S xS⟩
      · intro j hj1 hj2
        rcases lt_trichotomy j k₁ with hlt | rfl | hgt
        · intro hmem; exact nextStep_min π S aS hj1 hlt (Finset.mem_of_mem_erase hmem)
        · rw [show π^[k₁] a.1 = x₀ from hy]
          exact Finset.notMem_erase x₀ S
        · intro hmem
          have hshift : π^[j] a.1 = π^[j - k₁] x₀ := by
            have h1 : π^[k₁] a.1 = x₀ := hy
            calc π^[j] a.1 = π^[(j - k₁) + k₁] a.1 := by rw [Nat.sub_add_cancel hgt.le]
              _ = π^[j - k₁] (π^[k₁] a.1) := Function.iterate_add_apply π (j - k₁) k₁ a.1
              _ = π^[j - k₁] x₀ := by rw [h1]
          rw [hshift] at hmem
          exact nextStep_min π S xS (by omega) (by omega) (Finset.mem_of_mem_erase hmem)
    change π^[nextStep π (S.erase x₀) a] a.1 = _
    rw [hstep, Nat.add_comm, Function.iterate_add_apply, show π^[k₁] a.1 = x₀ from hy]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, haS_eq, Equiv.swap_apply_right]
    rfl
  · have hstep : nextStep π (S.erase x₀) a = k₁ := by
      refine nextStep_eq_of_spec π (S.erase x₀) a (nextStep_pos π S aS)
        (Finset.mem_erase.mpr ⟨hy, nextStep_mem π S aS⟩) ?_
      intro j hj1 hj2 hmem
      exact nextStep_min π S aS hj1 hj2 (Finset.mem_of_mem_erase hmem)
    have haS_ne1 : aS ≠ xS := fun h => ha_ne (congrArg Subtype.val h)
    have haS_ne2 : aS ≠ (restrictPerm π S).symm xS := fun h => hy (by
      have := congrArg (fun u => (restrictPerm π S u).1) h
      simpa [y, xS] using this)
    change π^[nextStep π (S.erase x₀) a] a.1 = _
    rw [hstep]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne haS_ne1 haS_ne2]
    rfl

/-- Restrict an `OriMap D` to an `α`-closed subset `S : Finset D` by inducing `σ` on `S`. -/
@[expose] noncomputable def restrictSub (M : OriMap D) (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S) :
    OriMap {x : D // x ∈ S} where
  α :=
    { toFun := fun a => ⟨M.α a.1, hS a.1 a.2⟩
      invFun := fun a => ⟨M.α a.1, hS a.1 a.2⟩
      left_inv := fun a => Subtype.ext (M.α_inv a.1)
      right_inv := fun a => Subtype.ext (M.α_inv a.1) }
  σ := restrictPerm M.σ S
  α_inv a := Subtype.ext (M.α_inv a.1)
  α_ne a := fun h => M.α_ne a.1 (congrArg Subtype.val h)

/-- Canonical isomorphism between `M` and `M.restrictSub Finset.univ`. -/
@[expose] def restrictSubUnivEquiv (_M : OriMap D) : D ≃ {x : D // x ∈ (Finset.univ : Finset D)} where
  toFun x := ⟨x, Finset.mem_univ x⟩
  invFun a := a.1
  left_inv _ := rfl
  right_inv _ := rfl

lemma restrictSub_univ_α (M : OriMap D) (x : D) :
    M.restrictSubUnivEquiv (M.α x) =
      (M.restrictSub Finset.univ (fun _ _ => Finset.mem_univ _)).α (M.restrictSubUnivEquiv x) :=
  Subtype.ext rfl

lemma restrictSub_univ_σ (M : OriMap D) (x : D) :
    M.restrictSubUnivEquiv (M.σ x) =
      (M.restrictSub Finset.univ (fun _ _ => Finset.mem_univ _)).σ (M.restrictSubUnivEquiv x) := by
  apply Subtype.ext
  have h1 : nextStep M.σ Finset.univ ⟨x, Finset.mem_univ x⟩ = 1 :=
    nextStep_eq_of_spec M.σ Finset.univ ⟨x, Finset.mem_univ x⟩ (by omega)
      (Finset.mem_univ _) (fun _ hj1 hj2 => by omega)
  change M.σ x = M.σ^[nextStep M.σ Finset.univ ⟨x, Finset.mem_univ x⟩] x
  rw [h1]; rfl

/-- Canonical equivalence between deleting `{d, M.α d}` from `M.restrictSub S` and restricting `M`
to `(S.erase d).erase (M.α d)`. -/
@[expose] def restrictSubEraseEquiv (M : OriMap D) (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S)
    {d : D} (hd : d ∈ S) :
    (M.restrictSub S hS).DelDart ⟨d, hd⟩ ≃ {x : D // x ∈ (S.erase d).erase (M.α d)} where
  toFun a := ⟨a.1.1, Finset.mem_erase.mpr
    ⟨fun h => a.2.2 (Subtype.ext h),
     Finset.mem_erase.mpr ⟨fun h => a.2.1 (Subtype.ext h), a.1.2⟩⟩⟩
  invFun b := ⟨⟨b.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩,
    fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase b.2) (congrArg Subtype.val h),
    fun h => Finset.ne_of_mem_erase b.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype D] in
lemma erase_edge_alpha_closed (M : OriMap D) {S : Finset D} (hS : ∀ x ∈ S, M.α x ∈ S) (d : D) :
    ∀ x ∈ (S.erase d).erase (M.α d), M.α x ∈ (S.erase d).erase (M.α d) := by
  intro x hx
  have h1 : x ≠ M.α d := Finset.ne_of_mem_erase hx
  have h2 : x ≠ d := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
  have h3 : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  refine Finset.mem_erase.mpr ⟨fun h => h2 (M.α.injective h),
    Finset.mem_erase.mpr ⟨fun h => h1 (by rw [← h, M.α_inv]), hS x h3⟩⟩

/-- Deleting edge `{d, M.α d}` from `M.restrictSub S` is canonically isomorphic (respecting `α`,
`σ`, and `φ`) to `M.restrictSub ((S.erase d).erase (M.α d))`. -/
theorem restrictSub_deleteEdge_iso (M : OriMap D) (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S)
    {d : D} (hd : d ∈ S) :
    let M₁ := M.restrictSub S hS
    let M₂ := M.restrictSub ((S.erase d).erase (M.α d)) (M.erase_edge_alpha_closed hS d)
    let e := M.restrictSubEraseEquiv S hS hd
    (∀ a, e ((M₁.deleteEdge ⟨d, hd⟩).α a) = M₂.α (e a)) ∧
    (∀ a, e ((M₁.deleteEdge ⟨d, hd⟩).σ a) = M₂.σ (e a)) ∧
    (∀ a, e ((M₁.deleteEdge ⟨d, hd⟩).φ a) = M₂.φ (e a)) := by
  dsimp only
  set M₁ := M.restrictSub S hS
  set M₂ := M.restrictSub ((S.erase d).erase (M.α d)) (M.erase_edge_alpha_closed hS d)
  set e := M.restrictSubEraseEquiv S hS hd
  have hα : ∀ a, e ((M₁.deleteEdge ⟨d, hd⟩).α a) = M₂.α (e a) := by
    intro a
    apply Subtype.ext
    change (M₁.delAlphaFull ⟨d, hd⟩ a.1).1 = M.α a.1.1
    rw [M₁.delAlphaFull_other ⟨d, hd⟩ a.1 a.2.1 a.2.2]
    rfl
  have hσ : ∀ a, e ((M₁.deleteEdge ⟨d, hd⟩).σ a) = M₂.σ (e a) := by
    intro a
    apply Subtype.ext
    let S₁ := S.erase d
    let dS : {x : D // x ∈ S} := ⟨d, hd⟩
    let d'S : {x : D // x ∈ S} := M₁.α dS
    have hd'_mem : M.α d ∈ S₁ := Finset.mem_erase.mpr ⟨M.α_ne d, hS d hd⟩
    let d'S₁ : {x : D // x ∈ S₁} := ⟨M.α d, hd'_mem⟩
    let aS₁ : {x : D // x ∈ S₁} := ⟨a.1.1, Finset.mem_erase.mpr ⟨fun h => a.2.1 (Subtype.ext h), a.1.2⟩⟩
    have hstep2 := restrictPerm_erase_apply M.σ S₁ hd'_mem (e a)
    let σ₁ := M₁.σ * Equiv.swap dS (M₁.σ.symm dS)
    have hstep1 : ∀ u : {x : D // x ∈ S₁}, (restrictPerm M.σ S₁ u).1 = (σ₁ ⟨u.1, Finset.mem_of_mem_erase u.2⟩).1 :=
      fun u => restrictPerm_erase_apply M.σ S hd u
    have hsymm_eq : ((restrictPerm M.σ S₁).symm d'S₁).1 = (σ₁.symm d'S).1 := by
      let u := (restrictPerm M.σ S₁).symm d'S₁
      have hu : (σ₁ ⟨u.1, Finset.mem_of_mem_erase u.2⟩).1 = M.α d := by
        rw [← hstep1 u]; simp [u, d'S₁]
      have hu' : σ₁ ⟨u.1, Finset.mem_of_mem_erase u.2⟩ = d'S := Subtype.ext hu
      have : ⟨u.1, Finset.mem_of_mem_erase u.2⟩ = σ₁.symm d'S := σ₁.injective (by simpa using hu')
      exact congrArg Subtype.val this
    change (M₁.delSigmaFull dS a.1).1 = (restrictPerm M.σ (S₁.erase (M.α d)) (e a)).1
    rw [hstep2]
    change ((σ₁ * Equiv.swap d'S (σ₁.symm d'S)) a.1).1 =
      ((restrictPerm M.σ S₁ * Equiv.swap d'S₁ ((restrictPerm M.σ S₁).symm d'S₁)) aS₁).1
    have ha_ne_d' : a.1 ≠ d'S := a.2.2
    have haS₁_ne_d' : aS₁ ≠ d'S₁ := fun h => a.2.2 (Subtype.ext (congrArg (fun u : {x : D // x ∈ S₁} => u.1) h))
    by_cases hcase : a.1 = σ₁.symm d'S
    · have hcase₁ : aS₁ = (restrictPerm M.σ S₁).symm d'S₁ :=
        Subtype.ext (by rw [hsymm_eq]; exact congrArg (fun u : {x : D // x ∈ S} => u.1) hcase)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hcase, hcase₁, Equiv.swap_apply_right]
      exact (hstep1 d'S₁).symm
    · have hcase₁ : aS₁ ≠ (restrictPerm M.σ S₁).symm d'S₁ := fun h =>
        hcase (Subtype.ext (by rw [← hsymm_eq]; exact congrArg (fun u : {x : D // x ∈ S₁} => u.1) h))
      simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne ha_ne_d' hcase,
        Equiv.swap_apply_of_ne_of_ne haS₁_ne_d' hcase₁]
      exact (hstep1 aS₁).symm
  refine ⟨hα, hσ, fun a => ?_⟩
  change e ((M₁.deleteEdge ⟨d, hd⟩).σ ((M₁.deleteEdge ⟨d, hd⟩).α a)) = M₂.σ (M₂.α (e a))
  rw [hσ, hα]

/-- Transfer `V`, `E`, `F`, `eulerChar`, `IsConnected`, and `SameCycle` along a map isomorphism. -/
theorem iso_invariants {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
    {M₁ : OriMap D₁} {M₂ : OriMap D₂} (e : D₁ ≃ D₂)
    (hα : ∀ a, e (M₁.α a) = M₂.α (e a)) (hσ : ∀ a, e (M₁.σ a) = M₂.σ (e a)) :
    (M₁.IsConnected ↔ M₂.IsConnected) ∧
    M₁.V = M₂.V ∧ M₁.E = M₂.E ∧ M₁.F = M₂.F ∧ M₁.eulerChar = M₂.eulerChar ∧
    (∀ a b, M₁.σ.SameCycle a b ↔ M₂.σ.SameCycle (e a) (e b)) ∧
    (∀ a b, M₁.φ.SameCycle a b ↔ M₂.φ.SameCycle (e a) (e b)) := by
  have hφ : ∀ a, e (M₁.φ a) = M₂.φ (e a) := fun a => by
    change e (M₁.σ (M₁.α a)) = M₂.σ (M₂.α (e a))
    rw [hσ, hα]
  have hV : M₁.V = M₂.V := numCycles_congr e M₁.σ M₂.σ hσ
  have hE : M₁.E = M₂.E := numCycles_congr e M₁.α M₂.α hα
  have hF : M₁.F = M₂.F := numCycles_congr e M₁.φ M₂.φ hφ
  have hχ : M₁.eulerChar = M₂.eulerChar := by unfold eulerChar; rw [hV, hE, hF]
  have hsc : ∀ (π₁ : Equiv.Perm D₁) (π₂ : Equiv.Perm D₂), (∀ a, e (π₁ a) = π₂ (e a)) →
      ∀ a b, π₁.SameCycle a b ↔ π₂.SameCycle (e a) (e b) := by
    intro π₁ π₂ hπ a b
    have hiter : ∀ k z, (π₂^[k]) (e z) = e ((π₁^[k]) z) := fun k z => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hπ]
    constructor
    · intro h; obtain ⟨k, hk⟩ := sameCycle_nat h
      exact sameCycle_of_iterate ((hiter k a).trans (congrArg e hk))
    · intro h; obtain ⟨k, hk⟩ := sameCycle_nat h
      rw [hiter] at hk
      exact sameCycle_of_iterate (e.injective hk)
  have hconn : M₁.IsConnected ↔ M₂.IsConnected := by
    constructor
    · intro ⟨⟨x₀⟩, hc⟩
      refine ⟨⟨e x₀⟩, fun y₁ y₂ => ?_⟩
      have hst : ∀ a b, M₁.step a b → M₂.step (e a) (e b) := fun a b hab => by
        rcases hab with rfl | rfl
        · exact Or.inl (hσ a)
        · exact Or.inr (hα a)
      have := eqvGen_map e hst (hc (e.symm y₁) (e.symm y₂))
      simpa using this
    · intro ⟨⟨y₀⟩, hc⟩
      refine ⟨⟨e.symm y₀⟩, fun x₁ x₂ => ?_⟩
      have hst : ∀ a b, M₂.step a b → M₁.step (e.symm a) (e.symm b) := fun a b hab => by
        rcases hab with rfl | rfl
        · exact Or.inl (e.injective (by simp [hσ]))
        · exact Or.inr (e.injective (by simp [hα]))
      have := eqvGen_map e.symm hst (hc (e x₁) (e x₂))
      simpa using this
  exact ⟨hconn, hV, hE, hF, hχ, hsc M₁.σ M₂.σ hσ, hsc M₁.φ M₂.φ hφ⟩

end RestrictSub

end OriMap

/-! ## Bridge from closed orientable `Map` to `OriMap` -/

namespace Map

/-- A closed orientable flag map `M` with 2-coloring `c` induces an `OriMap` on the `true`-colored
flags `{x : Fin M.F // c x = true}` with `α = τ₀ ∘ τ₂`, `σ = τ₁ ∘ τ₂`, and `φ = τ₁ ∘ τ₀`. -/
@[expose] def toOriMap (M : Map) (hM : M.IsClosed) (c : Fin M.F → Bool)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x) :
    OriMap {x : Fin M.F // c x = true} where
  α :=
    { toFun := fun a => ⟨M.t0 (M.t2 a.1), by
        have h1 := (hc (M.t2 a.1)).1
        have h2 := (hc a.1).2.2
        exact (bool_ne2 h2 h1).trans a.2⟩
      invFun := fun a => ⟨M.t0 (M.t2 a.1), by
        have h1 := (hc (M.t2 a.1)).1
        have h2 := (hc a.1).2.2
        exact (bool_ne2 h2 h1).trans a.2⟩
      left_inv := fun a => Subtype.ext (by dsimp only; rw [← hM.t0_t2, hM.t2_t2, hM.t0_t0])
      right_inv := fun a => Subtype.ext (by dsimp only; rw [← hM.t0_t2, hM.t2_t2, hM.t0_t0]) }
  σ :=
    { toFun := fun a => ⟨M.t1 (M.t2 a.1), by
        have h1 := (hc (M.t2 a.1)).2.1
        have h2 := (hc a.1).2.2
        exact (bool_ne2 h2 h1).trans a.2⟩
      invFun := fun a => ⟨M.t2 (M.t1 a.1), by
        have h1 := (hc (M.t1 a.1)).2.2
        have h2 := (hc a.1).2.1
        exact (bool_ne2 h2 h1).trans a.2⟩
      left_inv := fun a => Subtype.ext (by simp [hM.t1_t1, hM.t2_t2])
      right_inv := fun a => Subtype.ext (by simp [hM.t1_t1, hM.t2_t2]) }
  α_inv a := Subtype.ext (by
    change M.t0 (M.t2 (M.t0 (M.t2 a.1))) = a.1
    rw [← hM.t0_t2, hM.t2_t2, hM.t0_t0])
  α_ne a := fun h => by
    have hv : M.t0 (M.t2 a.1) = a.1 := congrArg Subtype.val h
    have : M.t2 a.1 = M.t0 a.1 := by rw [← hM.t0_t0 (M.t2 a.1), hv]
    exact hM.t2_ne_t0 a.1 this

/-- Helper: for any two fixed-point-free involutions `f, g` on `Fin F` that both flip `c`,
the `⟨f, g⟩`-orbits on `Fin F` correspond bijectively to the `(f ∘ g)`-cycles on `{x // c x = true}`. -/
private lemma quot_dihedral_equiv_true {F : ℕ} (f g : Fin F → Fin F) (c : Fin F → Bool)
    (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hcf : ∀ x, c (f x) ≠ c x) (hcg : ∀ x, c (g x) ≠ c x) :
    let π : Equiv.Perm {x : Fin F // c x = true} :=
      { toFun := fun a => ⟨f (g a.1), (bool_ne2 (hcg a.1) (hcf (g a.1))).trans a.2⟩
        invFun := fun a => ⟨g (f a.1), (bool_ne2 (hcf a.1) (hcg (f a.1))).trans a.2⟩
        left_inv := fun a => Subtype.ext (by simp [hf _, hg _])
        right_inv := fun a => Subtype.ext (by simp [hf _, hg _]) }
    (∀ a b : {x : Fin F // c x = true},
      π.SameCycle a b ↔ Relation.EqvGen (fun x y => y = f x ∨ y = g x) a.1 b.1) ∧
    numCycles π = Nat.card (Quot fun x y : Fin F => y = f x ∨ y = g x) := by
  intro π
  set r : Fin F → Fin F → Prop := fun x y => y = f x ∨ y = g x
  -- Map `Fin F → {x // c x = true}` sending `true` flags to themselves and `false` flags to `g x`.
  let proj : Fin F → {x : Fin F // c x = true} := fun x =>
    if hx : c x = true then ⟨x, hx⟩
    else ⟨g x, by
      have h1 := hcg x
      cases hc : c x <;> simp_all⟩
  have hproj_true : ∀ a : {x : Fin F // c x = true}, proj a.1 = a := fun a => by
    simp [proj, a.2]
  have hproj_step : ∀ x y : Fin F, r x y → π.SameCycle (proj x) (proj y) := by
    intro x y hxy
    rcases hxy with rfl | rfl
    · by_cases hx : c x = true
      · have hfx : c (f x) ≠ true := by rw [← hx]; exact hcf x
        simp only [proj, hx, hfx, ↓reduceDIte]
        exact Equiv.Perm.SameCycle.symm ⟨1, by
          change (⟨f (g (g (f x))), _⟩ : {z // c z = true}) = ⟨x, hx⟩
          exact Subtype.ext (by simp [hf _, hg _])⟩
      · have hfx : c (f x) = true := by
          have := hcf x; cases hc : c x <;> simp_all
        simp only [proj, hx, hfx, ↓reduceDIte]
        exact ⟨1, by
          change (⟨f (g (g x)), _⟩ : {z // c z = true}) = ⟨f x, hfx⟩
          exact Subtype.ext (by simp [hg _])⟩
    · by_cases hx : c x = true
      · have hgx : c (g x) ≠ true := by rw [← hx]; exact hcg x
        simp only [proj, hx, hgx, Bool.false_eq_true, ↓reduceDIte]
        have hsub : (⟨g (g x), by have := hcg (g x); cases h : c (g x) <;> simp_all⟩ :
            {z // c z = true}) = ⟨x, hx⟩ := Subtype.ext (hg x)
        rw [hsub]
      · have hgx : c (g x) = true := by
          have := hcg x; cases hc : c x <;> simp_all
        simp only [proj, hx, hgx, ↓reduceDIte]
        exact Equiv.Perm.SameCycle.refl _ _
  have hiff : ∀ a b : {x : Fin F // c x = true}, π.SameCycle a b ↔ Relation.EqvGen r a.1 b.1 := by
    intro a b
    constructor
    · intro h
      have hstep_π : ∀ u v : {x : Fin F // c x = true}, permStep π u v →
          Relation.EqvGen r u.1 v.1 := by
        intro u v huv
        subst huv
        exact Relation.EqvGen.trans _ (g u.1) _
          (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
      exact eqvGen_map_eqvGen Subtype.val hstep_π (sameCycle_iff_eqvGen.mp h)
    · intro h
      have := eqvGen_map_eqvGen proj (fun x y hxy => sameCycle_iff_eqvGen.mp (hproj_step x y hxy)) h
      rw [hproj_true, hproj_true] at this
      exact sameCycle_iff_eqvGen.mpr this
  refine ⟨hiff, ?_⟩
  unfold numCycles
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quot.lift (fun a : {x : Fin F // c x = true} => Quot.mk r a.1) (fun a b hab => by
      exact Quot.eqvGen_sound ((hiff a b).mp (sameCycle_iff_eqvGen.mpr (Relation.EqvGen.rel _ _ hab)))))
    ⟨?_, ?_⟩
  · intro q₁ q₂ heq
    induction q₁ using Quot.ind with
    | _ a =>
      induction q₂ using Quot.ind with
      | _ b =>
        change Quot.mk r a.1 = Quot.mk r b.1 at heq
        rw [Quot.eq] at heq
        rw [quot_permStep_eq_iff]
        exact (hiff a b).mpr heq
  · intro q
    induction q using Quot.ind with
    | _ x =>
      refine ⟨Quot.mk _ (proj x), ?_⟩
      change Quot.mk r (proj x).1 = Quot.mk r x
      by_cases hx : c x = true
      · simp [proj, hx]
      · simp only [proj, hx]
        exact (Quot.sound (r := r) (Or.inr rfl)).symm

/-- Complete specification of `M.toOriMap hM c hc`: preserves connectivity, vertex/edge/face
counts, Euler characteristic, and vertex/edge/face equivalence relations. -/
theorem toOriMap_spec (M : Map) (hM : M.IsClosed) (c : Fin M.F → Bool)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x) :
    let O := M.toOriMap hM c hc
    O.IsConnected ∧
    O.V = Nat.card (Quot M.vStep) ∧
    O.E = Nat.card (Quot M.eStep) ∧
    O.F = Nat.card (Quot M.fStep) ∧
    O.eulerChar = M.eulerChar ∧
    (∀ a b : {x : Fin M.F // c x = true}, O.σ.SameCycle a b ↔ M.SameVertex a.1 b.1) ∧
    (∀ a b : {x : Fin M.F // c x = true}, O.α.SameCycle a b ↔ M.SameEdge a.1 b.1) ∧
    (∀ a b : {x : Fin M.F // c x = true}, O.φ.SameCycle a b ↔ M.SameFace a.1 b.1) := by
  set O := M.toOriMap hM c hc
  have hV := quot_dihedral_equiv_true M.t1 M.t2 c hM.t1_involutive hM.t2_involutive
    (fun x => (hc x).2.1) (fun x => (hc x).2.2)
  have hE := quot_dihedral_equiv_true M.t0 M.t2 c hM.t0_involutive hM.t2_involutive
    (fun x => (hc x).1) (fun x => (hc x).2.2)
  have hF_raw := quot_dihedral_equiv_true M.t1 M.t0 c hM.t1_involutive hM.t0_involutive
    (fun x => (hc x).2.1) (fun x => (hc x).1)
  -- Check `O.φ` equals the `t1 ∘ t0` permutation of `hF_raw`!
  have hφ_eq : O.φ =
      { toFun := fun a => ⟨M.t1 (M.t0 a.1), (bool_ne2 (hc a.1).1 (hc (M.t0 a.1)).2.1).trans a.2⟩
        invFun := fun a => ⟨M.t0 (M.t1 a.1), (bool_ne2 (hc a.1).2.1 (hc (M.t1 a.1)).1).trans a.2⟩
        left_inv := fun a => Subtype.ext (by simp [hM.t0_t0, hM.t1_t1])
        right_inv := fun a => Subtype.ext (by simp [hM.t0_t0, hM.t1_t1]) } := by
    apply Equiv.Perm.ext; intro a; apply Subtype.ext
    change M.t1 (M.t2 (M.t0 (M.t2 a.1))) = M.t1 (M.t0 a.1)
    rw [← hM.t0_t2, hM.t2_t2]
  have hF_eq : O.F = Nat.card (Quot M.fStep) := by
    unfold OriMap.F
    rw [hφ_eq, hF_raw.2]
    refine Nat.card_congr ?_
    refine Equiv.ofBijective (Quot.lift (Quot.mk M.fStep) (fun a b h => Quot.sound h.symm))
      ⟨fun q₁ q₂ heq => by
        induction q₁ using Quot.ind with
        | _ x =>
          induction q₂ using Quot.ind with
          | _ y =>
            change Quot.mk M.fStep x = Quot.mk M.fStep y at heq
            rw [Quot.eq] at heq ⊢
            exact eqvGen_map id (fun _ _ h => h.symm) heq,
       fun q => by
        induction q using Quot.ind with
        | _ x => exact ⟨Quot.mk _ x, rfl⟩⟩
  have hconn : O.IsConnected := by
    have hne : Nonempty {x : Fin M.F // c x = true} := by
      let x0 : Fin M.F := ⟨0, hM.F_pos⟩
      by_cases hx : c x0 = true
      · exact ⟨⟨x0, hx⟩⟩
      · exact ⟨⟨M.t0 x0, by have := (hc x0).1; cases hc0 : c x0 <;> simp_all⟩⟩
    refine ⟨hne, fun a b => ?_⟩
    -- Project every flag to a `true` flag via `t2`.
    let proj : Fin M.F → {x : Fin M.F // c x = true} := fun x =>
      if hx : c x = true then ⟨x, hx⟩
      else ⟨M.t2 x, by have := (hc x).2.2; cases hcx : c x <;> simp_all⟩
    have hproj_true : ∀ u : {x : Fin M.F // c x = true}, proj u.1 = u := fun u => by
      simp [proj, u.2]
    have hproj_step : ∀ x y : Fin M.F, M.step x y → Relation.EqvGen O.step (proj x) (proj y) := by
      intro x y hxy
      rcases hxy with rfl | rfl | rfl
      · by_cases hx : c x = true
        · have ht0 : c (M.t0 x) ≠ true := by rw [← hx]; exact (hc x).1
          simp only [proj, hx, ht0, ↓reduceDIte]
          refine Relation.EqvGen.rel _ _ (Or.inr ?_)
          apply Subtype.ext
          change M.t2 (M.t0 x) = M.t0 (M.t2 x)
          exact (hM.t0_t2 x).symm
        · have ht0 : c (M.t0 x) = true := by have := (hc x).1; cases hcx : c x <;> simp_all
          simp only [proj, hx, ht0, ↓reduceDIte]
          refine Relation.EqvGen.rel _ _ (Or.inr ?_)
          apply Subtype.ext
          change M.t0 x = M.t0 (M.t2 (M.t2 x))
          rw [hM.t2_t2]
      · by_cases hx : c x = true
        · have ht1 : c (M.t1 x) ≠ true := by rw [← hx]; exact (hc x).2.1
          simp only [proj, hx, ht1, Bool.false_eq_true, ↓reduceDIte]
          refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel (r := O.step) _ _ (Or.inl ?_))
          apply Subtype.ext
          change x = M.t1 (M.t2 (M.t2 (M.t1 x)))
          rw [hM.t2_t2, hM.t1_t1]
        · have ht1 : c (M.t1 x) = true := by have := (hc x).2.1; cases hcx : c x <;> simp_all
          simp only [proj, hx, ht1, ↓reduceDIte]
          refine Relation.EqvGen.rel (r := O.step) _ _ (Or.inl ?_)
          apply Subtype.ext
          change M.t1 x = M.t1 (M.t2 (M.t2 x))
          rw [hM.t2_t2]
      · by_cases hx : c x = true
        · have ht2 : c (M.t2 x) ≠ true := by rw [← hx]; exact (hc x).2.2
          simp only [proj, hx, ht2, Bool.false_eq_true, ↓reduceDIte]
          have hsub : (⟨M.t2 (M.t2 x), by have := (hc (M.t2 x)).2.2; cases h : c (M.t2 x) <;> simp_all⟩ :
              {z // c z = true}) = ⟨x, hx⟩ := Subtype.ext (hM.t2_t2 x)
          rw [hsub]; exact Relation.EqvGen.refl _
        · have ht2 : c (M.t2 x) = true := by have := (hc x).2.2; cases hcx : c x <;> simp_all
          simp only [proj, hx, ht2, ↓reduceDIte]
          exact Relation.EqvGen.refl _
    have hmain := eqvGen_map_eqvGen proj hproj_step (hM.connected a.1 b.1)
    rwa [hproj_true, hproj_true] at hmain
  have hσ_eq : O.σ =
      { toFun := fun a => ⟨M.t1 (M.t2 a.1), (bool_ne2 (hc a.1).2.2 (hc (M.t2 a.1)).2.1).trans a.2⟩
        invFun := fun a => ⟨M.t2 (M.t1 a.1), (bool_ne2 (hc a.1).2.1 (hc (M.t1 a.1)).2.2).trans a.2⟩
        left_inv := fun a => Subtype.ext (by simp [hM.t1_t1, hM.t2_t2])
        right_inv := fun a => Subtype.ext (by simp [hM.t1_t1, hM.t2_t2]) } := by
    ext a; rfl
  have hα_eq : O.α =
      { toFun := fun a => ⟨M.t0 (M.t2 a.1), (bool_ne2 (hc a.1).2.2 (hc (M.t2 a.1)).1).trans a.2⟩
        invFun := fun a => ⟨M.t2 (M.t0 a.1), (bool_ne2 (hc a.1).1 (hc (M.t0 a.1)).2.2).trans a.2⟩
        left_inv := fun a => Subtype.ext (by simp [hM.t0_t0, hM.t2_t2])
        right_inv := fun a => Subtype.ext (by simp [hM.t0_t0, hM.t2_t2]) } := by
    ext a; rfl
  have hV_eq : O.V = Nat.card (Quot M.vStep) := by
    unfold OriMap.V; rw [hσ_eq]; exact hV.2
  have hE_eq : O.E = Nat.card (Quot M.eStep) := by
    unfold OriMap.E; rw [hα_eq]; exact hE.2
  refine ⟨hconn, hV_eq, hE_eq, hF_eq, ?_, ?_, ?_, ?_⟩
  · unfold OriMap.eulerChar Map.eulerChar
    rw [hV_eq, hE_eq, hF_eq]
  · intro a b; rw [hσ_eq, hV.1, M.sameVertex_iff_eqvGen]; rfl
  · intro a b; rw [hα_eq, hE.1, M.sameEdge_iff_eqvGen]; rfl
  · intro a b
    rw [hφ_eq, hF_raw.1, M.sameFace_iff_eqvGen]
    exact ⟨eqvGen_map id (fun _ _ h => h.symm), eqvGen_map id (fun _ _ h => h.symm)⟩

end Map

end

end MinorDecomp
